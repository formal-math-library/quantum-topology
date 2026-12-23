import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.GenericSlots
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RestingMotion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.StripPicture

/-!
# Descending arcs as strips on crossingless codes

The code of descending arcs over a disc is joined by moves to a crossingless code with strips of
one crossing each attached (Bar-Natan, Lemmas 8.6 to 8.9). Two families of descending arcs with
one table of legs share the strips, as on the two sides of a saddle.

## Main results

* `Canon.Link.DescendingArcs.exists_straightened_pair`;
* `Canon.Link.DescendingArcs.exists_crossingless_pair`;
* `Canon.Link.DescendingArcs.exists_crossingless_presentation`.
-/

noncomputable section

open Set Real Filter Topology

namespace Canon.Link

variable {L L' : Link}

/-- No point over the middle leaves a small disc free there. -/
private theorem exists_clear {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (h : ∀ i s, L.shadow i s ≠ c) :
    ∃ δ, 0 < δ ∧ δ < r ∧ ∀ i s, L.shadow i s ∉ openRoundDisc c δ := by
  have hev : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s, δ ^ 2 ≤ L.sqDist c i s := fun i => by
    obtain ⟨s₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      (nonempty_Icc.2 zero_le_one) (L.continuous_sqDist c i).continuousOn
    have hpos : 0 < L.sqDist c i s₀ := lt_of_le_of_ne (by unfold sqDist; positivity) fun h0 => by
      have h1 := sq_nonneg ((L.shadow i s₀).1 - c.1)
      have h2 := sq_nonneg ((L.shadow i s₀).2 - c.2)
      simp only [sqDist] at h0
      exact h i s₀ (Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
        (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))))
    filter_upwards [nhdsWithin_le_nhds ((continuous_pow 2).continuousAt.eventually
      (gt_mem_nhds (show (0 : ℝ) ^ 2 < L.sqDist c i s₀ by simpa using hpos)))] with δ hδ s
    refine hδ.le.trans ((hmin ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩).trans_eq ?_)
    simp only [sqDist, ← L.shadow_add_int i (Int.fract s) ⌊s⌋, Int.fract_add_floor]
  obtain ⟨δ, hδ, hδr, hall⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    ((Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hr)).and
      (eventually_all.2 hev))).exists
  exact ⟨δ, hδ, hδr, fun i s hs => (hall i s).not_gt hs⟩

namespace DescendingArcs

variable {c : ℝ × ℝ} {r : ℝ} {m k : ℕ} (A : L.DescendingArcs c r m)

/-- The ends of the arcs are the numbered ends at the rim, with their directions. -/
theorem exists_endEquiv {e : Fin k → PictureEnd} (he : L.IsRimList c r e) :
    ∃ σ : Fin k ≃ Fin m × Bool,
      ∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2) := by
  have hsq : ∀ x, L.sqDist c (A.comp x.1) (A.endParam x) = r ^ 2 := fun x => by
    obtain ⟨j, _ | _⟩ := x
    exacts [A.sqDist_lo j, A.sqDist_hi j]
  choose f hf using fun x => he.2.1 _ _ (hsq x)
  have hflag : ∀ x, (e (f x)).2 = x.2 := fun x => by
    obtain ⟨i, s, hs, -, hfl⟩ := he.1 (f x)
    have hp := L.eq_imp _ _ _ _ (hs.trans (hf x))
    have hv : L.radialSpeed c i s = L.radialSpeed c (A.comp x.1) (A.endParam x) := by
      rw [radialSpeed, radialSpeed,
        L.shadow_eq_of_sameParam (p := (i, s)) (q := (A.comp x.1, A.endParam x)) hp,
        L.deriv_shadow_eq_of_sameParam (p := (i, s)) (q := (A.comp x.1, A.endParam x)) hp]
    obtain ⟨j, _ | _⟩ := x
    · exact Bool.eq_false_iff.2 fun h => (hfl.1 h).not_gt (hv.trans_lt (A.speed_lo j))
    · exact hfl.2 (hv ▸ A.speed_hi j)
  have hinj : Function.Injective f := fun x y h => by
    have hb : x.2 = y.2 := (hflag x).symm.trans ((congrArg (fun j => (e j).2) h).trans (hflag y))
    obtain ⟨hj, -⟩ := A.rim_injective _ _ _ (A.endParam_mem x) _ (A.endParam_mem y)
      (congrArg (fun P : EuclideanSpace ℝ (Fin 3) => (P 0, P 1))
        ((hf x).symm.trans ((congrArg (fun j => (e j).1) h).trans (hf y))))
    exact Prod.ext hj hb
  have hsurj : Function.Surjective f := fun i => by
    obtain ⟨i', s, hs, -, -⟩ := he.1 i
    obtain ⟨θ, hmono, hspan, hθ⟩ := he.2.2
    have hon : L.sqDist c i' s = r ^ 2 := by
      rw [sqDist, show L.shadow i' s = circlePlanePoint c r (θ i) by
        rw [Link.shadow, hs]; exact hθ i]
      exact sqDist_circlePlanePoint c r _
    obtain ⟨j, rfl, n, hn⟩ := A.cover i' s (le_of_eq hon)
    have hends : s + n = A.lo j ∨ s + n = A.hi j := by
      by_contra h
      rw [not_or] at h
      have h' := A.mem_open j _ ⟨hn.1.lt_of_ne' h.1, hn.2.lt_of_ne h.2⟩
      rw [L.shadow_add_int] at h'
      exact (show _ < r ^ 2 from h').ne hon
    obtain ⟨b, hb⟩ : ∃ b, A.endParam (j, b) = s + n := by
      rcases hends with h | h
      exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
    refine ⟨(j, b), he.injective_shadow A.radius_pos ?_⟩
    have h := hf (j, b)
    rw [hb, L.curve_add_int, hs] at h
    simp only [h]
  refine ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).symm, fun i => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj i
  rw [Equiv.ofBijective_symm_apply_apply f ⟨hinj, hsurj⟩ x]
  exact Prod.ext (hf x) (hflag x)

/-- Whether, in the table, the leg of the first end is below that of the second. -/
def legBelow (σ : Fin k ≃ Fin m × Bool) (i l : Fin k) : Bool :=
  (A.legTable σ (fun _ => 0) fun _ => 0).below i l

/-- Angles from the middle of an interval round the circle, in the order of the numbers. -/
private def slotAngle (α δ : ℝ) (i : Fin k) : ℝ := α + δ * (((i : ℕ) : ℝ) + 1)

private theorem slotAngle_mem {α : ℝ} (i : Fin k) :
    slotAngle α (π / (k + 1)) i ∈ Ioo α (α + π) := by
  have hpos : (0 : ℝ) < π / (k + 1) := div_pos pi_pos (by positivity)
  have h : ((i : ℕ) : ℝ) + 1 < k + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  have hπ : π / (k + 1) * (k + 1 : ℝ) = π := div_mul_cancel₀ _ (by positivity)
  constructor <;> simp only [slotAngle] <;>
    nlinarith [mul_lt_mul_of_pos_left h hpos, show (0 : ℝ) ≤ ((i : ℕ) : ℝ) from Nat.cast_nonneg _]

private theorem slotAngle_lt {α δ : ℝ} (hδ : 0 < δ) {i l : Fin k} :
    slotAngle α δ i < slotAngle α δ l ↔ i < l := by
  simp [slotAngle, hδ]

/-- Slots in the order of others are unlinked if those are. -/
private theorem isUnlinked_congr {φ φ' : Fin m × Bool → ℝ}
    (h : ∀ x y, φ x ≤ φ y ↔ φ' x ≤ φ' y) : IsUnlinked φ ↔ IsUnlinked φ' := by
  simp only [IsUnlinked, mem_uIcc, h]

/-- The rim of a disc carries the ends at increasing angles, in one turn from some angle. -/
private theorem exists_angles {e : Fin k → PictureEnd} (he : L.IsRimList c r e) :
    ∃ α ∈ Ico (0 : ℝ) (2 * π), ∃ θ : Fin k → ℝ, StrictMono θ ∧
      (∀ i, θ i ∈ Ioo α (α + 2 * π)) ∧
      ∀ i, ((e i).1 0, (e i).1 1) = circlePlanePoint c r (θ i) := by
  obtain ⟨θ, hmono, hspan, hθ⟩ := he.2.2
  obtain ⟨α, hα⟩ : ∃ α, ∀ i, θ i ∈ Ioo α (α + 2 * π) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, fun i => i.elim0⟩
    refine ⟨(θ ⟨k - 1, by omega⟩ - 2 * π + θ ⟨0, hk⟩) / 2, fun i => ?_⟩
    have e₁ := hmono.monotone (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _)
    have e₂ := hmono.monotone (show i ≤ (⟨k - 1, by omega⟩ : Fin k) from
      Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt i.isLt))
    constructor <;> linarith [hspan ⟨0, hk⟩ ⟨k - 1, by omega⟩]
  let N : ℤ := ⌊α / (2 * π)⌋
  refine ⟨α - N * (2 * π), ⟨?_, ?_⟩, fun i => θ i - N * (2 * π),
    fun i l h => by simpa using hmono h, fun i => ?_, fun i => ?_⟩
  · have := (le_div_iff₀ (by positivity)).1 (Int.floor_le (α / (2 * π)))
    linarith
  · have := (div_lt_iff₀ (by positivity)).1 (Int.lt_floor_add_one (α / (2 * π)))
    linarith [show ((N : ℝ) + 1) * (2 * π) = N * (2 * π) + 2 * π by ring]
  · constructor <;> linarith [(hα i).1, (hα i).2]
  · rw [hθ i]
    simp only [circlePlanePoint, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

open VirtualTangleDiagram in
/-- **Two descending families with one table of legs.** If at the two rims the ends are numbered
in their order and directed alike, the inner slots `p` unlink both families, and where two legs
meet the same one is below in both, then both straighten to codes that come by one list of strips
from crossingless codes that pair the slots of each arc. -/
theorem exists_straightened_pair {L' : Link} {m' : ℕ} (A' : L'.DescendingArcs c r m')
    (hL : L.IsGeneric) (hL' : L'.IsGeneric) {e e' : Fin k → PictureEnd}
    (he : L.IsRimList c r e) (he' : L'.IsRimList c r e')
    (σ : Fin k ≃ Fin m × Bool) (σ' : Fin k ≃ Fin m' × Bool)
    (hσ : ∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2))
    (hσ' : ∀ i, e' i = (L'.curve (A'.comp (σ' i).1) (A'.endParam (σ' i)), (σ' i).2))
    (hdir : ∀ i, (σ i).2 = (σ' i).2) (p : Equiv.Perm (Fin k))
    (hlink : IsUnlinked fun x => ((p (σ.symm x) : ℕ) : ℝ))
    (hlink' : IsUnlinked fun x => ((p (σ'.symm x) : ℕ) : ℝ))
    (hbelow : ∀ i l, i ≠ l → (p i < p l ↔ l < i) → A.legBelow σ i l = A'.legBelow σ' i l) :
    ∃ (D₀ D₀' D D' : VirtualTangleDiagram k) (Bs : List (VirtualTangleDiagram (k + k))),
      D₀.IsPlanar ∧ D₀'.IsPlanar ∧ D₀.numCrossings = 0 ∧ D₀'.numCrossings = 0 ∧
      D₀.numFreeCircles = 0 ∧ D₀'.numFreeCircles = 0 ∧ D₀'.isInward = D₀.isInward ∧
      (∀ j, D₀.edge (Sum.inr (p (σ.symm (j, false)))) = Sum.inr (p (σ.symm (j, true)))) ∧
      (∀ j, D₀'.edge (Sum.inr (p (σ'.symm (j, false)))) = Sum.inr (p (σ'.symm (j, true)))) ∧
      (∀ B ∈ Bs, B.IsBlockStrip) ∧ IsStripChain D₀ Bs D ∧ IsStripChain D₀' Bs D' ∧
      L.StraightensTo c r e D ∧ L'.StraightensTo c r e' D' := by
  classical
  obtain ⟨α, hα, θ, hmono, hθmem, hθ⟩ := exists_angles he
  obtain ⟨α', hα', θ', hmono', hθmem', hθ'⟩ := exists_angles he'
  -- one interval of angles for both sides, of half the common length
  set β := max α α' with hβ
  set w := (min α α' + 2 * π - β) / π with hw
  have hgap : 0 < min α α' + 2 * π - β := by
    rcases le_total α α' with h | h <;>
      simp only [hβ, min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h] <;>
      linarith [hα.1, hα'.1, hα.2, hα'.2]
  have hwpos : 0 < w := div_pos hgap pi_pos
  set δ := w * (π / (k + 1))
  have hδ : 0 < δ := mul_pos hwpos (div_pos pi_pos (by positivity))
  have hmem : ∀ i : Fin k, slotAngle β δ i ∈ Ioo β (min α α' + 2 * π) := fun i => by
    have h := slotAngle_mem (α := 0) i
    have hwe : w * π = min α α' + 2 * π - β := div_mul_cancel₀ _ pi_pos.ne'
    simp only [slotAngle, zero_add, mem_Ioo] at h
    constructor <;> simp only [slotAngle, δ, mul_assoc] <;>
      nlinarith [mul_lt_mul_of_pos_left h.1 hwpos, mul_lt_mul_of_pos_left h.2 hwpos]
  have hout : Function.Injective (slotAngle β δ : Fin k → ℝ) :=
    StrictMono.injective fun i l h => (slotAngle_lt hδ).2 h
  obtain ⟨inner, hnear, hord, hsimple⟩ :=
    LegTable.exists_isSimple (hout.comp p.injective) hout hδ
  have hinner : ∀ i l, inner i < inner l ↔ p i < p l := fun i l => by
    refine ⟨fun h => ?_, fun h => hord i l ((slotAngle_lt hδ).2 h)⟩
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with he | he
    · exact h.ne (congrArg inner (p.injective he).symm)
    · exact (hord l i ((slotAngle_lt hδ).2 he)).not_gt h
  have hinnerMem : ∀ i, inner i ∈ Ioo β (min α α' + 2 * π) := fun i => by
    have h := abs_lt.1 (hnear i)
    have hm : (((p i : Fin k) : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (p i).isLt
    have h0 : (0 : ℝ) ≤ ((p i : Fin k) : ℕ) := Nat.cast_nonneg _
    have hwe : w * π = min α α' + 2 * π - β := div_mul_cancel₀ _ pi_pos.ne'
    have hδk : δ * (k + 1) = w * π := by simp only [δ]; field_simp
    simp only [Function.comp_apply, slotAngle] at h
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hm hδ.le, mul_nonneg hδ.le h0]
  let Tb : LegTable k := ⟨inner, slotAngle β δ, fun i => (σ i).2, A.legBelow σ⟩
  have hTb : Tb.IsSimple := hsimple _ _
  -- legs that meet change their order
  have hmeet : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i l, i ≠ l → Tb.angle u i = Tb.angle u l →
      (p i < p l ↔ l < i) := fun u hu i l hne he => by
    simp only [LegTable.angle_eq, Tb] at he
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rw [← hinner]
    rcases lt_or_gt_of_ne hne with g | g
    · refine iff_of_false (fun hi => ?_) g.asymm
      have hψ := (slotAngle_lt (α := β) hδ).2 g
      nlinarith [mul_le_mul_of_nonneg_left hψ.le h0,
        mul_le_mul_of_nonneg_left hi.le (sub_nonneg.2 h1)]
    · refine iff_of_true (lt_of_not_ge fun hi => ?_) g
      rcases hi.lt_or_eq with hi | hi
      · have hψ := (slotAngle_lt (α := β) hδ).2 g
        nlinarith [mul_le_mul_of_nonneg_left hψ.le h0,
          mul_le_mul_of_nonneg_left hi.le (sub_nonneg.2 h1)]
      · exact hne (hTb.inner_injective hi.symm)
  obtain ⟨Bs, hBs, hpic⟩ := hTb.exists_stripPicture
  have hord0 : Tb.order 0 = p.symm := LegTable.order_eq _ fun i l h => by
    simpa [LegTable.angle_zero, Tb, hinner] using h
  have hord1 : Tb.order 1 = 1 := LegTable.order_eq _ fun i l h => by
    simpa [LegTable.angle_one, Tb] using (slotAngle_lt hδ).2 h
  have side : ∀ {L : Link} {m : ℕ} (A : L.DescendingArcs c r m), L.IsGeneric →
      ∀ {e : Fin k → PictureEnd} (σ : Fin k ≃ Fin m × Bool),
      (∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2)) →
      ∀ (α₀ : ℝ) (θ : Fin k → ℝ), α₀ ≤ β → min α α' + 2 * π ≤ α₀ + 2 * π →
      StrictMono θ → (∀ i, θ i ∈ Ioo α₀ (α₀ + 2 * π)) →
      (∀ i, ((e i).1 0, (e i).1 1) = circlePlanePoint c r (θ i)) →
      (Tb.out = fun i => (σ i).2) →
      IsUnlinked (fun x => ((p (σ.symm x) : ℕ) : ℝ)) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i l, i ≠ l → Tb.angle u i = Tb.angle u l →
        Tb.below i l = A.legBelow σ i l) →
      ∃ D₀ D : VirtualTangleDiagram k, D₀.IsPlanar ∧ D₀.numCrossings = 0 ∧
        D₀.numFreeCircles = 0 ∧ (∀ i, D₀.isInward i = !Tb.out (p.symm i)) ∧
        (∀ j, D₀.edge (Sum.inr (p (σ.symm (j, false)))) = Sum.inr (p (σ.symm (j, true)))) ∧
        IsStripChain D₀ Bs D ∧ L.StraightensTo c r e D := by
    intro L m A hL e σ hσ α₀ θ hαβ hmin hmono hθmem hθ hout hlink hbel
    let φ : Fin m × Bool → ℝ := inner ∘ σ.symm
    let ψ : Fin m × Bool → ℝ := slotAngle β δ ∘ σ.symm
    have hlink' : IsUnlinked φ := by
      refine (isUnlinked_congr fun x y => ?_).1 hlink
      simp only [φ, Function.comp_apply, ← not_lt, hinner, Nat.cast_lt, Fin.val_fin_lt]
    have hangle : ∀ x, rayAngle c α₀ (L.shadow (A.comp x.1) (A.endParam x)) = θ (σ.symm x) ∧
        IsOffRay c α₀ (L.shadow (A.comp x.1) (A.endParam x)) := fun x => by
      obtain ⟨i, rfl⟩ := σ.surjective x
      have h := hθ i
      rw [hσ i] at h
      have := rayAngle_circlePlanePoint (c := c) A.radius_pos (hθmem i)
      rw [← h] at this
      rw [Equiv.symm_apply_apply]
      exact ⟨this.2, this.1⟩
    obtain ⟨r₁, a, b, q, F, eF, h, hgen, hcentre, D₀, D, point', ends', circle', hchain, -, hD,
        hD₀, hc₀, hf₀, hinw, hedge⟩ := hpic A (σ := σ) (α := α₀) (ψ := ψ) (φ := φ) hL
      (funext fun i => by simp [φ, Tb]) (funext fun i => by simp [ψ, Tb]) hout
      (fun u hu i l hne he => hbel u hu i l hne he) (fun x => (hangle x).2)
      (fun x => ⟨hαβ.trans_lt (hmem _).1, (hmem _).2.trans_le hmin⟩)
      (fun x y hxy => by
        rw [(hangle x).1, (hangle y).1]
        exact hmono ((slotAngle_lt hδ).1 hxy))
      (fun x => ⟨hαβ.trans_lt (hinnerMem _).1, (hinnerMem _).2.trans_le hmin⟩) hlink'
    have houter : A.outerEnds σ ψ φ = e := funext fun i => by
      have hsort : (A.legTable σ ψ φ).order 1 = 1 := LegTable.order_eq _ fun i l hil => by
        simpa [LegTable.angle_one, legTable, ψ] using (slotAngle_lt hδ).2 hil
      simp only [outerEnds, hsort, Equiv.Perm.coe_one, id_eq, hσ i]
    rw [houter] at hD
    obtain ⟨δ, hδ, hδr, hclear⟩ := exists_clear A.radius_pos hcentre
    refine ⟨D₀, D, hD₀, hc₀, hf₀, fun i => ?_, fun j => hedge _ _ ?_ ?_, hchain, r₁, δ, F, eF,
      point', ends', circle', h.pos.le, h.lt, h.isRestingMotion, hgen, hD, hδ, hδr, hclear⟩
    · rw [hinw i, hord0, congrFun hout]
    · simp [hord0]
    · simp [hord0]
  obtain ⟨D₀, D, hD₀, hc₀, hf₀, hin, hedge, hchain, hS⟩ := side A hL σ hσ α θ (le_max_left _ _)
    (by linarith [min_le_left α α']) hmono hθmem hθ rfl hlink fun _ _ _ _ _ _ => rfl
  obtain ⟨D₀', D', hD₀', hc₀', hf₀', hin', hedge', hchain', hS'⟩ := side A' hL' σ' hσ' α' θ'
    (le_max_right _ _) (by linarith [min_le_right α α']) hmono' hθmem' hθ' (funext hdir) hlink'
    fun u hu i l hne he => hbelow i l hne (hmeet u hu i l hne he)
  exact ⟨D₀, D₀', D, D', Bs, hD₀, hD₀', hc₀, hc₀', hf₀, hf₀',
    funext fun i => (hin' i).trans (hin i).symm, hedge, hedge', hBs, hchain, hchain', hS, hS'⟩

open VirtualTangleDiagram in
/-- Two descending families with one table of legs have codes that come up to moves by one list of
strips from crossingless codes that pair the slots of each arc and are directed alike. -/
theorem exists_crossingless_pair {L' : Link} {m' : ℕ} (A' : L'.DescendingArcs c r m')
    (hL : L.IsGeneric) (hL' : L'.IsGeneric) {T T' : VirtualTangleDiagram k}
    {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {point' : Fin T'.numCrossings → ℝ × ℝ} {ends' : Fin T'.numCrossings → Fin 4 → PictureEnd}
    {e e' : Fin k → PictureEnd} {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {circle' : Fin T'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hT : L.IsTangleIn c r T point ends e circle)
    (hT' : L'.IsTangleIn c r T' point' ends' e' circle')
    (σ : Fin k ≃ Fin m × Bool) (σ' : Fin k ≃ Fin m' × Bool)
    (hσ : ∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2))
    (hσ' : ∀ i, e' i = (L'.curve (A'.comp (σ' i).1) (A'.endParam (σ' i)), (σ' i).2))
    (hdir : ∀ i, (σ i).2 = (σ' i).2) (p : Equiv.Perm (Fin k))
    (hlink : IsUnlinked fun x => ((p (σ.symm x) : ℕ) : ℝ))
    (hlink' : IsUnlinked fun x => ((p (σ'.symm x) : ℕ) : ℝ))
    (hbelow : ∀ i l, i ≠ l → (p i < p l ↔ l < i) → A.legBelow σ i l = A'.legBelow σ' i l) :
    ∃ (D₀ D₀' D D' : VirtualTangleDiagram k) (Bs : List (VirtualTangleDiagram (k + k))),
      D₀.IsPlanar ∧ D₀'.IsPlanar ∧ D₀.numCrossings = 0 ∧ D₀'.numCrossings = 0 ∧
      D₀.numFreeCircles = 0 ∧ D₀'.numFreeCircles = 0 ∧ D₀'.isInward = D₀.isInward ∧
      (∀ j, D₀.edge (Sum.inr (p (σ.symm (j, false)))) = Sum.inr (p (σ.symm (j, true)))) ∧
      (∀ j, D₀'.edge (Sum.inr (p (σ'.symm (j, false)))) = Sum.inr (p (σ'.symm (j, true)))) ∧
      (∀ B ∈ Bs, B.IsBlockStrip) ∧ IsStripChain D₀ Bs D ∧ IsStripChain D₀' Bs D' ∧
      T.MoveEquiv D ∧ T'.MoveEquiv D' := by
  obtain ⟨D₀, D₀', D, D', Bs, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hS, hS'⟩ :=
    A.exists_straightened_pair A' hL hL' hT.isPiece.isRimList hT'.isPiece.isRimList σ σ' hσ hσ'
      hdir p hlink hlink' hbelow
  exact ⟨D₀, D₀', D, D', Bs, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hS.moveEquiv hL hT,
    hS'.moveEquiv hL' hT'⟩

open VirtualTangleDiagram in
/-- The code of descending arcs over a disc comes up to moves by strips with a crossing each from
a crossingless planar code. -/
theorem exists_crossingless_presentation (A : L.DescendingArcs c r m) (hL : L.IsGeneric)
    {T : VirtualTangleDiagram k} {point : Fin T.numCrossings → ℝ × ℝ}
    {ends : Fin T.numCrossings → Fin 4 → PictureEnd} {e : Fin k → PictureEnd}
    {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hT : L.IsTangleIn c r T point ends e circle) :
    ∃ (D₀ D : VirtualTangleDiagram k) (Bs : List (VirtualTangleDiagram (k + k))),
      D₀.IsPlanar ∧ D₀.numCrossings = 0 ∧ D₀.numFreeCircles = 0 ∧
      (∀ B ∈ Bs, B.IsBlockStrip) ∧ IsStripChain D₀ Bs D ∧ T.MoveEquiv D := by
  obtain ⟨σ, hσ⟩ := A.exists_endEquiv hT.isPiece.isRimList
  -- the two slots of each arc next to each other
  let q : Fin m × Bool ≃ Fin (m * 2) :=
    ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  obtain rfl : k = m * 2 := by simpa using Fintype.card_congr (σ.trans q)
  have hp : ∀ x, (((σ.trans q) (σ.symm x) : ℕ) : ℝ) =
      2 * ((x.1 : ℕ) : ℝ) + if x.2 then 1 else 0 := fun ⟨j, b⟩ => by
    cases b
    · simp [q, finProdFinEquiv, finTwoEquiv]
    · simp [q, finProdFinEquiv, finTwoEquiv]; ring
  have hlink : IsUnlinked fun x => (((σ.trans q) (σ.symm x) : ℕ) : ℝ) := fun j j' hne => by
    simp only [hp, mem_uIcc, Bool.false_eq_true, if_false, if_true]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
      exact iff_of_false (by rintro (g | g) <;> linarith [g.1, g.2])
        (by rintro (g | g) <;> linarith [g.1, g.2])
    · have h1 : ((j' : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      exact iff_of_false (by rintro (g | g) <;> linarith [g.1, g.2])
        (by rintro (g | g) <;> linarith [g.1, g.2])
  obtain ⟨D₀, -, D, -, Bs, hD₀, -, hc₀, -, hf₀, -, -, -, -, hBs, hchain, -, hmoves, -⟩ :=
    A.exists_crossingless_pair A hL hL hT hT σ σ hσ hσ (fun _ => rfl) (σ.trans q) hlink hlink
      fun _ _ _ _ => rfl
  exact ⟨D₀, D, Bs, hD₀, hc₀, hf₀, hBs, hchain, hmoves⟩

end DescendingArcs

end Canon.Link

end
