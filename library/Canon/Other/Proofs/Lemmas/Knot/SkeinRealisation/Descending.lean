import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.HeightIsotopy
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SlabLink
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Visits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ascending diagrams are diagrams of unlinks

If the visits of a code can be traversed so that each crossing is met first on its lower branch,
the heights may be made to rise along the traversal, component after component. Each component
then has one maximum and one minimum, in a slab of its own, so the link is an unlink.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter Real

namespace Canon

/-- The lift of the Blaschke factor with parameter `r`, a map of the circle that crowds the
parameters towards the middle of the turn as `r` tends to `1`. -/
def blaschkeLift (r t : ℝ) : ℝ :=
  t + arctan (r * sin (2 * π * t) / (1 - r * cos (2 * π * t))) / π

/-- Finitely many parameters can be moved into the middle half of the turn by one
reparametrisation of the circle. -/
theorem CircleReparam.exists_crowd {F : Set ℝ} (hF : F.Finite) (h : ∀ t ∈ F, t ∈ Ioo (0 : ℝ) 1) :
    ∃ φ : CircleReparam, ∀ t ∈ F, φ.toFun t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  have hden : ∀ r : ℝ, |r| < 1 → ∀ t, 0 < 1 - r * cos (2 * π * t) := fun r hr t => by
    have h₁ : |r * cos (2 * π * t)| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    linarith [le_abs_self (r * cos (2 * π * t))]
  have hlim : ∀ t ∈ F, ∀ᶠ r in 𝓝 (1 : ℝ), blaschkeLift r t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    intro t ht
    obtain ⟨h0, h1⟩ := h t ht
    have hne : 1 - cos (2 * π * t) ≠ 0 := by
      intro h
      obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 (sub_eq_zero.1 h).symm
      have hkt : (k : ℝ) = t := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)
      have h₁ : ((0 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
      have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at h₁ h₂
      omega
    have hc : ContinuousAt (blaschkeLift · t) 1 := by
      refine continuousAt_const.add ((continuous_arctan.continuousAt.comp ?_).div_const _)
      exact ((continuousAt_id.mul continuousAt_const).div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by simpa using hne))
    refine hc.eventually_mem (isOpen_Ioo.mem_nhds ?_)
    have hs : sin (2 * π * t) / (1 - cos (2 * π * t)) = tan (π / 2 - π * t) := by
      have hsin : sin (π * t) ≠ 0 :=
        (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
      rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub,
        show 2 * π * t = 2 * (π * t) by ring, sin_two_mul, cos_two_mul',
        show 1 - (cos (π * t) ^ 2 - sin (π * t) ^ 2) = 2 * sin (π * t) ^ 2 by
          linarith [sin_sq_add_cos_sq (π * t)]]
      field_simp
    simp only [blaschkeLift, one_mul, hs]
    rw [arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      show t + (π / 2 - π * t) / π = 1 / 2 by field_simp; ring]
    norm_num
  obtain ⟨r, hr, hr0, hr1⟩ := ((((eventually_all_finite hF).2 hlim).and
    (eventually_gt_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ))).exists.imp fun r h =>
        (⟨h.1.1, h.1.2, h.2⟩ : (∀ t ∈ F, blaschkeLift r t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) ∧ 0 < r ∧ r < 1)
  have hd := hden r (abs_lt.2 ⟨by linarith, hr1⟩)
  have hderiv : ∀ t, HasDerivAt (blaschkeLift r)
      ((1 - r ^ 2) / ((1 - r * cos (2 * π * t)) ^ 2 + (r * sin (2 * π * t)) ^ 2)) t := by
    intro t
    have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hq := ((hl.sin.const_mul r).div ((hl.cos.const_mul r).const_sub 1) (hd t).ne')
    refine ((hasDerivAt_id t).add (hq.arctan.div_const π)).congr_deriv ?_
    have hS : (1 - r * cos (2 * π * t)) ^ 2 + (r * sin (2 * π * t)) ^ 2 ≠ 0 := by
      have := sq_pos_of_ne_zero (hd t).ne'
      positivity
    have hne := (hd t).ne'
    simp only [Pi.div_apply]
    field_simp
    linear_combination (-r ^ 2) * sin_sq_add_cos_sq (2 * π * t)
  refine ⟨{
    toFun := blaschkeLift r
    smooth := contDiff_id.add ((contDiff_arctan.comp
      ((contDiff_const.mul (by fun_prop)).div (contDiff_const.sub (contDiff_const.mul (by fun_prop)))
        fun t => (hd t).ne')).div_const π)
    deriv_pos := fun t => by
      rw [(hderiv t).deriv]
      have := sq_pos_of_ne_zero (hd t).ne'
      have hr2 : 0 < 1 - r ^ 2 := by nlinarith
      positivity
    map_add_one := fun t => by
      simp [blaschkeLift, mul_add, sin_add_two_pi, cos_add_two_pi]
      ring }, hr⟩

namespace Link

variable (L : Link)

/-- Running through the components with other parameters gives an isotopic link. -/
theorem exists_isIsotopic_reparam (h : Fin L.numComponents → CircleReparam) :
    ∃ L' : Link, L.IsIsotopic L' ∧ ∃ e : Fin L.numComponents ≃ Fin L'.numComponents,
      ∀ i t, L'.curve (e i) t = L.curve i ((h i).toFun t) := by
  refine ⟨{
    numComponents := L.numComponents
    curve := fun i t => L.curve i ((h i).toFun t)
    smooth := fun i => (L.smooth i).comp (h i).smooth
    periodic := fun i t => by simp only [(h i).map_add_one]; exact L.periodic i _
    deriv_ne_zero := fun i t => by
      have := (((L.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
        ((h i).differentiable t).hasDerivAt).deriv
      rw [Function.comp_def] at this
      rw [this]
      exact smul_ne_zero ((h i).deriv_pos t).ne' (L.deriv_ne_zero i _)
    eq_imp := fun i j s t e => by
      obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ e
      rw [← (h i).map_add_int] at hk
      exact ⟨rfl, k, (h i).strictMono.injective hk⟩ },
    ⟨Equiv.refl _, .refl, fun i => (h i).symm, fun i t => ?_⟩, Equiv.refl _, fun i t => rfl⟩
  exact congrArg (L.curve i) ((h i).toFun_symm t).symm

variable {L}

/-- New heights that keep, over every double point, the order of the two branches give an
isotopic link. -/
theorem exists_isIsotopic_height (hg : L.IsGeneric) {f : Fin L.numComponents → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hp : ∀ i, Periodic (f i) 1)
    (hord : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.curve p.1 p.2 2 < L.curve q.1 q.2 2 →
        f p.1 p.2 < f q.1 q.2) :
    ∃ L' : Link, L.IsIsotopic L' ∧ ∃ e : Fin L.numComponents ≃ Fin L'.numComponents,
      ∀ i t, L'.curve (e i) t 2 = f i t := by
  refine ⟨L.withHeight hg f hf hp (separatesDoublePoints_of_lt hord),
    isIsotopic_withHeight hg hf hp hord, Equiv.refl _, fun i t => withHeight_apply_two i t⟩

end Link

namespace LinkDiagram

open SkeinState

variable {D : LinkDiagram} {L : Link}

section Ascending

variable {P : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hinj : Injective P)
  (hmem : ∀ w, (P w).2 ∈ Ico (0 : ℝ) 1)
  (hnext : ∀ w, (P (D.visitPerm w)).1 = (P w).1 ∧ ∀ z, (P z).1 = (P w).1 →
    circleGap (P w).2 (P (D.visitPerm w)).2 ≤ circleGap (P w).2 (P z).2)

include hinj hmem in
/-- Visits of one component at the same parameter of the circle are equal. -/
lemma visit_ext {w z : Fin D.numCrossings × Bool} (hc : (P w).1 = (P z).1)
    (h : ∃ k : ℤ, (P w).2 = (P z).2 + k) : w = z :=
  hinj (Prod.ext hc (by
    obtain ⟨k, hk⟩ := h
    rw [← Int.fract_eq_self.2 (hmem w), ← Int.fract_eq_self.2 (hmem z), hk,
      Int.fract_add_intCast]))

include hinj hmem hnext in
/-- Along a path that returns to its base visit the distance from the base increases, and the
path meets every later visit of its component. -/
lemma path_positions {v₀ w : Fin D.numCrossings × Bool}
    {l : List (Fin D.numCrossings × Bool)} (hl : IsPath D.visitPerm w l v₀) (hne : l ≠ [])
    (hv₀ : v₀ ∉ l.tail) (hc : (P w).1 = (P v₀).1) :
    let pos := fun u => Int.fract ((P u).2 - (P v₀).2)
    (l.Pairwise fun a b => pos a < pos b) ∧
      (∀ a ∈ l, (P a).1 = (P v₀).1 ∧ pos w ≤ pos a) ∧
      ∀ z, (P z).1 = (P v₀).1 → pos w ≤ pos z → z ∈ l := by
  intro pos
  induction l generalizing w with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    obtain ⟨rfl, hl⟩ := hl
    obtain ⟨hσc, hσ⟩ := hnext a
    have hgap : ∀ z, pos a < pos z → circleGap (P a).2 (P z).2 = pos z - pos a := fun z hz =>
      circleGap_eq (sub_pos.2 hz)
        (by linarith [Int.fract_nonneg ((P a).2 - (P v₀).2),
              Int.fract_lt_one ((P z).2 - (P v₀).2)])
        ⟨⌊(P a).2 - (P v₀).2⌋ - ⌊(P z).2 - (P v₀).2⌋, by
          simp only [pos, Int.fract]; push_cast; ring⟩
    have hback : circleGap (P a).2 (P v₀).2 = 1 - pos a := rfl
    have heq : ∀ z, (P z).1 = (P v₀).1 → pos z = pos a → z = a := fun z hz h =>
      visit_ext hinj hmem (hz.trans hc.symm) ⟨⌊(P z).2 - (P v₀).2⌋ - ⌊(P a).2 - (P v₀).2⌋, by
        simp only [pos, Int.fract] at h; push_cast; linarith⟩
    set d := circleGap (P a).2 (P (D.visitPerm a)).2 with hd
    have hd' : d ≤ 1 - pos a := hback ▸ hσ v₀ hc.symm
    cases l with
    | nil =>
      obtain rfl : D.visitPerm a = v₀ := hl
      refine ⟨List.pairwise_singleton _ _, by simp [hc], fun z hz hle => ?_⟩
      rcases hle.eq_or_lt with h | h
      · simp [heq z hz h.symm]
      · have := hσ z (hz.trans hc.symm)
        rw [hgap z h] at this
        have hdv : d = 1 - pos a := hback
        linarith [Int.fract_lt_one ((P z).2 - (P (D.visitPerm a)).2)]
    | cons b l =>
      obtain ⟨rfl, hl'⟩ := id hl
      have hne' : D.visitPerm a ≠ v₀ := fun h => hv₀ (by simp [h])
      have hlt : d < 1 - pos a := by
        refine hd'.lt_of_ne fun h => hne' (visit_ext hinj hmem (hσc.trans hc) ?_)
        exact exists_eq_add_of_circleGap_eq (h.trans hback.symm)
      have hpos : pos (D.visitPerm a) = pos a + d := by
        have h0 : 0 ≤ pos a := Int.fract_nonneg _
        have hd0 : 0 < d := circleGap_pos _ _
        refine Int.fract_eq_iff.2 ⟨by linarith, by linarith, ?_⟩
        obtain ⟨k, hk⟩ := exists_add_circleGap (P a).2 (P (D.visitPerm a)).2
        refine ⟨⌊(P a).2 - (P v₀).2⌋ - k, ?_⟩
        simp only [pos, Int.fract]; push_cast; linarith [hd]
      obtain ⟨h₁, h₂, h₃⟩ := ih hl (by simp) (fun h => hv₀ (List.mem_cons_of_mem _ h))
        (hσc.trans hc)
      have hdpos : 0 < d := circleGap_pos _ _
      refine ⟨List.pairwise_cons.2 ⟨fun z hz => by linarith [(h₂ z hz).2], h₁⟩,
        List.forall_mem_cons.2 ⟨⟨hc, le_rfl⟩, fun z hz => ⟨(h₂ z hz).1, by linarith [(h₂ z hz).2]⟩⟩,
        fun z hz hle => ?_⟩
      rcases hle.eq_or_lt with h | h
      · simp [heq z hz h.symm]
      · refine List.mem_cons_of_mem _ (h₃ z hz ?_)
        have := hσ z (hz.trans hc.symm)
        rw [hgap z h] at this
        linarith

include hinj hmem hnext in
/-- A block runs forwards once round one component, through all of its visits. -/
lemma block_positions {b : List (Fin D.numCrossings × Bool)}
    (hb : IsBlock D.visitPerm b) (hnd : b.Nodup) :
    ∃ (i : Fin L.numComponents) (t₀ : ℝ),
      (b.Pairwise fun u u' => Int.fract ((P u).2 - t₀) < Int.fract ((P u').2 - t₀)) ∧
      (∀ u, u ∈ b ↔ (P u).1 = i) := by
  obtain ⟨hne, v₀, hpath⟩ := hb
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain rfl : a = v₀ := hpath.1
  obtain ⟨h₁, h₂, h₃⟩ := path_positions hinj hmem hnext hpath hne (List.nodup_cons.1 hnd).1 rfl
  exact ⟨(P a).1, (P a).2, h₁, fun u => ⟨fun hu => (h₂ u hu).1, fun hu =>
    h₃ u hu (by simp [Int.fract_nonneg])⟩⟩

end Ascending

/-- A link with a code that is ascending along some traversal is an unlink. -/
theorem IsProjectionOf.isUnlink_of_isAscending (hD : D.IsProjectionOf L)
    {ts : List (List (Fin D.numCrossings × Bool))} (hts : IsTraversal D.visitPerm ts)
    (hasc : IsAscending Finset.univ D.upperVisit ts.flatten) : L.IsUnlink := by
  classical
  obtain ⟨P, hinj, hrange, hpartner, hupper, -, -, hnext⟩ := hD.exists_visits
  have hmem : ∀ w, (P w).2 ∈ Ico (0 : ℝ) 1 := fun w => ((hrange _).1 ⟨w, rfl⟩).1
  obtain ⟨hnd₁, hnd₂⟩ := List.nodup_flatten.1 hts.nodup
  choose c t₀ hpw hcomp using fun j : Fin ts.length =>
    block_positions hinj hmem hnext (hts.isBlock _ (List.getElem_mem j.2))
      (hnd₁ _ (List.getElem_mem j.2))
  have hnonempty : ∀ j : Fin ts.length, ∃ u, u ∈ ts[(j : ℕ)] := fun j =>
    List.exists_mem_of_ne_nil _ (hts.isBlock _ (List.getElem_mem j.2)).1
  have hc : Injective c := fun j j' h => by
    by_contra hne
    obtain ⟨u, hu⟩ := hnonempty j
    have hu' : u ∈ ts[(j' : ℕ)] := (hcomp j' u).2 (((hcomp j u).1 hu).trans h)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact List.pairwise_iff_getElem.1 hnd₂ _ _ j.2 j'.2 hlt hu hu'
    · exact List.pairwise_iff_getElem.1 hnd₂ _ _ j'.2 j.2 hlt hu' hu
  -- an order of the components that follows the blocks
  set key : Fin L.numComponents → ℕ := extend c Fin.val fun _ => ts.length
  let k : Fin L.numComponents ≃ Fin L.numComponents := (Tuple.sort key).symm
  have hk : ∀ i i', key i < key i' → k i < k i' := fun i i' h => by
    by_contra hle
    have := Tuple.monotone_sort key (not_lt.1 hle)
    simp only [k, Function.comp_apply, Equiv.apply_symm_apply] at this
    omega
  -- the time at which the circle of each component starts
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (j : Fin ts.length) (u : Fin D.numCrossings × Bool),
      Int.fract ((P u).2 - t₀ j) + η < 1 := by
    refine eventually_all.2 fun j => eventually_all.2 fun u => ?_
    have hcont : Continuous fun η : ℝ => Int.fract ((P u).2 - t₀ j) + η :=
      continuous_const.add continuous_id
    exact (hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by simpa using Int.fract_lt_one ((P u).2 - t₀ j))
  obtain ⟨η, hη, hη0⟩ := (hη.and self_mem_nhdsWithin).exists
  obtain ⟨φ, hφ⟩ := CircleReparam.exists_crowd
    (F := range fun x : Fin ts.length × (Fin D.numCrossings × Bool) =>
      Int.fract ((P x.2).2 - t₀ x.1) + η) (finite_range _) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨add_pos_of_nonneg_of_pos (Int.fract_nonneg _) hη0, hη x.1 x.2⟩)
  let τ : Fin L.numComponents → CircleReparam := fun i =>
    if h : ∃ j, c j = i then
      ((CircleReparam.shift (η - t₀ h.choose)).trans φ).trans (CircleReparam.shift (1 / 4))
    else .id
  let Z : Fin L.numComponents → ℝ → ℝ := fun i t =>
    3 * (k i : ℕ) + SlabLink.turnCos ((τ i).toFun t)
  have hZ : ∀ (j : Fin ts.length) u, u ∈ ts[(j : ℕ)] →
      Z (P u).1 (P u).2 = 3 * (k (c j) : ℕ) +
        SlabLink.turnCos (φ.toFun (Int.fract ((P u).2 - t₀ j) + η) + 1 / 4) := by
    intro j u hu
    have hi := (hcomp j u).1 hu
    have h : ∃ j', c j' = c j := ⟨j, rfl⟩
    simp only [Z, τ, hi, dif_pos h, hc h.choose_spec]
    have e : (P u).2 + (η - t₀ j) = Int.fract ((P u).2 - t₀ j) + η + ⌊(P u).2 - t₀ j⌋ := by
      have := Int.fract_add_floor ((P u).2 - t₀ j); linarith
    show 3 * _ + SlabLink.turnCos (φ.toFun ((P u).2 + (η - t₀ j)) + 1 / 4) = _
    rw [e, φ.map_add_int, add_right_comm]
    simpa using SlabLink.turnCos_periodic.int_mul ⌊(P u).2 - t₀ j⌋
      (φ.toFun (Int.fract ((P u).2 - t₀ j) + η) + 1 / 4)
  -- the new heights rise along the traversal
  have hrise : ts.flatten.Pairwise fun a b => Z (P a).1 (P a).2 < Z (P b).1 (P b).2 := by
    refine List.pairwise_flatten.2 ⟨fun b hb => ?_, List.pairwise_iff_getElem.2 ?_⟩
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hb
      refine (hpw ⟨m, hm⟩).imp_of_mem fun {u u'} hu hu' h => ?_
      rw [hZ ⟨m, hm⟩ u hu, hZ ⟨m, hm⟩ u' hu']
      have h₁ := hφ _ ⟨(⟨m, hm⟩, u), rfl⟩
      have h₂ := hφ _ ⟨(⟨m, hm⟩, u'), rfl⟩
      have h₃ := φ.strictMono (add_lt_add_left h η)
      simp only [mem_Ioo] at h₁ h₂
      set x := φ.toFun (Int.fract ((P u).2 - t₀ ⟨m, hm⟩) + η)
      set y := φ.toFun (Int.fract ((P u').2 - t₀ ⟨m, hm⟩) + η)
      have hcos : ∀ x : ℝ, SlabLink.turnCos (x + 1 / 4) = cos (2 * π * (3 / 4 - x)) := fun x => by
        rw [SlabLink.turnCos, ← cos_two_pi_sub]
        congr 1; ring
      rw [hcos, hcos, add_lt_add_iff_left]
      exact strictAntiOn_cos ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
        ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ (by nlinarith [pi_pos])
    · intro m m' hm hm' hlt u hu u' hu'
      rw [hZ ⟨m, hm⟩ u hu, hZ ⟨m', hm'⟩ u' hu']
      have hk' : k (c ⟨m, hm⟩) < k (c ⟨m', hm'⟩) := hk _ _ (by simpa [key, hc.extend_apply] using hlt)
      have hk'' : ((k (c ⟨m, hm⟩) : ℕ) : ℝ) + 1 ≤ (k (c ⟨m', hm'⟩) : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt hk'
      have h₁ := abs_le.1 (abs_cos_le_one
        (2 * π * (φ.toFun (Int.fract ((P u).2 - t₀ ⟨m, hm⟩) + η) + 1 / 4)))
      have h₂ := abs_le.1 (abs_cos_le_one
        (2 * π * (φ.toFun (Int.fract ((P u').2 - t₀ ⟨m', hm'⟩) + η) + 1 / 4)))
      simp only [← SlabLink.turnCos.eq_def] at h₁ h₂
      linarith
  have hlow : ∀ x, Z (P (x, !D.upperVisit x)).1 (P (x, !D.upperVisit x)).2 <
      Z (P (x, D.upperVisit x)).1 (P (x, D.upperVisit x)).2 := by
    intro x
    let Q : Fin D.numCrossings × Bool → Fin D.numCrossings × Bool → Prop := fun a b =>
      a.1 = b.1 → Z (P (a.1, !D.upperVisit a.1)).1 (P (a.1, !D.upperVisit a.1)).2 <
        Z (P (a.1, D.upperVisit a.1)).1 (P (a.1, D.upperVisit a.1)).2
    have : Std.Symm Q := ⟨fun a b h he => by
      have := h he.symm
      rwa [he] ⟩
    refine (((hrise.and hasc).and hts.nodup).imp fun {a b} ⟨⟨hz, hup⟩, hne⟩ he => ?_ :
      ts.flatten.Pairwise Q).forall (hts.complete (x, false)) (hts.complete (x, true))
        (by simp) rfl
    obtain ⟨d, s⟩ := a
    obtain ⟨d', s'⟩ := b
    obtain rfl : d = d' := he
    obtain rfl : D.upperVisit d = s' := hup rfl (Finset.mem_univ _)
    obtain rfl : s = !D.upperVisit d := Bool.eq_not.2 fun h => hne (Prod.ext rfl h)
    exact hz
  have hord : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.curve p.1 p.2 2 < L.curve q.1 q.2 2 →
        Z p.1 p.2 < Z q.1 q.2 := by
    intro p q hp hq hpq hlt
    have hne : p ≠ q := by rintro rfl; exact lt_irrefl _ hlt
    obtain ⟨w, rfl⟩ : p ∈ range P := by
      refine (hrange p).2 ⟨hp, q, hq, fun ⟨h, k, hk⟩ => hne ?_, hpq.symm⟩
      exact Prod.ext h.symm (by
        rw [← Int.fract_eq_self.2 hp, ← Int.fract_eq_self.2 hq, hk, Int.fract_add_intCast])
    obtain ⟨x, s⟩ := w
    obtain rfl : q = P (x, !s) := by
      rcases hD.1.double (P (x, s)) q (P (x, !s)) hp hq (hmem _) hpq (hpartner _) with h | h | h
      · exact absurd h hne
      · exact absurd (congrArg Prod.snd (hinj h)) (by simp)
      · exact h
    obtain rfl : s = !D.upperVisit x := by
      by_contra hs
      obtain rfl : s = D.upperVisit x := not_ne_iff.1 fun h => hs (Bool.eq_not.2 h)
      exact lt_asymm hlt (hupper x)
    simpa using hlow x
  obtain ⟨L₁, h₁, e₁, hL₁⟩ := Link.exists_isIsotopic_height hD.1
    (f := Z) (fun i => contDiff_const.add (SlabLink.contDiff_turnCos.comp (τ i).smooth))
    (fun i t => by simp [Z, (τ i).map_add_one, SlabLink.turnCos_periodic _]) hord
  obtain ⟨L₂, h₂, e₂, hL₂⟩ := L₁.exists_isIsotopic_reparam fun j => (τ (e₁.symm j)).symm
  obtain ⟨e, he⟩ : ∃ e : Fin L₂.numComponents ≃ Fin L.numComponents,
      e = e₂.symm.trans e₁.symm := ⟨_, rfl⟩
  have hn : L₂.numComponents = L.numComponents := (h₁.trans h₂).numComponents_eq.symm
  have h₃ := SlabLink.isIsotopic_unlink L₂ ((e.trans k).trans (finCongr hn.symm)) fun j t => by
    rw [show L₂.curve j t = L₂.curve (e₂ (e₂.symm j)) t by simp, hL₂,
      show e₂.symm j = e₁ (e₁.symm (e₂.symm j)) by simp, hL₁]
    simp [Z, he]
    exact congrArg SlabLink.turnCos ((τ _).toFun_symm t)
  rw [hn] at h₃
  exact ((h₁.trans h₂).trans h₃).isIsotopicUnoriented

end LinkDiagram

end Canon
