import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.LegsTraced
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureArcs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Block

/-!
# The meridian and the caps of a pair traced

Above the last step a link whose points are those of the arches and of the meridians traces the
word that puts a meridian round the left bundle of a pair and closes the pair by nested caps: the
meridian passes under the bundle below the middle of its disc and over it above. The bundles have
`n` strands at places `D` in the disc.

## Main definitions

* `Canon.ChainMail.meridianPath`, `Canon.ChainMail.crossingAngle`;
* `Canon.ChainMail.pairCrossings`: the crossings of a pair;
* `Canon.ChainMail.nestedCaps`: the slices that close a row of ends by nested caps.

## Main results

* `Canon.ChainMail.traced_meridian`, `Canon.ChainMail.traced_pair`;
* `Canon.ChainMail.exists_mem_pairCrossings`, `Canon.ChainMail.pairCrossings_nodup`.
-/

noncomputable section

namespace Canon.ChainMail

open Set Real SlicedTangle

universe u v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {β : Type u} [DecidableEq β] {n : ℕ} (D : Fin n → ℝ × ℝ) (L L' : List β)

/-- The meridian of the pair whose left end is the entry `x`, run in its direction. -/
def meridianPath (x : β) (s : ℝ) : E := pairMeridian L' (L'.idxOf x) (-s)

/-- The angle at which the meridian meets the strand `m` of the bundle it rings. -/
def crossingAngle (m : Fin n) : ℝ := meetingAngle (D m).1

/-- The height at which the meridian at the angle `θ` stands. -/
def meridianHeight (θ : ℝ) : ℝ := joinHeight L' + 3 / 40 * sin θ / 4

/-- The point of the strand `m` of `x` where the meridian at the angle `θ` meets it. -/
def ringedPoint (x : β) (θ : ℝ) (m : Fin n) : E := legStrand D L L' x m (meridianHeight L' θ)

/-- The crossings of a pair: the bundle over the meridian below, under it above. -/
def pairCrossings (x : β) : List (E × E) :=
  braidCrossings true (List.finRange n) [()]
      (fun m _ => ringedPoint D L L' x (-crossingAngle D m) m)
      (fun m _ => meridianPath L' x (crossingAngle D m)) ++
    braidCrossings true [()] (List.finRange n) (fun _ m => meridianPath L' x (-crossingAngle D m))
      (fun _ m => ringedPoint D L L' x (crossingAngle D m) m)

/-- The slices of nested caps over a row of ends and its mirror image, the ends given from the
innermost one out. -/
def nestedCaps {κ : Type v} : List (TangleEnd κ) → List (Slice κ (NoCoupon κ))
  | [] => []
  | a :: r => ⟨r.reverse, .cap a, r.map TangleEnd.flip⟩ :: nestedCaps r

variable {D L L'}

theorem crossingAngle_props (hD : IsStrandPlacement D) :
    (∀ m, crossingAngle D m ∈ Ioo 0 π ∧ 0 < sin (crossingAngle D m) ∧
      3 / 40 * cos (crossingAngle D m) = (D m).1) ∧ StrictAnti (crossingAngle D) := by
  have hm := fun m => meetingAngle_mem (hD.abs_le m).1
  refine ⟨fun m => ⟨hm m, sin_pos_of_pos_of_lt_pi (hm m).1 (hm m).2,
    (cos_eq_iff_meetingAngle (hD.abs_le m).1
      ⟨by linarith [(hm m).1, pi_pos], (hm m).2.le⟩).2 (.inl rfl)⟩, fun i j hij => ?_⟩
  exact strictAntiOn_meetingAngle (abs_le.1 (hD.abs_le i).1)
    (abs_le.1 (hD.abs_le j).1) (hD.strictMono hij)

theorem meridianPath_periodic (x : β) : Function.Periodic (meridianPath L' x) (2 * π) := fun s => by
  simp only [meridianPath]
  rw [show -(s + 2 * π) = -s - 2 * π by ring, (pairMeridian_periodic _).sub_eq]

theorem groundPoint_meridianPath (x : β) (s : ℝ) :
    groundPoint (meridianPath L' x s) = meridianShadow L' (L'.idxOf x) (-s) := by
  rw [meridianShadow_eq]
  rfl

theorem groundPoint_archStrand (x : β) (m : Fin n) (t : ℝ) :
    groundPoint (archStrand D L' x m t) = archShadow (archCentre (L'.idxOf x)) (archHeight L')
      (archRadius (L'.idxOf x) (D m).1) t := by
  rw [archShadow_eq _ _ _ (D m).2]
  rfl

omit [DecidableEq β] in
theorem meridianHeight_mem (θ : ℝ) :
    meridianHeight L' θ ∈ Icc (stepStart L'.length + 3 / 4) (stepStart L'.length + 5 / 4) := by
  simp only [meridianHeight, joinHeight]
  constructor <;> linarith [sin_le_one θ, neg_one_le_sin θ]

omit [DecidableEq β] in
theorem meridianShadow_snd (p : ℕ) (θ : ℝ) :
    (meridianShadow L' p θ).2 = meridianHeight L' θ := rfl

variable (hD : IsStrandPlacement D) (hp : L.Perm L')
include hp

theorem groundPoint_legStrand_final (x : β) (m : Fin n) {h : ℝ} (hh : stepStart L'.length ≤ h) :
    groundPoint (legStrand D L L' x m h) = (16 * (L'.idxOf x : ℝ) + (D m).1, h) ∧
      legStrand D L L' x m h 2 = (D m).2 := by
  rw [legStrand, legPoint_final hp x hh]
  simp [groundPoint]

theorem hasDerivAt_groundPoint_final (x : β) (m : Fin n) {h : ℝ} (hh : stepStart L'.length < h) :
    HasDerivAt (fun s => groundPoint (legStrand D L L' x m s)) ((0 : ℝ), (1 : ℝ)) h := by
  refine ((hasDerivAt_const h (16 * (L'.idxOf x : ℝ) + (D m).1)).prodMk
    (hasDerivAt_id' h)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hh] with s hs
  exact (groundPoint_legStrand_final hp x m hs.le).1

variable (hn : L'.Nodup) {K : Link}
  (hhigh : ∀ q ∈ K.image, stepStart L'.length ≤ (groundPoint q).2 →
    ∃ x ∈ L, L'.idxOf x % 2 = 0 ∧
      ((∃ m t, q = archStrand D L' x m t) ∨ ∃ θ, q = pairMeridian L' (L'.idxOf x) θ))
include hD hn hhigh

omit hp hn in
/-- High on an arch only the meetings with the meridian of its pair are double points. -/
theorem isSimplePoint_archStrand {x : β} (hx : x ∈ L') (hx2 : L'.idxOf x % 2 = 0) (m : Fin n)
    {t : ℝ} (ht : stepStart L'.length ≤ (groundPoint (archStrand D L' x m t)).2)
    (hne : ∀ θ, 3 / 40 * cos θ = (D m).1 →
      t ≠ meridianArchParameter L' (L'.idxOf x) (D m).1 θ) :
    K.IsSimplePoint (archStrand D L' x m t) := by
  refine Link.isSimplePoint_of_forall fun q hq eq => ?_
  obtain ⟨y, -, hy2, h | h⟩ := hhigh q hq (eq ▸ ht)
  · obtain ⟨m', t', rfl⟩ := h
    rw [groundPoint_archStrand, groundPoint_archStrand] at eq
    obtain ⟨hpq, hr, rfl⟩ :=
      (archShadow_eq_iff (hD.abs_fst_le _) (hD.abs_fst_le _)).1 eq
    have hidx : L'.idxOf x = L'.idxOf y := by omega
    obtain rfl : x = y := (List.idxOf_inj hx).1 hidx
    obtain rfl : m' = m := hD.strictMono.injective (by
      simp only [archRadius, if_pos hx2] at hr
      show (D m').1 = (D m).1
      linarith)
    rfl
  · obtain ⟨θ, rfl⟩ := h
    rw [groundPoint_archStrand, show groundPoint (pairMeridian L' (L'.idxOf y) θ) =
      meridianShadow L' (L'.idxOf y) θ by rw [meridianShadow_eq]; rfl] at eq
    obtain ⟨-, hc, ht'⟩ :=
      (archShadow_eq_meridianShadow_iff L' hy2 (hD.abs_fst_le m)).1 eq.symm
    rw [if_pos hx2] at hc
    exact absurd ht' (hne θ hc)

omit hp hn in
/-- A meridian is simple but at its meetings with the bundle it rings. -/
theorem isSimplePoint_meridianPath {x : β} (hx2 : L'.idxOf x % 2 = 0) {s : ℝ}
    (hne : ∀ m, 3 / 40 * cos s ≠ (D m).1) :
    K.IsSimplePoint (meridianPath L' x s) := by
  refine Link.isSimplePoint_of_forall fun q hq eq => ?_
  have hh : stepStart L'.length ≤ (groundPoint (meridianPath L' x s)).2 := by
    rw [groundPoint_meridianPath, meridianShadow_snd]
    linarith [(meridianHeight_mem (L' := L') (-s)).1]
  obtain ⟨y, -, hy2, h | h⟩ := hhigh q hq (eq ▸ hh)
  · obtain ⟨m, t, rfl⟩ := h
    rw [groundPoint_meridianPath, groundPoint_archStrand] at eq
    obtain ⟨-, hc, -⟩ :=
      (archShadow_eq_meridianShadow_iff L' hx2 (hD.abs_fst_le m)).1 eq
    rw [if_pos hy2, cos_neg] at hc
    exact absurd hc (hne m)
  · obtain ⟨θ, rfl⟩ := h
    rw [groundPoint_meridianPath, show groundPoint (pairMeridian L' (L'.idxOf y) θ) =
      meridianShadow L' (L'.idxOf y) θ by rw [meridianShadow_eq]; rfl] at eq
    obtain ⟨e, k, hk⟩ := (meridianShadow_eq_iff L').1 eq
    rw [meridianPath, hk, e]
    exact ((pairMeridian_periodic (L'.idxOf x)).int_mul k θ).symm

omit hn in
/-- High on a leg only the two meetings with the meridian round it are double points. -/
theorem isSimplePoint_leg_high {z : β} (hz : z ∈ L') {m : Fin n} {h : ℝ}
    (h₀ : stepStart L'.length ≤ h)
    (h₁ : h ≤ archHeight L' - archRadius (L'.idxOf z) (D m).1)
    (hmate : L'.idxOf z % 2 = 1 → ∃ x ∈ L', L'.idxOf z = L'.idxOf x + 1)
    (hne : L'.idxOf z % 2 = 0 → h ≠ meridianHeight L' (crossingAngle D m) ∧
      h ≠ meridianHeight L' (-crossingAngle D m)) :
    K.IsSimplePoint (legStrand D L L' z m h) := by
  have hu := hD.abs_fst_le m
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf z) hu
  have e := legStrand_eq_archStrand hD hp z m h₀ h₁
  have hg : (groundPoint (legStrand D L L' z m h)).2 = h := by
    rw [(groundPoint_legStrand_final hp z m h₀).1]
  rcases Nat.mod_two_eq_zero_or_one (L'.idxOf z) with hz2 | hz2
  · rw [e, if_pos hz2]
    refine isSimplePoint_archStrand hD hhigh hz hz2 m ?_ fun θ hc ht => ?_
    · rw [if_pos hz2] at e
      rw [← e, hg]
      exact h₀
    · have hh : h = meridianHeight L' θ := by
        simp only [meridianArchParameter] at ht
        field_simp at ht
        simp only [meridianHeight]
        linarith
      have hθ : 3 / 40 * cos θ = (D m).1 := hc
      obtain ⟨θ', hθ', hsame⟩ := ((pairMeridian_periodic (L' := L') (L'.idxOf z))).exists_mem_Ioc
        (by linarith [pi_pos] : (0 : ℝ) < 2 * π) θ (-π)
      have hval : meridianShadow L' (L'.idxOf z) θ = meridianShadow L' (L'.idxOf z) θ' := by
        rw [meridianShadow_eq, meridianShadow_eq, hsame]
      have hsin : meridianHeight L' θ = meridianHeight L' θ' := congrArg Prod.snd hval
      have hcos : 3 / 40 * cos θ' = (D m).1 := by
        have := congrArg Prod.fst hval
        simp only [meridianShadow] at this
        linarith
      rcases (cos_eq_iff_meetingAngle (hD.abs_le m).1
        ⟨hθ'.1, by linarith [hθ'.2]⟩).1 hcos with rfl | rfl
      exacts [(hne hz2).1 (hh.trans hsin), (hne hz2).2 (hh.trans hsin)]
  · obtain ⟨x, hx, hxz⟩ := hmate hz2
    have hx2 : L'.idxOf x % 2 = 0 := by omega
    have hz2' : L'.idxOf z % 2 ≠ 0 := by omega
    have hr : (archHeight L' - h) / archRadius (L'.idxOf z) (D m).1 ≥ 1 :=
      (one_le_div (by linarith)).2 (by linarith)
    rw [e, if_neg hz2', one_mul, ← Fin.rev_rev m, archStrand_mirror hD hx2 hxz m.rev]
    rw [Fin.rev_rev]
    refine isSimplePoint_archStrand hD hhigh hx hx2 m.rev ?_ fun θ _ ht => ?_
    · have := congrArg (fun q => (groundPoint q).2) e
      simp only [if_neg hz2', one_mul] at this
      rw [hg, ← Fin.rev_rev m, archStrand_mirror hD hx2 hxz m.rev, Fin.rev_rev] at this
      rw [← this]
      exact h₀
    · linarith [meridianArchParameter_lt_neg_one L' (L'.idxOf x) (hD.abs_fst_le m.rev) θ]

variable (hfib : ∀ a : β × Fin n, a.1 ∈ L → ∀ h ∈ Icc (25 : ℝ) (stepStart L'.length),
    ∀ q ∈ K.image, groundPoint q = groundPoint (legStrand D L L' a.1 a.2 h) →
      ∃ b : β × Fin n, b.1 ∈ L ∧ q = legStrand D L L' b.1 b.2 h)
include hfib

/-- Above the last line a leg is simple but at its meetings with the meridian. -/
theorem isSimplePoint_leg_top {z : β} (hz : z ∈ L') {m : Fin n} {h : ℝ}
    (h₀ : lineHeight L L' L'.length z < h)
    (h₁ : h ≤ archHeight L' - archRadius (L'.idxOf z) (D m).1)
    (hmate : L'.idxOf z % 2 = 1 → ∃ x ∈ L', L'.idxOf z = L'.idxOf x + 1)
    (hne : L'.idxOf z % 2 = 0 → h ≠ meridianHeight L' (crossingAngle D m) ∧
      h ≠ meridianHeight L' (-crossingAngle D m)) :
    K.IsSimplePoint (legStrand D L L' z m h) := by
  rcases le_or_gt (stepStart L'.length) h with hh | hh
  · exact isSimplePoint_leg_high hD hp hhigh hz hh h₁ hmate hne
  · exact isSimplePoint_above_line hD hp hn hfib le_rfl (a := (z, m)) (hp.mem_iff.2 hz) h₀ hh.le

variable {x y : β} (hx : x ∈ L') (hy : y ∈ L') (hx2 : L'.idxOf x % 2 = 0)
  (hxy : L'.idxOf y = L'.idxOf x + 1) {d d' : Fin n → Bool}
  (hleft : ∀ m, K.Follows (d m) (legStrand D L L' x m)
    (Ico 25 (archHeight L' - archRadius (L'.idxOf x) (D m).1)))
  (hright : ∀ m, K.Follows (d' m) (legStrand D L L' y m)
    (Ico 25 (archHeight L' - archRadius (L'.idxOf y) (D m).1)))
  (hrev : ∀ m, d' m.rev = !d m)
  (harch : ∀ m, K.Follows (d m) (archStrand D L' x m) (Ioo (-3 / 2) (3 / 2)))
  (hmer : K.Follows true (meridianPath L' x) univ)
include hx hy hx2 hxy hleft hright hrev harch hmer

omit hmer in
/-- The cap over a strand of the left bundle: from above its meridian over the arch down to the
last line of the right bundle. -/
theorem dirLeads_over (m : Fin n) :
    K.DirLeads (d m) (legStrand D L L' x m (stepStart L'.length + 3 / 2))
      (linePoint D L L' L'.length (y, m.rev)) := by
  have hy2 : L'.idxOf y % 2 ≠ 0 := by omega
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)
  set r := archRadius (L'.idxOf x) (D m).1 with hr
  have er : archRadius (L'.idxOf y) (D m.rev).1 = r := by
    rw [hr, archRadius, archRadius, if_neg hy2, if_pos hx2, hD.rev m, sub_eq_add_neg]
  have hA := twentyFive_le_stepStart L'.length
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  -- the leg meets the arch at the parameters ±5/4
  have eL : legStrand D L L' x m (archHeight L' - 5 / 4 * r) = archStrand D L' x m (-(5 / 4)) := by
    rw [legStrand_eq_archStrand hD hp x m (by linarith) (by linarith), if_pos hx2, ← hr]
    congr 1
    field_simp
    ring
  have eR : legStrand D L L' y m.rev (archHeight L' - 5 / 4 * r) = archStrand D L' x m (5 / 4) := by
    rw [legStrand_eq_archStrand hD hp y m.rev (by linarith) (by linarith), if_neg hy2, er,
      archStrand_mirror hD hx2 hxy]
    congr 1
    field_simp
    ring
  have sL : K.IsSimplePoint (legStrand D L L' x m (archHeight L' - 5 / 4 * r)) := by
    refine isSimplePoint_leg_high hD hp hhigh hx (by linarith) (by linarith) (by omega)
      fun _ => ⟨?_, ?_⟩ <;> intro e
    · linarith [(meridianHeight_mem (L' := L') (crossingAngle D m)).2]
    · linarith [(meridianHeight_mem (L' := L') (-crossingAngle D m)).2]
  have sR : K.IsSimplePoint (legStrand D L L' y m.rev (archHeight L' - 5 / 4 * r)) :=
    isSimplePoint_leg_high hD hp hhigh hy (by linarith) (by rw [er]; linarith)
      (fun _ => ⟨x, hx, hxy⟩) fun h => absurd h hy2
  have d₁ := (hleft m).dirLeads (a := stepStart L'.length + 3 / 2)
    (b := archHeight L' - 5 / 4 * r) (by linarith)
    (fun s hs => ⟨by linarith [hs.1], by rw [← hr]; linarith [hs.2]⟩) fun s hs => by
      refine isSimplePoint_leg_high hD hp hhigh hx (by linarith [hs.1]) (by linarith [hs.2])
        (by omega) fun _ => ⟨?_, ?_⟩ <;> intro e
      · linarith [(meridianHeight_mem (L' := L') (crossingAngle D m)).2, hs.1]
      · linarith [(meridianHeight_mem (L' := L') (-crossingAngle D m)).2, hs.1]
  have d₂ := (harch m).dirLeads (a := -(5 / 4)) (b := 5 / 4) (by norm_num)
    (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) fun s hs => by
      have hlow : stepStart L'.length + 3 / 2 < (groundPoint (archStrand D L' x m s)).2 := by
        rw [groundPoint_archStrand]
        show _ < archHeight L' + archRadius (L'.idxOf x) (D m).1 * archRise s
        rw [← hr]
        rcases le_or_gt |s| 1 with h | h
        · nlinarith [neg_one_le_archRise h]
        · rcases lt_abs.1 h with h | h
          · rw [archRise_of_one_le h.le]; nlinarith [hs.2]
          · rw [archRise_of_le_neg_one (by linarith)]; nlinarith [hs.1]
      refine isSimplePoint_archStrand hD hhigh hx hx2 m (by linarith) fun θ hc e => ?_
      have := congrArg (fun q => (groundPoint q).2) (rfl : archStrand D L' x m s = _)
      rw [e, groundPoint_archStrand] at hlow
      have := (archShadow_eq_meridianShadow_iff L' hx2 (hD.abs_fst_le m)).2
        ⟨rfl, by rwa [if_pos hx2], rfl⟩
      rw [this, meridianShadow_snd] at hlow
      linarith [(meridianHeight_mem (L' := L') θ).2]
  have hlh := lineHeight_le (L := L) (L' := L') L'.length y
  have d₃ := ((hright m.rev).dirLeads (a := lineHeight L L' L'.length y)
    (b := archHeight L' - 5 / 4 * r) (by linarith)
    (fun s hs => ⟨by linarith [hs.1], by rw [er]; linarith [hs.2]⟩) fun s hs =>
      isSimplePoint_leg_top hD hp hn hhigh hfib hy hs.1 (by rw [er]; linarith [hs.2])
        (fun _ => ⟨x, hx, hxy⟩) fun h => absurd h hy2).symm
  rw [show (!d' m.rev) = d m by rw [hrev, Bool.not_not]] at d₃
  rw [eR] at d₃ sR
  rw [eL] at d₁ sL
  exact (d₁.trans d₂ sL).trans d₃ sR

variable {κ : Type v}

omit hy hxy hright hrev harch in
/-- The meridian word round the left bundle. -/
theorem traced_meridian [NeZero n] {s : List (TangleEnd κ)} {e : Fin n → TangleEnd κ}
    (hs : (List.finRange n).map e = s) (he : ∀ m, (e m).2 = d m) (δ : κ) :
    Traced K (meridian (Coupon := NoCoupon κ) s δ).slices
      ((List.finRange n).map fun m => linePoint D L L' L'.length (x, m))
      ((List.finRange n).map fun m => legStrand D L L' x m (stepStart L'.length + 3 / 2))
      (pairCrossings D L L' x) := by
  subst hs
  set S := List.finRange n with hSdef
  have hS : S ≠ [] := by simpa [hSdef] using NeZero.ne n
  have hSlt : S.Pairwise (· < ·) := List.pairwise_lt_finRange n
  obtain ⟨hφ, hanti⟩ := crossingAngle_props hD
  have hxL : x ∈ L := hp.mem_iff.2 hx
  set a := meetingAngle (1 / 16) / 2 with ha
  have h16 : meetingAngle (1 / 16) ∈ Ioo 0 π := meetingAngle_mem (by norm_num)
  have ha0 : 0 < a ∧ ∀ m, a < crossingAngle D m := by
    refine ⟨by linarith [h16.1], fun m => ?_⟩
    have hm := abs_le.1 (hD.abs_le m).1
    have : meetingAngle (1 / 16) ≤ crossingAngle D m :=
      strictAntiOn_meetingAngle.antitoneOn hm ⟨by norm_num, le_rfl⟩ hm.2
    linarith [h16.1]
  have haπ : a < π := by linarith [h16.1, h16.2, pi_pos]
  have hfree : ∀ t : ℝ, |t| < π + 1 → (∀ m, t ≠ crossingAngle D m ∧ t ≠ -crossingAngle D m) →
      -π < t → t ≤ π → K.IsSimplePoint (meridianPath L' x t) := fun t _ hne h₀ h₁ =>
    isSimplePoint_meridianPath hD hhigh hx2 fun m hc =>
      ((cos_eq_iff_meetingAngle (hD.abs_le m).1 ⟨h₀, h₁⟩).1 hc).elim (hne m).1 (hne m).2
  have hsimp : ∀ t, (t = 0 ∨ t = a ∨ t = -a ∨ t = π) →
      K.IsSimplePoint (meridianPath L' x t) := fun t ht => by
    refine hfree t ?_ (fun m => ?_) ?_ ?_
    · rcases ht with rfl | rfl | rfl | rfl <;>
        rw [abs_lt] <;> constructor <;> linarith [ha0.1, haπ, pi_pos]
    · have := ha0.2 m
      have := (hφ m).1.2
      rcases ht with rfl | rfl | rfl | rfl <;> constructor <;> intro e <;> linarith [pi_pos]
    all_goals rcases ht with rfl | rfl | rfl | rfl <;> linarith [ha0.1, haπ, pi_pos]
  have hπ : meridianPath L' x (-π) = meridianPath L' x π := by
    rw [← meridianPath_periodic x (-π), show -π + 2 * π = π by ring]
  set low := fun m => legStrand D L L' x m (stepStart L'.length + 1) with hlow
  set up := fun m => legStrand D L L' x m (stepStart L'.length + 3 / 2) with hup
  have hA := twentyFive_le_stepStart L'.length
  have hJ : joinHeight L' = stepStart L'.length + 1 := rfl
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  have mh : ∀ m, meridianHeight L' (-crossingAngle D m) < stepStart L'.length + 1 ∧
      stepStart L'.length + 1 < meridianHeight L' (crossingAngle D m) ∧
      stepStart L'.length < meridianHeight L' (-crossingAngle D m) ∧
      meridianHeight L' (crossingAngle D m) < stepStart L'.length + 3 / 2 := fun m => by
    have h₁ := (meridianHeight_mem (L' := L') (-crossingAngle D m)).1
    have h₂ := (meridianHeight_mem (L' := L') (crossingAngle D m)).2
    simp only [meridianHeight, sin_neg, hJ] at h₁ h₂ ⊢
    exact ⟨by linarith [(hφ m).2.1], by linarith [(hφ m).2.1], by linarith, by linarith⟩
  have hsLow : ∀ m, K.IsSimplePoint (low m) := fun m => by
    have := archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)
    refine isSimplePoint_leg_high hD hp hhigh hx (by linarith) (by linarith [this.2]) (by omega)
      fun _ => ⟨?_, ?_⟩ <;> intro e <;> linarith [mh m]
  have hsUp : ∀ m, K.IsSimplePoint (up m) := fun m => by
    have := archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)
    refine isSimplePoint_leg_high hD hp hhigh hx (by linarith) (by linarith [this.2]) (by omega)
      fun _ => ⟨?_, ?_⟩ <;> intro e <;> linarith [mh m]
  have hint : ∀ m, Icc (lineHeight L L' L'.length x) (stepStart L'.length + 3 / 2) ⊆
      Ico 25 (archHeight L' - archRadius (L'.idxOf x) (D m).1) := fun m t ht => by
    have hr := (archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)).2
    constructor <;> linarith [ht.1, ht.2, (lineHeight_le (L := L) (L' := L') L'.length x).2]
  -- the meridian under the bundle
  have h₁ : Traced K (SlicedTangle.braidWord true (S.map e) [(δ, true)])
      (S.map (fun m => linePoint D L L' L'.length (x, m)) ++ [meridianPath L' x a])
      ([meridianPath L' x π] ++ S.map low)
      (braidCrossings true S [()] (fun m _ => ringedPoint D L L' x (-crossingAngle D m) m)
        (fun m _ => meridianPath L' x (crossingAngle D m))) := by
    refine Traced.braidWord true e (fun _ : Unit => (δ, true)) [()]
      (ps := fun m => linePoint D L L' L'.length (x, m)) (pt := fun _ => meridianPath L' x a)
      (qs := low) S (qt := fun _ => meridianPath L' x π)
      (fun m _ => isSimplePoint_linePoint hD hp hn hfib le_rfl (a := (x, m)) hxL)
      (fun _ _ => hsimp a (by simp)) (fun m _ => ?_) (fun _ _ => ?_) fun m _ _ _ => ?_
    · rw [he]
      refine (hleft m).visits (a := lineHeight L L' L'.length x) (b := stepStart L'.length + 1)
        (fun t ht => hint m ⟨ht.1, by linarith [ht.2]⟩)
        (ts := [meridianHeight L' (-crossingAngle D m)]) (by simp) ?_ (fun t ht hne => ?_) (hsLow m)
      · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff,
          implies_true, List.Pairwise.nil, and_true]
        have := mh m
        have := (lineHeight_le (L := L) (L' := L') L'.length x).1
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
      · refine isSimplePoint_leg_top hD hp hn hhigh hfib hx ht.1 ?_ (by omega) fun _ => ⟨?_, ?_⟩
        · linarith [ht.2, (archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)).2]
        · linarith [ht.2, mh m]
        · exact fun e => hne (by simp [e])
    · show K.Visits true (meridianPath L' x a)
        (S.reverse.map fun m => meridianPath L' x (crossingAngle D m))
        (meridianPath L' x π)
      rw [show (fun m => meridianPath L' x (crossingAngle D m)) =
        meridianPath L' x ∘ crossingAngle D from rfl, ← List.map_map]
      refine hmer.visits (fun _ _ => mem_univ _) (by simpa using hS) ?_ (fun t ht hne => ?_)
        (hsimp π (by simp))
      · simp only [List.pairwise_cons, List.pairwise_append, List.pairwise_map,
          List.pairwise_reverse, List.mem_append, List.mem_map, List.mem_reverse,
          List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          List.Pairwise.nil, and_true, true_and]
        refine ⟨?_, hSlt.imp fun {i j} h => hanti h, ?_⟩
        · rintro t (⟨m, -, rfl⟩ | rfl)
          exacts [ha0.2 m, haπ]
        · rintro t ⟨m, -, rfl⟩ _ rfl
          exact (hφ m).1.2
      · refine hfree t (abs_lt.2 ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩)
          (fun m => ⟨fun e => hne ?_, by linarith [ht.1, (hφ m).1.1]⟩)
          (by linarith [ht.1, pi_pos]) ht.2.le
        subst e
        exact List.mem_map_of_mem (by simp [hSdef])
    · refine ⟨?_, ?_, ?_⟩
      · rw [groundPoint_meridianPath, ringedPoint,
          (groundPoint_legStrand_final hp x m (mh m).2.2.1.le).1]
        simp only [meridianShadow, meridianHeight, cos_neg, sin_neg, (hφ m).2.2]
      · rw [if_pos rfl, ringedPoint, (groundPoint_legStrand_final hp x m (mh m).2.2.1.le).2,
          meridianPath]
        exact (depth_lt_pairMeridian_iff L' (hD.neg m)
          (hD.sq_add_sq_le m) (by rw [cos_neg]; exact (hφ m).2.2)).2.2
            (by rw [sin_neg]; linarith [(hφ m).2.1])
      · rw [he]
        refine Link.Follows.turnsLeft (hleft m) hmer
          (hint m ⟨((lineHeight_le L'.length x).1.trans_lt (mh m).2.2.1).le,
            by linarith [mh m]⟩) (mem_univ _)
          (hasDerivAt_groundPoint_final hp x m (mh m).2.2.1)
          (by
            simp only [groundPoint_meridianPath]
            exact (hasDerivAt_meridianShadow L' _ _).scomp _ (hasDerivAt_neg _)) ?_
        simp only [Link.planeCross, sin_neg, cos_neg, Prod.smul_mk, smul_eq_mul]
        linarith [(hφ m).2.1]
  -- the meridian over the bundle
  have h₂ : Traced K (SlicedTangle.braidWord true [(δ, true)] (S.map e))
      ([meridianPath L' x π] ++ S.map low) (S.map up ++ [meridianPath L' x (-a)])
      (braidCrossings true [()] S (fun _ m => meridianPath L' x (-crossingAngle D m))
        (fun _ m => ringedPoint D L L' x (crossingAngle D m) m)) := by
    refine Traced.braidWord true (fun _ : Unit => (δ, true)) e S
      (ps := fun _ => meridianPath L' x π) (pt := low) (qs := fun _ => meridianPath L' x (-a))
      [()] (qt := up) (fun _ _ => hsimp π (by simp)) (fun m _ => hsLow m) (fun _ _ => ?_)
      (fun m _ => ?_) fun _ _ m _ => ?_
    · rw [← hπ]
      show K.Visits true (meridianPath L' x (-π))
        (S.map fun m => meridianPath L' x (-crossingAngle D m))
        (meridianPath L' x (-a))
      rw [show (fun m => meridianPath L' x (-crossingAngle D m)) =
        meridianPath L' x ∘ fun m => -crossingAngle D m from rfl, ← List.map_map]
      refine hmer.visits (fun _ _ => mem_univ _) (by simpa using hS) ?_ (fun t ht hne => ?_)
        (hsimp (-a) (by simp))
      · simp only [List.pairwise_cons, List.pairwise_append, List.pairwise_map,
          List.mem_append, List.mem_map, List.mem_singleton, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, true_and]
        refine ⟨?_, hSlt.imp fun {i j} h => neg_lt_neg (hanti h), ?_⟩
        · rintro t (⟨m, -, rfl⟩ | rfl)
          exacts [neg_lt_neg (hφ m).1.2, neg_lt_neg haπ]
        · rintro t ⟨m, -, rfl⟩ _ rfl
          exact neg_lt_neg (ha0.2 m)
      · refine hfree t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2, pi_pos, ha0.1]⟩)
          (fun m => ⟨by linarith [ht.2, (hφ m).1.1, ha0.1], fun e => hne ?_⟩)
          (by linarith [ht.1]) (by linarith [ht.2, pi_pos, ha0.1])
        subst e
        exact List.mem_map.2 ⟨m, by simp [hSdef], rfl⟩
    · rw [he]
      refine (hleft m).visits (a := stepStart L'.length + 1) (b := stepStart L'.length + 3 / 2)
        (fun t ht => hint m ⟨by linarith [ht.1, (lineHeight_le (L := L) (L' := L') L'.length x).1],
          ht.2⟩) (ts := [meridianHeight L' (crossingAngle D m)]) (by simp) ?_ (fun t ht hne => ?_)
        (hsUp m)
      · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff,
          implies_true, List.Pairwise.nil, and_true]
        have := mh m
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
      · refine isSimplePoint_leg_high hD hp hhigh hx (by linarith [ht.1]) ?_ (by omega)
          fun _ => ⟨fun e => hne (by simp [e]), by linarith [ht.1, mh m]⟩
        linarith [ht.2, (archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)).2]
    · have hh : stepStart L'.length < meridianHeight L' (crossingAngle D m) := by linarith [mh m]
      refine ⟨?_, ?_, ?_⟩
      · rw [groundPoint_meridianPath, neg_neg, ringedPoint,
          (groundPoint_legStrand_final hp x m hh.le).1]
        simp only [meridianShadow, meridianHeight, (hφ m).2.2]
      · rw [if_pos rfl, ringedPoint, (groundPoint_legStrand_final hp x m hh.le).2, meridianPath,
          neg_neg]
        exact (depth_lt_pairMeridian_iff L' (hD.neg m)
          (hD.sq_add_sq_le m) (hφ m).2.2).1.2 (hφ m).2.1
      · rw [he]
        refine Link.Follows.turnsLeft hmer (hleft m) (mem_univ _)
          (hint m ⟨((lineHeight_le L'.length x).1.trans_lt hh).le, by linarith [mh m]⟩)
          (by
            simp only [groundPoint_meridianPath]
            exact (hasDerivAt_meridianShadow L' _ _).scomp _ (hasDerivAt_neg _))
          (hasDerivAt_groundPoint_final hp x m hh) ?_
        simp only [Link.planeCross, neg_neg, Prod.smul_mk, smul_eq_mul]
        linarith [(hφ m).2.1]
  have hline : ∀ p ∈ S.map (fun m => linePoint D L L' L'.length (x, m)), K.IsSimplePoint p := by
    simp only [List.mem_map]
    rintro p ⟨m, -, rfl⟩
    exact isSimplePoint_linePoint hD hp hn hfib le_rfl (a := (x, m)) hxL
  have hUp : ∀ p ∈ S.map up, K.IsSimplePoint p := by
    simp only [List.mem_map]
    rintro p ⟨m, -, rfl⟩
    exact hsUp m
  have hlead : ∀ b c, b < c → (-a ≤ b ∧ c ≤ a) →
      K.DirLeads true (meridianPath L' x b) (meridianPath L' x c) := fun b c hbc h =>
    hmer.dirLeads hbc (fun _ _ => mem_univ _) fun t ht => by
      refine hfree t (abs_lt.2 ⟨?_, ?_⟩) (fun m => ⟨?_, ?_⟩) ?_ ?_ <;>
        first
          | linarith [ht.1, ht.2, h.1, h.2, ha0.1, haπ, pi_pos]
          | (intro e; linarith [ht.1, ht.2, h.1, h.2, ha0.2 m])
  have hne : ∀ b c, b ≠ c → (-a ≤ b ∧ b ≤ a ∧ -a ≤ c ∧ c ≤ a) →
      meridianPath L' x b ≠ meridianPath L' x c := fun b c hbc h e => by
    obtain ⟨-, k, hk⟩ := pairMeridian_inj e
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      linarith [mul_le_mul_of_nonneg_right hk1 (by linarith [pi_pos] : (0 : ℝ) ≤ 2 * π),
        h.1, h.2.1, h.2.2.1, h.2.2.2, haπ]
    · simp at hk
      exact hbc (by linarith)
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith [mul_le_mul_of_nonneg_right hk1 (by linarith [pi_pos] : (0 : ℝ) ≤ 2 * π),
        h.1, h.2.1, h.2.2.1, h.2.2.2, haπ]
  -- the minimum and the maximum
  have c₁ : TracedSlice K ⟨S.map e, .cup (δ, true), []⟩
      (S.map fun m => linePoint D L L' L'.length (x, m))
      (S.map (fun m => linePoint D L L' L'.length (x, m)) ++
        [meridianPath L' x a, meridianPath L' x 0]) [] := by
    refine ⟨fun p hp' => ?_, S.map (fun m => linePoint D L L' L'.length (x, m)), [], [],
      S.map (fun m => linePoint D L L' L'.length (x, m)),
      [meridianPath L' x a, meridianPath L' x 0], [], by simp, by simp,
      TracedStrands.refl (by simp), .nil, _, _, rfl, rfl, rfl, hne _ _ ha0.1.ne' (by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [ha0.1]), ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with hp' | hp' | rfl | rfl
      exacts [hline p hp', hline p hp', hsimp a (by simp), hsimp 0 (by simp)]
    · exact hlead 0 a ha0.1 ⟨by linarith [ha0.1], le_rfl⟩
  have c₂ : TracedSlice K ⟨S.map e, .cap (δ, true), []⟩
      (S.map up ++ [meridianPath L' x (-a), meridianPath L' x 0]) (S.map up) [] := by
    refine ⟨fun p hp' => ?_, S.map up, [meridianPath L' x (-a), meridianPath L' x 0], [],
      S.map up, [], [], by simp, by simp, TracedStrands.refl (by simp), .nil, _, _, rfl, rfl, rfl,
      hne _ _ (by linarith [ha0.1]) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [ha0.1]), ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with (hp' | rfl | rfl) | hp'
      exacts [hUp p hp', hsimp (-a) (by simp), hsimp 0 (by simp), hUp p hp']
    · exact hlead (-a) 0 (by linarith [ha0.1]) ⟨le_rfl, ha0.1.le⟩
  have hw := fun {w P Q X} (h : Traced K (κ := κ) w P Q X) =>
    h.whisker (l := []) (r := [(δ, false)]) (Pl := []) (Pr := [meridianPath L' x 0]) rfl rfl
      (by simp) (by simpa using hsimp 0 (by simp))
  have hm₁ := hw h₁
  have hm₂ := hw h₂
  simp only [List.nil_append, List.append_assoc, List.singleton_append] at hm₁ hm₂
  have key := Traced.cons (X := []) c₁ (hm₁.append (hm₂.append
    (Traced.cons (X := []) c₂ (.nil _))))
  simp only [List.nil_append, List.append_nil] at key
  simpa [meridian, pairCrossings, slices_comp, ofGenerator, Slice.whisker, crossBundles] using key

omit hx hy hx2 hxy hleft hright hrev harch hmer hfib hhigh hn hD hp in
/-- Nested caps are traced by paths from the ends on one side to their mirrors. -/
theorem traced_nestedCaps {ι : Type*} {e : ι → TangleEnd κ} {U P : ι → E} :
    ∀ r : List ι, (∀ i ∈ r, K.IsSimplePoint (U i) ∧ K.IsSimplePoint (P i) ∧ U i ≠ P i ∧
        K.DirLeads (e i).2 (U i) (P i)) →
      Traced K (nestedCaps (r.map e)) ((r.map U).reverse ++ r.map P) [] []
  | [], _ => .nil _
  | i :: r, h => by
    obtain ⟨hU, hP, hne, hd⟩ := h i List.mem_cons_self
    have hr := fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine Traced.cons (X := []) (Q := (r.map U).reverse ++ r.map P) ?_ (traced_nestedCaps r hr)
    refine ⟨fun p hp => ?_, (r.map U).reverse, [U i, P i], r.map P, (r.map U).reverse, [], r.map P,
      by simp, by simp, TracedStrands.refl (by simp), TracedStrands.refl (by simp),
      _, _, rfl, rfl, rfl, hne, hd⟩
    simp only [List.map_cons, List.reverse_cons, List.mem_append, List.mem_reverse, List.mem_cons,
      List.mem_map, List.not_mem_nil, or_false] at hp
    rcases hp with ((⟨j, hj, rfl⟩ | rfl) | rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    exacts [(hr j hj).1, hU, hP, (hr j hj).2.1, (hr j hj).1, (hr j hj).2.1]

/-- **The meridian and the caps of a pair are traced.** -/
theorem traced_pair [NeZero n] {e : Fin n → TangleEnd κ} (he : ∀ m, (e m).2 = d m) (δ : κ) :
    Traced K ((meridian (Coupon := NoCoupon κ) (List.ofFn e) δ).slices.map
          (Slice.whisker · [] ((List.ofFn e).reverse.map TangleEnd.flip)) ++
        nestedCaps (List.ofFn e).reverse)
      ((rowStrands [x, y]).map (linePoint D L L' L'.length)) [] (pairCrossings D L L' x) := by
  have hm := traced_meridian hD hp hn hhigh hfib hx hx2 hleft hmer (e := e) (s := List.ofFn e)
    List.ofFn_eq_map.symm he δ
  have hyL : y ∈ L := hp.mem_iff.2 hy
  set P := fun m => linePoint D L L' L'.length (y, m) with hP
  set U := fun m => legStrand D L L' x m (stepStart L'.length + 3 / 2)
  have hPs : ∀ m, K.IsSimplePoint (P m) := fun m =>
    isSimplePoint_linePoint hD hp hn hfib le_rfl (a := (y, m)) hyL
  have hA := twentyFive_le_stepStart L'.length
  have hUs : ∀ m, K.IsSimplePoint (U m) := fun m => by
    have := archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)
    have h₁ := (meridianHeight_mem (L' := L') (crossingAngle D m)).2
    have h₂ := (meridianHeight_mem (L' := L') (-crossingAngle D m)).2
    refine isSimplePoint_leg_high hD hp hhigh hx (by linarith) ?_ (by omega)
      fun _ => ⟨?_, ?_⟩
    · simp only [archHeight]; linarith [this.2]
    all_goals intro e; linarith
  have hd := fun m =>
    dirLeads_over hD hp hn hhigh hfib hx hy hx2 hxy hleft hright hrev harch m
  have hne : ∀ m, U m ≠ P m.rev := fun m e => by
    have := congrArg (fun q => q 1) e
    simp [U, P, linePoint, legStrand, legPoint] at this
    linarith [(lineHeight_le (L := L) (L' := L') L'.length y).1]
  have hc := traced_nestedCaps (K := K) (e := e) (U := U) (P := fun m => P m.rev)
    (List.finRange n).reverse fun m _ => ⟨hUs m, hPs _, hne m, by rw [he]; exact hd m⟩
  have hrev : (List.finRange n).reverse.map (fun m => P m.rev) = (List.finRange n).map P := by
    rw [List.finRange_reverse, List.map_map]
    simp [Function.comp_def]
  rw [List.map_reverse (f := U), List.reverse_reverse, hrev, List.map_reverse,
    ← List.ofFn_eq_map] at hc
  have hm' := hm.whisker (l := []) (r := (List.ofFn e).reverse.map TangleEnd.flip) (Pl := [])
    (Pr := (List.finRange n).map P) rfl (by simp) (by simp) (by simp [hPs])
  have := hm'.append (R := []) hc
  simpa [rowStrands, List.ofFn_eq_map, P, U, Function.comp_def] using this

omit hx hy hx2 hxy hleft hright hrev harch hmer hfib hn

/-- Above the last step every double point is a crossing of a pair. -/
theorem exists_mem_pairCrossings {q : E} (hq : q ∈ K.image)
    (hh : stepStart L'.length ≤ (groundPoint q).2) (hd : ¬K.IsSimplePoint q) :
    ∃ x ∈ L', L'.idxOf x % 2 = 0 ∧ ∃ z ∈ pairCrossings D L L' x, q = z.1 ∨ q = z.2 := by
  obtain ⟨hφ, -⟩ := crossingAngle_props hD
  obtain ⟨x, hx, hx2, h⟩ := hhigh q hq hh
  have hx' : x ∈ L' := hp.mem_iff.1 hx
  refine ⟨x, hx', hx2, ?_⟩
  have mem : ∀ m, ((ringedPoint D L L' x (-crossingAngle D m) m,
      meridianPath L' x (crossingAngle D m)) ∈ pairCrossings D L L' x) ∧
      ((meridianPath L' x (-crossingAngle D m), ringedPoint D L L' x (crossingAngle D m) m) ∈
        pairCrossings D L L' x) := fun m => by
    constructor
    · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, by simp, by simp⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.2
        ⟨(), by simp, List.mem_map.2 ⟨m, List.mem_finRange m, rfl⟩⟩)
  rcases h with ⟨m, t, rfl⟩ | ⟨θ, rfl⟩
  · by_contra hno
    refine hd (isSimplePoint_archStrand hD hhigh hx' hx2 m hh fun θ hc ht => hno ?_)
    obtain ⟨θ', hθ', hsame⟩ := ((pairMeridian_periodic (L' := L') (L'.idxOf x))).exists_mem_Ioc
      (by linarith [pi_pos] : (0 : ℝ) < 2 * π) θ (-π)
    have hval : meridianShadow L' (L'.idxOf x) θ = meridianShadow L' (L'.idxOf x) θ' := by
      rw [meridianShadow_eq, meridianShadow_eq, hsame]
    have hsin : meridianHeight L' θ = meridianHeight L' θ' := congrArg Prod.snd hval
    have hcos : 3 / 40 * cos θ' = (D m).1 := by
      have := congrArg Prod.fst hval
      simp only [meridianShadow] at this
      linarith
    obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) (hD.abs_fst_le m)
    have hM := meridianHeight_mem (L' := L') θ
    have e : archStrand D L' x m t = ringedPoint D L L' x θ' m := by
      rw [ringedPoint, ← hsin, legStrand_eq_archStrand hD hp x m (by linarith [hM.1])
        (by simp only [archHeight]; linarith [hM.2]), if_pos hx2, ht, meridianArchParameter]
      congr 1
      simp only [meridianHeight]
      field_simp
      ring
    rcases (cos_eq_iff_meetingAngle (hD.abs_le m).1
      ⟨hθ'.1, by linarith [hθ'.2]⟩).1 hcos with rfl | rfl
    · exact ⟨_, (mem m).2, .inr e⟩
    · exact ⟨_, (mem m).1, .inl e⟩
  · obtain ⟨θ', hθ', hsame⟩ := ((pairMeridian_periodic (L' := L') (L'.idxOf x))).exists_mem_Ioc
      (by linarith [pi_pos] : (0 : ℝ) < 2 * π) θ (-π)
    by_contra hno
    rw [hsame, show pairMeridian L' (L'.idxOf x) θ' = meridianPath L' x (-θ') by
      simp [meridianPath]] at hd hno
    refine hd (isSimplePoint_meridianPath hD hhigh hx2 fun m hc => hno ?_)
    rw [cos_neg] at hc
    rcases (cos_eq_iff_meetingAngle (hD.abs_le m).1
      ⟨hθ'.1, by linarith [hθ'.2]⟩).1 hc with rfl | rfl
    · exact ⟨_, (mem m).2, .inl rfl⟩
    · exact ⟨_, (mem m).1, .inr (by rw [neg_neg]; rfl)⟩

omit hhigh

/-- The crossings of the pairs lie over different points, above the last step. -/
theorem pairCrossings_nodup {xs : List β} (hxs : xs.Nodup)
    (hmem : ∀ x ∈ xs, x ∈ L') :
    ((xs.flatMap (pairCrossings D L L')).map fun z => groundPoint z.1).Nodup ∧
      ∀ z ∈ xs.flatMap (pairCrossings D L L'),
        stepStart L'.length < (groundPoint z.1).2 := by
  obtain ⟨hφ, hanti⟩ := crossingAngle_props hD
  have low : ∀ x m, groundPoint (ringedPoint D L L' x (-crossingAngle D m) m) =
      (16 * (L'.idxOf x : ℝ) + (D m).1, meridianHeight L' (-crossingAngle D m)) ∧
      groundPoint (meridianPath L' x (-crossingAngle D m)) =
        (16 * (L'.idxOf x : ℝ) + (D m).1, meridianHeight L' (crossingAngle D m)) := by
    intro x m
    refine ⟨(groundPoint_legStrand_final hp x m
      (by linarith [(meridianHeight_mem (L' := L') (-crossingAngle D m)).1])).1, ?_⟩
    rw [groundPoint_meridianPath, neg_neg]
    simp only [meridianShadow, meridianHeight, (hφ m).2.2]
  have key : ∀ x, (pairCrossings D L L' x).map (fun z => groundPoint z.1) =
      (List.finRange n).reverse.map (fun m => (16 * (L'.idxOf x : ℝ) + (D m).1,
        meridianHeight L' (-crossingAngle D m))) ++
      (List.finRange n).map (fun m => (16 * (L'.idxOf x : ℝ) + (D m).1,
        meridianHeight L' (crossingAngle D m))) := fun x => by
    simp [pairCrossings, braidCrossings,
      ← List.map_eq_flatMap, Function.comp_def, (low x _).1, (low x _).2]
  have hne : ∀ i j,
      meridianHeight L' (-crossingAngle D i) < meridianHeight L' (crossingAngle D j) := by
    intro i j
    simp only [meridianHeight, sin_neg]
    linarith [(hφ i).2.1, (hφ j).2.1]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun x _ => ?_, hxs.imp_of_mem fun {x x'} hx hx' hxx p hp₁ hp₂ => hxx ?_⟩
    · have hu : Function.Injective fun m => 16 * (L'.idxOf x : ℝ) + (D m).1 :=
        fun i j e => hD.strictMono.injective (by simpa using e)
      rw [key, List.nodup_append]
      refine ⟨List.Nodup.map (fun i j e => hu (congrArg Prod.fst e))
          (List.nodup_reverse.2 (List.nodup_finRange n)),
        List.Nodup.map (fun i j e => hu (congrArg Prod.fst e)) (List.nodup_finRange n), ?_⟩
      intro p hp₁ p' hp₂ e
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp₁
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp₂
      exact (hne i j).ne (congrArg Prod.snd e)
    · have fst : ∀ x, p ∈ (pairCrossings D L L' x).map (fun z => groundPoint z.1) →
          ∃ m, p.1 = 16 * (L'.idxOf x : ℝ) + (D m).1 := fun x h => by
        rw [key] at h
        rcases List.mem_append.1 h with h | h <;> obtain ⟨m, -, rfl⟩ := List.mem_map.1 h <;>
          exact ⟨m, rfl⟩
      obtain ⟨i, hi⟩ := fst x hp₁
      obtain ⟨j, hj⟩ := fst x' hp₂
      refine (List.idxOf_inj (hmem x hx)).1 ?_
      have hi' := abs_le.1 (hD.abs_fst_le i)
      have hj' := abs_le.1 (hD.abs_fst_le j)
      rcases lt_trichotomy (L'.idxOf x) (L'.idxOf x') with h | h | h
      · have : (L'.idxOf x : ℝ) + 1 ≤ L'.idxOf x' := by exact_mod_cast h
        linarith
      · exact h
      · have : (L'.idxOf x' : ℝ) + 1 ≤ L'.idxOf x := by exact_mod_cast h
        linarith
  · obtain ⟨x, -, hz⟩ := List.mem_flatMap.1 hz
    have hz' := List.mem_map_of_mem (f := fun z => groundPoint z.1) hz
    rw [key] at hz'
    rcases List.mem_append.1 hz' with h | h <;> obtain ⟨m, -, e⟩ := List.mem_map.1 h <;>
      rw [← e] <;> linarith [(meridianHeight_mem (L' := L') (-crossingAngle D m)).1,
        (meridianHeight_mem (L' := L') (crossingAngle D m)).1]

end Canon.ChainMail
