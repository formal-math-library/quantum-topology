import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CoreStack
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Handlebody
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.AnnulusCircles

/-!
# Stacks of cores are monomials of the loops in the handlebody

At the top levels the cores at the angles `0` and `1 / 2` lie in one horizontal disc of the
handlebody, as circles round the left puncture and round both, framed across in the disc. So their
class is, with no framing factor, the image of the monomial in the left and outer loops.

## Main definitions

* `Canon.PretzelTwoThree.coreDistance`

## Main results

* `Canon.PretzelTwoThree.straightClass_cores`
* `Canon.PretzelTwoThree.straightClass_coreStack`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology
open Canon.Skein (twicePuncturedDisc spaceFramedPoint)
open Canon.Skein.TwicePuncturedDisc (discModel spaceModel discToSpace discRegion spaceToDisc
  spaceFramed contMDiff_discToSpace differential_discToSpace differential_spaceToDisc
  discToSpace_spaceToDisc loopMonomial standardLoop IsDiscSpaceLink)

namespace Canon.PretzelTwoThree

/-- The distance in annulus coordinates of the core at the angle `w` and the time `θ`. -/
def coreDistance (w θ : ℝ) : ℝ := annulusRadius (-(5 / 3) * knotRadius θ * cos (2 * π * w))

variable {n : ℤ} {w θ : ℝ}

lemma cos_core (hw : w = 0 ∨ w = 1 / 2) :
    sin (2 * π * w) = 0 ∧ (cos (2 * π * w) = 1 ∨ cos (2 * π * w) = -1) := by
  rcases hw with rfl | rfl
  · simp
  · rw [show 2 * π * (1 / 2) = π by ring]
    simp

lemma knotRadius_mem_core (hθ : θ ∈ Ioo (0 : ℝ) (1 / 5)) :
    knotRadius θ ∈ Ioo (0 : ℝ) (3 / 5) := by
  have h0 : 0 < π * θ := mul_pos pi_pos hθ.1
  have h1 : π * θ < π * (1 / 5) := mul_lt_mul_of_pos_left hθ.2 pi_pos
  have h2 := pi_lt_d2
  refine ⟨mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])), ?_⟩
  have := (sin_lt h0).trans h1
  rw [knotRadius]
  linarith

lemma abs_coreHeight_lt (hθ : θ ∈ Ioo (0 : ℝ) (1 / 5)) :
    |(-(5 / 3) * knotRadius θ * cos (2 * π * w))| < 1 := by
  obtain ⟨r0, r1⟩ := knotRadius_mem_core hθ
  rw [abs_mul, abs_mul, abs_of_pos r0, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3)]
  nlinarith [abs_cos_le_one (2 * π * w), abs_nonneg (cos (2 * π * w))]

lemma coreDistance_mem (hw : w = 0 ∨ w = 1 / 2) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 5)) :
    coreDistance w θ ∈ Ioo (0 : ℝ) 1 ∧ coreDistance w θ ≠ 4 / 5 ∧
      (coreDistance w θ < 4 / 5 ↔ w = 0) := by
  obtain ⟨r0, r1⟩ := knotRadius_mem_core hθ
  have h1 := abs_coreHeight_lt (w := w) hθ
  set y := -(5 / 3) * knotRadius θ * cos (2 * π * w) with hy
  obtain ⟨y0, y1⟩ := abs_lt.1 h1
  have h5 : (0 : ℝ) < 5 + 3 * y := by linarith
  have hlt : ∀ {P : ℝ}, annulusRadius P < 4 / 5 ↔ 4 * (1 + P) / (5 + 3 * P) < 4 / 5 := Iff.rfl
  refine ⟨annulusRadius_mem ((sq_lt_one_iff_abs_lt_one y).2 h1), ?_, ?_⟩
  · rw [coreDistance, ← hy, annulusRadius, ne_eq, div_eq_iff h5.ne']
    intro e
    have e' : y = 0 := by linarith
    rw [hy] at e'
    rcases (cos_core hw).2 with c | c <;> rw [c] at e' <;> linarith
  · rw [coreDistance, ← hy, hlt, div_lt_iff₀ h5]
    rcases hw with rfl | rfl
    · simp only [hy, mul_zero, cos_zero, iff_true]
      linarith
    · rw [hy, show 2 * π * (1 / 2) = π by ring, cos_pi]
      exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by norm_num)⟩

lemma coreDistance_injOn (hw : w = 0 ∨ w = 1 / 2) :
    InjOn (coreDistance w) (Ioo (0 : ℝ) (1 / 5)) := fun θ hθ θ' hθ' e => by
  have a := abs_lt.1 (abs_coreHeight_lt (w := w) hθ)
  have a' := abs_lt.1 (abs_coreHeight_lt (w := w) hθ')
  have e' := congrArg annulusHeight e
  simp only [coreDistance, annulusHeight_annulusRadius a.1,
    annulusHeight_annulusRadius a'.1] at e'
  have hr : knotRadius θ = knotRadius θ' := by
    rcases (cos_core hw).2 with c | c <;> rw [c] at e' <;> linarith
  have hs : sin (π * θ) = sin (π * θ') := by simpa [knotRadius] using hr
  exact mul_left_cancel₀ pi_pos.ne' (strictMonoOn_sin.injOn
    ⟨by nlinarith [pi_pos, hθ.1], by nlinarith [pi_pos, hθ.2]⟩
    ⟨by nlinarith [pi_pos, hθ'.1], by nlinarith [pi_pos, hθ'.2]⟩ hs)

/-- The distance of a core changes with the time. -/
lemma exists_hasDerivAt_coreDistance (hw : w = 0 ∨ w = 1 / 2) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 5)) :
    ∃ m, m ≠ 0 ∧ HasDerivAt (coreDistance w) m θ := by
  have a := abs_lt.1 (abs_coreHeight_lt (w := w) hθ)
  have hr : HasDerivAt knotRadius (19 / 20 * (cos (π * θ) * π)) θ := by
    have h := (((hasDerivAt_id θ).const_mul π).sin).const_mul (19 / 20)
    rw [mul_one] at h
    exact h
  have hy := (hr.const_mul (-(5 / 3))).mul_const (cos (2 * π * w))
  have h5 : (5 : ℝ) + 3 * (-(5 / 3) * knotRadius θ * cos (2 * π * w)) ≠ 0 :=
    ne_of_gt (by linarith [a.1])
  have h := ((hy.const_add 1).const_mul 4).div ((hy.const_mul 3).const_add 5) h5
  refine ⟨_, ?_, h⟩
  rw [div_ne_zero_iff]
  refine ⟨?_, pow_ne_zero _ h5⟩
  have hc : cos (π * θ) ≠ 0 := (cos_pos_of_mem_Ioo
    ⟨by nlinarith [pi_pos, hθ.1], by nlinarith [pi_pos, hθ.2]⟩).ne'
  rcases (cos_core hw).2 with c | c <;> rw [c] <;> ring_nf <;>
    simp [hc, pi_ne_zero]

/-- At the top levels a core is a circle in the middle disc of the handlebody. -/
theorem straightPoint_core (hw : w = 0 ∨ w = 1 / 2) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 5)) (t : ℝ) :
    straightPoint n (t, w, θ) =
      handlebodyMap (annulusPoint (t - chordShift 0) (coreDistance w θ), 1 / 2) := by
  obtain ⟨r0, r1⟩ := knotRadius_mem_core hθ
  set r := knotRadius θ with hr
  have hq : (annulusPoint (t - chordShift 0) (coreDistance w θ), (1 / 2 : ℝ)) =
      handlebodyInv (torusVector t w r) := by
    rw [handlebodyInv_torusVector (by nlinarith), (cos_core hw).1]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      add_zero, coreDistance, annulusPoint, annulusCoord, neg_mul, ← hr]
    rw [show √(9 / 25 : ℝ) = 3 / 5 by
      rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    ring_nf
  have hside : torusVector t w r 2 ^ 2 + torusVector t w r 3 ^ 2 < 9 / 25 := by
    simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val]
    rw [show (r * cos (2 * π * w)) ^ 2 + (r * sin (2 * π * w)) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * sin_sq_add_cos_sq (2 * π * w)]
    nlinarith
  have hmem : (annulusPoint (t - chordShift 0) (coreDistance w θ), (1 / 2 : ℝ)) ∈ filledRegion :=
    discRegion_subset_filledRegion
      ⟨annulusPoint_mem (coreDistance_mem hw hθ).1 fun e =>
        absurd e (coreDistance_mem hw hθ).2.1, by norm_num⟩
  refine toSphereThree_injective (Subtype.ext ?_)
  rw [straightPoint, levelShear_top (by linarith [hθ.2]),
    coe_toSphereThree_torusPoint (knotRadius_sq_lt_one _), coe_toSphereThree_handlebodyMap hmem,
    hq, handlebodyVector_handlebodyInv (torusVector_sq (by nlinarith)) hside]

/-- The embedding of a framed point of the disc, seen in space. -/
lemma tangentMap_handlebody_spaceFramed {q : (ℝ × ℝ) × ℝ} (hq : q ∈ discRegion)
    (f : (ℝ × ℝ) × ℝ) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap discModel (𝓡 3) (handlebodyEmbedding n)
      (spaceFramed q f)) = tangentMap (𝓡 3) (𝓡 3) toSphereThree
        (spaceFramedPoint (handlebodyMap q) (fderiv ℝ handlebodyMap q f)) := by
  set x := spaceToDisc q
  have hx : discToSpace x = q := discToSpace_spaceToDisc hq
  have hs := contMDiff_handlebodyEmbedding n
  have hd1 : MDifferentiableAt spaceModel (𝓡 3) handlebodyMap (discToSpace x) := by
    rw [hx]
    exact ((contDiffAt_handlebodyMap (discRegion_subset_filledRegion hq)).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hd2 : MDifferentiableAt discModel spaceModel discToSpace x :=
    contMDiff_discToSpace.mdifferentiableAt (by simp)
  have hsp : spaceFramed q f = ⟨x, f⟩ := Bundle.TotalSpace.ext rfl
    (heq_of_eq (DFunLike.congr_fun (differential_spaceToDisc hq) f))
  rw [hsp, ← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)),
    show (Subtype.val ∘ handlebodyEmbedding n) = toSphereThree ∘ handlebodyMap ∘ discToSpace
      from rfl,
    tangentMap_comp_at _ (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (hd1.comp x hd2)]
  refine congrArg (tangentMap (𝓡 3) (𝓡 3) toSphereThree) ?_
  refine Bundle.TotalSpace.ext (congrArg handlebodyMap hx) (heq_of_eq ?_)
  show differential discModel (𝓡 3) (handlebodyMap ∘ discToSpace) x f = _
  rw [differential_comp hd1 hd2, differential_discToSpace, ContinuousLinearMap.comp_id]
  show mfderiv spaceModel (𝓡 3) handlebodyMap (discToSpace x) f = _
  rw [mfderiv_eq_fderiv, hx]
  rfl

/-- The framed point of a core is that of its circle in the disc, framed across. -/
lemma exists_coreFrame (hw : w = 0 ∨ w = 1 / 2) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 5)) :
    ∃ m : ℝ, m ≠ 0 ∧ ∀ t, tangentMap (𝓡 3) (𝓡 3) toSphereThree
        (spaceFramedPoint (straightPoint n (coreCircle w θ t))
          ((1 : ℝ) • straightField n (coreCircle w θ t))) =
      tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap discModel (𝓡 3) (handlebodyEmbedding n)
        (spaceFramed (annulusPoint (t - chordShift 0) (coreDistance w θ), (1 / 2 : ℝ))
          (m • annulusRadial (t - chordShift 0) (coreDistance w θ), (0 : ℝ)))) := by
  obtain ⟨m, hm, hd⟩ := exists_hasDerivAt_coreDistance hw hθ
  obtain ⟨hρ, h4, -⟩ := coreDistance_mem hw hθ
  refine ⟨m, hm, fun t => ?_⟩
  have hq : (annulusPoint (t - chordShift 0) (coreDistance w θ), (1 / 2 : ℝ)) ∈ discRegion :=
    ⟨annulusPoint_mem hρ fun e => absurd e h4, by norm_num⟩
  have hc : HasDerivAt
      (fun s => ((annulusPoint (t - chordShift 0) (coreDistance w s), (1 / 2 : ℝ)) : (ℝ × ℝ) × ℝ))
      (m • annulusRadial (t - chordShift 0) (coreDistance w θ), (0 : ℝ)) θ :=
    (((hasDerivAt_annulusPoint_radius _ hρ).scomp θ hd)).prodMk (hasDerivAt_const θ _)
  have h1 := ((contDiffAt_handlebodyMap (discRegion_subset_filledRegion hq)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt θ hc
  have hline : HasDerivAt (fun s => straightPoint n (t, w, s))
      (straightField n (t, w, θ)) θ :=
    (contDiff_straightPoint.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ t).prodMk ((hasDerivAt_const θ w).prodMk (hasDerivAt_id' θ)))
  have he : (fun s => straightPoint n (t, w, s)) =ᶠ[𝓝 θ]
      handlebodyMap ∘ fun s =>
        (annulusPoint (t - chordShift 0) (coreDistance w s), (1 / 2 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with s hs
    exact straightPoint_core hw hs t
  rw [tangentMap_handlebody_spaceFramed hq, coreCircle, one_smul, straightPoint_core hw hθ t,
    hline.unique (h1.congr_of_eventuallyEq he)]

variable {a b : ℕ} {τ τ' : ℕ → ℝ}

/-- Cores at distinct top times are, with no framing factor, the monomial of the left and outer
loops in the handlebody. -/
theorem straightClass_cores (hτ : InjOn τ (Iio a)) (hτ' : InjOn τ' (Iio b))
    (hmem : ∀ k < a, τ k ∈ Icc (3 / 20 : ℝ) (19 / 100))
    (hmem' : ∀ k < b, τ' k ∈ Icc (3 / 20 : ℝ) (19 / 100)) (R : Type*) [CommRing R] (A : Rˣ) :
    straightClass n R A (coreStack τ a 0 ∪ coreStack τ' 0 b) =
      SkeinModule.map R A (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
        (isOrientationPreserving_handlebodyEmbedding n) (loopMonomial R A ![a, 0, b]) := by
  set W : Fin (a + b) → ℝ := Fin.append (fun _ => 0) fun _ => 1 / 2 with hWdef
  set T : Fin (a + b) → ℝ := Fin.append (fun k => τ k) fun k => τ' k with hTdef
  have hW : ∀ i, W i = 0 ∨ W i = 1 / 2 := fun i => by
    induction i using Fin.addCases <;> simp [W]
  have hT : ∀ i, T i ∈ Ioo (0 : ℝ) (1 / 5) := fun i => by
    induction i using Fin.addCases with
    | left k =>
      simp only [T, Fin.append_left]
      exact ⟨by linarith [(hmem k k.2).1], by linarith [(hmem k k.2).2]⟩
    | right k =>
      simp only [T, Fin.append_right]
      exact ⟨by linarith [(hmem' k k.2).1], by linarith [(hmem' k k.2).2]⟩
  set ρ : Fin (a + b) → ℝ := fun i => coreDistance (W i) (T i) with hρdef
  have hinj : Injective ρ := fun i j e => by
    have hwij : W i = W j := by
      have hi := (coreDistance_mem (hW i) (hT i)).2.2
      have hj := (coreDistance_mem (hW j) (hT j)).2.2
      rcases hW i with a1 | a1 <;> rcases hW j with b1 | b1
      · rw [a1, b1]
      · exact absurd (hj.1 (lt_of_eq_of_lt e.symm (hi.2 a1))) (by rw [b1]; norm_num)
      · exact absurd (hi.1 (lt_of_eq_of_lt e (hj.2 b1))) (by rw [a1]; norm_num)
      · rw [a1, b1]
    have hT' := coreDistance_injOn (hW i) (hT i) (hT j)
      (Eq.trans e (congrArg (coreDistance · (T j)) hwij.symm))
    induction i using Fin.addCases with
    | left k =>
      induction j using Fin.addCases with
      | left l =>
        simp only [T, Fin.append_left] at hT'
        rw [Fin.ext (hτ k.2 l.2 hT')]
      | right l => simp [W] at hwij
    | right k =>
      induction j using Fin.addCases with
      | left l => simp [W] at hwij
      | right l =>
        simp only [T, Fin.append_right] at hT'
        rw [Fin.ext (hτ' k.2 l.2 hT')]
  choose m hm hframe using fun i => exists_coreFrame (n := n) (hW i) (hT i)
  obtain ⟨h, hh⟩ := exists_mk_radialCircles (ρ := ρ)
    (fun i => (coreDistance_mem (hW i) (hT i)).1) (fun i => (coreDistance_mem (hW i) (hT i)).2.1)
    hinj (chordShift 0) hm R A
  have hlink : IsStraightLink n (h.link.map (contMDiff_handlebodyEmbedding n)
      (injective_handlebodyEmbedding n)
      (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv)
      (coreStack τ a 0 ∪ coreStack τ' 0 b) := by
    have hX : coreStack τ a 0 ∪ coreStack τ' 0 b = ⋃ i, range (coreCircle (W i) (T i)) := by
      ext x
      simp only [coreStack, mem_union, mem_iUnion, Nat.not_lt_zero, IsEmpty.exists_iff,
        exists_false, or_false, false_or, exists_prop]
      constructor
      · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
        · refine ⟨Fin.castAdd b ⟨k, hk⟩, ?_⟩
          simp only [W, T, Fin.append_left]
          exact hx
        · refine ⟨Fin.natAdd a ⟨k, hk⟩, ?_⟩
          simp only [W, T, Fin.append_right]
          exact hx
      · rintro ⟨i, hx⟩
        induction i using Fin.addCases with
        | left k => exact .inl ⟨k, k.2, by simpa [W, T] using hx⟩
        | right k => exact .inr ⟨k, k.2, by simpa [W, T] using hx⟩
    rw [IsStraightLink, FramedLink.support_map, IsDiscSpaceLink.support_link, straightFrames, hX]
    simp only [image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext fun t => (hframe i t).symm)
  rw [straightClass_eq hlink,
    ← SkeinModule.map_mk _ _ (isOrientationPreserving_handlebodyEmbedding n) h.link]
  congr 1
  refine hh.trans ?_
  have hlo : ∀ i, (if ρ i < 4 / 5 then (0 : Fin 3) else 2) = if W i = 0 then 0 else 2 := fun i => by
    simp only [ρ, (coreDistance_mem (hW i) (hT i)).2.2]
  simp only [hlo]
  rw [show (fun i => SkeinAlgebra.mk Skein.TwicePuncturedDisc.orientation R A
      (standardLoop (if W i = 0 then 0 else 2)).flatLift) =
      Fin.append (fun _ : Fin a => SkeinAlgebra.mk Skein.TwicePuncturedDisc.orientation R A
        (standardLoop 0).flatLift) fun _ : Fin b =>
        SkeinAlgebra.mk Skein.TwicePuncturedDisc.orientation R A (standardLoop 2).flatLift from
      funext fun i => by induction i using Fin.addCases <;> simp [W],
    List.ofFn_fin_append, List.prod_append, List.ofFn_const, List.ofFn_const,
    List.prod_replicate, List.prod_replicate]
  simp [loopMonomial]

/-- A stack of cores at the top is the monomial of the left and outer loops. -/
theorem straightClass_coreStack (hτ : Injective τ)
    (hmem : ∀ k, τ k ∈ Icc (3 / 20 : ℝ) (19 / 100)) (a b : ℕ) (R : Type*) [CommRing R] (A : Rˣ) :
    straightClass n R A (coreStack τ a b) =
      SkeinModule.map R A (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
        (isOrientationPreserving_handlebodyEmbedding n) (loopMonomial R A ![a, 0, b]) := by
  rw [← straightClass_cores (n := n) (hτ.injOn) (hτ.injOn) (fun k _ => hmem k)
    (fun k _ => hmem k) R A]
  simp [coreStack]

end Canon.PretzelTwoThree

end
