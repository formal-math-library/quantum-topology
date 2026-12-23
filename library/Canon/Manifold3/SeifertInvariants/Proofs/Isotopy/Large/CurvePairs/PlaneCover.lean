/-
The plane less three points over a projective plane less two points.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapPolar
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.Surface.ClosedClassification
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.SphereStereo
import Canon.Manifold3.SeifertInvariants.Proofs.BaseBasis

/-!
# The plane over the projective plane

Stereographic projection carries the antipodal map of the sphere to `τ w = -1 / conj w`.  So
through it the plane less `-1, 0, 1`, read as the plane less `0, 1, 2` moved by one, doubly covers
the projective plane less the images of `0` and `1`, and these two images can be any two points.

## Main definitions

* `Manifold3.SeifertIsotopy.antipode`: the antipodal map of the sphere in the plane.
* `Manifold3.SeifertIsotopy.IsPlaneCover`: a double cover of the plane by this map.
* `Manifold3.SeifertIsotopy.deckMap`: the deck map of the punctured plane.
* `Manifold3.SeifertIsotopy.puncturedCover`: the cover of the punctured projective plane.

## Main results

* `Manifold3.SeifertIsotopy.exists_isPlaneCover`
* `Manifold3.SeifertIsotopy.IsPlaneCover.isCoveringMap_puncturedCover`
-/

open Set Function Topology Metric
open Canon.AxisPunctures (complement)
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The antipodal map of the sphere in stereographic projection. -/
def antipode (w : ℂ) : ℂ := -(conj w)⁻¹

theorem antipode_ne_zero {w : ℂ} (hw : w ≠ 0) : antipode w ≠ 0 := by
  simp [antipode, hw]

theorem antipode_antipode (w : ℂ) : antipode (antipode w) = w := by
  simp [antipode, inv_neg]

variable {B : Type*} [TopologicalSpace B]

/-- A map of the plane to a surface through which it doubly covers, along the antipodal map. -/
structure IsPlaneCover (π : C(ℂ, B)) : Prop where
  /-- The two points over a point. -/
  eq_iff : ∀ w w', π w = π w' ↔ w' = w ∨ w ≠ 0 ∧ w' = antipode w
  /-- It is a local homeomorphism. -/
  isLocalHomeomorph : IsLocalHomeomorph π
  /-- Off the images of `0` and `1` it is a covering. -/
  isCoveringMapOn : IsCoveringMapOn π {π 0, π 1}ᶜ
  /-- Every point is reached, unless it is the image of `0`. -/
  surjective : Surjective π

/-- The unit sphere of space. -/
abbrev sphereTwo : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1

/-- Stereographic coordinates on the sphere. -/
def stereoMap (w : ℂ) : sphereTwo :=
  Surface.stereo Surface.mem_sphere_iff_coord (Complex.orthonormalBasisOneI.repr w)

theorem isOpenEmbedding_stereoMap : IsOpenEmbedding stereoMap :=
  (Surface.isOpenEmbedding_stereo _).comp
    Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding

theorem stereoMap_apply (w : ℂ) :
    (stereoMap w : EuclideanSpace ℝ (Fin 3)) 0 = 2 * w.re / (Complex.normSq w + 1) ∧
    (stereoMap w : EuclideanSpace ℝ (Fin 3)) 1 = 2 * w.im / (Complex.normSq w + 1) ∧
    (stereoMap w : EuclideanSpace ℝ (Fin 3)) 2 =
      (Complex.normSq w - 1) / (Complex.normSq w + 1) := by
  simp [stereoMap, Surface.stereo, Complex.normSq_eq_norm_sq]

/-- The antipode of a point of the plane. -/
theorem stereoMap_antipode {w : ℂ} (hw : w ≠ 0) : stereoMap (antipode w) = -stereoMap w := by
  obtain ⟨a0, a1, a2⟩ := stereoMap_apply (antipode w)
  obtain ⟨b0, b1, b2⟩ := stereoMap_apply w
  have hn : Complex.normSq w ≠ 0 := fun h => hw (Complex.normSq_eq_zero.1 h)
  have hs : Complex.normSq (antipode w) = (Complex.normSq w)⁻¹ := by
    simp [antipode, Complex.normSq_neg, Complex.normSq_conj]
  have hre : (antipode w).re = -(w.re / Complex.normSq w) := by
    simp [antipode, Complex.inv_re, Complex.normSq_conj]
  have him : (antipode w).im = -(w.im / Complex.normSq w) := by
    simp [antipode, Complex.inv_im, Complex.normSq_conj]
  have h1 : Complex.normSq w + 1 ≠ 0 := by linarith [Complex.normSq_nonneg w]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  show _ = -((stereoMap w : EuclideanSpace ℝ (Fin 3)) i)
  fin_cases i
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2, b0, b1, b2, hs, hre,
    him]
  all_goals rw [show (Complex.normSq w)⁻¹ = 1 / Complex.normSq w from (one_div _).symm,
    div_add_one hn, add_comm (1 : ℝ)]
  all_goals field_simp
  all_goals ring

/-- The origin is the antipode of the pole, which is out of range. -/
theorem stereoMap_ne_neg_stereoMap_zero (w : ℂ) : stereoMap w ≠ -stereoMap 0 := fun h => by
  have h2 : (stereoMap w : EuclideanSpace ℝ (Fin 3)) 2 =
      -((stereoMap 0 : EuclideanSpace ℝ (Fin 3)) 2) :=
    congrArg (fun q : sphereTwo => (q : EuclideanSpace ℝ (Fin 3)) 2) h
  rw [(stereoMap_apply w).2.2, (stereoMap_apply 0).2.2] at h2
  simp only [map_zero, zero_sub, zero_add, div_one, neg_neg] at h2
  rw [div_eq_one_iff_eq (by linarith [Complex.normSq_nonneg w])] at h2
  linarith

/-- A point outside the range is the pole. -/
theorem eq_neg_stereoMap_zero {q : sphereTwo} (h : q ∉ range stereoMap) :
    q = -stereoMap 0 := by
  have h2 : (q : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
    by_contra hne
    obtain ⟨x, hx, -⟩ := Surface.exists_stereo_eq Surface.mem_sphere_iff_coord hne
    exact h ⟨Complex.orthonormalBasisOneI.repr.symm x, by
      rw [stereoMap, LinearIsometryEquiv.apply_symm_apply, hx]⟩
  have hs := (Surface.mem_sphere_iff_coord _).1 q.2
  rw [h2] at hs
  obtain ⟨b0, b1, b2⟩ := stereoMap_apply 0
  refine Subtype.ext (PiLp.ext fun i => ?_)
  show _ = -((stereoMap 0 : EuclideanSpace ℝ (Fin 3)) i)
  fin_cases i
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, b0, b1, b2, h2]
  all_goals norm_num
  all_goals nlinarith

/-- The pairs of the polygon with one crosscap. -/
theorem eqvGen_crosscapRel_one_iff (z w : closedBall (0 : ℂ) 1) :
    Relation.EqvGen (Surface.CrosscapRel 1) z w ↔
      z = w ∨ ‖(z : ℂ)‖ = 1 ∧ (w : ℂ) = -z := by
  have hturn : ∀ {a b}, Surface.CrosscapRel 1 a b → (b : ℂ) = -a := fun h => by
    rw [NormalSurfaces.SeifertClass.Crosscap.crosscapRel_turn h]
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel a b h =>
      obtain ⟨j, s, -, ha, -⟩ := id h
      exact Or.inr ⟨by rw [ha, Circle.norm_coe], hturn h⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨by rw [h2, norm_neg, h1], by rw [h2, neg_neg]⟩
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨h1, h2⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨-, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl (Subtype.ext (by rw [h4, h2, neg_neg]))
  · rcases h with rfl | ⟨hz, hw⟩
    · exact Relation.EqvGen.refl _
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩
    obtain ⟨t, ht, htθ⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos θ
    have hzt : (z : ℂ) = Circle.exp t := by rw [← htθ, hθ]
    have hneg : ∀ x : ℝ, (Circle.exp (x + Real.pi) : ℂ) = -(Circle.exp x : ℂ) := fun x => by
      simp [Circle.exp_add, Circle.coe_exp, Complex.exp_pi_mul_I]
    rcases le_total t Real.pi with hle | hle
    · refine Relation.EqvGen.rel _ _ ⟨0, t / Real.pi, ⟨div_nonneg ht.1 Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 hle⟩, ?_, ?_⟩
      · rw [hzt]; congr 2; simp [mul_div_cancel₀ _ Real.pi_ne_zero]
      · rw [hw, hzt, ← hneg]; congr 2; simp [mul_add, mul_div_cancel₀ _ Real.pi_ne_zero]; ring
    · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨0, (t - Real.pi) / Real.pi,
        ⟨div_nonneg (by linarith) Real.pi_pos.le,
          (div_le_one Real.pi_pos).2 (by linarith [ht.2])⟩, ?_, ?_⟩)
      · rw [hw, hzt, show t = t - Real.pi + Real.pi by ring, hneg, neg_neg]
        congr 2; simp [mul_div_cancel₀ _ Real.pi_ne_zero]
      · rw [hzt]; congr 2; simp [mul_add, mul_div_cancel₀ _ Real.pi_ne_zero]

/-- **The plane covers a projective plane**, with `0` and `1` over two given points. -/
theorem exists_isPlaneCover [T2Space B] [ConnectedSpace B] (hB : Surface.IsNonorientableOfGenus B 1)
    (hplanar : ∀ x : B, Surface.IsPlanarAt x) {b₀ b₁ : B} (hb : b₀ ≠ b₁) :
    ∃ π : C(ℂ, B), IsPlaneCover π ∧ π 0 = b₀ ∧ π 1 = b₁ := by
  obtain ⟨-, f, hf, hker⟩ := hB
  obtain ⟨q, hq, hqfib⟩ := Surface.exists_antipodal_quotient hf.continuous hf.surjective
    fun x y => (hker x y).trans (eqvGen_crosscapRel_one_iff x y)
  have hne : q (stereoMap 0) ≠ q (stereoMap 1) := fun h => by
    rcases (hqfib _ _).1 h with h | h
    · exact zero_ne_one (isOpenEmbedding_stereoMap.injective h)
    · exact stereoMap_ne_neg_stereoMap_zero 1 (by rw [h, neg_neg])
  obtain ⟨h, hh⟩ := Surface.exists_homeomorph_map_family hplanar (ULift Bool)
    (fun i => bif i.down then q (stereoMap 1) else q (stereoMap 0))
    (fun i => bif i.down then b₁ else b₀)
    (fun ⟨i⟩ ⟨j⟩ e => by
      cases i <;> cases j
      exacts [rfl, absurd e hne, absurd e hne.symm, rfl])
    (fun ⟨i⟩ ⟨j⟩ e => by
      cases i <;> cases j
      exacts [rfl, absurd e hb, absurd e hb.symm, rfl])
  have hc : IsCoveringMap q := (Surface.isQuotientCoveringMap_of_antipodal hq fun x y =>
    (hqfib x y).trans ⟨fun h => h.imp Eq.symm fun e => by rw [e, neg_neg],
      fun h => h.imp Eq.symm fun e => by rw [e, neg_neg]⟩).isCoveringMap
  let π : C(ℂ, B) := ⟨fun w => h (q (stereoMap w)),
    h.continuous.comp (hq.continuous.comp isOpenEmbedding_stereoMap.continuous)⟩
  refine ⟨π, ⟨fun w w' => ?_, ?_, ?_, ?_⟩, hh ⟨false⟩, hh ⟨true⟩⟩
  · show h _ = h _ ↔ _
    rw [h.injective.eq_iff, hqfib]
    constructor
    · rintro (e | e)
      · exact Or.inl (isOpenEmbedding_stereoMap.injective e).symm
      · have hw : w ≠ 0 := fun h0 => stereoMap_ne_neg_stereoMap_zero w' (by
          rw [← h0, e, neg_neg])
        refine Or.inr ⟨hw, isOpenEmbedding_stereoMap.injective ?_⟩
        rw [stereoMap_antipode hw, e, neg_neg]
    · rintro (rfl | ⟨hw, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (by rw [stereoMap_antipode hw, neg_neg])
  · exact h.isLocalHomeomorph.comp
      (hc.isLocalHomeomorph.comp isOpenEmbedding_stereoMap.isLocalHomeomorph)
  · let Y : Set B := {π 0, π 1}ᶜ
    have hY : IsOpen Y := (toFinite _).isClosed.isOpen_compl
    have hcov := ((hc.homeomorph_comp h).restrictPreimage Y)
    have hrange : (h ∘ q) ⁻¹' Y ⊆ range stereoMap := fun s hs => by
      by_contra hns
      refine hs (Or.inl ?_)
      show h (q s) = h (q (stereoMap 0))
      rw [eq_neg_stereoMap_zero hns, (hqfib (-stereoMap 0) (stereoMap 0)).2 (Or.inr rfl)]
    let g : ↥(π ⁻¹' Y) → ↥((h ∘ q) ⁻¹' Y) := fun w => ⟨stereoMap w.1, w.2⟩
    have hg : IsOpenEmbedding g := IsOpenEmbedding.of_comp g
      (hY.preimage (h.continuous.comp hq.continuous)).isOpenEmbedding_subtypeVal
      (isOpenEmbedding_stereoMap.comp (hY.preimage π.continuous).isOpenEmbedding_subtypeVal)
    have hgs : Surjective g := fun s => by
      obtain ⟨w, hw⟩ := hrange s.2
      exact ⟨⟨w, show h (q (stereoMap w)) ∈ Y by rw [hw]; exact s.2⟩, Subtype.ext hw⟩
    exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage (f := π) Y hY
      (hY.preimage π.continuous)
      (hcov.comp_homeomorph (hg.isEmbedding.toHomeomorphOfSurjective hgs))
  · intro b
    obtain ⟨s, rfl⟩ := (h.surjective.comp hq.surjective) b
    by_cases hs : s ∈ range stereoMap
    · obtain ⟨w, rfl⟩ := hs
      exact ⟨w, rfl⟩
    · refine ⟨0, congrArg h ?_⟩
      rw [eq_neg_stereoMap_zero hs, (hqfib _ _).2 (Or.inr rfl)]

/-- The punctures moved by one. -/
theorem mem_complement_three_iff {z : ℂ} :
    z ∈ complement 3 ↔ z - 1 ≠ -1 ∧ z - 1 ≠ 0 ∧ z - 1 ≠ 1 := by
  refine ⟨fun h => ⟨fun e => h 0 ?_, fun e => h 1 ?_, fun e => h 2 ?_⟩, fun h k hk => ?_⟩
  · simp only [Fin.val_zero, Nat.cast_zero]; linear_combination e
  · simp only [Fin.val_one, Nat.cast_one]; linear_combination e
  · simp only [Fin.val_two, Nat.cast_ofNat]; linear_combination e
  · fin_cases k <;> norm_num at hk <;> subst hk <;> norm_num at h

/-- The deck map of the punctured plane. -/
def deckMap : C(complement 3, complement 3) :=
  ⟨fun z => ⟨1 + antipode ((z : ℂ) - 1), by
      obtain ⟨h1, h2, h3⟩ := mem_complement_three_iff.1 z.2
      rw [mem_complement_three_iff, add_sub_cancel_left]
      refine ⟨fun e => h3 ?_, antipode_ne_zero h2, fun e => h1 ?_⟩ <;>
        rw [← antipode_antipode ((z : ℂ) - 1), e] <;> simp [antipode]⟩, by
    refine Continuous.subtype_mk (continuous_const.add ?_) _
    exact ((Complex.continuous_conj.comp
      (continuous_subtype_val.sub continuous_const)).inv₀ fun z =>
        (_root_.map_ne_zero conj).2 (mem_complement_three_iff.1 z.2).2.1).neg⟩

theorem deckMap_deckMap (z : complement 3) : deckMap (deckMap z) = z :=
  Subtype.ext (by simp [deckMap, antipode_antipode])

variable {π : C(ℂ, B)} {Y : Set B}

namespace IsPlaneCover

/-- A point over the punctured plane is off the two images. -/
theorem mem_iff (hπ : IsPlaneCover π) (hY : Y = {π 0, π 1}ᶜ) (z : ℂ) :
    π (z - 1) ∈ Y ↔ z ∈ complement 3 := by
  have h1 : antipode 1 = -1 := by simp [antipode]
  rw [mem_complement_three_iff, hY, mem_compl_iff, mem_insert_iff, mem_singleton_iff,
    eq_comm (b := π 0), eq_comm (b := π 1), hπ.eq_iff, hπ.eq_iff, h1]
  simp only [ne_eq, not_true_eq_false, false_and, or_false, one_ne_zero, not_false_eq_true,
    true_and, not_or]
  tauto

/-- The cover of the punctured projective plane. -/
def puncturedCover (hπ : IsPlaneCover π) (hY : Y = {π 0, π 1}ᶜ) : C(complement 3, Y) :=
  ⟨fun z => ⟨π ((z : ℂ) - 1), (hπ.mem_iff hY z).2 z.2⟩, by fun_prop⟩

theorem coe_puncturedCover (hπ : IsPlaneCover π) (hY : Y = {π 0, π 1}ᶜ) (z : complement 3) :
    (hπ.puncturedCover hY z : B) = π ((z : ℂ) - 1) :=
  rfl

theorem puncturedCover_eq_iff (hπ : IsPlaneCover π) (hY : Y = {π 0, π 1}ᶜ) (z z' : complement 3) :
    hπ.puncturedCover hY z = hπ.puncturedCover hY z' ↔ z' = z ∨ z' = deckMap z := by
  rw [Subtype.ext_iff, coe_puncturedCover, coe_puncturedCover, hπ.eq_iff, Subtype.ext_iff,
    Subtype.ext_iff]
  show _ ↔ _ ∨ (z' : ℂ) = 1 + antipode ((z : ℂ) - 1)
  rw [sub_left_inj, sub_eq_iff_eq_add', and_iff_right (mem_complement_three_iff.1 z.2).2.1]

theorem puncturedCover_deckMap (hπ : IsPlaneCover π) (hY : Y = {π 0, π 1}ᶜ) (z : complement 3) :
    hπ.puncturedCover hY (deckMap z) = hπ.puncturedCover hY z :=
  ((hπ.puncturedCover_eq_iff hY z _).2 (Or.inr rfl)).symm

/-- It is a covering. -/
theorem isCoveringMap_puncturedCover (hπ : IsPlaneCover π) (hY : Y = {π 0, π 1}ᶜ) :
    IsCoveringMap (hπ.puncturedCover hY) := by
  let e : complement 3 ≃ₜ ↥(π ⁻¹' Y) :=
    (Homeomorph.subRight (1 : ℂ)).subtype fun z => (hπ.mem_iff hY z).symm
  exact ((hY ▸ hπ.isCoveringMapOn).isCoveringMap_restrictPreimage).comp_homeomorph e

theorem surjective_puncturedCover (hπ : IsPlaneCover π) (hY : Y = {π 0, π 1}ᶜ) :
    Surjective (hπ.puncturedCover hY) := fun y => by
  obtain ⟨w, hw⟩ := hπ.surjective y
  exact ⟨⟨w + 1, (hπ.mem_iff hY _).1 (by rw [add_sub_cancel_right, hw]; exact y.2)⟩,
    Subtype.ext (by rw [coe_puncturedCover, add_sub_cancel_right, hw])⟩

end IsPlaneCover

end Manifold3.SeifertIsotopy

end
