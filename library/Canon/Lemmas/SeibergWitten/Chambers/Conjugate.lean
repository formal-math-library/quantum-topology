/-
The chambers and the half Chern class under charge conjugation.
-/
import Canon.Lemmas.SeibergWitten.Chambers.SmallPerturbation
import Canon.Lemmas.SeibergWitten.Conjugate.Count
import Canon.Lemmas.EulerStructure.ConjBoundaryless

/-!
# The chambers under charge conjugation

Charge conjugation changes the signs of the field, of the perturbation and of the half Chern
class, so it carries the positive chamber of `-t` to the positive chamber of `t`.

## Main results

* `SeibergWitten.Chambers.neg_mem_positiveChamber_neg_field_iff`: the chambers.
* `SeibergWitten.IsHalfChernClass.conjugate`: the class.
-/

universe u

open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Manifold.FrameHodge Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x} {k : ℕ}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The line for the opposite class. -/
theorem ChamberLine.exists_neg (L : ChamberLine he t) :
    ∃ L' : ChamberLine he (-t), L'.form = -L.form := by
  have hw1 := isWindingHom_turn (X := M) (f := fun _ => 0) continuous_const
  have hw := isWindingHom_div hw1 L.isWindingHom
  rw [zero_sub] at hw
  have hne : ∀ x, L.map x ≠ 0 := fun x h0 => by
    have h1 := L.isWindingHom.2.1 x
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hmap : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => CircleLattice.turn 0 / L.map x := by
    have hconj : (fun x => CircleLattice.turn 0 / L.map x) = fun x => starRingEnd ℂ (L.map x) :=
      funext fun x => by
        have h1 : CircleLattice.turn 0 = 1 := by simp [CircleLattice.turn]
        rw [h1, one_div, Complex.inv_def, Complex.normSq_eq_norm_sq, L.isWindingHom.2.1]
        simp
    rw [hconj]
    exact Complex.conjCLE.contDiff.comp_contMDiff L.contMDiff_map
  refine ⟨⟨-L.form, _, -L.cls, Submodule.neg_mem _ L.harmonic, neg_ne_zero.2 L.ne_zero,
    fun b hb => ?_, hmap, hw, ?_, fun G β hG hβ => ?_⟩, rfl⟩
  · obtain ⟨c, hc⟩ := L.spans b hb
    exact ⟨-c, by rw [hc, neg_smul, smul_neg, neg_neg]⟩
  · rw [AddMonoidHom.neg_apply, map_neg, neg_neg]
    exact L.cls_pos
  · obtain ⟨g, hg, hge⟩ := L.angular G β hG hβ
    refine ⟨g, hg, fun x i => ?_⟩
    rw [hge x i, AddMonoidHom.neg_apply, map_neg, map_neg, neg_neg, Int.cast_neg, neg_div]
    simp only [Pi.neg_apply, neg_mul_neg]

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The area components of the opposite field are opposite. -/
theorem areaComponent_direction_neg_field
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (e' : Fin 3 → (x : M) → TangentSpace I x) (i j : Fin 3) (x : M) :
    areaComponent e' (direction he (-u)) i j x = -areaComponent e' (direction he u) i j x := by
  rw [direction_opposite]
  simp only [areaComponent, frameDeriv_neg, Pi.neg_apply]
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

omit [BoundarylessManifold I M] in
/-- The Turaev class of the opposite field is the opposite class. -/
theorem IsTuraevClass.neg_field {o : Manifold.Orientation I M}
    {g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (h : IsTuraevClass o he u g) : IsTuraevClass o he (fun x => -u x) (-g) := by
  obtain ⟨hc, hb, ho, hs, h0, hval⟩ := h
  refine ⟨hc, hb, ho, hs.neg_section, fun x => neg_ne_zero.2 (h0 x), fun θ α hθ hα => ?_⟩
  have h1 := hval θ α hθ hα
  simp only [IsTuraevClass.degree] at h1 ⊢
  rw [integral_wedgeOne_angularForm_halfChernForm o he ho hθ he u hs h0] at h1
  rw [integral_wedgeOne_angularForm_halfChernForm o he ho hθ he (fun x => -u x) hs.neg_section
      fun x => neg_ne_zero.2 (h0 x), map_neg, Int.cast_neg, ← h1, ← mul_neg, ← integral_neg]
  refine congrArg ((4 * Real.pi)⁻¹ * ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
  show _ = -_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by
    rw [show (fun x => -u x) = -u from rfl, areaComponent_direction_neg_field, mul_neg]

namespace Chambers

/-- **The chambers of the opposite field.** -/
theorem neg_mem_positiveChamber_neg_field_iff [ConnectedSpace M] (hb : bettiNumber 1 M = 1)
    (ht : ¬ IsOfFinAddOrder t) (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} :
    -η ∈ IsChamberInvariant.positiveChamber o he (-u) k t ↔
      η ∈ IsChamberInvariant.positiveChamber o he u k (-t) := by
  obtain ⟨L⟩ := nonempty_chamberLine he hb ht
  obtain ⟨L', hL'⟩ := L.exists_neg
  rw [mem_positiveChamber_iff hu.neg_section (fun x => neg_ne_zero.2 (hu0 x)) L o ho,
    mem_positiveChamber_iff hu hu0 L' o ho]
  have hval : wallCoord he (-u) (-η) L.form = wallCoord he u η L'.form := by
    refine integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl fun i _ => ?_)
    simp only [wallForm, areaComponent_direction_neg_field, hL', Pi.neg_apply,
      ContinuousAlternatingMap.neg_apply]
    ring
  rw [hval]
  exact and_congr_left fun _ => ⟨fun h => by simpa using neg_mem_closedTwoForms h,
    neg_mem_closedTwoForms⟩

end Chambers

/-- **The half Chern class of the conjugate structure.** -/
theorem IsHalfChernClass.conjugate {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace.MetrizableSpace M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {S : SmoothEulerStructure (𝓡∂ 3) M}
    {c : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))}
    (h : IsHalfChernClass o S c) : IsHalfChernClass o S.conj (-c) := by
  obtain ⟨e, he, u, hu, g, rfl, hT, rfl⟩ := h
  exact ⟨e, he, fun x => -u x, hu.neg, -g, (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm,
    hT.neg_field, rfl⟩

end SeibergWitten
