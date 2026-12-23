/-
Degrees, classes of vector fields and positive chambers pulled back by a diffeomorphism.
-/
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.Manifold3.SurgeryTransfer
import Canon.Lemmas.SeibergWitten.Chambers.PairingCriterion
import Canon.Lemmas.SeibergWitten.Pullback.Configuration
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.SeibergWitten.TuraevClass

/-!
# Pairings pulled back by a diffeomorphism

Let the differential of an orientation preserving diffeomorphism `F : N → M` of three-manifolds,
which may be over different models and in different universes, carry the frame `e'` and the field
`u'` to `e` and `u`.  Then the pairings of a map to the circle with the half Chern form and with
a closed two-form are those of its composite with `F`, so that the classes of the fields and the
positive chambers correspond under the isomorphism of first homology of `F`.

## Main results

* `SeibergWitten.orientation_eq_iff_of_diffeomorph`: positive frames.
* `SeibergWitten.degree_eq_of_diffeomorph`: the degrees.
* `SeibergWitten.integral_angularForm_eq_of_diffeomorph`: the pairings with perturbations.
* `SeibergWitten.isTuraevClass_iff_of_diffeomorph`: the classes of the fields.
* `SeibergWitten.mem_positiveChamber_iff_of_diffeomorph`: the positive chambers.
-/

universe u u'

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module AlgebraicTopology

noncomputable section

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {N : Type u'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn I' (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {F : N ≃ₘ^∞⟮I', I⟯ M}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x}
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N}

/-- A frame is positive at a point exactly when its image under an orientation preserving
diffeomorphism is. -/
theorem orientation_eq_iff_of_diffeomorph_at (hFo : o'.Preserves o F)
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) (x : N) :
    ((he'.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o'.toFun x ↔
      ((he.toBasisAt (mem_univ (F x))).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (F x) := by
  obtain ⟨A, hA, hAo⟩ := hFo x
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have h2 : (fun i => A (he'.toBasisAt (mem_univ x) i)) = he.toBasisAt (mem_univ (F x)) := by
    funext i
    rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe, hA, hF]
  have h3 := (reindex_map_orientation_eq_iff hn hn rfl (he'.toBasisAt (mem_univ x))
    (he.toBasisAt (mem_univ (F x))) A).2 (by rw [h2, Basis.det_self]; exact zero_lt_one)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at h3
    exact h3.symm.trans hAo
  · rw [h, ← hAo] at h3
    exact (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A).injective
      ((_root_.Orientation.reindex ℝ (TangentSpace I (F x)) _).injective h3)

/-- **A frame is positive exactly when its image is.** -/
theorem orientation_eq_iff_of_diffeomorph (hFo : o'.Preserves o F)
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x)) :
    (∀ x, ((he'.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o'.toFun x) ↔
      ∀ y, ((he.toBasisAt (mem_univ y)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y := by
  refine ⟨fun h y => ?_, fun h x => (orientation_eq_iff_of_diffeomorph_at hFo hF x).2 (h _)⟩
  obtain ⟨x, rfl⟩ := F.surjective y
  exact (orientation_eq_iff_of_diffeomorph_at hFo hF x).1 (h x)

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The components of the angular forms correspond. -/
theorem angularForm_eq_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (x : N) (i : Fin 3) :
    angularForm I' (θ ∘ F) x (fun _ => e' i x) = angularForm I θ (F x) (fun _ => e i (F x)) := by
  have h := (isFrameIdentification_of_diffeomorph hF).frameDeriv_comp (mem_univ x) i
    (hθ.mdifferentiableAt (by simp) (x := F x))
  exact congrArg
    (fun z : ℂ => (2 * Real.pi)⁻¹ • (starRingEnd ℂ (θ (F x)) * z).im) h

variable [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space N] [SigmaCompactSpace N] [CompactSpace N] [BoundarylessManifold I' N]

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [CompactSpace N] [BoundarylessManifold I' N] [T2Space N] [SigmaCompactSpace N] in
/-- The pulled back area forms correspond. -/
theorem areaComponent_eq_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (x : N) (i j : Fin 3) :
    areaComponent e' (direction he' u') i j x = areaComponent e (direction he u) i j (F x) := by
  have hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) (F x) :=
    (contMDiff_direction he u hu₀.1 hu₀.2).mdifferentiableAt (by simp)
  have hdir : direction he' u' = direction he u ∘ F :=
    funext (direction_eq_of_diffeomorph hF hu)
  have h : ∀ i, frameDeriv e' i (direction he u ∘ F) x =
      frameDeriv e i (direction he u) (F x) := fun i =>
    (isFrameIdentification_of_diffeomorph hF).frameDeriv_comp (mem_univ x) i hd
  unfold areaComponent
  rw [hdir, h, h]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

/-- **The degrees correspond.** -/
theorem degree_eq_of_diffeomorph (hFo : o'.Preserves o F)
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) :
    IsTuraevClass.degree o' he' (θ ∘ F) u' = IsTuraevClass.degree o he θ u := by
  obtain ⟨hu's, hu'0⟩ := (contMDiff_ne_zero_iff_of_diffeomorph hF hu).2 hu₀
  have ho' := (orientation_eq_iff_of_diffeomorph (he := he) (he' := he') hFo hF).2 ho
  unfold IsTuraevClass.degree
  rw [integral_wedgeOne_angularForm_halfChernForm o' he' ho' (hθ.comp F.contMDiff) he' u' hu's
      hu'0,
    integral_wedgeOne_angularForm_halfChernForm o he ho hθ he u hu₀.1 hu₀.2,
    ← (measurePreserving_of_diffeomorph hF).integral_comp F.toHomeomorph.measurableEmbedding]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun x =>
    Finset.sum_congr rfl fun k _ => by
      rw [angularForm_eq_of_diffeomorph hF hθ x k,
        areaComponent_eq_of_diffeomorph (he := he) (he' := he') hF hu hu₀ x (k + 1) (k + 2)]))

/-- **The pairings with closed two-forms correspond.** -/
theorem integral_angularForm_eq_of_diffeomorph
    (he' : IsLocalFrameOn I' (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (hFo : o'.Preserves o F)
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {η' : (x : N) → TangentSpace I' x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)]) {k : ℕ}
    (hηk : η ∈ closedTwoForms he k) {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) :
    Manifold.integral I' o'
        (wedgeOne I' (ContinuousLinearMap.mul ℝ ℝ) (angularForm I' (θ ∘ F)) η') =
      Manifold.integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) η) := by
  have ho' := (orientation_eq_iff_of_diffeomorph (he := he) (he' := he') hFo hF).2 ho
  rw [integral_wedgeOne_angularForm_eq o' he' ho' (hθ.comp F.contMDiff)
      ((closedTwoForms_iff_of_diffeomorph (he := he) hF hη).2 hηk),
    integral_wedgeOne_angularForm_eq o he ho hθ hηk,
    ← (measurePreserving_of_diffeomorph hF).integral_comp F.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    Finset.sum_congr rfl fun k _ => by rw [angularForm_eq_of_diffeomorph hF hθ x k, hη])

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N] in
/-- **The classes of the fields correspond.** -/
theorem isTuraevClass_iff_of_diffeomorph
    (hFo : o'.Preserves o F) (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (g : ((singularHomologyFunctor (ModuleCat.{u'} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u'} ℤ))).obj (TopCat.of N)) :
    IsTuraevClass o' he' u' g ↔
      IsTuraevClass o he u (singularHomologyCongr ℤ F.toHomeomorph 1 g) := by
  borelize M N
  have hu' := contMDiff_ne_zero_iff_of_diffeomorph hF hu
  constructor
  · rintro ⟨-, -, ho', hs', h0', hdeg⟩
    obtain ⟨hs, h0⟩ := hu'.1 ⟨hs', h0'⟩
    have ho := (orientation_eq_iff_of_diffeomorph (he := he) (he' := he') hFo hF).1 ho'
    refine ⟨inferInstance, inferInstance, ho, hs, h0, fun θ α hθ hα => ?_⟩
    rw [← degree_eq_of_diffeomorph (he := he) (he' := he') hFo hF ho hu ⟨hs, h0⟩ hθ]
    exact hdeg _ _ (hθ.comp F.contMDiff) (hα.comp_homeomorph F.toHomeomorph)
  · rintro ⟨-, -, ho, hs, h0, hdeg⟩
    obtain ⟨hs', h0'⟩ := hu'.2 ⟨hs, h0⟩
    refine ⟨inferInstance, inferInstance,
      (orientation_eq_iff_of_diffeomorph (he := he) (he' := he') hFo hF).2 ho, hs', h0',
      fun θ α hθ hα => ?_⟩
    have hθ' : ContMDiff I 𝓘(ℝ, ℂ) ∞ (θ ∘ F.symm) := hθ.comp F.symm.contMDiff
    have h := hdeg _ _ hθ' (hα.comp_homeomorph F.symm.toHomeomorph)
    rw [← degree_eq_of_diffeomorph (he := he) (he' := he') hFo hF ho hu ⟨hs, h0⟩ hθ',
      show (θ ∘ F.symm) ∘ F = θ from funext fun x => congrArg θ (F.symm_apply_apply x)] at h
    refine h.trans ?_
    exact congrArg (fun z => ((α z : ℤ) : ℝ))
      (singularHomologyCongr_symm_apply F.toHomeomorph 1 g)

/-- **The positive chambers correspond.** -/
theorem mem_positiveChamber_iff_of_diffeomorph [ConnectedSpace M] (hFo : o'.Preserves o F)
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x))
    (hu₀ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {η' : (x : N) → TangentSpace I' x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)])
    (hb : bettiNumber 1 M = 1) {k : ℕ}
    {t : ((singularHomologyFunctor (ModuleCat.{u'} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u'} ℤ))).obj (TopCat.of N)} (ht : ¬ IsOfFinAddOrder t) :
    η' ∈ IsChamberInvariant.positiveChamber o' he' u' k t ↔
      η ∈ IsChamberInvariant.positiveChamber o he u k
        (singularHomologyCongr ℤ F.toHomeomorph 1 t) := by
  have : ConnectedSpace N :=
    F.symm.toHomeomorph.surjective.connectedSpace F.symm.toHomeomorph.continuous
  have hb' : bettiNumber 1 N = 1 := by
    have h := toNat_bettiNumber_congr F.toHomeomorph 1
    rw [hb, map_one] at h
    exact Cardinal.toNat_eq_one.1 h
  obtain ⟨hs', h0'⟩ := (contMDiff_ne_zero_iff_of_diffeomorph hF hu).2 hu₀
  have ho' := (orientation_eq_iff_of_diffeomorph (he := he) (he' := he') hFo hF).2 ho
  set e₁ := singularHomologyCongr ℤ F.toHomeomorph 1
  have ht' : ¬ IsOfFinAddOrder (e₁ t) := fun h =>
    ht ((Function.Injective.isOfFinAddOrder_iff
      (f := e₁.toAddEquiv.toAddMonoidHom) e₁.injective).1 h)
  obtain ⟨θ, α, hθ, hα, hne⟩ : ∃ (θ : M → ℂ) (α : _ →+ ℤ),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ θ ∧ IsWindingHom θ α ∧ 0 < α (e₁ t) := by
    obtain ⟨θ, α, hθ, hα, hne⟩ := exists_isWindingHom_apply_ne_zero I ht'
    rcases hne.lt_or_gt with hlt | hgt
    · obtain ⟨θ', hθ', hα'⟩ := exists_contMDiff_isWindingHom_of_compact I (-α)
      exact ⟨θ', -α, hθ', hα', neg_pos.2 hlt⟩
    · exact ⟨θ, α, hθ, hα, hgt⟩
  rw [Chambers.mem_positiveChamber_iff_integral he' hb' ht o' ho' hs' h0' (hθ.comp F.contMDiff)
      (hα.comp_homeomorph F.toHomeomorph) hne,
    Chambers.mem_positiveChamber_iff_integral he hb ht' o ho hu₀.1 hu₀.2 hθ hα hne]
  have hd : IsTuraevClass.degree o' he' (θ ∘ F) u' = IsTuraevClass.degree o he θ u :=
    degree_eq_of_diffeomorph hFo hF ho hu hu₀ hθ
  unfold IsTuraevClass.degree at hd
  rw [hd, closedTwoForms_iff_of_diffeomorph (he := he) hF hη]
  exact and_congr_right fun hηk => by
    rw [integral_angularForm_eq_of_diffeomorph he' hFo hF ho hη hηk hθ]

end SeibergWitten
