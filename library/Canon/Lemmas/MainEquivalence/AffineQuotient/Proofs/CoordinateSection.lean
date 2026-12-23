import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FixedVectorSections
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Functions
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationSections
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SplitSections
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles

/-!
# The coordinate of the line as a section

An affine group acts on an affine scheme.  A function that is not zero and that the group multiplies
by a character gives a section of the line of this character on the quotient stack that is not zero.

The multiplicative group acts on the line in this way.  The section of its coordinate vanishes at
the origin and not on the other orbit, so it splits where the coordinate is a unit.

## Main results

* `MainEquivalence.nonempty_exactPairing_character`: a character and its inverse are dual.
* `MainEquivalence.IsAffineQuotient.exists_semiInvariant_section_ne_zero`
* `MainEquivalence.IsAffineQuotient.exists_coordinate_section`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack HopfAlgebra LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence
open scoped TensorProduct Polynomial

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Characters whose product is trivial give a trivial representation. -/
theorem nonempty_unit_iso_tensor_character {g g' : H} (hg : IsGroupLikeElem k g)
    (hg' : IsGroupLikeElem k g') (h : g * g' = 1) :
    Nonempty (𝟙_ (FDComod.{u, u} k H) ≅ characterComodule g hg ⊗ characterComodule g' hg') := by
  let b : Module.Basis (Fin 1) k k := Module.Basis.singleton (Fin 1) k
  let c : Module.Basis (Fin 1) k (k ⊗[k] k) := b.map (TensorProduct.lid k k).symm
  refine nonempty_iso_of_coactionMatrix (V := 𝟙_ (FDComod.{u, u} k H))
    (W := characterComodule g hg ⊗ characterComodule g' hg') b c (fun _ _ => 1) (fun j => ?_)
      fun j => ?_
  · rw [Fin.sum_univ_one, Subsingleton.elim j 0]
    rfl
  · rw [Fin.sum_univ_one, Subsingleton.elim j 0, ← h]
    have h₁ : c 0 = (1 : k) ⊗ₜ[k] (1 : k) := by simp [c, b]
    rw [h₁]
    rfl

/-- **A character and its inverse are dual.** -/
theorem nonempty_exactPairing_character {g : H} (hg : IsGroupLikeElem k g) : Nonempty
    (ExactPairing (characterComodule g hg) (characterComodule _ hg.antipode)) := by
  obtain ⟨i⟩ := nonempty_unit_iso_tensor_character hg hg.antipode hg.mul_antipode_cancel
  obtain ⟨j⟩ := nonempty_unit_iso_tensor_character hg.antipode hg hg.antipode_mul_cancel
  exact ⟨(ExactPairing.exists_of_tensorIso i j.symm).choose⟩

/-- Semi-invariant functions are maps from the inverse character to the functions. -/
def semiInvariantMap {R : Type u} [CommRing R] [Algebra k R] {c : AffineCoaction k H R} {χ : H}
    (hχ : IsGroupLikeElem k χ) {r : R} (hr : c.coact r = χ ⊗ₜ r) :
    (characterComodule _ hχ.antipode).toComod ⟶ functionComodule c :=
  Comod.ofHom (LinearMap.toSpanSingleton k R r) (LinearMap.ext_ring (by
    change flipCoaction (c.coact ((1 : k) • r)) = ((1 : k) • r) ⊗ₜ antipode k χ
    rw [one_smul, hr]
    rfl))

omit [CommRing H] [HopfAlgebra k H] in
/-- The character of weight one has no fixed vectors. -/
theorem eq_zero_of_weightOne (f : 𝟙_ (FDComod.{u, u} k (AddMonoidAlgebra k ℤ)) ⟶
    characterComodule _ (AddMonoidAlgebra.isGroupLikeElem_single_one (1 : ℤ))) : f = 0 := by
  have key (x : k) (h : x ⊗ₜ[k] AddMonoidAlgebra.single (1 : ℤ) (1 : k) = x ⊗ₜ[k] 1) : x = 0 := by
    have h₁ := congrArg (fun p => (TensorProduct.lid k _ p).coeff 1) h
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne one_ne_zero] at h₁
    exact h₁
  exact FDComod.hom_ext (LinearMap.ext_ring (key _ (FDComod.Hom.comm_apply f (1 : k))))

variable [CharZero k] [Algebra.FiniteType k H] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B Z : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

/-- **Semi-invariant functions give sections** of the line of their character. -/
theorem IsAffineQuotient.exists_semiInvariant_section_ne_zero {R : Type u} [CommRing R]
    [Algebra k R] {c : AffineCoaction k H R} {η : classifyingPoints k H ⟶ B.obj}
    {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ B}
    (hη : IsClassifyingStack k H η) (h : IsAffineQuotient η c ζ f) {χ : H}
    (hχ : IsGroupLikeElem k χ) {r : R} (hr : c.coact r = χ ⊗ₜ r) (hr₀ : r ≠ 0)
    {O : ColoursQCoh hm B}
    (hO : IsRepresentationClass η (degreeZero (characterComodule χ hχ)) (toSkeleton O)) :
    ∃ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O, κ ≠ 0 := by
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη
  obtain ⟨F, hF⟩ := exists_sheafClass_eq (x (inDegreeZero (functionComodule c)))
  have hF' := hF ▸ hx (inDegreeZero (functionComodule c))
  obtain ⟨p⟩ := nonempty_exactPairing_character hχ
  refine exists_section_ne_zero hη hF' (h.exists_functions hη hF') p (ψ := semiInvariantMap hχ hr)
    (fun h₀ => hr₀ ?_) hO
  exact (one_smul k r).symm.trans (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap h₀) (1 : k))

section Line

open Polynomial

variable {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ B.obj}
  {ζ : (ClassicalPrestack.quotient (affineAction (lineCoaction k))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ B}

/-- **The coordinate of the line** is a section on the quotient by the multiplicative group that
splits where it is a unit. -/
theorem IsAffineQuotient.exists_coordinate_section [IsAlgClosed k]
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (h : IsAffineQuotient η (lineCoaction k) ζ f) {O : ColoursQCoh hm B}
    (hO : IsRepresentationClass η (degreeZero (characterComodule (AddMonoidAlgebra.single 1 1)
      (AddMonoidAlgebra.isGroupLikeElem_single_one (1 : ℤ)))) (toSkeleton O)) :
    ∃ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O, ∀ (A : CommAlgCat.{u} k) (τ : k[X] →ₐ[k] A),
      IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z
        (imagePoint ζ (quotientPoint (lineCoaction k) A τ)))).map κ) ↔ IsUnit (τ X) := by
  obtain ⟨κ, hκ⟩ := h.exists_semiInvariant_section_ne_zero hη
    (AddMonoidAlgebra.isGroupLikeElem_single_one (1 : ℤ)) (r := X) (aeval_X _) X_ne_zero hO
  obtain ⟨J, hJ, hJs, hJ₀⟩ := exists_pointIdeals_of_section
    (toSkeleton_pullbackColourMap hm f O ▸ pullbackClass_mem_bundleClasses f
      (mem_bundleClasses_of_isRepresentationClass hη hO)) κ
  let o : k[X] →ₐ[k] k := aeval 0
  let v : k[X] →ₐ[k] k := aeval 1
  have ho : orbitMap (lineCoaction k) o = (Algebra.ofId k _).comp o :=
    Polynomial.algHom_ext (by simp [orbitMap, translate_lineCoaction, o])
  have ho' : RingHom.ker o ≤ (Ideal.span {(X : k[X])}).radical := fun p hp =>
    Ideal.le_radical (Ideal.mem_span_singleton.2 (X_dvd_iff.2 (by
      rw [coeff_zero_eq_eval_zero, ← coe_aeval_eq_eval]
      exact hp)))
  have hv : Function.Injective (orbitMap (lineCoaction k) v) := by
    have h₁ : orbitMap (lineCoaction k) v = toLaurentAlg :=
      Polynomial.algHom_ext (by simp [orbitMap, translate_lineCoaction, v])
    rw [h₁]
    exact toLaurent_injective
  have hJo : J (imagePoint ζ (quotientPoint (lineCoaction k) (.of k k) o)) = ⊥ :=
    eq_bot_of_isField (discreteImage ζ (quotientPoint (lineCoaction k) (.of k k) o))
      (Field.toIsField k) fun h₁ => by
        obtain ⟨s, hs, y, hy, ⟨d⟩⟩ := h.exists_section hη ho
        exact not_isSplitMono_of_comp (A := .of k k) s hy (map_eq_zero_of_comp_eq_id hs
          (eq_zero_of_forall_invariant hη eq_zero_of_weightOne hO) κ)
            ((hJs _).1 (hJ d ▸ h₁ ▸ Ideal.map_top _))
  have hJv : J (imagePoint ζ (quotientPoint (lineCoaction k) (.of k k) v)) = ⊤ := by
    by_contra h₁
    exact hκ (h.eq_zero_of_orbitMap hη (isReductive_addMonoidAlgebra k ℤ) hv hJ
      (fun z => (hJs z).1) hJ₀ (hJ₀ _ (eq_bot_of_isField
        (discreteImage ζ (quotientPoint (lineCoaction k) (.of k k) v)) (Field.toIsField k) h₁)))
  refine ⟨κ, fun A τ => (hJs _).symm.trans ⟨fun h₁ => ?_, fun h₁ => ?_⟩⟩
  · have h₂ := map_eq_top_of_ker_le ho' hJ hJo h₁
    rwa [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at h₂
  · obtain ⟨g, hg⟩ := bijective_unitOfPoint (k := k).2 h₁.unit
    obtain ⟨d⟩ := nonempty_hom_orbitMap (lineCoaction k) v (algHom g)
    have h₂ : (algHom g).comp (orbitMap (lineCoaction k) v) = τ := Polynomial.algHom_ext (by
      have h₃ : algHom g (AddMonoidAlgebra.single 1 1) = τ X := congrArg Units.val hg
      simp only [orbitMap, AlgHom.comp_apply, translate_lineCoaction, v, AlgHom.id_apply, aeval_X,
        map_one, mul_one, h₃])
    rw [← h₂, ← hJ (imageEdge ζ d), hJv, Ideal.map_top]

end Line

end MainEquivalence

end
