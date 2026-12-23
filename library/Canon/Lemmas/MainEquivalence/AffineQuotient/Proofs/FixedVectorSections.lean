import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationColours
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.SupportedGenerators
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterRepresentations

/-!
# Sections of the sheaf of a representation

Representations are sheaves on the classifying stack, fully faithfully.  So the sheaf of a
representation without fixed vectors has no sections.

## Main results

* `MainEquivalence.eq_zero_of_forall_invariant`: representations without fixed vectors.
* `MainEquivalence.eq_zero_of_externalTensor`: exterior products with the character of weight one.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace MainEquivalence

/-- The group `𝔾ₘ` has no fixed vectors in an exterior product with its character of weight one. -/
theorem eq_zero_of_externalTensor {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {V : FDComod.{u, u} k H} (h : IsGroupLikeElem k (AddMonoidAlgebra.single (1 : ℤ) (1 : k)))
    (f : 𝟙_ (FDComod k (H ⊗[k] AddMonoidAlgebra k ℤ)) ⟶
      FDComod.externalTensor V (characterComodule _ h)) : f = 0 := by
  let ψ : AddMonoidAlgebra k ℤ →ₗ[k] k :=
    Finsupp.lapply (0 : ℤ) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let Φ : H ⊗[k] AddMonoidAlgebra k ℤ →ₗ[k] k :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map (Coalgebra.counit (R := k)) ψ
  have h₁ : FDComod.act ψ (characterComodule _ h) = 0 := by
    refine LinearMap.ext_ring ((FDComod.act_apply _ _ _).trans ?_)
    have h₂ : (characterComodule _ h).coact (1 : k) = (1 : k) ⊗ₜ AddMonoidAlgebra.single 1 1 := rfl
    rw [h₂, LinearMap.lTensor_tmul]
    simp [ψ]
  have h₂ : FDComod.act Φ (FDComod.externalTensor V (characterComodule _ h)) = 0 := by
    rw [FDComod.act_externalTensor, h₁, TensorProduct.map_zero_right]
  have h₃ := LinearMap.congr_fun h₂ (FDComod.Hom.toLinearMap f (1 : k))
  rw [FDComod.act_apply, FDComod.Hom.comm_apply] at h₃
  refine FDComod.hom_ext (LinearMap.ext_ring (Eq.trans ?_ h₃))
  have h₄ : Φ 1 = 1 := by
    change Coalgebra.counit (R := k) (1 : H) * (1 : AddMonoidAlgebra k ℤ).coeff 0 = 1
    rw [Bialgebra.counit_one, one_mul, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  refine Eq.trans ?_ (congrArg (TensorProduct.rid k _) (LinearMap.lTensor_tmul _ Φ _ 1)).symm
  rw [TensorProduct.rid_tmul, h₄, one_smul]

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

/-- **The sheaf of a representation without fixed vectors** has no sections. -/
theorem eq_zero_of_forall_invariant (hη : IsClassifyingStack k H η) {V : FDComod.{u, u} k H}
    (hV : ∀ f : 𝟙_ (FDComod k H) ⟶ V, f = 0) {E : ColoursQCoh hm Z}
    (hE : IsRepresentationClass η (degreeZero V) (toSkeleton E)) (φ : 𝟙_ _ ⟶ E) : φ = 0 := by
  obtain ⟨Ψ, _, _, -, _, hΨ⟩ := exists_representationColours (hm := hm) hη
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (c (degreeZero (𝟙_ (FDComod k H))))
  have h₁ : IsRepresentationClass η (degreeZero (𝟙_ (FDComod k H))) (sheafClass x) := hx ▸ hc _
  rw [sheafClass_unit_eq_one hη h₁] at h₁
  obtain ⟨e⟩ := hΨ (𝟙_ (FDComod k H)).toComod (𝟙_ _) h₁
  obtain ⟨e'⟩ := hΨ V.toComod E hE
  obtain ⟨f, hf⟩ := Ψ.map_surjective (e.hom ≫ φ ≫ e'.inv)
  have h₀ : f = 0 := Comod.hom_ext (congrArg FDComod.Hom.toLinearMap (hV (FDComod.ofHom f.1 f.2)))
  rw [h₀, Ψ.map_zero] at hf
  simpa using congr(e.inv ≫ $hf ≫ e'.hom).symm

end MainEquivalence

end
