import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ProductVectors
import Canon.Lemmas.MainEquivalence.Reducible.ExteriorMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorClasses
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultiplicativeProducts

/-!
# Powers of a section with values in exterior products

A section of the sheaf of an irreducible representation, times a character, on the cone of highest
weight vectors has powers.  They are sections of the sheaves of the irreducible representations with
the multiples of the highest weight, and the exterior products of the projections between the latter
carry products of sections to them.

## Main result

* `MainEquivalence.exists_exteriorVectors`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations HopfAlgebra SatakeTheory.Parabolic FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours

variable [IsAlgClosed k] {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {g : GroupLike k (ParabolicFunctions T.torus l)}

/-- **Powers of a section on the cone**, with values in exterior products. -/
theorem exists_exteriorVectors {BG BL Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} (hH : IsReductive k H)
    (hη : IsClassifyingStack k H η) (hηL : IsClassifyingStack k _ ηL) (hl : T.IsDominant l)
    {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
      (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
    {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    {V : ℕ → FDComod.{u, u} k H} [∀ n, Simple (V n)] {v : ∀ n, V n} (hv : ∀ n, v n ≠ 0)
    (hvg : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor
      (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l))
    {𝒱 : ℕ → ColoursQCoh hm BG}
    (h𝒱 : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (𝒱 n)))
    {χ : ℕ → ColoursQCoh hm BL} (hχ : ∀ n : ℕ, IsRepresentationClass ηL
      (degreeZero (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton (χ n)))
    (c : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) :
    let F := pullbackColourMap hm (prod.fst BG BL)
    let G := pullbackColourMap hm (prod.snd BG BL)
    let P := pullbackColourMap hm f
    ∀ {κ : 𝟙_ _ ⟶ P.obj (G.obj (χ 1) ⊗ F.obj (𝒱 1))}, κ ≠ 0 →
      ∃ (κ' : ∀ n, 𝟙_ _ ⟶ P.obj (G.obj (χ n) ⊗ F.obj (𝒱 n))) (p : ∀ n, 𝒱 1 ⊗ 𝒱 n ⟶ 𝒱 (n + 1)),
        κ' 1 = κ ∧ (∀ n, κ' n ≠ 0) ∧ (∀ n, exteriorMul G F (c n).hom (p n) ≠ 0) ∧
          ∀ n, κ' (n + 1) = ((λ_ _).inv ≫ (κ' 1 ⊗ₘ κ' n) ≫ μ P _ _) ≫
            P.map (exteriorMul G F (c n).hom (p n)) := by
  intro F G P κ hκ
  have hO (n : ℕ) : IsRepresentationClass (productClassifyingMap η ηL) (degreeZero
      (externalTensor (V n) (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))))
      (toSkeleton (G.obj (χ n) ⊗ F.obj (𝒱 n))) := by
    have h := isRepresentationClass_externalTensor hη hηL (h𝒱 n) (hχ n)
    have h₁ := LanglandsSpectral.RK1.toSkeleton_pullbackColourMap hm (prod.fst BG BL) (𝒱 n)
    have h₂ := LanglandsSpectral.RK1.toSkeleton_pullbackColourMap hm (prod.snd BG BL) (χ n)
    rw [Skeleton.toSkeleton_tensorObj, h₁, h₂, mul_comm]
    exact h
  obtain ⟨κ', i₀, p₀, h₁, h₂, h₃, h₄, h₅⟩ := exists_productVectors hH hη hηL hl hf hv hvg hO hκ
  obtain ⟨_, _⟩ := full_faithful_pullbackColourMap_fst (hm := hm) hηL BG
  have hE (n : ℕ) : (tensorLeft (G.obj (χ (n + 1)))).IsEquivalence := by
    have h := (isUnit_of_isRepresentationClass hηL (hχ (n + 1))).map
      (pullbackClass (prod.snd BG BL))
    rw [← LanglandsSpectral.RK1.toSkeleton_pullbackColourMap hm] at h
    obtain ⟨_, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff _).1 h
    exact isEquivalence_tensorLeft_of_tensorIso e₁ e₂
  choose p hp using fun n => exists_exteriorMul_eq G F (c n).hom (p₀ n)
  refine ⟨κ', p, h₁, h₂, fun n => (hp n).symm ▸ h₄ n, fun n => ?_⟩
  rw [hp, h₁, ← h₅, Category.assoc, ← P.map_comp, h₃, P.map_id, Category.comp_id]

end MainEquivalence

end
