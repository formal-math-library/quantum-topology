import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorPowers

/-!
# Products of two sections with values in exterior products

Two sections of sheaves of irreducible representations, times characters, on the cone of highest
weight vectors have a product that is not zero, also after a projection to the irreducible
representation of the sum of the weights.

## Main result

* `MainEquivalence.exists_exteriorProduct_ne_zero`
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
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap

variable [IsAlgClosed k] {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {g : GroupLike k (ParabolicFunctions T.torus l)}

/-- **Products of two sections on the cone**, with values in exterior products, are not zero after a
projection to the irreducible representation of the sum of the weights. -/
theorem exists_exteriorProduct_ne_zero {BG BL Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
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
    {a b n : ℕ} (hn : a + b = n) (c : χ a ⊗ χ b ≅ χ n) :
    let F := pullbackColourMap hm (prod.fst BG BL)
    let G := pullbackColourMap hm (prod.snd BG BL)
    let P := pullbackColourMap hm f
    ∀ {κ₁ : 𝟙_ _ ⟶ P.obj (G.obj (χ a) ⊗ F.obj (𝒱 a))}, κ₁ ≠ 0 →
      ∀ {κ₂ : 𝟙_ _ ⟶ P.obj (G.obj (χ b) ⊗ F.obj (𝒱 b))}, κ₂ ≠ 0 →
        ∃ p : 𝒱 a ⊗ 𝒱 b ⟶ 𝒱 n, ((λ_ _).inv ≫ (κ₁ ⊗ₘ κ₂) ≫ μ P _ _) ≫
          P.map (exteriorMul G F c.hom p) ≠ 0 := by
  intro F G P κ₁ hκ₁ κ₂ hκ₂
  have hO (n : ℕ) : IsRepresentationClass (productClassifyingMap η ηL) (degreeZero
      (externalTensor (V n) (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))))
      (toSkeleton (G.obj (χ n) ⊗ F.obj (𝒱 n))) := by
    have h := isRepresentationClass_externalTensor hη hηL (h𝒱 n) (hχ n)
    have h₁ := LanglandsSpectral.RK1.toSkeleton_pullbackColourMap hm (prod.fst BG BL) (𝒱 n)
    have h₂ := LanglandsSpectral.RK1.toSkeleton_pullbackColourMap hm (prod.snd BG BL) (χ n)
    rw [Skeleton.toSkeleton_tensorObj, h₁, h₂, mul_comm]
    exact h
  obtain ⟨hB, _⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have hΘ := isClassifyingStack_productClassifyingMap hη hηL
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  have := isDomain_of_connectedSpace k (H ⊗[k] AddMonoidAlgebra k ℤ)
  have := simple_characterComodule (k := k) (g := AddMonoidAlgebra.single (n : ℤ) (1 : k))
    (AddMonoidAlgebra.isGroupLikeElem_single_one _)
  have : Simple (externalTensor (V n) (characterComodule
      (AddMonoidAlgebra.single (n : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _))) :=
    simple_externalTensor _ _
  obtain ⟨κ₃, hκ₃⟩ : ∃ κ : 𝟙_ _ ⟶ P.obj (G.obj (χ n) ⊗ F.obj (𝒱 n)), κ ≠ 0 := by
    obtain ⟨d, hd, -⟩ := exists_isRepresentationClass hΘ
    let π := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)
    obtain ⟨E, hE⟩ := exists_sheafClass_eq
      (d (inDegreeZero (functionComodule (invariantCoaction (graphHom π g)))))
    obtain ⟨D, q, ψ, hψ⟩ := exists_hom_functionComodule (π := graphHom π g)
      (V := externalTensor (V n) (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (v := v n ⊗ₜ[k] (1 : k))
      (fun h => hv n (by simpa using congrArg (TensorProduct.rid k (V n)) h))
      (lTensor_graphHom_coact _ (by rw [zpow_natCast]; exact hvg n))
    exact exists_section_ne_zero hΘ (hE ▸ hd _) (hf.exists_functions hΘ (hE ▸ hd _)) q hψ (hO n)
  have hP : IsRepresentationClass (productClassifyingMap η ηL) (degreeZero
      (externalTensor (V a ⊗ V b) (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))))
      (toSkeleton ((G.obj (χ a) ⊗ F.obj (𝒱 a)) ⊗ (G.obj (χ b) ⊗ F.obj (𝒱 b)))) := by
    obtain ⟨i⟩ := nonempty_externalTensor_tensor_iso (V a) (V b)
      (AddMonoidAlgebra.isGroupLikeElem_single_one (a : ℤ))
      (AddMonoidAlgebra.isGroupLikeElem_single_one (b : ℤ))
      (AddMonoidAlgebra.isGroupLikeElem_single_one (n : ℤ))
      (show AddMonoidAlgebra.single (a : ℤ) (1 : k) * AddMonoidAlgebra.single (b : ℤ) 1 =
        AddMonoidAlgebra.single (n : ℤ) 1 by
          rw [AddMonoidAlgebra.single_mul_single, mul_one, ← Nat.cast_add, hn])
    exact isRepresentationClass_of_iso hΘ ((toComod k _).mapIso i)
      (isRepresentationClass_tensor (hm := hm) hΘ (hO a) (hO b))
  obtain ⟨i, hi⟩ := hf.exists_comp_map_eq hΘ (fun v w hv₀ hv hw =>
    exists_hom_apply_eq_of_graphHom hH hl _ hv₀ hv hw) (hO n) hP hκ₃
      ((λ_ _).inv ≫ (κ₁ ⊗ₘ κ₂) ≫ μ P _ _)
  have hi₀ : i ≠ 0 := fun h => hf.product_ne_zero hB hΘ (hO a) (hO b) hκ₁ hκ₂
    (by rw [← hi, h, P.map_zero, Limits.comp_zero])
  have := isSplitMono_of_simple hB hΘ (hO n) hP hi₀
  obtain ⟨_, _⟩ := full_faithful_pullbackColourMap_fst (hm := hm) hηL BG
  have : (tensorLeft (G.obj (χ n))).IsEquivalence := by
    have h := (isUnit_of_isRepresentationClass hηL (hχ n)).map (pullbackClass (prod.snd BG BL))
    rw [← LanglandsSpectral.RK1.toSkeleton_pullbackColourMap hm] at h
    obtain ⟨_, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff _).1 h
    exact isEquivalence_tensorLeft_of_tensorIso e₁ e₂
  obtain ⟨p, hp⟩ := exists_exteriorMul_eq G F c.hom (retraction i)
  refine ⟨p, fun h => hκ₃ ?_⟩
  rwa [hp, ← hi, Category.assoc, ← P.map_comp, IsSplitMono.id, P.map_id, Category.comp_id] at h

end MainEquivalence

end
