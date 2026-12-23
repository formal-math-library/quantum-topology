import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FixedVectorSections
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ProductVectors
import Canon.Lemmas.MainEquivalence.LeviDatum.StandardForm
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Proofs.HighestWeightLines
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorClasses

/-!
# Invariant vectors and forms of a Levi subgroup

Let `P` be a parabolic subgroup of a reductive group with the Levi subgroup `M`.  Consider the
product of two irreducible representations, twisted by the characters by which `P` multiplies their
highest weight vectors.  A vector and a form on it that `M` fixes, both not zero, pair to a number
that is not zero.

## Main results

* `MainEquivalence.comp_ne_zero_of_isRepresentationClass`: sections and forms of the sheaf of a
  representation.
* `MainEquivalence.comp_ne_zero_of_semiInvariant`: the statement for the Levi subgroup.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor HopfAlgebra PositiveGradedBialgebra
  SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

section Sections

variable {k H B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [HopfAlgebra k B] [Algebra.FiniteType k B] [SSet.Quasicategory (DGAlgebra k)]
  {hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k)} {Y Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} {ηB : classifyingPoints k B ⟶ Y.obj} {π : H →ₐc[k] B}
  {f : Y ⟶ Z}

/-- Sections and forms of the sheaf of a representation pair to a number that is not zero on the
classifying stack of a subgroup if a functional on the subgroup with value `1` at `1` maps the
representation to a line. -/
theorem comp_ne_zero_of_isRepresentationClass (hηB : IsClassifyingStack k B ηB)
    (hf : IsInducedClassifyingMap π ηB η f) {W : FDComod.{u, u} k H} {φ : B →ₗ[k] k} (hφ : φ 1 = 1)
    {w₀ : W} (h : ∀ w, FDComod.act (φ ∘ₗ π.toCoalgHom.toLinearMap) W w ∈ k ∙ w₀)
    {E : ColoursQCoh hm Z} (hE : IsRepresentationClass η (degreeZero W) (toSkeleton E))
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E} (hκ : κ ≠ 0)
    {θ : (pullbackColourMap hm f).obj E ⟶ 𝟙_ _} (hθ : θ ≠ 0) : κ ≫ θ ≠ 0 := by
  obtain ⟨Ψ, _, _, -, _, hΨ⟩ := exists_representationColours (hm := hm) hηB
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hηB
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (c (degreeZero (𝟙_ (FDComod k B))))
  have h₁ : IsRepresentationClass ηB (degreeZero (𝟙_ (FDComod k B))) (sheafClass x) := hx ▸ hc _
  rw [sheafClass_unit_eq_one hηB h₁] at h₁
  obtain ⟨e⟩ := hΨ (𝟙_ (FDComod k B)).toComod (𝟙_ _) h₁
  let V : FDComod.{u, u} k B := FDComod.corestrictObj π.toCoalgHom W
  obtain ⟨e'⟩ := hΨ V.toComod ((pullbackColourMap hm f).obj E)
    ((toSkeleton_pullbackColourMap hm f E).symm ▸ hE.pullbackClass hf)
  obtain ⟨a, ha⟩ := Ψ.map_surjective (e.hom ≫ κ ≫ e'.inv)
  obtain ⟨b, hb⟩ := Ψ.map_surjective (e'.hom ≫ θ ≫ e.inv)
  have ha₀ : FDComod.ofHom (N := V) a.1 a.2 ≠ 0 := fun h₀ => hκ (by
    have h₂ : a = 0 := Comod.hom_ext (congrArg FDComod.Hom.toLinearMap h₀)
    rw [h₂, Ψ.map_zero] at ha
    simpa using congr(e.inv ≫ $ha ≫ e'.hom).symm)
  have hb₀ : FDComod.ofHom (M := V) b.1 b.2 ≠ 0 := fun h₀ => hθ (by
    have h₂ : b = 0 := Comod.hom_ext (congrArg FDComod.Hom.toLinearMap h₀)
    rw [h₂, Ψ.map_zero] at hb
    simpa using congr(e'.inv ≫ $hb ≫ e.hom).symm)
  intro h₀
  have h₂ : Ψ.map (a ≫ b) = Ψ.map 0 := by
    rw [Ψ.map_comp, ha, hb, Ψ.map_zero]
    simp [reassoc_of% h₀]
  refine comp_ne_zero_of_act_mem hφ (w₀ := w₀) (fun w => ?_) ha₀ hb₀
    (FDComod.hom_ext (congrArg Comod.Hom.toLinearMap (Ψ.map_injective h₂)))
  rw [FDComod.act_corestrictObj]
  exact h w

end Sections

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [SSet.Quasicategory (DGAlgebra k)]
  {hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k)} {BG BM : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {T : BorelTorus k H Λ} {l : Λ →+ ℤ}
  {g : GroupLike k (ParabolicFunctions T.torus l)} [CommRing B] [HopfAlgebra k B] {BL : Prestack k}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj} {ι : ParabolicFunctions T.torus l →ₐc[k] B}
  {ρ : B →ₐc[k] ParabolicFunctions T.torus l} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Invariant vectors and invariant forms of the Levi subgroup** on products of two highest
weight representations, twisted, pair to a number that is not zero. -/
theorem comp_ne_zero_of_semiInvariant (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
    (hηL : IsClassifyingStack k _ ηL) (hηM : IsClassifyingStack k B ηM) (hl : T.IsDominant l)
    (hD : IsLeviDatum T.torus l
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ ζ)
    (D : ParabolicStack
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ η ηM)
    {j : D.stack ⟶ prod BG BL}
    (hj : IsInducedClassifyingMap (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g) D.toStack (productClassifyingMap η ηL) j)
    {V U : FDComod.{u, u} k H} [Simple V] [Simple U] {m n : ℕ} {v : V} (hv : v ≠ 0)
    (hvg : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor V
      (V.coact v) = v ⊗ₜ[k] ((g ^ m : GroupLike k _) : ParabolicFunctions T.torus l)) {u : U}
    (hu : u ≠ 0)
    (hug : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor U
      (U.coact u) = u ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l))
    {O O' : ColoursQCoh hm (prod BG BL)}
    (hO : IsRepresentationClass (productClassifyingMap η ηL) (degreeZero (FDComod.externalTensor V
      (characterComodule (AddMonoidAlgebra.single (m : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton O))
    (hO' : IsRepresentationClass (productClassifyingMap η ηL) (degreeZero (FDComod.externalTensor U
      (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton O'))
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm (D.ofLevi ≫ j)).obj (O ⊗ O')} (hκ : κ ≠ 0)
    {h : (pullbackColourMap hm (D.ofLevi ≫ j)).obj (O ⊗ O') ⟶ 𝟙_ _} (hh : h ≠ 0) : κ ≫ h ≠ 0 := by
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) ‹_› inferInstance
  let J := attractorIdeal (innerAction T.torus) l
  let p : H →ₐc[k] ParabolicFunctions T.torus l := Bialgebra.Quotient.mkBialgHom (R := k) J
  let π : H ⊗[k] AddMonoidAlgebra k ℤ →ₐc[k] B := ι.comp (graphHom p g)
  -- the torus of the Levi subgroup
  obtain ⟨-, e, -, he, -⟩ := hD.exists_bialgEquiv
  have : Algebra.FiniteType k B :=
    .of_surjective ((ι.comp p : H →ₐc[k] B) : H →ₐ[k] B) fun b => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e.symm b)
      exact ⟨a, (he a).symm.trans ((congrArg e ha).trans (e.apply_symm_apply b))⟩
  let τ : B →ₐc[k] AddMonoidAlgebra k Λ := (leviTorus T.torus l).comp (e.symm : B →ₐc[k] _)
  have hτ (a : H) : τ (ι (p a)) = T.torus a :=
    congrArg (leviTorus T.torus l) ((congrArg e.symm (he a).symm).trans (e.symm_apply_apply _))
  obtain ⟨ω, hω, hωv⟩ := exists_weightHom T.torus l
  have hτg (n : ℕ) : τ.comp π (1 ⊗ₜ AddMonoidAlgebra.single (n : ℤ) 1) =
      AddMonoidAlgebra.single (-(ω (g ^ n)).toAdd) 1 := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g⁻¹ ^ (n : ℤ) : GroupLike k _).1
    have h₁ : graphHom p g (1 ⊗ₜ AddMonoidAlgebra.single (n : ℤ) 1) = p a :=
      (one_mul _).trans ((groupLikeHom_single g⁻¹ n).trans ha.symm)
    refine (congrArg (fun x => τ (ι x)) h₁).trans ((hτ a).trans ((hω a _ ha).trans ?_))
    simp
  have hηΓ := isClassifyingStack_productClassifyingMap hη hηL
  have hW := isRepresentationClass_tensor hηΓ hO hO'
  have hθ : (τ.comp π).comp (FDComod.includeLeftBialgHom k H _) = T.torus := BialgHom.ext fun a =>
    (congrArg (fun f => τ (ι (f a))) (graphHom_comp_includeLeft p g)).trans (hτ a)
  have key := act_weightFunctional_mem_span hH T (hωv _ V v hvg)
    (isStableLine_of_coact_eq hH T hl hv hvg) (hωv _ U u hug)
      (isStableLine_of_coact_eq hH T hl hu hug) hθ
        (AddMonoidAlgebra.isGroupLikeElem_single_one (m : ℤ))
          (AddMonoidAlgebra.isGroupLikeElem_single_one (n : ℤ)) (hτg m) (hτg n)
  refine comp_ne_zero_of_isRepresentationClass hηM
    (Tori.isInducedClassifyingMap_comp D.isInduced_ofLevi hj) (φ := FDComod.weightFunctional τ 0) ?_
      key hW hκ hh
  change (τ 1).coeff 0 = 1
  rw [map_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

end MainEquivalence

end
