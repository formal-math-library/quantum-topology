import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitForms
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralTranslates
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AffineReductions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.NamedFunctions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ValueForms

/-!
# Functions on the local systems of a parabolic subgroup and of its Levi subgroup

Let `P` be a parabolic subgroup of a connected reductive group `G` with Levi subgroup `M`.  The
functions on the local systems of `P` with a reduction to `M` at a point `x` are a telescope of
products with the values at `x` of the representations of the multiples of the highest weight.  Each
local system of `M` is a local system of `P` with such a reduction, so a function on the latter is
one on the former.  On the terms of the telescope this restriction is the product of a form and of
the value at `x` of an `M`-invariant form.  The invariant forms are multiplicative.

## Main results

* `MainEquivalence.map_comp_form`: products of forms under composites of monoidal functors.
* `MainEquivalence.exists_namedFunctions_parabolicSystems`: the functions.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SSet Simplicial InfinityCat MonoidalCategory Pretriangulated Functor.LaxMonoidal
  Functor.OplaxMonoidal HopfAlgebra SatakeTheory Triangulated.CompactThick
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.Parabolic SatakeTheory.Tori PositiveGradedBialgebra
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H B Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing B] [HopfAlgebra k B] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions T.torus l)} [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {BG BL BM Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj} {ι : ParabolicFunctions T.torus l →ₐc[k] B}
  {ρ : B →ₐc[k] ParabolicFunctions T.torus l} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap monoidalPreadditiveColours

/-- Products of forms under a composite of monoidal functors. -/
theorem map_comp_form {A B C : Type*} [Category* A] [MonoidalCategory A] [Category* B]
    [MonoidalCategory B] [Category* C] [MonoidalCategory C] {F : A ⥤ C} [F.Monoidal] {G : A ⥤ B}
    [G.Monoidal] {F' : B ⥤ C} [F'.Monoidal] (c : F ≅ G ⋙ F') [NatTrans.IsMonoidal c.hom]
    {X₁ X₂ X₃ : A} {p : X₁ ⊗ X₂ ⟶ X₃} {e₁ : F'.obj (G.obj X₁) ⟶ 𝟙_ C}
    {e₂ : F'.obj (G.obj X₂) ⟶ 𝟙_ C} {e₃ : F'.obj (G.obj X₃) ⟶ 𝟙_ C}
    (h : F'.map (μ G _ _ ≫ G.map p) ≫ e₃ = δ F' _ _ ≫ (e₁ ⊗ₘ e₂) ≫ (λ_ _).hom) :
    F.map p ≫ c.hom.app X₃ ≫ e₃ =
      δ F _ _ ≫ (c.hom.app X₁ ≫ e₁ ⊗ₘ c.hom.app X₂ ≫ e₂) ≫ (λ_ _).hom := by
  have h₁ := NatTrans.IsMonoidal.tensor (τ := c.hom) X₁ X₂
  have h₂ := c.hom.naturality p
  rw [comp_μ] at h₁
  dsimp only [Functor.comp_map] at h₂
  rw [← cancel_epi (μ F X₁ X₂), reassoc_of% h₂, reassoc_of% h₁, ← F'.map_comp_assoc, h,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom_assoc]

/-- **The functions on the local systems of a parabolic subgroup** with a reduction at `x` are a
telescope on the local systems of `G × 𝔾ₘ`.  On the local systems of the Levi subgroup its maps are
values at `x` of multiplicative forms. -/
theorem exists_namedFunctions_parabolicSystems (hH : IsReductive k H)
    (hη : IsClassifyingStack k H η) (hηL : IsClassifyingStack k _ ηL)
    (hηM : IsClassifyingStack k B ηM)
    -- the parabolic subgroup and its character
    (hl : T.IsDominant l) (hl₀ : ∃ α ∈ T.roots, l α ≠ 0)
    (hD : IsLeviDatum T.torus l
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ ζ)
    (D : ParabolicStack
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ η ηM)
    (hd : IsCellFunction T.torus l d g) {ω : Λ} (hω : T.torus d = AddMonoidAlgebra.single ω 1)
    (hlω : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → (l α = 0 ↔ c ω = 0))
    {j : D.stack ⟶ prod BG BL}
    (hj : IsInducedClassifyingMap (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g) D.toStack (productClassifyingMap η ηL) j)
    -- the cone
    {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
      (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
    {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    -- the multiples of the highest weight
    {V : ℕ → FDComod.{u, u} k H} [∀ n, Simple (V n)] {v : ∀ n, V n} (hv : ∀ n, v n ≠ 0)
    (hvg : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor
      (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions T.torus l))
    {O : ℕ → ColoursQCoh hm (prod BG BL)} (hO : ∀ n, IsRepresentationClass
      (productClassifyingMap η ηL) (degreeZero (FDComod.externalTensor (V n)
        (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
          (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton (O n)))
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj (O 1)} (hκ : κ ≠ 0)
    {p : ∀ n, O 1 ⊗ O n ⟶ O (n + 1)} (hp : ∀ n, p n ≠ 0)
    -- functions on the local systems on the cone
    {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
    {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
      (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
    {u : 𝓜 ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x _)).obj (O 1)}
    (hu : (pullbackColourMap hm (localSystemsMap X f)).map u ≫ functionsMap α _ =
      α ≫ valueVector x κ) :
    let E := pullbackColourMap hm (evaluationAt x (prod BG BL))
    let i : reducedSystems x D.ofLevi ⟶ localSystems X (prod BG BL) :=
      fibreProduct.fst _ _ ≫ localSystemsMap X j
    let J := pullbackColourMap hm (D.ofLevi ≫ j)
    let I := pullbackColourMap hm (localSystemsMap X (D.ofLevi ≫ j))
    HasPerfectFibres i ∧ ∃ (𝓡 : ColoursQCoh hm (localSystems X (prod BG BL)))
      (γ : (pullbackColourMap hm i).obj 𝓡 ⟶ 𝟙_ _) (a : _ ⟶ 𝓡) (b : 𝓡 ⟶ _) (ψ : I.obj 𝓜 ⟶ 𝟙_ _)
      (e : ∀ n, J.obj (O n) ⟶ 𝟙_ _),
      (∀ N, Function.Bijective fun φ : N ⟶ 𝓡 => (pullbackColourMap hm i).map φ ≫ γ) ∧
        Triangle.mk (telescopeMap.{u} (fun n => 𝓜 ⊗ E.obj (O n)) fun n =>
          u ▷ _ ≫ (α_ _ _ _).hom ≫ 𝓜 ◁ (μ E _ _ ≫ E.map (p n))) a b ∈
            distTriang (ColoursQCoh hm (localSystems X (prod BG BL))) ∧
        (∀ n, e n ≠ 0) ∧
        (∀ n, J.map (p n) ≫ e (n + 1) = δ J _ _ ≫ (e 1 ⊗ₘ e n) ≫ (λ_ _).hom) ∧
        ∀ n : ℕ, I.map (Sigma.ι (fun n : ULift.{u} ℕ => 𝓜 ⊗ E.obj (O n.down)) ⟨n⟩ ≫ a) ≫
            imageForm (pullbackColourMapOfEq hm (toReducedSystems_comp x D.ofLevi j rfl)) γ =
          δ I _ _ ≫ (ψ ⊗ₘ formAt x _ (e n)) ≫ (λ_ _).hom := by
  intro E i J I
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) := (isReductive_addMonoidAlgebra k ℤ).1
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := H) inferInstance inferInstance
  have hΓ := isClassifyingStack_productClassifyingMap hη hηL
  obtain ⟨K, S, hS, t, hJ, hSJ, hSκ, ht, htj⟩ :=
    exists_splitPart hH hl hl₀ hd hω hlω hη hηL D hj hf (hO 1) hκ
  obtain ⟨C, a, b, hC⟩ := distinguished_cocone_triangle (telescopeMap.{u}
    (fun n => (pullbackColourMap hm f).obj (O n)) fun n =>
      (λ_ _).inv ≫ κ ▷ _ ≫ μ (pullbackColourMap hm f) _ _ ≫ (pullbackColourMap hm f).map (p n))
  obtain ⟨β, hβ, he, he'⟩ :=
    exists_functions_orbit_mul hH hη hηL hηM hl hD D hd hj hv hvg hO hp hS hSκ ht htj hC
  have hb : IsAffineMorphism (Hom.points (D.ofLevi ≫ t ≫ subprestackMap Z hS)) := by
    have hB := hD.isReductive hH
    have := hB.1
    have := hD.finiteType
    have := hD.connectedSpace
    obtain ⟨ν, hν⟩ := hB.exists_isNormalizedIntegral
    refine isAffineMorphism_of_comp_affine _ (hf.isAffineMorphism hΓ) ?_
    rw [Category.assoc, Category.assoc, htj]
    refine isAffineMorphism_of_isNormalizedIntegral hΓ hηM (π := ι.comp (graphHom _ g)) ?_ hν
      (Tori.isInducedClassifyingMap_comp D.isInduced_ofLevi hj)
    exact (show Function.Surjective ι from fun b => ⟨ρ b, DFunLike.congr_fun hD.comp_eq b⟩).comp
      (surjective_graphHom hD.surjective)
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have ha := isAffineMorphism_localSystemsMap (X := X) hf.leftFibrations_points
    (hf.isAffineMorphism hΓ)
  have hq : fibreProduct.fst _ _ ≫ localSystemsMap X (t ≫ subprestackMap Z hS ≫ f) = i :=
    congrArg (fibreProduct.fst _ _ ≫ localSystemsMap X ·) htj
  have hi : HasPerfectFibres i := hasPerfectFibres_of_isAffineMorphism
    (hq ▸ isAffineMorphism_reducedSystems_comp x hJ hS hSJ ht hb ha)
  obtain ⟨𝓡, γ, a', b', hγ, h, hn⟩ :=
    exists_namedTriangle_functions x hJ hS hSJ ht hb hβ hC ha hα hu htj rfl
  let G := pullbackColourMap hm f
  let F' := pullbackColourMap hm (D.ofLevi ≫ t ≫ subprestackMap Z hS)
  let c : J ≅ G ⋙ F' := pullbackColourMapOfEq hm (by simp [← htj])
  refine ⟨hi, 𝓡, γ, a', b', _, fun n => _, hγ, h, fun n => ?_, fun n => ?_, hn⟩
  · exact fun h => he n ((cancel_epi (c.hom.app (O n))).1 (h.trans comp_zero.symm))
  · exact map_comp_form c (he' n)

end MainEquivalence

end
