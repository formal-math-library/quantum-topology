import Canon.Lemmas.Supplements.ChainAlgebra.DegenerateSimplices
import Canon.StatementNotions.SimplicialMonoidChains

/-!
# The algebra of normalised chains of a simplicial monoid

The degenerate simplices of a simplicial monoid span an ideal of its chain algebra, closed under the
boundary.  The quotient is the algebra of normalised chains, and the projection is a
quasi-isomorphism: the chain algebra and its normalised form have the same homology algebra.

## Main definitions

* `Supplements.ChainAlgebra.normalizedChainAlgebra R`: the normalised chain algebra, as a functor.
* `Supplements.ChainAlgebra.toNormalizedChainAlgebra R`: the projection, natural in the simplicial
  monoid.

## Main results

* `Supplements.ChainAlgebra.quasiIso_toNormalizedChainAlgebra`: it is a quasi-isomorphism.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite AlgebraicTopology.DoldKan MonObj
open ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction
open StatementNotions.ChainPairing StatementNotions.SimplicialMonoid

universe v u

noncomputable section

namespace Supplements.ChainAlgebra

section Retract

variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : C} {s : B ⟶ A} {π : A ⟶ B}

/-- A product of maps with sections is an epimorphism. -/
theorem epi_tensorHom (h : s ≫ π = 𝟙 B) {A' B' : C} {s' : B' ⟶ A'} {π' : A' ⟶ B'}
    (h' : s' ≫ π' = 𝟙 B') : Epi (π ⊗ₘ π') :=
  (SplitEpi.mk (s ⊗ₘ s') (by rw [tensorHom_comp_tensorHom, h, h', id_tensorHom_id])).epi

variable [MonObj A]

/-- The structure of a monoid on a quotient with a section. -/
abbrev quotientMonoid (h : s ≫ π = 𝟙 B) (hμ : (π ⊗ₘ π) ≫ (s ⊗ₘ s) ≫ μ[A] ≫ π = μ[A] ≫ π) :
    MonObj B where
  one := η[A] ≫ π
  mul := (s ⊗ₘ s) ≫ μ[A] ≫ π
  one_mul := by
    have : Epi (𝟙 (𝟙_ C) ⊗ₘ π) := epi_tensorHom (Category.comp_id _) h
    rw [← cancel_epi (𝟙 (𝟙_ C) ⊗ₘ π), id_tensorHom, whisker_exchange_assoc, comp_whiskerRight_assoc,
      ← tensorHom_def_assoc, hμ, one_mul_assoc, leftUnitor_naturality]
  mul_one := by
    have : Epi (π ⊗ₘ 𝟙 (𝟙_ C)) := epi_tensorHom h (Category.comp_id _)
    rw [← cancel_epi (π ⊗ₘ 𝟙 (𝟙_ C)), tensorHom_id, ← whisker_exchange_assoc,
      whiskerLeft_comp_assoc, ← tensorHom_def'_assoc, hμ, mul_one_assoc, rightUnitor_naturality]
  mul_assoc := by
    have : Epi ((π ⊗ₘ π) ⊗ₘ π) :=
      epi_tensorHom (by rw [tensorHom_comp_tensorHom, h, id_tensorHom_id]) h
    generalize hm : (s ⊗ₘ s) ≫ μ[A] ≫ π = m at hμ ⊢
    rw [← cancel_epi ((π ⊗ₘ π) ⊗ₘ π), ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hμ,
      associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hμ,
      Category.comp_id, ← Category.id_comp π, ← tensorHom_comp_tensorHom_assoc,
      ← tensorHom_comp_tensorHom_assoc, Category.id_comp, hμ, tensorHom_id, id_tensorHom,
      mul_assoc_assoc]

/-- A map of quotients beneath a homomorphism of monoids is a homomorphism. -/
theorem isMonHom_of_comp_eq [MonObj B] {A' B' : C} [MonObj A'] [MonObj B'] {π' : A' ⟶ B'}
    [IsMonHom π] [IsMonHom π'] (h : s ≫ π = 𝟙 B) {f : A ⟶ A'} [IsMonHom f] {g : B ⟶ B'}
    (e : π ≫ g = f ≫ π') : IsMonHom g where
  one_hom := by rw [← IsMonHom.one_hom π, Category.assoc, e, IsMonHom.one_hom_assoc,
    IsMonHom.one_hom]
  mul_hom := by
    have : Epi (π ⊗ₘ π) := epi_tensorHom h h
    rw [← cancel_epi (π ⊗ₘ π), ← IsMonHom.mul_hom_assoc, e, IsMonHom.mul_hom_assoc,
      IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, e]

end Retract

section Chains

variable {R : Type u} [CommRing R] {K L M : SSet.{u}}

/-- A linear map that vanishes on the degenerate simplices depends only on the normalised chain. -/
theorem apply_PInfty {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A]
    {f : (K.chainComplex (ModuleCat.of R R)).X n →ₗ[R] A}
    (hf : ∀ σ ∈ K.degenerate n, f (simplexChain R σ) = 0)
    (x : (K.chainComplex (ModuleCat.of R R)).X n) :
    f (((K.toNormalizedChainComplex (ModuleCat.of R R) ≫
      K.fromNormalizedChainComplex (ModuleCat.of R R)).f n).hom x) = f x := by
  let X' := ((SimplicialObject.whiskering _ _).obj
    (Limits.sigmaConst.obj (ModuleCat.of R R))).obj K
  let g : X' _⦋n⦌ ⟶ ModuleCat.of R A := ModuleCat.ofHom f
  have hg : DegeneraciesVanish g := by
    obtain _ | n := n
    · trivial
    · intro i
      refine Limits.Sigma.hom_ext _ _ fun σ => ?_
      have e : K.ιChainComplex σ ≫ X'.σ i = K.ιChainComplex (R := ModuleCat.of R R) (K.σ i σ) :=
        (Limits.Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)
      change K.ιChainComplex σ ≫ X'.σ i ≫ g = _
      rw [← Category.assoc, e]
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      exact hf _ (K.σ_mem_degenerate i σ)
  have h := (degeneraciesVanish_iff_QInfty_f_comp g).1 hg
  rw [SSet.toNormalizedChainComplex_fromNormalizedChainComplex]
  have h' := PInfty_f_add_QInfty_f (X := X') n =≫ g
  rw [Preadditive.add_comp, h, add_zero, Category.id_comp] at h'
  exact congr(ModuleCat.Hom.hom $h' x)

/-- A degenerate simplex is zero among the normalised chains. -/
theorem toNormalizedChainComplex_simplexChain {n : ℕ} {σ : K _⦋n⦌} (hσ : σ ∈ K.degenerate n) :
    ((K.toNormalizedChainComplex (ModuleCat.of R R)).f n).hom (simplexChain R σ) = 0 :=
  congr(ModuleCat.Hom.hom $(K.ιNormalizedChainComplex_eq_zero (R := ModuleCat.of R R) σ hσ) 1)

variable (pr : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌ → M _⦋n⦌)
  (hpr : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : L _⦋n⦌),
    M.map θ.op (pr n a b) = pr m (K.map θ.op a) (L.map θ.op b))

/-- The product of a degenerate simplex with any chain is zero among the normalised chains. -/
theorem pairing_degenerate_left {p q n : ℕ} (h : p + q = n) {σ : K _⦋p⦌} (hσ : σ ∈ K.degenerate p)
    (y : (L.chainComplex (ModuleCat.of R R)).X q) :
    ((M.toNormalizedChainComplex (ModuleCat.of R R)).f n).hom
      (pairing (ezHom R pr hpr) h (simplexChain R σ) y) = 0 := by
  suffices H : ((M.toNormalizedChainComplex (ModuleCat.of R R)).f n).hom ∘ₗ
      pairing (ezHom R pr hpr) h (simplexChain R σ) = 0 from congr($H y)
  refine chain_ext R fun τ => ?_
  rw [LinearMap.comp_apply, pairing_ezHom, map_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [map_zsmul, shuffleTerm,
    toNormalizedChainComplex_simplexChain (pr_mem_degenerate_left pr hpr hσ τ hS), smul_zero]

/-- The product of any chain with a degenerate simplex is zero among the normalised chains. -/
theorem pairing_degenerate_right {p q n : ℕ} (h : p + q = n)
    (x : (K.chainComplex (ModuleCat.of R R)).X p) {τ : L _⦋q⦌} (hτ : τ ∈ L.degenerate q) :
    ((M.toNormalizedChainComplex (ModuleCat.of R R)).f n).hom
      (pairing (ezHom R pr hpr) h x (simplexChain R τ)) = 0 := by
  suffices H : ((M.toNormalizedChainComplex (ModuleCat.of R R)).f n).hom ∘ₗ
      (pairing (ezHom R pr hpr) h).flip (simplexChain R τ) = 0 from congr($H x)
  refine chain_ext R fun σ => ?_
  rw [LinearMap.comp_apply, LinearMap.flip_apply, pairing_ezHom, map_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [map_zsmul, shuffleTerm,
    toNormalizedChainComplex_simplexChain (pr_mem_degenerate_right pr hpr h σ hτ hS), smul_zero]

/-- The product of two chains depends, among the normalised chains, only on the normalised
chains. -/
theorem ezHom_toNormalizedChainComplex :
    (K.toNormalizedChainComplex (ModuleCat.of R R) ⊗ₘ
        L.toNormalizedChainComplex (ModuleCat.of R R)) ≫
      (K.fromNormalizedChainComplex (ModuleCat.of R R) ⊗ₘ
        L.fromNormalizedChainComplex (ModuleCat.of R R)) ≫
      ezHom R pr hpr ≫ M.toNormalizedChainComplex (ModuleCat.of R R) =
        ezHom R pr hpr ≫ M.toNormalizedChainComplex (ModuleCat.of R R) := by
  rw [tensorHom_comp_tensorHom_assoc]
  refine pairing_ext fun {p q n} h x y => ?_
  rw [pairing_tensorHom, pairing_comp, pairing_comp]
  have hy := fun x' => apply_PInfty
    (f := ((M.toNormalizedChainComplex (ModuleCat.of R R)).f n).hom ∘ₗ
      pairing (ezHom R pr hpr) h x') (fun τ hτ => pairing_degenerate_right pr hpr h x' hτ) y
  have hx := apply_PInfty (f := ((M.toNormalizedChainComplex (ModuleCat.of R R)).f n).hom ∘ₗ
    (pairing (ezHom R pr hpr) h).flip y) (fun σ hσ => pairing_degenerate_left pr hpr h hσ y) x
  exact (hy _).trans hx

end Chains

section Algebra

variable (R : Type (max v u)) [CommRing R]

/-- The projection of the chains onto the normalised chains. -/
abbrev normalization (E : SimplicialObject MonCat.{v}) :
    ((chainAlgebra.{v, u} R).obj E).X ⟶
      (simplices.{v, u}.obj E).normalizedChainComplex (ModuleCat.of R R) :=
  (simplices.{v, u}.obj E).toNormalizedChainComplex (ModuleCat.of R R)

/-- The shuffle product descends to normalised chains. -/
theorem mul_normalization (E : SimplicialObject MonCat.{v}) :
    (normalization R E ⊗ₘ normalization R E) ≫
        ((simplices.{v, u}.obj E).fromNormalizedChainComplex (ModuleCat.of R R) ⊗ₘ
          (simplices.{v, u}.obj E).fromNormalizedChainComplex (ModuleCat.of R R)) ≫
        μ[((chainAlgebra.{v, u} R).obj E).X] ≫ normalization R E =
      μ[((chainAlgebra.{v, u} R).obj E).X] ≫ normalization R E := by
  change _ ≫ _ ≫ pontryaginProduct R E ≫ _ = pontryaginProduct R E ≫ _
  rw [pontryaginProduct_eq]
  exact ezHom_toNormalizedChainComplex _ _

/-- The structure of an algebra on the normalised chains of a simplicial monoid. -/
abbrev normalizedMonoid (E : SimplicialObject MonCat.{v}) :
    MonObj ((simplices.{v, u}.obj E).normalizedChainComplex (ModuleCat.of R R)) :=
  quotientMonoid (A := ((chainAlgebra.{v, u} R).obj E).X)
    ((simplices.{v, u}.obj E).fromNormalizedChainComplex_toNormalizedChainComplex _)
    (mul_normalization R E)

attribute [local instance] normalizedMonoid

/-- The projection is a homomorphism of algebras. -/
theorem isMonHom_normalization (E : SimplicialObject MonCat.{v}) :
    IsMonHom (normalization.{v, u} R E) where
  one_hom := rfl
  mul_hom := (mul_normalization R E).symm

attribute [local instance] isMonHom_normalization

/-- Maps of simplicial monoids induce homomorphisms of normalised chain algebras. -/
theorem isMonHom_normalizedChainComplexMap {E E' : SimplicialObject MonCat.{v}} (φ : E ⟶ E') :
    IsMonHom (SSet.normalizedChainComplexMap (simplices.{v, u}.map φ) (ModuleCat.of R R)) :=
  isMonHom_of_comp_eq (π := normalization R E) (π' := normalization R E')
    (f := ((chainAlgebra.{v, u} R).map φ).hom)
    ((simplices.{v, u}.obj E).fromNormalizedChainComplex_toNormalizedChainComplex _)
    (SSet.toNormalizedChainComplex_normalizedChainComplexMap _ _)

attribute [local instance] isMonHom_normalizedChainComplexMap

/-- The algebra of normalised chains of a simplicial monoid. -/
def normalizedChainAlgebra :
    SimplicialObject MonCat.{v} ⥤ Mon (ChainComplex (ModuleCat.{max v u} R) ℕ) where
  obj E := ⟨(simplices.{v, u}.obj E).normalizedChainComplex (ModuleCat.of R R)⟩
  map φ := ⟨SSet.normalizedChainComplexMap (simplices.{v, u}.map φ) (ModuleCat.of R R)⟩
  map_id E := Mon.Hom.ext ((SSet.normalizedChainComplexFunctorObj _).map_id (simplices.obj E))
  map_comp φ ψ := Mon.Hom.ext ((SSet.normalizedChainComplexFunctorObj _).map_comp
    (simplices.map φ) (simplices.map ψ))

/-- The projection from the chain algebra to the algebra of normalised chains. -/
def toNormalizedChainAlgebra : chainAlgebra.{v, u} R ⟶ normalizedChainAlgebra.{v, u} R where
  app E := @Mon.Hom.mk _ _ _ _ _ (normalization R E) (isMonHom_normalization R E)
  naturality _ _ _ := Mon.Hom.ext
    (SSet.toNormalizedChainComplex_normalizedChainComplexMap _ _).symm

/-- The chain algebra and the algebra of normalised chains are quasi-isomorphic. -/
theorem quasiIso_toNormalizedChainAlgebra (E : SimplicialObject MonCat.{v}) :
    QuasiIso ((toNormalizedChainAlgebra.{v, u} R).app E).hom :=
  inferInstanceAs (QuasiIso ((simplices.{v, u}.obj E).toNormalizedChainComplex (ModuleCat.of R R)))

/-- A degenerate simplex is zero in the algebra of normalised chains. -/
theorem toNormalizedChainAlgebra_degenerate {E : SimplicialObject MonCat.{v}} {n : ℕ}
    {σ : (simplices.{v, u}.obj E) _⦋n⦌} (hσ : σ ∈ (simplices.{v, u}.obj E).degenerate n) :
    (((toNormalizedChainAlgebra.{v, u} R).app E).hom.f n).hom (simplexChain R σ) = 0 :=
  toNormalizedChainComplex_simplexChain (R := R) hσ

end Algebra

end Supplements.ChainAlgebra

end
