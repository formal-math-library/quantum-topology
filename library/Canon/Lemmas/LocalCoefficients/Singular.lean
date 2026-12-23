import Canon.AlgebraicTopology.LocalCoefficients.Cellular
import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.Data.DFinsupp.Encodable
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Singular chains with local coefficients: generators, boundary, and the point

For a sheaf `E` of `K`-modules on `Y` and `φ : Z ⟶ Y`, the singular chains `C_n(Z; E)` are
finite sums of pairs `(σ, s)` of a singular simplex `σ` and a section `s` of `σ*E`.

* `singularChainsMap_apply_single`, `singularSimplicialModule_map_apply_single`,
  `alternatingFaceMapComplex_d_apply`: the maps of chains, the simplicial structure and the
  boundary on generators.
* `pullbackSections.evalEquiv`: over the point, sections of `σ*E` over a preconnected space are
  constant, and evaluation identifies them with the stalk `E_pt`.
* `singularChainComplexIsoAlternatingConst`: the singular chain complex of a one-point space
  over the point is the complex `E_pt ←0- E_pt ←𝟙- E_pt ←0- ⋯`.
* `singularHomologyZeroIsoStalk`: `H_0(pt; E) ≅ E_pt`.
* `countable_singularChains`: over the point, the chains of a countable discrete space with
  coefficients in a sheaf with countable stalk are countable.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology SimplexCategory Simplicial

noncomputable section

namespace TopCat.Sheaf

variable {K : Type u} [Field K]

section General

variable {Y : TopCat.{u}} (E : Y.Sheaf (ModuleCat.{u} K)) {Z : TopCat.{u}} (φ : Z ⟶ Y)

/-- The constant singular simplex at a point `z` of `Z`. -/
def SingularSimplex.const (z : Z) (n : SimplexCategory) : SingularSimplex φ n :=
  ⟨(ContinuousMap.const _ z, ContinuousMap.const _ (φ z)), rfl⟩

/-- In a space with at most one point every singular simplex is the constant one. -/
theorem SingularSimplex.eq_const [Subsingleton Z] {n : SimplexCategory}
    (p : SingularSimplex φ n) (z : Z) : p = SingularSimplex.const φ z n :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
    (p.2.symm.trans (ContinuousMap.ext fun _ => congrArg φ (Subsingleton.elim _ _))))

/-- A singular simplex of `φ : Z ⟶ Y` is a singular simplex of `Z`: its second component is
determined by the first. -/
def SingularSimplex.equiv (n : SimplexCategory) : SingularSimplex φ n ≃ C(toTop₀.obj n, Z) where
  toFun p := p.1.1
  invFun σ := ⟨(σ, φ.hom.comp σ), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2)
  right_inv _ := rfl

section ChainsMap

variable {E φ} {Y' Z' : TopCat.{u}} {E' : Y'.Sheaf (ModuleCat.{u} K)} {φ' : Z' ⟶ Y'}
  {n m : SimplexCategory}

open scoped Classical in
/-- On a chain supported on one simplex, `singularChainsMap F g` moves the simplex by `F` and
the coefficient by `g`. -/
theorem singularChainsMap_apply_single (F : SingularSimplex φ n → SingularSimplex φ' m)
    (g : ∀ p : SingularSimplex φ n,
      E.pullbackSections p.1.2 →ₗ[K] E'.pullbackSections (F p).1.2)
    (p : SingularSimplex φ n) (s : E.pullbackSections p.1.2) :
    singularChainsMap F g (DFinsupp.single p s) = DFinsupp.single (F p) (g p s) := by
  simp only [singularChainsMap, DFinsupp.lsum_single, LinearMap.comp_apply,
    DFinsupp.lsingle_apply]

end ChainsMap

open scoped Classical in
/-- The simplicial structure of the singular chains on a generator: `θ : m ⟶ n` restricts the
simplex and its section along `Δ^m → Δ^n`. -/
theorem singularSimplicialModule_map_apply_single {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (p : SingularSimplex φ n.unop) (s : E.pullbackSections p.1.2) :
    ((E.singularSimplicialModule φ).map θ).hom (DFinsupp.single p s) =
      DFinsupp.single (p.restrict (toTop₀.map θ.unop).hom)
        (pullbackSections.restrict E p.1.2 (toTop₀.map θ.unop).hom s) :=
  singularChainsMap_apply_single _ _ p s

/-- The differential of the alternating face map complex of a simplicial module, on elements. -/
theorem alternatingFaceMapComplex_d_apply (X : SimplicialObject (ModuleCat.{u} K)) (n : ℕ)
    (x : X.obj (op ⦋n + 1⦌)) :
    ((AlgebraicTopology.AlternatingFaceMapComplex.obj X).d (n + 1) n).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (X.δ i).hom x := by
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, ModuleCat.hom_sum,
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]

end General

section Point

variable (E : (TopCat.of PUnit.{u + 1}).Sheaf (ModuleCat.{u} K))

/-- Over the point, a section of `σ*E` over a preconnected space is a constant family in the
stalk `E_pt`. -/
theorem pullbackSections.apply_eq_of_preconnectedSpace {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (σ : C(T, TopCat.of PUnit.{u + 1})) (s : E.pullbackSections σ)
    (t t' : T) : (s.1 t : E.presheaf.stalk PUnit.unit) = s.1 t' := by
  have h : ∀ x ∈ E.pullbackSections σ, ∀ t, ∀ᶠ t' in 𝓝 t,
      (x t' : E.presheaf.stalk PUnit.unit) = x t := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro t
      obtain ⟨U, u, W, hW, h⟩ := hx t
      obtain ⟨hU, e⟩ := h t (mem_of_mem_nhds hW)
      filter_upwards [hW] with t' ht'
      obtain ⟨hU', e'⟩ := h t' ht'
      exact e'.trans e.symm
    | zero => exact fun t => Filter.Eventually.of_forall fun _ => rfl
    | add x y _ _ hx hy =>
      intro t
      filter_upwards [hx t, hy t] with t' h1 h2
      exact congrArg₂ (fun a b : E.presheaf.stalk PUnit.unit => a + b) h1 h2
    | smul c x _ hx =>
      intro t
      filter_upwards [hx t] with t' h1
      exact congrArg (fun a : E.presheaf.stalk PUnit.unit => c • a) h1
  exact IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq _).2 (h s.1 s.2)) t t'

/-- Over the point, every element of the stalk is the constant value of a section of `σ*E`. -/
theorem pullbackSections.exists_apply_eq {T : Type*} [TopologicalSpace T]
    (σ : C(T, TopCat.of PUnit.{u + 1})) (v : E.presheaf.stalk PUnit.unit) :
    ∃ s : E.pullbackSections σ, ∀ t, (s.1 t : E.presheaf.stalk PUnit.unit) = v := by
  obtain ⟨U, m, u, hu⟩ := Presheaf.exists_germ_eq E.presheaf v
  exact ⟨⟨fun t => (E.presheaf.germ U (σ t) m).hom u, Submodule.subset_span fun _ =>
    ⟨U, u, Set.univ, Filter.univ_mem, fun t' _ => ⟨m, rfl⟩⟩⟩, fun _ => hu⟩

/-- Over the point, evaluation at `t₀` identifies the sections of `σ*E` over a preconnected
space with the stalk `E_pt`. -/
def pullbackSections.evalEquiv {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (σ : C(T, TopCat.of PUnit.{u + 1})) (t₀ : T) :
    E.pullbackSections σ ≃ₗ[K] E.presheaf.stalk PUnit.unit :=
  LinearEquiv.ofBijective
    ((LinearMap.proj t₀ : (∀ t, E.presheaf.stalk (σ t)) →ₗ[K] E.presheaf.stalk PUnit.unit).comp
      (E.pullbackSections σ).subtype)
    ⟨fun s s' h => Subtype.ext (funext fun t =>
      (pullbackSections.apply_eq_of_preconnectedSpace E σ s t t₀).trans
        (h.trans (pullbackSections.apply_eq_of_preconnectedSpace E σ s' t₀ t))),
    fun v => (pullbackSections.exists_apply_eq E σ v).imp fun _ hs => hs t₀⟩

/-- The evaluation equivalence is evaluation. -/
theorem pullbackSections.evalEquiv_apply {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (σ : C(T, TopCat.of PUnit.{u + 1})) (t₀ : T) (s : E.pullbackSections σ) :
    pullbackSections.evalEquiv E σ t₀ s = s.1 t₀ :=
  rfl

variable {Z : TopCat.{u}} (ψ : Z ⟶ TopCat.of PUnit.{u + 1})

open scoped Classical in
/-- Over the point, the augmentation `C_n(Z; E) → E_pt`, `∑ (σ, s_σ) ↦ ∑ s_σ(t)`: the sum of the
(constant) values of the coefficients. -/
def singularChainsEval (n : SimplexCategory) :
    E.singularChains ψ n →ₗ[K] E.presheaf.stalk PUnit.unit :=
  DFinsupp.lsum ℕ fun p : SingularSimplex ψ n =>
    (pullbackSections.evalEquiv E p.1.2 (Classical.arbitrary _)).toLinearMap

open scoped Classical in
/-- The augmentation of a generator `(σ, s)` is the value of `s` at any point of the simplex. -/
theorem singularChainsEval_single (n : SimplexCategory) (p : SingularSimplex ψ n)
    (s : E.pullbackSections p.1.2) (t : toTop₀.obj n) :
    singularChainsEval E ψ n (DFinsupp.single p s) = s.1 t :=
  (DFinsupp.lsum_single ℕ _ _ _).trans
    (pullbackSections.apply_eq_of_preconnectedSpace E p.1.2 s _ t)

open scoped Classical in
/-- Over the point, the augmentations form a map from the simplicial module of singular chains
to the constant simplicial module on the stalk `E_pt`. -/
def singularAugmentation : E.singularSimplicialModule ψ ⟶
    (Functor.const _).obj (E.presheaf.stalk PUnit.unit) where
  app n := ModuleCat.ofHom (singularChainsEval E ψ n.unop)
  naturality n m θ := by
    refine ModuleCat.hom_ext (DFinsupp.lhom_ext fun p s => ?_)
    change singularChainsEval E ψ m.unop
      (((E.singularSimplicialModule ψ).map θ).hom (DFinsupp.single p s)) =
        singularChainsEval E ψ n.unop (DFinsupp.single p s)
    rw [singularSimplicialModule_map_apply_single,
      singularChainsEval_single E ψ _ _ _ (Classical.arbitrary _),
      singularChainsEval_single E ψ _ p s
        ((toTop₀.map θ.unop).hom (Classical.arbitrary _))]
    rfl

/-- For a countable discrete space over the point and a sheaf with countable stalk, the singular
chains in each degree are countable: a direct sum of countably many copies of the stalk. -/
theorem countable_singularChains [Countable Z] [DiscreteTopology Z]
    [Countable (E.presheaf.stalk PUnit.unit)] (n : SimplexCategory) :
    Countable (E.singularChains ψ n) := by
  have hinj : Function.Injective fun p : SingularSimplex ψ n =>
      p.1.1 (Classical.arbitrary _) := fun p q h =>
    (SingularSimplex.equiv ψ n).injective (ContinuousMap.ext fun t =>
      ((PreconnectedSpace.constant inferInstance p.1.1.continuous).trans h).trans
        (PreconnectedSpace.constant inferInstance q.1.1.continuous))
  have : Countable (SingularSimplex ψ n) := hinj.countable
  have : ∀ p : SingularSimplex ψ n, Countable (E.pullbackSections p.1.2) := fun p =>
    (pullbackSections.evalEquiv E p.1.2 (Classical.arbitrary _)).injective.countable
  infer_instance

section Unique

variable [Unique Z]

open scoped Classical in
/-- For a one-point space over the point the augmentation `C_n(Z; E) → E_pt` is bijective. -/
theorem singularChainsEval_bijective (n : SimplexCategory) :
    Function.Bijective (singularChainsEval E ψ n) := by
  have hc : ∀ c : E.singularChains ψ n, c = DFinsupp.single (SingularSimplex.const ψ default n)
      (c (SingularSimplex.const ψ default n)) := fun c =>
    DFinsupp.ext fun q => by rw [SingularSimplex.eq_const ψ q default, DFinsupp.single_eq_same]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c h => ?_
    rw [hc c, singularChainsEval_single E ψ n _ _ (Classical.arbitrary _)] at h
    rw [hc c, (pullbackSections.evalEquiv E _ (Classical.arbitrary _)).injective
      (h.trans (map_zero _).symm), DFinsupp.single_zero]
  · intro v
    obtain ⟨s, hs⟩ := pullbackSections.exists_apply_eq E
      (SingularSimplex.const ψ default n).1.2 v
    exact ⟨DFinsupp.single _ s,
      (singularChainsEval_single E ψ n _ s (Classical.arbitrary _)).trans (hs _)⟩

/-- The singular chains of a one-point space over the point form the constant simplicial module
on the stalk `E_pt`. -/
def singularSimplicialModuleIsoConst : E.singularSimplicialModule ψ ≅
    (Functor.const _).obj (E.presheaf.stalk PUnit.unit) :=
  NatIso.ofComponents (fun n => (LinearEquiv.ofBijective (singularChainsEval E ψ n.unop)
    (singularChainsEval_bijective E ψ n.unop)).toModuleIso)
    (by intro n m θ; exact (singularAugmentation E ψ).naturality θ)

/-- The singular chain complex of a one-point space over the point is the complex
`E_pt ←0- E_pt ←𝟙- E_pt ←0- ⋯`. -/
def singularChainComplexIsoAlternatingConst : E.singularChainComplex ψ ≅
    ChainComplex.alternatingConst.obj (E.presheaf.stalk PUnit.unit) :=
  (AlgebraicTopology.alternatingFaceMapComplex _).mapIso (singularSimplicialModuleIsoConst E ψ) ≪≫
    AlgebraicTopology.alternatingFaceMapComplexConst.app _

end Unique

/-- `H_0(pt; E) ≅ E_pt`. -/
def singularHomologyZeroIsoStalk : E.singularHomology 0 ≅ E.presheaf.stalk PUnit.unit :=
  (HomologicalComplex.homologyFunctor _ _ 0).mapIso
      (singularChainComplexIsoAlternatingConst E (𝟙 _)) ≪≫
    ChainComplex.alternatingConstHomologyZero _

end Point

end TopCat.Sheaf
