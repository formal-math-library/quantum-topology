/-
Singular chains and homology of a disjoint union.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Convex.Topology
import Canon.Lemmas.SingularHomology.ChainFunctional
import Canon.Lemmas.SingularHomology.SimplexChain
import Canon.Lemmas.Torsion.Bridge

/-!
# Singular chains of a disjoint union

For two spaces `X` and `Y`, a singular simplex of the disjoint union `X ⊕ Y` lies in `X` or in
`Y`, because a simplex is connected.  Hence the singular chains of `X ⊕ Y` are the direct sum of
those of `X` and of `Y`, and so is the singular homology:

* `AlgebraicTopology.exists_comp_inl_or_comp_inr`: a singular simplex of `X ⊕ Y` factors
  through one of the two inclusions;
* `AlgebraicTopology.exists_eq_map_inl_add_map_inr`: every singular chain of `X ⊕ Y` is the sum
  of the images of a chain of `X` and of a chain of `Y`;
* `AlgebraicTopology.eq_zero_of_map_inl_add_map_inr_eq_zero`: such a sum vanishes only if both
  chains vanish;
* `AlgebraicTopology.eq_zero_of_homologyMap_inl_add_homologyMap_inr_eq_zero`: the same for
  homology classes.

Chains and homology have integer coefficients, as in the files on Euler structures.
-/

universe u

open CategoryTheory

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two additive maps on singular chains that agree on the chains of all singular simplices are
equal. -/
theorem addMonoidHom_ext_simplexChain {n : ℕ} {M : Type u} [AddCommGroup M]
    {φ ψ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of X)).X n →+ M}
    (h : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), φ (simplexChain σ) = ψ (simplexChain σ)) :
    φ = ψ := by
  have key := linearMap_ext_simplexChain
    (φ := (⟨⟨φ, φ.map_add⟩, fun m x => by simpa using map_intCast_smul φ ℤ ℤ m x⟩ :
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
          (TopCat.of X)).X n →ₗ[ℤ] M))
    (ψ := (⟨⟨ψ, ψ.map_add⟩, fun m x => by simpa using map_intCast_smul ψ ℤ ℤ m x⟩ :
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
          (TopCat.of X)).X n →ₗ[ℤ] M)) h
  exact AddMonoidHom.ext fun c => LinearMap.congr_fun key c

/-- A singular simplex of a disjoint union `X ⊕ Y` lies in `X` or in `Y`: it factors through
one of the two inclusions. -/
theorem exists_comp_inl_or_comp_inr {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X ⊕ Y)) : (∃ τ :
    C(stdSimplex ℝ (Fin (n + 1)), X),
      σ = (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp τ) ∨
    ∃ τ : C(stdSimplex ℝ (Fin (n + 1)), Y),
      σ = (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp τ := by
  have hc : ConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isConnected_iff_connectedSpace.1 ((convex_stdSimplex ℝ (Fin (n + 1))).isConnected
      ⟨_, (stdSimplex.vertex (0 : Fin (n + 1))).2⟩)
  have hr : IsConnected (Set.range σ) := isConnected_range σ.continuous
  rcases Sum.isConnected_iff.1 hr with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · left
    obtain ⟨x₀, -⟩ := ht.nonempty
    refine ⟨⟨fun s => Sum.elim id (fun _ => x₀) (σ s),
      (continuous_id.sumElim continuous_const).comp σ.continuous⟩, ?_⟩
    ext s
    obtain ⟨x, -, hx⟩ : σ s ∈ Sum.inl '' t := h ▸ Set.mem_range_self s
    show σ s = Sum.inl (Sum.elim id (fun _ => x₀) (σ s))
    rw [← hx]
    rfl
  · right
    obtain ⟨y₀, -⟩ := ht.nonempty
    refine ⟨⟨fun s => Sum.elim (fun _ => y₀) id (σ s),
      (continuous_const.sumElim continuous_id).comp σ.continuous⟩, ?_⟩
    ext s
    obtain ⟨y, -, hy⟩ : σ s ∈ Sum.inr '' t := h ▸ Set.mem_range_self s
    show σ s = Sum.inr (Sum.elim (fun _ => y₀) id (σ s))
    rw [← hy]
    rfl

/-- For an injective continuous map `f : A → Z` and a continuous map `g : B → Z` whose image
does not meet that of `f`, there is an additive map from the singular chains of `Z` to those of
`A` that sends the chain of `f ∘ τ` to the chain of `τ` and kills the chain of every `g ∘ τ`. -/
theorem exists_addMonoidHom_simplexChain_comp {A B Z : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Z] (f : C(A, Z)) (g : C(B, Z))
    (hf : Function.Injective f) (hfg : ∀ a b, f a ≠ g b) (n : ℕ) :
    ∃ P : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of Z)).X n →+ (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of A)).X n,
      (∀ τ : C(stdSimplex ℝ (Fin (n + 1)), A), P (simplexChain (f.comp τ)) = simplexChain τ) ∧
      ∀ τ : C(stdSimplex ℝ (Fin (n + 1)), B), P (simplexChain (g.comp τ)) = 0 := by
  classical
  obtain ⟨P, hP⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := Z) (n := n)
    (fun σ => if h : ∃ τ : C(stdSimplex ℝ (Fin (n + 1)), A), σ = f.comp τ
      then simplexChain (Classical.choose h) else 0)
  refine ⟨P.toAddMonoidHom, fun τ => ?_, fun τ => ?_⟩
  · have h : ∃ τ' : C(stdSimplex ℝ (Fin (n + 1)), A), f.comp τ = f.comp τ' := ⟨τ, rfl⟩
    rw [LinearMap.toAddMonoidHom_coe, hP, dif_pos h]
    congr 1
    ext s
    exact (hf (congrFun (congrArg DFunLike.coe (Classical.choose_spec h)) s)).symm
  · rw [LinearMap.toAddMonoidHom_coe, hP, dif_neg]
    rintro ⟨τ', h⟩
    exact hfg _ _ (congrFun (congrArg DFunLike.coe h) (stdSimplex.vertex 0)).symm

/-- The projection of the singular chains of `X ⊕ Y` onto those of `X` and onto those of `Y`:
two additive maps `P` and `Q` with `P ∘ inl = id`, `P ∘ inr = 0`, `Q ∘ inr = id`, `Q ∘ inl = 0`
and `inl ∘ P + inr ∘ Q = id`. -/
theorem exists_addMonoidHom_sum (n : ℕ) :
    ∃ (P : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of (X ⊕ Y))).X n →+ (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n)
      (Q : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
          (TopCat.of (X ⊕ Y))).X n →+ (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).X n),
      (∀ a, P (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f n).hom a) =
        a) ∧
      (∀ b, P (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f n).hom b) =
        0) ∧
      (∀ b, Q (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f n).hom b) =
        b) ∧
      (∀ a, Q (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f n).hom a) =
        0) ∧
      ∀ c, c =
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f n).hom (P c) +
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f n).hom (Q c) := by
  obtain ⟨P, hP1, hP2⟩ := exists_addMonoidHom_simplexChain_comp
    (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)) (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y))
    Sum.inl_injective (fun _ _ => Sum.inl_ne_inr) n
  obtain ⟨Q, hQ1, hQ2⟩ := exists_addMonoidHom_simplexChain_comp
    (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)) (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y))
    Sum.inr_injective (fun _ _ => Sum.inr_ne_inl) n
  set i₁ := ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
      (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f
    n).hom.toAddMonoidHom with hi₁
  set i₂ := ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
      (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f
    n).hom.toAddMonoidHom with hi₂
  have h1 : P.comp i₁ = AddMonoidHom.id _ := addMonoidHom_ext_simplexChain fun τ => by
    rw [AddMonoidHom.comp_apply, hi₁, LinearMap.toAddMonoidHom_coe, map_simplexChain, hP1]
    rfl
  have h2 : P.comp i₂ = 0 := addMonoidHom_ext_simplexChain fun τ => by
    rw [AddMonoidHom.comp_apply, hi₂, LinearMap.toAddMonoidHom_coe, map_simplexChain, hP2]
    rfl
  have h3 : Q.comp i₂ = AddMonoidHom.id _ := addMonoidHom_ext_simplexChain fun τ => by
    rw [AddMonoidHom.comp_apply, hi₂, LinearMap.toAddMonoidHom_coe, map_simplexChain, hQ1]
    rfl
  have h4 : Q.comp i₁ = 0 := addMonoidHom_ext_simplexChain fun τ => by
    rw [AddMonoidHom.comp_apply, hi₁, LinearMap.toAddMonoidHom_coe, map_simplexChain, hQ2]
    rfl
  have h5 : AddMonoidHom.id _ = i₁.comp P + i₂.comp Q := addMonoidHom_ext_simplexChain fun σ => by
    rw [AddMonoidHom.id_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply]
    rcases exists_comp_inl_or_comp_inr σ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
    · rw [hP1, hQ2, map_zero, add_zero, hi₁, LinearMap.toAddMonoidHom_coe, map_simplexChain]
    · rw [hP2, hQ1, map_zero, zero_add, hi₂, LinearMap.toAddMonoidHom_coe, map_simplexChain]
  exact ⟨P, Q, fun a => DFunLike.congr_fun h1 a, fun b => DFunLike.congr_fun h2 b,
    fun b => DFunLike.congr_fun h3 b, fun a => DFunLike.congr_fun h4 a,
    fun c => DFunLike.congr_fun h5 c⟩

/-- **Singular chains of a disjoint union.** Every singular chain of `X ⊕ Y` is the sum of the
image of a chain of `X` and the image of a chain of `Y`. -/
theorem exists_eq_map_inl_add_map_inr {n : ℕ} (c : (((singularChainComplexFunctor
    (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of (X ⊕ Y))).X n) :
    ∃ (a : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of X)).X n) (b : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).X n),
      c = ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f n).hom a +
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f n).hom b := by
  obtain ⟨P, Q, -, -, -, -, h⟩ := exists_addMonoidHom_sum (X := X) (Y := Y) n
  exact ⟨P c, Q c, h c⟩

/-- **Singular chains of a disjoint union are independent.** If the sum of the images in
`X ⊕ Y` of a chain of `X` and of a chain of `Y` vanishes, then both chains vanish. -/
theorem eq_zero_of_map_inl_add_map_inr_eq_zero {n : ℕ} {a : (((singularChainComplexFunctor
    (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n}
    {b : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of Y)).X n}
    (h : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f n).hom a +
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f n).hom b = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨P, Q, h1, h2, h3, h4, -⟩ := exists_addMonoidHom_sum (X := X) (Y := Y) n
  constructor
  · have e := congrArg P h
    rwa [map_add, map_zero, h1, h2, add_zero] at e
  · have e := congrArg Q h
    rwa [map_add, map_zero, h3, h4, zero_add] at e

/-- **Singular homology of a disjoint union.** If the sum of the images in `Hₙ(X ⊕ Y)` of a
class of `Hₙ(X)` and of a class of `Hₙ(Y)` vanishes, then both classes vanish. -/
theorem eq_zero_of_homologyMap_inl_add_homologyMap_inr_eq_zero {n : ℕ}
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    {h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)}
    (e : (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).hom h +
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).hom h' = 0) :
    h = 0 ∧ h' = 0 := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ n)) h
  obtain ⟨z', rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).homologyπ n)) h'
  -- the cycle of `X ⊕ Y` made of the two cycles, its class and its chain
  have n1 := congrArg (fun k => k.hom z) (HomologicalComplex.homologyπ_naturality
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))) n)
  have n2 := congrArg (fun k => k.hom z') (HomologicalComplex.homologyπ_naturality
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))) n)
  have i1 := congrArg (fun k => k.hom z) (HomologicalComplex.cyclesMap_i
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))) n)
  have i2 := congrArg (fun k => k.hom z') (HomologicalComplex.cyclesMap_i
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n1 n2 i1 i2
  have hcls : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of (X ⊕ Y))).homologyπ n).hom
      ((HomologicalComplex.cyclesMap
        (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))) n).hom z +
      (HomologicalComplex.cyclesMap
        (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))) n).hom z') = 0 := by
    rw [map_add, ← n1, ← n2]
    exact e
  obtain ⟨w, hw⟩ := (Torsion.homologyπ_eq_zero_iff _ n _).1 hcls
  obtain ⟨a, b, rfl⟩ := exists_eq_map_inl_add_map_inr w
  have c1 := congrArg (fun k => k.hom a)
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).comm (n + 1) n)
  have c2 := congrArg (fun k => k.hom b)
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).comm (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at c1 c2
  rw [map_add, map_add, i1, i2, c1, c2] at hw
  have hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
      (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f n).hom
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
            (TopCat.of X)).d (n + 1) n).hom a -
          ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
              (TopCat.of X)).iCycles n).hom z) +
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f n).hom
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
            (TopCat.of Y)).d (n + 1) n).hom b -
          ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
              (TopCat.of Y)).iCycles n).hom z') = 0 := by
    rw [map_sub, map_sub, sub_add_sub_comm, hw, sub_self]
  obtain ⟨ha, hb⟩ := eq_zero_of_map_inl_add_map_inr_eq_zero hz
  exact ⟨(Torsion.homologyπ_eq_zero_iff _ n z).2 ⟨a, sub_eq_zero.1 ha⟩,
    (Torsion.homologyπ_eq_zero_iff _ n z').2 ⟨b, sub_eq_zero.1 hb⟩⟩

end AlgebraicTopology
