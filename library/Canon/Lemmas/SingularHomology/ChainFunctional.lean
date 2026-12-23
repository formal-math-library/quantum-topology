/-
Linear functionals on singular chains, and what they say about cycles.
-/
import Canon.Lemmas.SingularHomology.SimplexChain
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Functionals on singular chains

The chains of single singular simplices freely generate Mathlib's singular chain groups.  This
file draws the consequences that explicit computations need, without identifying the chain group
with a type of finitely supported functions:

* `AlgebraicTopology.exists_linearMap_simplexChain`: every integer weight on singular simplices
  extends to a linear functional on chains; `exists_linearMap_simplexChain_of_addCommGroup` is the
  same for weights in an abelian group, and `linearMap_ext_simplexChain` says that such an
  extension is unique.
* `AlgebraicTopology.sum_ite_eq_zero_of_sum_smul_simplexChain_eq_zero`: in a vanishing integer
  combination of simplex chains, the coefficients of each singular simplex add up to zero.
* `AlgebraicTopology.exists_ne_face_eq_of_d_eq_zero`: in a combination of simplices with
  vanishing boundary every face occurs a second time.
* `AlgebraicTopology.exists_cycles_of_d_eq_zero`: a chain with vanishing boundary underlies a
  cycle.
* `AlgebraicTopology.exists_linearMap_homology`: a functional on chains that kills boundaries
  descends to homology.
-/

universe u

open CategoryTheory Opposite Simplicial Limits

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- Any integer-valued weight on singular `n`-simplices extends to a linear functional on
singular `n`-chains. -/
theorem exists_linearMap_simplexChain {n : ℕ} (w : C(stdSimplex ℝ (Fin (n + 1)), X) → ℤ) :
    ∃ φ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ] ℤ,
      ∀ σ, φ (simplexChain σ) = w σ := by
  let f : ∀ x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
      ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ ModuleCat.of ℤ (ULift.{u} ℤ) := fun x =>
    ModuleCat.ofHom ((w (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) x)) • LinearMap.id)
  let Φ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n ⟶ ModuleCat.of ℤ (ULift.{u} ℤ) :=
    Sigma.desc f
  refine ⟨(ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap ∘ₗ Φ.hom, fun σ => ?_⟩
  have h : SSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ))
      (TopCat.toSSet.obj (TopCat.of X)) ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ) ≫
        Φ = f ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ) := Sigma.ι_desc _ _
  have h2 := congrArg (fun g => g.hom (ULift.up 1 : ULift.{u} ℤ)) h
  have h3 : Φ.hom (simplexChain σ) =
      (f ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ)).hom (ULift.up 1) := h2
  simp only [LinearMap.comp_apply]
  rw [h3]
  simp [f]

/-- Two linear maps on singular chains that agree on the chains of all singular simplices are
equal. -/
theorem linearMap_ext_simplexChain {n : ℕ} {M : Type u} [AddCommGroup M]
    {φ ψ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ] M}
    (h : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), φ (simplexChain σ) = ψ (simplexChain σ)) :
    φ = ψ := by
  have key : (ModuleCat.ofHom φ : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
      (ModuleCat.of ℤ (ULift.{u} ℤ))).X n ⟶ ModuleCat.of ℤ M) = ModuleCat.ofHom ψ := by
    apply SSet.chainComplex_hom_ext
    intro x
    have hx := h (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) x)
    unfold simplexChain at hx
    rw [Equiv.symm_apply_apply] at hx
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨m⟩
    have hm : (ULift.up m : ULift.{u} ℤ) = m • ULift.up 1 := by
      apply ULift.ext
      simp
    rw [hm, map_zsmul, map_zsmul]
    exact congrArg (fun c => m • c) hx
  exact congrArg ModuleCat.Hom.hom key

/-- Any weight on singular `n`-simplices with values in an abelian group extends to an additive
map on singular `n`-chains. -/
theorem exists_linearMap_simplexChain_of_addCommGroup {n : ℕ} {M : Type u} [AddCommGroup M]
    (w : C(stdSimplex ℝ (Fin (n + 1)), X) → M) :
    ∃ φ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ] M,
      ∀ σ, φ (simplexChain σ) = w σ := by
  let f : ∀ x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
      ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ ModuleCat.of ℤ M := fun x =>
    ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ M
      (w (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) x))).comp
        (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap)
  let Φ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n ⟶ ModuleCat.of ℤ M :=
    Sigma.desc f
  refine ⟨Φ.hom, fun σ => ?_⟩
  have h : SSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ))
      (TopCat.toSSet.obj (TopCat.of X)) ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ) ≫
        Φ = f ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ) := Sigma.ι_desc _ _
  have h2 := congrArg (fun g => g.hom (ULift.up 1 : ULift.{u} ℤ)) h
  have h3 : Φ.hom (simplexChain σ) =
      (f ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ)).hom (ULift.up 1) := h2
  rw [h3]
  simp [f]

/-- In a vanishing integer combination of chains of singular simplices, the coefficients of the
terms carried by any one singular simplex add up to zero. -/
theorem sum_ite_eq_zero_of_sum_smul_simplexChain_eq_zero {n : ℕ} {ι : Type*} [Fintype ι]
    (τ : ι → C(stdSimplex ℝ (Fin (n + 1)), X)) (m : ι → ℤ)
    (h : ∑ i, m i • simplexChain (τ i) = 0) (τ₀ : C(stdSimplex ℝ (Fin (n + 1)), X))
    [DecidablePred fun i => τ i = τ₀] :
    ∑ i, (if τ i = τ₀ then m i else 0) = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_linearMap_simplexChain (X := X) (n := n)
    (fun σ => if σ = τ₀ then 1 else 0)
  have h1 := congrArg φ h
  rw [map_sum, map_zero] at h1
  have h2 : ∑ i, (if τ i = τ₀ then m i else 0) = ∑ i, φ (m i • simplexChain (τ i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hφ]
    split_ifs <;> simp
  rw [h2, h1]

/-- Distinct singular simplices carry distinct chains. -/
theorem simplexChain_injective {n : ℕ} :
    Function.Injective (simplexChain : C(stdSimplex ℝ (Fin (n + 1)), X) → _) := by
  classical
  intro σ τ h
  by_contra hne
  obtain ⟨φ, hφ⟩ := exists_linearMap_simplexChain (X := X) (n := n)
    (fun ρ => if ρ = σ then 1 else 0)
  have h1 := congrArg φ h
  rw [hφ, hφ] at h1
  simp only [if_true] at h1
  rw [if_neg (fun h' => hne h'.symm)] at h1
  exact one_ne_zero h1

/-- The boundary of an integer combination of chains of singular simplices, written as one sum
over the pairs of a term and a face index. -/
theorem d_sum_smul_simplexChain {n : ℕ} {ι : Type*} [Fintype ι]
    (σ : ι → C(stdSimplex ℝ (Fin (n + 2)), X)) (m : ι → ℤ) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom
        (∑ i, m i • simplexChain (σ i)) =
      ∑ p : ι × Fin (n + 2),
        (m p.1 * (-1) ^ (p.2 : ℕ)) • simplexChain ((σ p.1).comp (stdFace p.2)) := by
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, d_simplexChain, ← Finset.sum_zsmul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_zsmul]

/-- If the boundary of an integer combination of chains of singular simplices vanishes, then for
every singular simplex of one dimension less, the signed coefficients of the faces equal to it
add up to zero. -/
theorem sum_ite_face_eq_zero_of_d_eq_zero {n : ℕ} {ι : Type*} [Fintype ι]
    (σ : ι → C(stdSimplex ℝ (Fin (n + 2)), X)) (m : ι → ℤ)
    (h : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom
        (∑ i, m i • simplexChain (σ i)) = 0)
    (τ₀ : C(stdSimplex ℝ (Fin (n + 1)), X))
    [DecidablePred fun p : ι × Fin (n + 2) => (σ p.1).comp (stdFace p.2) = τ₀] :
    ∑ p : ι × Fin (n + 2),
      (if (σ p.1).comp (stdFace p.2) = τ₀ then m p.1 * (-1) ^ (p.2 : ℕ) else 0) = 0 := by
  rw [d_sum_smul_simplexChain] at h
  exact sum_ite_eq_zero_of_sum_smul_simplexChain_eq_zero
    (fun p : ι × Fin (n + 2) => (σ p.1).comp (stdFace p.2))
    (fun p => m p.1 * (-1) ^ (p.2 : ℕ)) h τ₀

/-- If the boundary of an integer combination of chains of singular simplices vanishes, then
every face of every term with non-zero coefficient occurs a second time: it is also another face
of the same term, or a face of another term. -/
theorem exists_ne_face_eq_of_d_eq_zero {n : ℕ} {ι : Type*} [Fintype ι]
    (σ : ι → C(stdSimplex ℝ (Fin (n + 2)), X)) (m : ι → ℤ)
    (h : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom
        (∑ i, m i • simplexChain (σ i)) = 0)
    (i₀ : ι) (a₀ : Fin (n + 2)) (hm : m i₀ ≠ 0) :
    ∃ p : ι × Fin (n + 2), p ≠ (i₀, a₀) ∧
      (σ p.1).comp (stdFace p.2) = (σ i₀).comp (stdFace a₀) := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 := sum_ite_face_eq_zero_of_d_eq_zero σ m h ((σ i₀).comp (stdFace a₀))
  rw [Finset.sum_eq_single (i₀, a₀)] at h1
  · rw [if_pos rfl] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hm h2
    · exact pow_ne_zero _ (by norm_num) h2
  · intro p _ hp
    rw [if_neg (hcon p hp)]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- The underlying chain of a singular cycle has vanishing boundary. -/
theorem d_iCycles_apply {n : ℕ}
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles (n + 1)) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles (n + 1)).hom z) = 0 := by
  have h := congrArg (fun g => g.hom z) (HomologicalComplex.iCycles_d
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (n + 1) n)
  exact h

/-- In a chain complex of modules, an element whose boundary vanishes is the underlying chain of
a cycle. -/
theorem exists_cycles_of_d_eq_zero_of_chainComplex {R : Type*} [Ring R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) {n : ℕ} (c : K.X (n + 1))
    (hc : (K.d (n + 1) n).hom c = 0) :
    ∃ z : K.cycles (n + 1), (K.iCycles (n + 1)).hom z = c := by
  let k : @ModuleCat.of R _ (LinearMap.ker (K.d (n + 1) n).hom) _ (Submodule.module _) ⟶
      K.X (n + 1) := ModuleCat.ofHom (Submodule.subtype _)
  have hk : k ≫ K.d (n + 1) n = 0 := by
    ext x
    exact x.2
  refine ⟨(K.liftCycles k n (ChainComplex.next_nat_succ n) hk).hom ⟨c, hc⟩, ?_⟩
  have h1 := congrArg (fun g => g.hom (⟨c, hc⟩ : LinearMap.ker (K.d (n + 1) n).hom))
    (K.liftCycles_i k n (ChainComplex.next_nat_succ n) hk)
  exact h1

/-- In a chain complex of modules, a linear functional on `n`-chains that vanishes on boundaries
induces a linear functional on the `n`-th homology module, whose value on the class of a cycle
is the value of the functional on the underlying chain. -/
theorem exists_linearMap_homology_of_chainComplex {R : Type*} [Ring R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) {n : ℕ} {M : Type u} [AddCommGroup M] [Module R M]
    (φ : K.X n →ₗ[R] M) (hφ : ∀ c, φ ((K.d (n + 1) n).hom c) = 0) :
    ∃ Φ : K.homology n →ₗ[R] M,
      ∀ z : K.cycles n, Φ ((K.homologyπ n).hom z) = φ ((K.iCycles n).hom z) := by
  let k : K.X n ⟶ ModuleCat.of R M := ModuleCat.ofHom φ
  have hk : K.d (n + 1) n ≫ k = 0 := by
    ext c
    exact hφ c
  refine ⟨(K.homologyι n ≫ K.descOpcycles k (n + 1) (ChainComplex.prev ℕ n) hk).hom,
    fun z => ?_⟩
  have h1 : K.homologyπ n ≫ K.homologyι n ≫
      K.descOpcycles k (n + 1) (ChainComplex.prev ℕ n) hk = K.iCycles n ≫ k := by
    rw [← Category.assoc, K.homology_π_ι, Category.assoc, K.p_descOpcycles]
  have h2 := congrArg (fun g => g.hom z) h1
  exact h2

/-- A singular chain whose boundary vanishes is the underlying chain of a cycle. -/
theorem exists_cycles_of_d_eq_zero {n : ℕ}
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X (n + 1))
    (hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom c = 0) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles (n + 1),
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles (n + 1)).hom z = c :=
  exists_cycles_of_d_eq_zero_of_chainComplex _ c hc

/-- A linear functional on singular `n`-chains that vanishes on boundaries induces a linear
functional on the `n`-th singular homology group, whose value on the class of a cycle is the
value of the functional on the underlying chain. -/
theorem exists_linearMap_homology {n : ℕ} {M : Type u} [AddCommGroup M]
    (φ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ] M)
    (hφ : ∀ c, φ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom c) = 0) :
    ∃ Φ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) →ₗ[ℤ] M,
      ∀ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles n,
        Φ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ n).hom z) =
          φ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles n).hom z) :=
  exists_linearMap_homology_of_chainComplex _ φ hφ

end AlgebraicTopology
