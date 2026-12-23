import Canon.Lemmas.SingularHomology.RationalRank
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Singular homology over an extension of fields

For an extension `k / F` of fields, the dimension of the singular homology `H_n(X; k)` over `k`
is the dimension of `H_n(X; F)` over `F`, for every space `X`: the classes of an `F`-basis of
`H_n(X; F)` form a `k`-basis of `H_n(X; k)`.  The proof reads a chain with coefficients in `k`
through the coordinates of its coefficients in a basis of `k` over `F`.  With
`AlgebraicTopology.finrank_homology_rat_eq_bettiNumber`, the dimension of `H_n(X; k)` over a
field `k` of characteristic zero is the Betti number `b_n(X)`.

## Main statements

* `AlgebraicTopology.finrank_homology_of_algebra`: `dim_k H_n(X; k) = dim_F H_n(X; F)` for
  fields `F ⊆ k`.
* `AlgebraicTopology.finrank_homology_of_charZero`: `dim_k H_n(X; k) = b_n(X)` for a field `k`
  of characteristic zero.
-/

universe u v w

open CategoryTheory Simplicial

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

section Coordinate

variable {F : Type v} {k : Type w} [Field F] [Field k] [Algebra F k] (φ : k →ₗ[F] F)

/-- The additive map `S_n(X; k) → S_n(X; F)` that applies an `F`-linear functional `φ : k → F`
to the coefficient of each singular simplex. -/
noncomputable def singularChainComplexB.coeffMap (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (singularChainComplexB k X).X n →+ (singularChainComplexB F X).X n :=
  (singularChainLinearEquivFinsupp F X n).symm.toAddEquiv.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom).comp
      (singularChainLinearEquivFinsupp k X n).toAddEquiv.toAddMonoidHom)

variable {n : ℕ}

/-- The coefficient map sends the multiple `c · s` of a singular simplex to `φ(c) · s`. -/
theorem singularChainComplexB.coeffMap_smul_ofSimplex (c : k)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    singularChainComplexB.coeffMap φ X n (c • singularChainComplexB.ofSimplex k n s) =
      φ c • singularChainComplexB.ofSimplex F n s := by
  rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain]
  change (singularChainLinearEquivFinsupp F X n).symm (Finsupp.mapRange φ (map_zero φ)
    (singularChainLinearEquivFinsupp k X n (c • singularSimplexChain k _))) = _
  rw [map_smul, singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.mapRange_single, LinearEquiv.symm_apply_eq, map_smul,
    singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- The coefficient map commutes with the boundary of singular chains. -/
theorem singularChainComplexB.coeffMap_d (x : (singularChainComplexB k X).X (n + 1)) :
    singularChainComplexB.coeffMap φ X n (((singularChainComplexB k X).d (n + 1) n).hom x) =
      ((singularChainComplexB F X).d (n + 1) n).hom
        (singularChainComplexB.coeffMap φ X (n + 1) x) := by
  have key : (singularChainComplexB.coeffMap φ X n).comp
      ((singularChainComplexB k X).d (n + 1) n).hom.toAddMonoidHom =
      ((singularChainComplexB F X).d (n + 1) n).hom.toAddMonoidHom.comp
        (singularChainComplexB.coeffMap φ X (n + 1)) := by
    refine singularChainComplexB.addMonoidHom_ext fun r s => ?_
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul,
      singularChainComplexB.coeffMap_smul_ofSimplex, singularChainComplexB.d_ofSimplex,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm r, map_zsmul, singularChainComplexB.coeffMap_smul_ofSimplex, smul_comm]
  exact congrArg (fun f => f x) key

/-- The coefficient map on a multiple `c · θ(x)` of a chain `x` with coefficients in `F`, read
with coefficients in `k`, is `φ(c) · x`. -/
theorem singularChainComplexB.coeffMap_smul_changeCoeff (c : k)
    (x : (singularChainComplexB F X).X n) :
    singularChainComplexB.coeffMap φ X n
        (c • singularChainComplexB.changeCoeff (algebraMap F k) X n x) = φ c • x := by
  have key : (singularChainComplexB.coeffMap φ X n).comp
      ((DistribSMul.toAddMonoidHom ((singularChainComplexB k X).X n) c).comp
        (singularChainComplexB.changeCoeff (algebraMap F k) X n)) =
      DistribSMul.toAddMonoidHom ((singularChainComplexB F X).X n) (φ c) := by
    refine singularChainComplexB.addMonoidHom_ext fun r s => ?_
    simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply,
      singularChainComplexB.changeCoeff_smul, singularChainComplexB.changeCoeff_ofSimplex,
      smul_smul, singularChainComplexB.coeffMap_smul_ofSimplex]
    rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  exact congrArg (fun f => f x) key

/-- A chain with coefficients in `k` is a finite `k`-combination, with the vectors of a basis
`b` of `k` over `F` as coefficients, of the chains with coefficients in `F` given by its
coordinates. -/
theorem singularChainComplexB.exists_eq_sum_smul_changeCoeff {J : Type*} (b : Module.Basis J F k)
    (y : (singularChainComplexB k X).X n) :
    ∃ T : Finset J, y = ∑ j ∈ T, b j • singularChainComplexB.changeCoeff (algebraMap F k) X n
      (singularChainComplexB.coeffMap (b.coord j) X n y) := by
  classical
  set f := singularChainLinearEquivFinsupp k X n y with hf
  refine ⟨f.support.biUnion fun σ => (b.repr (f σ)).support, ?_⟩
  apply (singularChainLinearEquivFinsupp k X n).injective
  rw [map_sum]
  have h1 : ∀ j, singularChainLinearEquivFinsupp k X n
      (b j • singularChainComplexB.changeCoeff (algebraMap F k) X n
        (singularChainComplexB.coeffMap (b.coord j) X n y)) =
      b j • Finsupp.mapRange (algebraMap F k) (map_zero _)
        (Finsupp.mapRange (b.coord j) (map_zero _) f) := by
    intro j
    rw [map_smul]
    congr 1
    change singularChainLinearEquivFinsupp k X n ((singularChainLinearEquivFinsupp k X n).symm
      (Finsupp.mapRange (algebraMap F k) (map_zero _)
        (singularChainLinearEquivFinsupp F X n ((singularChainLinearEquivFinsupp F X n).symm
          (Finsupp.mapRange (b.coord j) (map_zero _)
            (singularChainLinearEquivFinsupp k X n y)))))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [h1]
  ext σ
  rw [Finsupp.finsetSum_apply]
  have h2 : (b.repr (f σ)).support ⊆ f.support.biUnion fun σ => (b.repr (f σ)).support := by
    by_cases hσ : σ ∈ f.support
    · exact Finset.subset_biUnion_of_mem (fun σ => (b.repr (f σ)).support) hσ
    · rw [Finsupp.notMem_support_iff.1 hσ, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (f σ), Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ h2 _ (fun j _ => zero_smul F (b j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply, smul_eq_mul,
    Algebra.smul_def, mul_comm]
  rfl

end Coordinate

section Homology

variable {F : Type v} {k : Type w} [Field F] [Field k] [Algebra F k] {n : ℕ}

/-- The class of a finite sum of cycles is the sum of their classes. -/
theorem cycleClass_finset_sum {R : Type v} [CommRing R]
    {K : ChainComplex (ModuleCat.{max u v} R) ℕ} (n : ℕ) {J : Type*} (T : Finset J)
    (x : J → K.X n) (hx : ∀ j ∈ T, IsCycle R K n (x j)) :
    IsCycle R K n (∑ j ∈ T, x j) ∧
      cycleClass R K n (∑ j ∈ T, x j) = ∑ j ∈ T, cycleClass R K n (x j) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨by simpa using IsCycle.zero R n, by simpa using cycleClass_zero R n⟩
  | insert a T ha ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have ha' := hx a (Finset.mem_insert_self a T)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha'.add R n h1, by rw [cycleClass_add R n _ _ ha' h1, h2]⟩

/-- Change of coefficients on homology is semilinear. -/
theorem homologyChangeCoeff_smul (q : F) (z : (singularChainComplexB F X).homology n) :
    homologyChangeCoeff (algebraMap F k) X n (q • z) =
      algebraMap F k q • homologyChangeCoeff (algebraMap F k) X n z := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass F n z
  have hθ : IsCycle k (singularChainComplexB k X) n
      (singularChainComplexB.changeCoeff (algebraMap F k) X n x) :=
    hx.map_addMonoidHom (singularChainComplexB.changeCoeff (algebraMap F k) X)
      (fun _ x => singularChainComplexB.changeCoeff_d (algebraMap F k) x)
  rw [← cycleClass_smul F n q x hx, homologyChangeCoeff_cycleClass _ _ (hx.smul F n q),
    singularChainComplexB.changeCoeff_smul, cycleClass_smul k n _ _ hθ,
    homologyChangeCoeff_cycleClass _ _ hx]

variable (φ : k →ₗ[F] F)

/-- The map `H_n(X; k) → H_n(X; F)` induced by an `F`-linear functional `φ : k → F` on the
coefficients. -/
noncomputable def homologyCoeffMap (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (singularChainComplexB k X).homology n →+ (singularChainComplexB F X).homology n :=
  homologyAddMap (singularChainComplexB.coeffMap φ X)
    (fun _ x => singularChainComplexB.coeffMap_d φ x) n

/-- On a multiple `c · z` of a class `z` that comes from `H_n(X; F)`, the map induced by `φ` is
`φ(c) · z`. -/
theorem homologyCoeffMap_smul_homologyChangeCoeff (c : k)
    (z : (singularChainComplexB F X).homology n) :
    homologyCoeffMap φ X n (c • homologyChangeCoeff (algebraMap F k) X n z) = φ c • z := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass F n z
  have hθ : IsCycle k (singularChainComplexB k X) n
      (singularChainComplexB.changeCoeff (algebraMap F k) X n x) :=
    hx.map_addMonoidHom (singularChainComplexB.changeCoeff (algebraMap F k) X)
      (fun _ x => singularChainComplexB.changeCoeff_d (algebraMap F k) x)
  rw [homologyChangeCoeff_cycleClass _ _ hx, ← cycleClass_smul k n c _ hθ]
  unfold homologyCoeffMap
  rw [homologyAddMap_cycleClass _ _ n _ (hθ.smul k n c),
    singularChainComplexB.coeffMap_smul_changeCoeff, cycleClass_smul F n _ x hx]

variable (F k X n)

/-- **Homology over an extension of fields.**  For fields `F ⊆ k`, the dimension of the singular
homology `H_n(X; k)` over `k` is the dimension of `H_n(X; F)` over `F`. -/
theorem finrank_homology_of_algebra :
    Module.finrank k ((singularChainComplexB k X).homology n) =
      Module.finrank F ((singularChainComplexB F X).homology n) := by
  classical
  let b := Module.Basis.ofVectorSpace F k
  let z := Module.Basis.ofVectorSpace F ((singularChainComplexB F X).homology n)
  let g := homologyChangeCoeff (algebraMap F k) X n
  have hli : LinearIndependent k fun i => g (z i) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    apply b.repr.injective
    rw [map_zero]
    ext j
    have h1 := congrArg (homologyCoeffMap (b.coord j) X n) hc
    rw [map_sum, map_zero] at h1
    simp only [g, homologyCoeffMap_smul_homologyChangeCoeff] at h1
    exact linearIndependent_iff'.1 z.linearIndependent s (fun i => b.coord j (c i)) h1 i hi
  have hg : ∀ z' : (singularChainComplexB F X).homology n,
      g z' ∈ Submodule.span k (Set.range fun i => g (z i)) := by
    intro z'
    have hz' : z' ∈ Submodule.span F (Set.range z) := z.mem_span z'
    induction hz' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul q x _ hx =>
      simp only [g] at hx ⊢
      rw [homologyChangeCoeff_smul]
      exact Submodule.smul_mem _ _ hx
  have hsp : ⊤ ≤ Submodule.span k (Set.range fun i => g (z i)) := by
    intro w _
    obtain ⟨y, hy, rfl⟩ := exists_cycleClass k n w
    obtain ⟨T, hT⟩ := singularChainComplexB.exists_eq_sum_smul_changeCoeff b y
    have hcyc : ∀ j ∈ T, IsCycle k (singularChainComplexB k X) n
        (b j • singularChainComplexB.changeCoeff (algebraMap F k) X n
          (singularChainComplexB.coeffMap (b.coord j) X n y)) := fun j _ =>
      ((hy.map_addMonoidHom (singularChainComplexB.coeffMap (b.coord j) X)
        (fun _ x => singularChainComplexB.coeffMap_d (b.coord j) x)).map_addMonoidHom
        (singularChainComplexB.changeCoeff (algebraMap F k) X)
        (fun _ x => singularChainComplexB.changeCoeff_d (algebraMap F k) x)).smul k n (b j)
    have h2 := (cycleClass_finset_sum n T _ hcyc).2
    rw [← hT] at h2
    rw [h2]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hj := hy.map_addMonoidHom (singularChainComplexB.coeffMap (b.coord j) X)
      (fun _ x => singularChainComplexB.coeffMap_d (b.coord j) x)
    rw [cycleClass_smul k n (b j) _ (hj.map_addMonoidHom
      (singularChainComplexB.changeCoeff (algebraMap F k) X)
      (fun _ x => singularChainComplexB.changeCoeff_d (algebraMap F k) x)),
      ← homologyChangeCoeff_cycleClass _ _ hj]
    exact Submodule.smul_mem _ _ (hg _)
  rw [Module.finrank_eq_nat_card_basis (Module.Basis.mk hli hsp),
    Module.finrank_eq_nat_card_basis z]

/-- **Homology over a field of characteristic zero.**  For a field `k` of characteristic zero and
every space `X`, the dimension of the singular homology `H_n(X; k)` over `k` is the Betti number
`b_n(X)`, the rank of `H_n(X; ℤ)`. -/
theorem finrank_homology_of_charZero (k : Type w) [Field k] [CharZero k] (X : Type u)
    [TopologicalSpace X] (n : ℕ) :
    Module.finrank k ((singularChainComplexB k X).homology n) = (bettiNumber n X).toNat := by
  rw [finrank_homology_of_algebra (F := ℚ) (k := k) (X := X) (n := n)]
  exact finrank_homology_rat_eq_bettiNumber X n

end Homology

end AlgebraicTopology
