/-
The classes of cycles of affine simplices of the three-torus with vertices in a third of the
lattice.
-/
import Canon.Lemmas.Manifold.TorusRealHomology

/-!
# Cycles with vertices in a third of the lattice

The multiplication by `3` carries an affine simplex of `ℝ³ / ℤ³` with vertices in `(1/3) ℤ³` to
one with vertices in the lattice, on which the winding cocycles and their products have integer
values.  These values determine the class of a cycle made of such simplices.

## Main definitions

* `Manifold.FlatTorus.thirdChain v c`: the real chain of the simplices with the vertices `v / 3`.
* `Manifold.FlatTorus.circleDegree`, `torusDegree`, `cubeDegree`: the integer values.

## Main results

* `Manifold.FlatTorus.cycleClass_thirdChain_one`, `cycleClass_thirdChain_two`,
  `cycleClass_thirdChain_three`: the class of a cycle from the values.
-/

open CategoryTheory AlgebraicTopology Module Simplicial Opposite

noncomputable section

namespace Manifold.FlatTorus

/-- A point of `ℤ³`, as a point of `ℝ³`. -/
def latticePoint (v : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j => (v j : ℝ)

/-- A point of `(1/3) ℤ³`, given by three times its coordinates. -/
def thirdPoint (v : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => (v j : ℝ) / 3

/-- The affine singular simplex of the torus with the vertices `v / 3`. -/
def thirdSimplex {n : ℕ} (v : Fin (n + 1) → Fin 3 → ℤ) :
    C(stdSimplex ℝ (Fin (n + 1)), FlatTorus 3) :=
  (projMap 3).comp (SingularSimplex.affine fun k => thirdPoint (v k))

/-- The real chain of simplices with vertices in a third of the lattice. -/
def thirdChain {n : ℕ} {κ : Type*} [Fintype κ] (v : κ → Fin (n + 1) → Fin 3 → ℤ) (c : κ → ℤ) :
    (singularChainComplexB ℝ (FlatTorus 3)).X n :=
  ∑ k, (c k : ℝ) • singularChainComplexB.ofSimplex ℝ n (thirdSimplex (v k))

/-- The degree on the circle of the coordinate `j`. -/
def circleDegree (j : Fin 3) (v : Fin 2 → Fin 3 → ℤ) : ℤ := v 1 j - v 0 j

/-- The degree on the torus of the coordinates `j + 1` and `j + 2`, for one triangle. -/
def torusDegree (j : Fin 3) (v : Fin 3 → Fin 3 → ℤ) : ℤ :=
  (v 1 (j + 1) - v 0 (j + 1)) * (v 2 (j + 2) - v 1 (j + 2))

/-- The degree on the three-torus, for one tetrahedron. -/
def cubeDegree (v : Fin 4 → Fin 3 → ℤ) : ℤ :=
  (v 1 1 - v 0 1) * (v 2 2 - v 1 2) * (v 3 0 - v 2 0)

/-- The multiplication by `3` of the torus. -/
def tripleMap : C(FlatTorus 3, FlatTorus 3) :=
  ⟨fun q i => (3 : ℕ) • q i, continuous_pi fun i => (continuous_nsmul 3).comp (continuous_apply i)⟩

/-- The multiplication by `3` carries a simplex with vertices `v / 3` to one with vertices `v`. -/
theorem tripleMap_comp_thirdSimplex {n : ℕ} (v : Fin (n + 1) → Fin 3 → ℤ) :
    tripleMap.comp (thirdSimplex v) =
      (projMap 3).comp (SingularSimplex.affine fun k => latticePoint (v k)) := by
  ext x
  funext i
  show (3 : ℕ) • (((SingularSimplex.affine (fun k => thirdPoint (v k)) x) i : ℝ) : UnitAddCircle) =
    (((SingularSimplex.affine (fun k => latticePoint (v k)) x) i : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_nsmul, SingularSimplex.affine_apply, SingularSimplex.affine_apply]
  congr 1
  simp [thirdPoint, latticePoint, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The value of a class on the cocycle `w` after the multiplication by `3`. -/
def tripleValue {n : ℕ} (w : singularCocyclesB ℝ (FlatTorus 3) ℝ n) :
    (singularChainComplexB ℝ (FlatTorus 3)).homology n →ₗ[ℝ] ℝ :=
  (singularCohomologyB.kronecker ℝ (FlatTorus 3) ℝ n (Submodule.Quotient.mk w)).comp
    (HomologicalComplex.homologyMap (singularChainMap ℝ tripleMap) n).hom

/-- The value of the class of a cycle with vertices in a third of the lattice. -/
theorem tripleValue_cycleClass_thirdChain {n : ℕ} {κ : Type*} [Fintype κ]
    (w : singularCocyclesB ℝ (FlatTorus 3) ℝ n) (f : (Fin (n + 1) → Fin 3 → ℤ) → ℤ)
    (hf : ∀ v : Fin (n + 1) → Fin 3 → ℤ, (w : singularCochain (FlatTorus 3) ℝ n)
      (SingularSimplex.affineSimplex (projMap 3) fun k => latticePoint (v k)) = f v)
    (v : κ → Fin (n + 1) → Fin 3 → ℤ) (c : κ → ℤ)
    (hz : IsCycle ℝ (singularChainComplexB ℝ (FlatTorus 3)) n (thirdChain v c)) :
    tripleValue w (cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) n (thirdChain v c)) =
      ((∑ k, c k * f (v k) : ℤ) : ℝ) := by
  show singularCohomologyB.kronecker ℝ (FlatTorus 3) ℝ n (Submodule.Quotient.mk w)
    ((HomologicalComplex.homologyMap (singularChainMap ℝ tripleMap) n).hom _) = _
  rw [homologyMap_cycleClass ℝ _ n _ hz]
  erw [singularCohomologyB.kronecker_mk_cycleClass ℝ w _ (isCycle_map ℝ _ n _ hz)]
  rw [thirdChain, map_sum, map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, singularChainComplexB.map_ofSimplex, tripleMap_comp_thirdSimplex,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainEval_singularSimplexChain, Int.cast_mul, smul_eq_mul, ← hf]
  rfl

/-- The chain of an affine simplex is the chain of one third-lattice simplex. -/
theorem singularChainToReal_affineChain {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (v : Fin (n + 1) → Fin 3 → ℤ) (hp : ∀ k, p k = thirdPoint (v k)) :
    singularChainToReal (FlatTorus 3) n (affineChain (projMap 3) p) =
      singularChainComplexB.ofSimplex ℝ n (thirdSimplex v) := by
  apply (singularChainLinearEquivFinsupp ℝ (FlatTorus 3) n).injective
  rw [singularChainLinearEquivFinsupp_singularChainToReal, affineChain, Finsupp.mapRange_single,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainLinearEquivFinsupp_singularSimplexChain, Int.cast_one,
    show p = fun k => thirdPoint (v k) from funext hp]
  rfl

/-- A class is determined by functionals dual to a basis up to a factor. -/
theorem eq_of_forall_apply_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (B : Basis (Fin m) ℝ V) (E : Fin m → V →ₗ[ℝ] ℝ) {a : ℝ} (ha : a ≠ 0)
    (hE : ∀ i j, E j (B i) = if i = j then a else 0) {x y : V} (h : ∀ j, E j x = E j y) :
    x = y := by
  refine B.ext_elem fun j => mul_right_cancel₀ ha ?_
  have key : ∀ z, E j z = B.repr z j * a := fun z => by
    conv_lhs => rw [← B.sum_repr z, map_sum]
    rw [Finset.sum_eq_single j]
    · rw [map_smul, hE, if_pos rfl, smul_eq_mul]
    · intro i _ hi
      rw [map_smul, hE, if_neg hi, smul_zero]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  rw [← key, ← key, h]

/-- The value of the winding cocycle on a simplex with vertices in the lattice. -/
theorem windingCocycle_latticePoint (j : Fin 3) (v : Fin 2 → Fin 3 → ℤ) :
    (windingCocycle j : singularCochain (FlatTorus 3) ℝ 1)
      (SingularSimplex.affineSimplex (projMap 3) fun k => latticePoint (v k)) =
        (circleDegree j v : ℝ) := by
  rw [show (fun k => latticePoint (v k)) = ![latticePoint (v 0), latticePoint (v 1)] from
    funext fun k => by fin_cases k <;> rfl]
  exact windingCocycle_affineSimplex j _ _ (v 0 j) (v 1 j) rfl rfl

/-- The value of a pair cochain on a simplex with vertices in the lattice. -/
theorem pairCochain_latticePoint (j : Fin 3) (v : Fin 3 → Fin 3 → ℤ) :
    pairCochain (j + 1) (j + 2)
      (SingularSimplex.affineSimplex (projMap 3) fun k => latticePoint (v k)) =
        (torusDegree j v : ℝ) := by
  rw [show (fun k => latticePoint (v k)) = ![latticePoint (v 0), latticePoint (v 1),
    latticePoint (v 2)] from funext fun k => by fin_cases k <;> rfl]
  rw [pairCochain_affineSimplex _ _ _ _ _ (v 0) (v 1) (v 2) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl, torusDegree]
  push_cast
  rfl

/-- **The class of a one-cycle** with vertices in a third of the lattice. -/
theorem cycleClass_thirdChain_one {κ : Type*} [Fintype κ] (v : κ → Fin 2 → Fin 3 → ℤ)
    (c : κ → ℤ) (hz : IsCycle ℝ (singularChainComplexB ℝ (FlatTorus 3)) 1 (thirdChain v c))
    (i : Fin 3) (s : ℤ) (h : ∀ j, ∑ k, c k * circleDegree j (v k) = if i = j then 3 * s else 0) :
    cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 1 (thirdChain v c) =
      (s : ℝ) • coordCircleClass i := by
  obtain ⟨B, -, h1, -, -⟩ := exists_gradedBasis_three (0 : FlatTorus 3)
  let w : Fin 3 → Fin 2 → Fin 3 → ℤ := fun i => ![0, Pi.single i 3]
  have href : ∀ i, singularChainToReal (FlatTorus 3) 1 (coordCircleChain i) =
      thirdChain (fun _ : Fin 1 => w i) (fun _ => 1) := fun i => by
    rw [thirdChain, Fin.sum_univ_one, Int.cast_one, one_smul, coordCircleChain,
      singularChainToReal_affineChain _ (w i) fun k => ?_]
    fin_cases k <;> ext l <;> by_cases hl : l = i <;> simp [w, thirdPoint, hl]
  have hval : ∀ i j, tripleValue (windingCocycle j) (coordCircleClass i) =
      if i = j then (3 : ℝ) else 0 := fun i j => by
    rw [coordCircleClass, href, tripleValue_cycleClass_thirdChain _ (circleDegree j)
      (windingCocycle_latticePoint j) _ _ (href i ▸ isCycle_coordCircleChain i),
      Fin.sum_univ_one, circleDegree]
    by_cases hij : i = j <;> simp [w, hij, Ne.symm]
  refine eq_of_forall_apply_eq (m := 3) (B 1) (fun j : Fin 3 => tripleValue (windingCocycle j))
    three_ne_zero
    (fun i j => (congrArg _ (h1 i)).trans (hval i j)) fun j => ?_
  rw [tripleValue_cycleClass_thirdChain _ (circleDegree j) (windingCocycle_latticePoint j) v c hz,
    map_smul, h]
  erw [hval]
  split_ifs <;> simp [mul_comm]

/-- **The class of a two-cycle** with vertices in a third of the lattice. -/
theorem cycleClass_thirdChain_two {κ : Type*} [Fintype κ] (v : κ → Fin 3 → Fin 3 → ℤ)
    (c : κ → ℤ) (hz : IsCycle ℝ (singularChainComplexB ℝ (FlatTorus 3)) 2 (thirdChain v c))
    (i : Fin 3) (s : ℤ) (h : ∀ j, ∑ k, c k * torusDegree j (v k) = if i = j then 9 * s else 0) :
    cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 2 (thirdChain v c) =
      (s : ℝ) • coordTorusClass i := by
  obtain ⟨B, -, -, h2, -⟩ := exists_gradedBasis_three (0 : FlatTorus 3)
  let e : Fin 3 → Fin 3 → ℤ := fun i => Pi.single i 3
  let w : Fin 3 → Fin 2 → Fin 3 → Fin 3 → ℤ := fun i =>
    ![![0, e (i + 1), e (i + 1) + e (i + 2)], ![0, e (i + 2), e (i + 1) + e (i + 2)]]
  have hw : ∀ i k,
      (![0, EuclideanSpace.single (i + 1) (1 : ℝ),
        EuclideanSpace.single (i + 1) (1 : ℝ) + EuclideanSpace.single (i + 2) (1 : ℝ)] :
          Fin 3 → EuclideanSpace ℝ (Fin 3)) k = thirdPoint (w i 0 k) ∧
      (![0, EuclideanSpace.single (i + 2) (1 : ℝ),
        EuclideanSpace.single (i + 1) (1 : ℝ) + EuclideanSpace.single (i + 2) (1 : ℝ)] :
          Fin 3 → EuclideanSpace ℝ (Fin 3)) k = thirdPoint (w i 1 k) := by
    intro i k
    constructor <;> fin_cases k <;> ext l <;> by_cases h1 : l = i + 1 <;>
      by_cases h2 : l = i + 2 <;> simp [w, e, thirdPoint, h1, h2, Pi.single_apply]
  have href : ∀ i, singularChainToReal (FlatTorus 3) 2 (coordTorusChain i) =
      thirdChain (w i) ![1, -1] := fun i => by
    rw [thirdChain, Fin.sum_univ_two, coordTorusChain, map_sub,
      singularChainToReal_affineChain _ (w i 0) fun k => (hw i k).1,
      singularChainToReal_affineChain _ (w i 1) fun k => (hw i k).2]
    simp [sub_eq_add_neg]
  have key : ∀ i j, ∑ b, ![(1 : ℤ), -1] b * torusDegree j (w i b) =
      if i = j then 9 else 0 := by decide
  have hval : ∀ i j, tripleValue ⟨pairCochain (j + 1) (j + 2), pairCochain_mem_singularCocycles _ _⟩
      (coordTorusClass i) = if i = j then (9 : ℝ) else 0 := fun i j => by
    rw [coordTorusClass, href, tripleValue_cycleClass_thirdChain _ (torusDegree j)
      (pairCochain_latticePoint j) _ _ (href i ▸ isCycle_coordTorusChain i), key]
    split_ifs <;> simp
  refine eq_of_forall_apply_eq (m := 3) (B 2) (fun j : Fin 3 => tripleValue
      ⟨pairCochain (j + 1) (j + 2), pairCochain_mem_singularCocycles _ _⟩)
    (by norm_num : (9 : ℝ) ≠ 0) (fun i j => (congrArg _ (h2 i)).trans (hval i j)) fun j => ?_
  rw [tripleValue_cycleClass_thirdChain _ (torusDegree j) (pairCochain_latticePoint j) v c hz,
    map_smul, h]
  erw [hval]
  split_ifs <;> simp [mul_comm]

/-- The product of a pair cochain and a winding cocycle, a cocycle of degree three. -/
def cubeCocycle : singularCocyclesB ℝ (FlatTorus 3) ℝ 3 :=
  ⟨cochainCup (LinearMap.mul ℝ ℝ) 2 1 (pairCochain 1 2)
    (windingCocycle (0 : Fin 3) : singularCochain (FlatTorus 3) ℝ 1),
    cochainCup_mem_singularCocycles _ (pairCochain_mem_singularCocycles _ _) (windingCocycle 0).2⟩

/-- The value of the cocycle of degree three on a simplex with vertices in the lattice. -/
theorem cubeCocycle_latticePoint (v : Fin 4 → Fin 3 → ℤ) :
    (cubeCocycle : singularCochain (FlatTorus 3) ℝ 3)
      (SingularSimplex.affineSimplex (projMap 3) fun k => latticePoint (v k)) =
        (cubeDegree v : ℝ) := by
  show cochainCup (LinearMap.mul ℝ ℝ) 2 1 (pairCochain 1 2)
    (windingCocycle (0 : Fin 3) : singularCochain (FlatTorus 3) ℝ 1) _ = _
  rw [cochainCup_apply, SingularSimplex.map_affineSimplex, SingularSimplex.map_affineSimplex,
    LinearMap.mul_apply']
  have h1 : (fun k => latticePoint (v k)) ∘ (frontFace 2 (2 + 1)).toOrderHom =
      fun k => latticePoint (![v 0, v 1, v 2] k) := funext fun k => by fin_cases k <;> rfl
  have h2 : (fun k => latticePoint (v k)) ∘ (backFace 1 (2 + 1)).toOrderHom =
      fun k => latticePoint (![v 2, v 3] k) := funext fun k => by fin_cases k <;> rfl
  rw [h1, h2, windingCocycle_latticePoint, cubeDegree]
  erw [pairCochain_latticePoint 0]
  simp [torusDegree, circleDegree]

/-- **The class of a three-cycle** with vertices in a third of the lattice. -/
theorem cycleClass_thirdChain_three {κ : Type*} [Fintype κ] (v : κ → Fin 4 → Fin 3 → ℤ)
    (c : κ → ℤ) (hz : IsCycle ℝ (singularChainComplexB ℝ (FlatTorus 3)) 3 (thirdChain v c))
    (s : ℤ) (h : ∑ k, c k * cubeDegree (v k) = 27 * s) :
    cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 3 (thirdChain v c) =
      (s : ℝ) • cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 3
        (singularChainToReal (FlatTorus 3) 3 (cubeCycle 3)) := by
  obtain ⟨B, -, -, -, h3⟩ := exists_gradedBasis_three (0 : FlatTorus 3)
  let w : Equiv.Perm (Fin 3) → Fin 4 → Fin 3 → ℤ := fun π k l =>
    if ((π.symm l : Fin 3) : ℕ) < (k : ℕ) then 3 else 0
  have hw : ∀ π k, cubeVertex π k = thirdPoint (w π k) := fun π k => by
    ext l
    rw [cubeVertex_apply, show thirdPoint (w π k) l = (w π k l : ℝ) / 3 from rfl]
    simp only [w]
    split_ifs <;> simp
  have href : singularChainToReal (FlatTorus 3) 3 (cubeCycle 3) =
      thirdChain w fun π => ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
    rw [thirdChain, cubeCycle, map_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [map_zsmul, singularChainToReal_affineChain _ (w π) (hw π), Int.cast_smul_eq_zsmul]
  have hcyc : IsCycle ℝ (singularChainComplexB ℝ (FlatTorus 3)) 3
      (singularChainToReal (FlatTorus 3) 3 (cubeCycle 3)) := by
    rw [isCycle_succ_iff, singularChainToReal_boundary, singularChainBoundary_cubeCycle, map_zero]
  have key : ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) * cubeDegree (w π) = 27 := by
    decide
  have hval : tripleValue cubeCocycle (cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 3
      (singularChainToReal (FlatTorus 3) 3 (cubeCycle 3))) = 27 := by
    rw [href, tripleValue_cycleClass_thirdChain _ cubeDegree cubeCocycle_latticePoint _ _
      (href ▸ hcyc), key]
    norm_num
  refine eq_of_forall_apply_eq (B 3) (fun _ => tripleValue cubeCocycle)
    (by norm_num : (27 : ℝ) ≠ 0) (fun i j => ?_) fun j => ?_
  · rw [h3, hval, if_pos]
    exact Subsingleton.elim (α := Fin 1) i j
  · rw [tripleValue_cycleClass_thirdChain _ cubeDegree cubeCocycle_latticePoint v c hz,
      map_smul, h]
    erw [hval]
    simp [mul_comm]

end Manifold.FlatTorus

end
