/-
Graded bases of the real homology of the flat three-torus.
-/
import Canon.Lemmas.Manifold.PointDual
import Canon.Lemmas.Manifold.TorusCubeCup
import Canon.Lemmas.Manifold.TorusHomologyBound
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.Manifold.UnitCap
import Canon.Lemmas.SingularHomology.CircleProductBound
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Separation.Lemmas

/-!
# The real homology of the three-torus

The real homology of `ℝ³ / ℤ³` has the bases formed by the class of a point, by the three
coordinate circles, by the three coordinate tori and by the class of the unit cube.  The winding
number of the coordinate `i` is a cocycle which takes the value one on the circle of `i` and zero
on the others, and its cap product with the cube is the torus of the two other coordinates,
taken in the cyclic order.

## Main definitions

* `Manifold.FlatTorus.windingCocycle i`: the winding number of the coordinate `i`.
* `Manifold.FlatTorus.coordCircleClass i`, `Manifold.FlatTorus.coordTorusClass i`: the classes of
  the coordinate circle of `i` and of the coordinate torus of `i + 1` and `i + 2`.

## Main results

* `Manifold.FlatTorus.exists_cycles_eval_eq_cup_coordTorusClass`: the tori are the cap products.
* `Manifold.FlatTorus.exists_gradedBasis_three`: the graded basis.
-/

open CategoryTheory AlgebraicTopology Module Simplicial Opposite
open scoped Manifold

noncomputable section

namespace Manifold.FlatTorus

/-! ### Circles, tori and winding cocycles -/

/-- The cocycle of the winding number in the direction of the coordinate `i`, with real
values. -/
def windingCocycle {d : ℕ} (i : Fin d) : singularCocyclesB ℝ (FlatTorus d) ℝ 1 :=
  ⟨_, intCast_mem_singularCocycles ℝ (singularCocycleMap ℤ ℤ 1 (coordPair i i)
    ⟨TorusCup.windCochainOne, TorusCup.windCochainOne_mem⟩).2⟩

/-- On a segment with vertices in the lattice the winding cocycle is the difference of the
coordinates. -/
theorem windingCocycle_affineSimplex {d : ℕ} (i : Fin d) (P₀ P₁ : EuclideanSpace ℝ (Fin d))
    (n₀ n₁ : ℤ) (h₀ : P₀ i = n₀) (h₁ : P₁ i = n₁) :
    (windingCocycle i : singularCochain (FlatTorus d) ℝ 1)
        (SingularSimplex.affineSimplex (projMap d) ![P₀, P₁]) = ((n₁ - n₀ : ℤ) : ℝ) := by
  have hmap : (TopCat.toSSet.map (TopCat.ofHom (coordPair i i))).app (op ⦋1⦌)
      (SingularSimplex.affineSimplex (projMap d) ![P₀, P₁]) =
      SingularSimplex.seg TorusCup.cover (P₀ i, P₀ i) (P₁ i, P₁ i) := by
    refine SingularSimplex.ext_toMap fun s => ?_
    change coordPair i i (SingularSimplex.toMap
      (SingularSimplex.affineSimplex (projMap d) ![P₀, P₁]) s) = _
    rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.affineSimplex,
      SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
    refine Prod.ext ?_ ?_ <;>
    · change (((SingularSimplex.affine ![P₀, P₁] s) i : ℝ) : UnitAddCircle) = ((_ : ℝ) :
        UnitAddCircle)
      congr 1
  change ((TorusCup.windCochainOne ((TopCat.toSSet.map (TopCat.ofHom (coordPair i i))).app (op ⦋1⦌)
    (SingularSimplex.affineSimplex (projMap d) ![P₀, P₁])) : ℤ) : ℝ) = _
  rw [hmap, TorusCup.windCochainOne_seg _ _ (by rw [h₀]; exact cover_intCast _ _)
    (by rw [h₁]; exact cover_intCast _ _) (n₁ - n₀) (by simp [h₀, h₁])]

/-- The segment from the origin to the unit vector of the coordinate `i`, a loop of the torus. -/
def coordCircleChain (i : Fin 3) : singularChain (FlatTorus 3) 1 :=
  affineChain (projMap 3) ![0, EuclideanSpace.single i (1 : ℝ)]

/-- The unit square of the coordinates `i + 1` and `i + 2`, cut along its diagonal into two
triangles, with the orientation in which the coordinate `i + 1` comes first. -/
def coordTorusChain (i : Fin 3) : singularChain (FlatTorus 3) 2 :=
  affineChain (projMap 3) ![0, EuclideanSpace.single (i + 1) (1 : ℝ),
      EuclideanSpace.single (i + 1) (1 : ℝ) + EuclideanSpace.single (i + 2) (1 : ℝ)] -
    affineChain (projMap 3) ![0, EuclideanSpace.single (i + 2) (1 : ℝ),
      EuclideanSpace.single (i + 1) (1 : ℝ) + EuclideanSpace.single (i + 2) (1 : ℝ)]

/-- The real homology class of the coordinate circle of `i`. -/
def coordCircleClass (i : Fin 3) : (singularChainComplexB ℝ (FlatTorus 3)).homology 1 :=
  cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 1
    (singularChainToReal (FlatTorus 3) 1 (coordCircleChain i))

/-- The real homology class of the coordinate torus of `i + 1` and `i + 2`, oriented in this
order. -/
def coordTorusClass (i : Fin 3) : (singularChainComplexB ℝ (FlatTorus 3)).homology 2 :=
  cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 2
    (singularChainToReal (FlatTorus 3) 2 (coordTorusChain i))

/-- The coordinate circle is a cycle. -/
theorem isCycle_coordCircleChain (i : Fin 3) :
    IsCycle ℝ (singularChainComplexB ℝ (FlatTorus 3)) 1
      (singularChainToReal (FlatTorus 3) 1 (coordCircleChain i)) := by
  have h : affineChain (projMap 3) ![EuclideanSpace.single i (1 : ℝ)] =
      affineChain (projMap 3) ![(0 : EuclideanSpace ℝ (Fin 3))] := by
    rw [affineChain, affineChain]
    congr 1
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, SingularSimplex.affineSimplex,
      SingularSimplex.toMap_ofMap]
    change proj (SingularSimplex.affine ![EuclideanSpace.single i (1 : ℝ)] s) =
      proj (SingularSimplex.affine ![0] s)
    simp [SingularSimplex.affine_apply, proj_single_one, proj_zero]
  rw [isCycle_succ_iff, singularChainToReal_boundary, coordCircleChain,
    singularChainBoundary_affineChain_two, h, sub_self, map_zero]

/-- **The cap product of a winding cocycle with the cube**, on cochains: the cup product of a
cochain with the winding cocycle of `i` takes on the cube the value of the cochain on the
coordinate torus of `i + 1` and `i + 2`. -/
theorem linearCombination_cochainCup_windingCocycle (i : Fin 3)
    (φ : singularCochain (FlatTorus 3) ℝ 2) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 1 φ
        (windingCocycle i : singularCochain (FlatTorus 3) ℝ 1)) (cubeCycle 3) =
      Finsupp.linearCombination ℤ φ (coordTorusChain i) := by
  let P : Equiv.Perm (Fin 3) := Equiv.addRight (i + 1)
  let N : Equiv.Perm (Fin 3) := P * Equiv.swap 0 1
  have hperm : ∀ j : Fin 3, (∀ π : Equiv.Perm (Fin 3), π 2 = j →
      π = Equiv.addRight (j + 1) ∨ π = Equiv.addRight (j + 1) * Equiv.swap 0 1) ∧
      Equiv.Perm.sign (Equiv.addRight (j + 1)) = 1 ∧
      Equiv.addRight (j + 1) ≠ Equiv.addRight (j + 1) * Equiv.swap 0 1 ∧
      Equiv.addRight (j + 1) 0 = j + 1 ∧ Equiv.addRight (j + 1) 1 = j + 2 ∧
      Equiv.addRight (j + 1) 2 = j := by decide
  obtain ⟨hpn, hsign, hne, hP0, hP1, hP2⟩ := hperm i
  have hterm : ∀ π : Equiv.Perm (Fin 3),
      cochainCup (LinearMap.mul ℝ ℝ) 2 1 φ (windingCocycle i : singularCochain (FlatTorus 3) ℝ 1)
          (SingularSimplex.affineSimplex (projMap 3) (cubeVertex π)) =
        φ (SingularSimplex.affineSimplex (projMap 3)
          ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2]) * if π 2 = i then 1 else 0 := by
    intro π
    have h1 : cubeVertex π ∘ (frontFace 2 (2 + 1)).toOrderHom =
        ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] := by
      funext j
      fin_cases j <;> rfl
    have h2 : cubeVertex π ∘ (backFace 1 (2 + 1)).toOrderHom =
        ![cubeVertex π 2, cubeVertex π 3] := by
      funext j
      fin_cases j <;> rfl
    rw [cochainCup_apply, SingularSimplex.map_affineSimplex, SingularSimplex.map_affineSimplex,
      h1, h2, LinearMap.mul_apply',
      windingCocycle_affineSimplex i _ _ (if π 2 = i then 0 else 1) 1]
    · split_ifs <;> simp
    · rw [cubeVertex_apply]
      obtain ⟨m, rfl⟩ := π.surjective i
      fin_cases m <;> simp [π.injective.eq_iff]
    · rw [cubeVertex_apply]
      simp [(π.symm i).isLt]
  have hfront : ∀ (j : Fin 3) (π : Equiv.Perm (Fin 3)), π 0 = j + 1 → π 1 = j + 2 →
      ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] =
          ![0, EuclideanSpace.single (j + 1) (1 : ℝ),
            EuclideanSpace.single (j + 1) (1 : ℝ) + EuclideanSpace.single (j + 2) (1 : ℝ)] ∧
        ![cubeVertex (π * Equiv.swap 0 1) 0, cubeVertex (π * Equiv.swap 0 1) 1,
            cubeVertex (π * Equiv.swap 0 1) 2] =
          ![0, EuclideanSpace.single (j + 2) (1 : ℝ),
            EuclideanSpace.single (j + 1) (1 : ℝ) + EuclideanSpace.single (j + 2) (1 : ℝ)] := by
    intro j π h0 h1
    have hv : ∀ (σ : Equiv.Perm (Fin 3)), cubeVertex σ 0 = 0 ∧
        cubeVertex σ 1 = EuclideanSpace.single (σ 0) (1 : ℝ) ∧
        cubeVertex σ 2 =
          EuclideanSpace.single (σ 0) (1 : ℝ) + EuclideanSpace.single (σ 1) (1 : ℝ) := by
      intro σ
      refine ⟨?_, ?_, ?_⟩ <;> ext l <;> obtain ⟨m, rfl⟩ := σ.surjective l <;>
        rw [cubeVertex_apply] <;> fin_cases m <;> simp [σ.injective.eq_iff]
    obtain ⟨a0, a1, a2⟩ := hv π
    obtain ⟨b0, b1, b2⟩ := hv (π * Equiv.swap 0 1)
    rw [a0, a1, a2, b0, b1, b2, h0, h1]
    simp [h0, h1, add_comm]
  obtain ⟨hP, hN⟩ := hfront i P hP0 hP1
  rw [cubeCycle, map_sum, Finset.sum_eq_add P N hne]
  · simp only [map_zsmul, affineChain, Finsupp.linearCombination_single, one_smul, coordTorusChain,
      map_sub, hterm, Equiv.Perm.sign_mul, N]
    rw [hP, hN]
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
    rw [show Equiv.Perm.sign P = 1 from hsign, hs]
    have hN2 : (P * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = i := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact hP2
    rw [show P 2 = i from hP2, hN2, if_pos rfl, mul_one, mul_one]
    simp [sub_eq_add_neg]
  · intro π _ hπ
    rw [map_zsmul, affineChain, Finsupp.linearCombination_single, one_smul, hterm]
    have : π 2 ≠ i := fun h => (hpn π h).elim hπ.1 hπ.2
    simp [this]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The coordinate torus is a cycle. -/
theorem isCycle_coordTorusChain (i : Fin 3) :
    IsCycle ℝ (singularChainComplexB ℝ (FlatTorus 3)) 2
      (singularChainToReal (FlatTorus 3) 2 (coordTorusChain i)) := by
  rw [isCycle_succ_iff, singularChainToReal_boundary]
  refine eq_of_forall_singularChainEval_eq fun ψ => ?_
  rw [map_zero, singularChainEval_singularChainToReal,
    ← linearCombination_singularCoboundary_eq (R := ℝ),
    ← linearCombination_cochainCup_windingCocycle]
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ.1
    (cochainCupAux_singularCoboundary_left (LinearMap.mul ℝ ℝ) ψ (windingCocycle i).2 3 rfl)
  change Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) (1 + 1) 1 3
    (singularCoboundary ℝ (FlatTorus 3) ℝ 1 ψ) (windingCocycle i).1) (cubeCycle 3) = 0
  rw [← hη, linearCombination_singularCoboundary_eq (R := ℝ), singularChainBoundary_cubeCycle,
    map_zero]

/-- **The coordinate tori are the cap products of the winding cocycles with the cube.** -/
theorem exists_cycles_eval_eq_cup_coordTorusClass (i : Fin 3) :
    ∃ c : (singularChainComplexB ℝ (FlatTorus 3)).cycles 2,
      ((singularChainComplexB ℝ (FlatTorus 3)).homologyπ 2).hom c = coordTorusClass i ∧
        ∀ φ : singularCochain (FlatTorus 3) ℝ 2,
          singularChainEval ℝ 2 φ
              (((singularChainComplexB ℝ (FlatTorus 3)).iCycles 2).hom c) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 1 φ
              (windingCocycle i : singularCochain (FlatTorus 3) ℝ 1)) (cubeCycle 3) := by
  refine ⟨((singularChainComplexB ℝ (FlatTorus 3)).sc 2).moduleCatCyclesIso.inv.hom
    ⟨_, isCycle_coordTorusChain i⟩, ?_, fun φ => ?_⟩
  · rw [← cycleClass_of_isCycle ℝ 2 _ (isCycle_coordTorusChain i)]
    rfl
  · rw [iCycles_moduleCatCyclesIso_inv, singularChainEval_singularChainToReal,
      linearCombination_cochainCup_windingCocycle]

/-- The winding cocycle of `i` is one on the circle of `i` and zero on the two others. -/
theorem kronecker_windingCocycle_coordCircleClass (i j : Fin 3) :
    singularCohomologyB.kronecker ℝ (FlatTorus 3) ℝ 1 (Submodule.Quotient.mk (windingCocycle j))
      (coordCircleClass i) = if i = j then 1 else 0 := by
  erw [singularCohomologyB.kronecker_mk_cycleClass ℝ _ _ (isCycle_coordCircleChain i),
    singularChainEval_singularChainToReal]
  rw [coordCircleChain, affineChain, Finsupp.linearCombination_single, one_smul,
    windingCocycle_affineSimplex j _ _ 0 (if i = j then 1 else 0) (by simp) (by
      by_cases h : i = j <;> simp [h, Ne.symm])]
  split_ifs <;> simp

/-- The cocycle of the coordinates `j + 1` and `j + 2` is one on the torus of `j + 1` and `j + 2`
and zero on the two others. -/
theorem kronecker_pairCochain_coordTorusClass (i j : Fin 3) :
    singularCohomologyB.kronecker ℝ (FlatTorus 3) ℝ 2
      (Submodule.Quotient.mk ⟨pairCochain (j + 1) (j + 2), pairCochain_mem_singularCocycles _ _⟩)
      (coordTorusClass i) = if i = j then 1 else 0 := by
  erw [singularCohomologyB.kronecker_mk_cycleClass ℝ _ _ (isCycle_coordTorusChain i),
    singularChainEval_singularChainToReal]
  let u : Fin 3 → Fin 3 → ℤ := fun a l => if l = a then 1 else 0
  have hu : ∀ a l, (EuclideanSpace.single a (1 : ℝ)) l = ((u a l : ℤ) : ℝ) := fun a l =>
      by
    simp only [u, PiLp.single_apply]
    split_ifs <;> simp
  rw [coordTorusChain, map_sub, affineChain, affineChain, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul]
  simp only
  rw [pairCochain_affineSimplex _ _ _ _ _ (fun _ => 0) (u (i + 1)) (u (i + 1) + u (i + 2))
      (fun l => by simp) (hu _) (fun l => by simp [u]),
    pairCochain_affineSimplex _ _ _ _ _ (fun _ => 0) (u (i + 2)) (u (i + 1) + u (i + 2))
      (fun l => by simp) (hu _) (fun l => by simp [u])]
  have key : ∀ a b : Fin 3,
      (u (a + 1) (b + 1) - 0) * ((u (a + 1) + u (a + 2)) (b + 2) - u (a + 1) (b + 2)) -
        (u (a + 2) (b + 1) - 0) * ((u (a + 1) + u (a + 2)) (b + 2) - u (a + 2) (b + 2)) =
      if a = b then 1 else 0 := by decide
  exact_mod_cast key i j

/-! ### The graded basis -/

/-- A family of homology classes with dual cocycles and as many members as an upper bound of the
dimension is a basis. -/
theorem exists_basis_of_dual {d n m : ℕ} (hm : d.choose n ≤ m)
    (v : Fin m → (singularChainComplexB ℝ (FlatTorus d)).homology n)
    (a : Fin m → singularCocyclesB ℝ (FlatTorus d) ℝ n)
    (h : ∀ i j, singularCohomologyB.kronecker ℝ (FlatTorus d) ℝ n
      (Submodule.Quotient.mk (a j)) (v i) = if i = j then 1 else 0) :
    ∃ B : Basis (Fin m) ℝ ((singularChainComplexB ℝ (FlatTorus d)).homology n), ⇑B = v := by
  obtain ⟨hfin, hle⟩ := finite_homology_and_finrank_le d n
  have hli : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
    let L : (singularChainComplexB ℝ (FlatTorus d)).homology n →ₗ[ℝ] ℝ :=
      singularCohomologyB.kronecker ℝ (FlatTorus d) ℝ n (Submodule.Quotient.mk (a j))
    have hL : ∀ i, L (v i) = if i = j then 1 else 0 := fun i => h i j
    simpa [map_sum, hL] using congrArg L hg
  have hc := hli.fintype_card_le_finrank
  exact ⟨Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp at hc ⊢; omega)).ge,
    Basis.coe_mk _ _⟩

/-- The numbers of vectors in the graded basis of the three-torus: `1, 3, 3, 1`. -/
def bettiThree (n : ℕ) : ℕ := Nat.choose 3 n

/-- **A graded basis of the real homology of the three-torus**: a point, the three circles, the
three tori and the cube. -/
theorem exists_gradedBasis_three (x₀ : FlatTorus 3) :
    ∃ h : ∀ n, Basis (Fin (bettiThree n)) ℝ ((singularChainComplexB ℝ (FlatTorus 3)).homology n),
      (∀ j, h 0 j = pointClass ℝ x₀) ∧ (∀ j, h 1 j = coordCircleClass j) ∧
        (∀ j, h 2 j = coordTorusClass j) ∧
        ∀ j, h 3 j = cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 3
          (singularChainToReal (FlatTorus 3) 3 (cubeCycle 3)) := by
  have := isPathConnected_torus 3
  obtain ⟨B₁, hB₁⟩ := exists_basis_of_dual (d := 3) (n := 1) (m := 3) (by decide) coordCircleClass
    windingCocycle kronecker_windingCocycle_coordCircleClass
  obtain ⟨B₂, hB₂⟩ := exists_basis_of_dual (d := 3) (n := 2) (m := 3) (by decide) coordTorusClass
    (fun j => ⟨pairCochain (j + 1) (j + 2), pairCochain_mem_singularCocycles _ _⟩)
    kronecker_pairCochain_coordTorusClass
  have hne := (isFundamentalCycle_cubeCycle 2).cycleClass_singularChainToReal_ne_zero
  have hli : LinearIndependent ℝ (fun _ : Fin 1 => cycleClass ℝ
      (singularChainComplexB ℝ (FlatTorus 3)) 3
      (singularChainToReal (FlatTorus 3) 3 (cubeCycle 3))) := linearIndependent_unique_iff.2 hne
  have h3 : Fintype.card (Fin 1) = finrank ℝ ((singularChainComplexB ℝ (FlatTorus 3)).homology 3)
      := by
    obtain ⟨hfin, hle⟩ := finite_homology_and_finrank_le 3 3
    have := hli.fintype_card_le_finrank
    simp at this hle ⊢
    omega
  refine ⟨fun n => match n with
    | 0 => pointClassBasisOfPathConnected ℝ (Fin 1) x₀
    | 1 => B₁
    | 2 => B₂
    | 3 => (basisOfLinearIndependentOfCardEqFinrank hli h3 : Basis (Fin 1) ℝ _)
    | m + 4 =>
      (have hs : Subsingleton ((singularChainComplexB ℝ (FlatTorus 3)).homology (m + 4)) := by
        obtain ⟨hfin, hle⟩ := finite_homology_and_finrank_le 3 (m + 4)
        rw [Nat.choose_eq_zero_of_lt (by omega)] at hle
        exact Module.finrank_zero_iff.1 (Nat.le_zero.1 hle)
      (Module.Basis.empty _ : Basis (Fin 0) ℝ _).reindex
        (finCongr (Nat.choose_eq_zero_of_lt (by omega : 3 < m + 4)).symm)),
    fun j => pointClassBasisOfPathConnected_apply ℝ (Fin 1) x₀ j, fun j => congrFun hB₁ j,
    fun j => congrFun hB₂ j, fun j => ?_⟩
  show (basisOfLinearIndependentOfCardEqFinrank hli h3) j = _
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

end Manifold.FlatTorus
