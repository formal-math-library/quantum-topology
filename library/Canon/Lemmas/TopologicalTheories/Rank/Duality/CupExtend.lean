/-
Twisted products of cochains extended from the nerve.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Duality.CupMatrix
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalTheories.Rank.Survival.LoopBoundary
import Canon.Lemmas.TopologicalTheories.Rho.Rank
import Canon.Lemmas.TopologicalFour.LTwoSignature.PairCocycle

/-!
# Twisted products of cochains extended from the nerve

Let a cocycle have the values of a pair cocycle `c` on short edges.  On a small simplex a cochain
extended from a fine nerve is the pullback along the nearest tuples, so on the small chain of a
chain the twisted product of two extended cochains is the twist by `c` of the rational matrix of the
untwisted product.

## Main results

* `FarTopology.Rank.cupValue_extendCochain`: the twisted product through the nerve.
* `FarTopology.Rank.chainValue_extendCochain`: chains see extensions through one vector on tuples.
-/

open Finsupp CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing
open SingularSubdivision TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank
open FarTopology.Rho.Duality

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [MetricSpace X] {ε ρ : ℝ} (N : Nerve X ε) {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1} {c : X → X → Γ}

/-- A cochain extended from the nerve, on a small simplex. -/
theorem extendCochain_apply_of_isSmall {k : ℕ} (V : N.Tuple k → MonoidAlgebra ℂ Γ)
    {σ : Twisted.Simplex X k} (hσ : IsSmall N.cover (SingularSimplex.toMap σ)) :
    N.extendCochain (groupAlgebraAct Γ) c a V σ =
      pullback (groupAlgebraAct Γ) c Twisted.simplexPos N.tuplePos (N.toTuples k) V
        (SingularSimplex.toMap σ) := by
  have hface : ∀ {n : ℕ} (τ : Twisted.Simplex X (n + 1)),
      IsSmall N.cover (SingularSimplex.toMap τ) → ∀ i, IsSmall N.cover
        (SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) := by
    intro n τ ⟨U, hU, h⟩ i
    refine ⟨U, hU, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [SimplicialObject.δ_def, SingularSimplex.toMap_map_op_apply]
    exact h ⟨_, rfl⟩
  have hone : Twisted.toSmallOne N.cover a k σ = single (σ, 1) 1 := by
    cases k with
    | zero =>
      simp [Twisted.toSmallOne, ← Twisted.hop_single_one, Twisted.hop_of_isSmall (1 : Γ) hσ]
    | succ k =>
      have h0 : Twisted.hop N.cover a k (Twisted.bdryOne a σ) = 0 := by
        rw [Twisted.bdryOne, map_sum]
        exact Finset.sum_eq_zero fun i _ => by
          rw [map_zsmul, Twisted.hop_of_isSmall _ (hface σ hσ i), smul_zero]
      simp [Twisted.toSmallOne, ← Twisted.hop_single_one, Twisted.hop_of_isSmall (1 : Γ) hσ, h0]
  rw [Nerve.extendCochain, Twisted.smallCochain, hone, Twisted.ev_single, map_one]
  rfl

/-- The values of a pulled back cochain as a sum over all tuples. -/
theorem pullback_eq_sum {I : Type*} {k : ℕ} (p : I → X) (D : (I →₀ ℤ) →ₗ[ℤ] (N.Tuple k →₀ ℤ))
    (V : N.Tuple k → MonoidAlgebra ℂ Γ) (i : I) :
    pullback (groupAlgebraAct Γ) c p N.tuplePos D V i =
      ∑ v, MonoidAlgebra.single (c (p i) (N.tuplePos v)) ((D (single i 1) v : ℤ) : ℂ) * V v := by
  refine (Finsupp.sum_fintype _ (fun v (m : ℤ) => m • groupAlgebraAct Γ (c (p i) (N.tuplePos v))
    (V v)) fun _ => zero_smul _ _).trans (Finset.sum_congr rfl fun v _ => ?_)
  rw [groupAlgebraAct_apply, ← smul_mul_assoc, ← Int.cast_smul_eq_zsmul ℂ,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

omit [Group Γ] in
/-- The element of an edge of a short simplex. -/
theorem edgeValue_eq_of_isSmall (hac : Twisted.IsEdgeValue ρ c a) {n : ℕ}
    {σ : Twisted.Simplex X n} (h : IsSmall (Twisted.diamCover ρ) (SingularSimplex.toMap σ))
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    edgeValue a i j hij σ = c (SingularSimplex.toMap σ (stdSimplex.vertex i))
      (SingularSimplex.toMap σ (stdSimplex.vertex j)) := by
  have h' := Twisted.label_ofMap hac h (stdSimplex.vertex i) (stdSimplex.vertex j)
  rwa [SingularSimplex.ofMap_toMap, label_toMap_vertex σ i j hij] at h'

variable (hρ : 8 * ε ≤ ρ) (hc : IsLocalCocycle ρ c) (hac : Twisted.IsEdgeValue ρ c a)
include hρ hc hac

/-- The twisted product of two extended cochains on one small simplex. -/
theorem twistedCup_extendCochain {k l n : ℕ} (V : N.Tuple k → MonoidAlgebra ℂ Γ)
    (W : N.Tuple l → MonoidAlgebra ℂ Γ) {σ : Twisted.Simplex X n}
    (hσ : IsSmall N.cover (SingularSimplex.toMap σ)) :
    twistedCup a k l n (N.extendCochain (groupAlgebraAct Γ) c a V)
        (N.extendCochain (groupAlgebraAct Γ) c a W) σ =
      ∑ v, ∑ w, adjointElement (V v) *
        (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
          (((N.toTuples k (single (SingularSimplex.toMap
              ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace k n).op σ)) 1) v : ℤ) : ℂ) *
            ((N.toTuples l (single (SingularSimplex.toMap
              ((TopCat.toSSet.obj (TopCat.of X)).map (backFace l n).op σ)) 1) w : ℤ) : ℂ)) *
          W w) := by
  obtain ⟨U, hU, hσU⟩ := hσ
  have hsub : ∀ {p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌), IsSmall N.cover (SingularSimplex.toMap
      ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ)) := fun f => ⟨U, hU, by
    rintro _ ⟨t, rfl⟩
    rw [SingularSimplex.toMap_map_op_apply]
    exact hσU ⟨_, rfl⟩⟩
  have hε : 0 ≤ ε := dist_nonneg.trans
    (N.dist_lt_of_mem_cover U hU _ (hσU ⟨vertices n 0, rfl⟩) _ (hσU ⟨vertices n 0, rfl⟩)).le
  have hd : ∀ t u, dist (SingularSimplex.toMap σ t) (SingularSimplex.toMap σ u) ≤ ε :=
    fun t u => (N.dist_lt_of_isSmall ⟨U, hU, hσU⟩ t u).le
  have hpos : ∀ {p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌), Twisted.simplexPos (SingularSimplex.toMap
      ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ)) =
        SingularSimplex.toMap σ (stdSimplex.vertex (f.toOrderHom 0)) := fun f => by
    rw [Twisted.simplexPos, SingularSimplex.toMap_map_op_apply]
    exact congrArg _ (stdSimplex.map_vertex _ _)
  rw [twistedCup, edgeFromZero, extendCochain_apply_of_isSmall N _ (hsub _),
    extendCochain_apply_of_isSmall N _ (hsub _), pullback_eq_sum, pullback_eq_sum,
    edgeValue_eq_of_isSmall hac (N.isSmall_diamCover (by linarith) ⟨U, hU, hσU⟩),
    ← adjointAddHom_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  set f := SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace k n).op σ)
  set b := SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map (backFace l n).op σ)
  rw [adjointAddHom_apply, adjointElement_mul, adjointElement_single, map_intCast, mul_assoc,
    ← mul_assoc (MonoidAlgebra.single _ _ : MonoidAlgebra ℂ Γ) _ (W w),
    ← mul_assoc (MonoidAlgebra.single _ _ : MonoidAlgebra ℂ Γ) _ (W w),
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul]
  congr 2
  rcases eq_or_ne (N.toTuples k (single f 1) v) 0 with hv | hv
  · simp [hv]
  rcases eq_or_ne (N.toTuples l (single b 1) w) 0 with hw | hw
  · simp [hw]
  congr 1
  have hv' := dist_le_of_mem_toTuples_small N f (hsub _) v (Finsupp.mem_support_iff.2 hv)
  have hw' := dist_le_of_mem_toTuples_small N b (hsub _) w (Finsupp.mem_support_iff.2 hw)
  rw [show f = _ from rfl, hpos] at hv'
  rw [show b = _ from rfl, hpos] at hw'
  rw [show f = _ from rfl, show b = _ from rfl, hpos, hpos]
  have h0 : (frontFace k n).toOrderHom 0 = 0 := Fin.ext (Nat.zero_min _)
  rw [h0] at hv' ⊢
  set x := SingularSimplex.toMap σ (stdSimplex.vertex 0)
  set y := SingularSimplex.toMap σ (stdSimplex.vertex ((backFace l n).toOrderHom 0))
  have hxy : dist x y ≤ ε := hd _ _
  rw [inv_mul_eq_iff_eq_mul]
  rw [hc x y (N.tuplePos w) (by linarith) (by linarith)
      ((dist_triangle x y _).trans (by linarith)),
    hc x (N.tuplePos v) (N.tuplePos w) (by linarith)
      ((dist_triangle4 (N.tuplePos v) x y _).trans (by linarith [dist_comm x (N.tuplePos v)]))
      ((dist_triangle x y _).trans (by linarith))]

/-- **The twisted product through the nerve.** On the small chain of a chain the twisted product
of two extended cochains is the twist of the rational matrix of the untwisted product. -/
theorem cupValue_extendCochain {k l n : ℕ} (z : singularChain X n)
    (V : N.Tuple k → MonoidAlgebra ℂ Γ) (W : N.Tuple l → MonoidAlgebra ℂ Γ) :
    cupValue a k l n (smallCycle N z) (N.extendCochain (groupAlgebraAct Γ) c a V)
        (N.extendCochain (groupAlgebraAct Γ) c a W) =
      ∑ v, ∑ w, adjointElement (V v) *
        (MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
          ((cupBlock N (smallCycle N z) (N.toTuples k) (N.toTuples l) v w : ℚ) : ℂ) * W w) := by
  have hB : ∀ (v : N.Tuple k) (w : N.Tuple l),
      MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
          ((cupBlock N (smallCycle N z) (N.toTuples k) (N.toTuples l) v w : ℚ) : ℂ) =
        (smallCycle N z).sum fun σ m => m •
          MonoidAlgebra.single (c (N.tuplePos v) (N.tuplePos w))
            (((N.toTuples k (single (SingularSimplex.toMap
                ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace k n).op σ)) 1) v : ℤ) : ℂ) *
              ((N.toTuples l (single (SingularSimplex.toMap
                ((TopCat.toSSet.obj (TopCat.of X)).map (backFace l n).op σ)) 1) w : ℤ) : ℂ)) :=
    fun v w => by
      rw [cupBlock_apply]
      simp only [Finsupp.sum]
      rw [Rat.cast_sum]
      refine (map_sum (MonoidAlgebra.singleAddHom (R := ℂ) (c (N.tuplePos v) (N.tuplePos w)))
        _ _).trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      show MonoidAlgebra.single _ _ = _
      rw [← Int.cast_smul_eq_zsmul ℂ, MonoidAlgebra.smul_single, smul_eq_mul]
      push_cast
      rfl
  rw [cupValue_apply, linearCombination_apply]
  simp only [hB, Finsupp.sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [Finset.sum_congr rfl fun σ hσ => congrArg
    (fun r : MonoidAlgebra ℂ Γ => smallCycle N z σ • r)
    (twistedCup_extendCochain N hρ hc hac V W (isSmall_of_mem_smallCycle N hσ))]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_comm

omit hρ hc hac in
/-- The values of a chain on extended cochains, through one vector on the tuples. -/
theorem chainValue_extendCochain {k : ℕ}
    (C : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ →₀ MonoidAlgebra ℂ Γ) :
    ∃ C' : N.Tuple k → MonoidAlgebra ℂ Γ, ∀ V,
      chainValue k C (N.extendCochain (groupAlgebraAct Γ) c a V) =
        ∑ x, adjointElement (V x) * C' x := by
  classical
  refine ⟨fun x => chainValue k C (N.extendCochain (groupAlgebraAct Γ) c a (Pi.single x 1)),
    fun V => ?_⟩
  have hV : V = ∑ x, fun y => (Pi.single x 1 : N.Tuple k → MonoidAlgebra ℂ Γ) y * V x := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply, ite_mul]
  have hadd : ∀ V V' : N.Tuple k → MonoidAlgebra ℂ Γ,
      N.extendCochain (groupAlgebraAct Γ) c a (V + V') =
        N.extendCochain (groupAlgebraAct Γ) c a V + N.extendCochain (groupAlgebraAct Γ) c a V' :=
    fun V V' => by
      rw [Nerve.extendCochain, Nerve.extendCochain, Nerve.extendCochain,
        ← Twisted.smallCochain_add]
      simp only [pullback_add_cochain, Pi.add_apply]
      rfl
  have hval : ∀ φ φ' : singularCochain X (MonoidAlgebra ℂ Γ) k,
      chainValue k C (φ + φ') = chainValue k C φ + chainValue k C φ' := fun φ φ' => by
    induction C using Finsupp.induction_linear with
    | zero => simp
    | add C C' h h' => simp only [map_add, Pi.add_apply, h, h']; abel
    | single σ r => simp [adjointElement_add, add_mul]
  let T : (N.Tuple k → MonoidAlgebra ℂ Γ) →+ MonoidAlgebra ℂ Γ :=
    AddMonoidHom.mk' (fun V => chainValue k C (N.extendCochain (groupAlgebraAct Γ) c a V))
      fun V V' => by rw [hadd, hval]
  show T V = _
  conv_lhs => rw [hV, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  show chainValue k C (N.extendCochain (groupAlgebraAct Γ) c a _) = _
  rw [Rho.extendCochain_mul_right]
  clear hV hadd hval T
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add C C' h h' => simp only [map_add, Pi.add_apply, h, h', mul_add]
  | single σ r => simp [adjointElement_mul, mul_assoc]

end FarTopology.Rank

end
