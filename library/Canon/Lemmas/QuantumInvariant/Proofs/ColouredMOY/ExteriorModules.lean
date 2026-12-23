/-
The quantum exterior powers as objects of the ribbon category of modules of quantum `sl_N`.
-/
import Canon.Bridge.Proofs.QuantumInvariant.SweepStateSum.Coordinates
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.CrossingEntries
import Canon.Lemmas.QuantumGroup.ExteriorPowerSimple
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.Tilting.TwistBalanced

/-!
# Quantum exterior powers as colours of links

The quantum exterior powers of the natural module of quantum `sl_N` are simple modules of type 1, of
the fundamental weights.  In the bases of the wedges `K_{2ρ}` is diagonal, and the coefficients of
the braidings and of their inverses are the sums over the ladders of Murakami, Ohtsuki and Yamada,
up to signs and powers of the parameter.

## Main definitions

* `QuantumGroup.exteriorPower.typeOneModule`: the quantum exterior power.
* `QuantumGroup.exteriorPower.typeOneBasis`: its basis of the wedges.

## Main results

* `QuantumGroup.exteriorPower.typeOneModule_simple`: its highest weight; it is simple.
* `QuantumGroup.exteriorPower.typeOneModule_K_twoRho`: `K_{2ρ}` on the wedges.
* `QuantumGroup.exteriorPower.formTensor_crossing`: the coefficients of the braidings.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open Canon.SlicedTangle (crossing formTensor)

namespace QuantumGroup.exteriorPower

open RestrictedUq (typeOne)
open ExteriorWebs GlFoam

variable (N : ℕ) {K : Type} [Field K] (s : Kˣ) (a : ℕ)

/-- The quantum exterior power in degree `a` as a module of type 1. -/
def typeOneModule : (typeOne (glCartan N) (s ^ (glCartan N).index)).FullSubcategory :=
  ⟨{ V := Subsets N a →₀ K, ρ := restrictedRep N a _ }, (isRestricted_restrictedRep a _).isTypeOne⟩

/-- The basis of the wedges. -/
def typeOneBasis : Module.Basis (Subsets N a) K (typeOneModule N s a).obj.V :=
  (Finsupp.basisSingleOne : Module.Basis (Subsets N a) K (Subsets N a →₀ K))

variable {N a}

/-- The quantum exterior power in degree `a` has the `a`-th fundamental weight as highest weight,
and it is simple. -/
theorem typeOneModule_simple (ha : a ≤ N) :
    (∃ v : (typeOneModule N s a).obj.V, v ≠ 0 ∧
      v ∈ RestrictedUq.weightSpace (typeOneModule N s a).obj.ρ
        (fun j => if (j : ℕ) + 1 = a then 1 else 0) ∧
        ∀ j, (typeOneModule N s a).obj.ρ (RestrictedUq.E (RootDatum.rootLattice (glCartan N)) K
          (s ^ (glCartan N).index) j 1) v = 0) ∧
      ∀ p : Submodule K (typeOneModule N s a).obj.V,
        (∀ x, ∀ y ∈ p, (typeOneModule N s a).obj.ρ x y ∈ p) → p = ⊥ ∨ p = ⊤ := by
  have h := isRestricted_restrictedRep (n := N) a (s ^ (glCartan N).index)
  let A : Subsets N a := ⟨Finset.univ.filter fun i => (i : ℕ) < a,
    Fin.card_filter_val_lt.trans (min_eq_right ha)⟩
  refine ⟨⟨Finsupp.single A 1, ?_, ?_, fun j => ?_⟩, fun p hp => ?_⟩
  · exact Finsupp.single_ne_zero.2 one_ne_zero
  · have e : (fun j : Fin (N - 1) => if (j : ℕ) + 1 = a then (1 : ℤ) else 0) =
        fun j => torusExponent j A.1 := by
      funext j
      simp only [torusExponent, A, lower, upper, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    exact e ▸ h.single_mem_weightSpace A
  · refine (congrArg (fun f => f (Finsupp.single A (1 : K))) (h.E_one j)).trans ?_
    rw [move_single, one_smul]
    refine moved_of_not a fun h => ?_
    simp only [A, lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at h
    omega
  · exact or_iff_not_imp_left.2 fun h0 => eq_top_of_move_mem
      (fun i y hy => h.E_one i ▸ hp _ y hy) (fun i y hy => h.F_one i ▸ hp _ y hy) h0

/-- The determinant of the Cartan matrix of `sl_N` is `N`. -/
theorem index_glCartan (hN : 0 < N) : (glCartan N).index = N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact_mod_cast CartanDatum.index_typeA (n := n)

/-- `K_{2ρ}` scales a wedge by the weight of its letters. -/
theorem typeOneModule_K_twoRho (hN : 0 < N) (S : Subsets N a) :
    (typeOneModule N s a).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (glCartan N)) K
      (s ^ (glCartan N).index) (glCartan N).twoRho) (typeOneBasis N s a S) =
        (((s ^ (N : ℤ)) ^ letterWeight S.1 : Kˣ) : K) • typeOneBasis N s a S := by
  refine (congrArg (fun M => (LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne).symm M
    (Finsupp.single S (1 : K))) (restrictedMatrixRep_K a K _ _)).trans ?_
  refine (toMatrixAlgEquiv_symm_diagonal a _ S).trans
    (congrArg (fun c : K => c • Finsupp.single S (1 : K)) ?_)
  rw [twoRho_sum_torusExponent, index_glCartan hN, ← crossDiff_compl]
  rfl

/-- The coordinates of a pair of wedges, read on subsets. -/
theorem formTensor_coord {a b : ℕ} (C : Subsets N b) (E : Subsets N a)
    (z : (Subsets N b →₀ K) ⊗[K] (Subsets N a →₀ K)) :
    formTensor (Finsupp.basisSingleOne.coord C) (Finsupp.basisSingleOne.coord E) z =
      coord C.1 E.1 (TensorProduct.map (toWedge b) (toWedge a) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    rw [Canon.SlicedTangle.formTensor_tmul, TensorProduct.map_tmul, coord_tmul, toWedge_apply,
      toWedge_apply]
    rfl

/-- The two ways to write the factor of a crossing. -/
theorem crossing_factor (a b X : ℕ) {ε : ℤ} (L : K) :
    (-1) ^ (a * b) * ((s ^ (-ε * (a * b)) : Kˣ) : K) * ((-1) ^ (min a b + X) *
      (((s ^ (N : ℤ)) ^ (ε * if a = b then (a : ℤ) * (N - a + 1) else 0) : Kˣ) : K) * L) =
      (-1) ^ (a * b - min a b) *
        ((s ^ (ε * if a = b then (a : ℤ) * (N - a) * (N + 1) else -(a * b)) : Kˣ) : K) *
          (-1) ^ X * L := by
  have h1 : min a b ≤ a * b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact (min_le_left _ _).trans (Nat.le_mul_of_pos_right a hb)
  have h2 : (-1 : K) ^ (a * b) * (-1) ^ min a b = (-1) ^ (a * b - min a b) := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h1
    rw [hc, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]
  have h3 : ((s ^ (-ε * (a * b)) : Kˣ) : K) *
      (((s ^ (N : ℤ)) ^ (ε * if a = b then (a : ℤ) * (N - a + 1) else 0) : Kˣ) : K) =
        ((s ^ (ε * if a = b then (a : ℤ) * (N - a) * (N + 1) else -(a * b)) : Kˣ) : K) := by
    rw [← Units.val_mul, ← zpow_mul, ← zpow_add]
    congr 2
    split_ifs with h
    · rw [h]
      ring
    · ring
  rw [← h2, ← h3, pow_add]
  ring

/-- **The coefficients of the braidings of quantum exterior powers** are the sums over the ladders
of the calculus of Murakami, Ohtsuki and Yamada, up to signs and powers of the parameter. -/
theorem formTensor_crossing [Algebra ℚ K]
    [BraidedCategory (typeOne (glCartan N) (s ^ (glCartan N).index)).FullSubcategory]
    (hN : 0 < N) (hs : ¬ IsOfFinOrder s) {w₀ : List (Fin (N - 1))}
    (hw₀ : (glCartan N).IsLongestWord w₀)
    (hβ : ∀ X Y : (typeOne (glCartan N) (s ^ (glCartan N).index)).FullSubcategory,
      (β_ X Y).hom.hom.1 = RestrictedUq.braiding (glCartan N) s X.obj.ρ Y.obj.ρ w₀)
    {a b : ℕ} (o : Bool) (A : Subsets N a) (B : Subsets N b) (C : Subsets N b) (E : Subsets N a) :
    formTensor ((typeOneBasis N s b).coord C) ((typeOneBasis N s a).coord E)
      ((crossing (typeOneModule N s a) (typeOneModule N s b) o).hom.1
        (typeOneBasis N s a A ⊗ₜ[K] typeOneBasis N s b B)) =
      (-1) ^ (a * b - min a b) *
        ((s ^ ((if o then 1 else -1) * if a = b then (a : ℤ) * (N - a) * (N + 1) else -(a * b)) :
          Kˣ) : K) *
          (-1) ^ (cross A.1 B.1 + cross C.1 E.1) *
            ladderSum (s ^ (N : ℤ)) (if o then 1 else -1) A.1 B.1 C.1 E.1 := by
  have hq := QuantumInvariant.pow_index_pow_ne_one (glCartan N) s
    (CartanDatum.isFiniteType_typeA (N - 1)) hs
  have hcoord {ε : ℤ} (hε : ε = 1 ∨ ε = -1) := GlFoam.coord_crossing (A := A.1) (E := E.1)
    (s ^ (glCartan N).index) hε (C.2.trans B.2.symm)
  rw [A.2, B.2] at hcoord
  refine (formTensor_coord C E _).trans ?_
  cases o
  · let z : (Subsets N b →₀ K) ⊗[K] (Subsets N a →₀ K) :=
      (β_ (typeOneModule N s b) (typeOneModule N s a)).inv.hom.1
        (typeOneBasis N s a A ⊗ₜ[K] typeOneBasis N s b B)
    have hz : RestrictedUq.braiding (glCartan N) s (restrictedRep N b _) (restrictedRep N a _) w₀
        z = Finsupp.single A (1 : K) ⊗ₜ[K] Finsupp.single B (1 : K) := by
      refine (LinearMap.congr_fun (hβ (typeOneModule N s b) (typeOneModule N s a)).symm z).trans ?_
      exact LinearMap.congr_fun (congrArg (fun f => f.hom.1)
        (β_ (typeOneModule N s b) (typeOneModule N s a)).inv_hom_id)
          (typeOneBasis N s a A ⊗ₜ[K] typeOneBasis N s b B)
    have h := map_toWedge_eq_crossing_braiding hN hq (isRestricted_restrictedRep b _)
      (isRestricted_restrictedRep a _) hw₀ z
    rw [hz, TensorProduct.map_tmul, toWedge_single, toWedge_single] at h
    refine (congrArg (coord C.1 E.1) h).trans ?_
    rw [map_smul]
    refine (congrArg _ (hcoord (.inr rfl))).trans ?_
    rw [index_glCartan hN]
    refine Eq.trans ?_ (crossing_factor s a b _ _)
    simp only [Bool.false_eq_true, if_false, neg_neg, one_mul, smul_eq_mul, mul_comm b a,
      mul_comm (b : ℤ) a]
  · have h := map_toWedge_braiding hN hq (isRestricted_restrictedRep a _)
      (isRestricted_restrictedRep b _) hw₀ (Finsupp.single A (1 : K) ⊗ₜ[K] Finsupp.single B (1 : K))
    rw [TensorProduct.map_tmul, toWedge_single, toWedge_single] at h
    refine (congrArg (fun f : (Subsets N a →₀ K) ⊗[K] (Subsets N b →₀ K) →ₗ[K]
      (Subsets N b →₀ K) ⊗[K] (Subsets N a →₀ K) => coord C.1 E.1
        (TensorProduct.map (toWedge b) (toWedge a)
          (f (Finsupp.single A (1 : K) ⊗ₜ[K] Finsupp.single B (1 : K)))))
        (hβ (typeOneModule N s a) (typeOneModule N s b))).trans ?_
    refine (congrArg (coord C.1 E.1) h).trans ?_
    rw [map_smul]
    refine (congrArg _ (hcoord (.inl rfl))).trans ?_
    rw [index_glCartan hN]
    refine Eq.trans ?_ (crossing_factor s a b _ _)
    simp only [if_true, neg_one_mul, smul_eq_mul]

end QuantumGroup.exteriorPower
