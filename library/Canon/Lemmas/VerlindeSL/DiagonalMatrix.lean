/-
The diagonal matrices of quantum `SL_n` and their action on comodules.
-/
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism
import Canon.QuantumGroup.OqSL.VectorComodule
import Mathlib.Analysis.Complex.Basic

/-!
# Diagonal matrices

A diagonal matrix of quantum `SL_n` is a character of `O_q(SL_n)` that vanishes on the generators
`x i j` with `i ≠ j`.

* `VerlindeSL.DiagonalMatrix.ofEntries`: the diagonal matrix with given entries of product one;
* `VerlindeSL.DiagonalMatrix.prod_eq_one`: the entries of a diagonal matrix have product one;
* `VerlindeSL.DiagonalMatrix.act_vector`: a diagonal matrix multiplies the coordinates of a vector
  by its entries;
* `VerlindeSL.DiagonalMatrix.trivial`: the comodule with a given space and the trivial coaction;
* `VerlindeSL.DiagonalMatrix.coact_one`, `VerlindeSL.DiagonalMatrix.exists_hom`: the groups `SL_0`
  and `SL_1` are trivial.
-/

open scoped TensorProduct

open CategoryTheory QuantumGroup

namespace VerlindeSL.DiagonalMatrix

variable {q : ℂˣ} {n : ℕ}

/-- The diagonal matrix with entries `t i`, of product one, as a character. -/
noncomputable def ofEntries (q : ℂˣ) (t : Fin n → ℂ) (ht : (List.ofFn t).prod = 1) :
    (OqSL ℂ q n).1 →ₐ[ℂ] ℂ :=
  OqSL.lift (fun i j => if i = j then t i else 0) (rel_diagonal q t (fun _ _ => mul_comm _ _) ht)

theorem ofEntries_x (t : Fin n → ℂ) (ht : (List.ofFn t).prod = 1) (i j : Fin n) :
    ofEntries q t ht (OqSL.x i j) = if i = j then t i else 0 :=
  OqSL.lift_x _ _ i j

/-- The entries of a diagonal matrix have product one. -/
theorem prod_eq_one {t : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ} (ht : ∀ i j, i ≠ j → t (OqSL.x i j) = 0) :
    ∏ i, t (OqSL.x i i) = 1 := by
  have h := congrArg t (OqSL.qdet_x (R := ℂ) (q := q) (n := n))
  have h' : (fun i j => t (OqSL.x i j)) = fun i j => if i = j then t (OqSL.x i i) else 0 := by
    funext i j
    split_ifs with hij
    · rw [hij]
    · exact ht i j hij
  rwa [map_qdet, map_one, h', qdet_diagonal q fun i => t (OqSL.x i i), List.prod_ofFn] at h

/-- The entries of a diagonal matrix are not zero. -/
theorem ne_zero {t : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ} (ht : ∀ i j, i ≠ j → t (OqSL.x i j) = 0)
    (i : Fin n) : t (OqSL.x i i) ≠ 0 :=
  Finset.prod_ne_zero_iff.1 ((prod_eq_one ht).trans_ne one_ne_zero) i (Finset.mem_univ i)

/-- For two indices `i ≠ j` there is a diagonal matrix with entries `2` and `2⁻¹` there and `1`
elsewhere. -/
theorem exists_entries (q : ℂˣ) {i j : Fin n} (hij : i ≠ j) :
    ∃ t : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ, (∀ k l, k ≠ l → t (OqSL.x k l) = 0) ∧
      ∀ k, t (OqSL.x k k) = if k = i then 2 else if k = j then 2⁻¹ else 1 := by
  refine ⟨ofEntries q (fun k => if k = i then 2 else if k = j then 2⁻¹ else 1) ?_,
    fun k l h => by rw [ofEntries_x, if_neg h], fun k => by rw [ofEntries_x, if_pos rfl]⟩
  rw [List.prod_ofFn, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.prod_eq_one fun k hk => ?_]
  · simp [hij.symm]
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    rw [if_neg hk.2, if_neg hk.1]

/-- The entries of a character are its coefficients on the vector comodule. -/
theorem act_single (t : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ) (i j : Fin n) :
    (FDComod.act t.toLinearMap (OqSL.vectorComodule q n) (Pi.single j 1 : Fin n → ℂ) :
      Fin n → ℂ) i = t (OqSL.x i j) := by
  rw [FDComod.act_apply, OqSL.vectorComodule_coact, OqSL.vectorCoact_single, map_sum, map_sum]
  simp [Finset.sum_apply, Pi.single_apply]

/-- A diagonal matrix multiplies the coordinates of a vector by its entries. -/
theorem act_vector {t : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ} (ht : ∀ i j, i ≠ j → t (OqSL.x i j) = 0)
    (v : Fin n → ℂ) (i : Fin n) :
    (FDComod.act t.toLinearMap (OqSL.vectorComodule q n) v : Fin n → ℂ) i =
      t (OqSL.x i i) * v i := by
  have h : FDComod.act t.toLinearMap (OqSL.vectorComodule q n) =
      LinearMap.pi fun i => t (OqSL.x i i) • LinearMap.proj i := by
    refine (Pi.basisFun ℂ (Fin n)).ext fun j => funext fun i => ?_
    rw [Pi.basisFun_apply, act_single]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, ht i j hij]
  exact congrFun (LinearMap.congr_fun h v) i

/-- A space with the trivial coaction, on which the group acts trivially. -/
noncomputable def trivial (q : ℂˣ) (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] : FDComod ℂ (OqSL ℂ q n).1 where
  carrier := V
  coact := (TensorProduct.mk ℂ V _).flip 1
  coassoc := LinearMap.ext fun v => by simp [Algebra.TensorProduct.one_def]
  counit := LinearMap.ext fun v => by simp

/-! ### The trivial groups `SL_0` and `SL_1` -/

variable [Subsingleton (Fin n)]

/-- The generator of `O_q(SL_1)` is the unit, and `O_q(SL_0)` has no generators. -/
theorem x_one (i j : Fin n) : (OqSL.x i j : (OqSL ℂ q n).1) = 1 := by
  obtain rfl : n = 1 :=
    le_antisymm (by simpa using Fintype.card_le_one_iff_subsingleton.2 ‹Subsingleton (Fin n)›) i.pos
  have h := OqSL.qdet_x (R := ℂ) (q := q) (n := 1)
  have h' : (OqSL.x : Fin 1 → Fin 1 → (OqSL ℂ q 1).1) =
      fun i j => if i = j then OqSL.x i i else 0 := by
    funext i j
    rw [Subsingleton.elim j i, if_pos rfl]
  rw [h', qdet_diagonal q fun i => (OqSL.x i i : (OqSL ℂ q 1).1)] at h
  rw [Subsingleton.elim j i, Subsingleton.elim i 0]
  simpa using h

/-- The coaction of a comodule of a trivial group is trivial. -/
theorem coact_one (X : FDComod ℂ (OqSL ℂ q n).1) (v : X) : X.coact v = v ⊗ₜ[ℂ] 1 := by
  have h : AlgHom.id ℂ (OqSL ℂ q n).1 =
      (Algebra.ofId ℂ (OqSL ℂ q n).1).comp (Bialgebra.counitAlgHom ℂ (OqSL ℂ q n).1) :=
    OqSL.hom_ext fun i j => by simp [x_one]
  have h1 := congrArg (fun f => f.toLinearMap.lTensor X (X.coact v)) h
  simp only [AlgHom.comp_toLinearMap, LinearMap.lTensor_comp, LinearMap.comp_apply] at h1
  have h2 : (Bialgebra.counitAlgHom ℂ (OqSL ℂ q n).1).toLinearMap.lTensor X (X.coact v) =
    v ⊗ₜ[ℂ] (1 : ℂ) := X.counit_apply v
  rw [h2] at h1
  simpa using h1

/-- Every linear map between comodules of a trivial group is a map of comodules. -/
theorem exists_hom {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X →ₗ[ℂ] Y) :
    ∃ g : X ⟶ Y, FDComod.Hom.toLinearMap g = f :=
  ⟨⟨f, LinearMap.ext fun v => by simp [coact_one]⟩, rfl⟩

/-- Every vector of a comodule of a trivial group is fixed by it. -/
theorem act_one (X : FDComod ℂ (OqSL ℂ q n).1) (t : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ) (v : X) :
    FDComod.act t.toLinearMap X v = v := by
  rw [FDComod.act_apply, coact_one]
  simp

end VerlindeSL.DiagonalMatrix
