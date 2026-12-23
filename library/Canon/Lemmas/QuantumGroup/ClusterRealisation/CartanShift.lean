import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumGroup.ClusterRealisation.HalfTwist.Inclusion
import Canon.QuantumGroup.ClusterRealisation.RMatrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Conjugation by the Cartan factor on exponents

The form of the punctured disc pairs every exponent `x` with the images of the `K i` through the
Cartan matrix: it is `A w` for an integral weight `w`, the function `pathWeight`. Hence the shift
of exponents by the Cartan factor is additive; on an exponent `(a, b)` it adds whole `V`-paths by
the weight of `b`, with the sign changed, and whole `Λ`-paths by the weight of `a`. The weight of
a proper piece of the `V`-path of `i` is `δ_i`, that of a proper piece of the `Λ`-path of `i` is
`-δ_(θ i)`.

## Main results

* `pathWeight_pathExponent`, `pathWeight_pathVertex`: the weights.
* `cartanShift_eq`, `cartanShift_add`: the shift.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein

variable {n : ℕ}

/-- The Cartan matrix of type `A` is invertible. -/
theorem det_cartanA_ne_zero (n : ℕ) : (CartanMatrix.A n).det ≠ 0 := by
  intro h
  obtain ⟨β, hβ, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hw : (CartanDatum.typeA n).toWeight β = 0 := by
    funext j
    have := congrFun h0 j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    simp only [CartanDatum.toWeight, CartanDatum.simpleRoot, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans this
  have := CartanDatum.isFiniteType_typeA n β hβ
  simp [CartanDatum.rootNorm, CartanDatum.form, hw] at this

/-- The inverse Cartan matrix recovers a weight from its values under the Cartan matrix. -/
theorem sum_inverseCartan_mul (w : Fin n → ℤ) (i : Fin n) :
    ∑ j, inverseCartan n i j * ((∑ l, CartanMatrix.A n j l * w l : ℤ) : ℚ) = w i := by
  set B := (CartanMatrix.A n).map (Int.cast : ℤ → ℚ) with hB
  have hu : IsUnit B.det := by
    have : B.det = ((CartanMatrix.A n).det : ℚ) :=
      ((Int.castRingHom ℚ).map_det (CartanMatrix.A n)).symm
    rw [this, isUnit_iff_ne_zero]
    exact_mod_cast det_cartanA_ne_zero n
  have h := congrFun (Matrix.mulVec_mulVec (fun l => (w l : ℚ)) (inverseCartan n) B) i
  rw [inverseCartan, ← hB, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h
  rw [← h, inverseCartan, ← hB]
  simp [Matrix.mulVec, dotProduct, hB, Matrix.map_apply]

/-- The weight of a piece of a path: `δ_i` for a proper piece of the `V`-path of `i`, minus
`δ_(θ i)` for one of the `Λ`-path, zero for the empty and for the whole path. -/
def pieceWeight (s : Bool) (i : Fin n) (J : ℕ) : Fin n → ℤ :=
  if 0 < J ∧ J ≤ 2 * (i : ℕ) + 2 then (if s then -Pi.single i.rev 1 else Pi.single i 1) else 0

/-- The form of the images of the `K m` on a piece of a path. -/
theorem form_exponentK_piece (s : Bool) (i m : Fin n) {J : ℕ} (hJ : J ≤ 2 * (i : ℕ) + 3) :
    quiverForm (discMatrix n) (exponentK m) (pathExponent s i J) =
      ∑ l, CartanMatrix.A n m l * pieceWeight s i J l := by
  rcases J with _ | J
  · simp [pathExponent_zero, pieceWeight]
  rw [exponentK]
  rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hJ : J ≤ 2 * i + 2) with rfl | hlt
  · rw [form_full_full, pieceWeight, if_neg (by omega)]
    simp
  rw [pieceWeight, if_pos (by omega)]
  cases s
  · rw [form_full_piece_same false m i hlt]
    simp [Pi.single_apply]
  · have ho := form_full_piece_opposite false m i hlt
    rw [Bool.not_false] at ho
    rw [ho]
    simp [Pi.single_apply]

/-- The values of the images of the `K m` on every exponent come from an integral weight. -/
theorem exists_weight (x : DiscVertex n → ℤ) : ∃ w : Fin n → ℤ, ∀ m,
    quiverForm (discMatrix n) (exponentK m) x = ∑ l, CartanMatrix.A n m l * w l := by
  let S : AddSubgroup (DiscVertex n → ℤ) :=
    { carrier := {x | ∃ w : Fin n → ℤ, ∀ m,
        quiverForm (discMatrix n) (exponentK m) x = ∑ l, CartanMatrix.A n m l * w l}
      zero_mem' := ⟨0, fun m => by simp⟩
      add_mem' := fun ⟨w, hw⟩ ⟨w', hw'⟩ => ⟨w + w', fun m => by
        simp only [map_add, hw, hw', Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩
      neg_mem' := fun ⟨w, hw⟩ => ⟨-w, fun m => by
        simp only [map_neg, hw, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]⟩ }
  show x ∈ S
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun u _ => ?_
  obtain ⟨s, i, l, rfl⟩ := exists_eq_pathVertex u
  have h2 : (Pi.single (pathVertex s i l) (x (pathVertex s i l)) : DiscVertex n → ℤ) =
      x (pathVertex s i l) • (pathExponent s i (l + 1) - pathExponent s i l) := by
    rw [pathExponent_succ s i l.isLt, add_sub_cancel_left, ← Pi.single_smul, smul_eq_mul,
      mul_one]
  rw [h2]
  refine zsmul_mem (sub_mem ?_ ?_) _
  · exact ⟨_, fun m => form_exponentK_piece s i m l.isLt⟩
  · exact ⟨_, fun m => form_exponentK_piece s i m l.isLt.le⟩

/-- The integral weight of an exponent. -/
noncomputable def pathWeight (n : ℕ) : (DiscVertex n → ℤ) →+ (Fin n → ℤ) where
  toFun x i := ⌊∑ j, inverseCartan n i j *
    (quiverForm (discMatrix n) (exponentK j) x : ℚ)⌋
  map_zero' := by
    ext
    simp
  map_add' x y := by
    ext i
    obtain ⟨w, hw⟩ := exists_weight x
    obtain ⟨w', hw'⟩ := exists_weight y
    have hadd : ∀ m, quiverForm (discMatrix n) (exponentK m) (x + y) =
        ∑ l, CartanMatrix.A n m l * (w + w') l := fun m => by
      simp only [map_add, hw, hw', Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp only [Pi.add_apply, hadd, hw, hw', sum_inverseCartan_mul, Int.floor_intCast]

/-- An exponent with the values `A w` has the weight `w`. -/
theorem pathWeight_eq {x : DiscVertex n → ℤ} {w : Fin n → ℤ}
    (h : ∀ m, quiverForm (discMatrix n) (exponentK m) x = ∑ l, CartanMatrix.A n m l * w l) :
    pathWeight n x = w := by
  ext i
  simp only [pathWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, sum_inverseCartan_mul,
    Int.floor_intCast]

/-- The weight of a piece of a path. -/
theorem pathWeight_pathExponent (s : Bool) (i : Fin n) {J : ℕ} (hJ : J ≤ 2 * (i : ℕ) + 3) :
    pathWeight n (pathExponent s i J) = pieceWeight s i J :=
  pathWeight_eq fun m => form_exponentK_piece s i m hJ

/-- The weight of a vertex of a path: only the two ends of a path have one. -/
theorem pathWeight_pathVertex (s : Bool) (i : Fin n) (l : Fin (2 * (i : ℕ) + 3)) :
    pathWeight n (Pi.single (pathVertex s i l) 1) =
      pieceWeight s i (l + 1) - pieceWeight s i l := by
  rw [← pathWeight_pathExponent s i l.isLt, ← pathWeight_pathExponent s i l.isLt.le, ← map_sub,
    pathExponent_succ s i l.isLt, add_sub_cancel_left]

/-- The shift by the Cartan factor, by weights. -/
theorem cartanShift_eq (x : DiscVertex n ⊕ DiscVertex n → ℤ) :
    cartanShift x =
      Sum.elim (x ∘ Sum.inl - ∑ i, pathWeight n (x ∘ Sum.inr) i • exponentK i)
        (x ∘ Sum.inr + ∑ j, pathWeight n (x ∘ Sum.inl) j • exponentK' j) := by
  obtain ⟨w, hw⟩ := exists_weight (x ∘ Sum.inl)
  obtain ⟨w', hw'⟩ := exists_weight (x ∘ Sum.inr)
  have h1 : ∀ i, ⌊∑ j, inverseCartan n i j *
      (quiverForm (discMatrix n) (exponentK' j) (x ∘ Sum.inr) : ℚ)⌋ = -w' i := by
    intro i
    have h : ∀ j, quiverForm (discMatrix n) (exponentK' j) (x ∘ Sum.inr) =
        -∑ l, CartanMatrix.A n j l * w' l := fun j => by
      have := form_exponentK_add_exponentK' j (x ∘ Sum.inr)
      rw [map_add, AddMonoidHom.add_apply, hw'] at this
      omega
    simp only [h, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, sum_inverseCartan_mul]
    rw [← Int.cast_neg, Int.floor_intCast]
  have hsymm : ∀ i j, inverseCartan n i j = inverseCartan n j i := fun i j => by
    have : (inverseCartan n).transpose = inverseCartan n := by
      rw [inverseCartan, Matrix.transpose_nonsing_inv]
      congr 1
      ext a b
      simp [Matrix.map_apply, cartanA_comm a b]
    rw [← this, Matrix.transpose_apply, this]
  have h2 : ∀ j, ⌊∑ i, inverseCartan n i j *
      (quiverForm (discMatrix n) (exponentK i) (x ∘ Sum.inl) : ℚ)⌋ = w j := by
    intro j
    simp only [hsymm _ j, hw, sum_inverseCartan_mul, Int.floor_intCast]
  simp only [cartanShift, h1, h2, pathWeight_eq hw, pathWeight_eq hw', neg_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg]

/-- The shift by the Cartan factor is additive. -/
theorem cartanShift_add (x y : DiscVertex n ⊕ DiscVertex n → ℤ) :
    cartanShift (x + y) = cartanShift x + cartanShift y := by
  rw [cartanShift_eq, cartanShift_eq, cartanShift_eq, Pi.add_comp, Pi.add_comp, map_add, map_add]
  ext (u | u) <;>
    simp [add_smul, Finset.sum_add_distrib] <;> ring

/-- The shift by the Cartan factor of an integral combination. -/
theorem cartanShift_sum_zsmul {J : Type*} [Fintype J] (c : J → ℤ)
    (f : J → DiscVertex n ⊕ DiscVertex n → ℤ) :
    cartanShift (∑ a, c a • f a) = ∑ a, c a • cartanShift (f a) := by
  show AddMonoidHom.mk' cartanShift cartanShift_add (∑ a, c a • f a) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_zsmul _ _ _

/-- The flip of the shift by the Cartan factor, by weights. -/
theorem swapExponent_cartanShift (x : DiscVertex n ⊕ DiscVertex n → ℤ) :
    swapExponent n (cartanShift x) =
      Sum.elim (x ∘ Sum.inr + ∑ j, pathWeight n (x ∘ Sum.inl) j • exponentK' j)
        (x ∘ Sum.inl - ∑ i, pathWeight n (x ∘ Sum.inr) i • exponentK i) := by
  rw [cartanShift_eq]
  ext (u | u) <;> rfl

/-- The monomial part of the half twist: the flipped shift of every exponent of the `Z_n`-quiver
follows from that of the vertices. -/
theorem swapExponent_cartanShift_pullback (v : TwiceVertex n → TwiceVertex n → ℤ)
    (h : ∀ a, swapExponent n (cartanShift (exponentPullback n (Pi.single a 1))) =
      exponentPullback n (v a)) (x : TwiceVertex n → ℤ) :
    swapExponent n (cartanShift (exponentPullback n x)) =
      exponentPullback n (∑ a, x a • v a) := by
  have hx : x = ∑ a, x a • Pi.single a 1 := by
    ext u
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, map_sum]
  simp only [map_zsmul]
  rw [cartanShift_sum_zsmul, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_zsmul, h]

end QuantumGroup.ClusterRealisation
