/-
The bracket induced on the cotangent space of the l-centre at the identity.
-/
import Canon.Lemmas.QuantumGroup.DCK.AugBracket
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The cotangent bracket of `Z₀` at the identity

The bracket of `Z₀` vanishes at the identity, so the cotangent space there is a Lie algebra.
The vectors of the torus coordinates act diagonally on it, with the roots as eigenvalues.

## Main definitions

* `Uq.linBracket`: the bracket on the cotangent space.
* `Uq.torusVector`: the class of `K_(lν) - 1`.
* `Uq.rootVec`: the class of the coordinate of a signed root.
* `Uq.torusEigenvalue`: the eigenvalue of `K_(lν)` in degree `δ`.

## Main results

* `Uq.lin_lCenterBracket`: `lin {f, g}` is the bracket of `lin f` and `lin g`.
* `Uq.linBracket_jacobi`: the Jacobi identity.
* `Uq.eq_zero_of_weight`: there are no vectors in degrees that are neither zero nor a root.
* `Uq.linBracket_weight`: degrees add.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} {k : Type v} [Field k] {C : CartanDatum I} {w : List I}

variable (k w) in
/-- The class of `K_(lν) - 1` in the cotangent space. -/
def torusVector (ν : I →₀ ℤ) : (Fin w.length → k) × (I → k) × (Fin w.length → k) :=
  (0, fun i => (ν i : k), 0)

variable (k C) in
/-- The eigenvalue of `K_(lν)` in degree `δ`. -/
def torusEigenvalue (ζ : kˣ) (l : ℕ) (δ ν : I →₀ ℤ) : k :=
  -(((l : ℤ) * l * C.latticeForm δ ν : ℤ) : k) * ((ζ⁻¹ : kˣ) : k)

theorem torusEigenvalue_add (ζ : kˣ) (l : ℕ) (δ δ' ν : I →₀ ℤ) :
    torusEigenvalue k C ζ l (δ + δ') ν =
      torusEigenvalue k C ζ l δ ν + torusEigenvalue k C ζ l δ' ν := by
  simp only [torusEigenvalue, map_add, AddMonoidHom.add_apply, mul_add, Int.cast_add, neg_add,
    add_mul]

/-- The roots are nonnegative or nonpositive, and so are their images under words. -/
theorem wordProd_rootCoordinateWeight_nonneg_or_nonpos
    (p : Fin w.length ⊕ Fin w.length) (x : List I) :
    0 ≤ C.wordProd x (rootCoordinateWeight C w p) ∨
      C.wordProd x (rootCoordinateWeight C w p) ≤ 0 := by
  have h : ∀ r, 0 ≤ C.wordProd x (C.wordRoot w r) ∨ C.wordProd x (C.wordRoot w r) ≤ 0 := fun r => by
    rw [CartanDatum.wordRoot, ← AddMonoidHom.comp_apply, ← C.wordProd_append]
    exact C.wordProd_single_nonneg_or_nonpos _ _
  rcases p with r | r
  · exact h r
  · rw [rootCoordinateWeight, map_neg, neg_nonneg, neg_nonpos]
    exact (h r).symm

variable [Fintype I] [DecidableEq I]

variable (k w) in
/-- The class of the coordinate of a signed root in the cotangent space. -/
def rootVec (p : Fin w.length ⊕ Fin w.length) :
    (Fin w.length → k) × (I → k) × (Fin w.length → k) :=
  lin k (Fin w.length) I (Fin w.length) (rootCoordinate k w p)

omit [Fintype I] [DecidableEq I] in
theorem lin_single_torus (ν : I →₀ ℤ) :
    lin k (Fin w.length) I (Fin w.length) (single (0, ν, 0) 1) = torusVector k w ν := by
  rw [lin_single, one_smul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext r <;>
    simp [linCoordinates, torusVector, eq_comm (a := (0 : Fin w.length → ℕ))]

omit [Fintype I] [DecidableEq I] in
theorem rootVec_inl (r : Fin w.length) :
    rootVec k w (.inl r) = ((0 : Fin w.length → k), (0 : I → k), Pi.single r 1) := by
  rw [rootVec, rootCoordinate, lin_single, one_smul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext s <;>
    simp [linCoordinates, Pi.single_apply, single_one_eq_single_one_iff,
      eq_comm (a := (0 : Fin w.length → ℕ)), eq_comm (a := r)]

omit [Fintype I] [DecidableEq I] in
theorem rootVec_inr (r : Fin w.length) :
    rootVec k w (.inr r) = (Pi.single r 1, (0 : I → k), (0 : Fin w.length → k)) := by
  rw [rootVec, rootCoordinate, lin_single, one_smul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext s <;>
    simp [linCoordinates, Pi.single_apply, single_one_eq_single_one_iff,
      eq_comm (a := (0 : Fin w.length → ℕ)), eq_comm (a := r)]

/-- The coordinates of a vector in the basis of root vectors and torus vectors. -/
theorem eq_sum_rootVec (u : (Fin w.length → k) × (I → k) × (Fin w.length → k)) :
    u = ∑ r, u.1 r • rootVec k w (.inr r) + ∑ i, u.2.1 i • torusVector k w (Finsupp.single i 1) +
      ∑ r, u.2.2 r • rootVec k w (.inl r) := by
  simp only [rootVec_inl, rootVec_inr, torusVector]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext s <;>
    simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Finsupp.single_apply]

variable [CharZero k] {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)

/-- **The bracket on the cotangent space at the identity.** -/
def linBracket : (Fin w.length → k) × (I → k) × (Fin w.length → k) →ₗ[k]
    (Fin w.length → k) × (I → k) × (Fin w.length → k) →ₗ[k]
      (Fin w.length → k) × (I → k) × (Fin w.length → k) :=
  ((lCenterBracket hC hl hodd hd hζ hw).bracket.compl₁₂ (LaurentCotangent.lift k (Fin w.length) I (Fin w.length))
    (LaurentCotangent.lift k (Fin w.length) I (Fin w.length))).compr₂ (lin k (Fin w.length) I (Fin w.length))

include hC hl hodd hd hζ hw

/-- **`lin` carries the bracket of `Z₀` to that of the cotangent space.** -/
theorem lin_lCenterBracket (f g :
      AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    lin k (Fin w.length) I (Fin w.length) ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) =
      linBracket hC hl hodd hd hζ hw (lin k (Fin w.length) I (Fin w.length) f)
        (lin k (Fin w.length) I (Fin w.length) g) :=
  lin_bracket _ (aug_lCenterBracket hC hl hodd hd hζ hw) f g

theorem linBracket_self (u : (Fin w.length → k) × (I → k) × (Fin w.length → k)) :
    linBracket hC hl hodd hd hζ hw u u = 0 := by
  rw [linBracket, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, PoissonAlgebra.bracket_self,
    map_zero]

theorem linBracket_swap (u u' : (Fin w.length → k) × (I → k) × (Fin w.length → k)) :
    linBracket hC hl hodd hd hζ hw u' u = -linBracket hC hl hodd hd hζ hw u u' := by
  rw [linBracket, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, bracket_swap, map_neg]
  rfl

/-- **The Jacobi identity.** -/
theorem linBracket_jacobi (u u' u'' : (Fin w.length → k) × (I → k) × (Fin w.length → k)) :
    linBracket hC hl hodd hd hζ hw u (linBracket hC hl hodd hd hζ hw u' u'') =
      linBracket hC hl hodd hd hζ hw (linBracket hC hl hodd hd hζ hw u u') u'' +
        linBracket hC hl hodd hd hζ hw u' (linBracket hC hl hodd hd hζ hw u u'') := by
  obtain ⟨f, rfl⟩ : ∃ f, lin k (Fin w.length) I (Fin w.length) f = u := ⟨_, lin_lift u⟩
  obtain ⟨g, rfl⟩ : ∃ g, lin k (Fin w.length) I (Fin w.length) g = u' := ⟨_, lin_lift u'⟩
  obtain ⟨h, rfl⟩ : ∃ h, lin k (Fin w.length) I (Fin w.length) h = u'' := ⟨_, lin_lift u''⟩
  simp only [← lin_lCenterBracket]
  rw [← map_add, PoissonAlgebra.jacobi]

/-- **Root vectors are eigenvectors of the torus vectors.** -/
theorem linBracket_rootVec_torusVector (p : Fin w.length ⊕ Fin w.length) (ν : I →₀ ℤ) :
    linBracket hC hl hodd hd hζ hw (rootVec k w p) (torusVector k w ν) =
      torusEigenvalue k C ζ l (rootCoordinateWeight C w p) ν • rootVec k w p := by
  rw [rootVec, ← lin_single_torus, ← lin_lCenterBracket, bracket_rootCoordinate_torus,
    map_smul, lin_mul, aug_rootCoordinate, zero_smul, zero_add, aug_single, if_pos ⟨rfl, rfl⟩,
    one_smul]
  rfl

/-- The torus vectors commute. -/
theorem linBracket_torusVector_torusVector (μ ν : I →₀ ℤ) :
    linBracket hC hl hodd hd hζ hw (torusVector k w μ) (torusVector k w ν) = 0 := by
  rw [← lin_single_torus, ← lin_single_torus, ← lin_lCenterBracket, bracket_torus_torus, map_zero]

/-- **The vectors of `x_r` and `y_r` bracket to a nonzero multiple of that of `K_(lβ)`.** -/
theorem exists_linBracket_rootVec_neg (r : Fin w.length) :
    ∃ c : k, c ≠ 0 ∧
      linBracket hC hl hodd hd hζ hw (rootVec k w (.inl r)) (rootVec k w (.inr r)) =
        c • torusVector k w (C.wordRoot w r) := by
  obtain ⟨c, hc, e⟩ := exists_bracket_pos_neg hC hl hodd hd hζ hw r
  refine ⟨c * 2, mul_ne_zero hc two_ne_zero, ?_⟩
  rw [rootVec, rootVec, ← lin_lCenterBracket, e, map_smul, map_sub, lin_single_torus,
    lin_single_torus, mul_smul]
  refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext s <;> simp [torusVector, two_mul]

/-- The brackets with a torus vector act coordinatewise. -/
theorem linBracket_torusVector (u : (Fin w.length → k) × (I → k) × (Fin w.length → k))
    (ν : I →₀ ℤ) :
    linBracket hC hl hodd hd hζ hw u (torusVector k w ν) =
      (fun r => torusEigenvalue k C ζ l (rootCoordinateWeight C w (.inr r)) ν * u.1 r, 0,
        fun r => torusEigenvalue k C ζ l (rootCoordinateWeight C w (.inl r)) ν * u.2.2 r) := by
  conv_lhs => rw [eq_sum_rootVec u]
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, linBracket_rootVec_torusVector,
    linBracket_torusVector_torusVector, smul_zero, Finset.sum_const_zero, add_zero, smul_smul]
  simp only [rootVec_inl, rootVec_inr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext s <;>
    simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_comm]

/-- Degrees add under the bracket. -/
theorem linBracket_weight {δ δ' : I →₀ ℤ}
    {u u' : (Fin w.length → k) × (I → k) × (Fin w.length → k)}
    (hu : ∀ ν, linBracket hC hl hodd hd hζ hw u (torusVector k w ν) =
      torusEigenvalue k C ζ l δ ν • u)
    (hu' : ∀ ν, linBracket hC hl hodd hd hζ hw u' (torusVector k w ν) =
      torusEigenvalue k C ζ l δ' ν • u') (ν : I →₀ ℤ) :
    linBracket hC hl hodd hd hζ hw (linBracket hC hl hodd hd hζ hw u u') (torusVector k w ν) =
      torusEigenvalue k C ζ l (δ + δ') ν • linBracket hC hl hodd hd hζ hw u u' := by
  have h := linBracket_jacobi hC hl hodd hd hζ hw u u' (torusVector k w ν)
  rw [hu', map_smul, hu, map_smul, linBracket_swap hC hl hodd hd hζ hw u u', smul_neg,
    ← sub_eq_add_neg, eq_sub_iff_add_eq, ← add_smul] at h
  rw [← h, torusEigenvalue_add, add_comm]

/-- **A vector in a degree that is neither zero nor a root is zero.** -/
theorem eq_zero_of_weight {δ : I →₀ ℤ}
    {u : (Fin w.length → k) × (I → k) × (Fin w.length → k)}
    (hu : ∀ ν, linBracket hC hl hodd hd hζ hw u (torusVector k w ν) =
      torusEigenvalue k C ζ l δ ν • u)
    (hδ : δ ≠ 0) (hroot : ∀ p, rootCoordinateWeight C w p ≠ δ) : u = 0 := by
  have hne : ∀ δ' : I →₀ ℤ, δ' ≠ 0 → ∃ ν, torusEigenvalue k C ζ l δ' ν ≠ 0 := fun δ' h' => by
    obtain ⟨ν, hν⟩ := exists_latticeForm_ne_zero C hw h'
    refine ⟨ν, mul_ne_zero (neg_ne_zero.2 (Int.cast_ne_zero.2 (mul_ne_zero ?_ hν))) (Units.ne_zero _)⟩
    positivity
  have hsub : ∀ p ν, torusEigenvalue k C ζ l (rootCoordinateWeight C w p - δ) ν =
      torusEigenvalue k C ζ l (rootCoordinateWeight C w p) ν - torusEigenvalue k C ζ l δ ν :=
    fun p ν => by
      rw [eq_sub_iff_add_eq, ← torusEigenvalue_add, sub_add_cancel]
  simp only [linBracket_torusVector, Prod.ext_iff, funext_iff] at hu
  refine Prod.ext (funext fun r => ?_) (Prod.ext (funext fun i => ?_) (funext fun r => ?_))
  · obtain ⟨ν, hν⟩ := hne _ (sub_ne_zero.2 (hroot (.inr r)))
    refine (mul_eq_zero.1 (?_ : (_ - _) * u.1 r = 0)).resolve_left (hsub _ ν ▸ hν)
    rw [sub_mul, (hu ν).1 r, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, sub_self]
  · obtain ⟨ν, hν⟩ := hne _ hδ
    refine (mul_eq_zero.1 (?_ : _ * u.2.1 i = 0)).resolve_left hν
    have h := (hu ν).2.1 i
    rw [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  · obtain ⟨ν, hν⟩ := hne _ (sub_ne_zero.2 (hroot (.inl r)))
    refine (mul_eq_zero.1 (?_ : (_ - _) * u.2.2 r = 0)).resolve_left (hsub _ ν ▸ hν)
    rw [sub_mul, (hu ν).2.2 r, Prod.smul_snd, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, sub_self]

end Uq

end QuantumGroup
