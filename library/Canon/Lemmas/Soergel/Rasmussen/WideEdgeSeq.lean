import Canon.Lemmas.Soergel.Rasmussen.BfunSequence
import Canon.Lemmas.Soergel.Rasmussen.TowerMap
import Canon.Lemmas.Soergel.EvalVar

/-!
# The exact sequence of a wide edge under a tower

For a list `u` of braid generators that do not touch the strand `b`, the tower of functors
`Bfun` over a wide edge `B_(a, b) ⊗ E` carries the operator `θ_b` of the wide edge term by term.
When `x_b` acts alike on both sides of `E`, its kernel and its cokernel are the tower over `E`,
through the maps induced by `E → B ⊗ E` and by the multiplication `B ⊗ E → E`. These maps
commute with the operators `θ_p` and `π_p` of all the strands, and under the multiplication the
operator `π_b` becomes `N + 1` times the `N`-th power of the multiplication by `x_b`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A linear map that commutes with the left and the right multiplication by a variable commutes
with the operator `π` of that variable. -/
theorem apply_arcOp_of_comm {Y Z : BimoduleComplex k n} {f : Y.carrier →ₗ[k] Z.carrier}
    {p : Fin n} (hl : ∀ y, f (Y.xl p y) = Z.xl p (f y)) (hr : ∀ y, f (Y.xr p y) = Z.xr p (f y))
    (N : ℕ) (y : Y.carrier) : f (Y.arcOp N p y) = Z.arcOp N p (f y) := by
  simp only [arcOp, LinearMap.sum_apply, map_sum, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_apply_of_comm hl, pow_apply_of_comm hr]

/-- A linear map that commutes with the left and the right multiplication by a variable commutes
with the operator `θ` of that variable. -/
theorem apply_theta_of_comm {Y Z : BimoduleComplex k n} {f : Y.carrier →ₗ[k] Z.carrier}
    {p : Fin n} (hl : ∀ y, f (Y.xl p y) = Z.xl p (f y)) (hr : ∀ y, f (Y.xr p y) = Z.xr p (f y))
    (y : Y.carrier) : f (Y.theta p y) = Z.theta p (f y) := by
  rw [theta_apply, theta_apply, map_sub, hl, hr]

section Tower

variable (u : List (Fin (n - 1)))

/-- The operator `θ` of a strand that no letter of the list touches acts on the tower term by
term. -/
theorem bsOn_theta_eq_bsOnMap (Y : BimoduleComplex k n) (p : Fin n)
    (hp : ∀ i ∈ u, lo n i ≠ p ∧ hi n i ≠ p) : (bsOn u Y).theta p = bsOnMap u (Y.theta p) := by
  unfold theta
  rw [bsOn_xl_eq_bsOnMap u Y p hp, bsOn_xr_eq_bsOnMap u Y p, ← bsOnMap_sub]

variable {a b : Fin n} {E : BimoduleComplex k n}

/-- The map induced on the towers by `E → B ⊗ E` commutes with the left multiplications. -/
theorem bsOnMap_bfunKer_xl (hab : a ≠ b) (p : Fin n) (v : (bsOn u E).carrier) :
    bsOnMap u (bfunKer a b E) ((bsOn u E).xl p v) =
      (bsOn u (Bfun a b E)).xl p (bsOnMap u (bfunKer a b E) v) :=
  bsOnMap_xl u (fun _ => True) (fun _ _ => Iff.rfl) (fun r _ y => bfunKer_xl hab r y) p trivial v

/-- The map induced on the towers by `E → B ⊗ E` commutes with the right multiplications. -/
theorem bsOnMap_bfunKer_xr (p : Fin n) (v : (bsOn u E).carrier) :
    bsOnMap u (bfunKer a b E) ((bsOn u E).xr p v) =
      (bsOn u (Bfun a b E)).xr p (bsOnMap u (bfunKer a b E) v) :=
  bsOnMap_xr u p (fun y => bfunKer_xr p y) v

/-- The map induced on the towers by the multiplication `B ⊗ E → E` commutes with the left
multiplications. -/
theorem bsOnMap_bfunMul_xl (hab : a ≠ b) (p : Fin n) (v : (bsOn u (Bfun a b E)).carrier) :
    bsOnMap u (bfunMul a b E) ((bsOn u (Bfun a b E)).xl p v) =
      (bsOn u E).xl p (bsOnMap u (bfunMul a b E) v) :=
  bsOnMap_xl u (fun _ => True) (fun _ _ => Iff.rfl) (fun r _ y => bfunMul_xl hab r y) p trivial v

/-- The map induced on the towers by the multiplication `B ⊗ E → E` commutes with the right
multiplications. -/
theorem bsOnMap_bfunMul_xr (p : Fin n) (v : (bsOn u (Bfun a b E)).carrier) :
    bsOnMap u (bfunMul a b E) ((bsOn u (Bfun a b E)).xr p v) =
      (bsOn u E).xr p (bsOnMap u (bfunMul a b E) v) :=
  bsOnMap_xr u p (fun y => bfunMul_xr p y) v

/-- The map induced on the towers by `E → B ⊗ E` commutes with the operators `θ`. -/
theorem bsOnMap_bfunKer_theta (hab : a ≠ b) (p : Fin n) (v : (bsOn u E).carrier) :
    bsOnMap u (bfunKer a b E) ((bsOn u E).theta p v) =
      (bsOn u (Bfun a b E)).theta p (bsOnMap u (bfunKer a b E) v) :=
  apply_theta_of_comm (bsOnMap_bfunKer_xl u hab p) (bsOnMap_bfunKer_xr u p) v

/-- The map induced on the towers by `E → B ⊗ E` commutes with the operators `π`. -/
theorem bsOnMap_bfunKer_arcOp (hab : a ≠ b) (N : ℕ) (p : Fin n) (v : (bsOn u E).carrier) :
    bsOnMap u (bfunKer a b E) ((bsOn u E).arcOp N p v) =
      (bsOn u (Bfun a b E)).arcOp N p (bsOnMap u (bfunKer a b E) v) :=
  apply_arcOp_of_comm (bsOnMap_bfunKer_xl u hab p) (bsOnMap_bfunKer_xr u p) N v

/-- The map induced on the towers by the multiplication `B ⊗ E → E` commutes with the operators
`θ`. -/
theorem bsOnMap_bfunMul_theta (hab : a ≠ b) (p : Fin n) (v : (bsOn u (Bfun a b E)).carrier) :
    bsOnMap u (bfunMul a b E) ((bsOn u (Bfun a b E)).theta p v) =
      (bsOn u E).theta p (bsOnMap u (bfunMul a b E) v) :=
  apply_theta_of_comm (bsOnMap_bfunMul_xl u hab p) (bsOnMap_bfunMul_xr u p) v

/-- The map induced on the towers by the multiplication `B ⊗ E → E` commutes with the operators
`π`. -/
theorem bsOnMap_bfunMul_arcOp (hab : a ≠ b) (N : ℕ) (p : Fin n)
    (v : (bsOn u (Bfun a b E)).carrier) :
    bsOnMap u (bfunMul a b E) ((bsOn u (Bfun a b E)).arcOp N p v) =
      (bsOn u E).arcOp N p (bsOnMap u (bfunMul a b E) v) :=
  apply_arcOp_of_comm (bsOnMap_bfunMul_xl u hab p) (bsOnMap_bfunMul_xr u p) N v

/-- Under a tower whose letters do not touch the strand `b`, the kernel of the operator `θ_b` of
a wide edge `B_(a, b) ⊗ E` is the tower over `E`, embedded by the map induced by
`E → B ⊗ E`. -/
theorem range_bsOnMap_bfunKer (hab : a ≠ b) (hE : E.xl b = E.xr b)
    (hu : ∀ i ∈ u, lo n i ≠ b ∧ hi n i ≠ b) :
    LinearMap.range (bsOnMap u (bfunKer a b E)) =
      LinearMap.ker ((bsOn u (Bfun a b E)).theta b) := by
  rw [bsOn_theta_eq_bsOnMap u _ b hu]
  exact range_bsOnMap_eq_ker u (range_bfunKer hab hE)

/-- Under a tower whose letters do not touch the strand `b`, the cokernel of the operator `θ_b`
of a wide edge `B_(a, b) ⊗ E` is the tower over `E`, through the map induced by the
multiplication `B ⊗ E → E`. -/
theorem ker_bsOnMap_bfunMul (hab : a ≠ b) (hE : E.xl b = E.xr b)
    (hu : ∀ i ∈ u, lo n i ≠ b ∧ hi n i ≠ b) :
    LinearMap.ker (bsOnMap u (bfunMul a b E)) =
      LinearMap.range ((bsOn u (Bfun a b E)).theta b) := by
  rw [bsOn_theta_eq_bsOnMap u _ b hu]
  exact (range_bsOnMap_eq_ker u (ker_bfunMul hab hE).symm).symm

/-- On a tower whose letters do not touch the strand `b`, over a complex on which the variable
`x_b` acts alike on both sides, the operator `π_b` is `N + 1` times the `N`-th power of the
multiplication by `x_b`. -/
theorem bsOn_arcOp_eq_smul_pow (hE : E.xl b = E.xr b) (hu : ∀ i ∈ u, lo n i ≠ b ∧ hi n i ≠ b)
    (N : ℕ) : (bsOn u E).arcOp N b = ((N + 1 : ℕ) : k) • (bsOn u E).xl b ^ N := by
  have h : (bsOn u E).xr b = (bsOn u E).xl b := by
    rw [bsOn_xl_eq_bsOnMap u E b hu, bsOn_xr_eq_bsOnMap u E b, hE]
  rw [arcOp, h]
  have h2 : ∀ j ∈ Finset.range (N + 1),
      (bsOn u E).xl b ^ j * (bsOn u E).xl b ^ (N - j) = (bsOn u E).xl b ^ N := by
    intro j hj
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

/-- The last hypothesis on the cokernel: under the map induced by the multiplication
`B ⊗ E → E`, the operator `π_b` of the tower over a wide edge `B_(a, b) ⊗ E` becomes `N + 1`
times the `N`-th power of the multiplication by `x_b`. -/
theorem bsOnMap_bfunMul_arcOp_self (hab : a ≠ b) (hE : E.xl b = E.xr b)
    (hu : ∀ i ∈ u, lo n i ≠ b ∧ hi n i ≠ b) (N : ℕ) (v : (bsOn u (Bfun a b E)).carrier) :
    bsOnMap u (bfunMul a b E) ((bsOn u (Bfun a b E)).arcOp N b v) =
      ((N + 1 : ℕ) : k) • ((bsOn u E).xl b ^ N) (bsOnMap u (bfunMul a b E) v) := by
  rw [bsOnMap_bfunMul_arcOp u hab N b v, bsOn_arcOp_eq_smul_pow u hE hu N]
  rfl

end Tower

end BimoduleComplex

end Soergel
