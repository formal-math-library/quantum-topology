import Canon.Lemmas.Soergel.KoszulQuotient
import Canon.Lemmas.Soergel.Rasmussen.Complex

/-!
# The deformed Koszul complex and the quotient by the last variable

Let `P` be a complex of graded bimodules over the polynomial ring in `n + 1` variables and
`P.quotLast` its quotient by the image of the operator `m ↦ x m - m x` of the last variable.
The quotient map commutes with the left and right multiplications by the first `n` variables,
hence with the operators `π_i` (`quotLastMk_arcOp`), and the quotient of a balanced complex is
balanced (`IsBalanced.quotLast`): the operator `x^(N+1) m - m x^(N+1)` of the last variable is
`θ π` and so vanishes in the quotient.  The chain map `P.quotLastHom` of Koszul chains therefore
commutes with the exterior multiplication by the `π_i` (`quotLastHom_dMinus`) and with the
signed differential (`quotLastHom_vertSigned`).
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- Removing an index from a set of indices of `Fin n`, read in `Fin (n + 1)`. -/
theorem erase_castSucc_up (J : Finset (Fin n)) (i : Fin n) :
    (up J).erase i.castSucc = up (J.erase i) := by
  rw [up, up, Finset.map_erase]
  rfl

namespace BimoduleComplex

/-- The Koszul sign of an index in a set of indices of `Fin n`, read in `Fin (n + 1)`. -/
theorem koszulSign_up (J : Finset (Fin n)) (i : Fin n) :
    koszulSign (up J) i.castSucc = koszulSign J i := by
  rw [koszulSign, koszulSign, card_filter_lt_castSucc_up]

variable (P : BimoduleComplex k (n + 1)) (N : ℕ)

/-- The quotient map commutes with the left multiplication by one of the first variables. -/
theorem quotLastMk_xl (i : Fin n) (x : P.carrier) :
    P.quotLastMk (P.xl i.castSucc x) = P.quotLast.xl i (P.quotLastMk x) :=
  rfl

/-- The quotient map commutes with the right multiplication by one of the first variables. -/
theorem quotLastMk_xr (i : Fin n) (x : P.carrier) :
    P.quotLastMk (P.xr i.castSucc x) = P.quotLast.xr i (P.quotLastMk x) :=
  rfl

/-- The quotient map commutes with the powers of the left multiplication by one of the first
variables. -/
theorem quotLastMk_xl_pow (i : Fin n) (j : ℕ) (x : P.carrier) :
    P.quotLastMk ((P.xl i.castSucc ^ j) x) = (P.quotLast.xl i ^ j) (P.quotLastMk x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, quotLastMk_xl, pow_succ,
      Module.End.mul_apply]

/-- The quotient map commutes with the powers of the right multiplication by one of the first
variables. -/
theorem quotLastMk_xr_pow (i : Fin n) (j : ℕ) (x : P.carrier) :
    P.quotLastMk ((P.xr i.castSucc ^ j) x) = (P.quotLast.xr i ^ j) (P.quotLastMk x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, quotLastMk_xr, pow_succ,
      Module.End.mul_apply]

/-- The quotient map commutes with the operators `π_i` of the first variables. -/
theorem quotLastMk_arcOp (i : Fin n) (x : P.carrier) :
    P.quotLastMk (P.arcOp N i.castSucc x) = P.quotLast.arcOp N i (P.quotLastMk x) := by
  simp only [arcOp, LinearMap.sum_apply, map_sum, Module.End.mul_apply, quotLastMk_xl_pow,
    quotLastMk_xr_pow]

/-- The quotient of a balanced complex by the image of the operator of the last variable is
balanced. -/
theorem IsBalanced.quotLast {P : BimoduleComplex k (n + 1)} {N : ℕ} (h : P.IsBalanced N) :
    P.quotLast.IsBalanced N := by
  rw [IsBalanced] at h ⊢
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := P.quotLastMk_surjective y
  have h' := LinearMap.congr_fun h x
  rw [Fin.sum_univ_castSucc, LinearMap.add_apply, LinearMap.sum_apply,
    ← P.theta_comp_arcOp N (Fin.last n), LinearMap.comp_apply, LinearMap.zero_apply] at h'
  have h2 := congrArg P.quotLastMk h'
  rw [map_add, quotLastMk_theta_last, add_zero, map_sum, map_zero] at h2
  rw [LinearMap.sum_apply, LinearMap.zero_apply, ← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, quotLastMk_xl_pow, quotLastMk_xr_pow]

/-- The chain map onto the quotient by the last variable commutes with the exterior
multiplication by the operators `π_i`. -/
theorem quotLastHom_dMinus (f : Finset (Fin (n + 1)) → P.carrier) :
    P.quotLastHom.toFun (P.dMinus N f) = P.quotLast.dMinus N (P.quotLastHom.toFun f) := by
  funext J
  show P.quotLastMk (P.dMinus N f (up J)) =
    P.quotLast.dMinus N (fun J' => P.quotLastMk (f (up J'))) J
  rw [dMinus_apply, dMinus_apply, map_sum, up, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  show P.quotLastMk (koszulSign (up J) i.castSucc •
    P.arcOp N i.castSucc (f ((up J).erase i.castSucc))) = _
  rw [map_zsmul, quotLastMk_arcOp, koszulSign_up, erase_castSucc_up]

/-- The chain map onto the quotient by the last variable commutes with the signed differential
of the complex. -/
theorem quotLastHom_vertSigned (f : Finset (Fin (n + 1)) → P.carrier) :
    P.quotLastHom.toFun (P.vertSigned f) = P.quotLast.vertSigned (P.quotLastHom.toFun f) := by
  funext J
  show P.quotLastMk (P.vertSigned f (up J)) =
    P.quotLast.vertSigned (fun J' => P.quotLastMk (f (up J'))) J
  rw [vertSigned_apply, vertSigned_apply, map_zsmul, card_up, quotLastMk_d]

end BimoduleComplex

end Soergel
