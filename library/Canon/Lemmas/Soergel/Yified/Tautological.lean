import Canon.Soergel.Yification

/-!
# The tautological operators of a twisted action

For every twisted action the operator `F l = ∑ i, hTwo l (x i) (x' (σ i)) ∂/∂y i + u l` on the
strict y-ification commutes with the differential, with both actions of the variables and with
the other tautological operators, its commutator with `y i` is `hTwo l (x i) (x' (σ i))`, and it
has bidegree `(2 l, -2)`.

## Main results

* `Soergel.TwistedAction.commute_tautological_D`, `commute_tautological`.
* `Soergel.TwistedAction.tautological_mem_extensionPiece`.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {ι : Type} {V : Type} [AddCommGroup V] [Module k V]

/-- A derivative lowers the degree in the variables `y` by one. -/
theorem coeffDeriv_mem_extensionPiece {P : ℤ → ℤ → Submodule k V} (c : ι) {a b : ℤ}
    {t : MvPolynomial ι k ⊗[k] V} (ht : t ∈ extensionPiece P a b) :
    coeffDeriv V c t ∈ extensionPiece P (a + 2) (b - 2) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    rw [coeffDeriv, coeffEnd_tmul, Derivation.coeFn_coe, MvPolynomial.pderiv_monomial, one_mul]
    rcases Nat.eq_zero_or_pos (m c) with h | h
    · simp [h]
    · rw [← mul_one ((m c : ℕ) : k), ← smul_eq_mul, ← MvPolynomial.smul_monomial, ← smul_tmul']
      refine Submodule.smul_mem _ _ (monomial_tmul_mem_extensionPiece _ ?_)
      have hm : m = m - Finsupp.single c 1 + Finsupp.single c 1 :=
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)).symm
      have hd : ((m - Finsupp.single c 1).degree : ℤ) = m.degree - 1 := by
        conv_rhs => rw [hm, map_add, Finsupp.degree_single]
        push_cast
        ring
      rwa [hd, show a + 2 + 2 * ((m.degree : ℤ) - 1) = a + 2 * m.degree by ring,
        show b - 2 - 2 * ((m.degree : ℤ) - 1) = b - 2 * m.degree by ring]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

namespace TwistedAction

open BimoduleComplex

variable {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ)

/-- An operator that commutes with both actions of the variables commutes with the coefficient
`hTwo l (x i) (x' (σ i))`. -/
theorem commute_tautologicalCoeff {f : Module.End k M.carrier}
    (hl : ∀ i, Commute f (M.xl i)) (hr : ∀ i, Commute f (M.xr i)) (l : ℕ) (i : Fin n) :
    Commute f (hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i))) :=
  commute_hTwo (hl i) (hr (σ i)) l

/-- An operator of `M` that commutes with the coefficients and with `u l` commutes with the
tautological operator. -/
theorem commute_scalarEnd_tautological {f : Module.End k M.carrier}
    (hl : ∀ i, Commute f (M.xl i)) (hr : ∀ i, Commute f (M.xr i)) {l : ℕ}
    (hu : Commute f (T.u l)) : Commute (scalarEnd (Fin n) f) (T.tautological l) :=
  (Commute.sum_right _ _ _ fun i _ => (commute_coeffEnd_scalarEnd _ f).symm.mul_right
    ((commute_tautologicalCoeff hl hr l i).map _)).add_right (hu.map _)

theorem commute_tautological_D (l : ℕ) : Commute (T.tautological l) T.yification.D := by
  classical
  have h := T.isTwistedAction
  refine commute_extensionClass_extensionDifferential id
    (fun i => (commute_tautologicalCoeff (fun j => (h.x_d j).symm) (fun j => (h.y_d j).symm)
      l i).symm)
    (fun i j => (commute_tautologicalCoeff (fun p => (h.x_ξ p j).symm) (fun p => (h.y_ξ p j).symm)
      l i).symm)
    (fun i => h.u_ξ l i) ?_
  rw [h.d_u l le_top]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem tautological_eq_sum (l : ℕ) : T.tautological l =
    (∑ i : Fin n, LinearMap.rTensor M.carrier (MvPolynomial.pderiv i).toLinearMap ∘ₗ
      LinearMap.lTensor (MvPolynomial (Fin n) k)
        (hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i)))) +
      LinearMap.lTensor (MvPolynomial (Fin n) k) (T.u l) :=
  rfl

theorem commute_xl_tautological (l : ℕ) (i : Fin n) :
    Commute (scalarEnd (Fin n) (M.xl i)) (T.tautological l) :=
  T.commute_scalarEnd_tautological (fun j => T.isTwistedAction.x_x i j)
    (fun j => T.isTwistedAction.x_y i j) (T.isTwistedAction.x_u i l)

theorem commute_xr_tautological (l : ℕ) (i : Fin n) :
    Commute (scalarEnd (Fin n) (M.xr i)) (T.tautological l) :=
  T.commute_scalarEnd_tautological (fun j => (T.isTwistedAction.x_y j i).symm)
    (fun j => T.isTwistedAction.y_y i j) (T.isTwistedAction.y_u i l)

theorem tautological_mul_coeffMulX_sub (l : ℕ) (i : Fin n) :
    T.tautological l * coeffMulX M.carrier i - coeffMulX M.carrier i * T.tautological l =
      scalarEnd (Fin n) (hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i))) := by
  classical
  have hc : ∀ f : Module.End k M.carrier,
      Commute (coeffMulX M.carrier i) (scalarEnd (Fin n) f) :=
    commute_coeffEnd_scalarEnd _
  have key : T.tautological l * coeffMulX M.carrier i =
      scalarEnd (Fin n) (hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i))) +
        coeffMulX M.carrier i * T.tautological l := by
    rw [tautological, extensionClass, add_mul, mul_add, ← add_assoc, (hc (T.u l)).eq,
      Finset.sum_mul, Finset.mul_sum]
    refine congrArg (· + _) ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase
      (f := fun j => coeffMulX M.carrier i * (coeffDeriv M.carrier (id j) * scalarEnd (Fin n)
        (hTwo l (M.xl j : Module.End k M.carrier) (M.xr (σ j))))) _ (Finset.mem_univ i),
      ← add_assoc]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj => ?_)
    · simp only [id_eq]
      rw [mul_assoc, ← (hc _).eq, ← mul_assoc, ← mul_assoc, coeffDeriv_mul_coeffMulX, if_pos rfl,
        add_mul, one_mul, add_comm]
    · simp only [id_eq]
      rw [mul_assoc, ← (hc _).eq, ← mul_assoc, ← mul_assoc, coeffDeriv_mul_coeffMulX,
        if_neg (Finset.ne_of_mem_erase hj), add_zero]
  refine LinearMap.ext fun t => ?_
  rw [LinearMap.sub_apply, key, LinearMap.add_apply]
  exact add_sub_cancel_right _ _

theorem commute_tautological (l m : ℕ) : Commute (T.tautological l) (T.tautological m) := by
  have h := T.isTwistedAction
  have hg : ∀ (p q : ℕ) (i j : Fin n),
      Commute (hTwo p (M.xl i : Module.End k M.carrier) (M.xr (σ i)))
        (hTwo q (M.xl j : Module.End k M.carrier) (M.xr (σ j))) := fun p q i j =>
    commute_tautologicalCoeff
      (fun r => (commute_tautologicalCoeff (fun s => h.x_x r s) (fun s => h.x_y r s) p i).symm)
      (fun r => (commute_tautologicalCoeff (fun s => (h.x_y s r).symm) (fun s => h.y_y r s)
        p i).symm) q j
  have hu : ∀ (p q : ℕ) (i : Fin n),
      Commute (hTwo p (M.xl i : Module.End k M.carrier) (M.xr (σ i))) (T.u q) := fun p q i =>
    (commute_tautologicalCoeff (fun r => (h.x_u r q).symm) (fun r => (h.y_u r q).symm) p i).symm
  have hc : ∀ (c : Fin n) (f : Module.End k M.carrier),
      Commute (coeffDeriv M.carrier c) (scalarEnd (Fin n) f) := fun c f =>
    commute_coeffEnd_scalarEnd _ f
  refine ((Commute.sum_left _ _ _ fun i _ => ?_).add_left ?_)
  · refine (Commute.sum_right _ _ _ fun j _ => ?_).add_right
      ((hc _ _).mul_left ((hu l m i).map _))
    exact ((commute_coeffDeriv _ _).mul_right (hc _ _)).mul_left
      ((hc _ _).symm.mul_right ((hg l m i j).map _))
  · exact (Commute.sum_right _ _ _ fun j _ =>
      (hc _ _).symm.mul_right ((hu m l j).symm.map _)).add_right ((h.u_u l m).map _)

theorem tautological_mem_extensionPiece (l : ℕ) {a b : ℤ}
    {t : MvPolynomial (Fin n) k ⊗[k] M.carrier} (ht : t ∈ extensionPiece M.piece a b) :
    T.tautological l t ∈ extensionPiece M.piece (a + 2 * l) (b - 2) := by
  rw [tautological, extensionClass, LinearMap.add_apply, LinearMap.sum_apply]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · have := coeffDeriv_mem_extensionPiece i (scalarEnd_mem_extensionPiece
      (hasBidegree_hTwo (hasBidegree_xl i) (hasBidegree_xr (σ i)) l) ht)
    rwa [show a + (2 * (l : ℤ) - 2) + 2 = a + 2 * l by ring,
      show b + 0 - 2 = b - 2 by ring] at this
  · have := scalarEnd_mem_extensionPiece (T.hasBidegree_u l) ht
    rwa [← sub_eq_add_neg] at this

end TwistedAction

end Soergel
