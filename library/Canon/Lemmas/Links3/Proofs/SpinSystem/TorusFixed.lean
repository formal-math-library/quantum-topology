import Canon.Lemmas.Links3.Proofs.SpinSystem.TensorTower
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Lemmas.TensorTower.SpinMatrix
import Canon.Lemmas.TensorTower.Torus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The torus-invariant part of the tensor power of the `2 × 2` matrices

The circle acts on a chain of two-level systems by `diag (1, z)` at the even sites and by
`diag (1, z⁻¹)` at the odd sites.  The proofs describe the local observables that it fixes by their
commutation with the charge, the generator of the action.  In every quasi-local algebra of the chain
these are the local observables fixed by the composites of two on-site actions, one on the even and
one on the odd sites.

## Main results

* `Published3.Links.SpinSystem.mem_torusTop_iff`
-/

open Quantum.Lattice TensorTower

namespace Published3.Links.SpinSystem

variable {T : Finset ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset ℕ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- The infinite tensor power of the proofs in a quasi-local algebra of the chain. -/
noncomputable def quasiLocalHom (hι : IsQuasiLocalAlgebra (fun _ : ℕ => 2) ι) :
    TensorTower 2 →⋆ₐ[ℂ] A :=
  (LocalObservables.lift ι fun _ _ h x => hι.apply_includeOp h x).comp (towerHom 2)

/-- The map on the algebra of a finite set of sites. -/
theorem quasiLocalHom_of (hι : IsQuasiLocalAlgebra (fun _ : ℕ => 2) ι) (x : Loc 2 T) :
    quasiLocalHom hι (of T x) = ι T (locEquiv 2 T x) := rfl

/-- The charge of a configuration: the number of even sites in the second level minus the number of
odd ones. -/
def configCharge (s : Config 2 T) : ℤ :=
  ∑ a : T, if s a = 1 then (-1) ^ (a : ℕ) else 0

/-- The unitaries `diag (1, z)` of the circle. -/
noncomputable def phase : Circle →* Matrix.unitaryGroup (Fin 2) ℂ :=
  MonoidHom.mk' (fun z =>
    ⟨Matrix.diagonal fun i => ((if i = 1 then z else 1 : Circle) : ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      rw [Pi.star_apply, ← starRingEnd_apply, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
        mul_inv_cancel, Circle.coe_one]⟩) fun z w =>
    Subtype.ext ((congrArg Matrix.diagonal (funext fun i => by
      split_ifs
      · exact Circle.coe_mul z w
      · rw [Circle.coe_one, mul_one])).trans (Matrix.diagonal_mul_diagonal _ _).symm)

/-- The phase by which the circle acts on a configuration. -/
noncomputable def configPhase (z : Circle) (T : Finset ℕ) : Loc 2 T :=
  Matrix.diagonal fun s => ((z ^ configCharge s : Circle) : ℂ)

open scoped Classical in
/-- The unitaries `diag (1, z)` at the even sites and `diag (1, z⁻¹)` at the odd sites multiply each
configuration by its phase. -/
theorem productOp_phase (z : Circle) (T : Finset ℕ) :
    productOp (d := fun _ => 2) (fun a : T =>
        (if (a : ℕ) ∈ {a | Even a} then (phase z : Matrix (Fin 2) (Fin 2) ℂ) else 1) *
          if (a : ℕ) ∈ {a | Odd a} then (phase z⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) else 1) =
      locEquiv 2 T (configPhase z T) := by
  have hz (e : T → ℤ) : ∏ a, z ^ e a = z ^ ∑ a, e a :=
    ((map_prod (zpowersHom Circle z) (fun a => .ofAdd (e a)) _).symm.trans
      (congrArg _ (ofAdd_sum _ _).symm))
  have h1 (a : T) : ((if (a : ℕ) ∈ {a | Even a} then (phase z : Matrix (Fin 2) (Fin 2) ℂ) else 1) *
      if (a : ℕ) ∈ {a | Odd a} then (phase z⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) else 1) =
        Matrix.diagonal fun i =>
          ((z ^ (if i = 1 then (-1 : ℤ) ^ (a : ℕ) else 0) : Circle) : ℂ) := by
    rcases Nat.even_or_odd (a : ℕ) with h | h
    · rw [if_pos (show (a : ℕ) ∈ {a | Even a} from h),
        if_neg (show (a : ℕ) ∉ {a | Odd a} from Nat.not_odd_iff_even.2 h), mul_one, h.neg_one_pow]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      split_ifs <;> simp
    · rw [if_neg (show (a : ℕ) ∉ {a | Even a} from Nat.not_even_iff_odd.2 h),
        if_pos (show (a : ℕ) ∈ {a | Odd a} from h), one_mul, h.neg_one_pow]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      split_ifs <;> simp
  refine opMatrix_injective (Matrix.ext fun s t => ?_)
  rw [opMatrix_locEquiv, opMatrix_productOp]
  simp only [h1]
  by_cases h : s = t
  · subst h
    rw [configPhase, Matrix.diagonal_apply_eq, configCharge, ← hz]
    exact (Finset.prod_congr rfl fun a _ => Matrix.diagonal_apply_eq _ _).trans
      (map_prod Circle.coeHom (fun a : T => z ^ if s a = 1 then (-1 : ℤ) ^ (a : ℕ) else 0) _).symm
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    rw [configPhase, Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (Matrix.diagonal_apply_ne _ ha)

section Action

variable {hι : IsQuasiLocalAlgebra (fun _ : ℕ => 2) ι} {β γ : Circle → A ≃⋆ₐ[ℂ] A}
  (hβ : hι.IsOnSiteAction phase {a | Even a} β) (hγ : hι.IsOnSiteAction phase {a | Odd a} γ)

include hβ hγ

/-- The action of the circle on an operator of a finite set of sites. -/
theorem action_quasiLocalHom_of (z : Circle) (x : Loc 2 T) :
    β z (γ z⁻¹ (quasiLocalHom hι (of T x))) =
      quasiLocalHom hι (of T (configPhase z T * x * star (configPhase z T))) := by
  rw [quasiLocalHom_of, quasiLocalHom_of, hγ, hβ]
  refine congrArg (ι T) ?_
  rw [map_mul (locEquiv 2 T), map_mul (locEquiv 2 T), map_star (locEquiv 2 T), ← productOp_phase,
    ← productOp_mul, star_mul]
  simp only [mul_assoc]
  congr!

/-- A local observable is fixed by the circle exactly when its matrix entries vanish between
configurations of different charges. -/
theorem action_quasiLocalHom_of_eq_iff (x : Loc 2 T) :
    (∀ z, β z (γ z⁻¹ (quasiLocalHom hι (of T x))) = quasiLocalHom hι (of T x)) ↔
      ∀ s t, x s t ≠ 0 → configCharge s = configCharge t := by
  have key : (∀ z, β z (γ z⁻¹ (quasiLocalHom hι (of T x))) = quasiLocalHom hι (of T x)) ↔
      ∀ (z : Circle) s t,
        ((z ^ (configCharge s - configCharge t) : Circle) : ℂ) * x s t = x s t := by
    refine forall_congr' fun z => ?_
    have h1 : β z (γ z⁻¹ (quasiLocalHom hι (of T x))) = quasiLocalHom hι (of T x) ↔
        configPhase z T * x * star (configPhase z T) = x := by
      rw [action_quasiLocalHom_of hβ hγ, quasiLocalHom_of, quasiLocalHom_of]
      exact (hι.injective T).eq_iff.trans (locEquiv 2 T).injective.eq_iff
    rw [h1, ← Matrix.ext_iff]
    refine forall_congr' fun s => forall_congr' fun t => ?_
    rw [configPhase, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, ← starRingEnd_apply,
      ← Circle.coe_inv_eq_conj, mul_right_comm, ← Circle.coe_mul, ← zpow_neg, ← zpow_add,
      ← sub_eq_add_neg]
  rw [key]
  refine ⟨fun h s t hst => ?_, fun h z s t => ?_⟩
  · by_contra hne
    have hm : ((configCharge s - configCharge t : ℤ) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.2 (sub_ne_zero.2 hne)
    have h1 := h (Circle.exp (Real.pi / (configCharge s - configCharge t : ℤ))) s t
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hm] at h1
    exact Circle.exp_pi_ne_one (Circle.ext ((mul_eq_right₀ hst).1 h1))
  · by_cases hst : x s t = 0
    · rw [hst, mul_zero]
    · rw [h s t hst, sub_self, zpow_zero, Circle.coe_one, one_mul]

end Action

/-- The charge of the first sites is a diagonal matrix. -/
theorem charge_eq_of (k : ℕ) :
    charge k = of (Finset.Ico 0 k) (Matrix.diagonal fun s => (configCharge s : ℂ)) := by
  rw [charge, Finset.range_eq_Ico, ← Finset.sum_coe_sort]
  simp only [siteUnit_diag_eq_of (Subtype.coe_prop _), ← map_smul, ← map_sum]
  congr 1
  ext s t
  rw [Matrix.sum_apply]
  by_cases h : s = t
  · subst h
    simp [configCharge]
  · simp [h]

/-- An operator of the first sites is torus-invariant exactly when its matrix entries vanish between
configurations of different charges. -/
theorem of_mem_torus_iff (k : ℕ) (x : Loc 2 (Finset.Ico 0 k)) :
    of _ x ∈ torus 0 k ↔ ∀ s t, x s t ≠ 0 → configCharge s = configCharge t := by
  rw [mem_torus, and_iff_right (show of _ x ∈ interval 2 0 k from of_mem_loc x), charge_eq_of,
    ← map_mul, ← map_mul, (of_injective _).eq_iff, ← Matrix.ext_iff]
  refine forall_congr' fun s => forall_congr' fun t => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (x s t), mul_eq_mul_right_iff,
    Int.cast_inj, or_iff_not_imp_right]

/-- **The torus-invariant part** of the infinite tensor power of the `2 × 2` matrices consists of
the elements that are fixed, in any quasi-local algebra of the chain, by the on-site actions of
`diag (1, z)` on the even sites and of `diag (1, z⁻¹)` on the odd sites. -/
theorem mem_torusTop_iff {hι : IsQuasiLocalAlgebra (fun _ : ℕ => 2) ι} {β γ : Circle → A ≃⋆ₐ[ℂ] A}
    (hβ : hι.IsOnSiteAction phase {a | Even a} β) (hγ : hι.IsOnSiteAction phase {a | Odd a} γ)
    (x : TensorTower 2) :
    x ∈ torusTop ↔ ∀ z, β z (γ z⁻¹ (quasiLocalHom hι x)) = quasiLocalHom hι x := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨x, rfl⟩ := mem_loc.1 (torus_le_interval 0 k hk)
    exact (action_quasiLocalHom_of_eq_iff hβ hγ _).2 ((of_mem_torus_iff k _).1 hk)
  · intro h
    obtain ⟨T, x, rfl⟩ := exists_of x
    obtain ⟨k, hk⟩ : ∃ k, T ⊆ Finset.Ico 0 k :=
      ⟨T.sup id + 1, fun a ha => Finset.mem_Ico.2
        ⟨Nat.zero_le a, Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)⟩⟩
    rw [← of_incl hk] at h ⊢
    exact ⟨k, (of_mem_torus_iff k _).2 ((action_quasiLocalHom_of_eq_iff hβ hγ _).1 h)⟩

end Published3.Links.SpinSystem
