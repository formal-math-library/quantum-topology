/-
Maps between polarised centred spaces.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Regular
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polarised centred spaces

A centred space has weights with an operator raising them by `2` whose powers identify opposite
weights.  Maps commuting with the operator that lower the weights vanish.  If the spaces carry
forms for which primitive vectors are anisotropic, every weight-preserving map commuting with
self-adjoint operators has a quasi-inverse of the same kind.

## Main definitions and results

* `QuantumGroup.PositivityRoute.IsCentred`, `QuantumGroup.PositivityRoute.IsPolarization`
* `QuantumGroup.PositivityRoute.IsCentred.eq_zero_of_lowering`
* `QuantumGroup.PositivityRoute.mem_weight_of_orthogonal`
* `QuantumGroup.PositivityRoute.exists_quasiInverse`
-/

open Module

namespace QuantumGroup.PositivityRoute

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- The weights `G` span, `c` raises them by `2`, and `c ^ k` identifies the weight `-k` with
the weight `k`. -/
structure IsCentred (c : Module.End ℝ V) (G : ℤ → Submodule ℝ V) : Prop where
  iSup_eq_top : ⨆ y, G y = ⊤
  map_mem : ∀ y, ∀ x ∈ G y, c x ∈ G (y + 2)
  injective_pow : ∀ k : ℕ, ∀ x ∈ G (-k), (c ^ k) x = 0 → x = 0
  surjective_pow : ∀ k : ℕ, ∀ y ∈ G k, ∃ x ∈ G (-k), (c ^ k) x = y
  bounded : ∃ N : ℕ, ∀ k : ℕ, N < k → G (-k) = ⊥

/-- A symmetric non-degenerate form for which `c` is self-adjoint, pairing opposite weights
only and anisotropic on primitive vectors. -/
structure IsPolarization (c : Module.End ℝ V) (G : ℤ → Submodule ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  symm : ∀ x y, B x y = B y x
  self_adjoint : ∀ x y, B (c x) y = B x (c y)
  orthogonal : ∀ a b, a + b ≠ 0 → ∀ x ∈ G a, ∀ y ∈ G b, B x y = 0
  nondegenerate : ∀ x, (∀ y, B x y = 0) → x = 0
  anisotropic : ∀ k : ℕ, ∀ x ∈ G (-k), (c ^ (k + 1)) x = 0 → B x ((c ^ k) x) = 0 → x = 0

variable {c : Module.End ℝ V} {c' : Module.End ℝ V'} {G : ℤ → Submodule ℝ V}
  {G' : ℤ → Submodule ℝ V'} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {B' : V' →ₗ[ℝ] V' →ₗ[ℝ] ℝ}

theorem IsCentred.pow_mem (h : IsCentred c G) {y : ℤ} {x : V} (hx : x ∈ G y) (j : ℕ) :
    (c ^ j) x ∈ G (y + 2 * j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    simpa [mul_add, add_assoc] using h.map_mem _ _ ih

/-- A `c`-stable subspace with all primitive vectors is everything. -/
theorem IsCentred.eq_top_of_primitive (h : IsCentred c G) (U : Submodule ℝ V)
    (hc : ∀ x ∈ U, c x ∈ U)
    (hprim : ∀ k : ℕ, ∀ x ∈ G (-k), (c ^ (k + 1)) x = 0 → x ∈ U) : U = ⊤ := by
  obtain ⟨N, hN⟩ := h.bounded
  have hneg : ∀ d k : ℕ, N < k + d → G (-k) ≤ U := fun d => by
    induction d with
    | zero => intro k hk; rw [hN k (by omega)]; exact bot_le
    | succ d ih =>
      intro k hk x hx
      have hmem : (c ^ (k + 1)) x ∈ G ((k + 2 : ℕ) : ℤ) := by
        convert h.pow_mem hx (k + 1) using 2
        push_cast
        ring
      obtain ⟨w, hw, hwx⟩ := h.surjective_pow (k + 2) _ hmem
      have hcw : c w ∈ G (-k) := by
        convert h.map_mem _ _ hw using 2
        push_cast
        ring
      have hp : x - c w ∈ U := hprim k _ (sub_mem hx hcw) (by
        rw [map_sub, ← Module.End.mul_apply, ← pow_succ, show k + 1 + 1 = k + 2 by omega, hwx,
          sub_self])
      simpa using add_mem hp (hc w (ih (k + 2) (by omega) hw))
  have hpow : ∀ (j : ℕ) (x : V), x ∈ U → (c ^ j) x ∈ U := fun j x hx => by
    induction j with
    | zero => simpa using hx
    | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hc _ ih
  refine eq_top_iff.2 (h.iSup_eq_top ▸ iSup_le fun y x hx => ?_)
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg y
  · obtain ⟨w, hw, rfl⟩ := h.surjective_pow k x hx
    exact hpow k w (hneg (N + 1) k (by omega) hw)
  · exact hneg (N + 1) k (by omega) hx

/-- A map commuting with `c` that lowers the weights vanishes. -/
theorem IsCentred.eq_zero_of_lowering (h : IsCentred c G) (h' : IsCentred c' G')
    (φ : V →ₗ[ℝ] V') (hφ : ∀ x, φ (c x) = c' (φ x)) {m : ℤ} (hm : 0 < m)
    (hlow : ∀ y, ∀ x ∈ G y, φ x ∈ G' (y - m)) : φ = 0 := by
  lift m to ℕ using hm.le
  have hpow : ∀ (j : ℕ) (x : V), φ ((c ^ j) x) = (c' ^ j) (φ x) := fun j x => by
    induction j with
    | zero => simp
    | succ j ih => simp only [pow_succ', Module.End.mul_apply, hφ, ih]
  rw [← LinearMap.ker_eq_top]
  refine h.eq_top_of_primitive _ (fun x hx => ?_) fun k x hx hk => ?_
  · rw [LinearMap.mem_ker] at hx ⊢
    rw [hφ, hx, map_zero]
  · refine h'.injective_pow (k + m) _ ?_ ?_
    · convert hlow _ x hx using 2
      push_cast
      ring
    · rw [show k + m = (m - 1) + (k + 1) by omega, pow_add, Module.End.mul_apply, ← hpow, hk,
        map_zero, map_zero]

variable [FiniteDimensional ℝ V]

/-- Every map into a space with a polarisation has an adjoint. -/
theorem exists_adjoint (hB : ∀ x, (∀ y, B x y = 0) → x = 0) (B' : V' →ₗ[ℝ] V' →ₗ[ℝ] ℝ)
    (φ : V →ₗ[ℝ] V') : ∃ ψ : V' →ₗ[ℝ] V, ∀ x y, B (ψ x) y = B' x (φ y) := by
  have hinj : Function.Injective B := (injective_iff_map_eq_zero B).2 fun x hx =>
    hB x fun y => by rw [hx, LinearMap.zero_apply]
  let D : V ≃ₗ[ℝ] Module.Dual ℝ V :=
    LinearEquiv.ofInjectiveOfFinrankEq B hinj Subspace.dual_finrank_eq.symm
  refine ⟨D.symm.toLinearMap ∘ₗ φ.dualMap ∘ₗ B', fun x y => ?_⟩
  change D (D.symm (φ.dualMap (B' x))) y = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

omit [FiniteDimensional ℝ V] in
/-- The weight of a vector orthogonal to all but one weight, for a non-degenerate form pairing
opposite weights only. -/
theorem mem_weight_of_orthogonal {G : ℤ → Submodule ℝ V} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hsup : ⨆ y, G y = ⊤) (hB : ∀ x, (∀ y, B x y = 0) → x = 0)
    (horth : ∀ a b, a + b ≠ 0 → ∀ x ∈ G a, ∀ y ∈ G b, B x y = 0) {a : ℤ}
    {v : V} (hv : ∀ b, a + b ≠ 0 → ∀ y ∈ G b, B v y = 0) : v ∈ G a := by
  classical
  obtain ⟨w, hw⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' G v).1
    (hsup.symm ▸ Submodule.mem_top)
  have hva : v = (w a : V) := by
    rw [← sub_eq_zero]
    refine hB _ fun y => ?_
    have hy : y ∈ ⨆ b, G b := hsup.symm ▸ Submodule.mem_top
    induction hy using Submodule.iSup_induction' with
    | zero => exact map_zero _
    | add y y' _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | mem b y hy =>
      by_cases hab : a + b = 0
      · rw [← hw, map_sub, LinearMap.sub_apply, DFinsupp.sum, map_sum, LinearMap.sum_apply,
          sub_eq_zero]
        refine Finset.sum_eq_single a (fun t _ hta => horth t b (by omega) _ (w t).2 y hy)
          fun ha => ?_
        rw [DFinsupp.notMem_support_iff.1 ha]
        simp
      · rw [map_sub, LinearMap.sub_apply, hv b hab y hy, horth a b hab _ (w a).2 y hy, sub_zero]
  exact hva ▸ (w a).2

omit [FiniteDimensional ℝ V] in
/-- A weight-preserving map commuting with `c` and killed by its adjoint vanishes. -/
theorem IsCentred.eq_zero_of_adjoint_comp (h : IsCentred c G)
    (hp' : IsPolarization c' G' B') (φ : V →ₗ[ℝ] V') (ψ : V' →ₗ[ℝ] V)
    (hψ : ∀ x y, B (ψ x) y = B' x (φ y)) (hφ : ∀ x, φ (c x) = c' (φ x))
    (hG : ∀ y, ∀ x ∈ G y, φ x ∈ G' y) (h0 : ∀ x, ψ (φ x) = 0) : φ = 0 := by
  have hpow : ∀ (j : ℕ) (x : V), φ ((c ^ j) x) = (c' ^ j) (φ x) := fun j x => by
    induction j with
    | zero => simp
    | succ j ih => simp only [pow_succ', Module.End.mul_apply, hφ, ih]
  rw [← LinearMap.ker_eq_top]
  refine h.eq_top_of_primitive _ (fun x hx => ?_) fun k x hx hk => ?_
  · rw [LinearMap.mem_ker] at hx ⊢
    rw [hφ, hx, map_zero]
  · refine hp'.anisotropic k _ (hG _ x hx) (by rw [← hpow, hk, map_zero]) ?_
    rw [← hpow, ← hψ, h0, map_zero, LinearMap.zero_apply]

/-- Weight-preserving maps commuting with self-adjoint operators have quasi-inverses. -/
theorem exists_quasiInverse [FiniteDimensional ℝ V'] (h : IsCentred c G)
    (hp : IsPolarization c G B) (hp' : IsPolarization c' G' B')
    {S : Type*} (T : S → Module.End ℝ V) (T' : S → Module.End ℝ V')
    (hT : ∀ s x y, B (T s x) y = B x (T s y)) (hT' : ∀ s x y, B' (T' s x) y = B' x (T' s y))
    (φ : V →ₗ[ℝ] V') (hφc : ∀ x, φ (c x) = c' (φ x)) (hφT : ∀ s x, φ (T s x) = T' s (φ x))
    (hG : ∀ y, ∀ x ∈ G y, φ x ∈ G' y) :
    ∃ χ : V' →ₗ[ℝ] V, (∀ x, χ (c' x) = c (χ x)) ∧ (∀ s x, χ (T' s x) = T s (χ x)) ∧
      (∀ y, ∀ x ∈ G' y, χ x ∈ G y) ∧ ∀ x, φ (χ (φ x)) = φ x := by
  obtain ⟨ψ, hψ⟩ := exists_adjoint hp.nondegenerate B' φ
  have hψadj : ∀ (u : Module.End ℝ V) (u' : Module.End ℝ V'),
      (∀ x y, B (u x) y = B x (u y)) → (∀ x y, B' (u' x) y = B' x (u' y)) →
      (∀ x, φ (u x) = u' (φ x)) → ∀ x, ψ (u' x) = u (ψ x) := fun u u' hu hu' hc x => by
    rw [← sub_eq_zero]
    refine hp.nondegenerate _ fun y => ?_
    rw [map_sub, LinearMap.sub_apply, hψ, hu', ← hc, ← hψ, hu, sub_self]
  have hψG : ∀ y, ∀ x ∈ G' y, ψ x ∈ G y := fun a x hx =>
    mem_weight_of_orthogonal h.iSup_eq_top hp.nondegenerate hp.orthogonal fun b hab y hy => by
      rw [hψ]; exact hp'.orthogonal a b hab x hx _ (hG b y hy)
  let A : Subalgebra ℝ (Module.End ℝ V) :=
    { carrier := {u | (∀ x, u (c x) = c (u x)) ∧ (∀ s x, u (T s x) = T s (u x)) ∧
        ∀ y, ∀ x ∈ G y, u x ∈ G y}
      mul_mem' := fun {u v} hu hv => ⟨fun x => by simp [hu.1, hv.1],
        fun s x => by simp [hu.2.1, hv.2.1], fun y x hx => hu.2.2 y _ (hv.2.2 y x hx)⟩
      add_mem' := fun {u v} hu hv => ⟨fun x => by simp [hu.1, hv.1],
        fun s x => by simp [hu.2.1, hv.2.1],
        fun y x hx => add_mem (hu.2.2 y x hx) (hv.2.2 y x hx)⟩
      algebraMap_mem' := fun r => ⟨fun x => by simp, fun s x => by simp,
        fun y x hx => by simpa using (G y).smul_mem r hx⟩ }
  choose σ hσ using fun u : A => exists_adjoint hp.nondegenerate B (u : Module.End ℝ V)
  have hadj : ∀ (u : A) (w w' : Module.End ℝ V), (∀ x y, B (w x) y = B x (w y)) →
      w' = w → (∀ x, (u : Module.End ℝ V) (w x) = w' ((u : Module.End ℝ V) x)) →
      ∀ x, σ u (w x) = w (σ u x) := by
    rintro u w _ hw rfl hc x
    rw [← sub_eq_zero]
    refine hp.nondegenerate _ fun y => ?_
    rw [map_sub, LinearMap.sub_apply, hσ, hw, ← hc, ← hσ, hw, sub_self]
  let star : A → A := fun u => ⟨σ u, hadj u c c hp.self_adjoint rfl u.2.1,
    fun s => hadj u (T s) _ (hT s) rfl (u.2.2.1 s), fun a x hx =>
      mem_weight_of_orthogonal h.iSup_eq_top hp.nondegenerate hp.orthogonal fun b hab y hy => by
        rw [hσ]; exact hp.orthogonal a b hab x hx _ (u.2.2.2 b y hy)⟩
  have hext : ∀ v w : Module.End ℝ V, (∀ x y, B (v x) y = B (w x) y) → v = w := fun v w hvw =>
    LinearMap.ext fun x => sub_eq_zero.1 (hp.nondegenerate _ fun y => by simp [hvw])
  have : IsSemisimpleRing A := Centred.isSemisimpleRing_of_antiInvolution (K := ℝ) star
    (fun u v => Subtype.ext (hext _ _ fun x y => by
      simp only [star, Subalgebra.coe_mul, Module.End.mul_apply, hσ]))
    (fun u => Subtype.ext (hext _ _ fun x y => by
      rw [hσ, hp.symm]
      simp only [star]
      rw [hσ, hp.symm]))
    (fun u hu => Subtype.ext (h.eq_zero_of_adjoint_comp hp u (σ u) (hσ u) u.2.1 u.2.2.2
      fun x => by
        have := LinearMap.congr_fun (congrArg Subtype.val hu) x
        simpa [star] using this))
  let w : A := ⟨ψ ∘ₗ φ, fun x => by
      simp [hφc, hψadj c c' hp.self_adjoint hp'.self_adjoint hφc],
    fun s x => by simp [hφT, hψadj (T s) (T' s) (hT s) (hT' s) (hφT s)],
    fun y x hx => hψG y _ (hG y x hx)⟩
  obtain ⟨v, hv⟩ := Centred.exists_mul_mul_eq_self w
  refine ⟨(v : Module.End ℝ V) ∘ₗ ψ, fun x => ?_, fun s x => ?_, fun y x hx =>
    v.2.2.2 y _ (hψG y x hx), ?_⟩
  · simp [hψadj c c' hp.self_adjoint hp'.self_adjoint hφc, v.2.1]
  · simp [hψadj (T s) (T' s) (hT s) (hT' s) (hφT s), v.2.2.1]
  let u : Module.End ℝ V := (v : Module.End ℝ V) * w - 1
  have hu : u = ((v * w - 1 : A) : Module.End ℝ V) := rfl
  have hψu : ∀ x, ψ (φ (u x)) = 0 := fun x => by
    have := LinearMap.congr_fun (congrArg Subtype.val hv) x
    simp only [Subalgebra.coe_mul, Module.End.mul_apply, w, LinearMap.comp_apply] at this
    simp [u, w, map_sub, this]
  obtain ⟨ψu, hψu'⟩ := exists_adjoint hp.nondegenerate B' (φ ∘ₗ u)
  have hkill : ∀ x, ψu (φ (u x)) = 0 := fun x => hp.nondegenerate _ fun y => by
    rw [hψu', LinearMap.comp_apply, ← hψ, hψu, map_zero, LinearMap.zero_apply]
  have hzero : φ ∘ₗ u = 0 := h.eq_zero_of_adjoint_comp hp' _ ψu hψu'
    (fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hu, (v * w - 1).2.1, hφc])
    (fun y x hx => hG y _ (hu ▸ (v * w - 1).2.2.2 y x hx)) hkill
  intro x
  have := LinearMap.congr_fun hzero x
  simpa [u, w, sub_eq_zero] using this

end QuantumGroup.PositivityRoute
