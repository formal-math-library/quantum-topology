/-
Finite-dimensional representations of sl(2): the Cartan element is diagonalisable.
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Cartan element of an `sl(2)` triple is diagonalisable

For operators `e`, `f`, `h` on a finite-dimensional complex vector space with `[h, e] = 2e`,
`[h, f] = -2f`, `[e, f] = h`, a vector killed by `e` is killed by some `∏_{k < N} (h - k)`, and
`h` is annihilated by a product of distinct factors `X - m` with `m` integral.
-/

noncomputable section

open Module Polynomial

namespace QuantumGroup.GTL

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The relations of an `sl(2)` triple of operators. -/
structure IsTriple (e f h : Module.End ℂ V) : Prop where
  /-- `[h, e] = 2e`. -/
  he : ∀ v, h (e v) = e (h v) + (2 : ℂ) • e v
  /-- `[h, f] = -2f`. -/
  hf : ∀ v, h (f v) = f (h v) - (2 : ℂ) • f v
  /-- `[e, f] = h`. -/
  ef : ∀ v, e (f v) = f (e v) + h v

namespace IsTriple

variable {e f h : Module.End ℂ V}

/-- The opposite triple. -/
protected theorem swap (t : IsTriple e f h) : IsTriple f e (-h) where
  he v := by simp [t.hf v]; abel
  hf v := by simp [t.he v]; abel
  ef v := by simp [t.ef v]

/-- A lowering operator lowers the generalised eigenvalue by two. -/
theorem f_mem_maxGen (t : IsTriple e f h) {μ : ℂ} {v : V}
    (hv : v ∈ h.maxGenEigenspace μ) : f v ∈ h.maxGenEigenspace (μ - 2) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have key : ∀ (k : ℕ) (w : V),
      ((h - (μ - 2) • 1) ^ k) (f w) = f (((h - μ • 1) ^ k) w) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro w
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
      congr 1
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, t.hf, map_sub,
        map_smul]
      module
  rw [key, hk, map_zero]

/-- A raising operator raises the generalised eigenvalue by two. -/
theorem e_mem_maxGen (t : IsTriple e f h) {μ : ℂ} {v : V}
    (hv : v ∈ h.maxGenEigenspace μ) : e v ∈ h.maxGenEigenspace (μ + 2) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have key : ∀ (k : ℕ) (w : V),
      ((h - (μ + 2) • 1) ^ k) (e w) = e (((h - μ • 1) ^ k) w) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro w
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
      congr 1
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, t.he, map_sub,
        map_smul]
      module
  rw [key, hk, map_zero]

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- A nonzero generalised eigenvector has the eigenvalue among the eigenvalues. -/
theorem hasEigenvalue_of_maxGen {μ : ℂ} {v : V} (hv : v ∈ h.maxGenEigenspace μ) (h0 : v ≠ 0) :
    h.HasEigenvalue μ :=
  (Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (k := (⊤ : ℕ∞)) (by simp)).1 fun hb =>
    h0 (by simpa using (hb ▸ hv : v ∈ (⊥ : Submodule ℂ V)))

/-- Generalised eigenvectors at a moving eigenvalue are eventually zero. -/
theorem eventually_zero {μ : ℕ → ℂ} (hμ : Function.Injective μ) :
    ∃ N, ∀ k, N ≤ k → ∀ v ∈ h.maxGenEigenspace (μ k), v = 0 := by
  obtain ⟨N, hN⟩ := ((h.finite_hasEigenvalue).preimage hμ.injOn).bddAbove
  refine ⟨N + 1, fun k hk v hv => by_contra fun h0 => ?_⟩
  exact absurd (hN (hasEigenvalue_of_maxGen hv h0)) (by omega)

/-- `f` is nilpotent on each vector. -/
theorem exists_pow_f_eq_zero (t : IsTriple e f h) {μ : ℂ} {v : V}
    (hv : v ∈ h.maxGenEigenspace μ) : ∃ N, (f ^ N) v = 0 := by
  obtain ⟨N, hN⟩ := eventually_zero (h := h) (μ := fun k : ℕ => μ - 2 * k) fun a b hab => by
    simpa using hab
  refine ⟨N, hN N le_rfl _ ?_⟩
  clear hN
  induction N with
  | zero => simpa using hv
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert t.f_mem_maxGen ih using 2
    push_cast
    ring

omit [FiniteDimensional ℂ V] in
/-- Powers of `f` shift `h`. -/
theorem h_pow_f (t : IsTriple e f h) (n : ℕ) (v : V) :
    h ((f ^ n) v) = (f ^ n) (h v) - (2 * n : ℂ) • (f ^ n) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, t.hf, ih, map_sub, map_smul, Module.End.mul_apply]
    push_cast
    module

omit [FiniteDimensional ℂ V] in
/-- `e f^(n+1) = (n + 1) f^n (h - n)` on vectors killed by `e`. -/
theorem e_pow_f (t : IsTriple e f h) {w : V} (hw : e w = 0) (n : ℕ) :
    e ((f ^ (n + 1)) w) = ((n : ℂ) + 1) • (f ^ n) (h w - (n : ℂ) • w) := by
  induction n with
  | zero => simp [t.ef, hw]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, t.ef, ih, map_smul, t.h_pow_f]
    simp only [map_sub, map_smul, pow_succ', Module.End.mul_apply]
    push_cast
    module

omit [FiniteDimensional ℂ V] in
/-- `e^N f^N` is a multiple of `∏_{k < N} (h - k)` on vectors killed by `e`. -/
theorem e_pow_f_pow (t : IsTriple e f h) (N : ℕ) {w : V} (hw : e w = 0) :
    (e ^ N) ((f ^ N) w) =
      (N.factorial : ℂ) • aeval h (∏ k ∈ Finset.range N, (X - C (k : ℂ))) w := by
  induction N generalizing w with
  | zero => simp
  | succ N ih =>
    have hker : e (h w - (N : ℂ) • w) = 0 := by
      have := t.he w
      simp only [hw, map_zero, smul_zero, add_zero] at this
      rw [map_sub, map_smul, hw, ← this, smul_zero, sub_zero]
    rw [pow_succ, Module.End.mul_apply, t.e_pow_f hw, map_smul, ih hker, Finset.prod_range_succ,
      map_mul, Module.End.mul_apply, Nat.factorial_succ, smul_smul]
    simp [mul_comm, ← Nat.cast_smul_eq_nsmul ℂ]

/-- A vector killed by `e` in a generalised eigenspace is an eigenvector, and its eigenvalue is a
natural number if it is not zero. -/
theorem eigen_of_ker (t : IsTriple e f h) {μ : ℂ} {w : V}
    (hv : w ∈ h.maxGenEigenspace μ) (hw : e w = 0) :
    h w = μ • w ∧ (w ≠ 0 → ∃ n : ℕ, μ = n) := by
  obtain ⟨N, hN⟩ := t.exists_pow_f_eq_zero hv
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
  have h1 : aeval h (∏ j ∈ Finset.range N, (X - C (j : ℂ))) w = 0 := by
    have := t.e_pow_f_pow N hw
    rw [hN, map_zero, eq_comm, smul_eq_zero] at this
    exact this.resolve_left (Nat.cast_ne_zero.2 N.factorial_ne_zero)
  have h2 : aeval h ((X - C μ) ^ k) w = 0 := by
    simpa [Module.End.one_eq_id, Algebra.algebraMap_eq_smul_one] using hk
  have key : ∀ Q : ℂ[X], IsCoprime ((X - C μ) ^ k) Q → aeval h Q w = 0 → w = 0 := by
    rintro Q ⟨a, b, hab⟩ hQ
    have := congrArg (fun q => aeval h q w) hab
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.one_apply] at this
    simpa only [h2, hQ, map_zero, add_zero] using this.symm
  by_cases hmem : ∃ n : ℕ, n < N ∧ μ = n
  · obtain ⟨n, hn, rfl⟩ := hmem
    refine ⟨?_, fun _ => ⟨n, rfl⟩⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hn)] at h1
    have hco : IsCoprime ((X - C (n : ℂ)) ^ k)
        (∏ j ∈ (Finset.range N).erase n, (X - C (j : ℂ))) :=
      IsCoprime.prod_right fun j hj => (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2
        (Nat.cast_injective.ne (Finset.ne_of_mem_erase hj).symm)).isUnit).pow_left
    obtain ⟨a, b, hab⟩ := hco
    have := congrArg (fun q => aeval h ((X - C (n : ℂ)) * q) w) hab
    simp only [mul_add, mul_one, map_add, LinearMap.add_apply] at this
    rw [← mul_assoc, mul_comm (X - C _) a, mul_assoc, map_mul, Module.End.mul_apply,
      mul_comm (X - C _) ((X - C _) ^ k), map_mul, Module.End.mul_apply, mul_left_comm, map_mul,
      Module.End.mul_apply, h1] at this
    simp only [map_zero, add_zero] at this
    have h3 : aeval h ((X - C (n : ℂ)) ^ k) (aeval h (X - C (n : ℂ)) w) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, h2,
        map_zero]
    rw [h3, map_zero] at this
    simpa [sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℂ] using this.symm
  · have : w = 0 := key _ (IsCoprime.prod_right fun j hj =>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun he =>
        hmem ⟨j, Finset.mem_range.1 hj, he⟩).isUnit).pow_left) h1
    simp [this]

/-- The eigenvalues of `h` are integers. -/
theorem exists_int (t : IsTriple e f h) {μ : ℂ} {v : V} (hv : v ∈ h.maxGenEigenspace μ)
    (h0 : v ≠ 0) : ∃ n : ℤ, μ = n := by
  obtain ⟨N, hN⟩ := eventually_zero (h := h) (μ := fun k : ℕ => μ + 2 * k) fun a b hab => by
    simpa using hab
  have hmem : ∀ k : ℕ, (e ^ k) v ∈ h.maxGenEigenspace (μ + 2 * k) := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      convert t.e_mem_maxGen ih using 2
      push_cast
      ring
  classical
  have hex : ∃ k, (e ^ k) v = 0 := ⟨N, hN N le_rfl _ (hmem N)⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h' => by
    have := Nat.find_spec hex
    rw [h'] at this
    exact h0 (by simpa using this)
  have hne : (e ^ k) v ≠ 0 := Nat.find_min hex (by omega)
  obtain ⟨n, hn⟩ := (t.eigen_of_ker (hmem k) (by
    have := Nat.find_spec hex
    rwa [hk, pow_succ', Module.End.mul_apply] at this)).2 hne
  exact ⟨(n : ℤ) - 2 * k, by push_cast; linear_combination hn⟩

/-- On eigenvectors of positive weight `e f` is injective. -/
theorem injective_ef (t : IsTriple e f h) {ν : ℕ} (hν : 0 < ν) {x : V}
    (hx : h x = (ν : ℂ) • x) (h0 : e (f x) = 0) : x = 0 := by
  obtain ⟨N, hN⟩ := eventually_zero (h := h) (μ := fun k : ℕ => (ν : ℂ) + 2 * k) fun a b hab => by
    simpa using hab
  have key : ∀ n k, N ≤ n + k → ∀ (y : V) (c : ℕ), 0 < c → h y = ((ν : ℂ) + 2 * k) • y →
      f (e y) = -(c : ℂ) • y → y = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk y c _ hy _
      exact hN k (by omega) y (Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.2 hy))
    | succ n ih =>
      intro k hk y c hc hy hfe
      have hey : h (e y) = ((ν : ℂ) + 2 * (k + 1 : ℕ)) • e y := by
        rw [t.he, hy, map_smul]
        push_cast
        module
      have hfe' : f (e (e y)) = -((c + (ν + 2 * (k + 1)) : ℕ) : ℂ) • e y := by
        have := t.ef (e y)
        rw [hfe, map_smul, hey] at this
        rw [eq_sub_of_add_eq this.symm]
        push_cast
        module
      have h1 : e y = 0 := ih (k + 1) (by omega) (e y) _ (by omega) hey hfe'
      rw [h1, map_zero, eq_comm, neg_smul, neg_eq_zero, smul_eq_zero] at hfe
      exact hfe.resolve_left (Nat.cast_ne_zero.2 hc.ne')
  refine key N 0 le_rfl x ν hν (by simpa using hx) ?_
  have := t.ef x
  rw [h0, hx] at this
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left this.symm

/-- Generalised eigenvectors at integers `≥ -1` are eigenvectors. -/
theorem eigen_of_nonneg (t : IsTriple e f h) {m : ℤ} (hm : -1 ≤ m) {v : V}
    (hv : v ∈ h.maxGenEigenspace (m : ℂ)) : h v = (m : ℂ) • v := by
  obtain ⟨N, hN⟩ := eventually_zero (h := h) (μ := fun k : ℕ => (m : ℂ) + 2 * k) fun a b hab => by
    simpa using hab
  suffices ∀ n k : ℕ, N ≤ n + k → ∀ w ∈ h.maxGenEigenspace ((m : ℂ) + 2 * k),
      h w = ((m : ℂ) + 2 * k) • w by simpa using this N 0 le_rfl v (by simpa using hv)
  intro n
  induction n with
  | zero =>
    intro k hk w hw
    simp [hN k (by omega) w hw]
  | succ n ih =>
    intro k hk w hw
    obtain ⟨ν, hν, hνeq⟩ : ∃ ν : ℕ, 0 < ν ∧ (m : ℂ) + 2 * (k + 1 : ℕ) = ν :=
      ⟨(m + 2 * (k + 1)).toNat, by omega, by
        rw [← Int.cast_natCast (R := ℂ) (Int.toNat _), Int.toNat_of_nonneg (by omega)]
        push_cast
        ring⟩
    have hew : h (e w) = (ν : ℂ) • e w := by
      rw [← hνeq]
      refine ih (k + 1) (by omega) _ ?_
      convert t.e_mem_maxGen hw using 2
      push_cast
      ring
    set W := h.eigenspace (ν : ℂ)
    have hinv : ∀ x ∈ W, (e * f) x ∈ W := by
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [Module.End.mul_apply, t.he, t.hf, hx, map_sub, map_smul, map_smul, map_smul]
      abel
    have hinj : Function.Injective ((e * f).restrict hinv) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      exact Subtype.ext (t.injective_ef hν (Module.End.mem_eigenspace_iff.1 x.2)
        (by simpa [Subtype.ext_iff] using hx))
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj)
      ⟨e w, Module.End.mem_eigenspace_iff.2 hew⟩
    have hx' : e (f (x : V)) = e w := by simpa [Subtype.ext_iff] using hx
    have hfx : h (f (x : V)) = ((m : ℂ) + 2 * k) • f (x : V) := by
      rw [t.hf, Module.End.mem_eigenspace_iff.1 x.2, map_smul, ← hνeq]
      push_cast
      module
    have := (t.eigen_of_ker (sub_mem hw (Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.2 hfx))) (by rw [map_sub, hx', sub_self])).1
    rwa [map_sub, hfx, smul_sub, sub_left_inj] at this

/-- The Cartan element is annihilated by a product of distinct integral linear factors. -/
theorem exists_aeval_eq_zero (t : IsTriple e f h) :
    ∃ S : Finset ℤ, aeval h (∏ m ∈ S, (X - C (m : ℂ))) = 0 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, ∀ m : ℤ, h.HasEigenvalue (m : ℂ) → m ∈ S :=
    ⟨((h.finite_hasEigenvalue).preimage Int.cast_injective.injOn).toFinset, fun m hm => by
      simpa using hm⟩
  refine ⟨S, LinearMap.ker_eq_top.1 (eq_top_iff.2 ?_)⟩
  rw [← Module.End.iSup_maxGenEigenspace_eq_top h]
  refine iSup_le fun μ v hv => ?_
  rw [LinearMap.mem_ker]
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  obtain ⟨m, rfl⟩ := t.exists_int hv h0
  have hhv : h v = (m : ℂ) • v := by
    by_cases hm : -1 ≤ m
    · exact t.eigen_of_nonneg hm hv
    · have hneg : v ∈ (-h).maxGenEigenspace ((-m : ℤ) : ℂ) := by
        rw [Module.End.mem_maxGenEigenspace] at hv ⊢
        obtain ⟨k, hk⟩ := hv
        refine ⟨k, ?_⟩
        rw [show -h - ((-m : ℤ) : ℂ) • 1 = (-1 : ℂ) • (h - (m : ℂ) • 1) by push_cast; module,
          smul_pow, LinearMap.smul_apply, hk, smul_zero]
      have := t.swap.eigen_of_nonneg (by omega) hneg
      push_cast at this
      simpa using this
  rw [← Finset.prod_erase_mul _ _ (hS m (hasEigenvalue_of_maxGen hv h0)), map_mul,
    Module.End.mul_apply]
  simp [hhv, ← Int.cast_smul_eq_zsmul ℂ]

end IsTriple

end QuantumGroup.GTL
