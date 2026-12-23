import Canon.Lemmas.Soergel.Yified.Structure

/-!
# Regular operators and short exact sequences of homology

An operator with a locally nilpotent operator whose commutator with it is the identity is
injective over a `ℚ`-algebra. If an injective chain map is injective on homology, the homology of
its cokernel is the cokernel of the induced map.

## Main results

* `Soergel.injective_of_commutator`.
* `Soergel.OperatorHomology.map_surjective_of_exact`, `ker_map_of_exact`.
-/

noncomputable section

namespace Soergel

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The sum of two commuting operators that kill a vector in some power kills it in a power. -/
theorem pow_add_apply_eq_zero {P Q : Module.End R V} (h : Commute P Q) :
    ∀ (p q : ℕ) (v : V), (P ^ p) v = 0 → (Q ^ q) v = 0 → ((P + Q) ^ (p + q)) v = 0
  | 0, q, v, hp, _ => by rw [show v = 0 from hp, map_zero]
  | p + 1, 0, v, _, hq => by rw [show v = 0 from hq, map_zero]
  | p + 1, q + 1, v, hp, hq => by
    have h1 := pow_add_apply_eq_zero h p (q + 1) (P v) (by rwa [← Module.End.mul_apply, ← pow_succ])
      (by rw [← Module.End.mul_apply, ← (h.pow_right _).eq, Module.End.mul_apply, hq, map_zero])
    have h2 := pow_add_apply_eq_zero h (p + 1) q (Q v)
      (by rw [← Module.End.mul_apply, ← (h.symm.pow_right _).eq, Module.End.mul_apply, hp,
        map_zero])
      (by rwa [← Module.End.mul_apply, ← pow_succ])
    rw [show p + 1 + (q + 1) = p + (q + 1) + 1 by ring, pow_succ, Module.End.mul_apply,
      LinearMap.add_apply, map_add, h1]
    rwa [zero_add, show p + (q + 1) = p + 1 + q by ring]

/-- A vector killed by a power is killed by every larger one. -/
theorem pow_apply_eq_zero_of_le {f : Module.End R V} {v : V} {m n : ℕ} (h : m ≤ n)
    (hv : (f ^ m) v = 0) : (f ^ n) v = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, Module.End.mul_apply, hv, map_zero]

/-- The vectors killed by a power are closed under addition. -/
theorem exists_pow_apply_add_eq_zero {f : Module.End R V} {v w : V}
    (hv : ∃ N : ℕ, (f ^ N) v = 0) (hw : ∃ N : ℕ, (f ^ N) w = 0) :
    ∃ N : ℕ, (f ^ N) (v + w) = 0 := by
  obtain ⟨m, hm⟩ := hv
  obtain ⟨n, hn⟩ := hw
  exact ⟨m + n, by rw [map_add, pow_apply_eq_zero_of_le (Nat.le_add_right m n) hm,
    pow_apply_eq_zero_of_le (Nat.le_add_left n m) hn, add_zero]⟩

theorem exists_pow_add_apply_eq_zero {P Q : Module.End R V} (h : Commute P Q)
    (hP : ∀ v, ∃ N : ℕ, (P ^ N) v = 0) (hQ : ∀ v, ∃ N : ℕ, (Q ^ N) v = 0) (v : V) :
    ∃ N : ℕ, ((P + Q) ^ N) v = 0 := by
  obtain ⟨p, hp⟩ := hP v
  obtain ⟨q, hq⟩ := hQ v
  exact ⟨p + q, pow_add_apply_eq_zero h p q v hp hq⟩

/-- The commutator of a power of `Δ` with `a`, when that of `Δ` is the identity. -/
theorem pow_succ_mul_of_commutator {A : Type*} [Ring A] {a Δ : A} (h : Δ * a = a * Δ + 1) :
    ∀ m : ℕ, Δ ^ (m + 1) * a = a * Δ ^ (m + 1) + ((m + 1 : ℕ) : A) * Δ ^ m
  | 0 => by simp [h]
  | m + 1 => by
    rw [pow_succ' Δ (m + 1), mul_assoc Δ, pow_succ_mul_of_commutator h m, mul_add, ← mul_assoc Δ a,
      h, add_mul, mul_assoc a, ← mul_assoc Δ ((m + 1 : ℕ) : A), ← (Nat.cast_commute _ Δ).eq,
      mul_assoc ((m + 1 : ℕ) : A), ← pow_succ' Δ m, one_mul, Nat.cast_succ (m + 1), add_mul,
      one_mul,
      add_assoc, add_comm (Δ ^ (m + 1)) (_ * _)]

/-- Over a `ℚ`-algebra an operator with a locally nilpotent operator whose commutator with it is
the identity is injective. -/
theorem injective_of_commutator [Algebra ℚ R] {a Δ : Module.End R V} (h : Δ * a = a * Δ + 1)
    (hΔ : ∀ v, ∃ N : ℕ, (Δ ^ N) v = 0) : Function.Injective a := by
  have key : ∀ (N : ℕ) (z : V), a z = 0 → (Δ ^ N) z = 0 → z = 0 := by
    intro N
    induction N with
    | zero => exact fun z _ hz => hz
    | succ N ih =>
      intro z ha hz
      refine ih z ha ?_
      have hN := LinearMap.congr_fun (pow_succ_mul_of_commutator h N) z
      rw [Module.End.mul_apply, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
        ha, hz, map_zero, map_zero, zero_add, Module.End.natCast_apply,
        ← Nat.cast_smul_eq_nsmul R] at hN
      have hu : IsUnit ((N + 1 : ℕ) : R) := by
        rw [← map_natCast (algebraMap ℚ R)]
        exact (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr N.succ_ne_zero)).map _
      exact hu.smul_eq_zero.mp hN.symm
  refine (injective_iff_map_eq_zero a).mpr fun z hz => ?_
  obtain ⟨N, hN⟩ := hΔ z
  exact key N z hz hN

namespace OperatorHomology

variable {D : Module.End R V} {E : Module.End R W}

theorem act_mul_act {P Q : Module.End R V} (hP : Commute D P) (hQ : Commute D Q) :
    act P hP * act Q hQ = act (P * Q) (hP.mul_right hQ) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem act_pow_mk {P : Module.End R V} (hP : Commute D P) (N : ℕ) (v : ↥(LinearMap.ker D)) :
    ∃ hv, (act P hP ^ N) (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨(P ^ N) v.1, hv⟩ := by
  induction N with
  | zero => exact ⟨v.2, rfl⟩
  | succ N ih =>
    obtain ⟨hv, hN⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker, ← Module.End.mul_apply, (hP.pow_right _).eq, Module.End.mul_apply,
        LinearMap.mem_ker.mp v.2, map_zero]
    · rw [pow_succ', Module.End.mul_apply, hN, map_mk]
      exact congrArg _ (Subtype.ext (show P ((P ^ N) v.1) = (P ^ (N + 1)) v.1 by
        rw [pow_succ', Module.End.mul_apply]))

theorem exists_act_pow_apply_eq_zero {P : Module.End R V} (hP : Commute D P)
    (h : ∀ v, ∃ N : ℕ, (P ^ N) v = 0) (z : OperatorHomology D) :
    ∃ N : ℕ, (act P hP ^ N) z = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    obtain ⟨N, hN⟩ := h v.1
    obtain ⟨hv, h⟩ := act_pow_mk hP N v
    exact ⟨N, h.trans ((Submodule.Quotient.mk_eq_zero _).mpr
      (show (P ^ N) v.1 ∈ LinearMap.range D from hN ▸ zero_mem _))⟩

variable {a : Module.End R V} {π : V →ₗ[R] W} (hπ : Function.Surjective π)
  (hker : LinearMap.ker π = LinearMap.range a) (hDD : D * D = 0) (hE : E ∘ₗ π = π ∘ₗ D)
  (ha : Commute D a) (haV : Function.Injective a)

include hπ hker hDD haV in
/-- If an injective chain map is injective on homology, every class of its cokernel lifts. -/
theorem map_surjective_of_exact (haH : Function.Injective (act a ha)) :
    Function.Surjective (map π hE) := by
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H w =>
    obtain ⟨v, hv⟩ := hπ w.1
    have hDv : D v ∈ LinearMap.range a := hker ▸ LinearMap.mem_ker.mpr (by
      rw [← LinearMap.comp_apply, ← hE, LinearMap.comp_apply, hv, LinearMap.mem_ker.mp w.2])
    obtain ⟨s, hs⟩ := hDv
    have hDs : D s = 0 := haV (by
      rw [map_zero, ← Module.End.mul_apply, ← ha.eq, Module.End.mul_apply, hs,
        ← Module.End.mul_apply, hDD, LinearMap.zero_apply])
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (haH (a₁ := Submodule.Quotient.mk ⟨s, LinearMap.mem_ker.mpr hDs⟩) (a₂ := 0) (by
        rw [map_zero, map_mk]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, hs.symm⟩))
    refine ⟨Submodule.Quotient.mk ⟨v - a u, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
    · rw [map_sub, ← Module.End.mul_apply D a, ha.eq, Module.End.mul_apply,
        show D u = s from hu, hs, sub_self]
    · rw [map_mk]
      refine congrArg _ (Subtype.ext ?_)
      show π (v - a u) = w.1
      have : π (a u) = 0 := LinearMap.mem_ker.mp (hker ▸ LinearMap.mem_range_self a u)
      rw [map_sub, this, sub_zero, hv]

include hπ hker hDD haV in
/-- The classes that vanish in the homology of the cokernel are the images of the chain map. -/
theorem ker_map_of_exact : LinearMap.ker (map π hE) = LinearMap.range (act a ha) := by
  refine le_antisymm (fun z hz => ?_) ?_
  · induction z using Submodule.Quotient.induction_on with
    | H v =>
      obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hz)
      obtain ⟨s, hs⟩ := hπ t
      have h0 : v.1 - D s ∈ LinearMap.range a := hker ▸ LinearMap.mem_ker.mpr (by
        have hπs : π (D s) = E t := by
          rw [← LinearMap.comp_apply, ← hE, LinearMap.comp_apply, hs]
        rw [map_sub, hπs]
        exact sub_eq_zero.mpr ht.symm)
      obtain ⟨w, hw⟩ := h0
      have hDw : D w = 0 := haV (by
        rw [map_zero, ← Module.End.mul_apply, ← ha.eq, Module.End.mul_apply, hw, map_sub,
          LinearMap.mem_ker.mp v.2, ← Module.End.mul_apply D D, hDD, LinearMap.zero_apply,
          sub_zero])
      refine ⟨Submodule.Quotient.mk ⟨w, LinearMap.mem_ker.mpr hDw⟩, ?_⟩
      rw [map_mk, Submodule.Quotient.eq]
      exact ⟨-s, by rw [map_neg]; simp [hw]⟩
  · rintro _ ⟨z, rfl⟩
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      rw [LinearMap.mem_ker, map_mk, map_mk]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      show π (a v.1) ∈ LinearMap.range E
      rw [show π (a v.1) = 0 from LinearMap.mem_ker.mp (hker ▸ LinearMap.mem_range_self a v.1)]
      exact zero_mem _

end OperatorHomology

namespace Internal

variable {k : Type*} [CommRing k] {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] {κ : Type*} [DecidableEq κ]

/-- A surjective map between graded modules that respects the degrees is surjective in each
degree. -/
theorem map_eq_of_surjective (P : κ → Submodule k M) (hP : DirectSum.IsInternal P)
    (Q : κ → Submodule k N) (hQ : DirectSum.IsInternal Q) (f : M →ₗ[k] N)
    (hf : ∀ i, ∀ v ∈ P i, f v ∈ Q i) (hsurj : Function.Surjective f) (i : κ) :
    (P i).map f = Q i := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (hf i)) fun w hw => ?_
  obtain ⟨v, rfl⟩ := hsurj w
  refine ⟨proj P hP i v, proj_mem P hP i v, ?_⟩
  rw [← proj_of_mem Q hQ hw]
  refine LinearMap.congr_fun (f := f ∘ₗ proj P hP i) (g := proj Q hQ i ∘ₗ f)
    (ext_of_isInternal P hP fun j u hu => ?_) v
  simp only [LinearMap.comp_apply]
  by_cases hij : i = j
  · subst hij
    rw [proj_of_mem P hP hu, proj_of_mem Q hQ (hf i u hu)]
  · rw [proj_of_mem_ne P hP hij hu, map_zero, proj_of_mem_ne Q hQ hij (hf j u hu)]

/-- The quotient by the range of an operator of fixed degree is graded by the images. -/
theorem isInternal_map_mkQ_range (P : κ → Submodule k M) (hP : DirectSum.IsInternal P)
    (f : M →ₗ[k] M) (e : κ ≃ κ) (hf : ∀ i, ∀ v ∈ P i, f v ∈ P (e i)) :
    DirectSum.IsInternal fun i => (P i).map (LinearMap.range f).mkQ := by
  refine isInternal_map P hP _ (Submodule.mkQ_surjective _) fun i v hv => ?_
  rw [Submodule.ker_mkQ] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨proj P hP (e.symm i) w, ?_⟩
  have h := proj_apply_of_mapsTo P hP e hf (e.symm i) w
  rw [e.apply_symm_apply] at h
  exact h.symm

end Internal

end Soergel
