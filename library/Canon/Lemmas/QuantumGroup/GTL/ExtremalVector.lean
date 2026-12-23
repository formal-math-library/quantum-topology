/-
Irreducible actions of the currents of one node, away from the poles of the eigenvalues.
-/
import Canon.Lemmas.QuantumGroup.GTL.Regular

/-!
# Extremal vectors for the currents of one node

The currents `x^±(u)` and `ξ(u)` of a node of a Yangian act on a finite-dimensional space by
rational functions, given here by operators `x^±[f]` and `ξ[f]` that are linear in a polynomial `f`,
with `x^±[X^r] = x^±_r`.  The poles are divided into two sets, `S` and its complement, such that `S`
is stable under the shift of the exchange relations.  A vector is *extremal* if the parts of
`x^+(u)` at the points of `S` and those of `x^-(u)` at the other poles kill it.  Extremal vectors
exist, as these parts commute, and the exchange relations give a triangular decomposition: the
remaining parts generate the space from an extremal vector if the action is irreducible.

Let `p` be a point such that the pole `p + a`, but not `p` and `p - a`, belongs to `S`.  If `ξ(u)`
has no eigenvalue with a pole at `p`, then the parts at `p` kill an extremal vector, and so
everything.

## Main result

* `QuantumGroup.GTL.IsNodeAction.xi_eq_zero`
-/

noncomputable section

open Polynomial

namespace QuantumGroup.GTL

open Yangian

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {a c e : ℂ}

/-- The exchange relation of two currents, with the shift `e`. -/
def Exchanges (e : ℂ) (A B : ℂ[X] →ₗ[ℂ] Module.End ℂ M) : Prop :=
  ∀ f g, A (X * f) * B g - A f * B (X * g) + e • (A f * B g) =
    B g * A (X * f) - B (X * g) * A f - e • (B g * A f)

namespace Exchanges

variable {A B : ℂ[X] →ₗ[ℂ] Module.End ℂ M} {U : Submodule ℂ M} {v : M} {f₀ g₀ k k' : ℂ[X]}

/-- A polynomial passes from one current to the other with a shift of its variable. -/
theorem comp_sub_mem (h : Exchanges e A B) (hv : ∀ f g, B (g₀ * g) (A (f₀ * f) v) ∈ U)
    (k f g : ℂ[X]) : A (k.comp (X + C e) * (f₀ * f)) (B (g₀ * g) v) -
      A (f₀ * f) (B (k * (g₀ * g)) v) ∈ U := by
  have h1 : ∀ f g, A ((X + C e) * (f₀ * f)) (B (g₀ * g) v) -
      A (f₀ * f) (B (X * (g₀ * g)) v) ∈ U := fun f g => by
    have key := LinearMap.congr_fun (h (f₀ * f) (g₀ * g)) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply] at key
    rw [add_mul, map_add, ← smul_eq_C_mul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      add_sub_right_comm, key, mul_left_comm X f₀ f, mul_left_comm X g₀ g]
    exact U.sub_mem (U.sub_mem (hv _ _) (hv _ _)) (U.smul_mem _ (hv _ _))
  induction k using Polynomial.induction_on' with
  | add k₁ k₂ h₁ h₂ =>
    rw [add_comp, add_mul, add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      map_add, add_sub_add_comm]
    exact U.add_mem h₁ h₂
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_assoc, mul_assoc,
      ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, ← smul_sub]
    refine U.smul_mem b ?_
    induction n generalizing g with
    | zero => simp
    | succ n ih =>
      have h2 := h1 ((X + C e) ^ n * f) g
      have h3 := ih (X * g)
      rw [mul_left_comm f₀] at h2
      rw [mul_left_comm g₀] at h3
      have := U.add_mem h2 h3
      rwa [sub_add_sub_cancel, ← mul_assoc, ← pow_succ', ← mul_assoc (X ^ n), ← pow_succ] at this

/-- If the shifted poles of the second current are no poles of the first one, products vanish in one
order when they vanish in the other. -/
theorem apply_mem (h : Exchanges e A B) (hv : ∀ f g, B (g₀ * g) (A (f₀ * f) v) ∈ U)
    (hk : ∀ g, B (k * (g₀ * g)) = 0) (hk' : ∀ f, A (k' * (f₀ * f)) = 0)
    (hc : IsCoprime (k.comp (X + C e)) k') (f g : ℂ[X]) : A (f₀ * f) (B (g₀ * g) v) ∈ U := by
  obtain ⟨r, s, hrs⟩ := hc
  have h1 := h.comp_sub_mem hv k (r * f) g
  rw [hk, LinearMap.zero_apply, map_zero, sub_zero] at h1
  rwa [show f₀ * f = k.comp (X + C e) * (f₀ * (r * f)) + k' * (f₀ * (s * f)) by
    linear_combination -(f₀ * f) * hrs, map_add, hk', add_zero]

end Exchanges

/-- Operators `x^±[f]` and `ξ[f]`, linear in a polynomial `f`, with the relations of the currents of
a node of a Yangian. -/
structure IsNodeAction (a c : ℂ) (x : Bool → ℂ[X] →ₗ[ℂ] Module.End ℂ M)
    (ξ : ℂ[X] →ₗ[ℂ] Module.End ℂ M) : Prop where
  /-- The `ξ[f]` commute. -/
  commute : ∀ f g, Commute (ξ f) (ξ g)
  /-- The commutator of opposite currents. -/
  commutator : ∀ f g, x true f * x false g - x false g * x true f = ξ (f * g)
  /-- The weights of the currents. -/
  weight : ∀ s g, ξ 1 * x s g = x s g * ξ 1 + (sgn s * c) • x s g
  /-- The exchange relation of `ξ` and `x^±`. -/
  exchange_xi : ∀ s, Exchanges (-(sgn s * a)) ξ (x s)
  /-- The exchange relation of currents of the same sign. -/
  exchange_x : ∀ s, Exchanges (-(sgn s * a)) (x s) (x s)

namespace IsNodeAction

variable {x : Bool → ℂ[X] →ₗ[ℂ] Module.End ℂ M} {ξ : ℂ[X] →ₗ[ℂ] Module.End ℂ M} {v : M} {g₀ : ℂ[X]}

/-- The weight relation on a vector. -/
theorem weight_apply (h : IsNodeAction a c x ξ) (s : Bool) (g : ℂ[X]) (v : M) :
    ξ 1 (x s g v) = x s g (ξ 1 v) + (sgn s * c) • x s g v :=
  LinearMap.congr_fun (h.weight s g) v

/-- The commutator of opposite currents on a vector. -/
theorem commutator_apply (h : IsNodeAction a c x ξ) (f g : ℂ[X]) (v : M) :
    x true f (x false g v) = ξ (f * g) v + x false g (x true f v) :=
  eq_add_of_sub_eq (LinearMap.congr_fun (h.commutator f g) v)

/-- The exchange relation of `ξ` and `x^±` on a vector. -/
theorem exchange_apply (h : IsNodeAction a c x ξ) (s : Bool) (r : ℕ) (g : ℂ[X]) (v : M) :
    ξ (X ^ (r + 1)) (x s g v) - ξ (X ^ r) (x s (X * g) v) +
        (-(sgn s * a)) • ξ (X ^ r) (x s g v) =
      x s g (ξ (X ^ (r + 1)) v) - x s (X * g) (ξ (X ^ r) v) -
        (-(sgn s * a)) • x s g (ξ (X ^ r) v) := by
  rw [pow_succ']
  exact LinearMap.congr_fun (h.exchange_xi s (X ^ r) g) v

/-- The vectors killed by a part of `x^±` are stable under `ξ`. -/
theorem apply_xi_eq_zero (h : IsNodeAction a c x ξ) {s : Bool} (hv : ∀ g, x s (g₀ * g) v = 0)
    (r : ℕ) (g : ℂ[X]) : x s (g₀ * g) (ξ (X ^ r) v) = 0 := by
  induction r generalizing g with
  | zero =>
    have key := h.weight_apply s (g₀ * g) v
    rwa [hv, map_zero, smul_zero, add_zero, eq_comm, ← pow_zero X] at key
  | succ r ih =>
    have key := h.exchange_apply s r (g₀ * g) v
    simp only [mul_left_comm X g₀ g, hv, ih, map_zero, smul_zero, sub_zero, add_zero] at key
    exact key.symm

/-- A space that contains the images of `v` under `ξ` and then a part of `x^±` contains them in the
other order. -/
theorem xi_apply_mem (h : IsNodeAction a c x ξ) {s : Bool} {U : Submodule ℂ M}
    (hv : ∀ r g, x s (g₀ * g) (ξ (X ^ r) v) ∈ U) (hv' : ∀ g, x s (g₀ * g) v ∈ U) (r : ℕ)
    (g : ℂ[X]) : ξ (X ^ r) (x s (g₀ * g) v) ∈ U := by
  induction r generalizing g with
  | zero =>
    rw [pow_zero, h.weight_apply, ← pow_zero X]
    exact U.add_mem (hv 0 g) (U.smul_mem _ (hv' g))
  | succ r ih =>
    have key := h.exchange_apply s r (g₀ * g) v
    rw [mul_left_comm X g₀ g, sub_add, sub_eq_iff_eq_add] at key
    rw [key]
    exact U.add_mem (U.sub_mem (U.sub_mem (hv _ _) (hv _ _)) (U.smul_mem _ (hv _ _)))
      (U.sub_mem (ih _) (U.smul_mem _ (ih _)))

/-- A space stable under `ξ` contains a common eigenvector whose weight cannot be raised by `b`. -/
theorem exists_extremal [FiniteDimensional ℂ M] (h : IsNodeAction a c x ξ) {b : ℂ} (hb : b ≠ 0)
    {U : Submodule ℂ M} (hU : U ≠ ⊥) (hs : ∀ r, ∀ v ∈ U, ξ (X ^ r) v ∈ U) :
    ∃ v ∈ U, v ≠ 0 ∧ (∀ r, ∃ μ : ℂ, ξ (X ^ r) v = μ • v) ∧
      ∃ μ : ℂ, ξ 1 v = μ • v ∧ ∀ u ∈ U, ξ 1 u = (μ + b) • u → u = 0 := by
  by_contra hall
  have step : ∀ μ : ℂ, U ⊓ (ξ 1).eigenspace μ ≠ ⊥ → U ⊓ (ξ 1).eigenspace (μ + b) ≠ ⊥ := by
    intro μ hμ hbot
    obtain ⟨v, hv, hv0, hev⟩ := exists_jointEigenvector (fun r => ξ (X ^ r))
      (fun k l => h.commute _ _) _ hμ fun r v hv => ⟨hs r v hv.1, by
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ← Module.End.mul_apply,
          (h.commute 1 (X ^ r)).eq, Module.End.mul_apply, Module.End.mem_eigenspace_iff.1 hv.2,
          map_smul]⟩
    exact hall ⟨v, hv.1, hv0, hev, μ, Module.End.mem_eigenspace_iff.1 hv.2, fun u hu hu' =>
      (Submodule.mem_bot ℂ).1 (hbot ▸ ⟨hu, Module.End.mem_eigenspace_iff.2 hu'⟩)⟩
  obtain ⟨v, hv, hv0, hev⟩ := exists_jointEigenvector (fun r => ξ (X ^ r))
    (fun k l => h.commute _ _) U hU hs
  obtain ⟨μ, hμ⟩ := hev 0
  have hn : ∀ n : ℕ, U ⊓ (ξ 1).eigenspace (μ + n * b) ≠ ⊥ := by
    intro n
    induction n with
    | zero =>
      refine fun hbot => hv0 ((Submodule.mem_bot ℂ).1 (hbot ▸ ⟨hv, ?_⟩))
      rwa [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Nat.cast_zero, zero_mul, add_zero,
        ← pow_zero X]
    | succ n ih => simpa [add_mul, add_assoc] using step _ ih
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => μ + n * b)
    (fun m n hmn => Nat.cast_injective (mul_right_cancel₀ hb (add_left_cancel hmn)))
    (fun n => Module.End.hasEigenvalue_iff.2 fun hbot => hn n ?_)
    (Module.End.finite_hasEigenvalue (ξ 1))
  rw [hbot, inf_bot_eq]

/-- **Away from the poles of the eigenvalues an irreducible action has no poles.**  All poles of the
currents are roots of `P D R`, those of `P` being stable under the shift by `a`; those of `D` are
no poles of the eigenvalues of `ξ(u)`, that is, the parts of `ξ(u)` at them are nilpotent, and their
shifts are poles only if they are roots of `P`. -/
theorem xi_eq_zero [FiniteDimensional ℂ M] (h : IsNodeAction a c x ξ) (hc : c ≠ 0)
    (hM : ∀ W : Submodule ℂ M, (∀ s f, ∀ v ∈ W, x s f v ∈ W) → W = ⊥ ∨ W = ⊤) {P D R : ℂ[X]}
    (hx : ∀ s f, x s (P * (D * R) * f) = 0) (h₁ : IsCoprime P (D * R))
    (h₂ : IsCoprime ((D * R).comp (X + C a)) P) (h₃ : IsCoprime (P.comp (X + C (-a))) (D * R))
    (h₄ : IsCoprime ((D * R).comp (X + C a)) D) (hn : ∀ f, IsNilpotent (ξ (P * R * f)))
    (f : ℂ[X]) : ξ (P * R * f) = 0 := by
  rcases subsingleton_or_nontrivial M with hM0 | hM0
  · exact Subsingleton.elim _ _
  have hp : Exchanges (-a) (x true) (x true) := by simpa [sgn] using h.exchange_x true
  have hm : Exchanges a (x false) (x false) := by simpa [sgn] using h.exchange_x false
  have hp' : Exchanges (-a) ξ (x true) := by simpa [sgn] using h.exchange_xi true
  have hm' : Exchanges a ξ (x false) := by simpa [sgn] using h.exchange_xi false
  have hξ : ∀ f, ξ (P * (D * R) * f) = 0 := fun f => by
    have := h.commutator (P * (D * R) * f) 1
    rwa [hx, zero_mul, mul_zero, sub_zero, mul_one, eq_comm] at this
  have hz : ∀ (A : ℂ[X] →ₗ[ℂ] Module.End ℂ M), (∀ f, A (P * (D * R) * f) = 0) → ∀ g g' f,
      g * g' = P * (D * R) → A (g * (g' * f)) = 0 := fun A hA g g' f hg => by
    rw [← mul_assoc, hg, hA]
  have h₂' : IsCoprime (D.comp (X + C a)) P := by
    rw [mul_comp] at h₂
    exact h₂.of_mul_left_left
  have h₃' : IsCoprime (P.comp (X + C (-a))) D := h₃.of_mul_right_left
  -- vectors of highest weight
  let K₁ : Submodule ℂ M := ⨅ f, LinearMap.ker (x true (P * f))
  have hK₁ : ∀ v, v ∈ K₁ ↔ ∀ f, x true (P * f) v = 0 := fun v => by simp [K₁]
  have hK₁0 : K₁ ≠ ⊥ := by
    obtain ⟨v, -, hv0, -, μ, hμ, hv⟩ := h.exists_extremal hc (U := ⊤) top_ne_bot
      fun _ _ _ => Submodule.mem_top
    refine fun hbot => hv0 ((Submodule.mem_bot ℂ).1 (hbot ▸ (hK₁ v).2 fun f => ?_))
    refine hv _ Submodule.mem_top ?_
    rw [h.weight_apply, hμ, map_smul, ← add_smul, sgn, if_pos rfl, one_mul]
  -- extremal vectors
  let K : Submodule ℂ M := K₁ ⊓ ⨅ f, LinearMap.ker (x false (D * R * f))
  have hK : ∀ v, v ∈ K ↔ (∀ f, x true (P * f) v = 0) ∧ ∀ f, x false (D * R * f) v = 0 :=
    fun v => by simp [K, hK₁]
  have hlow : ∀ {μ : ℂ} {v : M}, ξ 1 v = μ • v → ∀ f,
      ξ 1 (x false f v) = (μ + -c) • x false f v := fun {μ v} hμ f => by
    rw [h.weight_apply, hμ, map_smul, ← add_smul, sgn, if_neg Bool.false_ne_true, neg_one_mul]
  have hK0 : K ≠ ⊥ := by
    obtain ⟨v, hv, hv0, -, μ, hμ, hv'⟩ := h.exists_extremal (neg_ne_zero.2 hc) hK₁0
      fun r v hv => (hK₁ _).2 (h.apply_xi_eq_zero ((hK₁ v).1 hv) r)
    refine fun hbot => hv0 ((Submodule.mem_bot ℂ).1 (hbot ▸ (hK v).2 ⟨(hK₁ v).1 hv, fun f => ?_⟩))
    refine hv' _ ((hK₁ _).2 fun g => ?_) (hlow hμ _)
    rw [h.commutator_apply, (hK₁ v).1 hv, map_zero, add_zero,
      show P * g * (D * R * f) = P * (D * R) * (g * f) by ring, hξ, LinearMap.zero_apply]
  obtain ⟨w, hw, hw0, hev, μ, hμ, hw'⟩ := h.exists_extremal (neg_ne_zero.2 hc) hK0
    fun r v hv => (hK _).2 ⟨h.apply_xi_eq_zero ((hK v).1 hv).1 r,
      h.apply_xi_eq_zero ((hK v).1 hv).2 r⟩
  obtain ⟨hw₁, hw₂⟩ := (hK w).1 hw
  have hev' : ∀ f, ∃ γ : ℂ, ξ f w = γ • w := fun f => by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨γ, hγ⟩ := hf
      obtain ⟨δ, hδ⟩ := hg
      exact ⟨γ + δ, by rw [map_add, LinearMap.add_apply, hγ, hδ, add_smul]⟩
    | monomial n b =>
      obtain ⟨γ, hγ⟩ := hev n
      exact ⟨b * γ, by
        rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, hγ,
          smul_smul]⟩
  have hw₃ : ∀ f, ξ (P * R * f) w = 0 := fun f => by
    obtain ⟨γ, hγ⟩ := hev' (P * R * f)
    obtain ⟨n, hn⟩ := hn f
    have hpow : ∀ k : ℕ, (ξ (P * R * f) ^ k) w = γ ^ k • w := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hγ, smul_smul, pow_succ]
    have := hpow n
    rw [hn, LinearMap.zero_apply, eq_comm, smul_eq_zero, or_iff_left hw0] at this
    rw [hγ, pow_eq_zero_iff'.1 this |>.1, zero_smul]
  have hw₄ : ∀ g, x false (P * R * g) w = 0 := fun g => by
    refine hw' _ ((hK _).2 ⟨fun f => ?_, fun f => ?_⟩) (hlow hμ _)
    · rw [h.commutator_apply, hw₁, map_zero, add_zero,
        show P * f * (P * R * g) = P * R * (P * f * g) by ring, hw₃]
    · refine (Submodule.mem_bot ℂ).1 (hm.apply_mem (U := ⊥) (k := D) (k' := P)
        (fun f g => ?_) (fun g => ?_) (fun f => ?_) h₂' f g)
      · rw [hw₂, map_zero]
        exact zero_mem _
      · exact hz _ (hx false) _ _ _ (by ring)
      · exact hz _ (hx false) _ _ _ (by ring)
  -- the vectors killed by the parts at the roots of `D`
  let Z : Submodule ℂ M := (⨅ s, ⨅ f, LinearMap.ker (x s (P * R * f))) ⊓
    ⨅ f, LinearMap.ker (ξ (P * R * f))
  have hZ : ∀ v, v ∈ Z ↔ (∀ s f, x s (P * R * f) v = 0) ∧ ∀ f, ξ (P * R * f) v = 0 :=
    fun v => by simp [Z]
  -- the space generated by the remaining parts
  let S : Set (Submodule ℂ M) :=
    {U | w ∈ U ∧ ∀ g, ∀ v ∈ U, x false (P * g) v ∈ U ∧ x true (D * R * g) v ∈ U}
  let W : Submodule ℂ M := sInf S
  have hWw : w ∈ W := Submodule.mem_sInf.2 fun U hU => hU.1
  have hWo : ∀ g, ∀ v ∈ W, x false (P * g) v ∈ W ∧ x true (D * R * g) v ∈ W := fun g v hv =>
    ⟨Submodule.mem_sInf.2 fun U hU => (hU.2 g v (Submodule.mem_sInf.1 hv U hU)).1,
      Submodule.mem_sInf.2 fun U hU => (hU.2 g v (Submodule.mem_sInf.1 hv U hU)).2⟩
  have hWZ : W ≤ Z := by
    refine sInf_le ⟨(hZ w).2 ⟨fun s f => ?_, hw₃⟩, fun g v hv => ?_⟩
    · cases s
      · exact hw₄ f
      · rw [mul_assoc, hw₁]
    obtain ⟨hv₁, hv₂⟩ := (hZ v).1 hv
    have hb : ∀ (A B : ℂ[X] →ₗ[ℂ] Module.End ℂ M) g₀, (∀ f, A (P * R * f) v = 0) →
        ∀ f g, B (g₀ * g) (A (P * R * f) v) ∈ (⊥ : Submodule ℂ M) := fun A B g₀ hA f g => by
      rw [hA, map_zero]
      exact zero_mem _
    refine ⟨(hZ _).2 ⟨fun s f => ?_, fun f => ?_⟩, (hZ _).2 ⟨fun s f => ?_, fun f => ?_⟩⟩
    · cases s
      · exact (Submodule.mem_bot ℂ).1 (hm.apply_mem (k := D * R) (k' := D) (hb _ _ P (hv₁ false))
          (fun g => hz _ (hx false) _ _ _ (by ring)) (fun f => hz _ (hx false) _ _ _ (by ring)) h₄
          f g)
      · rw [h.commutator_apply, hv₁, map_zero, add_zero,
          show P * R * f * (P * g) = P * R * (f * (P * g)) by ring, hv₂]
    · exact (Submodule.mem_bot ℂ).1 (hm'.apply_mem (k := D * R) (k' := D) (hb _ _ P hv₂)
        (fun g => hz _ (hx false) _ _ _ (by ring)) (fun f => hz _ hξ _ _ _ (by ring)) h₄ f g)
    · cases s
      · have := h.commutator_apply (D * R * g) (P * R * f) v
        rw [hv₁, map_zero, show D * R * g * (P * R * f) = P * R * (D * R * g * f) by ring, hv₂,
          zero_add] at this
        exact this.symm
      · exact (Submodule.mem_bot ℂ).1 (hp.apply_mem (k := P) (k' := D) (hb _ _ (D * R) (hv₁ true))
          (fun g => hz _ (hx true) _ _ _ rfl) (fun f => hz _ (hx true) _ _ _ (by ring)) h₃' f g)
    · exact (Submodule.mem_bot ℂ).1 (hp'.apply_mem (k := P) (k' := D) (hb _ _ (D * R) hv₂)
        (fun g => hz _ (hx true) _ _ _ rfl) (fun f => hz _ hξ _ _ _ (by ring)) h₃' f g)
  -- it is stable under all currents
  let Y : Submodule ℂ M := W ⊓ (⨅ f, W.comap (x true (P * f))) ⊓
    (⨅ f, W.comap (x false (D * R * f))) ⊓ ⨅ r : ℕ, W.comap (ξ (X ^ r))
  have hY : ∀ v, v ∈ Y ↔ ((v ∈ W ∧ ∀ f, x true (P * f) v ∈ W) ∧
      ∀ f, x false (D * R * f) v ∈ W) ∧ ∀ r : ℕ, ξ (X ^ r) v ∈ W := fun v => by
    simp [Y]
  have hWY : W ≤ Y := by
    refine sInf_le ⟨(hY w).2 ⟨⟨⟨hWw, fun f => ?_⟩, fun f => ?_⟩, fun r => ?_⟩, fun g v hv => ?_⟩
    · rw [hw₁]
      exact zero_mem _
    · rw [hw₂]
      exact zero_mem _
    · obtain ⟨γ, hγ⟩ := hev r
      rw [hγ]
      exact W.smul_mem _ hWw
    obtain ⟨⟨⟨hv₀, hv₁⟩, hv₂⟩, hv₃⟩ := (hY v).1 hv
    have hv₃' : ∀ f, ξ f v ∈ W := fun f => by
      induction f using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add]; exact W.add_mem hf hg
      | monomial n b =>
        rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul]
        exact W.smul_mem _ (hv₃ n)
    refine ⟨(hY _).2 ⟨⟨⟨(hWo g v hv₀).1, fun f => ?_⟩, fun f => ?_⟩, fun r => ?_⟩,
      (hY _).2 ⟨⟨⟨(hWo g v hv₀).2, fun f => ?_⟩, fun f => ?_⟩, fun r => ?_⟩⟩
    · rw [h.commutator_apply]
      exact W.add_mem (hv₃' _) (hWo _ _ (hv₁ f)).1
    · exact hm.apply_mem (k := D * R) (k' := P) (fun f g => (hWo g _ (hv₂ f)).1)
        (fun g => hz _ (hx false) _ _ _ (by ring)) (fun f => hz _ (hx false) _ _ _ rfl) h₂ f g
    · exact h.xi_apply_mem (fun r g => (hWo g _ (hv₃ r)).1) (fun g => (hWo g v hv₀).1) r g
    · exact hp.apply_mem (k := P) (k' := D * R) (fun f g => (hWo g _ (hv₁ f)).2)
        (fun g => hz _ (hx true) _ _ _ rfl) (fun f => hz _ (hx true) _ _ _ (by ring)) h₃ f g
    · have := h.commutator_apply (D * R * g) (D * R * f) v
      rw [← sub_eq_iff_eq_add'] at this
      rw [← this]
      exact W.sub_mem (hWo _ _ (hv₂ f)).2 (hv₃' _)
    · exact h.xi_apply_mem (fun r g => (hWo g _ (hv₃ r)).2) (fun g => (hWo g v hv₀).2) r g
  have hW : W = ⊤ := by
    refine (hM W fun s f v hv => ?_).resolve_left fun hbot => hw0 ((Submodule.mem_bot ℂ).1
      (hbot ▸ hWw))
    obtain ⟨⟨⟨-, hv₁⟩, hv₂⟩, -⟩ := (hY v).1 (hWY hv)
    obtain ⟨r, r', hr⟩ := h₁
    have hf : f = P * (r * f) + D * R * (r' * f) := by linear_combination -f * hr
    rw [hf, map_add]
    cases s
    · exact W.add_mem (hWo _ v hv).1 (hv₂ _)
    · exact W.add_mem (hv₁ _) (hWo _ v hv).2
  exact LinearMap.ext fun v => ((hZ v).1 (hWZ (hW ▸ Submodule.mem_top))).2 f

end IsNodeAction

end QuantumGroup.GTL
