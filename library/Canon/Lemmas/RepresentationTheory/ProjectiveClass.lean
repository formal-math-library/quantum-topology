/-
The cohomology class of a projective unitary representation.
-/
import Canon.Quantum.Lattice.ProjectiveIndex

/-!
# The class of a projective unitary representation

Unitaries of a nonzero algebra over `ℂ` that multiply up to phases have exactly one class in the
second cohomology with values in `U(1)`, and it changes neither when each unitary is multiplied
by a phase nor when the algebra is changed by an isomorphism.

## Main results

* `Representation.hasProjectiveClass_iff`: the class is that of the cocycle of the phases.
* `Representation.exists_cocycle`: the phases form a cocycle.
* `Representation.HasProjectiveClass.exists_class`: a class exists.
* `Representation.HasProjectiveClass.eq_of_smul`: the class ignores phases.
* `Representation.HasProjectiveClass.map`: the class is invariant under isomorphisms.
-/

open groupCohomology

namespace Representation

/-- The class is that of the cocycle of the phases, as an element of the cocycles: a constant
phase normalises the cocycle and does not move its class. -/
theorem hasProjectiveClass_iff {G : Type} [Group G] {R : Type*} [Semiring R] [StarRing R]
    [Algebra ℂ R] [StarModule ℂ R] {u : G → unitary R}
    {κ : H2 (Rep.trivial ℤ G (Additive Circle))} :
    HasProjectiveClass u κ ↔ ∃ c : cocycles₂ (Rep.trivial ℤ G (Additive Circle)),
      (∀ g h : G, (u g : R) * u h = ((Additive.toMul (c (g, h)) : Circle) : ℂ) • (u (g * h) : R)) ∧
        H2π (Rep.trivial ℤ G (Additive Circle)) c = κ := by
  constructor
  · rintro ⟨σ, hσ, z, -, hu, rfl⟩
    have hσ' : ∀ g h k, σ g h / z * (σ (g * h) k / z) = σ h k / z * (σ g (h * k) / z) :=
      fun g h k => by rw [div_mul_div_comm, hσ, ← div_mul_div_comm]
    refine ⟨circleCocycle (fun g h => σ g h / z) hσ', fun g h => ?_, (H2π_eq_iff _ _).2
      ⟨fun _ => -Additive.ofMul z, funext fun p => ?_⟩⟩
    · show (u g : R) * u h = ((σ g h / z : Circle) : ℂ) • (u (g * h) : R)
      have e := congrArg (((z⁻¹ * z⁻¹ : Circle) : ℂ) • ·) (hu g h)
      simp only [smul_mul_smul_comm, smul_smul, ← Circle.coe_mul] at e
      rw [show z⁻¹ * z⁻¹ * (z * z) = 1 by group, Circle.coe_one, one_smul] at e
      rw [e, show z⁻¹ * z⁻¹ * (σ g h * z) = σ g h / z by
        rw [div_eq_mul_inv, mul_comm (σ g h) z, mul_assoc, ← mul_assoc z⁻¹ z, inv_mul_cancel,
          one_mul, mul_comm]]
    · show -Additive.ofMul z - -Additive.ofMul z + -Additive.ofMul z =
        Additive.ofMul (σ p.1 p.2 / z) - Additive.ofMul (σ p.1 p.2)
      rw [ofMul_div]
      abel
  · rintro ⟨c, hc, rfl⟩
    set a : Circle := Additive.toMul (α := Circle) (c (1, 1)) with ha
    have hσ : ∀ g h k, Additive.toMul (α := Circle) (c (g, h)) / a *
        (Additive.toMul (α := Circle) (c (g * h, k)) / a) =
        Additive.toMul (α := Circle) (c (h, k)) / a *
          (Additive.toMul (α := Circle) (c (g, h * k)) / a) := fun g h k => by
      rw [div_mul_div_comm, div_mul_div_comm, mul_comm (Additive.toMul (α := Circle) (c (g, h)))]
      exact congrArg (· / (a * a)) (congrArg (Additive.toMul (α := Circle))
        ((mem_cocycles₂_iff (A := Rep.trivial ℤ G (Additive Circle)) _).1 c.2 g h k))
    refine ⟨fun g h => Additive.toMul (α := Circle) (c (g, h)) / a, hσ, a⁻¹, fun g => ⟨?_, ?_⟩,
      fun g h => ?_, (H2π_eq_iff _ _).2 ⟨fun _ => -Additive.ofMul a, funext fun p => ?_⟩⟩
    · rw [div_eq_one, ha, cocycles₂_map_one_snd c g]
      rfl
    · rw [div_eq_one, ha, cocycles₂_map_one_fst c g]
    · rw [smul_mul_smul_comm, hc, smul_smul, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul,
        ← Circle.coe_mul]
      refine congrArg (fun x : Circle => (x : ℂ) • (u (g * h) : R)) ?_
      show a⁻¹ * a⁻¹ * _ = _ / a * a⁻¹
      rw [div_eq_mul_inv, mul_comm (a⁻¹ * a⁻¹), mul_assoc]
    · show -Additive.ofMul a - -Additive.ofMul a + -Additive.ofMul a =
        Additive.ofMul (Additive.toMul (α := Circle) (c p) / a) - c p
      rw [ofMul_div, show Additive.ofMul (Additive.toMul (α := Circle) (c p)) =
        (c p : Additive Circle) from rfl]
      abel

variable {G : Type} [Group G] {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [StarModule ℂ R] [Nontrivial R]

omit [Group G] [StarModule ℂ R] in
/-- A unitary is moved by every phase but one. -/
theorem circle_eq_of_smul_eq {u : unitary R} {a b : Circle}
    (h : (a : ℂ) • (u : R) = (b : ℂ) • (u : R)) : a = b := by
  have h1 : ((a : ℂ) - b) • (1 : R) = 0 := by
    rw [← Unitary.mul_star_self_of_mem u.2, ← smul_mul_assoc, sub_smul, h, sub_self, zero_mul]
  rw [← Algebra.algebraMap_eq_smul_one, map_eq_zero, sub_eq_zero] at h1
  exact Subtype.ext h1

omit [StarModule ℂ R] in
/-- The phases of unitaries that multiply up to phases form a cocycle. -/
theorem exists_cocycle (v : G → unitary R)
    (hv : ∀ g h, ∃ z : Circle, (v g : R) * v h = (z : ℂ) • (v (g * h) : R)) :
    ∃ c : G → G → Circle, (∀ g h, (v g : R) * v h = (c g h : ℂ) • (v (g * h) : R)) ∧
      ∀ g h k, c g h * c (g * h) k = c h k * c g (h * k) := by
  choose c hc using hv
  refine ⟨c, hc, fun g h k => circle_eq_of_smul_eq (u := v (g * h * k)) ?_⟩
  have h1 : (v g : R) * v h * v k = ((c g h * c (g * h) k : Circle) : ℂ) • (v (g * h * k) : R) := by
    rw [hc, smul_mul_assoc, hc, smul_smul, Circle.coe_mul]
  have h2 : (v g : R) * (v h * v k) =
      ((c h k * c g (h * k) : Circle) : ℂ) • (v (g * h * k) : R) := by
    rw [hc, mul_smul_comm, hc, smul_smul, Circle.coe_mul, mul_assoc g h k]
  rw [← h1, ← h2, mul_assoc]

/-- Unitaries that multiply up to phases have a class. -/
theorem HasProjectiveClass.exists_class (v : G → unitary R)
    (hv : ∀ g h, ∃ z : Circle, (v g : R) * v h = (z : ℂ) • (v (g * h) : R)) :
    ∃ κ, HasProjectiveClass v κ := by
  obtain ⟨c, hc, hc'⟩ := exists_cocycle v hv
  exact ⟨_, hasProjectiveClass_iff.2 ⟨circleCocycle c hc', hc, rfl⟩⟩

/-- Multiplying each unitary by a phase keeps the class, which is in particular unique. -/
theorem HasProjectiveClass.eq_of_smul {u u' : G → unitary R}
    {κ κ' : H2 (Rep.trivial ℤ G (Additive Circle))} (hu : HasProjectiveClass u κ)
    (hu' : HasProjectiveClass u' κ')
    (h : ∀ g, ∃ z : Circle, (u' g : R) = (z : ℂ) • (u g : R)) : κ = κ' := by
  obtain ⟨c, hc, rfl⟩ := hasProjectiveClass_iff.1 hu
  obtain ⟨c', hc', rfl⟩ := hasProjectiveClass_iff.1 hu'
  choose z hz using h
  rw [eq_comm, H2π_eq_iff]
  refine ⟨fun g => Additive.ofMul (z g), funext fun p => ?_⟩
  obtain ⟨g, k⟩ := p
  obtain ⟨a, ha⟩ : ∃ a : Circle, (c (g, k) : Additive Circle) = Additive.ofMul a :=
    ⟨Additive.toMul (c (g, k) : Additive Circle), rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Circle, (c' (g, k) : Additive Circle) = Additive.ofMul a' :=
    ⟨Additive.toMul (c' (g, k) : Additive Circle), rfl⟩
  have e0 : (u g : R) * u k = (a : ℂ) • (u (g * k) : R) := by
    rw [hc g k]
    exact congrArg (fun x : Additive Circle => ((Additive.toMul x : Circle) : ℂ) • (u (g * k) : R))
      ha
  have e0' : (u' g : R) * u' k = (a' : ℂ) • (u' (g * k) : R) := by
    rw [hc' g k]
    exact congrArg (fun x : Additive Circle => ((Additive.toMul x : Circle) : ℂ) • (u' (g * k) : R))
      ha'
  have h1 : z g * z k * a = a' * z (g * k) := by
    refine circle_eq_of_smul_eq (u := u (g * k)) ?_
    rw [hz, hz, hz, smul_mul_assoc, mul_smul_comm, e0, smul_smul, smul_smul, smul_smul] at e0'
    simpa [Circle.coe_mul, mul_assoc] using e0'
  show Additive.ofMul (z k) - Additive.ofMul (z (g * k)) + Additive.ofMul (z g) =
    (c' (g, k) : Additive Circle) - (c (g, k) : Additive Circle)
  rw [ha, ha', ← ofMul_div, ← ofMul_div, ← ofMul_mul]
  congr 1
  rw [eq_div_iff_mul_eq', div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff_eq_mul, ← h1,
    mul_comm (z g) (z k)]

omit [Nontrivial R] in
/-- An isomorphism of algebras keeps the class. -/
theorem HasProjectiveClass.map {S : Type*} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]
    (f : R ≃⋆ₐ[ℂ] S) {u : G → unitary R} {u' : G → unitary S}
    {κ : H2 (Rep.trivial ℤ G (Additive Circle))} (hu : HasProjectiveClass u κ)
    (h : ∀ g, (u' g : S) = f (u g : R)) : HasProjectiveClass u' κ := by
  obtain ⟨c, hc, rfl⟩ := hasProjectiveClass_iff.1 hu
  exact hasProjectiveClass_iff.2 ⟨c, fun g k => by rw [h, h, h, ← map_mul, hc, map_smul], rfl⟩

end Representation
