/-
Annuli on which a circle-valued map of the ambient space has non-zero degree are π₁-injective.
-/
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.Pi1Injective
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.TietzeExtension

/-!
# Annuli detected by a circle-valued map

Let `j : S¹ × [0, 1] → M` be an embedding of the annulus into a space `M`, and let
`ρ : M → S¹` be a continuous map whose restriction to the annulus is `(z, u) ↦ zⁿ g(u)` with
`n ≠ 0`.  Then the inclusion of the annulus is injective on fundamental groups: a loop on the
annulus that bounds a singular disc of `M` bounds one in the annulus.

The boundary loop is `z ↦ j (a z, u z)`.  The map `ρ` extends `aⁿ · (g ∘ u)` over the disc, and
both `ρ` on the disc and `g` on the interval lift to the real line along the covering
`Circle.exp`; so `aⁿ = exp ∘ Λ` for a real function `Λ` on the circle.  Then `a · exp (-Λ / n)`
takes its values in the `n`-th roots of unity, a finite set, and is constant on the connected
circle: `a = ω₀ · exp (Λ / n)`.  Tietze's theorem extends `Λ` and `u` over the disc, and with them
the loop, inside the annulus.

## Main statements

* `Manifold3.exists_lift_circle`, `Manifold3.exists_lift_circle_closedBall`,
  `Manifold3.exists_lift_circle_unitInterval`: continuous maps to the circle from a simply
  connected, locally path connected space, from the closed disc and from the unit interval lift
  to the real line.
* `Manifold3.finite_setOf_zpow_eq_one`: the circle has finitely many `n`-th roots of unity.
* `Manifold3.exists_extension_range_of_circle_map`: on an embedded annulus with a circle-valued
  map of non-zero degree, a loop that bounds a singular disc of the space bounds one in the
  annulus.
* `Manifold3.isPi1Injective_range_of_circle_map`: such an annulus is π₁-injective.
-/

open Set Metric Topology unitInterval

namespace Manifold3

section Lifts

/-- A continuous map from a simply connected, locally path connected space to the circle lifts
to the real line along `Circle.exp`. -/
theorem exists_lift_circle {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, Circle)) :
    ∃ θ : C(A, ℝ), ∀ a, Circle.exp (θ a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f a₀ e₀ he₀
  exact ⟨F, fun a => congrFun hF a⟩

/-- A continuous map from the closed unit disc of `ℂ` to the circle lifts to the real line along
`Circle.exp`. -/
theorem exists_lift_circle_closedBall (f : C(closedBall (0 : ℂ) 1, Circle)) :
    ∃ θ : C(closedBall (0 : ℂ) 1, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  have hr : Continuous fun z : ℂ =>
      (⟨CircleLog.retract z, CircleLog.retract_mem z⟩ : closedBall (0 : ℂ) 1) :=
    CircleLog.continuous_retract.subtype_mk _
  obtain ⟨θ, hθ⟩ := exists_lift_circle (f.comp ⟨_, hr⟩)
  refine ⟨θ.comp ⟨Subtype.val, continuous_subtype_val⟩, fun x => ?_⟩
  have h : Circle.exp (θ (x : ℂ)) = f ⟨CircleLog.retract x, CircleLog.retract_mem x⟩ := hθ x
  have hx : (⟨CircleLog.retract x, CircleLog.retract_mem x⟩ : closedBall (0 : ℂ) 1) = x :=
    Subtype.ext (CircleLog.retract_of_mem x.2)
  rw [hx] at h
  exact h

/-- A continuous map from the unit interval to the circle lifts to the real line along
`Circle.exp`; the lift is given on the whole line. -/
theorem exists_lift_circle_unitInterval (g : C(I, Circle)) :
    ∃ γ : C(ℝ, ℝ), ∀ u : I, Circle.exp (γ u) = g u := by
  obtain ⟨γ, hγ⟩ := exists_lift_circle
    (g.comp ⟨projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩)
  refine ⟨γ, fun u => ?_⟩
  have h : Circle.exp (γ (u : ℝ)) = g (projIcc (0 : ℝ) 1 zero_le_one (u : ℝ)) := hγ u
  rw [projIcc_val] at h
  exact h

end Lifts

/-- For `n ≠ 0` the circle has only finitely many elements `w` with `w ^ n = 1`. -/
theorem finite_setOf_zpow_eq_one {n : ℤ} (hn : n ≠ 0) : {w : Circle | w ^ n = 1}.Finite := by
  have hk : 0 < n.natAbs := Int.natAbs_pos.2 hn
  have hsub : {w : Circle | w ^ n = 1} ⊆
      (fun w : Circle => (w : ℂ)) ⁻¹' (Polynomial.nthRootsFinset n.natAbs (1 : ℂ) : Set ℂ) := by
    intro w hw
    have hw1 : w ^ n = 1 := hw
    have hw' : w ^ n.natAbs = 1 := by
      rcases Int.natAbs_eq n with h | h
      · rw [← zpow_natCast, ← h]
        exact hw1
      · rw [← zpow_natCast, ← inv_inj, ← zpow_neg, ← h, inv_one]
        exact hw1
    rw [mem_preimage, Finset.mem_coe, Polynomial.mem_nthRootsFinset hk, ← Circle.coe_pow, hw',
      Circle.coe_one]
  exact ((Polynomial.nthRootsFinset n.natAbs (1 : ℂ)).finite_toSet.preimage
    Circle.coe_injective.injOn).subset hsub

variable {M : Type*} [TopologicalSpace M]

/-- Let `j (S¹ × [0, 1])` be an embedded annulus in a space `M`, and let `ρ : M → S¹` be a
continuous map that restricts on it to `(z, u) ↦ z ^ n * g u` with `n ≠ 0`.  Then a loop on the
annulus that bounds a singular disc in `M` bounds a singular disc in the annulus: a continuous
map `d` of the closed disc into `M` that carries the boundary circle into the annulus can be
replaced by a continuous map into the annulus with the same values on the circle.  The loop has
degree zero around the annulus, because `ρ` extends its `n`-th power, up to the factor `g`, over
the disc. -/
theorem exists_extension_range_of_circle_map {j : Circle × I → M} (hj : IsEmbedding j)
    (ρ : C(M, Circle)) {n : ℤ} (hn : n ≠ 0) (g : C(I, Circle))
    (hρ : ∀ (z : Circle) (u : I), ρ (j (z, u)) = z ^ n * g u)
    (d : closedBall (0 : ℂ) 1 → M) (hd : Continuous d)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ range j) :
    ∃ g' : closedBall (0 : ℂ) 1 → M, Continuous g' ∧ range g' ⊆ range j ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g' z = d z := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  -- the boundary circle `T` of the disc, and the loop as a map into `S¹ × [0, 1]`
  have hTS : ∀ z : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}, d z ∈ range j := fun z =>
    hb z z.2
  let y : C({z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}, Circle × I) :=
    ⟨fun z => hj.toHomeomorph.symm ⟨d z, hTS z⟩,
      hj.toHomeomorph.symm.continuous.comp
        ((hd.comp continuous_subtype_val).subtype_mk _)⟩
  have hy : ∀ z, j (y z) = d z := fun z =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨d z, hTS z⟩)
  -- lifts of `ρ ∘ d` and of `g`
  obtain ⟨θ, hθ⟩ := exists_lift_circle_closedBall (ρ.comp ⟨d, hd⟩)
  obtain ⟨γ, hγ⟩ := exists_lift_circle_unitInterval g
  let Λ : C({z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}, ℝ) :=
    ⟨fun z => θ z - γ ((y z).2 : ℝ), by fun_prop⟩
  have hpow : ∀ z, (y z).1 ^ n = Circle.exp (Λ z) := fun z => by
    have h1 := hρ (y z).1 (y z).2
    rw [Prod.mk.eta, hy z] at h1
    have h2 : Circle.exp (θ z) = ρ (d z) := hθ z
    change (y z).1 ^ n = Circle.exp (θ z - γ ((y z).2 : ℝ))
    rw [Circle.exp_sub, h2, hγ, h1, mul_div_cancel_right]
  -- the quotient of the loop by `exp (Λ / n)` is a root of unity, hence constant
  have hφ : ∀ z, ((y z).1 * Circle.exp (-(Λ z) / n)) ^ n = 1 := fun z => by
    rw [mul_zpow, hpow, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    have h0 : Λ z + n * (-(Λ z) / n) = 0 := by
      field_simp
      ring
    rw [h0, Circle.exp_zero]
  let κ : ℝ → {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := fun t =>
    ⟨⟨(Circle.exp t : ℂ), by simp⟩, by simp⟩
  have hκ : Continuous κ :=
    ((continuous_subtype_val.comp Circle.exp.continuous).subtype_mk _).subtype_mk _
  have hκs : Function.Surjective κ := fun z => by
    have hz : ((z : closedBall (0 : ℂ) 1) : ℂ) ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 z.2
    obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨_, hz⟩
    refine ⟨t, Subtype.ext (Subtype.ext ?_)⟩
    exact congrArg (fun w : Circle => (w : ℂ)) ht
  have hcont : Continuous fun t : ℝ => (y (κ t)).1 * Circle.exp (-(Λ (κ t)) / n) := by
    fun_prop
  have hconst : ∀ z, (y z).1 * Circle.exp (-(Λ z) / n) =
      (y (κ 0)).1 * Circle.exp (-(Λ (κ 0)) / n) := fun z => by
    obtain ⟨t, rfl⟩ := hκs z
    exact isPreconnected_univ.constant_of_mapsTo (finite_setOf_zpow_eq_one hn).isDiscrete
      hcont.continuousOn (fun s _ => hφ (κ s)) (mem_univ t) (mem_univ 0)
  have hω : ∀ z, (y z).1 = (y (κ 0)).1 * Circle.exp (-(Λ (κ 0)) / n) * Circle.exp (Λ z / n) :=
    fun z => by
      rw [← hconst z, mul_assoc, ← Circle.exp_add]
      have h0 : -(Λ z) / n + Λ z / n = 0 := by ring
      rw [h0, Circle.exp_zero, mul_one]
  -- extend `Λ` and the interval coordinate over the disc
  have hTc : IsClosed {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  obtain ⟨Λ', hΛ'⟩ := ContinuousMap.exists_restrict_eq hTc Λ
  obtain ⟨U', hU'mem, hU'⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    (⟨fun z => ((y z).2 : ℝ), by fun_prop⟩ :
      C({z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}, ℝ)) (t := Icc 0 1) (fun z => (y z).2.2)
    ⟨0, by simp⟩ hTc
  refine ⟨fun w => j ((y (κ 0)).1 * Circle.exp (-(Λ (κ 0)) / n) * Circle.exp (Λ' w / n),
    ⟨U' w, hU'mem w⟩), ?_, ?_, fun z hz => ?_⟩
  · exact hj.continuous.comp (Continuous.prodMk (by fun_prop) (U'.continuous.subtype_mk _))
  · rintro _ ⟨w, rfl⟩
    exact mem_range_self _
  · have h1 : Λ' z = Λ ⟨z, hz⟩ := by
      rw [← hΛ']
      rfl
    have h2 : U' z = ((y ⟨z, hz⟩).2 : ℝ) := by
      have := congrArg (fun f : C({z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}, ℝ) => f ⟨z, hz⟩) hU'
      exact this
    have h3 : (⟨U' z, hU'mem z⟩ : I) = (y ⟨z, hz⟩).2 := Subtype.ext h2
    change j (_, (⟨U' z, hU'mem z⟩ : I)) = d z
    rw [h3, h1, ← hω ⟨z, hz⟩, Prod.mk.eta]
    exact hy ⟨z, hz⟩

/-- An embedded annulus `j (S¹ × [0, 1])` in a space `M` is π₁-injective if some continuous map
`ρ : M → S¹` restricts on it to `(z, u) ↦ z ^ n * g u` with `n ≠ 0`. -/
theorem isPi1Injective_range_of_circle_map {j : Circle × I → M} (hj : IsEmbedding j)
    (ρ : C(M, Circle)) {n : ℤ} (hn : n ≠ 0) (g : C(I, Circle))
    (hρ : ∀ (z : Circle) (u : I), ρ (j (z, u)) = z ^ n * g u) :
    IsPi1Injective (range j) :=
  isPi1Injective_of_forall_exists_extension
    (exists_extension_range_of_circle_map hj ρ hn g hρ)

end Manifold3
