/-
Periods of maps of a torus to the circle.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Radial
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Periods of maps to the circle

Let the plane cover a space with deck translations by the Gaussian integers.  A map of the space to
the circle lifts to a real function on the plane, which the two unit translations move by two
integers, the periods.  They add under products, and vanish exactly if the map itself lifts.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsLatticeCover`, `LowDimensionalTopology.Tower.IsLatticeCover.exists_of_homeomorph`.
* `LowDimensionalTopology.Tower.periods`, `LowDimensionalTopology.Tower.IsLatticeCover.periods_mul`,
  `LowDimensionalTopology.Tower.IsLatticeCover.periods_eq_zero_iff`.
-/

open Set Complex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X]

/-- Two turns give one point of the circle exactly if they differ by an integer. -/
theorem exp_turn_eq {x y : ℝ} :
    Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y) ↔ ∃ m : ℤ, x = y + m := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (h.trans (by ring))

/-- The plane covers `X`, with the translations by Gaussian integers as deck transformations. -/
structure IsLatticeCover (c : C(ℂ, X)) : Prop where
  surjective : Function.Surjective c
  eq_iff : ∀ z w, c z = c w ↔ ∃ a b : ℤ, z - w = a + b * I

/-- A torus has a lattice cover. -/
theorem IsLatticeCover.exists_of_homeomorph (φ : X ≃ₜ Circle × Circle) :
    ∃ c : C(ℂ, X), IsLatticeCover c := by
  refine ⟨⟨fun z => φ.symm (Circle.exp (2 * Real.pi * z.re), Circle.exp (2 * Real.pi * z.im)),
    by fun_prop⟩, fun x => ?_, fun z w => ?_⟩
  · obtain ⟨a, ha⟩ := Circle.exp_surjective (φ x).1
    obtain ⟨b, hb⟩ := Circle.exp_surjective (φ x).2
    have e : ∀ r : ℝ, 2 * Real.pi * (r / (2 * Real.pi)) = r := fun r => by
      field_simp
    refine ⟨⟨a / (2 * Real.pi), b / (2 * Real.pi)⟩, φ.injective ?_⟩
    simp [e, ha, hb]
  · simp only [ContinuousMap.coe_mk, φ.symm.injective.eq_iff, Prod.mk.injEq, exp_turn_eq]
    constructor
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      exact ⟨a, b, Complex.ext (by simp [ha]) (by simp [hb])⟩
    · rintro ⟨a, b, h⟩
      refine ⟨⟨a, ?_⟩, b, ?_⟩
      · have := congrArg Complex.re h; simp at this; linarith
      · have := congrArg Complex.im h; simp at this; linarith

variable {c : C(ℂ, X)}

/-- `G` lifts `f` with periods `k`. -/
def IsPeriodicLift (c : C(ℂ, X)) (f : C(X, Circle)) (G : C(ℂ, ℝ)) (k : ℤ × ℤ) : Prop :=
  (∀ z, Circle.exp (2 * Real.pi * G z) = f (c z)) ∧
    ∀ z (a b : ℤ), G (z + (a + b * I)) = G z + a * k.1 + b * k.2

/-- An integer-valued continuous function on a preconnected space is constant. -/
theorem eq_of_intValued {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {H : Y → ℝ}
    (hH : Continuous H) (hint : ∀ y, ∃ m : ℤ, H y = m) (y y' : Y) : H y = H y' := by
  obtain ⟨g, hg⟩ : ∃ g : Y → ℤ, ∀ y, H y = g y := ⟨_, fun y => (hint y).choose_spec⟩
  have hgc : Continuous g :=
    Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 (by
      simpa [Function.comp_def, ← hg] using hH)
  rw [hg, hg, PreconnectedSpace.constant inferInstance hgc]

namespace IsLatticeCover

variable (hc : IsLatticeCover c)
include hc

/-- Translations by the lattice change no image. -/
theorem apply_add (z : ℂ) (a b : ℤ) : c (z + (a + b * I)) = c z :=
  (hc.eq_iff _ _).2 ⟨a, b, by ring⟩

/-- Every map to the circle has a periodic lift. -/
theorem exists_periodicLift (f : C(X, Circle)) : ∃ G k, IsPeriodicLift c f G k := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (c 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (f.comp c) 0 e₀ he₀
  let G : C(ℂ, ℝ) := ⟨fun z => L z / (2 * Real.pi), by fun_prop⟩
  have hG : ∀ z, Circle.exp (2 * Real.pi * G z) = f (c z) := fun z => by
    rw [show 2 * Real.pi * G z = L z by simp [G]; field_simp]
    exact congrFun hL z
  have key : ∀ a b : ℤ, ∃ m : ℤ, ∀ z, G (z + (a + b * I)) = G z + m := fun a b => by
    have hint : ∀ z, ∃ m : ℤ, G (z + (a + b * I)) - G z = m := fun z => by
      obtain ⟨m, hm⟩ := exp_turn_eq.1 ((hG (z + (a + b * I))).trans
        ((congrArg f (hc.apply_add z a b)).trans (hG z).symm))
      exact ⟨m, by linarith⟩
    obtain ⟨m, hm⟩ := hint 0
    refine ⟨m, fun z => ?_⟩
    have := eq_of_intValued (by fun_prop) hint z 0
    linarith
  choose k hk using key
  let K : ℤ × ℤ →+ ℤ := AddMonoidHom.mk' (fun p => k p.1 p.2) fun p q => by
    have h1 := hk (p.1 + q.1) (p.2 + q.2) 0
    have h2 := hk p.1 p.2 (0 + (q.1 + q.2 * I))
    have h3 := hk q.1 q.2 0
    rw [show (0 : ℂ) + (q.1 + q.2 * I) + (p.1 + p.2 * I) =
      0 + (((p.1 + q.1 : ℤ) : ℂ) + ((p.2 + q.2 : ℤ) : ℂ) * I) by push_cast; ring, h1, h3] at h2
    show k (p.1 + q.1) (p.2 + q.2) = k p.1 p.2 + k q.1 q.2
    have : (k (p.1 + q.1) (p.2 + q.2) : ℝ) = (k p.1 p.2 : ℝ) + k q.1 q.2 := by linarith
    exact_mod_cast this
  refine ⟨G, (k 1 0, k 0 1), hG, fun z a b => ?_⟩
  have : K (a, b) = a * k 1 0 + b * k 0 1 := by
    rw [show ((a, b) : ℤ × ℤ) = a • (1, 0) + b • (0, 1) by simp, map_add, map_zsmul, map_zsmul]
    rfl
  rw [hk, show k a b = a * k 1 0 + b * k 0 1 from this]
  push_cast
  ring

/-- A continuous function on the plane with the lattice as periods descends. -/
theorem exists_descend [T2Space X] {Y : Type*} [TopologicalSpace Y] (G : C(ℂ, Y))
    (hG : ∀ z w, c z = c w → G z = G w) : ∃ g : C(X, Y), ∀ z, g (c z) = G z := by
  let g : X → Y := fun x => G (Function.surjInv hc.surjective x)
  have hgc : ∀ z, g (c z) = G z := fun z => hG _ _ (Function.surjInv_eq hc.surjective (c z))
  have hK : c '' (Icc 0 1 ×ℂ Icc 0 1) = univ := eq_univ_of_forall fun x => by
    obtain ⟨z, rfl⟩ := hc.surjective x
    refine ⟨z + (((-⌊z.re⌋ : ℤ) : ℂ) + ((-⌊z.im⌋ : ℤ) : ℂ) * I), ?_, hc.apply_add _ _ _⟩
    simp [mem_reProdIm, Int.self_sub_floor, Int.fract_nonneg, (Int.fract_lt_one _).le,
      ← sub_eq_add_neg]
  have hcont : Continuous g := continuousOn_univ.1 (hK ▸ continuousOn_image_of_comp
    (isCompact_Icc.reProdIm isCompact_Icc) c.continuous.continuousOn
      (G.continuous.continuousOn.congr fun z _ => hgc z))
  exact ⟨⟨g, hcont⟩, hgc⟩

omit hc in
/-- All lifts of a map have the same periods. -/
theorem periods_unique {f : C(X, Circle)} {G G' : C(ℂ, ℝ)} {k k' : ℤ × ℤ}
    (h : IsPeriodicLift c f G k) (h' : IsPeriodicLift c f G' k') : k = k' := by
  have hint : ∀ z, ∃ m : ℤ, G z - G' z = m := fun z => by
    obtain ⟨m, hm⟩ := exp_turn_eq.1 ((h.1 z).trans (h'.1 z).symm)
    exact ⟨m, by linarith⟩
  have hd := eq_of_intValued (by fun_prop) hint
  have h1 := hd (0 + (((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I)) 0
  have h2 := hd (0 + (((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * I)) 0
  rw [h.2, h'.2] at h1 h2
  push_cast at h1 h2
  exact Prod.ext (by exact_mod_cast (show (k.1 : ℝ) = k'.1 by linarith))
    (by exact_mod_cast (show (k.2 : ℝ) = k'.2 by linarith))

end IsLatticeCover

open Classical in
/-- The periods of a map to the circle. -/
def periods (c : C(ℂ, X)) (f : C(X, Circle)) : ℤ × ℤ :=
  if h : ∃ G k, IsPeriodicLift c f G k then h.choose_spec.choose else 0

namespace IsLatticeCover

variable (hc : IsLatticeCover c)
include hc

/-- A map has a lift with its periods. -/
theorem exists_lift_periods (f : C(X, Circle)) : ∃ G, IsPeriodicLift c f G (periods c f) := by
  have h := hc.exists_periodicLift f
  exact ⟨h.choose, by rw [periods, dif_pos h]; exact h.choose_spec.choose_spec⟩

/-- A periodic lift shows the periods. -/
theorem periods_eq {f : C(X, Circle)} {G : C(ℂ, ℝ)} {k : ℤ × ℤ} (h : IsPeriodicLift c f G k) :
    periods c f = k :=
  let ⟨_, h'⟩ := hc.exists_lift_periods f; periods_unique h' h

/-- The periods add. -/
theorem periods_mul (f g : C(X, Circle)) : periods c (f * g) = periods c f + periods c g := by
  obtain ⟨F, hF, hF'⟩ := hc.exists_lift_periods f
  obtain ⟨G, hG, hG'⟩ := hc.exists_lift_periods g
  refine hc.periods_eq (G := F + G) ⟨fun z => ?_, fun z a b => ?_⟩
  · simp [mul_add, Circle.exp_add, hF, hG]
  · simp only [ContinuousMap.add_apply, hF', hG', Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

/-- The periods as a homomorphism. -/
theorem exists_periodsHom : ∃ φ : C(X, Circle) →* Multiplicative (ℤ × ℤ),
    ∀ f, φ f = Multiplicative.ofAdd (periods c f) :=
  ⟨MonoidHom.mk' (fun f => Multiplicative.ofAdd (periods c f)) fun f g => by
    rw [hc.periods_mul, ofAdd_add], fun _ => rfl⟩

/-- **Lifting.**  The periods vanish exactly if the map lifts. -/
theorem periods_eq_zero_iff [T2Space X] {f : C(X, Circle)} :
    periods c f = 0 ↔ ∃ g : C(X, ℝ), ∀ x, Circle.exp (2 * Real.pi * g x) = f x := by
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => hc.periods_eq (G := g.comp c)
    ⟨fun z => hg _, fun z a b => ?_⟩⟩
  · obtain ⟨G, hG, hG'⟩ := hc.exists_lift_periods f
    rw [h] at hG'
    have hinv : ∀ z w, c z = c w → G z = G w := fun z w e => by
      obtain ⟨a, b, hab⟩ := (hc.eq_iff z w).1 e
      simpa [← hab] using hG' w a b
    obtain ⟨g, hgc⟩ := hc.exists_descend G hinv
    refine ⟨g, fun x => ?_⟩
    obtain ⟨z, rfl⟩ := hc.surjective x
    rw [hgc, hG]
  · simp [hc.apply_add]

/-- All pairs of integers are periods. -/
theorem exists_periods_eq [T2Space X] (k : ℤ × ℤ) : ∃ f, periods c f = k := by
  let G : C(ℂ, ℝ) := ⟨fun z => z.re * k.1 + z.im * k.2, by fun_prop⟩
  obtain ⟨f, hf⟩ := hc.exists_descend
    ⟨fun z => Circle.exp (2 * Real.pi * G z), by fun_prop⟩ fun z w e => by
      obtain ⟨a, b, hab⟩ := (hc.eq_iff z w).1 e
      refine exp_turn_eq.2 ⟨a * k.1 + b * k.2, ?_⟩
      have hr := congrArg Complex.re hab
      have hi := congrArg Complex.im hab
      simp at hr hi
      simp [G, show z.re = w.re + a by linarith, show z.im = w.im + b by linarith]
      ring
  refine ⟨f, hc.periods_eq (G := G) ⟨fun z => (hf z).symm, fun z a b => ?_⟩⟩
  simp [G]
  ring

end IsLatticeCover

end LowDimensionalTopology.Tower
