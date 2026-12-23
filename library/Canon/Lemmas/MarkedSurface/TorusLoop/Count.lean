/-
Counting the crossings of loops on the torus: a loop of a class that is not primitive has a
crossing.
-/
import Canon.Lemmas.MarkedSurface.TorusLoop.Transport

/-!
# Crossings of loops on the torus

* `MarkedSurface.exists_isCrossing_of_gcd_ne_one`: a loop on the torus that traverses its image
  once and whose class `(a, b) ≠ (0, 0)` is not primitive has a crossing.
* `MarkedSurface.two_le_ncard_isCrossing_wavy`: the wavy loop has at least two crossings.
* `MarkedSurface.isCurveDiagram_meridian`: the circle `Circle × {1}` is a curve diagram without
  crossings.
* `MarkedSurface.loopClass_one_eq_zero_of_snd_eq_one`: a loop in the circle `Circle × {1}` has a
  class of the form `(a, 0)`.
-/

open Set Filter Topology

namespace MarkedSurface

/-- **A loop of a class that is not primitive crosses itself.**  Let the loop `c` on the torus,
of class `(a, b) ≠ (0, 0)`, take distinct parameters to distinct points except at crossings of
the set `C`.  If `a` and `b` are not coprime, then `C` has a crossing. -/
theorem exists_isCrossing_of_gcd_ne_one {C : Set (Circle × Circle)}
    {c : C(Circle, Circle × Circle)}
    (hinj : ∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ C (c ζ)) {a b : ℤ}
    (hclass : Torus.loopClass c = ![a, b]) (hab : a ≠ 0 ∨ b ≠ 0) (hg : Int.gcd a b ≠ 1) :
    ∃ x, IsCrossing ∅ C x := by
  by_contra hcon
  push Not at hcon
  have hi : Function.Injective c := fun ζ ζ' h => (hinj ζ ζ' h).resolve_right (hcon _)
  have hne : Torus.loopClass c ≠ 0 := by
    rw [hclass]
    intro h0
    have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    simp at h1 h2
    rcases hab with h | h
    · exact h h1
    · exact h h2
  have h := Torus.gcd_loopClass_eq_one_of_injective hi hne
  rw [hclass] at h
  exact hg h

/-- The number of crossings of a curve diagram that has a crossing is positive. -/
theorem ncard_isCrossing_pos {S : Type*} [TopologicalSpace S] {C : Set S}
    (hC : IsCurveDiagram ∅ C) {x : S} (hx : IsCrossing ∅ C x) :
    0 < {p : S | IsCrossing ∅ C p}.ncard :=
  (ncard_pos hC.finite_crossings).2 ⟨x, hx⟩

/-- The wavy loop `θ ↦ (exp (2 i θ), exp (i sin (3 θ)))` is a loop `c` on the torus of class
`(2, 0)` that traverses once a curve diagram with at least two crossings. -/
theorem two_le_ncard_isCrossing_wavy :
    ∃ c : C(Circle, Circle × Circle),
      (range c = range fun θ : ℝ => (Circle.exp (2 * θ), Circle.exp (Real.sin (3 * θ)))) ∧
      Torus.loopClass c = ![2, 0] ∧ 2 ≤ {x | IsCrossing ∅ (range c) x}.ncard ∧
      IsCurveDiagram ∅ (range c) ∧
      (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ (range c) (c ζ)) ∧
      ∀ ζ, IsCrossing ∅ (range c) (c ζ) → ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ,
        c ζ ∈ e.source ∧ e (c ζ) = 0 ∧ e '' (range c ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ) := by
  obtain ⟨c, hr, hclass, hX1, hX2, hC, hinj, hst⟩ := exists_loop_wavy
  refine ⟨c, hr, hclass, ?_, hC, hinj, hst⟩
  have hne : ((1 : Circle), (1 : Circle)) ≠ (Circle.exp (2 * Real.pi / 3), 1) := fun h =>
    circle_exp_two_pi_div_three_ne_one (congrArg Prod.fst h).symm
  have hsub : {((1 : Circle), (1 : Circle)), (Circle.exp (2 * Real.pi / 3), 1)} ⊆
      {x | IsCrossing ∅ (range c) x} := by
    rintro x (rfl | rfl)
    · exact hX1
    · exact hX2
  have h2 := ncard_le_ncard hsub hC.finite_crossings
  rwa [ncard_pair hne] at h2

/-- The image of the loop `ζ ↦ (ζ, 1)` is the circle `Circle × {1}`. -/
theorem range_powerLoop_one_zero :
    range (Torus.powerLoop 1 0) = (univ : Set Circle) ×ˢ ({1} : Set Circle) := by
  ext x
  constructor
  · rintro ⟨ζ, rfl⟩
    exact ⟨mem_univ _, by simp [Torus.powerLoop_apply]⟩
  · rintro ⟨-, h2⟩
    exact ⟨x.1, Prod.ext (zpow_one _) ((zpow_zero _).trans (mem_singleton_iff.1 h2).symm)⟩

/-- The circle `Circle × {1}` of the torus is a curve diagram without crossings, the image of
the injective loop `ζ ↦ (ζ, 1)`. -/
theorem isCurveDiagram_meridian :
    IsCurveDiagram ∅ ((univ : Set Circle) ×ˢ ({1} : Set Circle)) ∧
      Function.Injective (Torus.powerLoop 1 0) ∧
      ∀ x, ¬ IsCrossing ∅ ((univ : Set Circle) ×ˢ ({1} : Set Circle)) x := by
  have h := isCurveDiagram_range_powerLoop (p := 1) (q := 0) (by simp)
  rwa [range_powerLoop_one_zero] at h

/-- A loop on the torus in the circle `Circle × {1}` has a class of the form `(a, 0)`. -/
theorem loopClass_one_eq_zero_of_snd_eq_one {c : C(Circle, Circle × Circle)}
    (h : ∀ ζ, (c ζ).2 = 1) : Torus.loopClass c 1 = 0 := by
  have e : ContinuousMap.snd.comp c = ContinuousMap.const Circle (1 : Circle) := by
    ext1 ζ
    exact h ζ
  rw [Torus.loopClass_one, e, Circle.degree_const]

end MarkedSurface
