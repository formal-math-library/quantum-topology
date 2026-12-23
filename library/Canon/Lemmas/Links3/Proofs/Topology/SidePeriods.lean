/-
The periods over a side of a torus are the classes that extend over this side.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Basic
import Canon.Lemmas.Links3.Proofs.Topology.TorusPeriods
import Canon.Published3.Topology.ExtendingClasses

/-!
# Periods over a side of a torus

Let the plane cover a torus `T` with the Gaussian integers as deck translations, and let `X` contain
`T`. `LowDimensionalTopology.Tower.sidePeriods` are the pairs of periods of the maps of `T` to the circle that
extend over `X`. They are the official classes that extend over `X`, when a class is given by its
values on the loops in the two coordinate directions of the torus.

## Main definition and result

* `latticeValues`: the values of a class on the two loops.
* `bijOn_latticeValues`: these values match the classes that extend over `X` with the periods over
  `X`, one to one.
-/

open LowDimensionalTopology.Tower Set

noncomputable section

namespace Published3.Links.SidePeriods

open TorusPeriods

variable {E : Type*} [NormedAddCommGroup E] {T X : Set E} {c : C(ℂ, T)}

/-- The values of a class on the loops in the two coordinate directions of a torus. -/
def latticeValues (hc : IsLatticeCover c) (z : ℂ)
    (φ : FundamentalGroup.Concat T (c z) →* Multiplicative ℤ) : ℤ × ℤ :=
  (Multiplicative.toAdd (φ (FundamentalGroup.Concat.mk (latticeLoop hc z 1 0))),
    Multiplicative.toAdd (φ (FundamentalGroup.Concat.mk (latticeLoop hc z 0 1))))

/-- A map to the circle with a continuous angle has the class zero. -/
theorem inducedClassOfMap_eq_one_of_lift {N : Type*} [TopologicalSpace N] {f : C(N, Circle)}
    (h : ∃ g : C(N, ℝ), ∀ x, Circle.exp (2 * Real.pi * g x) = f x) (x : N) :
    Circle.inducedClassOfMap f x = 1 := by
  obtain ⟨g, hg⟩ := h
  obtain rfl : f = Circle.exp.comp ⟨fun x => 2 * Real.pi * g x, by fun_prop⟩ :=
    ContinuousMap.ext fun x => (hg x).symm
  refine MonoidHom.ext fun γ => ?_
  obtain ⟨γ, rfl⟩ : ∃ δ : Path x x, FundamentalGroup.Concat.mk δ = γ := by
    obtain ⟨δ, hδ⟩ := Quotient.exists_rep (FundamentalGroup.toPath γ.unop)
    exact ⟨δ, MulOpposite.unop_injective hδ⟩
  rw [inducedClassOfMap_comp, inducedClassOfMap_eq_one]
  rfl

/-- **The periods over `X` are the classes that extend over `X`.** The classes of the maps of the
torus `T` to the circle that extend over `X` correspond one to one to the periods over `X`, by their
values on the two coordinate loops. -/
theorem bijOn_latticeValues (hc : IsLatticeCover c) (hTX : T ⊆ X) (z : ℂ) :
    BijOn (latticeValues hc z)
      (extendingClasses ⟨inclusion hTX, continuous_inclusion hTX⟩ (c z)) (sidePeriods c X) := by
  classical
  have hp (g : C(T, Circle)) :
      latticeValues hc z (Circle.inducedClassOfMap g (c z)) = periods c g :=
    (periods_eq hc g z).symm
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨F, rfl⟩
    rw [hp]
    refine ⟨fun x => if h : x ∈ X then F ⟨x, h⟩ else 1, _, ?_, fun x => ?_, rfl⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert F.continuous using 1
      ext x
      simp
    · simp [hTX x.2, inclusion]
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ h
    rw [hp, hp] at h
    rw [← div_eq_one, ← inducedClassOfMap_eq_one_of_lift (hc.periods_eq_zero_iff.1
      ((hc.periods_div _ _).trans (sub_eq_zero.2 h))) (c z), div_eq_mul_inv, div_eq_mul_inv,
      inducedClassOfMap_mul, inducedClassOfMap_inv]
  · rintro _ ⟨f, g, hf, hfg, rfl⟩
    refine ⟨_, ⟨⟨X.domRestrict f, hf.domRestrict⟩, rfl⟩, (hp _).trans (congrArg _ ?_)⟩
    exact ContinuousMap.ext fun x => (hfg x).symm

end Published3.Links.SidePeriods
