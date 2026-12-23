/-
A functional on the skein module of a marked surface which counts the turns of an arc with both
ends at one marked point.
-/
import Canon.Lemmas.Skein.ArcTurnsTriple
import Canon.Lemmas.Skein.RelatorFunctional

/-!
# The turns functional on the skein module of a marked surface

Fix an isolated marked point `x` and a continuous function `g` without zeros on the surface.
A tangle with exactly two ends, both over `x`, has a number of turns with respect to `g`
(`Skein.StatedTangle.IsArcTurns`); its *turns value* is this number, and the turns value of
every other tangle is `0`.  Over a ring where `3 = 0` and at `q = -1` the turns value respects
the relations of the skein module of a marked surface: it is invariant under isotopy and under
adding a trivial loop, it vanishes on a tangle with a trivial arc, and the three values of a
skein triple add up to a multiple of three.  So it induces a linear functional on the skein
module.  It tells apart the two orders of the ends of an arc which goes round a puncture.

## Main definitions and statements

* `Skein.StatedTangle.arcTurnsValue`: the turns value of a tangle.
* `Skein.MullerSkein.arcTurnsFunctional`: the turns functional, and
  `Skein.MullerSkein.arcTurnsFunctional_mk`, its value on the class of a tangle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-! ### The turns value -/

section Value

variable [T2Space S] {T T' : StatedTangle I X L} {g : S → ℂ} {x : S} {N : ℤ}

open Classical in
/-- The *turns value* of a stated boundary tangle, for a function `g` and a point `x` of the
surface: the number of turns of its arc with respect to `g` if the tangle has exactly two ends,
both over `x`, and `0` for every other tangle. -/
def StatedTangle.arcTurnsValue (g : S → ℂ) (x : S) (R : Type*) [CommRing R]
    (T : StatedTangle I X L) : R :=
  if h : ∃ N : ℤ, T.IsArcTurns g x N then (h.choose : R) else 0

/-- The turns value of an arc which makes `N` turns is `N`. -/
theorem StatedTangle.IsArcTurns.arcTurnsValue_eq (hN : T.IsArcTurns g x N) (R : Type*)
    [CommRing R] : T.arcTurnsValue g x R = N := by
  have h : ∃ N : ℤ, T.IsArcTurns g x N := ⟨N, hN⟩
  rw [StatedTangle.arcTurnsValue, dif_pos h, h.choose_spec.unique hN]

omit [T2Space S] in
/-- The turns value of a tangle which has no number of turns is `0`. -/
theorem StatedTangle.arcTurnsValue_of_not (R : Type*) [CommRing R]
    (h : ¬∃ N : ℤ, T.IsArcTurns g x N) : T.arcTurnsValue g x R = 0 :=
  dif_neg h

/-- A tangle has a number of turns exactly when it has two ends over the point `x` and no other
ends, for a continuous function without zeros. -/
theorem StatedTangle.exists_isArcTurns_iff (hg : Continuous g) (hg0 : ∀ z, g z ≠ 0) :
    (∃ N : ℤ, T.IsArcTurns g x N) ↔ ∃ e, T.HasTwoEnds x e :=
  ⟨fun ⟨_, e, _, _, _, hF, _⟩ => ⟨e, hF⟩, fun ⟨_, hF⟩ => hF.exists_isArcTurns hg hg0⟩

/-- **The turns value is an isotopy invariant**, when the point `x` is isolated in the end
locus. -/
theorem StatedTangle.IsotopicB.arcTurnsValue_eq (h : T.IsotopicB T')
    (hx : connectedComponentIn X x = {x}) (hg : Continuous g) (hg0 : ∀ z, g z ≠ 0) (R : Type*)
    [CommRing R] : T.arcTurnsValue g x R = T'.arcTurnsValue g x R := by
  by_cases hN : ∃ N : ℤ, T.IsArcTurns g x N
  · obtain ⟨N, hN⟩ := hN
    rw [hN.arcTurnsValue_eq R, ((h.isArcTurns_iff hx hg hg0).1 hN).arcTurnsValue_eq R]
  · have hN' : ¬∃ N : ℤ, T'.IsArcTurns g x N := fun ⟨N, hN'⟩ =>
      hN ⟨N, (h.isArcTurns_iff hx hg hg0).2 hN'⟩
    rw [StatedTangle.arcTurnsValue_of_not R hN, StatedTangle.arcTurnsValue_of_not R hN']

/-- **The turns value of a tangle with a trivial arc is `0`**, when the point `x` is isolated in
the end locus. -/
theorem StatedTangle.IsContractibleArcUnion.arcTurnsValue_eq_zero
    (h : T.IsContractibleArcUnion T') (hx : connectedComponentIn X x = {x}) (hg : Continuous g)
    (hg0 : ∀ z, g z ≠ 0) (R : Type*) [CommRing R] : T'.arcTurnsValue g x R = 0 := by
  by_cases hN : ∃ N : ℤ, T'.IsArcTurns g x N
  · obtain ⟨N, hN⟩ := hN
    rw [hN.arcTurnsValue_eq R, h.isArcTurns_eq_zero hx hg hg0 hN, Int.cast_zero]
  · exact StatedTangle.arcTurnsValue_of_not R hN

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **The turns value does not see a trivial loop.** -/
theorem StatedTangle.IsTrivialLoopUnion.arcTurnsValue_eq {o : Manifold.Orientation I S}
    (h : StatedTangle.IsTrivialLoopUnion o T T') (hg : Continuous g) (hg0 : ∀ z, g z ≠ 0)
    (R : Type*) [CommRing R] : T'.arcTurnsValue g x R = T.arcTurnsValue g x R := by
  obtain ⟨φ, -, -, hB, hends⟩ := h
  have hiff : (∃ e, T'.HasTwoEnds x e) ↔ ∃ e, T.HasTwoEnds x e :=
    exists_congr fun e => StatedTangle.hasTwoEnds_congr hends
  by_cases hN : ∃ N : ℤ, T.IsArcTurns g x N
  · obtain ⟨N, hN⟩ := hN
    obtain ⟨N', hN'⟩ := (StatedTangle.exists_isArcTurns_iff hg hg0).2
      (hiff.2 ((StatedTangle.exists_isArcTurns_iff hg hg0).1 ⟨N, hN⟩))
    have hsub : T.1.1 ⊆ T'.1.1 := by
      rw [hB]
      exact subset_union_left
    rw [hN.arcTurnsValue_eq R, hN'.arcTurnsValue_eq R, hN.eq_of_subset hN' hsub hends.symm]
  · have hN' : ¬∃ N : ℤ, T'.IsArcTurns g x N := fun hN' =>
      hN ((StatedTangle.exists_isArcTurns_iff hg hg0).2
        (hiff.1 ((StatedTangle.exists_isArcTurns_iff hg hg0).1 hN')))
    rw [StatedTangle.arcTurnsValue_of_not R hN, StatedTangle.arcTurnsValue_of_not R hN']

/-- **The turns values of a skein triple add up to zero**, over a ring where `3 = 0`. -/
theorem StatedTangle.IsSkeinTriple.arcTurnsValue_add {o : Manifold.Orientation I S}
    {Tp T0 Ti : StatedTangle I X L} (h : StatedTangle.IsSkeinTriple o Tp T0 Ti)
    (hg : Continuous g) (hg0 : ∀ z, g z ≠ 0) {R : Type*} [CommRing R] (h3 : (3 : R) = 0) :
    Tp.arcTurnsValue g x R + T0.arcTurnsValue g x R + Ti.arcTurnsValue g x R = 0 := by
  have he0 : Tp.1.2 = T0.1.2 := h.choose_spec.2.2.2.2.2.2.2.1
  have hei : Tp.1.2 = Ti.1.2 := h.choose_spec.2.2.2.2.2.2.2.2
  have hiff0 : (∃ e, Tp.HasTwoEnds x e) ↔ ∃ e, T0.HasTwoEnds x e :=
    exists_congr fun e => StatedTangle.hasTwoEnds_congr he0
  have hiffi : (∃ e, Tp.HasTwoEnds x e) ↔ ∃ e, Ti.HasTwoEnds x e :=
    exists_congr fun e => StatedTangle.hasTwoEnds_congr hei
  have hE : ∀ T : StatedTangle I X L, (∃ N : ℤ, T.IsArcTurns g x N) ↔ ∃ e, T.HasTwoEnds x e :=
    fun _ => StatedTangle.exists_isArcTurns_iff hg hg0
  by_cases hN : ∃ N : ℤ, Tp.IsArcTurns g x N
  · obtain ⟨Np, hNp⟩ := hN
    obtain ⟨N0, hN0⟩ := (hE T0).2 (hiff0.1 ((hE Tp).1 ⟨Np, hNp⟩))
    obtain ⟨Ni, hNi⟩ := (hE Ti).2 (hiffi.1 ((hE Tp).1 ⟨Np, hNp⟩))
    obtain ⟨k, hk⟩ := h.isArcTurns_add hg hg0 hNp hN0 hNi
    rw [hNp.arcTurnsValue_eq R, hN0.arcTurnsValue_eq R, hNi.arcTurnsValue_eq R]
    have hk' : ((Np + N0 + Ni : ℤ) : R) = ((3 * k : ℤ) : R) := congrArg _ hk
    push_cast at hk'
    rw [hk', h3, zero_mul]
  · have hN0 : ¬∃ N : ℤ, T0.IsArcTurns g x N := fun hN0 =>
      hN ((hE Tp).2 (hiff0.2 ((hE T0).1 hN0)))
    have hNi : ¬∃ N : ℤ, Ti.IsArcTurns g x N := fun hNi =>
      hN ((hE Tp).2 (hiffi.2 ((hE Ti).1 hNi)))
    rw [StatedTangle.arcTurnsValue_of_not R hN, StatedTangle.arcTurnsValue_of_not R hN0,
      StatedTangle.arcTurnsValue_of_not R hNi]
    simp

end Value

/-! ### The functional -/

section Functional

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] {g : S → ℂ} {x : S}

/-- The turns value as a function on isotopy classes of stated boundary tangles, for a point
which is isolated in the end locus and a continuous function without zeros. -/
def StatedTangle.arcTurnsWeight (hx : connectedComponentIn X x = {x}) (hg : Continuous g)
    (hg0 : ∀ z, g z ≠ 0) (R : Type*) [CommRing R] : StatedTangle.Class I X L → R :=
  Quot.lift (fun T => T.arcTurnsValue g x R) fun _ _ h => h.arcTurnsValue_eq hx hg hg0 R

namespace MullerSkein

variable (o : Manifold.Orientation I S) {P : Set S} (hx : connectedComponentIn P x = {x})
  (hg : Continuous g) (hg0 : ∀ z, g z ≠ 0) {R : Type*} [CommRing R] {q : Rˣ}

include hx hg hg0 in
/-- Over a ring where `3 = 0`, at `q = -1`, the turns value kills every generator of the
submodule of relations of the skein module of a marked surface. -/
theorem linearCombination_arcTurnsWeight (hq : (q : R) = -1) (h3 : (3 : R) = 0)
    {ρ : StatedTangle.Class I P Unit →₀ R} (hρ : ρ ∈ mullerRelators o P R q) :
    Finsupp.linearCombination R (StatedTangle.arcTurnsWeight hx hg hg0 R) ρ = 0 := by
  have hqi : ((q⁻¹ : Rˣ) : R) = -1 := by
    have hqq : q * q = 1 := by
      ext
      rw [Units.val_mul, hq]
      simp
    rw [inv_eq_of_mul_eq_one_left hqq, hq]
  rcases hρ with (⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩
  · refine (RelatorFunctional.linearCombination_triple _ (Quot.mk _ Tp) (Quot.mk _ T0)
      (Quot.mk _ Ti) _ _).trans ?_
    rw [hq, hqi]
    have := h.arcTurnsValue_add (x := x) hg hg0 h3
    change Tp.arcTurnsValue g x R - -1 * T0.arcTurnsValue g x R -
      -1 * Ti.arcTurnsValue g x R = 0
    linear_combination this
  · refine (linearCombination_single_add_smul _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    rw [hq, hqi]
    have := h.arcTurnsValue_eq (x := x) hg hg0 R
    change T'.arcTurnsValue g x R + (-1 * -1 + -1 * -1) * T.arcTurnsValue g x R = 0
    linear_combination this + T.arcTurnsValue g x R * h3
  · refine (Finsupp.linearCombination_single R
      (v := StatedTangle.arcTurnsWeight hx hg hg0 R) (1 : R) (Quot.mk _ T')).trans ?_
    rw [one_smul]
    exact h.arcTurnsValue_eq_zero hx hg hg0 R

/-- The turns functional on the skein module of a marked surface, over a ring where `3 = 0`, at
`q = -1`, for an isolated marked point `x` and a continuous function `g` without zeros: it sends
the class of a tangle to its turns value. -/
def arcTurnsFunctional (hq : (q : R) = -1) (h3 : (3 : R) = 0) : MullerSkein o P R q →ₗ[R] R :=
  RelatorFunctional.lift (mullerRelators o P R q) (StatedTangle.arcTurnsWeight hx hg hg0 R)
    fun _ hρ => linearCombination_arcTurnsWeight o hx hg hg0 hq h3 hρ

/-- The value of the turns functional on the class of a tangle. -/
theorem arcTurnsFunctional_mk (hq : (q : R) = -1) (h3 : (3 : R) = 0)
    (T : StatedTangle I P Unit) :
    arcTurnsFunctional o hx hg hg0 hq h3 (mk o P R q T) = T.arcTurnsValue g x R := by
  refine (RelatorFunctional.lift_mk_single _ (Quot.mk _ T) 1).trans ?_
  rw [one_mul]
  rfl

end MullerSkein

end Functional

end Skein
