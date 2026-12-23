/-
Basic facts on the values of the sum of Reshetikhin and Turaev of a framed link.
-/
import Canon.WRT.LinkSum
import Canon.Lemmas.WRT.ColouredSum
import Canon.Lemmas.WRT.LinkValue

/-!
# Values of the sum of Reshetikhin and Turaev of a framed link: basic facts

## Main results

* `WRT.IsLinkSum.two_le`, `WRT.isLinkSum_iff_of_two_le`,
  `WRT.isLinkSum_of_isFramedDiagramOfSphere`: the values exist only from level `2` on, where they
  are the coloured brackets of the diagrams of the framed link.
* `WRT.exists_isLinkSum`: every framed link has a value at every level `r ≥ 2`.
* `WRT.isLinkSum_two_iff`, `WRT.isLinkSum_fin_zero_iff`: at level `2`, and for the framed link
  without components, the only value is `1`.
* `WRT.IsLinkSum.of_isotopic`: values pass to isotopic links with the same framings.
* `WRT.IsLinkSum.mem_closure`, `WRT.IsLinkSum.isIntegral`: the values are integer polynomials in
  `A` and `A⁻¹`, hence algebraic integers if `A` is a root of unity.
* `WRT.IsLinkSum.exists_isLinkValue`, `WRT.IsLinkValue.exists_isLinkSum`: the values of the
  invariant of Reshetikhin and Turaev are the values of the sum divided by powers of the coloured
  brackets of the unknots with framing `1` and `-1`.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

open Diagram

variable {n r : ℕ} {A : ℂˣ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {s : ℂ}

/-- The sum of a framed link has values only at the levels `r ≥ 2`. -/
theorem IsLinkSum.two_le (h : IsLinkSum r A L s) : 2 ≤ r :=
  h.1

/-- From level `2` on, the values of the sum of a framed link are the coloured brackets of its
diagrams. -/
theorem isLinkSum_iff_of_two_le (hr : 2 ≤ r) :
    IsLinkSum r A L s ↔ ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.IsFramedDiagramOfSphere o f L ∧ s = colouredSum A (Finset.range (r - 1)) D o f :=
  ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

/-- From level `2` on, the coloured bracket of a diagram of a framed link is a value of the sum of
the framed link. -/
theorem isLinkSum_of_isFramedDiagramOfSphere {D : PD} {o : D.Orientation} {f : D.Component → ℤ}
    (h : D.IsFramedDiagramOfSphere o f L) (hr : 2 ≤ r) :
    IsLinkSum r A L (colouredSum A (Finset.range (r - 1)) D o f) :=
  ⟨hr, D, o, f, h, rfl⟩

variable (A L) in
/-- Every framed link in the 3-sphere has a value of the sum at every level `r ≥ 2`. -/
theorem exists_isLinkSum (hr : 2 ≤ r) : ∃ s, IsLinkSum r A L s := by
  obtain ⟨D, o, f, hf⟩ := exists_isFramedDiagramOfSphere L
  exact ⟨_, isLinkSum_of_isFramedDiagramOfSphere hf hr⟩

/-- At level `2` the only value of the sum of a framed link is `1`. -/
theorem isLinkSum_two_iff : IsLinkSum 2 A L s ↔ s = 1 := by
  rw [isLinkSum_iff_of_two_le le_rfl]
  constructor
  · rintro ⟨D, o, f, -, h⟩
    rw [h]
    exact colouredSum_range_one A D o f
  · intro h
    obtain ⟨D, o, f, hf⟩ := exists_isFramedDiagramOfSphere L
    exact ⟨D, o, f, hf, by rw [h]; exact (colouredSum_range_one A D o f).symm⟩

/-- The only value of the sum of the framed link without components, at every level `r ≥ 2`, is
`1`. -/
theorem isLinkSum_fin_zero_iff
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (hr : 2 ≤ r) :
    IsLinkSum r A L s ↔ s = 1 := by
  have key : ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.IsFramedDiagramOfSphere o f L → colouredSum A (Finset.range (r - 1)) D o f = 1 := by
    rintro D o f ⟨K, P, comp, par, e, -⟩
    have : IsEmpty D.Component := e.isEmpty
    exact colouredSum_of_isEmpty A _ D o f
  rw [isLinkSum_iff_of_two_le hr]
  constructor
  · rintro ⟨D, o, f, hf, hs⟩
    rw [hs, key D o f hf]
  · intro hs
    obtain ⟨D, o, f, hf⟩ := exists_isFramedDiagramOfSphere L
    exact ⟨D, o, f, hf, by rw [hs, key D o f hf]⟩

/-- Values of the sum pass to a framed link with the same framings whose link is isotopic, labels
and directions of the components kept. -/
theorem IsLinkSum.of_isotopic
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsLinkSum r A L s) (hiso : L'.toLink.IsotopicB L.toLink)
    (hfr : L'.framing = L.framing) : IsLinkSum r A L' s := by
  obtain ⟨hr, D, o, f, ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩, hs⟩ := h
  exact ⟨hr, D, o, f, ⟨K, P, comp, par, e, hiso.trans h1, h2, h3, h4,
    fun c => by rw [hfr]; exact h5 c⟩, hs⟩

/-- The values of the sum of a framed link are integer polynomials in `A` and `A⁻¹`. -/
theorem IsLinkSum.mem_closure (h : IsLinkSum r A L s) :
    s ∈ Subring.closure {(A : ℂ), ((A⁻¹ : ℂˣ) : ℂ)} := by
  obtain ⟨-, D, o, f, -, rfl⟩ := h
  exact colouredSum_mem_closure A _ D o f

/-- If `A` is a root of unity, the values of the sum of a framed link are algebraic integers. -/
theorem IsLinkSum.isIntegral (h : IsLinkSum r A L s) {N : ℕ} (hN : 0 < N)
    (hA : (A : ℂ) ^ N = 1) : IsIntegral ℤ s :=
  isIntegral_of_mem_closure A hN hA h.mem_closure

/-- A value of the sum of a framed link, divided by suitable powers of the coloured brackets of the
unknots with framing `1` and `-1`, is a value of the invariant of Reshetikhin and Turaev. -/
theorem IsLinkSum.exists_isLinkValue (h : IsLinkSum r A L s) :
    ∃ p q : ℕ, IsLinkValue r A L
      (s / (colouredStabilizer A (Finset.range (r - 1)) 1 ^ p *
        colouredStabilizer A (Finset.range (r - 1)) (-1) ^ q)) := by
  obtain ⟨hr, D, o, f, hf, rfl⟩ := h
  exact ⟨((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).posInertia,
    ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).negInertia,
    Or.inr ⟨hr, D, o, f, hf, (diagramInvariant_of_ne_one A (by omega) D o f).symm⟩⟩

/-- From level `2` on, a value of the invariant of Reshetikhin and Turaev of a framed link is a
value of its sum divided by powers of the coloured brackets of the unknots with framing `1` and
`-1`. -/
theorem IsLinkValue.exists_isLinkSum {t : ℂ} (h : IsLinkValue r A L t) (hr : 2 ≤ r) :
    ∃ (s : ℂ) (p q : ℕ), IsLinkSum r A L s ∧
      t = s / (colouredStabilizer A (Finset.range (r - 1)) 1 ^ p *
        colouredStabilizer A (Finset.range (r - 1)) (-1) ^ q) := by
  obtain ⟨D, o, f, hf, rfl⟩ := (isLinkValue_iff_of_two_le hr).1 h
  exact ⟨_, _, _, isLinkSum_of_isFramedDiagramOfSphere hf hr,
    diagramInvariant_of_ne_one A (by omega) D o f⟩

end WRT
