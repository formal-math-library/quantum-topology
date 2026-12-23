/-
Basic facts on the values of the invariant of Witten, Reshetikhin and Turaev of framed links and
of 3-manifolds.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.WRT.FramedDiagramExists
import Canon.WRT.Invariant

/-!
# Values of the invariant of Witten, Reshetikhin and Turaev: basic facts

## Main results

* `WRT.diagramInvariant_of_isEmpty`, `WRT.diagramInvariant_two`: the surgery formula gives `1` on
  the empty diagram, and on every framed diagram at level `2`.
* `WRT.isLinkValue_one_iff`, `WRT.isLinkValue_two_iff`, `WRT.not_isLinkValue_zero`: at the levels
  `1` and `2` the only value of a framed link is `1`; at level `0` there is none.
* `WRT.isLinkValue_of_isFramedDiagramOfSphere`, `WRT.isLinkValue_iff_of_two_le`: from level `2` on
  the values are the numbers given by the surgery formula on the diagrams of the framed link.
* `WRT.exists_isFramedDiagramOfSphere`, `WRT.exists_isLinkValue`: every framed link in the
  3-sphere has a diagram, hence a value at every level `r ≥ 1`.
* `WRT.isLinkValue_fin_zero_iff`: the only value of the framed link without components is `1`.
* `WRT.IsLinkValue.of_isotopic`: values pass to isotopic links with the same framings.
* `WRT.isValue_sphere_one`: the 3-sphere has the value `1` at every level `r ≥ 1`.
* `WRT.isValue_one_iff`, `WRT.isValue_two_iff`, `WRT.not_isValue_zero`,
  `WRT.isValue_iff_isSurgeryDiagram`: the values of a manifold at the levels `0`, `1`, `2`, and in
  terms of surgery diagrams.
* `WRT.IsValue.of_diffeomorphic`: values pass along orientation-preserving diffeomorphisms.
* `WRT.not_isValue_of_isEmpty`, `WRT.not_isValue_of_noncompactSpace`: a manifold that is empty or
  not compact has no value.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

open Diagram

section Formula

variable {K : Type*} [Field K]

/-- At level `1` the surgery formula gives `1` on every framed diagram. -/
theorem diagramInvariant_one (A : Kˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ) :
    diagramInvariant A 1 D o f = 1 :=
  if_pos rfl

/-- At a level `r ≠ 1` the surgery formula is the quotient of the coloured bracket of the framed
diagram by the powers of the coloured brackets of the unknots with framing `1` and `-1`. -/
theorem diagramInvariant_of_ne_one (A : Kˣ) {r : ℕ} (hr : r ≠ 1) (D : PD) (o : D.Orientation)
    (f : D.Component → ℤ) :
    diagramInvariant A r D o f = colouredSum A (Finset.range (r - 1)) D o f /
      (colouredStabilizer A (Finset.range (r - 1)) 1 ^
          ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).posInertia *
        colouredStabilizer A (Finset.range (r - 1)) (-1) ^
          ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).negInertia) :=
  if_neg hr

/-- The surgery formula gives `1` on a diagram without components. -/
theorem diagramInvariant_of_isEmpty (A : Kˣ) (r : ℕ) (D : PD) (o : D.Orientation)
    (f : D.Component → ℤ) [IsEmpty D.Component] : diagramInvariant A r D o f = 1 := by
  have h0 : D.numCrossings = 0 := by
    by_contra h
    exact isEmptyElim (D.componentOf ((⟨0, by omega⟩ : Fin D.numCrossings), 0))
  by_cases hr : r = 1
  · rw [hr, diagramInvariant_one]
  rw [diagramInvariant_of_ne_one A hr]
  unfold framedLinkingMatrix colouredSum
  rw [D.posInertia_of_numCrossings_eq_zero o h0, D.negInertia_of_numCrossings_eq_zero o h0,
    LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D h0]
  simp

/-- At level `2` the surgery formula gives `1` on every framed diagram. -/
theorem diagramInvariant_two (A : Kˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ) :
    diagramInvariant A 2 D o f = 1 := by
  have e : (2 - 1 : ℕ) = 1 := rfl
  have hc : ∀ k : ℤ, twistedColor A (Finset.range (2 - 1)) k = 1 := by
    intro k
    rw [e]
    simp [twistedColor, twistFactor]
  have hs : ∀ k : ℤ, colouredStabilizer A (Finset.range (2 - 1)) k = 1 := by
    intro k
    unfold colouredStabilizer
    rw [hc, Polynomial.eval_one]
  have hsum : colouredSum A (Finset.range (2 - 1)) D o f = 1 := by
    unfold colouredSum LinkPoly.multiBracketAt
    simp only [hc]
    exact LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_one A D
  rw [diagramInvariant_of_ne_one A (by norm_num), hsum, hs, hs]
  simp

end Formula

section Link

variable {n r : ℕ} {A : ℂˣ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {t : ℂ}

/-- At level `1` the only value of a framed link is `1`. -/
theorem isLinkValue_one_iff : IsLinkValue 1 A L t ↔ t = 1 := by
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · omega
  · exact fun h => Or.inl ⟨rfl, h⟩

/-- At level `0` a framed link has no value. -/
theorem not_isLinkValue_zero : ¬ IsLinkValue 0 A L t := by
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega

/-- A framed link has values only at the levels `r ≥ 1`. -/
theorem IsLinkValue.one_le (h : IsLinkValue r A L t) : 1 ≤ r := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- From level `2` on, the values of a framed link are the numbers given by the surgery formula
on its diagrams. -/
theorem isLinkValue_iff_of_two_le (hr : 2 ≤ r) :
    IsLinkValue r A L t ↔ ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.IsFramedDiagramOfSphere o f L ∧ t = diagramInvariant A r D o f := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · omega
    · exact h
  · exact fun h => Or.inr ⟨hr, h⟩

/-- From level `2` on, the number given by the surgery formula on a diagram of a framed link is a
value of the framed link. -/
theorem isLinkValue_of_isFramedDiagramOfSphere {D : PD} {o : D.Orientation} {f : D.Component → ℤ}
    (h : D.IsFramedDiagramOfSphere o f L) (hr : 2 ≤ r) :
    IsLinkValue r A L (diagramInvariant A r D o f) :=
  Or.inr ⟨hr, D, o, f, h, rfl⟩

variable (A L) in
/-- Every framed link in the 3-sphere has a value at every level `r ≥ 1`. -/
theorem exists_isLinkValue (hr : 1 ≤ r) : ∃ t, IsLinkValue r A L t := by
  rcases Nat.lt_or_ge r 2 with h | h
  · have h1 : r = 1 := by omega
    exact ⟨1, Or.inl ⟨h1, rfl⟩⟩
  · obtain ⟨D, o, f, hf⟩ := exists_isFramedDiagramOfSphere L
    exact ⟨_, isLinkValue_of_isFramedDiagramOfSphere hf h⟩

/-- At level `2` the only value of a framed link is `1`. -/
theorem isLinkValue_two_iff : IsLinkValue 2 A L t ↔ t = 1 := by
  rw [isLinkValue_iff_of_two_le le_rfl]
  constructor
  · rintro ⟨D, o, f, -, h⟩
    rw [h, diagramInvariant_two]
  · intro h
    obtain ⟨D, o, f, hf⟩ := exists_isFramedDiagramOfSphere L
    exact ⟨D, o, f, hf, by rw [h, diagramInvariant_two]⟩

/-- The only value of the framed link without components, at every level `r ≥ 1`, is `1`. -/
theorem isLinkValue_fin_zero_iff
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (hr : 1 ≤ r) :
    IsLinkValue r A L t ↔ t = 1 := by
  have key : ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.IsFramedDiagramOfSphere o f L → diagramInvariant A r D o f = 1 := by
    rintro D o f ⟨K, P, comp, par, e, -⟩
    have : IsEmpty D.Component := e.isEmpty
    exact diagramInvariant_of_isEmpty A r D o f
  rcases Nat.lt_or_ge r 2 with h | h
  · have h1 : r = 1 := by omega
    subst h1
    exact isLinkValue_one_iff
  · rw [isLinkValue_iff_of_two_le h]
    constructor
    · rintro ⟨D, o, f, hf, ht⟩
      rw [ht, key D o f hf]
    · intro ht
      obtain ⟨D, o, f, hf⟩ := exists_isFramedDiagramOfSphere L
      exact ⟨D, o, f, hf, by rw [ht, key D o f hf]⟩

/-- Values pass to a framed link with the same framings whose link is isotopic, labels and
directions of the components kept. -/
theorem IsLinkValue.of_isotopic
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsLinkValue r A L t) (hiso : L'.toLink.IsotopicB L.toLink)
    (hfr : L'.framing = L.framing) : IsLinkValue r A L' t := by
  rcases h with h | ⟨hr, D, o, f, ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩, ht⟩
  · exact Or.inl h
  · exact Or.inr ⟨hr, D, o, f, ⟨K, P, comp, par, e, hiso.trans h1, h2, h3, h4,
      fun s => by rw [hfr]; exact h5 s⟩, ht⟩

end Link

section Manifold

variable {r : ℕ} {A : ℂˣ} {t : ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- A value of a framed link is a value of every oriented manifold obtained by surgery on it. -/
theorem isValue_of_isSurgery {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : Kirby.IsSurgery L M o) (h : IsLinkValue r A L t) : IsValue r A M o t :=
  ⟨n, L, hL, h⟩

/-- A manifold with a value is obtained by surgery on a framed link in the 3-sphere. -/
theorem IsValue.exists_isSurgery (h : IsValue r A M o t) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M o := by
  obtain ⟨n, L, hL, -⟩ := h
  exact ⟨n, L, hL⟩

/-- A manifold obtained by surgery on a framed link has a value at every level `r ≥ 1`. -/
theorem exists_isValue_of_isSurgery {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : Kirby.IsSurgery L M o) (A : ℂˣ) (hr : 1 ≤ r) : ∃ t, IsValue r A M o t := by
  obtain ⟨t, ht⟩ := exists_isLinkValue A L hr
  exact ⟨t, isValue_of_isSurgery hL ht⟩

/-- At level `0` a manifold has no value. -/
theorem not_isValue_zero : ¬ IsValue 0 A M o t := by
  rintro ⟨n, L, -, h⟩
  exact not_isLinkValue_zero h

/-- At level `1` the only value of a manifold obtained by surgery on a framed link is `1`. -/
theorem isValue_one_iff :
    IsValue 1 A M o t ↔ t = 1 ∧
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.IsSurgery L M o := by
  constructor
  · rintro ⟨n, L, hL, h⟩
    exact ⟨isLinkValue_one_iff.1 h, n, L, hL⟩
  · rintro ⟨ht, n, L, hL⟩
    exact ⟨n, L, hL, isLinkValue_one_iff.2 ht⟩

/-- At level `2` the only value of a manifold obtained by surgery on a framed link is `1`. -/
theorem isValue_two_iff :
    IsValue 2 A M o t ↔ t = 1 ∧
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.IsSurgery L M o := by
  constructor
  · rintro ⟨n, L, hL, h⟩
    exact ⟨isLinkValue_two_iff.1 h, n, L, hL⟩
  · rintro ⟨ht, n, L, hL⟩
    exact ⟨n, L, hL, isLinkValue_two_iff.2 ht⟩

/-- From level `2` on, the values of a manifold are the numbers given by the surgery formula on
its surgery diagrams. -/
theorem isValue_iff_isSurgeryDiagram (hr : 2 ≤ r) :
    IsValue r A M o t ↔ ∃ (D : PD) (oD : D.Orientation) (f : D.Component → ℤ),
      IsSurgeryDiagram D oD f M o ∧ t = diagramInvariant A r D oD f := by
  constructor
  · rintro ⟨n, L, hL, h⟩
    obtain ⟨D, oD, f, hf, ht⟩ := (isLinkValue_iff_of_two_le hr).1 h
    exact ⟨D, oD, f, ⟨n, L, hf, hL⟩, ht⟩
  · rintro ⟨D, oD, f, ⟨n, L, hf, hL⟩, ht⟩
    exact ⟨n, L, hL, (isLinkValue_iff_of_two_le hr).2 ⟨D, oD, f, hf, ht⟩⟩

/-- Values pass along orientation-preserving diffeomorphisms. -/
theorem IsValue.of_diffeomorphic [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : Manifold.Orientation I' M'} (h : IsValue r A M o t) (hd : o.Diffeomorphic o') :
    IsValue r A M' o' t := by
  obtain ⟨n, L, hL, hv⟩ := h
  exact ⟨n, L, hL.of_diffeomorphic hd, hv⟩

/-- An empty manifold has no value. -/
theorem not_isValue_of_isEmpty [IsEmpty M] : ¬ IsValue r A M o t := by
  rintro ⟨n, L, hL, -⟩
  exact Kirby.not_isSurgery_of_isEmpty hL

/-- A manifold that is not compact has no value. -/
theorem not_isValue_of_noncompactSpace [NoncompactSpace M] : ¬ IsValue r A M o t := by
  rintro ⟨n, L, hL, -⟩
  exact Kirby.not_isSurgery_of_noncompactSpace hL

/-- The 3-sphere, with its standard orientation, has the value `1` at every level `r ≥ 1`. -/
theorem isValue_sphere_one (r : ℕ) (A : ℂˣ) (hr : 1 ≤ r) :
    IsValue r A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 :=
  isValue_of_isSurgery (L := ⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩)
    (Kirby.isSurgery_sphere_of_fin_zero _) ((isLinkValue_fin_zero_iff hr).2 rfl)

end Manifold

end WRT
