import Canon.Other.Proofs.KnotPolynomial.Conway
import Canon.Other.Proofs.KnotPolynomial.Homfly
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumExists
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Moves

/-!
# Skein invariants of link types

Two diagrams of one link are Reidemeister equivalent, so the skein value of a diagram depends on
the link type alone. For `z μ = v⁻¹ - v` it then gives a HOMFLY-PT invariant with the
value `μ ^ (c - 1)` on trivial links of `c` components, and in particular a Conway invariant.
-/

noncomputable section

namespace Canon

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R}

/-- The round circle is a diagram of every unknot, whatever its direction. -/
lemma represents_circles_of_isUnknot {L : Link} (h : L.IsUnknot) :
    (LinkDiagram.circles 1).Represents L :=
  (LinkDiagram.represents_iff_of_isIsotopic
    (Knot.isIsotopic_circle_of_isUnknot (U := ⟨L, h.isKnot⟩) h)).2
    (KnotExample.circles_isProjectionOf_unlink 1).represents

section

variable {g : ℕ → R} (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)

/-- All diagrams of a link have the same skein value. -/
lemma skeinValue_eq_of_represents {L : Link} {D D' : LinkDiagram} (h : D.Represents L)
    (h' : D'.Represents L) : D.skeinValue hg = D'.skeinValue hg :=
  (LinkDiagram.skeinValue_eq_of_reidemeisterEquiv hg
    (h.reidemeisterEquiv h' (Link.isIsotopic_refl L))).2 h.isPlanar

/-- For `g 1 = 1` the skein value of diagrams is a HOMFLY-PT invariant of links. -/
theorem exists_isHomflyInvariant_skeinValue (h1 : g 1 = 1) :
    ∃ P, IsHomflyInvariant v z P ∧ ∀ (L : Link) (h : L.numComponents ≠ 0) (D : LinkDiagram),
      D.Represents L → P (.of L h) = D.skeinValue hg := by
  choose D hD using Link.exists_represents
  let f : LinkType → R := Quotient.lift (fun L => (D L).skeinValue hg) fun L L' h =>
    skeinValue_eq_of_represents hg (hD L) ((LinkDiagram.represents_iff_of_isIsotopic h).2 (hD L'))
  have hf : ∀ (L : Link) (h : L.numComponents ≠ 0) (D' : LinkDiagram), D'.Represents L →
      f (Subtype.val (NonemptyLinkType.of L h)) = D'.skeinValue hg := fun L _ _ hD' =>
    skeinValue_eq_of_represents hg (hD L) hD'
  refine ⟨fun T => f (Subtype.val T), ⟨fun L h hL => ?_, fun Lp Lm L₀ hp hm h₀ ht => ?_⟩, hf⟩
  · show f (Subtype.val (NonemptyLinkType.of L h)) = 1
    rw [hf L h _ (represents_circles_of_isUnknot hL),
      LinkDiagram.skeinValue_of_numCrossings_eq_zero hg rfl]
    exact h1
  · obtain ⟨Dp, Dm, D₀, ⟨c, hc, hmIso, h₀Iso⟩, hrp, hrm, hr₀⟩ := ht
    show (↑v⁻¹ : R) * f (Subtype.val (NonemptyLinkType.of Lp hp)) -
        (v : R) * f (Subtype.val (NonemptyLinkType.of Lm hm)) =
      z * f (Subtype.val (NonemptyLinkType.of L₀ h₀))
    rw [hf Lp hp _ hrp, hf Lm hm _ hrm, hf L₀ h₀ _ hr₀,
      LinkDiagram.skeinValue_eq_of_isIso hg hmIso hrm.isPlanar,
      LinkDiagram.skeinValue_eq_of_isIso hg h₀Iso hr₀.isPlanar]
    exact Dp.skeinValue_skein hg c hrp.isPlanar (h₀Iso.toUnoriented.isPlanar_iff.1 hr₀.isPlanar) hc

end

/-- HOMFLY-PT invariants exist for all parameters with a value on the two-component unlink. -/
theorem exists_isHomflyInvariant {μ : R} (hμ : z * μ = (↑v⁻¹ : R) - v) :
    ∃ P, IsHomflyInvariant v z P := by
  have hg : ∀ c, 1 ≤ c → z * μ ^ (c + 1 - 1) = ((↑v⁻¹ : R) - v) * μ ^ (c - 1) := fun c hc => by
    rw [show c + 1 - 1 = c - 1 + 1 by omega, pow_succ', ← mul_assoc, hμ]
  obtain ⟨P, hP, -⟩ :=
    exists_isHomflyInvariant_skeinValue (g := fun c => μ ^ (c - 1)) hg (pow_zero μ)
  exact ⟨P, hP⟩

/-- A Conway invariant exists. -/
theorem exists_isConwayInvariant : ∃ C, IsConwayInvariant C := by
  obtain ⟨P, hP⟩ := exists_isHomflyInvariant (v := 1)
    (z := (Polynomial.X : Polynomial ℤ)) (μ := 0) (by simp)
  exact ⟨P, hP.unknot, fun Lp Lm L₀ hp hm h₀ ht => by simpa using hP.skein Lp Lm L₀ hp hm h₀ ht⟩

end Canon
