/-
The singular Alexander theorem with the chord diagram of the marked word.
-/
import Canon.Lemmas.Vassiliev.SingularNormalForm
import Canon.Lemmas.Vassiliev.LensFamily.Main
import Canon.Lemmas.PLAlexander.LensFamily
import Canon.Lemmas.PLAlexander.ParamOrder
import Canon.Lemmas.Braid.MarkedFamilyChord
import Canon.Lemmas.Braid.HolonomyClosure
import Canon.Lemmas.Vassiliev.ParamDiagram
import Canon.Lemmas.Knot.Polygon.Move
import Canon.Lemmas.Braid.ClosedBraid.WellDefined

/-!
# The singular Alexander theorem with the chord diagram

Every singular knot in `ℝ³` has a positive resolution whose knots are closures of the braid
words of one marked word, and the marked word can be chosen such that its strands form one cycle
and the chord diagram of its closure is the chord diagram of the singular knot
(`Vassiliev.exists_markedWord_chordDiagram_of_knot`).

The chord diagram is followed as the diagram of the parameters of the `2 k` points over the
double points (`Vassiliev.paramDiagram`): on the curve in normal form it is the chord diagram of
the singular knot (`Vassiliev.chordDiagram_eq_paramDiagram`); the polygon of the lens family
passes through the marked points at parameters in the windows of the curve
(`Vassiliev.exists_isLensFamily`, `Vassiliev.IsWindowed.paramDiagram_eq`); the moves of
Alexander's braiding argument keep the diagram of the parameters
(`PolyLink.exists_param_of_negMoves`); and the marked word of the braided polygon has the
diagram of the parameters as its chord diagram
(`PolyLink.IsMarkedFamily.exists_markedWord_chord`).
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-- The diagram of parameters within `η` of the chord parameters of a curve with windows is the
diagram of the chord parameters. -/
theorem IsWindowed.paramDiagram_eq {κ : ℝ → R3} {a b : Fin k → ℝ} {up : Fin k → Bool}
    {η μ : ℝ} {x y : Fin k → R3} (hW : IsWindowed κ a b up η μ x y) {S T : Fin k → ℝ}
    (hS : ∀ l, |S l - a l| ≤ η) (hT : ∀ l, |T l - b l| ≤ η) :
    paramDiagram (fun l s => if s then S l else T l) =
      paramDiagram (fun l s => if s then a l else b l) := by
  have hη := hW.eta_pos
  refine paramDiagram_eq_of_nearMod (ρ := 4 * η) (c := fun l s => if s then a l else b l)
    (fun l s => ⟨0, ?_⟩) (fun l s => ⟨0, ?_⟩) ?_
  · cases s
    · simpa using (hT l).trans (by linarith)
    · simpa using (hS l).trans (by linarith)
  · cases s <;> simp <;> linarith
  · intro l s l' s' hne t h1 h2
    cases s <;> cases s'
    · exact hW.sep_bb l l' (fun h => hne (by rw [h])) t h1 h2
    · exact hW.sep_ab l' l t h2 h1
    · exact hW.sep_ab l l' t h1 h2
    · exact hW.sep_aa l l' (fun h => hne (by rw [h])) t h1 h2

/-- **The singular Alexander theorem, with the chord diagram.** Every singular knot in `ℝ³` has
a positive resolution whose knots are closures of the braid words of one marked word: the word
has every mark on exactly one letter, its strands form one cycle, the chord diagram of its
closure is the chord diagram of the singular knot, and the knot of the signs `ε` is a closure of
the braid of the word in which the letter with the mark `l` has the sign `ε l`. -/
theorem exists_markedWord_chordDiagram_of_knot
    (K : MarkedSingularLink 𝓘(ℝ, R3) R3 1 k) :
    ∃ (T : (Fin k → Bool) → Link 𝓘(ℝ, R3) R3 1) (n : ℕ) (w : Braid.MarkedWord n k)
      (k₀ : Fin n), K.IsPositiveResolution T ∧ w.IsMarked ∧ (∀ s, w.perm.SameCycle k₀ s) ∧
        w.chordDiagramFrom k₀ = K.chordDiagram ∧
        ∀ ε, Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk (w.resolve ε))) (T ε) := by
  obtain ⟨T, κ, ζ, up, η, μ, x, y, L, hT, hW, hζ, hL⟩ := exists_isWindowed_of_singularLink K
  obtain ⟨P, D, X, c, hP, hR, S, T', hS, hT', hSX, hTc⟩ :=
    exists_isLensFamily hW hζ L (fun ε t => (hL ε).2 t)
  obtain ⟨P', Q, hP', hchain, hmoves⟩ := hP.exists_isMarkedFamily_negMoves
  -- the marked points lie on counterclockwise edges of the polygon `P`
  have hpos : ∀ l (s : Bool), ∃ e ∈ P.edges, 0 < cross2 e.1 e.2 ∧
      Braid.polyPath P 0 (if s then S l else T' l) ∈ segment ℝ e.1 e.2 := by
    intro l s
    cases s
    · obtain ⟨e, he, hce⟩ := (hP.center l).1
      refine ⟨e, he, hP.pos_of_sameProj l (X l) (hP.X_mem_curtain l) e he (c l) hce
        (hP.center l).2.1.symm, ?_⟩
      simpa [hTc l] using hce
    · obtain ⟨e, he, -, s, hs, hXe, -⟩ := (hP.center l).2.2
      have hmem : X l ∈ segment ℝ e.1 e.2 := by
        rw [hXe, segment_eq_image_lineMap]
        exact ⟨s, hs, rfl⟩
      refine ⟨e, he, hP.pos_of_sameProj l (X l) (hP.X_mem_curtain l) e he (X l) hmem
        (SameProj.refl _), ?_⟩
      simpa [hSX l] using hmem
  -- their parameters on the braided polygon `P'`
  obtain ⟨p', hp', hdiag⟩ := exists_param_of_negMoves hchain hP.embedded_self
    (fun l s => if s then S l else T' l) hpos
  have hp'X : ∀ l, Braid.polyPath P' 0 (p' l true) = X l := fun l => by
    simpa [hSX l] using hp' l true
  have hp'c : ∀ l, Braid.polyPath P' 0 (p' l false) = c l := fun l => by
    simpa [hTc l] using hp' l false
  -- the marked word
  obtain ⟨N, w, k₀, hw, hcyc, hD, hg⟩ := hP'.exists_markedWord_chord p'
    (fun l s => by
      cases s
      · rw [hp'c l]
        exact SameProj.refl _
      · rw [hp'X l]
        exact hP'.sameProj_X l)
    (fun l => by
      rw [hp'X l, hp'c l]
      exact hP'.ne l)
  refine ⟨T, N + 1, w, k₀, hT, hw, hcyc, ?_, fun ε => ?_⟩
  · rw [hD, hdiag, hW.paramDiagram_eq hS hT', chordDiagram_eq_paramDiagram]
    congr 1
    funext l s
    cases s <;> rfl
  -- the corners are closures of the braid words
  obtain ⟨g, hbr, hconj⟩ := hg ε
  obtain ⟨B, γ, q, hq, hnear⟩ := hR ε
  have key : ∀ Q : PolyLink 1, Relation.ReflTransGen Move (P.mapVertices (lensShift D ε)) Q →
      Q.Embedded ∧ ∃ B' γ' q', Realises Q B' γ' q' ∧ NearIso q' (L ε) := by
    intro Q hQ
    induction hQ with
    | refl => exact ⟨hP.embedded ε, B, γ, q, hq, hnear⟩
    | tail _ hm ih =>
      obtain ⟨hEb, Bb, γb, qb, hRb, hNb⟩ := ih
      exact ⟨hm.embedded hEb, hRb.move hEb hm hNb⟩
  obtain ⟨hE', B', γ', q', hR', hN'⟩ := key _ (hmoves ε)
  have hcl := hR'.isClosure_of_nearIso hE' (hP'.pos_corner ε) hbr hN'
  obtain ⟨γc, hγc⟩ := isConj_iff.1 hconj
  have h2 := hcl.conj γc
  rw [hγc] at h2
  exact h2.of_isotopic (hL ε).1.symm

end Vassiliev
