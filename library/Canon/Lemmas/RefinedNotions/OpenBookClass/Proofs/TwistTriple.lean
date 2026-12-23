/-
The triple of a twist is placed at a side for the surgery on the core of the annulus.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.MoveTriple
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleInvariant
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Basic
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.Step

/-!
# The triple of a twist

On the surface of a twist the lower circles, the circles at one height and the slowly climbing ones
form an admissible triple.  When the manifold of the twist is a surgery on the other one, away from
the lower handlebody, this triple is placed at the interior of that handlebody.

## Main definitions

* `RefinedNotions.OpenBookClass.twistTriple`: the triple.

## Main results

* `RefinedNotions.OpenBookClass.isTurnedTriple_twistTriple`
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S} {Q : Set S} {i₀ : Fin d}
  {κ ε k : ℝ} {z : S}

section Triple

variable {M N : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {θ : S → M} {θ' : S → N} {H₁ H₂ : Set M} {H₁' H₂' : Set N}

/-- **The triple of a twist**: the common lower circles, the upper circles at one height and those
at slowly climbing heights. -/
abbrev twistTriple (h : IsTwistSurface a G B Q i₀ κ z) (hs : IsSlowTwist G B i₀ κ ε k)
    (hoff : ∀ i ≠ i₀, G i (-Real.arccos k, κ) ∉ circleSet a)
    (hb : IsComplexHeegaardDiagram o d 1 H₁ H₂ (fun i : Fin (d + 1 - 1) => θ ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ ∘ levelCircles G κ i) (fun _ => θ z) θ)
    (hc : IsComplexHeegaardDiagram o' d 1 H₁' H₂' (fun i : Fin (d + 1 - 1) => θ' ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ' ∘ slowCircles G B i₀ κ ε k i) (fun _ => θ' z) θ') :
    MultiDiagram 3 :=
  FarFloer.Signs.moveTriple (D := pairDiagram i₀.pos hb) (c := slowCircles G B i₀ κ ε k)
    (Isotopy.isDiagramFamily_lower _) (Isotopy.isDiagramFamily_upper _)
    ⟨(pairDiagram i₀.pos hc).upper_isSmoothEmbedding, (pairDiagram i₀.pos hc).upper_disjoint,
      fun m hm => (pairDiagram i₀.pos hc).w_notMem m (Or.inr hm),
      (pairDiagram i₀.pos hc).upper_component⟩
    (pairDiagram i₀.pos hb).transverse (h.crosses_level_slow hs) (pairDiagram i₀.pos hc).transverse
    (h.inter_eq_empty hs hoff)

/-- The triple of a twist is admissible. -/
theorem isAdmissible_twistTriple (h : IsTwistSurface a G B Q i₀ κ z)
    (hs : IsSlowTwist G B i₀ κ ε k) (hoff : ∀ i ≠ i₀, G i (-Real.arccos k, κ) ∉ circleSet a)
    (hb : IsComplexHeegaardDiagram o d 1 H₁ H₂ (fun i : Fin (d + 1 - 1) => θ ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ ∘ levelCircles G κ i) (fun _ => θ z) θ)
    (hc : IsComplexHeegaardDiagram o' d 1 H₁' H₂' (fun i : Fin (d + 1 - 1) => θ' ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ' ∘ slowCircles G B i₀ κ ε k i) (fun _ => θ' z) θ') :
    (twistTriple h hs hoff hb hc).IsAdmissible :=
  IsTripleWindow.isAdmissible (N := tripleOfDiagrams i₀.pos hb hc (h.crosses_level_slow hs)
    (h.inter_eq_empty hs hoff)) (m := 0) (h.isTripleWindow hs)

end Triple

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X'.carrier 1} {T : Knot.Tube K}
  {θ : S → X.carrier} {θ' : S → X'.carrier} {H₁ H₂ : Set X.carrier} {H₁' H₂' : Set X'.carrier}

/-- **The triple of a twist is placed** at the interior of the lower handlebody, and this is a side
of both manifolds. -/
theorem isTurnedTriple_twistTriple (E : DualTube X' X T) (hθ : ∀ x, E.toBase (θ x) = θ' x)
    (hH : E.toBase '' H₂ᶜ = H₂'ᶜ) (hE : Disjoint E.tube.closedTube H₁)
    (h : IsTwistSurface a G B Q i₀ κ z) (hs : IsSlowTwist G B i₀ κ ε k)
    (hoff : ∀ i ≠ i₀, G i (-Real.arccos k, κ) ∉ circleSet a)
    (hb : IsComplexHeegaardDiagram (-X.orientation) d 1 H₁ H₂ (fun i : Fin (d + 1 - 1) => θ ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ ∘ levelCircles G κ i) (fun _ => θ z) θ)
    (hc : IsComplexHeegaardDiagram (-X'.orientation) d 1 H₁' H₂'
      (fun i : Fin (d + 1 - 1) => θ' ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ' ∘ slowCircles G B i₀ κ ε k i) (fun _ => θ' z) θ') :
    IsTurnedTriple E (twistTriple h hs hoff hb hc) H₂ᶜ θ ∧
      MOV.IsSide (M := (reversed X).toClosed) H₂ᶜ ∧
      MOV.IsSide (M := (reversed X').toClosed) (E.toBase '' H₂ᶜ) := by
  obtain rfl : E.toBase ∘ θ = θ' := funext hθ
  have e1 := MOV.interior_fst_eq hb.complexStructure.isHeegaardSplitting
  have e2 := MOV.interior_fst_eq hc.complexStructure.isHeegaardSplitting
  have c1 := (MOV.closure_interior_fst (M := (reversed X).toClosed)
    hb.complexStructure.isHeegaardSplitting).1
  have p1 := (MOV.Stage.ofDiagram (M := (reversed X).toClosed)
    (D := (twistTriple h hs hoff hb hc).pair 0 1 (by decide)) rfl hb).placed
  have p2 : MOV.IsPlaced (M := (reversed X').toClosed)
      ((twistTriple h hs hoff hb hc).pair 0 2 (by decide)) ∅ (interior H₁') (E.toBase ∘ θ) :=
    (MOV.Stage.ofDiagram (M := (reversed X').toClosed)
      (D := (twistTriple h hs hoff hb hc).pair 0 2 (by decide)) rfl hc).placed
  rw [e2, ← hH, ← e1] at p2
  have s1 := MOV.Stage.isSide_ofDiagram (M := (reversed X).toClosed)
    (D := (twistTriple h hs hoff hb hc).pair 0 1 (by decide)) rfl hb
  have s2 := MOV.Stage.isSide_ofDiagram (M := (reversed X').toClosed)
    (D := (twistTriple h hs hoff hb hc).pair 0 2 (by decide)) rfl hc
  rw [hH, ← e1, ← e2]
  exact ⟨⟨rfl, isAdmissible_twistTriple h hs hoff hb hc, c1.symm ▸ hE, p1, p2⟩, s1, s2⟩

end RefinedNotions.OpenBookClass

end
