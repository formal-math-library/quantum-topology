/-
The sign across the switch square is constant along continuous families of paths of operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchPath

/-!
# The switch square of a family

For a family of paths of operators, parametrised by the unit interval, with borders at the centres
that vary with the parameter, the sign across the switch square is the same for all parameters
when near every parameter and point some border frames continuously and the glued borders keep
their orientations.  So the signs of solutions are locally constant.

* `FarTopology.InstantonClosed.transportSign_switch_eq_of_family`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Near every parameter and point one border frames the switch operators of the family
continuously. -/
def IsLocallyFramedFamily (e : OrientedFrame o) (L : ℝ → ℝ → Pair M → Pair M) : Prop :=
  ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p, (IsLinearMap ℝ fun u : orientationSubmodule e =>
      switchOperator (L σ) p u) ∧
    ∃ g, ∃ V ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (σ, p), IsContinuousFraming
      (fun z : ℝ × ℝ × ℝ => switchOperator (L z.1) z.2)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g

/-- Along the path `γ` of points the glued borders of the family are framings whose orientation
is locally constant in the parameter. -/
def IsGluedFamily (e : OrientedFrame o) (L : ℝ → ℝ → Pair M → Pair M)
    (x y : ℝ → Border (PairPath M) (PairPath M)) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ σ₀ ∈ Icc (0 : ℝ) 1, ∃ g, ∃ W ∈ 𝓝[Icc (0 : ℝ) 1] σ₀,
    IsContinuousFraming (fun σ => switchOperator (L σ) (γ σ))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) W g ∧
    ∀ σ ∈ W, (gluedBorder (x σ) (y σ) (γ σ)).IsFraming (switchOperator (L σ) (γ σ))
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) ∧
      relSign (switchOperator (L σ) (γ σ)) (orientationSubmodule e : Set (PairPath M))
          (orientationSubmodule e) (evalForms M) (gluedBorder (x σ) (y σ) (γ σ)) g =
        relSign (switchOperator (L σ₀) (γ σ₀)) (orientationSubmodule e : Set (PairPath M))
          (orientationSubmodule e) (evalForms M) (gluedBorder (x σ₀) (y σ₀) (γ σ₀)) g

variable {e : OrientedFrame o} {L : ℝ → ℝ → Pair M → Pair M}

/-- **The sign is constant in the family.**  The straight paths from `P σ` to `Q σ` carry one sign
for the parameters zero and one. -/
theorem transportSign_switch_eq_of_family (hL : IsLocallyFramedFamily e L)
    {x y x' y' : ℝ → Border (PairPath M) (PairPath M)} {P Q : ℝ → ℝ × ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (hE : IsGluedFamily e L x y P)
    (hT : IsGluedFamily e L x' y' Q) {s s' : ℤ}
    (hs : TransportSign (fun r : ℝ => switchOperator (L 0) ((1 - r) • P 0 + r • Q 0))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      (gluedBorder (x 0) (y 0) (P 0)) (gluedBorder (x' 0) (y' 0) (Q 0)) s)
    (hs' : TransportSign (fun r : ℝ => switchOperator (L 1) ((1 - r) • P 1 + r • Q 1))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      (gluedBorder (x 1) (y 1) (P 1)) (gluedBorder (x' 1) (y' 1) (Q 1)) s') :
    s = s' := by
  refine transportSign_eq_of_square
    (D := fun z : ℝ × ℝ => switchOperator (L z.1) ((1 - z.2) • P z.1 + z.2 • Q z.1))
    (f₀ := fun σ => gluedBorder (x σ) (y σ) (P σ))
    (f₁ := fun σ => gluedBorder (x' σ) (y' σ) (Q σ))
    (fun z hz => (hL z.1 hz.1 _).1) (fun z hz => ?_) (fun σ₀ hσ₀ => ?_) (fun σ₀ hσ₀ => ?_) hs hs'
  · obtain ⟨g, V, hV, hg⟩ := (hL z.1 hz.1 ((1 - z.2) • P z.1 + z.2 • Q z.1)).2
    have hc : Continuous fun w : ℝ × ℝ => (w.1, (1 - w.2) • P w.1 + w.2 • Q w.1) := by fun_prop
    set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (w.1, (1 - w.2) • P w.1 + w.2 • Q w.1) with hF
    have hm : MapsTo F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      fun w hw => ⟨hw.1, mem_univ _⟩
    refine ⟨g, F ⁻¹' V, (hc.continuousWithinAt (x := z)).tendsto_nhdsWithin hm hV, ?_⟩
    exact IsContinuousFraming.comp hg (γ := F) hc.continuousOn fun _ hw => hw
  · simpa using hE σ₀ hσ₀
  · obtain ⟨g, W, hW, hg, hb⟩ := hT σ₀ hσ₀
    refine ⟨g, W ∩ Icc 0 1, inter_mem hW self_mem_nhdsWithin, by
      simpa using hg.comp continuousOn_id fun _ h => h.1, fun σ hσ => ?_⟩
    refine ⟨by simpa using (hb σ hσ.1).1, ?_⟩
    have h := (hb σ hσ.1).2
    rw [SingularInstanton.relSign_comm (hL σ hσ.2 _).1,
      SingularInstanton.relSign_comm (hL σ₀ hσ₀ _).1] at h
    simpa using h

end FarTopology.InstantonClosed

end
