/-
The sign of sliding the switch to complex linear operators past the centre of a trajectory.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TransportHomotopy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SectionShift

/-!
# The switch square

A path of operators `L` centred at `a` and a switch to complex linear operators centred at `b`
give an operator for each point `(a, b)` of the plane.  For `b` long before `a`, and for `b` long
after `a`, borders of the pieces glue.  When near each point some border frames continuously and
the glued borders keep their orientations, every straight path from the first region to the
second carries one and the same unit sign.

* `FarTopology.InstantonClosed.exists_switchSign`: one sign for all such paths.
* `FarTopology.InstantonClosed.exists_transportSign_switchTime`: the sign of the glued paths of
  the definition of the sign of a trajectory, also for translated paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*}

/-- The operator of the path `L` centred at `p.1` with the switch centred at `p.2`. -/
def switchOperator (L : ℝ → Pair M → Pair M) (p : ℝ × ℝ) : PairPath M → PairPath M :=
  pathOperator (fun t => L (t - p.1)) fun t => Real.smoothTransition (-(t - p.2))

/-- Two borders put at the two centres. -/
def gluedBorder (x y : Border (PairPath M) (PairPath M)) (p : ℝ × ℝ) :
    Border (PairPath M) (PairPath M) :=
  (x.transport (shift p.1) (shift (-p.1))).append (y.transport (shift p.2) (shift (-p.2)))

/-- The points whose switch is at least `R` before the centre. -/
def switchEarly (R : ℝ) : Set (ℝ × ℝ) := {p | p.2 + R ≤ p.1}

/-- The points whose switch is at least `R` after the centre. -/
def switchLate (R : ℝ) : Set (ℝ × ℝ) := {p | p.1 + R ≤ p.2}

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Near every point of the plane one border frames the switch operators continuously. -/
def IsLocallyFramed (e : OrientedFrame o) (L : ℝ → Pair M → Pair M) : Prop :=
  ∀ p, (IsLinearMap ℝ fun u : orientationSubmodule e => switchOperator L p u) ∧
    ∃ g, ∃ V ∈ 𝓝 p, IsContinuousFraming (switchOperator L)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g

/-- On the set `S` the glued borders are framings whose orientation is locally constant. -/
def IsGluedFraming (e : OrientedFrame o) (L : ℝ → Pair M → Pair M)
    (x y : Border (PairPath M) (PairPath M)) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p₀ ∈ S, ∃ g, ∃ V ∈ 𝓝[S] p₀, IsContinuousFraming (switchOperator L)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g ∧
    ∀ p ∈ V, (gluedBorder x y p).IsFraming (switchOperator L p) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M) ∧
      relSign (switchOperator L p) (orientationSubmodule e : Set (PairPath M))
          (orientationSubmodule e) (evalForms M) (gluedBorder x y p) g =
        relSign (switchOperator L p₀) (orientationSubmodule e : Set (PairPath M))
          (orientationSubmodule e) (evalForms M) (gluedBorder x y p₀) g

variable {e : OrientedFrame o} {L : ℝ → Pair M → Pair M}

/-- Along a segment in the set the glued borders keep their orientation. -/
theorem IsGluedFraming.along {x y : Border (PairPath M) (PairPath M)} {S : Set (ℝ × ℝ)}
    (h : IsGluedFraming e L x y S) {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ)
    (hmem : MapsTo γ (Icc 0 1) S) (σ₀ : ℝ) (hσ₀ : σ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ b, ∃ W ∈ 𝓝[Icc (0 : ℝ) 1] σ₀, IsContinuousFraming (fun σ => switchOperator L (γ σ))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) W b ∧
      ∀ σ ∈ W, (gluedBorder x y (γ σ)).IsFraming (switchOperator L (γ σ)) (orientationSubmodule e)
          (orientationSubmodule e) (evalForms M) ∧
        relSign (switchOperator L (γ σ)) (orientationSubmodule e : Set (PairPath M))
            (orientationSubmodule e) (evalForms M) (gluedBorder x y (γ σ)) b =
          relSign (switchOperator L (γ σ₀)) (orientationSubmodule e : Set (PairPath M))
            (orientationSubmodule e) (evalForms M) (gluedBorder x y (γ σ₀)) b := by
  obtain ⟨g, V, hV, hg, hb⟩ := h _ (hmem hσ₀)
  exact ⟨g, γ ⁻¹' V, hγ.continuousWithinAt.tendsto_nhdsWithin hmem hV,
    hg.comp hγ.continuousOn fun _ hx => hx, fun σ hσ => hb _ hσ⟩

/-- **One sign for all paths across the switch square.** -/
theorem exists_switchSign (hL : IsLocallyFramed e L)
    {x y x' y' : Border (PairPath M) (PairPath M)} {R R' : ℝ}
    (hE : IsGluedFraming e L x y (switchEarly R)) (hT : IsGluedFraming e L x' y' (switchLate R')) :
    ∃ s : ℤ, IsUnit s ∧ ∀ p ∈ switchEarly R, ∀ q ∈ switchLate R',
      TransportSign (fun r : ℝ => switchOperator L ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder x y p) (gluedBorder x' y' q) s := by
  have hloc : ∀ {Z : Type} [TopologicalSpace Z] (γ : Z → ℝ × ℝ) (_ : Continuous γ) (I : Set Z)
      (z : Z), ∃ g, ∃ V ∈ 𝓝[I] z, IsContinuousFraming (fun w => switchOperator L (γ w))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
    intro Z _ γ hγ I z
    obtain ⟨g, V, hV, hg⟩ := (hL (γ z)).2
    exact ⟨g, γ ⁻¹' V, mem_nhdsWithin_of_mem_nhds (hγ.continuousAt hV),
      hg.comp hγ.continuousOn fun _ hx => hx⟩
  have hrow : ∀ p ∈ switchEarly R, ∀ q ∈ switchLate R', ∃ s, IsUnit s ∧
      TransportSign (fun r : ℝ => switchOperator L ((1 - r) • p + r • q))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (gluedBorder x y p) (gluedBorder x' y' q) s := fun p hp q hq => by
    refine exists_transportSign_of_local (fun t _ => (hL _).1)
      (fun t _ => hloc _ (by fun_prop) _ t) ?_ ?_
    · obtain ⟨g, V, hV, -, hb⟩ := hE p hp
      simpa using (hb p (mem_of_mem_nhdsWithin hp hV)).1
    · obtain ⟨g, V, hV, -, hb⟩ := hT q hq
      simpa using (hb q (mem_of_mem_nhdsWithin hq hV)).1
  obtain ⟨p₀, hp₀⟩ : ∃ p, p ∈ switchEarly R := ⟨(R, 0), (zero_add R).le⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q, q ∈ switchLate R' := ⟨(0, R'), (zero_add R').le⟩
  obtain ⟨s, hsu, hs⟩ := hrow p₀ hp₀ q₀ hq₀
  refine ⟨s, hsu, fun p hp q hq => ?_⟩
  obtain ⟨s', -, hs'⟩ := hrow p hp q hq
  set P : ℝ → ℝ × ℝ := fun σ => (1 - σ) • p₀ + σ • p with hP
  set Q : ℝ → ℝ × ℝ := fun σ => (1 - σ) • q₀ + σ • q with hQ
  have hPc : Continuous P := by fun_prop
  have hQc : Continuous Q := by fun_prop
  have hPm : MapsTo P (Icc 0 1) (switchEarly R) := fun σ hσ => by
    simp only [switchEarly, mem_ofPred_eq, hP, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at *
    nlinarith [hσ.1, hσ.2]
  have hQm : MapsTo Q (Icc 0 1) (switchLate R') := fun σ hσ => by
    simp only [switchLate, mem_ofPred_eq, hQ, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at *
    nlinarith [hσ.1, hσ.2]
  have key := transportSign_eq_of_square
    (D := fun z : ℝ × ℝ => switchOperator L ((1 - z.2) • P z.1 + z.2 • Q z.1))
    (f₀ := fun σ => gluedBorder x y (P σ)) (f₁ := fun σ => gluedBorder x' y' (Q σ))
    (s := s) (s' := s')
    (fun z _ => (hL _).1) (fun z _ => hloc _ (by fun_prop) _ z)
    (fun σ₀ hσ₀ => by simpa using hE.along hPc hPm σ₀ hσ₀)
    (fun σ₀ hσ₀ => by
      obtain ⟨b, W, hW, hbc, hb⟩ := hT.along hQc hQm σ₀ hσ₀
      refine ⟨b, W, hW, by simpa using hbc, fun σ hσ => ?_⟩
      refine ⟨by simpa using (hb σ hσ).1, ?_⟩
      have h := (hb σ hσ).2
      rw [SingularInstanton.relSign_comm (hL _).1 (f := gluedBorder x' y' (Q σ)),
        SingularInstanton.relSign_comm (hL _).1 (f := gluedBorder x' y' (Q σ₀))] at h
      simpa using h)
    (by simpa [hP, hQ] using hs) (by simpa [hP, hQ] using hs')
  rwa [key]

/-- **The sign of the glued paths.**  For all large `T`, also for the path translated by `c`, one
unit is the sign of the glued family of the definition. -/
theorem exists_transportSign_switchTime [CompactSpace M] (hL : IsLocallyFramed e L)
    {x y x' y' : Border (PairPath M) (PairPath M)} {R : ℝ}
    (hE : IsGluedFraming e L x y (switchEarly R)) (hT : IsGluedFraming e L x' y' (switchLate R)) :
    ∃ s : ℤ, IsUnit s ∧ ∀ c T : ℝ, R + |c| ≤ 2 * T →
      TransportSign
        (fun r => pathOperator (fun t => L (switchTime T r t + c))
          fun t => Real.smoothTransition (-switchTime (-T) r t))
        (orientationSections e) (orientationSections e) (evalForms M)
        ((x.transport (shift (T - c)) (shift (-(T - c)))).append
          (y.transport (shift (-T)) (shift T)))
        ((x'.transport (shift (-T - c)) (shift (T + c))).append
          (y'.transport (shift T) (shift (-T))))
        s := by
  obtain ⟨s, hsu, hs⟩ := exists_switchSign hL hE hT
  refine ⟨s, hsu, fun c T hT' => ?_⟩
  have key := hs (T - c, -T) (by show -T + R ≤ T - c; linarith [le_abs_self c])
    (-T - c, T) (by show -T - c + R ≤ T; linarith [neg_abs_le c])
  rw [coe_orientationSubmodule] at key
  have hop : (fun r : ℝ => switchOperator L ((1 - r) • (T - c, -T) + r • (-T - c, T))) =
      fun r => pathOperator (fun t => L (switchTime T r t + c))
        fun t => Real.smoothTransition (-switchTime (-T) r t) := by
    funext r
    simp only [switchOperator, switchTime, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    congr 1
    · funext t; congr 1; ring
    · funext t; congr 1; ring
  rw [hop] at key
  simpa [gluedBorder, show -(-T - c) = T + c by ring] using key

end FarTopology.InstantonClosed

end
