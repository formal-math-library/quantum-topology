/-
The signs of trajectories by the operators with the complex linear end `∂̄_B + ∂̄_B*`.
-/
import Canon.Lemmas.FurtherProofs.Excision.MatchingSigns
import Canon.Lemmas.FurtherProofs.Excision.RegularSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DolbeaultPath
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultEndSigns

/-!
# The signs of trajectories and `∂̄_B + ∂̄_B*`

The sign of a trajectory `B` on a bifold compares framings along a homotopy from the linearised
operator to a complex linear one.  The homotopies to the complex linear part of the linearised
operator and to `∂̄_B + ∂̄_B*` give the same sign.

## Main result

* `FarTopology.Excision.TwistedFloerData.isDolbeaultSign_iff`: **the signs are the same.**
-/

open scoped Manifold Quaternion
open InstantonWeb Manifold Set
open GaugeAnalysis GaugeAnalysis.BifoldConnection
open FurtherProofs.InstantonKnot (switchTime withEnds)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open SingularInstanton (Border TransportSign)
open FarTopology.Excision.TwistedFloerData (slideTime)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.Excision

/-- The homotopy starts at the linearised operator. -/
private theorem pathOperator_eq {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K} {g : BifoldMetric A}
    (ξ : OrbifoldField g) (π : Perturbation A univ w) {P : BifoldBundle A}
    (L : SpinLift P (univ \ (K ∪ w))) (B : ℝ → FrameOneForm A) (χ : ℝ → ℝ) :
    pathOperator ξ π L B (fun _ => 0) = dolbeaultHomotopy ξ π L B (fun _ => 0) χ := by
  have h {V : Type _} [AddCommGroup V] [Module ℝ V] (x y : V) :
      x = (1 - (0 : ℝ)) • x + (0 : ℝ) • y := by
    simp
  exact funext fun u => funext fun t => h (V := FramePair A) _ _

section Slice

variable {N : BifoldSlice} (ξ : OrbifoldField N.metric) {w : Set N.Space}
  {π : Perturbation N.atlas univ w} {L : SpinLift N.bundle (univ \ (N.singular ∪ w))}
  {S : SliceTerm N.quaternions}
  (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
  {Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {B : ℝ → FrameOneForm N.atlas}

/-- The linearised operator along a path of connections. -/
private theorem operator_eq (hB : ∀ t, N.bundle.IsConnection (B t)) :
    (BifoldSlice.slowOperators ξ hS).operator (fun t => BifoldSlice.read (B t)) (fun _ => 0) =
      dolbeaultHomotopy ξ π L B (fun _ => 0) fun _ => 1 := by
  unfold BifoldSlice.slowOperators
  simp only [BifoldSlice.form_add_ofForm_read (hB _)]
  exact pathOperator_eq ξ π L B _

/-- **The sign of a trajectory** over the orbifold by the homotopy to `∂̄_B + ∂̄_B*`. -/
private theorem isTrajectorySign_iff (hB : ∀ t, N.bundle.IsConnection (B t))
    (h : (N.datum S).term.IsTrajectory Y Z fun t => BifoldSlice.read (B t))
    {b b' f f' : Border (PairPaths N.atlas) (PairPaths N.atlas)}
    (hb : ∀ i, (fun u => b.Q u i) ∈ pointEvaluations N.atlas)
    (hb' : ∀ i, (fun u => b'.Q u i) ∈ pointEvaluations N.atlas)
    (hf : ∀ i, (fun u => f.Q u i) ∈ pointEvaluations N.atlas)
    (hf' : ∀ i, (fun u => f'.Q u i) ∈ pointEvaluations N.atlas)
    {hY : (N.datum S).bundle.IsConnection Y} {hZ : (N.datum S).bundle.IsConnection Z}
    (h1 : (BifoldSlice.slowOperators ξ hS).HaveOneEndSign hY b f)
    (h2 : (BifoldSlice.slowOperators ξ hS).HaveOneEndSign hZ b' f') {τ : ℤ} :
    (BifoldSlice.slowOperators ξ hS).IsTrajectorySign (fun t => BifoldSlice.read (B t)) (velocity B)
      b b' τ ↔ ∃ e c : Border (PairPaths N.atlas) (PairPaths N.atlas),
        IsPositiveFraming e (dolbeaultHomotopy ξ π L B (fun _ => 0) fun _ => 1)
            (orientingSections N.bundle) (pointEvaluations N.atlas) (velocity B) ∧
          c.IsComplexFraming (dolbeaultHomotopy ξ π L B (fun _ => 1) fun _ => 1)
            (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t)) (orientingSections N.bundle)
            (orientingSections N.bundle) (pointEvaluations N.atlas) ∧
          ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
            (fun r => dolbeaultHomotopy ξ π L (fun t => B (slideTime T r t))
              (fun t => Real.smoothTransition (-slideTime (-T) r t)) fun _ => 1)
            (orientingSections N.bundle) (orientingSections N.bundle) (pointEvaluations N.atlas)
            ((e.transport (translate T) (translate (-T))).append
              (f.transport (translate (-T)) (translate T)))
            ((c.transport (translate (-T)) (translate T)).append
              (f'.transport (translate T) (translate (-T)))) τ := by
  obtain ⟨k, K, h₂, -⟩ := BifoldSlice.exists_isFamily_dolbeaultPath ξ hS h
  have hr (t : ℝ) : N.form + ofForm N.metric N.convex_domain N.bundle (BifoldSlice.read (B t)) =
      B t := BifoldSlice.form_add_ofForm_read (hB t)
  have hO (T r : ℝ) (u : PairPaths N.atlas) : BifoldSlice.dolbeaultPath ξ π L Y Z
      (fun t => BifoldSlice.read (B t)) (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (translate (-T) u) =
        translate (-T) (dolbeaultHomotopy ξ π L (fun t => B (slideTime T r t))
          (fun t => Real.smoothTransition (-slideTime (-T) r t)) (fun _ => 1) u) := by
    refine (BifoldSlice.dolbeaultPath_translate ξ π L Y Z _ T r u).trans ?_
    simp only [hr]
  have hD : BifoldSlice.dolbeaultPath ξ π L Y Z (fun t => BifoldSlice.read (B t)) ⊥ 0 =
      dolbeaultHomotopy ξ π L B (fun _ => 1) fun _ => 1 :=
    congrArg₂ (dolbeaultHomotopy ξ π L · · fun _ => 1) (funext fun t => (congrArg
      (fun s => N.form + ofForm N.metric N.convex_domain N.bundle (withEnds Y Z _ s))
        (add_zero (t : EReal))).trans (hr t)) (funext fun _ =>
          congrArg switchTime (EReal.add_bot _))
  rw [← operator_eq ξ hS hB, ← hD]
  exact h₂.isTrajectorySign_iff (O := fun T r => dolbeaultHomotopy ξ π L
    (fun t => B (slideTime T r t)) (fun t => Real.smoothTransition (-slideTime (-T) r t))
      fun _ => 1) hO hb hb' hf hf' h1 h2

end Slice

namespace TwistedFloerData

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} {a : TwistedFloerData X φ}

/-- Over the empty bifold nothing has a positive framing. -/
private theorem not_isPositiveFraming [IsEmpty X.Y]
    {e : Border (PairPaths a.atlas) (PairPaths a.atlas)} {D : PairPaths a.atlas → PairPaths a.atlas}
    {U : Set (PairPaths a.atlas)} {u : PairPaths a.atlas} :
    ¬ IsPositiveFraming e D U (pointEvaluations a.atlas) u := fun ⟨_, hn, he, _⟩ =>
  have ⟨_, i, x, _⟩ := he.2.1 ⟨0, hn ▸ one_pos⟩
  isEmptyElim (a.atlas.chart i x)

section Nonempty

variable [Nonempty X.Y] {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas univ X.curve} {S : SliceTerm (a.bundleSlice hA c).quaternions}

/-- Critical marked connections on the bundle of `c` are critical connections over the orbifold. -/
private theorem exists_eq_ofCritical (hS : IsTerm S) {x : a.CriticalPoint}
    {F : FrameOneForm a.atlas} (hF : c.bundle.IsConnection F)
    (h : x.1 = ⟨c.bundle, F, hF, c.spin, c.isMarking⟩) :
    ∃ A : {A // S.IsCritical A}, x = ofCritical (a := a.webData) hS A ∧
      A.1 = BifoldSlice.read (N := a.bundleSlice hA c) F := by
  obtain ⟨x, hx⟩ := x
  subst h
  have h1 : c.form + ofForm a.metric hA c.bundle (toForm a.metric hA (F - c.form)) = F := by
    rw [ofForm_toForm _ _ (isOneForm_sub hF c.isConnection), add_sub_cancel]
  refine ⟨⟨_, (mem_criticalSet_iff (a := a.webData) hS (isConnection_toForm _ _ _ c.isConnection
    (isOneForm_sub hF c.isConnection))).1 (h1.symm ▸ hx)⟩, Subtype.ext ?_, rfl⟩
  have h2 {F' : FrameOneForm a.atlas} (hF' : c.bundle.IsConnection F') (h : F' = F) :
      (⟨c.bundle, F, hF, c.spin, c.isMarking⟩ : MarkedConnection a.atlas univ X.curve) =
        ⟨c.bundle, F', hF', c.spin, c.isMarking⟩ := by
    subst h
    rfl
  exact h2 _ h1

/-- Framings which match have the same coherent signs. -/
private theorem Matches.haveOneEndSign {p : a.OrientedPoint}
    {f : Border (PairPaths a.atlas) (PairPaths a.atlas)} (h : Matches f p) (hS : IsTerm S)
    (hr : S.IsRegular) {A : {A // S.IsCritical A}}
    (hp : p.point = ofCritical (a := a.webData) hS A) :
    (BifoldSlice.slowOperators a.field hS).HaveOneEndSign A.2.1 p.framing f :=
  fun _ hc₀ => h.eventually_exists_hasWeightedSign hS hp (SliceDatum.limitTerm_zero_coe
    (N := (a.bundleSlice hA c).datum S) A.2.1) hc₀ hr

end Nonempty

variable {p q : a.OrientedPoint} {f f' : Border (PairPaths a.atlas) (PairPaths a.atlas)}
  {B : ℝ → FrameOneForm a.atlas} {σ : ℤ}

/-- **The signs of trajectories** by the homotopies to `∂̄_B + ∂̄_B*` and to the complex linear part
of the linearised operator are the same, for framings of the limits which match. -/
theorem isDolbeaultSign_iff (hβ : p.connection.bundle.IsConnection q.connection.form)
    (hq : q.connection = ⟨p.connection.bundle, q.connection.form, hβ, p.connection.spin,
      p.connection.isMarking⟩)
    (hB : IsFlowLine a.metric a.perturbation p.connection.spin p.connection.form
      q.connection.form B) (hf : Matches f p) (hf' : Matches f' q) :
    IsDolbeaultSign p f f' B σ ↔ IsTrajectorySign p q B σ := by
  rcases isEmpty_or_nonempty X.Y with h0 | h0
  · exact ⟨fun ⟨_, _, he, _⟩ => (not_isPositiveFraming he).elim,
      fun ⟨_, _, he, _⟩ => (not_isPositiveFraming he).elim⟩
  obtain ⟨S, hS, -, -, hr, -⟩ := a.exists_isTerm a.isConvex p.connection
  obtain ⟨A, hA, hA'⟩ := exists_eq_ofCritical hS (x := p.point) p.connection.isConnection rfl
  obtain ⟨C, hC, hC'⟩ := exists_eq_ofCritical hS (x := q.point) hβ hq
  have ht : S.IsTrajectory A.1 C.1 fun t =>
      BifoldSlice.read (N := a.bundleSlice a.isConvex p.connection) (B t) := by
    rw [hA', hC']
    exact BifoldSlice.isTrajectory_read hS p.connection.isConnection hβ hB
  exact ((BifoldSlice.isTrajectorySign_iff (N := a.bundleSlice a.isConvex p.connection) a.field hS
    hB.1).symm.trans (isTrajectorySign_iff (N := a.bundleSlice a.isConvex p.connection) a.field hS
      hB.1 ht p.isFraming.2.1 q.isFraming.2.1 hf.1.2.1 hf'.1.2.1 (hf.haveOneEndSign hS hr hA)
        (hf'.haveOneEndSign hS hr hC))).symm

end TwistedFloerData

end FarTopology.Excision
