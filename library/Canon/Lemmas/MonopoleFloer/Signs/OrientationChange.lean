/-
The signed counts of monopole Floer homology for other orientation data.
-/
import Canon.Lemmas.MonopoleFloer.PlaneBorders
import Canon.Lemmas.MonopoleFloer.Signs.FramingChange
import Canon.Lemmas.MonopoleFloer.Signs.TurnedSigns

/-!
# Signed counts and orientation data

The signed counts of trajectories are taken for a representative and an orientation of each class of
critical points.  Other choices change them by one sign for each class.

## Main result

* `MonopoleFloer.OrientationData.exists_signs`: **other orientation data.**
-/

open scoped Manifold ContDiff
open Set Manifold Filter MonopoleFloer FurtherProofs.MonopoleKnot AdditionalLemmas
open Supplements (orientsTrajectory)
open SeibergWitten (contMDiff_direction direction spinorSMul_add spinorSMul_smul)
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The borders `B` of trajectories orient them with as few unknowns as possible, which decay, and
gauge transformations carry them along. -/
private structure AreBorders (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (a b : CriticalClass he u q)
    (B : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop) : Prop where
  isLeastBorder {γ β} : IsTrajectory he u q a b γ → B γ β → IsLeastBorder he u q γ β
  mem_decayingPaths {γ β} : B γ β → ∀ j, β.ψ j ∈ decayingPaths Y
  gauge {γ β g} : IsTrajectory he u q a b γ → g ∈ gaugeGroup Y → B γ β →
    B (fun t => (γ t).gauge (e := e) he u g) (gaugeBorder he u g β)

/-- The class `P` consists of trajectories and contains their gauge transforms. -/
private def AreTrajectories (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (a b : CriticalClass he u q)
    (P : Set (ℝ → BlownUp Y)) : Prop :=
  ∀ γ ∈ P, IsTrajectory he u q a b γ ∧ ∀ g ∈ gaugeGroup Y,
    (fun t => (γ t).gauge (e := e) he u g) ∈ P

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {d d' : D.OrientationData} {μ μ' : D.BlownUpClass → ℤ}

private theorem exists_turn {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    ∃ k : D.turns, (fun y => (k.1 y : ℂ)) = g :=
  ⟨⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩, rfl⟩

/-- The gauge transform of a critical point. -/
private abbrev turned (g : D.turns) (c : D.Point) : D.Point := g • c

/-- Orientations of one class have the same parity. -/
private theorem borderParity_eq (a : D.BlownUpClass) :
    borderParity (d'.framing a) = borderParity (d.framing a) := by
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero
    (contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero)
  obtain ⟨h1, h2⟩ := d.isOrientation a
  obtain ⟨h3, h4⟩ := d'.isOrientation a
  obtain ⟨g, hg, h5⟩ := a.areGaugeEquivalent D.field_ne_zero h1 h3
  have h6 := isFraming_endOperator_gauge D.contMDiff_field D.field_ne_zero D.isTame hg h1.choose.1
    h2
  rw [← h5] at h6
  have h7 := SingularInstanton.Border.IsFraming.index_eq (U0 := slowPaths D.Slice 0)
    (T0 := slowPaths D.Slice 0) (isLinearMap_endOperator hT ⟨_, h3.choose⟩) h4 h6
  change (d'.framing a).n + (d.framing a).m = (d.framing a).n + (d'.framing a).m at h7
  refine neg_one_pow_congr ?_
  rw [Nat.even_iff, Nat.even_iff]
  omega

variable {ρ : D.PointLabel → D.PointLabel → InstantonKnot.BorderFunction D.spinc.pairs.jets
    (MeasureTheory.Lp PairSpace 2 D.metric.cylinder.volume)} (hρ : D.IsPointLine ρ)

include hD hρ

/-- **The sign of a class of trajectories** for other orientation data. -/
private theorem GivesSigns.isSignOf (hμ : ∀ a, μ a * μ a = 1) (hd : GivesSigns ρ d μ)
    (hd' : GivesSigns ρ d' μ') {a b : D.BlownUpClass}
    {B : (ℝ → BlownUp D.Slice) → Border (ExtendedPath D.Slice) (ExtendedPath D.Slice) → Prop}
    (hB : AreBorders _ _ _ a b B) {P : Set (ℝ → BlownUp D.Slice)} (hP : AreTrajectories _ _ _ a b P)
    {s : ℤ} (hs : d.IsSignOf B a b P s) :
    d'.IsSignOf B a b P (μ a * μ' a * (μ b * μ' b) * s) := by
  obtain ⟨γ, hγ, g, hg, h₀, h₁, β, hβ, hs⟩ := hs
  obtain ⟨g, rfl⟩ := exists_turn hg
  obtain ⟨ht, hP⟩ := hP γ hγ
  have hf := hB.isLeastBorder ht hβ
  replace hs := (hs.1.isTrajectorySign_iff hf).1 hs
  let x : D.Point := ⟨d.representative a, (d.isOrientation a).1.choose⟩
  let y : D.Point := g • ⟨d.representative b, (d.isOrientation b).1.choose⟩
  obtain ⟨r, hr⟩ := exists_hasLineSign hD ht (x := x) (y := y) h₀ h₁ (hB.mem_decayingPaths hβ)
    hf.1 (ρ (.inl y) (.inl x))
  have e1 := (hd ht (x := x) (y := y) (g := g) h₀ h₁ rfl rfl hf.1 hr s).1 hs
  -- a gauge transform starts at the representative of `d'`
  obtain ⟨k, hk, hka⟩ :=
    a.areGaugeEquivalent D.field_ne_zero (d.isOrientation a).1 (d'.isOrientation a).1
  obtain ⟨k, rfl⟩ := exists_turn hk
  have hb : b.IsRepresentedBy _ _ _ (k • y).1 := ((d.isOrientation b).1.gauge D.contMDiff_field
    D.field_ne_zero D.isTame hg).gauge D.contMDiff_field D.field_ne_zero D.isTame hk
  obtain ⟨l, hl, hlb⟩ := b.areGaugeEquivalent D.field_ne_zero (d'.isOrientation b).1 hb
  obtain ⟨l, rfl⟩ := exists_turn hl
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have h₀' := h₀.gauge hn hk (fun t => (ht.2.1 t).1) x.2.1.1
  have h₁' := h₁.gauge hn hk (fun t => (ht.2.1 t).1) y.2.1.1
  have ht' := ht.gauge D.contMDiff_field D.field_ne_zero D.isTame hk
  have hβ' := hB.gauge ht hk hβ
  have hf' := hB.isLeastBorder ht' hβ'
  have r2 := HasLineSign.gauge ht (x := x) (y := y) h₀ h₁ hρ k hr
  have e2 := hd' ht' (x := turned k x) (y := turned k y) (g := l) h₀' h₁' hka.symm hlb
    hf'.1 r2
  refine ⟨_, hP _ hk, _, hl, hka ▸ h₀', hlb ▸ h₁', _, hβ', ((orientsTrajectory D.isTame d' ht'
    (hka ▸ h₀') hl (hlb ▸ h₁') hf'.1).isTrajectorySign_iff hf').2 ((e2 _).2 ?_)⟩
  show _ = borderParity (d'.framing a) ^ β.m * _
  rw [e1, borderParity_eq (d := d) (d' := d')]
  linear_combination (borderParity (d.framing a) ^ β.m * μ' a * μ' b * r) *
    (μ b * μ b * hμ a + hμ b)

/-- **The signed counts of classes of trajectories** for other orientation data. -/
private theorem GivesSigns.signedCount_isSignOf (hμ : ∀ a, μ a * μ a = 1)
    (hμ' : ∀ a, μ' a * μ' a = 1) (hd : GivesSigns ρ d μ) (hd' : GivesSigns ρ d' μ')
    {a b : D.BlownUpClass}
    {B : (ℝ → BlownUp D.Slice) → Border (ExtendedPath D.Slice) (ExtendedPath D.Slice) → Prop}
    (hB : AreBorders _ _ _ a b B) {S : Set (Set (ℝ → BlownUp D.Slice))}
    (hS : ∀ P ∈ S, AreTrajectories _ _ _ a b P) : signedCount S (d'.IsSignOf B a b) =
      μ a * μ' a * (μ b * μ' b) * signedCount S (d.IsSignOf B a b) := by
  have h1 : μ a * μ' a * (μ b * μ' b) * (μ a * μ' a * (μ b * μ' b)) = 1 := by
    linear_combination μ' a * μ' a * μ b * μ b * μ' b * μ' b * hμ a +
      μ b * μ b * μ' b * μ' b * hμ' a + μ' b * μ' b * hμ b + hμ' b
  rw [← signedCount_mul S _ h1]
  refine signedCount_congr fun P hP s => ⟨fun h => ?_, fun h => ?_⟩
  · exact mul_comm (μ a) (μ' a) ▸ mul_comm (μ b) (μ' b) ▸
      hd'.isSignOf hD hρ hμ' hd hB (hS P hP) h
  · have h2 := hd.isSignOf hD hρ hμ hd' hB (hS P hP) h
    rwa [← mul_assoc, h1, one_mul] at h2

end FurtherProofs.MonopoleKnot.SliceDatum

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

section Borders

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0)
  (hq : IsTame he u q) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)

include hu0 hg

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- Gauge transformations carry velocities along. -/
private theorem velocity_gauge (γ : ℝ → BlownUp Y) :
    velocity (fun t => (γ t).gauge (e := e) he u g) = gaugePath (e := e) he u g (velocity γ) := by
  funext t
  simp only [velocity, tangentTimeDeriv_gauge hu0 hg]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp only [gaugePath, velocity, turnTangent, spinorSMul_add, spinorSMul_smul]
  rfl

include hu hq

/-- Gauge transformations carry borders along that take the outward normal in as a solution. -/
private theorem IsNormalBorder.gauge {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    {β : Border (ExtendedPath Y) (ExtendedPath Y)} (hβ : IsNormalBorder he u q γ β) :
    IsNormalBorder he u q (fun t => (γ t).gauge (e := e) he u g) (gaugeBorder he u g β) := by
  obtain ⟨φ, h1, h2⟩ := exists_linearEquiv_gaugePath (e := e) (he := he) hu0 hg
  obtain ⟨h3, h4, w, h5, h6, h7, h8, h9⟩ := hβ
  refine ⟨isFraming_gauge hu hu0 hq hg hγ h3, h4, gaugePath (e := e) he u g w,
    gaugePath_mem_slowPaths (contMDiff_direction he u hu hu0) hu0 hg h5, ?_, ?_, h8, ?_⟩
  · rw [pathOperator_gaugePath hu hu0 hq hg hγ _ h5, h6, ← h1, map_zero]
  · exact (congrArg (fun v : Tangent Y => v.2.1)
      (toTangent_turn (he := he) hu0 hg (γ 0) (w 0).2)).trans_lt h7
  · have h10 (v : ExtendedPath Y) :
        β.Q v = (gaugeBorder he u g β).Q (gaugePath (e := e) he u g v) := by
      show _ = β.Q _
      rw [← h1, ← h2, φ.symm_apply_apply]
    have h11 (j : Fin 2) : β.Q (![velocity γ, w] j) = (gaugeBorder he u g β).Q
        (![velocity fun t => (γ t).gauge (e := e) he u g, gaugePath (e := e) he u g w] j) := by
      rw [h10]
      fin_cases j
      exacts [congrArg _ (velocity_gauge hu0 hg γ).symm, rfl]
    exact h9.trans_eq (congrArg Matrix.det (Matrix.ext fun i j => congrFun (h11 j) _))

/-- The same holds at the zeros of a section. -/
private theorem IsNormalPlaneBorder.gauge {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    {β : Border (ExtendedPath Y) (ExtendedPath Y)} (hβ : IsNormalPlaneBorder he u q σ γ β) :
    IsNormalPlaneBorder he u q σ (fun t => (γ t).gauge (e := e) he u g)
      (gaugeBorder he u g β) := by
  obtain ⟨φ, h1, h2⟩ := exists_linearEquiv_gaugePath (e := e) (he := he) hu0 hg
  obtain ⟨h3, h4, w, h5, h6, h7, h8, h9, h10⟩ := hβ
  have h11 (j : Fin 3) := congrArg (fun v : Tangent Y => v.2.1)
    (toTangent_turn (he := he) hu0 hg (γ 0) (w j 0).2)
  refine ⟨isFraming_gauge hu hu0 hq hg hγ h3, h4, fun j => gaugePath (e := e) he u g (w j),
    fun j => ⟨gaugePath_mem_slowPaths (contMDiff_direction he u hu hu0) hu0 hg (h5 j).1, ?_⟩,
    fun j hj => (h11 j).trans (h6 j hj), (h11 2).trans_lt h7, ?_, h9, ?_⟩
  · rw [pathOperator_gaugePath hu hu0 hq hg hγ _ (h5 j).1, (h5 j).2, ← h1, map_zero]
  · rw [sectionDeriv_gauge hσ hu0 hγ hg (h5 0).1, sectionDeriv_gauge hσ hu0 hγ hg (h5 1).1]
    have h12 := Complex.conj_mul' (g p)
    rw [hg.2 p, Complex.ofReal_one, one_pow] at h12
    rwa [map_mul, mul_mul_mul_comm, h12, one_mul]
  · refine h10.trans_eq (congrArg Matrix.det (Matrix.ext fun i j => ?_))
    show β.Q (w j) _ = β.Q _ _
    rw [← h1, ← h2, φ.symm_apply_apply]
    rfl

end Borders

section Counts

variable (hq : IsTame he u q) {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}

include hq in
/-- The gauge transforms of a trajectory are trajectories between the same classes. -/
private theorem isTrajectory_of_mem_gaugeOrbit (d : OrientationData he u q)
    (hγ : IsTrajectory he u q a b γ) : ∀ γ' ∈ gaugeOrbit (e := e) he u γ,
      IsTrajectory he u q a b γ' ∧ ∀ g ∈ gaugeGroup Y,
        (fun t => (γ' t).gauge (e := e) he u g) ∈ gaugeOrbit (e := e) he u γ := by
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨hγ.gauge d.contMDiff_field d.field_ne_zero hq hh, fun g hg => ⟨_, mul_mem_gaugeGroup hh hg,
    funext fun t => gauge_gauge_point d.field_ne_zero hg hh _⟩⟩

include hq in
/-- The same holds with translations of time. -/
private theorem isTrajectory_of_mem_unparametrisedOrbit (d : OrientationData he u q)
    (hγ : IsTrajectory he u q a b γ) : ∀ γ' ∈ unparametrisedOrbit (e := e) he u γ,
      IsTrajectory he u q a b γ' ∧ ∀ g ∈ gaugeGroup Y,
        (fun t => (γ' t).gauge (e := e) he u g) ∈ unparametrisedOrbit (e := e) he u γ := by
  rintro γ' ⟨s, hs⟩
  obtain ⟨h1, h2⟩ := isTrajectory_of_mem_gaugeOrbit hq d (hγ.comp_add_const s) γ' hs
  exact ⟨h1, fun g hg => ⟨s, h2 g hg⟩⟩

/-- Gauge transformations carry the borders of rigid trajectories along. -/
private theorem isRigidBorder_gaugeBorder [ConnectedSpace Y] (hq : IsTame he u q)
    (d : OrientationData he u q) (hγ : IsTrajectory he u q a b γ) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y)
    {β : Border (ExtendedPath Y) (ExtendedPath Y)} :
    (IsRigidBorder he u q γ β → IsRigidBorder he u q (fun t => (γ t).gauge (e := e) he u g)
      (gaugeBorder he u g β)) ∧
    (IsCompleted γ β → IsCompleted (fun t => (γ t).gauge (e := e) he u g)
      (gaugeBorder he u g β)) := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  let g' : D.turns := ⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩
  exact ⟨SliceDatum.isRigidBorder_gauge (D := D) hγ g', SliceDatum.isCompleted_gauge (D := D) g'⟩

end Counts

/-- **Other orientation data** change the signed counts by one sign for each class. -/
theorem OrientationData.exists_signs [ConnectedSpace Y] (hq : IsTame he u q)
    (ha : IsAdmissiblePerturbation he u q) (d d' : OrientationData he u q) :
    ∃ ε : CriticalClass he u q → ℤ, (∀ a, ε a * ε a = 1) ∧ ∀ a b : CriticalClass he u q,
      integralRigid d' a b = ε a * ε b * integralRigid d a b ∧
      integralRigidReducible d' a b = ε a * ε b * integralRigidReducible d a b ∧
      ∀ (p : Y) (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}),
        integralCut d' σ a b = ε a * ε b * integralCut d σ a b ∧
        integralCutReducible d' σ a b = ε a * ε b * integralCutReducible d σ a b := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  obtain ⟨ε, hε, hp, key⟩ : ∃ ε : CriticalClass he u q → ℤ, (∀ a, ε a * ε a = 1) ∧
      (∀ a, borderParity (d'.framing a) = borderParity (d.framing a)) ∧
      ∀ {a b B}, AreBorders he u q a b B → ∀ {S}, (∀ P ∈ S, AreTrajectories he u q a b P) →
        signedCount S (d'.IsSignOf B a b) = ε a * ε b * signedCount S (d.IsSignOf B a b) := by
    obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
    let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
    obtain ⟨ρ, hρ⟩ := SliceDatum.exists_isPointLine (D := D) ha
    obtain ⟨μ, hμ, hd⟩ := SliceDatum.exists_isGluingSign_point (D := D) ha d hρ
    obtain ⟨μ', hμ', hd'⟩ := SliceDatum.exists_isGluingSign_point (D := D) ha d' hρ
    refine ⟨fun a => μ a * μ' a, fun a => ?_, fun a => SliceDatum.borderParity_eq (D := D) a,
      fun hB S hS => hd.signedCount_isSignOf (D := D) ha hρ hμ hμ' hd' hB hS⟩
    linear_combination μ' a * μ' a * hμ a + hμ' a
  refine ⟨ε, hε, fun a b => ?_⟩
  have hm {β : Border (ExtendedPath Y) (ExtendedPath Y)} (h : β.m = 0) (j) :
      β.ψ j ∈ decayingPaths Y := absurd j.2 (by simp [h])
  have hr {γ g β} (hγ : IsTrajectory he u q a b γ) (hg : g ∈ gaugeGroup Y) :=
    isRigidBorder_gaugeBorder hq d hγ hg (β := β)
  have b1 : AreBorders he u q a b fun γ β => IsRigidBorder he u q γ β ∧ β.m = 0 :=
    ⟨fun _ h => hasFewestUnknowns_of_m_eq_zero h.1.1 h.2, fun h => hm h.2,
      fun hγ hg h => ⟨(hr hγ hg).1 h.1, h.2⟩⟩
  have b2 : AreBorders he u q a b fun γ β => IsRigidBorder he u q γ β ∧ IsCompleted γ β :=
    ⟨fun hγ h => isLeastBorder_of_isRigidBorder hu hu0 hq ha.1 hγ h.1,
      fun h j => (h.2.2 j).mem_decayingPaths (h.1.1.1 j),
      fun hγ hg h => ⟨(hr hγ hg).1 h.1, (hr hγ hg).2 h.2⟩⟩
  have b3 : AreBorders he u q a b (IsNormalBorder he u q) :=
    ⟨fun _ h => hasFewestUnknowns_of_m_eq_zero h.1 h.2.1, fun h => hm h.2.1,
      fun hγ hg h => h.gauge hu hu0 hq hg fun t => (hγ.2.1 t).1⟩
  have hp' {p σ γ g β} (hσ : IsGenericSection he u q p σ) (hγ : IsTrajectory he u q a b γ)
      (hg : g ∈ gaugeGroup Y) (hβ : IsPlaneBorder he u q σ γ β) :=
    hβ.gauge hσ.1 hu hu0 (fun t => (hγ.2.1 t).1) hg hq
  have b4 {p} (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) :
      AreBorders he u q a b fun γ β => IsPlaneBorder he u q σ γ β ∧ β.m = 0 :=
    ⟨fun _ h => hasFewestUnknowns_of_m_eq_zero h.1.1 h.2, fun h => hm h.2,
      fun hγ hg h => ⟨hp' σ.2 hγ hg h.1, h.2⟩⟩
  have b5 {p} (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) :
      AreBorders he u q a b fun γ β => IsPlaneBorder he u q σ γ β ∧ IsCompleted γ β :=
    ⟨fun hγ h => isLeastBorder_of_isPlaneBorder hu hu0 hq ha.1 hγ h.1,
      fun h j => (h.2.2 j).mem_decayingPaths (h.1.1.1 j),
      fun hγ hg h => ⟨hp' σ.2 hγ hg h.1, (hr hγ hg).2 h.2⟩⟩
  have b6 {p} (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) :
      AreBorders he u q a b (IsNormalPlaneBorder he u q σ) :=
    ⟨fun _ h => hasFewestUnknowns_of_m_eq_zero h.1 h.2.1, fun h => hm h.2.1,
      fun hγ hg h => h.gauge hu hu0 hq hg σ.2.1 fun t => (hγ.2.1 t).1⟩
  have t1 (P) (hP : P ∈ rigidTrajectories he u q a b) : AreTrajectories he u q a b P := by
    obtain ⟨γ, hγ, -, -, rfl⟩ := hP
    exact isTrajectory_of_mem_unparametrisedOrbit hq d hγ
  have t2 (P) (hP : P ∈ rigidReducibleTrajectories he u q a b) : AreTrajectories he u q a b P := by
    obtain ⟨γ, hγ, -, -, -, rfl⟩ := hP
    exact isTrajectory_of_mem_unparametrisedOrbit hq d hγ
  have e1 : integralRigidReducible d' a b = ε a * ε b * integralRigidReducible d a b := by
    simp only [integralRigidReducible, hp]
    split_ifs
    · rw [key b2 t2]
      ring
    · exact key b3 t2
    · rw [key b1 t2]
      ring
    · exact key b1 t2
  have e2 (p) (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) :
      integralCutReducible d' σ a b = ε a * ε b * integralCutReducible d σ a b := by
    have t3 (P) (hP : P ∈ cutReducibleTrajectories he u q σ a b) :
        AreTrajectories he u q a b P := by
      obtain ⟨γ, hγ, -, -, -, rfl⟩ := hP
      exact isTrajectory_of_mem_gaugeOrbit hq d hγ
    simp only [integralCutReducible, hp]
    split_ifs
    · rw [key (b5 σ) t3]
      ring
    · exact key (b6 σ) t3
    · exact key (b4 σ) t3
  refine ⟨?_, e1, fun p σ => ⟨?_, e2 p σ⟩⟩
  · rw [integralRigid, integralRigid, e1, key b1 t1, ← mul_ite]
  · have t4 (P) (hP : P ∈ cutTrajectories he u q σ a b) : AreTrajectories he u q a b P := by
      obtain ⟨γ, hγ, -, -, rfl⟩ := hP
      exact isTrajectory_of_mem_gaugeOrbit hq d hγ
    rw [integralCut, integralCut, e2, key (b4 σ) t4, ← mul_ite]

end MonopoleFloer
