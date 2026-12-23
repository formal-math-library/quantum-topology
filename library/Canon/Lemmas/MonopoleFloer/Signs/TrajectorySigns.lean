/-
Signs of trajectories exist and are unique.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.Signs.Equations
import Canon.Lemmas.MonopoleFloer.Signs.OrientedPaths
import Canon.Lemmas.MonopoleFloer.Signs.Unknowns

/-!
# Signs of trajectories exist and are unique

The trajectories that the differential and the action of a curve count are classes modulo gauge, of
dimension one modulo translation or of dimension two at the zeros of a generic section, in the
blow-up or in its boundary.  Orientation data give each of them one sign.

## Main results

* `MonopoleFloer.isOrientedBy_of_conditions`: conditions on the equations and on the unknowns of
  borders that orient a trajectory.
* `MonopoleFloer.existsUnique_isSignOf_of_mem_rigidTrajectories`,
  `MonopoleFloer.existsUnique_isSignOf_of_mem_cutTrajectories`,
  `MonopoleFloer.existsUnique_isSignOf_of_mem_rigidReducibleTrajectories`,
  `MonopoleFloer.existsUnique_isSignOf_of_mem_cutReducibleTrajectories`: **the signs**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.MonopoleKnot
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

variable [ConnectedSpace Y]

/-- Borders with the conditions `E` and `C` orient a path. -/
theorem isOrientedBy_of_conditions
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) {S : Set ℝ}
    {B E C : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop}
    (hB : ∀ γ β, B γ β ↔ β.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y)
      (weightedPaths Y) (evalForms Y) ∧ E γ β ∧ C γ β)
    (hE : HasEquations he u q E S γ) (hC : HasUnknowns he u q C S γ) :
    IsOrientedBy he u q B S γ := by
  obtain ⟨n, w, hw, hi, hker, hE, hE'⟩ := hE
  obtain ⟨m, ψ, hψ, hon, h0, hC, hC'⟩ := hC
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  obtain ⟨Q, h1, h2⟩ := exists_isFraming_of_mem_span hu hu0 hq hγ (hN _ hc.1) (hN _ hc'.1) h₀ h₁ hψ
    hon h0 hw hi hker
  refine ⟨_, (hB _ _).2 ⟨h1, hE _ h2, hC n Q⟩, n, w, hw, h2, fun τ hτ β' hβ' => ?_⟩
  obtain ⟨h3, h4, h5⟩ := (hB _ _).1 hβ'
  obtain ⟨hm, h6⟩ := hC' τ hτ β' h5
  exact ⟨hm, h6, hE' τ hτ β' h3 h4⟩

omit [ConnectedSpace Y] in
/-- The gauge transforms of a path which is not constant up to gauge move. -/
private theorem velocity_gauge_ne_zero
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    (hc : ¬ IsConstantModuloGauge (e := e) he u γ) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    velocity (fun t => (γ t).gauge (e := e) he u g) ≠ 0 := fun h => hc fun t => by
  have hγ' := hγ.gauge hu hu0 hq hg
  have h1 := congrArg (fun c => BlownUp.gauge (e := e) he u (fun y => (g y)⁻¹) c)
    (eq_of_velocity_eq_zero he hγ'.1 hγ'.2.1 h t)
  simp only [gauge_inv_gauge hu0 hg] at h1
  exact ⟨fun _ => 1, const_mem_gaugeGroup norm_one, h1.trans (γ 0).gauge_one.symm⟩

variable
  (hq : IsTame he u q) (ha : IsAdmissiblePerturbation he u q) (d : OrientationData he u q)
  {p : Y} (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) {a b : CriticalClass he u q}

include hq ha

section Path

variable {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {C : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop}

include hγ

/-- **Rigid trajectories** have borders with the unknowns `C` and one sign for these borders. -/
theorem existsUnique_isSignOf_isRigidBorder (hc : ¬ IsConstantModuloGauge (e := e) he u γ)
    (hd : HasDimension he u q γ 1 ∨ HasReducibleDimension he u q γ 1 ∧ (∀ t, (γ t).radius = 0) ∧
      ¬(a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q))
    (hC : ∀ g ∈ gaugeGroup Y, HasUnknowns he u q C univ fun t => (γ t).gauge (e := e) he u g) :
    (∃ β, IsRigidBorder he u q γ β ∧ C γ β) ∧
      ∃! s, d.IsSignOf (fun γ β => IsRigidBorder he u q γ β ∧ C γ β) a b
        (unparametrisedOrbit (e := e) he u γ) s := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  have key (g) (hg : g ∈ gaugeGroup Y) : IsOrientedBy he u q
      (fun γ β => IsRigidBorder he u q γ β ∧ C γ β) univ fun t => (γ t).gauge (e := e) he u g := by
    have hγ' := hγ.gauge hu hu0 hq hg
    refine isOrientedBy_of_conditions hu hu0 hq ha.1 hγ' (fun γ β => and_assoc) ?_ (hC g hg)
    have hv := velocity_gauge_ne_zero hu hu0 hq hγ hc hg
    obtain hd | ⟨hd, hr, hab⟩ := hd
    · exact hasEquations_velocity hu hu0 hq ha.1 hγ' (mem_univ _) (fun _ _ _ _ => mem_univ _)
        (hd.gauge hu hu0 hq hg hγ fun _ _ _ => mem_univ _) hv
    · exact hasEquations_velocity hu hu0 hq ha.1 hγ' (T := boundaryVariations) (fun _ => rfl)
        (fun v hv hv0 F t => (add_zero _).trans
          (toTangent_radial_eq_zero hu hu0 hq hγ' hr ha.1 hab hv hv0 t))
        (hd.gauge hu hu0 hq hg hγ fun _ _ hv => hv) hv
  refine ⟨?_, ?_⟩
  · obtain ⟨β, hβ, -⟩ := key _ (const_mem_gaugeGroup norm_one)
    simp only [BlownUp.gauge_one] at hβ
    exact ⟨β, hβ⟩
  · have h1 : unparametrisedOrbit (e := e) he u γ =
        {κ | ∃ s ∈ (⊤ : AddSubgroup ℝ), κ ∈ gaugeOrbit (e := e) he u fun t => γ (t + s)} := by
      simp [unparametrisedOrbit]
    rw [h1]
    exact d.existsUnique_isSignOf hq ha.1 hγ (fun γ β h => h.1.1) ⊤ key

/-- **Trajectories at zeros of a section** have borders with the unknowns `C` and one sign for these
borders. -/
theorem existsUnique_isSignOf_isPlaneBorder (h0 : σ.1 (γ 0) = 0)
    (hd : HasDimension he u q γ 2 ∨ HasReducibleDimension he u q γ 2 ∧ (∀ t, (γ t).radius = 0) ∧
      ¬(a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q))
    (hC : ∀ g ∈ gaugeGroup Y, HasUnknowns he u q C {0} fun t => (γ t).gauge (e := e) he u g) :
    (∃ β, IsPlaneBorder he u q σ γ β ∧ C γ β) ∧
      ∃! s, d.IsSignOf (fun γ β => IsPlaneBorder he u q σ γ β ∧ C γ β) a b
        (gaugeOrbit (e := e) he u γ) s := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  have key (g) (hg : g ∈ gaugeGroup Y) : IsOrientedBy he u q
      (fun γ β => IsPlaneBorder he u q σ γ β ∧ C γ β) {0} fun t => (γ t).gauge (e := e) he u g := by
    have hγ' := hγ.gauge hu hu0 hq hg
    have h0' : σ.1 ((γ 0).gauge (e := e) he u g) = 0 := by
      rw [σ.2.1.apply_gauge hg (hγ.2.1 0).1, h0, mul_zero]
    have h2 := σ.2.2 a b _ hγ' h0'
    refine isOrientedBy_of_conditions hu hu0 hq ha.1 hγ' (fun γ β => and_assoc) ?_ (hC g hg)
    obtain hd | ⟨hd, hr, hab⟩ := hd
    · exact hasEquations_sectionDeriv hu hu0 hq ha.1 hγ' σ.2.1 h0' h2.1 (mem_univ _)
        (fun _ _ _ _ => mem_univ _) (hd.gauge hu hu0 hq hg hγ fun _ _ _ => mem_univ _)
    · exact hasEquations_sectionDeriv hu hu0 hq ha.1 hγ' σ.2.1 h0' (h2.2 hr)
        (T := boundaryVariations) (fun _ => rfl) (fun v hv hv0 F t => (add_zero _).trans
          (toTangent_radial_eq_zero hu hu0 hq hγ' hr ha.1 hab hv hv0 t))
        (hd.gauge hu hu0 hq hg hγ fun _ _ hv => hv)
  refine ⟨?_, ?_⟩
  · obtain ⟨β, hβ, -⟩ := key _ (const_mem_gaugeGroup norm_one)
    simp only [BlownUp.gauge_one] at hβ
    exact ⟨β, hβ⟩
  · have h1 : gaugeOrbit (e := e) he u γ =
        {κ | ∃ s ∈ (⊥ : AddSubgroup ℝ), κ ∈ gaugeOrbit (e := e) he u fun t => γ (t + s)} := by
      simp [AddSubgroup.mem_bot]
    rw [h1]
    exact d.existsUnique_isSignOf hq ha.1 hγ (fun γ β h => h.1.1) ⊥ key

end Path

variable {P : Set (ℝ → BlownUp Y)}

/-- **Rigid trajectories have unique signs.** -/
theorem existsUnique_isSignOf_of_mem_rigidTrajectories
    (hab : ¬(a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q))
    (hP : P ∈ rigidTrajectories he u q a b) :
    ∃! s, d.IsSignOf (fun γ β => IsRigidBorder he u q γ β ∧ β.m = 0) a b P s := by
  obtain ⟨γ, hγ, hc, hd, rfl⟩ := hP
  refine (existsUnique_isSignOf_isRigidBorder hq ha d hγ hc (.inl hd) fun g hg => ?_).2
  have hγ' := hγ.gauge d.contMDiff_field d.field_ne_zero hq hg
  exact hasUnknowns_zero d.contMDiff_field d.field_ne_zero hq ha.1 hγ'
    ((ha.2.1 a b _ hγ').2 hab)

/-- **Trajectories at zeros of a section**, in moduli spaces of dimension two, have unique signs. -/
theorem existsUnique_isSignOf_of_mem_cutTrajectories
    (hab : ¬(a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q))
    (hP : P ∈ cutTrajectories he u q σ a b) :
    ∃! s, d.IsSignOf (fun γ β => IsPlaneBorder he u q σ γ β ∧ β.m = 0) a b P s := by
  obtain ⟨γ, hγ, hd, h0, rfl⟩ := hP
  refine (existsUnique_isSignOf_isPlaneBorder hq ha d σ hγ h0 (.inl hd) fun g hg => ?_).2
  have hγ' := hγ.gauge d.contMDiff_field d.field_ne_zero hq hg
  exact hasUnknowns_zero d.contMDiff_field d.field_ne_zero hq ha.1 hγ'
    ((ha.2.1 a b _ hγ').2 hab)

/-- **Rigid reducible trajectories have unique signs**, also in the boundary obstructed case and in
the case with an outward solution. -/
theorem existsUnique_isSignOf_of_mem_rigidReducibleTrajectories
    (hP : P ∈ rigidReducibleTrajectories he u q a b) :
    (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q →
      ∃! s, d.IsSignOf (fun γ β => IsRigidBorder he u q γ β ∧ IsCompleted γ β) a b P s) ∧
    (a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q →
      ∃! s, d.IsSignOf (IsNormalBorder he u q) a b P s) ∧
    ((a ∈ stableClasses he u q ↔ b ∈ stableClasses he u q) →
      ∃! s, d.IsSignOf (fun γ β => IsRigidBorder he u q γ β ∧ β.m = 0) a b P s) := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  obtain ⟨γ, hγ, hc, hr, hd, rfl⟩ := hP
  refine ⟨fun ⟨h2, h3⟩ => ?_, fun ⟨h2, h3⟩ => ?_, fun h2 => ?_⟩
  · refine (existsUnique_isSignOf_isRigidBorder hq ha d hγ hc (.inr ⟨hd, hr, fun h =>
      notMem_unstableClasses hu hu0 hq h2 h.1⟩) fun g hg => ?_).2
    have hγ' := hγ.gauge hu hu0 hq hg
    exact hasUnknowns_obstructing hu hu0 hq ha.1 hγ' hr h2 h3 ((ha.2.1 a b _ hγ').1 ⟨h2, h3⟩)
  · have h1 : unparametrisedOrbit (e := e) he u γ =
        {κ | ∃ s ∈ (⊤ : AddSubgroup ℝ), κ ∈ gaugeOrbit (e := e) he u fun t => γ (t + s)} := by
      simp [unparametrisedOrbit]
    rw [h1]
    refine d.existsUnique_isSignOf hq ha.1 hγ (fun γ β h => h.1) ⊤ fun g hg => ?_
    have hγ' := hγ.gauge hu hu0 hq hg
    exact isOrientedBy_of_conditions hu hu0 hq ha.1 hγ'
      (fun γ β => and_congr_right fun _ => and_comm)
      (hasEquations_normal hu hu0 hq ha.1 hγ' hr h2 h3
        (hd.gauge hu hu0 hq hg hγ fun _ _ hv => hv) (velocity_gauge_ne_zero hu hu0 hq hγ hc hg))
      (hasUnknowns_zero hu hu0 hq ha.1 hγ' ((ha.2.1 a b _ hγ').2 fun h =>
        notMem_unstableClasses hu hu0 hq h3 h.2))
  · refine (existsUnique_isSignOf_isRigidBorder hq ha d hγ hc (.inr ⟨hd, hr, fun h =>
      notMem_unstableClasses hu hu0 hq (h2.2 h.2) h.1⟩) fun g hg => ?_).2
    have hγ' := hγ.gauge hu hu0 hq hg
    exact hasUnknowns_zero hu hu0 hq ha.1 hγ' ((ha.2.1 a b _ hγ').2 fun h =>
      notMem_unstableClasses hu hu0 hq (h2.1 h.1) h.2)

/-- **Reducible trajectories at zeros of a section**, in moduli spaces of dimension two, have unique
signs, also in the boundary obstructed case and in the case with an outward solution. -/
theorem existsUnique_isSignOf_of_mem_cutReducibleTrajectories
    (hP : P ∈ cutReducibleTrajectories he u q σ a b) :
    (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q →
      ∃! s, d.IsSignOf (fun γ β => IsPlaneBorder he u q σ γ β ∧ IsCompleted γ β) a b P s) ∧
    (a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q →
      ∃! s, d.IsSignOf (IsNormalPlaneBorder he u q σ) a b P s) ∧
    ((a ∈ stableClasses he u q ↔ b ∈ stableClasses he u q) →
      ∃! s, d.IsSignOf (fun γ β => IsPlaneBorder he u q σ γ β ∧ β.m = 0) a b P s) := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  obtain ⟨γ, hγ, hr, hd, h0, rfl⟩ := hP
  refine ⟨fun ⟨h, h2⟩ => ?_, fun ⟨h2, h3⟩ => ?_, fun h => ?_⟩
  · refine (existsUnique_isSignOf_isPlaneBorder hq ha d σ hγ h0 (.inr ⟨hd, hr, fun h' =>
      notMem_unstableClasses hu hu0 hq h h'.1⟩) fun g hg => ?_).2
    exact hasUnknowns_obstructing hu hu0 hq ha.1 (hγ.gauge hu hu0 hq hg) hr h h2
      ((ha.2.1 a b _ (hγ.gauge hu hu0 hq hg)).1 ⟨h, h2⟩)
  · have h1 : gaugeOrbit (e := e) he u γ =
        {κ | ∃ s ∈ (⊥ : AddSubgroup ℝ), κ ∈ gaugeOrbit (e := e) he u fun t => γ (t + s)} := by
      simp [AddSubgroup.mem_bot]
    rw [h1]
    refine d.existsUnique_isSignOf hq ha.1 hγ (fun γ β h => h.1) ⊥ fun g hg => ?_
    have hγ' := hγ.gauge hu hu0 hq hg
    have h0' : σ.1 ((γ 0).gauge (e := e) he u g) = 0 := by
      rw [σ.2.1.apply_gauge hg (hγ.2.1 0).1, h0, mul_zero]
    exact isOrientedBy_of_conditions hu hu0 hq ha.1 hγ'
      (fun γ β => and_congr_right fun _ => and_comm)
      (hasEquations_normalPlane hu hu0 hq ha.1 hγ' σ.2.1 h0' ((σ.2.2 a b _ hγ' h0').2 hr) hr h2 h3
        (hd.gauge hu hu0 hq hg hγ fun _ _ hv => hv))
      (hasUnknowns_zero hu hu0 hq ha.1 hγ' ((ha.2.1 a b _ hγ').2 fun h =>
        notMem_unstableClasses hu hu0 hq h3 h.2))
  · refine (existsUnique_isSignOf_isPlaneBorder hq ha d σ hγ h0 (.inr ⟨hd, hr, fun h' =>
      notMem_unstableClasses hu hu0 hq (h.2 h'.2) h'.1⟩) fun g hg => ?_).2
    exact hasUnknowns_zero hu hu0 hq ha.1 (hγ.gauge hu hu0 hq hg)
      ((ha.2.1 a b _ (hγ.gauge hu hu0 hq hg)).2 fun h' =>
        notMem_unstableClasses hu hu0 hq (h.1 h'.1) h'.2)

end MonopoleFloer
