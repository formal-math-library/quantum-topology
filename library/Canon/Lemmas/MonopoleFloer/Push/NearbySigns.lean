/-
Signs of trajectories near hills.
-/
import Canon.Lemmas.MonopoleFloer.Push.Crossings
import Canon.Lemmas.MonopoleFloer.Push.NearbyCrossings
import Canon.Lemmas.MonopoleFloer.Push.SectionLimits
import Canon.Lemmas.MonopoleFloer.Push.SlowPhases
import Canon.Lemmas.MonopoleFloer.Push.UniformTerms
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.MonopoleFloer.Push.VelocityProducts
import Canon.Lemmas.MonopoleFloer.Signs.JoinedLimits
import Canon.Lemmas.MonopoleFloer.Signs.PhasedSigns

/-!
# Signs near hills

Trajectories of the data with hills which tend to a trajectory of the datum without a hill have the
sign of an operator over the cylinder.  Its kernel is oriented by the trajectory which is the limit.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsPlacedLift`: lifts of critical points whose signs
  are known.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.Controls`: equations which control those near hills.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.eventually_isRigidSign_iff`: **rigid trajectories.**
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.eventually_isCutSign_iff`: **trajectories at zeros
  of a section.**
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

/-- The end of a segment. -/
private theorem segment_one {X : Type*} [AddCommGroup X] [Module ℝ X] (b b' : X) :
    (1 - 1 : ℝ) • b + (1 : ℝ) • b' = b' := by
  simp

variable {D : SliceDatum} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {e : D.LimitPath → ℤ}

section Kernels

variable (he : IsPathSign ρ e) {S T : D.PlacedTerm} {S' T' : ℕ → D.PlacedTerm}
  {ε δ : ℕ → ℤ} (hS : ∀ᶠ n in atTop, AreJoined e S (S' n) (ε n))
  (hT : ∀ᶠ n in atTop, AreJoined e T (T' n) (δ n)) {c : ℝ →ᵇ D.ZeroTerm}
  {c' : ℕ → ℝ →ᵇ D.ZeroTerm} (h₁ : Tendsto c atTop (𝓝 S.1.2)) (h₀ : Tendsto c atBot (𝓝 T.1.2))
  (h₁' : ∀ᶠ n in atTop, Tendsto (c' n) atTop (𝓝 (S' n).1.2))
  (h₀' : ∀ᶠ n in atTop, Tendsto (c' n) atBot (𝓝 (T' n).1.2)) {k : ℕ}
  {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ} (hi : (withForms (D.line c) ℓ).IsInvertible)
  (hK : ∃ K, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v,
    ‖v‖ ≤ K * (‖D.line ((1 - z) • c + z • c' n) v‖ + ‖ℓ v‖))

include he hS hT h₁ h₀ h₁' h₀' hi hK

/-- **Nearby operators** are invertible with the same conditions, and their signs are known. -/
theorem IsPathSign.eventually_eq : ∀ᶠ n in atTop, (withForms (D.line (c' n)) ℓ).IsInvertible ∧
    ρ (.inl (S' n)) (.inl (T' n)) (withForms (D.line (c' n)) ℓ) =
      ε n * δ n * ρ (.inl S) (.inl T) (withForms (D.line c) ℓ) := by
  obtain ⟨K, hK⟩ := hK
  filter_upwards [hS, hT, h₁', h₀', hK] with n h1 h2 h3 h4 h5
  refine he.eq_of_areJoined h1 h2 h₁ h3 h₀ h4 hi fun z hz v hv hv' => ?_
  refine norm_le_zero_iff.1 ((h5 z hz v).trans_eq ?_)
  rw [hv, hv', norm_zero, norm_zero, add_zero, mul_zero]

/-- **The kernels of nearby operators converge.** -/
private theorem exists_tendsto_kernel
    (hlim : ∀ v, D.line c v = 0 → Tendsto (fun n => D.line (c' n) v) atTop (𝓝 0))
    {v : Fin k → D.spinc.pairs.jets} (hv : ∀ j, D.line c (v j) = 0)
    (hd : 0 < (Matrix.of fun i j => ℓ (v j) i).det) :
    ∃ v' : ℕ → Fin k → D.spinc.pairs.jets, (∀ j, Tendsto (fun n => v' n j) atTop (𝓝 (v j))) ∧
      ∀ᶠ n in atTop, (∀ j, D.line (c' n) (v' n j) = 0) ∧
        HasKernelSign (ρ (.inl (S' n)) (.inl (T' n))) (D.line (c' n))
          (![] : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume) (v' n)
            (ε n * δ n * ρ (.inl S) (.inl T) (withForms (D.line c) ℓ)) := by
  have h1 := he.eventually_eq hS hT h₁ h₀ h₁' h₀' hi hK
  let v' (n : ℕ) (j : Fin k) : D.spinc.pairs.jets :=
    ((withForms (D.line (c' n)) ℓ).inverse (0, ℓ (v j))).1
  have h2 : ∀ᶠ n in atTop, ∀ j, D.line (c' n) (v' n j) = 0 ∧ ℓ (v' n j) = ℓ (v j) := by
    filter_upwards [h1] with n hn j
    have h3 := hn.1.self_apply_inverse (0, ℓ (v j))
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  refine ⟨v', fun j => ?_, ?_⟩
  · obtain ⟨K, hK⟩ := hK
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h3 := (hlim _ (hv j)).norm.const_mul K
    rw [norm_zero, mul_zero] at h3
    refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ h3
    filter_upwards [h2, hK] with n h4 h5
    have h6 := h5 1 ⟨zero_le_one, le_rfl⟩ (v' n j - v j)
    have h7 : D.line ((1 - 1 : ℝ) • c + (1 : ℝ) • c' n) = D.line (c' n) :=
      congrArg D.line (segment_one c (c' n))
    rw [h7, map_sub, map_sub, (h4 j).1, (h4 j).2, zero_sub, norm_neg, sub_self, norm_zero,
      add_zero] at h6
    exact h6
  · filter_upwards [h1, h2] with n h3 h4
    refine ⟨fun j => (h4 j).1, h3.2 ▸ .of_withForms h3.1 ?_⟩
    simpa only [(h4 _).2] using hd

end Kernels

/-- Orientations of the plane do not change under rotations. -/
private theorem conj_exp_mul (r : ℝ) (z w : ℂ) : starRingEnd ℂ (Complex.exp (r * Complex.I) * z) *
    (Complex.exp (r * Complex.I) * w) = starRingEnd ℂ z * w := by
  have h := Complex.conj_mul' (Complex.exp (r * Complex.I))
  rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow] at h
  rw [map_mul]
  linear_combination (starRingEnd ℂ z * w) * h

/-- Classes off the boundary are neither stable nor unstable. -/
private theorem notMem_of_radius_pos {a : D.BlownUpClass} {c : BlownUp D.Slice}
    (hc : a.IsRepresentedBy _ _ _ c) (h : 0 < c.radius) :
    a ∉ stableClasses D.isLocalFrameOn D.field D.perturbation ∧
      a ∉ unstableClasses D.isLocalFrameOn D.field D.perturbation := by
  have h1 {c'} (hc' : a.IsRepresentedBy _ _ _ c') : c'.radius ≠ 0 :=
    (hc.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc').1 ▸ h.ne'
  exact ⟨fun ⟨_, hc', h, _⟩ => h1 hc' h, fun ⟨_, hc', h, _⟩ => h1 hc' h⟩

/-- Limits of a path at other times. -/
private theorem _root_.MonopoleFloer.TendsToPoint.comp {l l' : Filter ℝ} {γ : ℝ → BlownUp D.Slice}
    {c : BlownUp D.Slice} (h : TendsToPoint D.frame l γ c) {f : ℝ → ℝ} (hf : Tendsto f l' l) :
    TendsToPoint D.frame l' (fun t => γ (f t)) c :=
  ⟨fun w ε hε => hf.eventually (h.1 w ε hε), h.2.1.comp hf,
    fun w ε hε => hf.eventually (h.2.2 w ε hε)⟩

/-- The same phase for another perturbation. -/
private def Phase.perturb {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (h : IsTame D.isLocalFrameOn D.field q) (η : D.Phase) : (D.perturb h).Phase where
  toFun := η.toFun
  early := η.early
  late := η.late
  contMDiff := η.contMDiff
  eventually_early := η.eventually_early
  eventually_late := η.eventually_late

/-- The same phase at other times. -/
private def Phase.shift (η : D.Phase) (s : ℝ) : D.Phase where
  toFun t := η.toFun (t + s)
  early := η.early
  late := η.late
  contMDiff := η.contMDiff.comp
    ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  eventually_early := (tendsto_atBot_add_const_right _ s tendsto_id).eventually η.eventually_early
  eventually_late := (tendsto_atTop_add_const_right _ s tendsto_id).eventually η.eventually_late

namespace Push

variable {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} (P : D.Push p σ k)

/-- The critical points near a hill as limits of operators over the cylinder. -/
def placed (n : ℕ) (X : (P.datum n).Point) : D.PlacedTerm :=
  SliceDatum.placed (D := P.datum n) (P.isAdmissiblePerturbation n) X

section Bridge

variable {P} {n : ℕ} {x y : (P.datum n).BlownUpClass} {X Y : (P.datum n).Point} {g : D.turns}
  {δ : ℝ → BlownUp D.Slice} {η : D.Phase} {b' c' : ℝ →ᵇ D.ZeroTerm}
  (h : (P.datum n).IsPhased x y X Y g δ (η.perturb (P.isTame n)) b' c')

include h

/-- The limits of the terms of a trajectory near a hill. -/
private theorem tendsto_terms : Tendsto c' atTop (𝓝 (g • P.placed n Y).1.2) ∧
    Tendsto c' atBot (𝓝 (P.placed n X).1.2) :=
  IsPhased.tendsto (D := P.datum n) (P.isAdmissiblePerturbation n) h

/-- The limits of the equation of a trajectory near a hill. -/
private theorem line_mem_lines :
    D.line c' ∈ D.lines (-1) (by norm_num) (g • P.placed n Y).1.2 (P.placed n X).1.2 :=
  IsPhased.line_mem_lines (D := P.datum n) (P.isAdmissiblePerturbation n) h

/-- The velocity of a trajectory near a hill. -/
private theorem exists_velocity : ∃ u : D.spinc.pairs.jets, D.spinc.pairs.jetValue u =
    turnLp η.gauge (D.pathLp (velocity δ)) ∧ D.line c' u = 0 := by
  obtain ⟨u, hu, hu0⟩ := IsPhased.exists_velocity (D := P.datum n) (P.isAdmissiblePerturbation n) h
  have h2 : D.line c' u = 0 := hu0
  have h1 : D.spinc.pairs.jetValue u = turnLp η.gauge (D.pathLp (velocity δ)) := hu
  exact ⟨u, h1, h2⟩

/-- Solutions of the linearised equation along a trajectory near a hill. -/
private theorem exists_path {v : D.spinc.pairs.jets} (hv : D.line c' v = 0) :
    ∃ w ∈ decayingPaths D.Slice, pathOperator D.isLocalFrameOn D.field
      (P.datum n).perturbation δ (fun _ => 0) w = 0 ∧
        D.spinc.pairs.jetValue v = turnLp η.gauge (D.pathLp w) :=
  IsPhased.exists_path (D := P.datum n) (P.isAdmissiblePerturbation n) h hv

variable (hρ : D.IsLimitLine ρ) {d : (P.datum n).OrientationData}
  {μ : (P.datum n).BlownUpClass → ℤ} (hd : GivesSigns (D := P.datum n) (fun s t =>
    ρ (Sum.map (P.placed n) id s) (Sum.map (P.placed n) id t)) d μ)
  (hX : X.1 = d.representative x ∧ 0 < X.1.radius) (hY : Y.1 = d.representative y ∧ 0 < Y.1.radius)

omit h in
include hX hY in
/-- Trajectories between critical points off the boundary are not obstructed by it. -/
private theorem not_mem_or_mem : ¬ (x ∈ stableClasses _ _ _ ∨ y ∈ unstableClasses _ _ _) :=
  not_or.2 ⟨(notMem_of_radius_pos (D := P.datum n) (hX.1 ▸ (d.isOrientation x).1) hX.2).1,
    (notMem_of_radius_pos (D := P.datum n) (hY.1 ▸ (d.isOrientation y).1) hY.2).2⟩

include hρ hd hX hY

/-- The signs of rigid trajectories near a hill. -/
private theorem isRigidSign_iff {u : D.spinc.pairs.jets}
    (hu : D.spinc.pairs.jetValue u = turnLp η.gauge (D.pathLp (velocity δ)))
    (hu0 : D.line c' u = 0) {s : ℤ}
    (hs : HasKernelSign (ρ (.inl (g • P.placed n Y)) (.inl (P.placed n X))) (D.line c')
      (![] : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume) ![u] s) (t : ℤ) :
    (P.datum n).IsRigidSign d x y (unparametrisedOrbit D.isLocalFrameOn D.field δ) t ↔
      t = μ x * μ y * s :=
  IsPhased.isRigidSign_iff (D := P.datum n) (P.isAdmissiblePerturbation n) h hρ hd hX.1 hY.1
    (not_mem_or_mem hX hY) hu hu0 hs t

/-- The signs of trajectories near a hill at zeros of the section. -/
private theorem isCutSign_iff (h0 : (P.cut n).1 (δ 0) = 0) {w : Fin 2 → ExtendedPath D.Slice}
    {v : Fin 2 → D.spinc.pairs.jets} (hw : ∀ j, w j ∈ decayingPaths D.Slice ∧
      D.spinc.pairs.jetValue (v j) = turnLp η.gauge (D.pathLp (w j)))
    (hp : 0 < (starRingEnd ℂ (sectionDeriv (P.cut n).1 δ
      fun t => toTangent D.frame (δ t) (w 0 t).2) *
        sectionDeriv (P.cut n).1 δ fun t => toTangent D.frame (δ t) (w 1 t).2).im)
    (hv0 : ∀ j, D.line c' (v j) = 0) {s : ℤ}
    (hs : HasKernelSign (ρ (.inl (g • P.placed n Y)) (.inl (P.placed n X))) (D.line c')
      (![] : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume) v s) (t : ℤ) :
    (P.datum n).IsCutSign d x y (gaugeOrbit D.isLocalFrameOn D.field δ) t (P.cut n) ↔
      t = μ x * μ y * s :=
  IsPhased.isCutSign_iff (D := P.datum n) (P.isAdmissiblePerturbation n) h hρ hd hX.1 hY.1
    (not_mem_or_mem hX hY) (P.cut n).2 h0 hw hp hv0 hs t

end Bridge

/-- The representatives of the lifts `x n` tend to `A`.  They are joined to the limit `S`, and with
the signs `μ n` of the classes this gives the sign `m`. -/
def IsPlacedLift (e : D.LimitPath → ℤ) (d : ∀ n, (P.datum n).OrientationData)
    (μ : ∀ n, (P.datum n).BlownUpClass → ℤ) (x : ∀ n, (P.datum n).BlownUpClass) (A : D.Point)
    (S : D.PlacedTerm) (m : ℤ) : Prop :=
  ∃ X : ∀ n, (P.datum n).Point, TendsToPair D.frame (fun n => (X n).1) A.1 ∧ ∀ᶠ n in atTop,
    (X n).1 = (d n).representative (x n) ∧ 0 < (X n).1.radius ∧
      ∃ ε, μ n (x n) = m * ε ∧ ε * ε = 1 ∧ AreJoined e S (P.placed n (X n)) ε

variable (k) in
/-- The equation with the terms `c₀` controls the equations near hills, for trajectories from `x n`
to `y n` which tend to `γ`.  The equation along `γ` has the terms `c`. -/
def Controls (x y : ∀ n, (P.datum n).BlownUpClass) (γ : ℝ → BlownUp D.Slice)
    (c c₀ : ℝ →ᵇ D.ZeroTerm) : Prop :=
  ∀ {γ' : ℕ → ℝ → BlownUp D.Slice} {η : ℕ → D.Phase} {c' : ℕ → ℝ →ᵇ D.ZeroTerm},
    (∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) →
    (∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
      MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (γ' n t))) →
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ‖c' n t - c t -
      hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2) • D.normalTerm (γ t)‖ ≤ ε) →
    ∀ {l : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin l → ℝ}, (withForms (D.line c₀) ℓ).IsInvertible →
      (∃ K, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v,
        ‖v‖ ≤ K * (‖D.line ((1 - z) • c₀ + z • c' n) v‖ + ‖ℓ v‖)) ∧
      ∀ v, D.line c₀ v = 0 → Tendsto (fun n => D.line (c' n) v) atTop (𝓝 0)

variable {P} (hk : D.IsHillFor 0 k)
  (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {a b : D.BlownUpClass}
  {x y : ∀ n, (P.datum n).BlownUpClass}

section Nearby

variable {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ) {A B : D.Point} {g : D.turns}
  {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t)) {X Y : ∀ n, (P.datum n).Point}

include hk hD hγ hc

/-- The terms of nearby trajectories after gauge transformations of the cylinder. -/
private theorem exists_terms {δ : ℕ → ℝ → BlownUp D.Slice} {η : ℕ → D.Phase}
    (h0 : ∀ n, (η n).early = 0) (hδ : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (δ n) ∧
      TendsToPoint D.frame atBot (δ n) (X n).1 ∧
      TendsToPoint D.frame atTop (fun t => turnPhase (η n).late (δ n t))
        ((Y n).1.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)))
    (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
        MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (δ n t))) :
    ∃ b' c' : ℕ → ℝ →ᵇ D.ZeroTerm,
      (∀ᶠ n in atTop, (P.datum n).IsPhased (x n) (y n) (X n) (Y n) g (δ n)
        ((η n).perturb (P.isTame n)) (b' n) (c' n)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ‖c' n t - c t -
        hillRate k ((δ n t).radius ^ 2 / P.radius n ^ 2) • D.normalTerm (γ t)‖ ≤ ε := by
  have h1 (n : ℕ) : ∃ b' c' : ℝ →ᵇ D.ZeroTerm, (IsTrajectory _ _ _ (x n) (y n) (δ n) ∧
      TendsToPoint D.frame atBot (δ n) (X n).1 ∧
      TendsToPoint D.frame atTop (fun t => turnPhase (η n).late (δ n t))
        ((Y n).1.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)) →
        (P.datum n).IsPhased (x n) (y n) (X n) (Y n) g (δ n) ((η n).perturb (P.isTame n)) b' c') ∧
      ∀ t C, (∀ y, |deriv (fun s => (η n).toFun s y) t| ≤ C) →
        ‖c' t - turnTerm ((η n).turn t) (b' t)‖ ≤ C := by
    by_cases hn : IsTrajectory _ _ _ (x n) (y n) (δ n) ∧
      TendsToPoint D.frame atBot (δ n) (X n).1 ∧
      TendsToPoint D.frame atTop (fun t => turnPhase (η n).late (δ n t))
        ((Y n).1.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
    · obtain ⟨b', c', h2⟩ := SliceDatum.exists_isPhased (D := P.datum n) (x := X n) (y := Y n)
        (g := g) (η := (η n).perturb (P.isTame n)) hn.1 (h0 n) hn.2.1 hn.2.2
      exact ⟨b', c', fun _ => h2, h2.norm_sub_le⟩
    · obtain ⟨c', -, h2⟩ := (η n).exists_line_turnJets 0
      exact ⟨0, c', fun h => (hn h).elim, h2⟩
  choose b' c' h2 h3 using h1
  have h4 := hδ.mono h2
  exact ⟨b', c', h4, fun ε hε => P.eventually_norm_turned_le hk hγ (hδ.mono fun n hn => hn.1) hη
    hc (h4.mono fun n hn => hn.isPointTerm) h3 hε⟩

variable {γ' : ℕ → ℝ → BlownUp D.Slice} (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n))
  (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ)
  (h₀ : TendsToPoint D.frame atBot γ A.1) (h₁ : TendsToPoint D.frame atTop γ (g • B).1)

include hγ' h h₀ h₁

/-- Nearby trajectories after gauge transformations of the cylinder. -/
private theorem exists_isPhased (hX : TendsToPair D.frame (fun n => (X n).1) A.1)
    (hY : TendsToPair D.frame (fun n => (Y n).1) B.1)
    (hx : ∀ᶠ n in atTop, (x n).IsRepresentedBy _ _ _ (X n).1)
    (hy : ∀ᶠ n in atTop, (y n).IsRepresentedBy _ _ _ (Y n).1) :
    ∃ (δ : ℕ → ℝ → BlownUp D.Slice) (η : ℕ → D.Phase) (b' c' : ℕ → ℝ →ᵇ D.ZeroTerm),
      (∀ᶠ n in atTop, δ n ∈ gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field (γ' n)) ∧
      (∀ᶠ n in atTop, (P.datum n).IsPhased (x n) (y n) (X n) (Y n) g (δ n)
        ((η n).perturb (P.isTame n)) (b' n) (c' n)) ∧
      (∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
        fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
          MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (δ n t))) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ‖c' n t - c t -
        hillRate k ((δ n t).radius ^ 2 / P.radius n ^ 2) • D.normalTerm (γ t)‖ ≤ ε := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨G, η, hG, hlim, hη⟩ := P.exists_phase hk hγ hγ' h h₀ h₁ hX
    (hY.gauge hu hu0 (.of_forall fun n => (Y n).2.1.1) B.2.1.1 (coe_mem_gaugeGroup g)) hx
    (hy.mono fun n hn => hn.gauge hu hu0 (P.isTame n) (coe_mem_gaugeGroup g))
  obtain ⟨b', c', h1, h2⟩ := exists_terms (Y := Y) hk hD hγ hc (fun n => (hG n).2)
    ((hγ'.and hlim).mono fun n hn =>
      ⟨hn.1.gauge hu hu0 (P.isTame n) (hG n).1, hn.2.1, hn.2.2⟩) hη
  exact ⟨_, η, b', c', .of_forall fun n => ⟨G n, (hG n).1, rfl⟩, h1, hη, h2⟩

variable {c₀ : ℝ →ᵇ D.ZeroTerm} (hc₀ : P.Controls k x y γ c c₀) {S T : D.PlacedTerm}
  (h₁' : Tendsto c₀ atTop (𝓝 (g • S).1.2)) (h₀' : Tendsto c₀ atBot (𝓝 T.1.2))
  (hρ : D.IsLimitLine ρ) (he : IsPathSign ρ e) {d' : ∀ n, (P.datum n).OrientationData}
  {μ' : ∀ n, (P.datum n).BlownUpClass → ℤ} {m m' : ℤ} (hx : P.IsPlacedLift e d' μ' x A T m)
  (hy : P.IsPlacedLift e d' μ' y B S m')

include hc₀ h₁' h₀' he hx hy

/-- **The kernels of nearby equations converge**, and their signs are known. -/
private theorem exists_kernels {l : ℕ} {v : Fin l → D.spinc.pairs.jets}
    (hv0 : ∀ j, D.line c₀ (v j) = 0) {s : ℤ}
    (hs : HasKernelSign (ρ (.inl (g • S)) (.inl T)) (D.line c₀)
      (![] : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume) v s) :
    ∃ (X Y : ∀ n, (P.datum n).Point) (δ : ℕ → ℝ → BlownUp D.Slice) (η : ℕ → D.Phase)
      (b' c' : ℕ → ℝ →ᵇ D.ZeroTerm) (v' : ℕ → Fin l → D.spinc.pairs.jets),
      (∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
        fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
          MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (δ n t))) ∧
      (∀ j, Tendsto (fun n => v' n j) atTop (𝓝 (v j))) ∧ ∀ᶠ n in atTop,
        δ n ∈ gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field (γ' n) ∧
        (P.datum n).IsPhased (x n) (y n) (X n) (Y n) g (δ n) ((η n).perturb (P.isTame n)) (b' n)
          (c' n) ∧
        ((X n).1 = (d' n).representative (x n) ∧ 0 < (X n).1.radius) ∧
        ((Y n).1 = (d' n).representative (y n) ∧ 0 < (Y n).1.radius) ∧
        (∀ j, D.line (c' n) (v' n j) = 0) ∧
        ∃ s', HasKernelSign (ρ (.inl (g • P.placed n (Y n))) (.inl (P.placed n (X n))))
          (D.line (c' n)) (![] : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume) (v' n) s' ∧
            μ' n (x n) * μ' n (y n) * s' = m * m' * s := by
  obtain ⟨X, hX, hX'⟩ := hx
  obtain ⟨Y, hY, hY'⟩ := hy
  obtain ⟨ε, hε⟩ := (hX'.mono fun n hn => hn.2.2).choice
  obtain ⟨δ', hδ'⟩ := (hY'.mono fun n hn => hn.2.2).choice
  obtain ⟨δ, η, b', c', h2, h3, hη, h4⟩ := exists_isPhased hk hD hγ hc hγ' h h₀ h₁ hX hY
    (hX'.mono fun n hn => hn.1 ▸ ((d' n).isOrientation (x n)).1)
    (hY'.mono fun n hn => hn.1 ▸ ((d' n).isOrientation (y n)).1)
  obtain ⟨ℓ, hi, hdet, rfl⟩ := hs.exists_withForms
  obtain ⟨hK, hlim⟩ := hc₀ (h3.mono fun n hn => hn.isTrajectory) hη h4 hi
  obtain ⟨v', hv', h6⟩ := exists_tendsto_kernel he (S' := fun n => g • P.placed n (Y n))
    (T' := fun n => P.placed n (X n)) (hδ'.mono fun n hn => he.areJoined_smul hn.2.2 g)
    (hε.mono fun n hn => hn.2.2) h₁' h₀' (h3.mono fun n hn => (tendsto_terms hn).1)
    (h3.mono fun n hn => (tendsto_terms hn).2) hi hK hlim hv0 hdet
  refine ⟨X, Y, δ, η, b', c', v', hη, hv', ?_⟩
  filter_upwards [h2, h3, hX', hY', hε, hδ', h6] with n h2 h3 hX hY hε hδ h6
  refine ⟨h2, h3, ⟨hX.1, hX.2.1⟩, ⟨hY.1, hY.2.1⟩, h6.1, _, h6.2, ?_⟩
  rw [hε.1, hδ.1]
  linear_combination (m * m' * ρ (.inl (g • S)) (.inl T) (withForms (D.line c₀) ℓ)) *
    (δ' n * δ' n * hε.2.1 + hδ.2.1)

variable (hd : ∀ n, GivesSigns (D := P.datum n) (fun s t =>
  ρ (Sum.map (P.placed n) id s) (Sum.map (P.placed n) id t)) (d' n) (μ' n))

include hρ hd

/-- **The signs of rigid trajectories near hills.** -/
theorem eventually_isRigidSign_iff {v : D.spinc.pairs.jets}
    (hv : D.spinc.pairs.jetValue v = D.pathLp (velocity γ)) (hv0 : D.line c₀ v = 0) {s : ℤ}
    (hs : HasKernelSign (ρ (.inl (g • S)) (.inl T)) (D.line c₀)
      (![] : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume) ![v] s) :
    ∀ᶠ n in atTop, ∀ t, (P.datum n).IsRigidSign (d' n) (x n) (y n)
      (unparametrisedOrbit D.isLocalFrameOn D.field (γ' n)) t ↔ t = m * m' * s := by
  have hv1 : ∀ j, D.line c₀ (![v] j) = 0 := Fin.forall_fin_one.2 hv0
  obtain ⟨X, Y, δ, η, b', c', v', hη, hv', h1⟩ := exists_kernels hk hD hγ hc hγ' h h₀ h₁ hc₀ h₁' h₀'
    he hx hy hv1 hs
  obtain ⟨t₀, ht₀⟩ : ∃ t, velocity γ t ≠ 0 := by
    by_contra! h2
    obtain ⟨ℓ, -, h3, -⟩ := hs.exists_withForms
    have h4 := pathLp_sub (zero_mem (decayingPaths D.Slice)) (zero_mem (decayingPaths D.Slice))
    rw [sub_self, sub_self, ← show velocity γ = 0 from funext h2, ← hv,
      ← map_zero D.spinc.pairs.jetValue] at h4
    rw [D.spinc.pairs.injective_jetValue h4] at h3
    simp at h3
  let χ : ContDiffBump t₀ := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨h3, h4⟩ := P.eventually_inner_velocity_pos hk hD hγ
    (h1.mono fun n hn => hn.2.1.isTrajectory) hη χ.contDiff χ.hasCompactSupport (fun t => χ.nonneg)
      ⟨t₀, χ.pos_of_mem_ball (Metric.mem_ball_self χ.rOut_pos), ht₀⟩
  have h5 : ∀ᶠ n in atTop, 0 < ⟪D.pathLp fun t => χ t • velocity γ t,
      D.spinc.pairs.jetValue (v' n 0)⟫ := by
    refine Tendsto.eventually_const_lt h3 ?_
    rw [← hv]
    exact tendsto_const_nhds.inner ((D.spinc.pairs.jetValue.continuous.tendsto _).comp (hv' 0))
  filter_upwards [h1, h4, h5] with n ⟨hδ, hP, hX, hY, hv0', s', hs', hμ⟩ h4 h5 t
  obtain ⟨u, hu, hu0⟩ := exists_velocity hP
  obtain ⟨M, hM⟩ := hs'.exists_matrix hv0' (v := ![u]) (Fin.forall_fin_one.2 hu0)
  have h6 : u = M 0 0 • v' n 0 := by simpa using hM 0
  have h7 : 0 < M 0 0 := by
    have h8 := congrArg D.spinc.pairs.jetValue h6
    rw [map_smul] at h8
    have h9 := (congrArg (fun z => ⟪D.pathLp fun t => χ t • velocity γ t, z⟫)
      (hu.symm.trans h8)).trans (real_inner_smul_right _ _ _)
    exact (mul_pos_iff_of_pos_right h5).1 (h9 ▸ h4)
  have h8 := hs'.comp_matrix (B := M) (by rwa [Matrix.det_unique])
  rw [← funext hM] at h8
  obtain ⟨G, hG, h9⟩ := hδ
  have h10 : unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field (δ n) =
      unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field (γ' n) :=
    unparametrisedOrbit_eq D.field_ne_zero ⟨0, G, hG, by simpa only [add_zero] using h9⟩
  rw [← h10, ← hμ]
  exact isRigidSign_iff hP hρ (hd n) hX hY hu hu0 h8 t

/-- **The signs of trajectories near hills at zeros of a section.** -/
theorem eventually_isCutSign_iff {w : Fin 2 → ExtendedPath D.Slice} {v : Fin 2 → D.spinc.pairs.jets}
    (hw : ∀ j, w j ∈ decayingPaths D.Slice ∧ D.spinc.pairs.jetValue (v j) = D.pathLp (w j))
    (hp : 0 < (starRingEnd ℂ (sectionDeriv σ γ fun t => toTangent D.frame (γ t) (w 0 t).2) *
      sectionDeriv σ γ fun t => toTangent D.frame (γ t) (w 1 t).2).im)
    (hv0 : ∀ j, D.line c₀ (v j) = 0) {s : ℤ}
    (hs : HasKernelSign (ρ (.inl (g • S)) (.inl T)) (D.line c₀)
      (![] : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume) v s)
    (h0 : ∀ᶠ n in atTop, (P.cut n).1 (γ' n 0) = 0) :
    ∀ᶠ n in atTop, ∀ t, (P.datum n).IsCutSign (d' n) (x n) (y n)
      (gaugeOrbit D.isLocalFrameOn D.field (γ' n)) t (P.cut n) ↔ t = m * m' * s := by
  obtain ⟨X, Y, δ, η, b', c', v', hη, hv', h1⟩ := exists_kernels hk hD hγ hc hγ' h h₀ h₁ hc₀ h₁' h₀'
    he hx hy hv0 hs
  obtain ⟨w', hw'⟩ := (h1.mono fun n hn => show ∃ w' : Fin 2 → ExtendedPath D.Slice, ∀ j,
      (w' j ∈ decayingPaths D.Slice ∧ pathOperator D.isLocalFrameOn D.field
        (P.datum n).perturbation (δ n) (fun _ => 0) (w' j) = 0) ∧
        D.spinc.pairs.jetValue (v' n j) = turnLp (η n).gauge (D.pathLp (w' j)) by
    choose w' h2 h3 h4 using fun j => exists_path hn.2.1 (hn.2.2.2.2.1 j)
    exact ⟨w', fun j => ⟨⟨h2 j, h3 j⟩, h4 j⟩⟩).choice
  have h2 (j : Fin 2) := P.tendsto_sectionDeriv hk hγ (h1.mono fun n hn => hn.2.1.isTrajectory) hη
    (hw j).1 (hw'.mono fun n hn => (hn j).1) <| by
      rw [← (hw j).2]
      exact ((D.spinc.pairs.jetValue.continuous.tendsto _).comp (hv' j)).congr'
        (hw'.mono fun n hn => (hn j).2.trans ((η n).turnLp_pathLp (hn j).1.1))
  have h3 := Complex.continuous_im.continuousAt.tendsto.comp
    (((Complex.continuous_conj.tendsto _).comp (h2 0)).mul (h2 1))
  filter_upwards [h1, hw', h3.eventually_const_lt hp, h0, hγ'] with n
    ⟨hδ, hP, hX, hY, hv0', s', hs', hμ⟩ hw' h3 h0 hγ' t
  rw [← gaugeOrbit_eq D.field_ne_zero hδ, ← hμ]
  refine isCutSign_iff hP hρ (hd n) hX hY ?_ (fun j => ⟨(hw' j).1.1, (hw' j).2⟩) ?_ hv0' hs' t
  · obtain ⟨G, hG, h4⟩ := hδ
    rw [h4]
    exact ((P.cut n).2.1.1 _ _ hG (hγ'.2.1 0).1).trans (mul_eq_zero_of_right _ h0)
  · simpa only [Function.comp_apply, conj_exp_mul] using h3

end Nearby

section Crossing

variable {γ' : ℕ → ℝ → BlownUp D.Slice}
  (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) (hx : P.IsFirstLift x a)
  (hy : P.IsSecondLift y a) {A : D.Point} (h0 : A.1.radius = 0) (hA : a.IsRepresentedBy _ _ _ A.1)
  (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' fun _ => A.1)
  (hρ : D.IsLimitLine ρ) (he : IsPathSign ρ e) {κ : ℤ} (hκ : IsCrossingSign hD ρ A h0 κ)
  {d' : ∀ n, (P.datum n).OrientationData}
  {μ' : ∀ n, (P.datum n).BlownUpClass → ℤ} {m m' : ℤ}
  (hx' : P.IsPlacedLift e d' μ' x A (SliceDatum.placed hD A) m)
  (hy' : P.IsPlacedLift e d' μ' y A (raised hD A h0) m')
  (hd : ∀ n, GivesSigns (D := P.datum n) (fun s t =>
    ρ (Sum.map (P.placed n) id s) (Sum.map (P.placed n) id t)) (d' n) (μ' n))

include hk hγ' hx hy hA h hρ he hκ hx' hy' hd

/-- **The signs of trajectories over the top of a hill.** -/
theorem eventually_isRigidSign_iff_of_crossing : ∀ᶠ n in atTop, ∀ t,
    (P.datum n).IsRigidSign (d' n) (x n) (y n)
      (unparametrisedOrbit D.isLocalFrameOn D.field (γ' n)) t ↔ t = -(m * m' * κ) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨s, hs⟩ := (Push.exists_radius_eq hx hy hγ').choice
  obtain ⟨X, hX, hX'⟩ := hx'
  obtain ⟨Y, hY, hY'⟩ := hy'
  obtain ⟨ε, hε⟩ := (hX'.mono fun n hn => hn.2.2).choice
  obtain ⟨ε', hε'⟩ := (hY'.mono fun n hn => hn.2.2).choice
  have hγ := hA.isTrajectory_const
  have hl {l : Filter ℝ} : TendsToPoint D.frame l (fun _ => A.1) A.1 :=
    ⟨fun w ε hε => .of_forall fun t y => by simpa using hε, tendsto_const_nhds,
      fun w ε hε => .of_forall fun t y => by simpa using hε⟩
  have hl' : TendsToPoint D.frame atTop (fun _ => A.1) ((1 : D.turns) • A).1 :=
    (one_smul D.turns A).symm ▸ hl
  obtain ⟨G, η, hG, hlim, hη⟩ := P.exists_phase hk hγ hγ' h hl hl' hX
    (hY.gauge hu hu0 (.of_forall fun n => (Y n).2.1.1) A.2.1.1 (coe_mem_gaugeGroup 1))
    (hX'.mono fun n hn => hn.1 ▸ ((d' n).isOrientation (x n)).1)
    (hY'.mono fun n hn => (hn.1 ▸ ((d' n).isOrientation (y n)).1 :
      (y n).IsRepresentedBy _ _ _ (Y n).1).gauge hu hu0 (P.isTame n) (coe_mem_gaugeGroup 1))
  let δ (n : ℕ) (t : ℝ) := (γ' n (t + s n)).gauge (e := D.frame) D.isLocalFrameOn D.field (G n)
  let η' (n : ℕ) := (η n).shift (s n)
  have hδ : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (δ n) ∧
      TendsToPoint D.frame atBot (δ n) (X n).1 ∧
      TendsToPoint D.frame atTop (fun t => turnPhase (η' n).late (δ n t))
        ((Y n).1.gauge (e := D.frame) D.isLocalFrameOn D.field
          fun y => ((1 : D.turns).1 y : ℂ)) := by
    filter_upwards [hγ', hlim] with n h1 h2
    exact ⟨IsTrajectory.comp_add_const (h1.gauge hu hu0 (P.isTame n) (hG n).1) (s n),
      h2.1.comp (tendsto_atBot_add_const_right _ (s n) tendsto_id),
      h2.2.comp (tendsto_atTop_add_const_right _ (s n) tendsto_id)⟩
  have hs' : ∀ᶠ n in atTop, (δ n 0).radius ^ 2 / P.radius n ^ 2 = 1 / 2 := hs.mono fun n hn => by
    show (γ' n (0 + s n)).radius ^ 2 / P.radius n ^ 2 = 1 / 2
    rw [zero_add, hn]
  have hη' (m : ℕ) (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame m (fun y _ => deriv (fun s => (η' n).toFun s y) t, 0) < r ∧
        MonopoleFloer.IsNear D.frame m r A.1 (turnPhase ((η' n).toFun t) (δ n t)) := by
    filter_upwards [hη m r hr] with n hn t
    refine ⟨?_, (hn (t + s n)).2⟩
    have h1 (y : D.Slice) := deriv_comp_add_const (fun s => (η n).toFun s y) (s n) t
    simpa only [η', Phase.shift, h1] using (hn (t + s n)).1
  have hc (t : ℝ) : D.IsPointTerm A.1 (BoundedContinuousFunction.const ℝ (D.pointTerm A.1) t) :=
    isPointTerm_pointTerm A
  obtain ⟨b', c', h1, h2⟩ := exists_terms (Y := Y) (η := η') hk hD hγ hc (fun n => (hG n).2) hδ hη'
  let r := 1 - rate D.isLocalFrameOn D.field D.perturbation A.1
  let f (t : ℝ) : ℝ := r * max 0 (min t 1)
  have hf : Continuous f := by fun_prop
  have hf0 : ∀ᶠ t in atBot, f t = 0 := by
    filter_upwards [eventually_le_atBot 0] with t ht
    simp only [f]
    rw [max_eq_left ((min_le_left _ _).trans ht), mul_zero]
  have hf1 : ∀ᶠ t in atTop, f t = r := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp only [f]
    rw [min_eq_right ht, max_eq_right zero_le_one, mul_one]
  have hfb (t : ℝ) : ‖D.pointTerm A.1 + f t • D.normalTerm A.1‖ ≤
      ‖D.pointTerm A.1‖ + |r| * ‖D.normalTerm A.1‖ := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left 0 (min t 1))]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg r) (max_le zero_le_one (min_le_right _ _))
  let c₀ : ℝ →ᵇ D.ZeroTerm := .ofNormedAddCommGroup
    (fun t => D.pointTerm A.1 + f t • D.normalTerm A.1) (by fun_prop) _ hfb
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hest⟩ := exists_norm_le_of_const hk (hδ.mono fun n hn => hn.1) hD
    hη' hc h2 h0 hy.1 hA hx (fun _ => rfl) hs' hf hf0 hf1 (c₀ := c₀) fun _ => rfl
  let ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ := .pi fun _ =>
    innerSL ℝ (D.pathLp fun t => (0, (0, fun y => χ t • A.1.spinor y))) ∘L D.spinc.pairs.jetValue
  obtain ⟨hi, hκ'⟩ := hκ hf hf0 hf1 (c := c₀) (fun _ => rfl) hχ hχc hχ0 hχ1 (ℓ := ℓ) fun _ _ => rfl
  obtain ⟨hK, hneg⟩ := hest (ℓ := ℓ) fun _ _ => rfl
  have h4 := he.eventually_eq (S := raised hD A h0) (T := SliceDatum.placed hD A)
    (S' := fun n => (1 : D.turns) • P.placed n (Y n)) (T' := fun n => P.placed n (X n))
    (hε'.mono fun n hn => (one_smul D.turns (P.placed n (Y n))).symm ▸ hn.2.2)
    (hε.mono fun n hn => hn.2.2) (c := c₀)
    (tendsto_const_nhds.congr' (hf1.mono fun t ht => by
      exact congrArg (fun z : ℝ => D.pointTerm A.1 + z • D.normalTerm A.1) ht.symm))
    (tendsto_const_nhds.congr' (hf0.mono fun t ht => by
      show D.pointTerm A.1 = D.pointTerm A.1 + f t • D.normalTerm A.1
      rw [ht, zero_smul, add_zero]))
    (h1.mono fun n hn => (tendsto_terms hn).1) (h1.mono fun n hn => (tendsto_terms hn).2) hi hK
  filter_upwards [h1, h4, hneg, hX', hY', hε, hε'] with n hP h4 hneg hX hY hε hε' t
  obtain ⟨u, hu, hu0⟩ := exists_velocity hP
  have h5 := HasKernelSign.of_neg (hρ.orients (.inl ((1 : D.turns) • P.placed n (Y n)))
    (.inl (P.placed n (X n)))) (isGlueing_limits 1 (.inl ((1 : D.turns) • P.placed n (Y n)))
      (.inl (P.placed n (X n))) (.inl (P.placed n (X n)))).whole (line_mem_lines hP) h4.1 hu0
        (hneg u hu0 hu)
  have h6 := isRigidSign_iff hP hρ (hd n) ⟨hX.1, hX.2.1⟩ ⟨hY.1, hY.2.1⟩ hu hu0 h5 t
  have h7 : unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field (δ n) =
      unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field (γ' n) :=
    unparametrisedOrbit_eq D.field_ne_zero ⟨s n, G n, (hG n).1, rfl⟩
  rw [← h7, h6, h4.2, hκ', hε.1, hε'.1]
  have h8 : m * ε n * (m' * ε' n) * -(ε' n * ε n * κ) = -(m * m' * κ) := by
    linear_combination -(m * m' * κ) * (ε' n * ε' n * hε.2.1 + hε'.2.1)
  rw [h8]

end Crossing

end Push

end FurtherProofs.MonopoleKnot.SliceDatum
