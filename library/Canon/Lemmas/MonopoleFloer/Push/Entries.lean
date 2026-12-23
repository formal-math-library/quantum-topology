/-
The matrices of data with hills.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Exists
import Canon.Lemmas.MonopoleFloer.Degrees.Irreducible
import Canon.Lemmas.MonopoleFloer.Push.FiniteTrajectories
import Canon.Lemmas.MonopoleFloer.Push.InnerSlope
import Canon.Lemmas.MonopoleFloer.Push.LiftFamilies
import Canon.Lemmas.MonopoleFloer.Push.LiftRates
import Canon.Lemmas.MonopoleFloer.Push.LiftedTrajectories
import Canon.Lemmas.MonopoleFloer.Push.LimitDegrees
import Canon.Lemmas.MonopoleFloer.Push.Orientations
import Canon.Lemmas.MonopoleFloer.Push.Paths
import Canon.Lemmas.MonopoleFloer.Push.RateBounds
import Canon.Lemmas.MonopoleFloer.Push.SignedCounts
import Canon.Lemmas.MonopoleFloer.Push.SmallRates
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.MonopoleFloer.Sections.Limit

/-!
# The matrices near a hill

The perturbations with hills tend to a perturbation of monopole Floer theory.  Rigid trajectories
between lifts of its classes, and the zeros of the sections among the trajectories in dimension two,
tend to those for the limit, and each of these has exactly one in its neighbourhood.  So the signed
counts between lifts are those of the limit.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.eventually_entries_eq`: the counts between first
  lifts of classes off the boundary.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_entries`: all counts between lifts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} (hf : HasFlatConnection D.isLocalFrameOn D.field)
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
  (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) {k : ℝ → ℝ}
  (hk : D.IsHillFor 0 k) {P : D.Push p σ k} {x y : ∀ n, (P.datum n).BlownUpClass}
  {a b : D.BlownUpClass}

include hf

/-- **Rigid trajectories near a hill** have the count of those to which they tend. -/
theorem Push.eventually_integralRigid_eq (hx : ∀ᶠ n in atTop, x n ∈ irreducibleClasses _ _ _)
    (hy : ∀ᶠ n in atTop, y n ∈ irreducibleClasses _ _ _) {r : ℤ}
    (hr : ∀ᶠ n in atTop, (P.datum n).degree (x n) - (P.datum n).degree (y n) = r)
    {A₀ : Set (ℝ → BlownUp D.Slice)} (h₀ : A₀.Nonempty → r = 1)
    (hfin : (unparametrisedOrbit D.isLocalFrameOn D.field '' A₀).Finite)
    (hex : ∀ γ ∈ A₀, ∃ γ', MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ ∧
      ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n))
    (huniq : ∀ γ ∈ A₀, ∀ (φ : ℕ → ℕ) (γ₁ γ₂ : ℕ → ℝ → BlownUp D.Slice), StrictMono φ →
      MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ₁ γ →
      MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ₂ γ →
      (∀ᶠ i in atTop, IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ₁ i) ∧
        IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ₂ i)) →
      ∀ᶠ i in atTop, γ₂ i ∈ unparametrisedOrbit D.isLocalFrameOn D.field (γ₁ i))
    (hinj : ∀ γ ∈ A₀, ∀ δ ∈ A₀, ∀ γ' δ', (∀ᶠ n in atTop, ∀ t, IsConfiguration D.frame (γ' n t)) →
      MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ →
      MonopoleFloer.TendsToPath D.isLocalFrameOn D.field δ' δ →
      (∃ᶠ n in atTop, δ' n ∈ unparametrisedOrbit D.isLocalFrameOn D.field (γ' n)) →
        δ ∈ unparametrisedOrbit D.isLocalFrameOn D.field γ)
    (hlim : r = 1 → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ γ : ℕ → ℝ → BlownUp D.Slice,
      (∀ i, IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ i)) → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (s : ℕ → ℝ), ∃ γ₀ ∈ A₀,
          MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun i t => γ (ψ i) (t + s i)) γ₀)
    {d' : ∀ n, (P.datum n).OrientationData} {R₀ : Set (ℝ → BlownUp D.Slice) → ℤ → Prop}
    (hsign : ∀ γ ∈ A₀, ∀ γ', MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ →
      (∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) → ∀ᶠ n in atTop, ∀ s,
        (P.datum n).IsRigidSign (d' n) (x n) (y n)
          (unparametrisedOrbit D.isLocalFrameOn D.field (γ' n)) s ↔
        R₀ (unparametrisedOrbit D.isLocalFrameOn D.field γ) s) :
    ∀ᶠ n in atTop, integralRigid (d' n) (x n) (y n) =
      signedCount (unparametrisedOrbit D.isLocalFrameOn D.field '' A₀) R₀ := by
  have hu0 := D.field_ne_zero
  let A (n : ℕ) : Set (ℝ → BlownUp D.Slice) := {γ | IsTrajectory _ _ _ (x n) (y n) γ ∧
    ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ ∧
    HasDimension (P.datum n).isLocalFrameOn (P.datum n).field (P.datum n).perturbation γ 1}
  have hA (h : r = 1) : ∀ᶠ n in atTop, ∀ γ, IsTrajectory _ _ _ (x n) (y n) γ → γ ∈ A n := by
    filter_upwards [hx, hy, hr] with n hx hy hr γ hγ
    have h1 := (hasDimension_iff (D := P.datum n) hf (P.isAdmissiblePerturbation n) hγ hx hy
      (n := 1)).2 (hr.trans h)
    refine ⟨hγ, fun hc => ?_, h1⟩
    have h2 := (exists_eq_const (D := P.datum n) hγ hc).1
    rw [h2, sub_self] at hr
    omega
  have key := eventually_signedCount_eq (O := unparametrisedOrbit D.isLocalFrameOn D.field)
    (L := MonopoleFloer.TendsToPath D.isLocalFrameOn D.field) (A₀ := A₀) (A := A) (R₀ := R₀)
    (R := fun n => (P.datum n).IsRigidSign (d' n) (x n) (y n)) hfin ?_ ?_ ?_ ?_
  · filter_upwards [key, hx] with n hn hx
    rw [← hn, integralRigid_eq _ fun h => disjoint_left.1 (disjoint_classes _).1 hx h]
    refine congrArg (signedCount · _) (Set.ext fun P => ?_)
    exact ⟨fun ⟨γ, h1, h2, h3, h4⟩ => ⟨γ, ⟨h1, h2, h3⟩, h4.symm⟩,
      fun ⟨γ, ⟨h1, h2, h3⟩, h4⟩ => ⟨γ, h1, h2, h3, h4.symm⟩⟩
  · intro γ hγ
    obtain ⟨γ', h5, h6⟩ := hex γ hγ
    exact ⟨γ', h5, (h6.and (hA (h₀ ⟨γ, hγ⟩))).mono fun n hn => hn.2 _ hn.1⟩
  · exact fun γ hγ γ' h1 h2 => hsign γ hγ γ' h1 (h2.mono fun n hn => hn.1)
  · intro γ hγ δ hδ γ' δ' h0 h1 h2 h3
    refine (unparametrisedOrbit_eq hu0 (hinj γ hγ δ hδ γ' δ' (h0.mono fun n hn => hn.1.2.1) h1 h2
      (h3.mono fun n hn => ?_))).symm
    rw [hn]
    exact mem_unparametrisedOrbit_self hu0 _
  · intro φ hφ γ hγ
    have hr1 : r = 1 := by
      obtain ⟨i, hx, hy, hr⟩ := (hφ.tendsto_atTop.eventually (hx.and (hy.and hr))).exists
      rw [← hr]
      exact (hasDimension_iff (D := P.datum (φ i)) hf (P.isAdmissiblePerturbation _) (hγ i).1 hx hy
        (n := 1)).1 (hγ i).2.2
    obtain ⟨ψ, hψ, s, γ₀, hγ₀, h1⟩ := hlim hr1 φ hφ γ fun i => (hγ i).1
    refine ⟨γ₀, hγ₀, fun δ hδ h2 δ' h3 h4 => ?_⟩
    obtain ⟨s', h8⟩ := h1.exists_of_mem_unparametrisedOrbit hu0
      (h2 ▸ mem_unparametrisedOrbit_self hu0 γ₀)
    obtain ⟨i, hi⟩ := (huniq δ hδ _ _ _ (hφ.comp hψ) (h3.comp (hφ.comp hψ)) h8
      (((hφ.comp hψ).tendsto_atTop.eventually h4).mono fun i hi =>
        ⟨hi.1, ((hγ (ψ i)).1.comp_add_const _).comp_add_const _⟩)).exists
    refine ⟨ψ i, ?_⟩
    refine Eq.trans (unparametrisedOrbit_eq hu0 ⟨s' + s i, ?_⟩).symm (unparametrisedOrbit_eq hu0 hi)
    simpa only [add_assoc] using mem_gaugeOrbit_self hu0 fun t => γ (ψ i) (t + (s' + s i))

include ha hσ hk

/-- **Rigid trajectories near a hill**, for trajectories which can be replaced. -/
theorem Push.eventually_integralRigid_eq_of_isLiftable
    (hx : ∀ᶠ n in atTop, x n ∈ irreducibleClasses _ _ _)
    (hy : ∀ᶠ n in atTop, y n ∈ irreducibleClasses _ _ _) {r : ℤ}
    (hr : ∀ᶠ n in atTop, (P.datum n).degree (x n) - (P.datum n).degree (y n) = r)
    {A₀ : Set (ℝ → BlownUp D.Slice)} {T : Set (ℝ → Tangent D.Slice)}
    (h₀ : ∀ γ ∈ A₀, r = 1 ∧ P.IsLiftable x y a b γ T ∧
      ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ ∧
      HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ 1)
    (hfin : (unparametrisedOrbit D.isLocalFrameOn D.field '' A₀).Finite)
    (hlim : r = 1 → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ γ : ℕ → ℝ → BlownUp D.Slice,
      (∀ i, IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ i)) → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (s : ℕ → ℝ), ∃ γ₀ ∈ A₀,
          MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun i t => γ (ψ i) (t + s i)) γ₀)
    {d' : ∀ n, (P.datum n).OrientationData} {R₀ : Set (ℝ → BlownUp D.Slice) → ℤ → Prop}
    (hsign : ∀ γ ∈ A₀, ∀ γ', MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ →
      (∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) → ∀ᶠ n in atTop, ∀ s,
        (P.datum n).IsRigidSign (d' n) (x n) (y n)
          (unparametrisedOrbit D.isLocalFrameOn D.field (γ' n)) s ↔
        R₀ (unparametrisedOrbit D.isLocalFrameOn D.field γ) s) :
    ∀ᶠ n in atTop, integralRigid (d' n) (x n) (y n) =
      signedCount (unparametrisedOrbit D.isLocalFrameOn D.field '' A₀) R₀ := by
  refine Push.eventually_integralRigid_eq hf hx hy hr (fun ⟨γ, hγ⟩ => (h₀ γ hγ).1) hfin
    (fun γ hγ => ?_) (fun γ hγ φ γ₁ γ₂ hφ h1 h2 h3 => ?_) (fun γ hγ δ hδ γ' δ' h0 h1 h2 h3 => ?_)
    hlim hsign
  · obtain ⟨-, h1, h2, h3⟩ := h₀ γ hγ
    exact (h1.exists_tendsToPath ha hσ hk).1 h3 h2
  · obtain ⟨-, h4, h5, h6⟩ := h₀ γ hγ
    exact (h4.eventually_mem_orbit ha hσ hk hφ h1 h2 h3).1 h6 h5
  · obtain ⟨-, h4, h5, -⟩ := h₀ γ hγ
    obtain ⟨-, h6, h7, -⟩ := h₀ δ hδ
    exact (mem_orbit_of_tendsToPath h4.isTrajectory h6.isTrajectory h0 h1 h2).2 h7 h3

/-- **The zeros of sections near a hill** have the count of those to which they tend. -/
theorem Push.eventually_integralCut_eq (hx : ∀ᶠ n in atTop, x n ∈ irreducibleClasses _ _ _)
    (hy : ∀ᶠ n in atTop, y n ∈ irreducibleClasses _ _ _) {r : ℤ}
    (hr : ∀ᶠ n in atTop, (P.datum n).degree (x n) - (P.datum n).degree (y n) = r)
    {A₀ : Set (ℝ → BlownUp D.Slice)} {T : Set (ℝ → Tangent D.Slice)}
    (h₀ : ∀ γ ∈ A₀, r = 2 ∧ P.IsLiftable x y a b γ T ∧ σ (γ 0) = 0 ∧
      HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ 2)
    (hfin : (gaugeOrbit D.isLocalFrameOn D.field '' A₀).Finite)
    (hlim : r = 2 → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ γ : ℕ → ℝ → BlownUp D.Slice,
      (∀ i, IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ i) ∧ (P.cut (φ i)).1 (γ i 0) = 0) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ γ₀ ∈ A₀,
          MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun i => γ (ψ i)) γ₀)
    {d' : ∀ n, (P.datum n).OrientationData} {R₀ : Set (ℝ → BlownUp D.Slice) → ℤ → Prop}
    (hsign : ∀ γ ∈ A₀, ∀ γ', MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ →
      (∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n) ∧ (P.cut n).1 (γ' n 0) = 0) →
        ∀ᶠ n in atTop, ∀ s, (P.datum n).IsCutSign (d' n) (x n) (y n)
          (gaugeOrbit D.isLocalFrameOn D.field (γ' n)) s (P.cut n) ↔
        R₀ (gaugeOrbit D.isLocalFrameOn D.field γ) s) :
    ∀ᶠ n in atTop, integralCut (d' n) (P.cut n) (x n) (y n) =
      signedCount (gaugeOrbit D.isLocalFrameOn D.field '' A₀) R₀ := by
  have hu0 := D.field_ne_zero
  let A (n : ℕ) : Set (ℝ → BlownUp D.Slice) := {γ | IsTrajectory _ _ _ (x n) (y n) γ ∧
    HasDimension (P.datum n).isLocalFrameOn (P.datum n).field (P.datum n).perturbation γ 2 ∧
    (P.cut n).1 (γ 0) = 0}
  have hA (h : r = 2) : ∀ᶠ n in atTop, ∀ γ, IsTrajectory _ _ _ (x n) (y n) γ →
      (P.cut n).1 (γ 0) = 0 → γ ∈ A n := by
    filter_upwards [hx, hy, hr] with n hx hy hr γ hγ h0
    exact ⟨hγ, (hasDimension_iff (D := P.datum n) hf (P.isAdmissiblePerturbation n) hγ hx hy
      (n := 2)).2 (hr.trans h), h0⟩
  have key := eventually_signedCount_eq (O := gaugeOrbit D.isLocalFrameOn D.field)
    (L := MonopoleFloer.TendsToPath D.isLocalFrameOn D.field) (A₀ := A₀) (A := A) (R₀ := R₀)
    (R := fun n P' s => (P.datum n).IsCutSign (d' n) (x n) (y n) P' s (P.cut n)) hfin ?_ ?_ ?_ ?_
  · filter_upwards [key, hx] with n hn hx
    rw [← hn, integralCut_eq _ _ fun h => disjoint_left.1 (disjoint_classes _).1 hx h]
    refine congrArg (signedCount · _) (Set.ext fun P => ?_)
    exact ⟨fun ⟨γ, h1, h2, h3, h4⟩ => ⟨γ, ⟨h1, h2, h3⟩, h4.symm⟩,
      fun ⟨γ, ⟨h1, h2, h3⟩, h4⟩ => ⟨γ, h1, h2, h3, h4.symm⟩⟩
  · intro γ hγ
    obtain ⟨h1, h2, h3, h4⟩ := h₀ γ hγ
    obtain ⟨γ', h5, h6⟩ := (h2.exists_tendsToPath ha hσ hk).2 h4 h3
    exact ⟨γ', h5, (h6.and (hA h1)).mono fun n hn => hn.2 _ hn.1.1 hn.1.2⟩
  · exact fun γ hγ γ' h1 h2 => hsign γ hγ γ' h1 (h2.mono fun n hn => ⟨hn.1, hn.2.2⟩)
  · intro γ hγ δ hδ γ' δ' h0 h1 h2 h3
    have h4 := h₀ γ hγ
    have h5 := h₀ δ hδ
    refine (gaugeOrbit_eq hu0 ((mem_orbit_of_tendsToPath h4.2.1.isTrajectory h5.2.1.isTrajectory
      (h0.mono fun n hn => hn.1.2.1) h1 h2).1 (h3.mono fun n hn => ?_))).symm
    rw [hn]
    exact mem_gaugeOrbit_self hu0 _
  · intro φ hφ γ hγ
    have hr1 : r = 2 := by
      obtain ⟨i, hx, hy, hr⟩ := (hφ.tendsto_atTop.eventually (hx.and (hy.and hr))).exists
      rw [← hr]
      exact (hasDimension_iff (D := P.datum (φ i)) hf (P.isAdmissiblePerturbation _) (hγ i).1 hx hy
        (n := 2)).1 (hγ i).2.1
    obtain ⟨ψ, hψ, γ₀, hγ₀, h1⟩ := hlim hr1 φ hφ γ fun i => ⟨(hγ i).1, (hγ i).2.2⟩
    refine ⟨γ₀, hγ₀, fun δ hδ h2 δ' h3 h4 => ?_⟩
    obtain ⟨-, h5, h6, h7⟩ := h₀ δ hδ
    have h8 := h1.of_mem_gaugeOrbit hu0 (h2 ▸ mem_gaugeOrbit_self hu0 γ₀)
    have h10 := (hφ.comp hψ).tendsto_atTop.eventually h4
    obtain ⟨i, hi⟩ := ((h5.eventually_mem_orbit ha hσ hk (hφ.comp hψ) (h3.comp (hφ.comp hψ)) h8
      (h10.mono fun i hi => ⟨hi.1, (hγ (ψ i)).1⟩)).2 h7 h6
      (h10.mono fun i hi => ⟨hi.2.2, (hγ (ψ i)).2.2⟩)).exists
    exact ⟨ψ i, gaugeOrbit_eq hu0 hi⟩

omit hf ha hσ hk in
/-- Limits of zeros of the sections up to gauge transformations are zeros. -/
theorem Push.apply_eq_zero_of_tendsToPair (P : D.Push p σ k) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {c : ℕ → BlownUp D.Slice} {c₀ : BlownUp D.Slice} (hc : ∀ i, IsConfiguration D.frame (c i))
    (h0 : ∀ i, (P.cut (φ i)).1 (c i) = 0) (hc₀ : IsConfiguration D.frame c₀)
    {g : ℕ → D.Slice → ℂ} (hg : ∀ i, g i ∈ gaugeGroup D.Slice)
    (h : TendsToPair D.frame (fun i => (c i).gauge D.isLocalFrameOn D.field (g i)) c₀) :
    σ c₀ = 0 := by
  refine P.eq_zero_of_tendsToPair hφ (fun i => (hc i).gauge (SeibergWitten.contMDiff_direction _ _
    D.contMDiff_field D.field_ne_zero) (hg i) D.field_ne_zero) hc₀ h fun i => ?_
  rw [(P.cut (φ i)).2.1.apply_gauge (hg i) (hc i).1, h0, mul_zero]

open Classical in
omit hf ha hσ hk in
/-- First lifts are lifts. -/
theorem Push.IsFirstLift.isLiftIn (h : P.IsFirstLift x a) : P.IsLiftIn (Ioi (1 / 4)) x a := by
  refine Push.IsLiftIn.mono h ?_
  split_ifs
  exacts [Ioo_subset_Ioi_self, Ioi_subset_Ioi (by norm_num)]

omit hσ in
/-- The small perturbations do not matter for the rates near the hills. -/
theorem Push.eventually_neg_lt_rate (hx : P.IsLiftIn univ x a) (hy : P.IsLiftIn univ y b) {B K : ℝ}
    (hB : ∀ᶠ n in atTop, ∀ γ, IsTrajectory _ _ _ (x n) (y n) γ →
      ∀ t, |rate D.isLocalFrameOn D.field D.perturbation (γ t)| ≤ B) (hK : B < K) :
    ∀ᶠ n in atTop, ∀ γ, IsTrajectory _ _ _ (x n) (y n) γ → ∀ t, (γ t).radius ≤ P.radius n →
      -K < rate D.isLocalFrameOn D.field (D.perturbation + P.family.map (P.small n)) (γ t) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  by_contra h
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop ((not_eventually.1 h).and_eventually hB)
  simp only [not_forall, not_lt] at h1
  choose γ hγ t ht hK' using fun i => (h1 i).1
  obtain ⟨ψ, hψ, a', b', γ₀, h3, -, -, -, ⟨g, hg, h7⟩, -⟩ := (Push.exists_subseq hf ha hk hx hy hφ
    (fun i => (hγ i).comp_add_const (t i)) (.inl rfl)).1
  simp only [zero_add] at h7
  have hc (i : ℕ) := (hγ (ψ i)).2.1 (t (ψ i))
  have hr : (γ₀ 0).radius = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' h7.tendsto_radius
      (P.isPush.tendsto.comp (hφ.comp hψ).tendsto_atTop) fun i => ht (ψ i)) (h3.2.1 0).2.1
  have h8 := h7.tendsto_rate_sub hu hu0 hq P.family
    (P.tendsto_small.comp (hφ.comp hψ).tendsto_atTop) (fun i => (hc i).gauge
      (SeibergWitten.contMDiff_direction _ _ hu hu0) (hg i) hu0) (h3.2.1 0) hr
  obtain ⟨i, hi⟩ := (h8.eventually_const_lt (show B - K < 0 by linarith)).exists
  rw [rate_gauge hu hu0 (isTame_add hu hu0 hq (P.family.isTame _)) (hg i) (hc i).1,
    rate_gauge hu hu0 hq (hg i) (hc i).1] at hi
  have h9 := hK' (ψ i)
  have h10 := (abs_le.1 ((h1 (ψ i)).2 _ (hγ (ψ i)) (t (ψ i)))).1
  simp only [Function.comp_apply] at hi
  linarith

variable {deg : D.BlownUpClass → ℤ}
  (hdeg : MonopoleFloer.IsDegree D.isLocalFrameOn D.field D.perturbation deg)
  {d : D.OrientationData} {d' : ∀ n, (P.datum n).OrientationData} {Q : Set D.BlownUpClass}
  {i j : ∀ n, D.BlownUpClass → (P.datum n).BlownUpClass} (hd : P.IsOriented d d' Q i j)
  (haQ : a ∈ Q) (hbQ : b ∈ Q) (hda : ∀ᶠ n in atTop, (P.datum n).degree (i n a) = deg a)

include hdeg hd haQ hbQ hda

/-- **Entries off the boundary.** -/
theorem Push.eventually_entries_eq (haS : a ∉ stableClasses _ _ _) (hbU : b ∉ unstableClasses _ _ _)
    (hx : P.IsFirstLift (fun n => i n a) a) (hy : P.IsFirstLift (fun n => i n b) b)
    (hdb : ∀ᶠ n in atTop, (P.datum n).degree (i n b) = deg b) : ∀ᶠ n in atTop,
      integralRigid (d' n) (i n a) (i n b) = integralRigid d a b ∧
      integralCut (d' n) (P.cut n) (i n a) (i n b) = integralCut d ⟨σ, hσ⟩ a b := by
  have hr := (hda.and hdb).mono fun n hn => congrArg₂ (· - ·) hn.1 hn.2
  have hx0 := hx.isLiftIn.eventually_mem_irreducibleClasses (Ioi_subset_Ioi (by norm_num))
  have hy0 := hy.isLiftIn.eventually_mem_irreducibleClasses (Ioi_subset_Ioi (by norm_num))
  have hfin := (finite_trajectories hf ha hσ a b).1 haS hbU
  have hcases {γ : ℝ → BlownUp D.Slice} (h : IsTrajectory _ _ _ a b γ)
      (h0 : ∀ t, 0 < (γ t).radius) : P.IsLiftable (fun n => i n a) (fun n => i n b) a b γ univ :=
    ⟨h, .inl ⟨rfl, h0, hx, hy⟩⟩
  refine Eventually.and ?_ ?_
  · rw [integralRigid_eq _ haS]
    have h1 : rigidTrajectories _ _ _ a b = unparametrisedOrbit D.isLocalFrameOn D.field ''
        {γ | IsTrajectory _ _ _ a b γ ∧ ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ ∧
          HasDimension D.isLocalFrameOn D.field D.perturbation γ 1} :=
      Set.ext fun P => ⟨fun ⟨γ, h1, h2, h3, h4⟩ => ⟨γ, ⟨h1, h2, h3⟩, h4.symm⟩,
        fun ⟨γ, ⟨h1, h2, h3⟩, h4⟩ => ⟨γ, h1, h2, h3, h4.symm⟩⟩
    rw [h1] at hfin ⊢
    refine Push.eventually_integralRigid_eq_of_isLiftable hf ha hσ hk hx0 hy0 hr (a := a)
      (b := b) (T := univ) ?_ hfin.1 ?_ ?_
    · rintro γ ⟨h2, h3, h4⟩
      have h5 := hdeg.sub_eq h2 (fun h => haS h.1) h4
      exact ⟨h5, hcases h2
        (unbroken_of_sub_le_one ha hdeg haS hbU h5.le .refl h2 h3 .refl).2.2.2,
        h3, h4⟩
    · intro h2 φ hφ γ hγ
      have hab : a ≠ b := by
        rintro rfl
        omega
      obtain ⟨ψ, hψ, s, a', b', γ₀, h3, h4, -, h5, h6, h7⟩ := (Push.exists_subseq hf ha hk
        (hx.isLiftIn.mono (subset_univ _)) (hy.isLiftIn.mono (subset_univ _)) hφ hγ
          (.inl rfl)).2 hab
      obtain ⟨rfl, rfl, h8, -⟩ := unbroken_of_sub_le_one ha hdeg haS hbU h2.le h5 h3 h4 h6
      exact ⟨ψ, hψ, s, γ₀, ⟨h3, h4, h8⟩, h7 rfl rfl⟩
    · intro γ ⟨h2, h3, h4⟩ γ' h5 h6
      have h7 := hdeg.sub_eq h2 (fun h => haS h.1) h4
      exact hd.isRigidSign_iff haQ hbQ (.inl rfl) (hcases h2
        (unbroken_of_sub_le_one ha hdeg haS hbU h7.le .refl h2 h3 .refl).2.2.2) h4 h5 h6
  · rw [integralCut_eq _ _ haS]
    have h1 : cutTrajectories _ _ _ σ a b = gaugeOrbit D.isLocalFrameOn D.field ''
        {γ | IsTrajectory _ _ _ a b γ ∧ HasDimension D.isLocalFrameOn D.field D.perturbation γ 2 ∧
          σ (γ 0) = 0} :=
      Set.ext fun P => ⟨fun ⟨γ, h1, h2, h3, h4⟩ => ⟨γ, ⟨h1, h2, h3⟩, h4.symm⟩,
        fun ⟨γ, ⟨h1, h2, h3⟩, h4⟩ => ⟨γ, h1, h2, h3, h4.symm⟩⟩
    rw [h1] at hfin ⊢
    refine Push.eventually_integralCut_eq hf ha hσ hk hx0 hy0 hr (a := a) (b := b) (T := univ) ?_
      hfin.2 ?_ ?_
    · rintro γ ⟨h2, h3, h4⟩
      have h5 := hdeg.sub_eq h2 (fun h => haS h.1) h3
      exact ⟨h5, hcases h2
        (unbroken_of_eq_zero ha hdeg hσ haS hbU h5.le .refl h2 h4 .refl).2.2.2,
        h4, h3⟩
    · intro h2 φ hφ γ hγ
      obtain ⟨ψ, hψ, a', b', γ₀, h3, -, h5, h6, ⟨g, hg, h7⟩, h8⟩ := (Push.exists_subseq hf ha hk
        (hx.isLiftIn.mono (subset_univ _)) (hy.isLiftIn.mono (subset_univ _)) hφ (fun i => (hγ i).1)
        (.inl rfl)).1
      have h9 := P.apply_eq_zero_of_tendsToPair (hφ.comp hψ) (fun i => ((hγ (ψ i)).1.2.1 0))
        (fun i => (hγ (ψ i)).2) (h3.2.1 0) hg h7
      obtain ⟨rfl, rfl, h10, -⟩ := unbroken_of_eq_zero ha hdeg hσ haS hbU h2.le h5 h3 h9 h6
      exact ⟨ψ, hψ, γ₀, ⟨h3, h10, h9⟩, h8 rfl rfl⟩
    · intro γ ⟨h2, h3, h4⟩ γ' h5 h6
      have h7 := hdeg.sub_eq h2 (fun h => haS h.1) h3
      exact hd.isCutSign_iff haQ hbQ (.inl rfl) (hcases h2
        (unbroken_of_eq_zero ha hdeg hσ haS hbU h7.le .refl h2 h4 .refl).2.2.2) h3 h4 h5 h6

/-- **Entries in the boundary.** -/
theorem Push.eventually_entries_eq_of_mem_stableClasses (haS : a ∈ stableClasses _ _ _)
    (hy : y = (fun n => i n b) ∨ b ∈ unstableClasses _ _ _ ∧ y = fun n => j n b)
    (hxa : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) (fun n => i n a) a)
    (hyb : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) y b)
    (hdb : ∀ᶠ n in atTop, (P.datum n).degree (y n) = deg b - boundaryShift _ _ _ b) {B C K : ℝ}
    (hk' : IsHillProfile k C K) (hC : B < C) (hK : B < K) (hB : ∀ γ, IsTrajectory _ _ _ a b γ →
      ∀ t, |rate D.isLocalFrameOn D.field D.perturbation (γ t)| ≤ B)
    (hB' : ∀ᶠ n in atTop, ∀ γ, IsTrajectory _ _ _ (i n a) (y n) γ →
      ∀ t, |rate D.isLocalFrameOn D.field D.perturbation (γ t)| ≤ B) : ∀ᶠ n in atTop,
      integralRigid (d' n) (i n a) (y n) = integralRigidReducible d a b ∧
      integralCut (d' n) (P.cut n) (i n a) (y n) = integralCutReducible d ⟨σ, hσ⟩ a b := by
  have hr := (hda.and hdb).mono fun n hn => congrArg₂ (· - ·) hn.1 hn.2
  have hI : Ioo (1 / 4 : ℝ) (1 / 2) ⊆ Ioi 0 := fun x hx =>
    (by norm_num : (0 : ℝ) < 1 / 4).trans hx.1
  have hx0 := hxa.eventually_mem_irreducibleClasses hI
  have hy0 := hyb.eventually_mem_irreducibleClasses hI
  have hfin := (finite_trajectories hf ha hσ a b).2
  have hs : boundaryShift _ _ _ a = 0 := if_neg (disjoint_left.1 (disjoint_classes D).2.2 haS)
  have hcases {γ : ℝ → BlownUp D.Slice} (h : IsTrajectory _ _ _ a b γ)
      (h0 : ∀ t, (γ t).radius = 0) : P.IsLiftable (fun n => i n a) y a b γ boundaryVariations := by
    refine ⟨h, .inr ⟨rfl, h0, fun t => ?_, hxa, hyb⟩⟩
    have h1 := abs_le.1 (hB γ h t)
    rw [hk'.apply_half, hk'.apply_quarter]
    constructor <;> linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hxa.eventually_div_le hk' (Push.eventually_neg_lt_rate hf
    ha hk (hxa.mono (subset_univ _)) (hyb.mono (subset_univ _)) hB' hK))
  have hδ {n : ℕ} (hn : N ≤ n) {γ : ℝ → BlownUp D.Slice} (h : IsTrajectory _ _ _ (i n a) (y n) γ)
      (t : ℝ) : (γ t).radius ≤ P.radius n := Push.radius_le_of_div_le (h.2.1 t).2.1 (hN n hn γ h t)
  refine Eventually.and ?_ ?_
  · rw [integralRigidReducible_eq _ haS]
    have h1 : rigidReducibleTrajectories _ _ _ a b = unparametrisedOrbit D.isLocalFrameOn D.field ''
        {γ | IsTrajectory _ _ _ a b γ ∧ ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ ∧
          (∀ t, (γ t).radius = 0) ∧
          HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ 1} :=
      Set.ext fun P => ⟨fun ⟨γ, h1, h2, h3, h4, h5⟩ => ⟨γ, ⟨h1, h2, h3, h4⟩, h5.symm⟩,
        fun ⟨γ, ⟨h1, h2, h3, h4⟩, h5⟩ => ⟨γ, h1, h2, h3, h4, h5.symm⟩⟩
    rw [h1] at hfin ⊢
    refine Push.eventually_integralRigid_eq_of_isLiftable hf ha hσ hk hx0 hy0 hr (a := a)
      (b := b) (T := boundaryVariations) ?_ hfin.1 ?_ ?_
    · rintro γ ⟨h2, h3, h4, h5⟩
      have h6 := hdeg.sub_eq_of_radius_eq_zero h2 h4 h5
      exact ⟨by push_cast at h6; omega, hcases h2 h4, h3, h5⟩
    · intro h2 φ hφ γ hγ
      have hab : a ≠ b := by
        rintro rfl
        omega
      have hφ' : StrictMono fun i => φ (i + N) := hφ.comp (strictMono_id.add_const N)
      obtain ⟨ψ, hψ, s, a', b', γ₀, h3, h4, h0, h5, h6, h7⟩ := (Push.exists_subseq hf ha hk
        (hxa.mono (subset_univ _)) (hyb.mono (subset_univ _)) hφ' (fun i => hγ (i + N)) (I := {0})
        (.inr ⟨rfl, fun i => hδ ((Nat.le_add_left N i).trans (hφ.id_le _)) (hγ (i + N))⟩)).2
        hab
      obtain ⟨rfl, rfl, h8⟩ := unbroken_of_boundary ha hdeg (m := 1)
        (by rw [hs]; push_cast; omega) h5 h3 h0 (fun n hn =>
          one_le_of_hasDimensionWithin ha h3 h4 (.inr ⟨rfl, h0⟩) hn) h6
      exact ⟨fun i => ψ i + N, hψ.add_const N, s, γ₀, ⟨h3, h4, h0, h8⟩, h7 rfl rfl⟩
    · exact fun γ ⟨h2, h3, h4, h5⟩ γ' h6 h7 =>
        hd.isRigidSign_iff haQ hbQ hy (hcases h2 h4) h5 h6 h7
  · rw [integralCutReducible_eq _ _ haS]
    have h1 : cutReducibleTrajectories _ _ _ σ a b = gaugeOrbit D.isLocalFrameOn D.field ''
        {γ | IsTrajectory _ _ _ a b γ ∧ (∀ t, (γ t).radius = 0) ∧
          HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ 2 ∧ σ (γ 0) = 0} :=
      Set.ext fun P => ⟨fun ⟨γ, h1, h2, h3, h4, h5⟩ => ⟨γ, ⟨h1, h2, h3, h4⟩, h5.symm⟩,
        fun ⟨γ, ⟨h1, h2, h3, h4⟩, h5⟩ => ⟨γ, h1, h2, h3, h4, h5.symm⟩⟩
    rw [h1] at hfin ⊢
    refine Push.eventually_integralCut_eq hf ha hσ hk hx0 hy0 hr (a := a) (b := b)
      (T := boundaryVariations) ?_ hfin.2 ?_ ?_
    · rintro γ ⟨h2, h3, h4, h5⟩
      have h6 := hdeg.sub_eq_of_radius_eq_zero h2 h3 h4
      exact ⟨by push_cast at h6; omega, hcases h2 h3, h5, h4⟩
    · intro h2 φ hφ γ hγ
      have hφ' : StrictMono fun i => φ (i + N) := hφ.comp (strictMono_id.add_const N)
      obtain ⟨ψ, hψ, a', b', γ₀, h3, h0, h5, h6, ⟨g, hg, h7⟩, h8⟩ := (Push.exists_subseq hf ha hk
        (hxa.mono (subset_univ _)) (hyb.mono (subset_univ _)) hφ' (fun i => (hγ (i + N)).1)
        (I := {0}) (.inr ⟨rfl, fun i =>
          hδ ((Nat.le_add_left N i).trans (hφ.id_le _)) (hγ (i + N)).1⟩)).1
      have h9 := P.apply_eq_zero_of_tendsToPair (hφ'.comp hψ)
        (fun i => ((hγ (ψ i + N)).1.2.1 0)) (fun i => (hγ (ψ i + N)).2) (h3.2.1 0) hg h7
      obtain ⟨rfl, rfl, h10⟩ := unbroken_of_boundary ha hdeg (m := 2)
        (by rw [hs]; push_cast; omega) h5 h3 h0 (fun n hn =>
          two_le_of_eq_zero hσ h3 h9 (.inr ⟨rfl, h0⟩) hn) h6
      exact ⟨fun i => ψ i + N, hψ.add_const N, γ₀, ⟨h3, h0, h10, h9⟩, h8 rfl rfl⟩
    · exact fun γ ⟨h2, h3, h4, h5⟩ γ' h6 h7 =>
        hd.isCutSign_iff haQ hbQ hy (hcases h2 h3) h4 h5 h6 h7

omit hf ha hσ hk hdeg hd haQ hbQ hda in
/-- An entry which is not zero has a trajectory. -/
theorem exists_isTrajectory_of_ne_zero {d : D.OrientationData}
    {σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}}
    (h : integralRigid d a b ≠ 0 ∨ integralCut d σ a b ≠ 0) : ∃ γ, IsTrajectory _ _ _ a b γ := by
  obtain h | h := h
  · rw [integralRigid] at h
    split_ifs at h
    · obtain ⟨-, γ, h, -⟩ := nonempty_of_integralRigidReducible_ne_zero d h
      exact ⟨γ, h⟩
    · obtain ⟨-, γ, h, -⟩ := nonempty_of_signedCount_ne_zero h
      exact ⟨γ, h⟩
  · rw [integralCut] at h
    split_ifs at h
    · obtain ⟨-, γ, h, -⟩ := nonempty_of_integralCutReducible_ne_zero d h
      exact ⟨γ, h⟩
    · obtain ⟨-, γ, h, -⟩ := nonempty_of_signedCount_ne_zero h
      exact ⟨γ, h⟩

omit hσ hdeg hd haQ hbQ hda in
/-- **No trajectories** lead from the inner slope beyond the top of the hill. -/
theorem Push.eventually_entries_eq_zero (hxa : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x a)
    (hyb : P.IsLiftIn (Ioi (1 / 2)) y b) {B C K : ℝ} (hk' : IsHillProfile k C K) (hK : B < K)
    (hB' : ∀ᶠ n in atTop, ∀ γ, IsTrajectory _ _ _ (x n) (y n) γ →
      ∀ t, |rate D.isLocalFrameOn D.field D.perturbation (γ t)| ≤ B) : ∀ᶠ n in atTop,
      integralRigid (d' n) (x n) (y n) = 0 ∧ integralCut (d' n) (P.cut n) (x n) (y n) = 0 := by
  have h0 := Push.eventually_neg_lt_rate hf ha hk (hxa.mono (subset_univ _))
    (hyb.mono (subset_univ _)) hB' hK
  obtain ⟨c, c₀, -, -, h3⟩ := hyb
  filter_upwards [hxa.eventually_div_le hk' h0, h3] with n hn ⟨hc, h1⟩
  by_contra h
  obtain ⟨γ, hγ⟩ := exists_isTrajectory_of_ne_zero (D := P.datum n) (by tauto)
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  rw [(hc'.rate_eq (P.datum n).contMDiff_field D.field_ne_zero (P.isTame n) hc).1] at h1
  exact (le_of_tendsto ((h2.2.1.pow 2).div_const (P.radius n ^ 2))
    (Eventually.of_forall fun t => hn γ hγ t)).not_gt h1

open Classical in
/-- **Entries to second lifts** from classes that are not stable. -/
theorem Push.eventually_entries_eq_ite (haS : a ∉ stableClasses _ _ _)
    (hxa : P.IsFirstLift (fun n => i n a) a) (hyb : P.IsSecondLift (fun n => j n b) b)
    (hdb : ∀ᶠ n in atTop, (P.datum n).degree (j n b) = deg b - 1) : ∀ᶠ n in atTop,
      integralRigid (d' n) (i n a) (j n b) = (if a = b then 1 else 0) ∧
      integralCut (d' n) (P.cut n) (i n a) (j n b) = 0 := by
  have hr := (hda.and hdb).mono fun n hn => congrArg₂ (· - ·) hn.1 hn.2
  have hx0 := hxa.isLiftIn.eventually_mem_irreducibleClasses (Ioi_subset_Ioi (by norm_num))
  have hy0 := hyb.2.eventually_mem_irreducibleClasses
    fun x hx => (by norm_num : (0 : ℝ) < 1 / 4).trans hx.1
  have hx := hxa.isLiftIn.mono (subset_univ _)
  have hy := hyb.2.mono (subset_univ _)
  have hlim {φ : ℕ → ℕ} {γ : ℕ → ℝ → BlownUp D.Slice} (hφ : StrictMono φ)
      (hγ : ∀ n, IsTrajectory _ _ _ (i (φ n) a) (j (φ n) b) (γ n)) :=
    Push.exists_subseq hf ha hk hx hy hφ hγ (.inl rfl)
  obtain ⟨c, hc⟩ : ∃ c, a.IsRepresentedBy _ _ _ c := let ⟨_, c, h, _⟩ := hx; ⟨c, h⟩
  refine Eventually.and ?_ ?_
  · have key := Push.eventually_integralRigid_eq hf hx0 hy0 hr (A₀ := {γ | a = b ∧ γ = fun _ => c})
      (R₀ := fun _ s => s = 1) (d' := d') ?_ (((finite_singleton _).subset fun _ h => h.2).image _)
      ?_ ?_ ?_ ?_ ?_
    · filter_upwards [key] with n hn
      rw [hn]
      split_ifs with h
      · simp only [h, true_and, ofPred_eq_eq_singleton, image_singleton, signedCount_singleton]
      · simp [h, signedCount]
    · rintro ⟨-, rfl, -⟩
      omega
    · rintro _ ⟨rfl, rfl⟩
      exact (Push.exists_tendsToPath_const ha hk hxa hyb hc).1
    · rintro _ ⟨rfl, rfl⟩ φ γ₁ γ₂ hφ h1 h2 h3
      exact (Push.exists_tendsToPath_const ha hk hxa hyb hc).2 φ γ₁ γ₂ hφ h1 h2 h3
    · rintro _ ⟨rfl, rfl⟩ _ ⟨-, rfl⟩ - - - - - -
      exact mem_unparametrisedOrbit_self D.field_ne_zero _
    · intro h1 φ hφ γ hγ
      by_cases hab : a = b
      · subst hab
        obtain ⟨ψ, hψ, a', b', γ₀, h2, -, h3, h4, -, h5⟩ := (hlim hφ hγ).1
        obtain ⟨h6, rfl⟩ := isConstantModuloGauge_of_sub_le_zero ha hdeg haS (by omega) h3 h2 h4
        obtain ⟨rfl, c', hc', rfl⟩ := exists_eq_const h2 h6
        obtain ⟨g, hg, rfl⟩ := hc.areGaugeEquivalent D.field_ne_zero hc'
        refine ⟨ψ, hψ, 0, fun _ => c, ⟨rfl, rfl⟩, ?_⟩
        simpa using (h5 rfl rfl).of_mem_gaugeOrbit D.field_ne_zero ⟨g, hg, rfl⟩
      · obtain ⟨ψ, hψ, s, a', b', γ₀, h2, h3, -, h4, h5, -⟩ := (hlim hφ hγ).2 hab
        exact absurd (isConstantModuloGauge_of_sub_le_zero ha hdeg haS (by omega) h4 h2 h5).1 h3
    · rintro _ ⟨rfl, rfl⟩ γ' h1 h2
      exact hd.isRigidSign_iff_eq_one ⟨haQ, hyb.1⟩ hc h1 h2
  · have key := Push.eventually_integralCut_eq hf ha hσ hk hx0 hy0 hr (a := a) (b := b) (T := univ)
      (A₀ := ∅) (R₀ := fun _ s => s = 1) (d' := d') ?_ ?_ ?_ ?_
    · filter_upwards [key] with n hn
      simp [hn, signedCount]
    · simp
    · simp
    · intro h1 φ hφ γ hγ
      obtain ⟨ψ, hψ, a', b', γ₀, h2, -, h3, h4, ⟨g, hg, h5⟩, -⟩ := (hlim hφ fun i => (hγ i).1).1
      exact absurd (P.apply_eq_zero_of_tendsToPair (hφ.comp hψ) (fun i => (hγ (ψ i)).1.2.1 0)
        (fun i => (hγ (ψ i)).2) (h2.2.1 0) hg h5)
        (ne_zero_of_sub_le_one ha hdeg hσ haS (by omega) h3 h2 h4)
    · simp

open Classical in
omit hσ hk hdeg hd haQ hbQ hda in
/-- **The entries of the complexes near a hill.** -/
theorem exists_entries (d : D.OrientationData) {p : D.Slice}
    (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    {T : Set D.BlownUpClass} (hT : T.Finite) :
    ∃ R, ∀ k, D.IsHillFor R k → ∀ (P : D.Push p σ.1 k) Q i j, P.IsLiftFamily Q i j →
      ∃ d' : ∀ n, (P.datum n).OrientationData, ∀ᶠ n in atTop, ∀ a ∈ Q, ∀ b ∈ Q,
        (a ∈ stableClasses _ _ _ → a ∈ T ∧ b ∈ T) →
        (b ∉ unstableClasses _ _ _ →
          integralRigid (d' n) (i n a) (i n b) = (if a ∈ stableClasses _ _ _ then
            if b ∈ stableClasses _ _ _ then integralRigidReducible d a b else 0
              else integralRigid d a b) ∧
          integralCut (d' n) (P.cut n) (i n a) (i n b) = if a ∈ stableClasses _ _ _ then
            if b ∈ stableClasses _ _ _ then integralCutReducible d σ a b else 0
              else integralCut d σ a b) ∧
        (b ∈ unstableClasses _ _ _ →
          integralRigid (d' n) (i n a) (j n b) = (if a ∈ stableClasses _ _ _ then
            integralRigidReducible d a b else if a = b then 1 else 0) ∧
          integralCut (d' n) (P.cut n) (i n a) (j n b) = if a ∈ stableClasses _ _ _ then
            integralCutReducible d σ a b else 0) := by
  obtain ⟨deg, hdeg, hlift⟩ := exists_isDegree_lifts hf ha
  choose B hB hB' using exists_abs_rate_le hf ha
  obtain ⟨R, hR⟩ := ((hT.prod hT).image fun q => B q.1 q.2).bddAbove
  refine ⟨max 0 (R + 1), fun k hk P Q i j hQ => ?_⟩
  have hk0 := hk.mono (le_max_left 0 (R + 1))
  obtain ⟨C, K, hC, hK, hk'⟩ := hk.exists_isHillProfile
  obtain ⟨d', hd⟩ := Push.exists_isOriented ha σ.2 hk0 d hQ
  refine ⟨d', (eventually_all_finite hQ.finite).2 fun a haQ => (eventually_all_finite hQ.finite).2
    fun b hbQ => ?_⟩
  have hda := (hlift P _ a hk0).1 (hQ.isFirstLift haQ)
  have hdb := (hlift P _ b hk0).1 (hQ.isFirstLift hbQ)
  have hyb := hQ.isFirstLift hbQ
  by_cases haS : a ∈ stableClasses _ _ _
  · by_cases hab : a ∈ T ∧ b ∈ T
    · have hR' : B a b ≤ R := hR ⟨(a, b), hab, rfl⟩
      have hR1 := le_max_right 0 (R + 1)
      have hxa := hQ.isFirstLift haQ
      rw [Push.IsFirstLift, if_pos haS] at hxa
      have h1 {y : ∀ n, (P.datum n).BlownUpClass} (hy : P.IsLiftIn univ y b) :=
        hB' a b P _ y hk0 (hxa.mono (subset_univ _)) hy
      by_cases hbU : b ∈ unstableClasses _ _ _
      · have hyb := hQ.isSecondLift ⟨hbQ, hbU⟩
        have hdb := (hlift P _ b hk0).2 hyb
        refine (Push.eventually_entries_eq_of_mem_stableClasses hf ha σ.2 hk0 hdeg hd haQ hbQ hda
          haS (.inr ⟨hbU, rfl⟩) hxa hyb.2 (by simpa only [boundaryShift, if_pos hbU] using hdb) hk'
          (by linarith) (by linarith) (hB a b) (h1 (hyb.2.mono (subset_univ _)))).mono
          fun n hn _ => ⟨fun h => absurd hbU h, fun _ => ?_⟩
        simpa only [if_pos haS] using hn
      by_cases hbS : b ∈ stableClasses _ _ _
      · rw [Push.IsFirstLift, if_pos hbS] at hyb
        refine (Push.eventually_entries_eq_of_mem_stableClasses hf ha σ.2 hk0 hdeg hd haQ hbQ hda
          haS (.inl rfl) hxa hyb (by simpa only [boundaryShift, if_neg hbU, sub_zero] using hdb) hk'
          (by linarith) (by linarith) (hB a b) (h1 (hyb.mono (subset_univ _)))).mono
          fun n hn _ => ⟨fun _ => ?_, fun h => absurd h hbU⟩
        simpa only [if_pos haS, if_pos hbS] using hn
      · rw [Push.IsFirstLift, if_neg hbS] at hyb
        refine (Push.eventually_entries_eq_zero hf ha hk0 (d' := d') hxa hyb hk' (B := B a b)
          (by linarith) (h1 (hyb.mono (subset_univ _)))).mono
          fun n hn _ => ⟨fun _ => ?_, fun h => absurd h hbU⟩
        simpa only [if_pos haS, if_neg hbS] using hn
    · exact Eventually.of_forall fun n h => absurd (h haS) hab
  · by_cases hbU : b ∈ unstableClasses _ _ _
    · have hyb := hQ.isSecondLift ⟨hbQ, hbU⟩
      refine (Push.eventually_entries_eq_ite hf ha σ.2 hk0 hdeg hd haQ hbQ hda haS
        (hQ.isFirstLift haQ) hyb ((hlift P _ b hk0).2 hyb)).mono
        fun n hn _ => ⟨fun h => absurd hbU h, fun _ => ?_⟩
      simpa only [if_neg haS] using hn
    · refine (Push.eventually_entries_eq hf ha σ.2 hk0 hdeg hd haQ hbQ hda haS hbU
        (hQ.isFirstLift haQ) hyb hdb).mono fun n hn _ => ⟨fun _ => ?_, fun h => absurd h hbU⟩
      simpa only [if_neg haS] using hn

end FurtherProofs.MonopoleKnot.SliceDatum
