/-
The zeros of flow lines that converge to a rigid current have bounded mass.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickLimit
import Canon.Lemmas.SeibergWitten.VortexSurface.LineDrop
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.LineLimits

/-!
# Flow lines near a rigid current

## Main result

* `SeibergWitten.VortexPosition.exists_hasThickLimit`: flow lines whose zeros converge to a rigid
  current have bounded mass.
-/

open EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold MeasureTheory
open MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {deg : GeneratorBelow α Γ L → ℤ}

/-- **Flow lines that converge to a rigid current** have bounded mass. -/
theorem exists_hasThickLimit (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)
    (hc : IsZeroEnergy P α' v c) (hx : IsVortexFamily P α' v c T g x deg) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {y : ℕ → ℝ → MonopoleFloer.Field Y}
    (hy : ∀ n, ∃ f, IsLineBetween P (r n) (x (r n) (R.lower k)) (x (r n) (R.upper k)) f (y n))
    (hlim : HasCurrentLimit P α' v r y (R.upper k).1.1 (R.lower k).1.1 (R.current k).toCurrent) :
    ∃ (E : ℝ) (a : ℕ → ℝ), HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' E r a
      (fun n t => ((y n t).1, (√(r n))⁻¹ • (y n t).2)) (R.upper k).1.1 (R.lower k).1.1
      (R.current k).toCurrent := by
  choose f hf using hy
  obtain ⟨c', τ, a, hτ, hC⟩ := hlim
  have hR := hP.isReebFrame
  have hu0 : ∀ y, (P.datum 0).field y ≠ 0 := (P.datum 0).field_ne_zero
  have hdir := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field hu0
  obtain ⟨D, hD⟩ := hP.exists_functional_le hα hn hx
  -- the flow is one
  have h1 := hP.eventually_flow_eq_sum hα hJ hL hc hx (I := fun _ => 1) hr hf
    (fun n => ⟨(hτ n).1, (hτ n).2.2⟩) hC rfl rfl fun i => by
      fin_cases i
      exact (R.current k).hasTamedIndex
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (hr.eventually (hD.and
    (hx.eventually_isPath hP (R.lower k) (R.upper k)))))
  have h2 (n : ℕ) (h : N ≤ n) := (hN n h).2.2 (f n) (y n) (hf n)
  have h3 (n : ℕ) (h : N ≤ n) := (h2 n h).2.2 (D * r n) ((hN n h).2.1 (R.upper k) (R.lower k) (f n)
    (by simp [(hN n h).1]) (y n) (hf n))
  -- the ends
  obtain ⟨Λ, hΛ⟩ := hx.exists_forall_isNearOrbits hP hc (R.upper k)
  obtain ⟨Λ', hΛ'⟩ := hx.exists_forall_isNearOrbits hP hc (R.lower k)
  have hr' : Tendsto (fun n => r (n + N)) atTop atTop := (tendsto_add_atTop_iff_nat N).2 hr
  have hsum (m : GeneratorBelow α Γ L) : ∑ i, m.1.1 (T i).orbit * (T i).period < L₁ :=
    (hP.action_eq_sum_period hα m.1.2.1.1 (m.2.trans hL)).symm.trans_lt (m.2.trans hL)
  obtain ⟨E, hE⟩ := exists_forall_integral_le hdir
    (fun y => dotProduct_direction_self (P.isLocalFrameOn 0) (P.datum 0).field (hu0 y))
    contMDiff_const (fun y => by
      simp only [FrameHodge.codifferential, FrameHodge.frameDeriv_constant, mul_zero, add_zero,
        Finset.sum_const_zero, neg_zero]) hr'
    (z := fun n t => ((y (n + N) t).1, (√(r (n + N)))⁻¹ • (y (n + N) t).2))
    (fun n => (h2 _ (Nat.le_add_left N n)).1) (fun n => (h2 _ (Nat.le_add_left N n)).2.1)
    (D := 4 * D) (fun n s => (h3 _ (Nat.le_add_left N n) s).trans_eq (by ring))
    (fun n => (hτ (n + N)).1) (fun n => (hτ (n + N)).2) hP.isAdapted hP.isFlatBelow.disjoint hR
    (hP.isFlatBelow.isNondegenerateBelow hR) (hsum (R.upper k)) (hsum (R.lower k))
    (Λ := max Λ Λ') (fun δ hδ hδT => by
      filter_upwards [hr'.eventually (hΛ δ hδ hδT)] with n h4
      obtain ⟨γ, hγ, h5, -⟩ := hf (n + N)
      exact (h4 γ hγ atTop (y (n + N)) (isSmoothField_slice h5.smooth) h5.tendsto_atTop).mono
        fun s h => ⟨h.1, h.2.trans (le_max_left _ _)⟩) fun δ hδ hδT => by
      filter_upwards [hr'.eventually (hΛ' δ hδ hδT)] with n h4
      obtain ⟨γ, hγ, h5, -⟩ := hf (n + N)
      exact (h4 _ (const_mem_gaugeGroup norm_one) atBot (y (n + N)) (isSmoothField_slice h5.smooth)
        ((congrArg _ (gaugeField_one _)).mpr h5.tendsto_atBot)).mono
          fun s h => ⟨h.1, h.2.trans (le_max_right _ _)⟩
  refine ⟨max (4 * D) E, a, hr, ?_, c', fun n => ⟨(hτ n).2.1, τ n, (hτ n).1, (hτ n).2.2⟩, hC⟩
  rw [← map_add_atTop_eq_nat N, eventually_map]
  filter_upwards [hE, hr'.eventually_ge_atTop 0] with n h4 h5
  have h6 : N ≤ n + N := Nat.le_add_left _ _
  refine ⟨(h2 _ h6).1, (h2 _ h6).2.1, fun s => (h3 _ h6 s).trans ?_, fun s =>
    (h4 s).trans (le_max_right _ _)⟩
  rw [← mul_assoc]
  gcongr
  exact le_max_left _ _

end SeibergWitten.VortexPosition
