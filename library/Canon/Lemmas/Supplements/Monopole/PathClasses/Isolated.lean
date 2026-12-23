/-
Without reducible critical points there are finitely many rigid trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Push.NearbyOrbits
import Canon.Lemmas.MonopoleFloer.Stable.RegularData

/-!
# Rigid trajectories of irreducible data

Let all critical points of a regular datum be irreducible.  The rigid trajectories between two
classes have the same energy, so a sequence of them has a limit, which is a rigid trajectory again.
Those near the limit are translates of each other up to gauge.  So there are finitely many.

## Main result

* `Supplements.Monopole.finite_rigidTrajectories_of_isRegular`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace Supplements.Monopole

variable {D : SliceDatum} (hD : D.IsRegular) (hall : D.allowed = univ)

include hD

/-- Rigid trajectories are flow lines from a given monopole to a gauge transform of another one. -/
private theorem exists_isFlowLine {a b : D.CriticalClass} {x y : MonopoleFloer.Field D.Slice}
    (hx : a.IsRepresentedBy x) (hy : b.IsRepresentedBy y) {P : Set (ℝ → BlownUp D.Slice)}
    (hP : P ∈ rigidTrajectories D.isLocalFrameOn D.field D.perturbation a b) :
    ∃ g ∈ gaugeGroup D.Slice, ∃ z, IsFlowLine D.isLocalFrameOn D.field D.perturbation x
      (gaugeField D.isLocalFrameOn D.field g y) z ∧
        D.flow x (gaugeField D.isLocalFrameOn D.field g y) = 1 ∧ (∃ t, z t ≠ x) ∧
          P = unparametrisedOrbit D.isLocalFrameOn D.field fun t => blowUp D.frame (z t) := by
  obtain ⟨γ, hγ, hγ0, hγ1, rfl⟩ := hP
  obtain ⟨g, hg, k, hk, z, hz, hγz, hd⟩ := hD.exists_isFlowLine_of_isTrajectory hx hy hγ
  refine ⟨k, hk, z, hz, by simpa using ((hd 1).1 hγ1).symm, ?_, unparametrisedOrbit_eq
    D.field_ne_zero ⟨0, g, hg, funext fun t => by simpa only [add_zero] using hγz t⟩⟩
  by_contra! h
  refine hγ0 fun t => ⟨_, const_mem_gaugeGroup norm_one, ?_⟩
  rw [BlownUp.gauge_one, hγz, hγz, h, h]

include hall in
/-- **Without reducible critical points there are finitely many rigid trajectories.** -/
theorem finite_rigidTrajectories_of_isRegular
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (a b : D.CriticalClass) :
    (rigidTrajectories D.isLocalFrameOn D.field D.perturbation a b).Finite := by
  have := hD.finite_criticalClass
  choose x hx using fun m : D.CriticalClass => m.exists_isRepresentedBy
  by_contra h0
  let f := Set.Infinite.natEmbedding _ h0
  choose g hg y hy h1 hne hP using fun n => exists_isFlowLine hD (hx a) (hx b) (f n).2
  obtain ⟨Q, -⟩ := D.isTame.exists_tameFamily
  obtain ⟨h2, h3, h4⟩ := D.change_zero Q
  have h5 (n : ℕ) := SliceDatum.functional_gaugeField_eq (hx a).isMonopole.smooth
    (hx b).isMonopole.smooth (hg n)
  obtain ⟨φ, hφ, s, g₀, z, hg₀, hz, -, hf, hlim⟩ := (hD.isIsolatedSystem hall hx
    (D.functional (x a) - (D.functional (x b) + 2 * Real.pi ^ 2 *
      (1 - D.flow (x a) (x b))))).exists_tendsToPath (Q := Q) (ε := fun _ => 0) tendsto_const_nhds
    (x' := fun _ => x) (fun _ m => h2.symm ▸ (hx m).isMonopole) (fun m k => by
      simp [fieldNorm_zero_right]) hg (fun n => h2.symm ▸ hy n)
    (fun n => by rw [h3, h5, h1]; push_cast; linarith) (fun n => by rw [h4, h1]) hne
  -- the limit is a rigid trajectory
  have hgx := (hx b).gaugeField hg₀
  have hγ := SliceDatum.isTrajectory_iff.2 ⟨_, _, z, hx a, hgx, hz, rfl⟩
  have h5 := (hD.hasDimension_iff (hx a).isGenerator hgx.isGenerator hz (n := 1)).2 (by simp [hf])
  have h6 : ¬ IsConstantModuloGauge D.isLocalFrameOn D.field fun t => blowUp D.frame (z t) := by
    rw [isConstantModuloGauge_blowUp_iff D.contMDiff_field D.field_ne_zero D.isTame hz
      (hx a).isMonopole.spinor_ne_zero]
    intro h
    have h7 {l : Filter ℝ} [l.NeBot] {w : MonopoleFloer.Field D.Slice}
        (hw : TendsToField D.frame l z w) : w = z 0 :=
      hw.eq ⟨fun v ε hε => .of_forall fun τ q => by simpa [h τ] using hε,
        fun v ε hε => .of_forall fun τ q => by simpa [h τ] using hε⟩
    rw [h7 hz.tendsto_atTop, h7 hz.tendsto_atBot, SliceDatum.flow_self] at hf
    · exact zero_ne_one hf
    · exact isSmoothField_slice hz.smooth 0
  obtain ⟨i, hi⟩ := ((hγ.eventually_mem_orbit D.contMDiff_field D.field_ne_zero D.isTame ha
    (T := univ) (γ' := fun j i t => blowUp D.frame (y (φ (i + j)) (t + s (i + j))))
    (.inl ⟨rfl, a.notMem_stableClasses⟩) (fun j => hlim.comp (strictMono_id.add_const j.1))
    fun j => .of_forall fun i => (SliceDatum.isTrajectory_iff.2
      ⟨_, _, _, hx a, (hx b).gaugeField (hg _), hy _, rfl⟩).comp_add_const _).1 h5 h6).exists
  have h7 (n : ℕ) : (f (φ n)).1 = unparametrisedOrbit D.isLocalFrameOn D.field fun t =>
      blowUp D.frame (y (φ n) (t + s n)) :=
    (hP _).trans (unparametrisedOrbit_eq D.field_ne_zero
      ⟨s n, mem_gaugeOrbit_self D.field_ne_zero _⟩).symm
  exact (hφ i.lt_succ_self).ne' (f.injective (Subtype.ext ((h7 (i + 1)).trans
    ((unparametrisedOrbit_eq D.field_ne_zero hi).trans (h7 i).symm))))

end Supplements.Monopole
