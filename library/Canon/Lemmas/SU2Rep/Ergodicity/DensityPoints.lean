/-
Sets of classes invariant under transitive smooth moves are null or conull.
-/
import Canon.Lemmas.Analysis.DensityPointImage
import Canon.Lemmas.SU2Rep.Ergodicity.NullSets
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Invariant sets under transitive moves

Let a measurable set of classes be invariant, up to null sets, under invertible smooth local moves
that carry any class of an open conull set to any other.  If neither it nor its complement were
null, both would have density points, and a move between them would carry a part of positive
measure of the set into the complement.

## Main results

* `SU2Rep.LiftsSmoothly`
* `SU2Rep.IsStandardGenerators.null_or_conull_of_transitive`
-/

open Matrix MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ}

/-- A map `Φ` of classes lifts to smooth families on `U`: near a parameter of a chart of trace
functions whose class is in `U` it is given by a family of representations with smooth entries. -/
def LiftsSmoothly (n : ℕ) (U : Set (RepSpace Γ)) (Φ : RepSpace Γ → RepSpace Γ) : Prop :=
  ∀ c : TraceChart Γ n, ∀ z ∈ c.V, RepSpace.mk (c.σ z) ∈ U →
    ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ), IsOpen V ∧ z ∈ V ∧
      (∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun w => (ρ w γ).1 p q) V) ∧
      ∀ w ∈ V, RepSpace.mk (ρ w) = Φ (RepSpace.mk (c.σ w))

/-- A local move that lifts to smooth families has smooth coordinates in a chart. -/
theorem contDiffAt_coord_comp_of_lift {n : ℕ} (c c' : TraceChart Γ n) {U : Set (RepSpace Γ)}
    {Φ : RepSpace Γ → RepSpace Γ} (hΦ : LiftsSmoothly n U Φ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ c.V) (hzU : RepSpace.mk (c.σ z) ∈ U) :
    ContDiffAt ℝ ∞ (fun w => c'.coord (Φ (RepSpace.mk (c.σ w)))) z ∧
      ContinuousAt (fun w => Φ (RepSpace.mk (c.σ w))) z := by
  obtain ⟨V, ρ, hV, hzV, hρ, hρΦ⟩ := hΦ c z hz hzU
  have hev : (fun w => Φ (RepSpace.mk (c.σ w))) =ᶠ[𝓝 z] fun w => RepSpace.mk (ρ w) :=
    eventually_of_mem (hV.mem_nhds hzV) fun w hw => (hρΦ w hw).symm
  exact ⟨((c'.contDiffOn_coord_mk hρ).contDiffAt (hV.mem_nhds hzV)).congr_of_eventuallyEq
    (hev.fun_comp c'.coord),
    ((continuousOn_mk_of_contDiffOn hρ).continuousAt (hV.mem_nhds hzV)).congr hev.symm⟩

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] {a b : Fin g → Γ}

/-- **Invariant sets under transitive moves are null or conull.**  For an open conull set `Ω` of
irreducible classes, let every two classes of `Ω` be joined by a local move with a left inverse,
both lifting to smooth families of representations, that keeps `A` up to a null set. -/
theorem IsStandardGenerators.null_or_conull_of_transitive (hab : IsStandardGenerators a b)
    {A Ω : Set (RepSpace Γ)} (hA : MeasurableSet A) (hΩ : IsOpen Ω)
    (hΩ0 : liouvilleMeasure g Γ Ωᶜ = 0)
    (hmove : ∀ x ∈ Ω, ∀ y ∈ Ω, ∃ (U U' : Set (RepSpace Γ)) (Φ Φ' : RepSpace Γ → RepSpace Γ),
      IsOpen U ∧ IsOpen U' ∧ x ∈ U ∧ y ∈ U' ∧ Φ x = y ∧ (∀ u ∈ U, Φ' (Φ u) = u) ∧
      LiftsSmoothly (6 * g - 6) U Φ ∧ LiftsSmoothly (6 * g - 6) U' Φ' ∧
      liouvilleMeasure g Γ {u ∈ U | ¬(Φ u ∈ A ↔ u ∈ A)} = 0) :
    liouvilleMeasure g Γ A = 0 ∨ liouvilleMeasure g Γ Aᶜ = 0 := by
  set μ := liouvilleMeasure g Γ
  by_contra hcon
  rw [not_or] at hcon
  -- density points of the set and of its complement
  have hpoint : ∀ D, MeasurableSet D → μ D ≠ 0 → ∃ (c : TraceChart Γ (6 * g - 6))
      (z : EuclideanSpace ℝ (Fin (6 * g - 6))), z ∈ c.V ∧ RepSpace.mk (c.σ z) ∈ Ω ∧
      Tendsto (fun r => volume ((c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' D) ∩ closedBall z r) /
        volume (closedBall z r)) (𝓝[>] 0) (𝓝 1) := by
    intro D hD h0
    obtain ⟨c, hc⟩ := hab.exists_volume_preimage_ne_zero (hD.inter hΩ.measurableSet) fun h =>
      h0 (measure_mono_null (fun x hx => (em (x ∈ Ω)).imp (fun hxΩ => ⟨hx, hxΩ⟩) id)
        (measure_union_null h hΩ0))
    have : NeZero (volume.restrict (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' (D ∩ Ω))) :=
      ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
    obtain ⟨z, ⟨hz, -, hzΩ⟩, hd⟩ :=
      ((ae_restrict_mem (c.measurableSet_inter_preimage (hD.inter hΩ.measurableSet))).and
        (Besicovitch.ae_tendsto_measure_inter_div volume
          (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹' (D ∩ Ω)))).exists
    refine ⟨c, z, hz, hzΩ, tendsto_of_tendsto_of_tendsto_of_le_of_le hd tendsto_const_nhds
      (fun r => ?_) fun r => ?_⟩
    · gcongr
      exact inter_subset_left
    · exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)
  obtain ⟨c, z, hz, hzΩ, hdz⟩ := hpoint A hA hcon.1
  obtain ⟨c', z', hz', hz'Ω, hdz'⟩ := hpoint Aᶜ hA.compl hcon.2
  obtain ⟨U, U', Φ, Φ', hU, hU', hxU, hyU', hΦx, hinv, hlift, hlift', hnull⟩ :=
    hmove _ hzΩ _ hz'Ω
  -- the move in coordinates
  set h := fun w => c'.coord (Φ (RepSpace.mk (c.σ w))) with hh
  set h' := fun w => c.coord (Φ' (RepSpace.mk (c'.σ w))) with hh'
  obtain ⟨hhs, hΦc⟩ := contDiffAt_coord_comp_of_lift c c' hlift hz hxU
  obtain ⟨hh's, -⟩ := contDiffAt_coord_comp_of_lift c' c hlift' hz' hyU'
  have hhz : h z = z' := by simp only [hh, hΦx, c'.coord_mk hz']
  -- near `z` the move stays in the chart `c'`
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ c.V ∧ RepSpace.mk (c.σ w) ∈ U ∧
      Φ (RepSpace.mk (c.σ w)) ∈ c'.image :=
    (c.isOpen_V.eventually_mem hz).and
      (((c.continuousOn_mk.continuousAt (c.isOpen_V.mem_nhds hz)).eventually_mem
        (hU.mem_nhds hxU)).and
      (hΦc.eventually_mem (c'.isOpen_image.mem_nhds (by rw [hΦx]; exact c'.mk_mem_image hz'))))
  have hleft : (fun w => h' (h w)) =ᶠ[𝓝 z] id := hnear.mono fun w hw => by
    show c.coord (Φ' (RepSpace.mk (c'.σ (c'.coord (Φ (RepSpace.mk (c.σ w))))))) = w
    rw [c'.mk_coord hw.2.2, hinv _ hw.2.1, c.coord_mk hw.1]
  -- the derivative is invertible
  have hd := (hhs.differentiableAt (by simp)).hasFDerivAt
  have hcomp : (fderiv ℝ h' z').comp (fderiv ℝ h z) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (6 * g - 6))) :=
    (HasFDerivAt.comp z (g := h') (by
      rw [show c'.coord (Φ (RepSpace.mk (c.σ z))) = z' from hhz]
      exact (hh's.differentiableAt (by simp)).hasFDerivAt)
      hd).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq hleft)
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ h z).toLinearMap
    (Function.LeftInverse.injective (g := fderiv ℝ h' z') fun v =>
      DFunLike.congr_fun hcomp v)).toContinuousLinearEquiv
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 hnear
  obtain ⟨W, hW, hWd⟩ := (hhs.of_le (m := 1) (by simp)).contDiffOn le_rfl (by simp)
  -- a part of positive measure of `A` moves into the complement
  have hpos := measure_inter_image_pos_of_density_one (L := L) (hhs.of_le (by simp))
    (hd.congr_fderiv (ContinuousLinearMap.ext fun v => rfl))
    (inter_mem (hNo.mem_nhds hzN) hW) (c.measurableSet_inter_preimage hA) hdz (hhz.symm ▸ hdz')
  refine hpos.ne' (measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (s := (N ∩ W) ∩ (c.V ∩ (fun y => RepSpace.mk (c.σ y)) ⁻¹'
      {u ∈ U | ¬(Φ u ∈ A ↔ u ∈ A)})) ((hWd.differentiableOn (by simp)).mono
        (inter_subset_left.trans inter_subset_right))
      (measure_mono_null inter_subset_right (hab.volume_preimage_eq_zero c hnull))))
  rintro _ ⟨⟨hwV, hwA⟩, w, ⟨⟨hw, hwA'⟩, hwN, hwW⟩, rfl⟩
  obtain ⟨-, hwU, hwi⟩ := hN w hwN
  refine ⟨w, ⟨⟨hwN, hwW⟩, hw, hwU, fun hiff => hwA ?_⟩, rfl⟩
  show RepSpace.mk (c'.σ (c'.coord (Φ (RepSpace.mk (c.σ w))))) ∈ A
  rw [c'.mk_coord hwi]
  exact hiff.2 hwA'

end SU2Rep
