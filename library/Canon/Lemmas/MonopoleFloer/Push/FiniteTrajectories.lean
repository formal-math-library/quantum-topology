/-
The sets of trajectories that are counted are finite.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Exists
import Canon.Lemmas.MonopoleFloer.Push.LimitDegrees
import Canon.Lemmas.MonopoleFloer.Push.NearbyOrbits
import Canon.Lemmas.MonopoleFloer.Push.Paths
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryLimits
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.MonopoleFloer.Sections.Limit

/-!
# The sets of trajectories that are counted are finite

A sequence of rigid trajectories has a limit, which is not broken, as the degree falls along each
part.  The trajectories near the limit are translates of each other up to gauge.  So there are
finitely many rigid trajectories up to gauge and translation.  The same holds for the trajectories
in moduli spaces of dimension two at whose time zero a generic section vanishes, up to gauge.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.finite_trajectories`: **the sets are finite**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer
open SeibergWitten (direction)

noncomputable section

/-- An image is finite if every sequence has two members with the same image. -/
private theorem finite_image_of_exists {Γ Q : Type*} {O : Γ → Q} {A : Set Γ}
    (h : ∀ γ : ℕ → Γ, (∀ i, γ i ∈ A) → ∃ i j, i ≠ j ∧ O (γ i) = O (γ j)) : (O '' A).Finite := by
  by_contra h0
  let f := Set.Infinite.natEmbedding _ h0
  choose γ hγ hO using fun i => (f i).2
  obtain ⟨i, j, hij, h1⟩ := h γ hγ
  exact hij (f.injective (Subtype.ext (by rw [← hO, ← hO, h1])))

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} (hf : HasFlatConnection D.isLocalFrameOn D.field)
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {a b : D.BlownUpClass}

/-- Limits of zeros of a section up to gauge transformations are zeros. -/
theorem apply_eq_zero_of_tendsToPair {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
    (hσ : IsBasepointSection D.frame (direction D.isLocalFrameOn D.field) p σ)
    {c : ℕ → BlownUp D.Slice}
    {c₀ : BlownUp D.Slice} (hc : ∀ i, IsConfiguration D.frame (c i)) (h0 : ∀ i, σ (c i) = 0)
    (hc₀ : IsConfiguration D.frame c₀) {g : ℕ → D.Slice → ℂ} (hg : ∀ i, g i ∈ gaugeGroup D.Slice)
    (h : TendsToPair D.frame (fun i => (c i).gauge D.isLocalFrameOn D.field (g i)) c₀) :
    σ c₀ = 0 := by
  have h1 : IsSectionFamily D.isLocalFrameOn D.field p fun _ : ℝ => σ :=
    ⟨fun _ => hσ, fun l _ c _ hc => hσ.2 l c hc⟩
  refine tendsto_nhds_unique (h1.tendsto D.contMDiff_field D.field_ne_zero
    (tendsto_const_nhds (x := 0)) (fun i => (hc i).gauge (SeibergWitten.contMDiff_direction _ _
      D.contMDiff_field D.field_ne_zero) (hg i) D.field_ne_zero) hc₀ h)
    (tendsto_const_nhds.congr fun i => ?_)
  rw [hσ.apply_gauge (hg i) (hc i).1, h0, mul_zero]

include hf ha

/-- **The sets of trajectories** that are counted are finite. -/
theorem finite_trajectories {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
    (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) (a b : D.BlownUpClass) :
    (a ∉ stableClasses _ _ _ → b ∉ unstableClasses _ _ _ → (rigidTrajectories _ _ _ a b).Finite ∧
      (cutTrajectories _ _ _ σ a b).Finite) ∧
    (rigidReducibleTrajectories _ _ _ a b).Finite ∧
      (cutReducibleTrajectories _ _ _ σ a b).Finite := by
  have hu0 := D.field_ne_zero
  obtain ⟨deg, hdeg, -⟩ := exists_isDegree_lifts hf ha
  -- two members of a convergent sequence
  have key {T : Set (ℝ → Tangent D.Slice)} {γ : ℕ → ℝ → BlownUp D.Slice} {γ₀ : ℝ → BlownUp D.Slice}
      (hγ : ∀ i, IsTrajectory _ _ _ a b (γ i)) (h₀ : IsTrajectory _ _ _ a b γ₀)
      (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ γ₀)
      (hT : T = univ ∧ a ∉ stableClasses _ _ _ ∨
        T = boundaryVariations ∧ (∀ t, (γ₀ t).radius = 0) ∧ ∀ i t, (γ i t).radius = 0) :=
    h₀.eventually_mem_orbit D.contMDiff_field D.field_ne_zero D.isTame ha (T := T)
      (γ' := fun j i => γ (i + j)) (hT.imp_right fun h => ⟨h.1, h.2.1, fun _ => .of_forall
        fun _ => h.2.2 _⟩) (fun j => h.comp (strictMono_id.add_const j.1)) fun _ => .of_forall
        fun _ => hγ _
  have hO {γ δ : ℝ → BlownUp D.Slice} {s t : ℝ} (h : (fun r => δ (r + t)) ∈
      unparametrisedOrbit D.isLocalFrameOn D.field fun r => γ (r + s)) :
      unparametrisedOrbit D.isLocalFrameOn D.field δ =
        unparametrisedOrbit D.isLocalFrameOn D.field γ := by
    have h1 (γ : ℝ → BlownUp D.Slice) (s : ℝ) := unparametrisedOrbit_eq (he := D.isLocalFrameOn)
      (u := D.field) hu0 ⟨s, mem_gaugeOrbit_self hu0 fun t => γ (t + s)⟩
    rw [← h1 δ t, unparametrisedOrbit_eq hu0 h, h1 γ s]
  refine ⟨fun haS hbU => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 : rigidTrajectories _ _ _ a b = unparametrisedOrbit D.isLocalFrameOn D.field ''
        {γ | IsTrajectory _ _ _ a b γ ∧ ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ ∧
          HasDimension D.isLocalFrameOn D.field D.perturbation γ 1} :=
      Set.ext fun P => ⟨fun ⟨γ, h1, h2, h3, h4⟩ => ⟨γ, ⟨h1, h2, h3⟩, h4.symm⟩,
        fun ⟨γ, ⟨h1, h2, h3⟩, h4⟩ => ⟨γ, h1, h2, h3, h4.symm⟩⟩
    rw [h1]
    refine finite_image_of_exists fun γ hγ => ?_
    have h2 := hdeg.sub_eq (hγ 0).1 (fun h => haS h.1) (hγ 0).2.2
    have hab : a ≠ b := by
      rintro rfl
      omega
    obtain ⟨ψ, hψ, s, a', b', γ₀, h3, h4, -, h5, h6, h7⟩ :=
      (exists_subseq hf ha (fun i => (hγ i).1) (.inl rfl)).2 hab
    obtain ⟨rfl, rfl, h8, -⟩ := unbroken_of_sub_le_one ha hdeg haS hbU h2.le h5 h3 h4 h6
    obtain ⟨i, hi⟩ := ((key (fun i => (hγ (ψ i)).1.comp_add_const (s i)) h3 (h7 rfl rfl)
      (.inl ⟨rfl, haS⟩)).1 h8 h4).exists
    exact ⟨_, _, (hψ i.lt_succ_self).ne', hO hi⟩
  · have h1 : cutTrajectories _ _ _ σ a b = gaugeOrbit D.isLocalFrameOn D.field ''
        {γ | IsTrajectory _ _ _ a b γ ∧ HasDimension D.isLocalFrameOn D.field D.perturbation γ 2 ∧
          σ (γ 0) = 0} :=
      Set.ext fun P => ⟨fun ⟨γ, h1, h2, h3, h4⟩ => ⟨γ, ⟨h1, h2, h3⟩, h4.symm⟩,
        fun ⟨γ, ⟨h1, h2, h3⟩, h4⟩ => ⟨γ, h1, h2, h3, h4.symm⟩⟩
    rw [h1]
    refine finite_image_of_exists fun γ hγ => ?_
    have h2 := hdeg.sub_eq (hγ 0).1 (fun h => haS h.1) (hγ 0).2.1
    obtain ⟨ψ, hψ, a', b', γ₀, h3, -, h5, h6, ⟨g, hg, h7⟩, h8⟩ :=
      (exists_subseq hf ha (fun i => (hγ i).1) (.inl rfl)).1
    have h9 := apply_eq_zero_of_tendsToPair hσ.1 (fun i => (hγ (ψ i)).1.2.1 0)
      (fun i => (hγ (ψ i)).2.2) (h3.2.1 0) hg h7
    obtain ⟨rfl, rfl, h10, -⟩ := unbroken_of_eq_zero ha hdeg hσ haS hbU h2.le h5 h3 h9 h6
    obtain ⟨i, hi⟩ := ((key (fun i => (hγ (ψ i)).1) h3 (h8 rfl rfl) (.inl ⟨rfl, haS⟩)).2 hσ h10 h9
      fun _ => .of_forall fun _ => (hγ (ψ _)).2.2).exists
    exact ⟨_, _, (hψ i.lt_succ_self).ne', gaugeOrbit_eq hu0 hi⟩
  · have h1 : rigidReducibleTrajectories _ _ _ a b = unparametrisedOrbit D.isLocalFrameOn D.field ''
        {γ | IsTrajectory _ _ _ a b γ ∧ ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ ∧
          (∀ t, (γ t).radius = 0) ∧
          HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ 1} :=
      Set.ext fun P => ⟨fun ⟨γ, h1, h2, h3, h4, h5⟩ => ⟨γ, ⟨h1, h2, h3, h4⟩, h5.symm⟩,
        fun ⟨γ, ⟨h1, h2, h3, h4⟩, h5⟩ => ⟨γ, h1, h2, h3, h4, h5.symm⟩⟩
    rw [h1]
    refine finite_image_of_exists fun γ hγ => ?_
    have h2 := hdeg.sub_eq_of_radius_eq_zero (hγ 0).1 (hγ 0).2.2.1 (hγ 0).2.2.2
    have hab : a ≠ b := by
      rintro rfl
      omega
    obtain ⟨ψ, hψ, s, a', b', γ₀, h3, h4, h0, h5, h6, h7⟩ := (exists_subseq hf ha
      (fun i => (hγ i).1) (I := {0}) (.inr ⟨rfl, fun i => (hγ i).2.2.1⟩)).2 hab
    obtain ⟨rfl, rfl, h8⟩ := unbroken_of_boundary ha hdeg (m := 1) (by push_cast; omega) h5 h3 h0
      (fun n hn => one_le_of_hasDimensionWithin ha h3 h4 (.inr ⟨rfl, h0⟩) hn) h6
    obtain ⟨i, hi⟩ := ((key (fun i => (hγ (ψ i)).1.comp_add_const (s i)) h3 (h7 rfl rfl)
      (.inr ⟨rfl, h0, fun i t => (hγ (ψ i)).2.2.1 _⟩)).1 h8 h4).exists
    exact ⟨_, _, (hψ i.lt_succ_self).ne', hO hi⟩
  · have h1 : cutReducibleTrajectories _ _ _ σ a b = gaugeOrbit D.isLocalFrameOn D.field ''
        {γ | IsTrajectory _ _ _ a b γ ∧ (∀ t, (γ t).radius = 0) ∧
          HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ 2 ∧ σ (γ 0) = 0} :=
      Set.ext fun P => ⟨fun ⟨γ, h1, h2, h3, h4, h5⟩ => ⟨γ, ⟨h1, h2, h3, h4⟩, h5.symm⟩,
        fun ⟨γ, ⟨h1, h2, h3, h4⟩, h5⟩ => ⟨γ, h1, h2, h3, h4, h5.symm⟩⟩
    rw [h1]
    refine finite_image_of_exists fun γ hγ => ?_
    have h2 := hdeg.sub_eq_of_radius_eq_zero (hγ 0).1 (hγ 0).2.1 (hγ 0).2.2.1
    obtain ⟨ψ, hψ, a', b', γ₀, h3, h0, h5, h6, ⟨g, hg, h7⟩, h8⟩ := (exists_subseq hf ha
      (fun i => (hγ i).1) (I := {0}) (.inr ⟨rfl, fun i => (hγ i).2.1⟩)).1
    have h9 := apply_eq_zero_of_tendsToPair hσ.1 (fun i => (hγ (ψ i)).1.2.1 0)
      (fun i => (hγ (ψ i)).2.2.2) (h3.2.1 0) hg h7
    obtain ⟨rfl, rfl, h10⟩ := unbroken_of_boundary ha hdeg (m := 2) (by push_cast; omega) h5 h3 h0
      (fun n hn => two_le_of_eq_zero hσ h3 h9 (.inr ⟨rfl, h0⟩) hn) h6
    obtain ⟨i, hi⟩ := ((key (fun i => (hγ (ψ i)).1) h3 (h8 rfl rfl)
      (.inr ⟨rfl, h0, fun i => (hγ (ψ i)).2.1⟩)).2 hσ h10 h9
      fun _ => .of_forall fun _ => (hγ (ψ _)).2.2.2).exists
    exact ⟨_, _, (hψ i.lt_succ_self).ne', gaugeOrbit_eq hu0 hi⟩

end FurtherProofs.MonopoleKnot.SliceDatum
