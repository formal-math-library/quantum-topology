/-
Limits of trajectories through a window of the rate.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Exists
import Canon.Lemmas.MonopoleFloer.Degrees.Finiteness
import Canon.Lemmas.MonopoleFloer.Limits.RateGrowth
import Canon.Lemmas.MonopoleFloer.PathSections.Basic
import Canon.Lemmas.MonopoleFloer.Push.LimitDegrees
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryLimits

/-!
# Limits of trajectories through a window of the rate

The rate at time zero tells the trajectories of the towers apart: those in moduli spaces of
dimension at most two whose rate at time zero is bounded run between finitely many classes, and
subconverge up to gauge at time zero to trajectories of the same kind.  If the limit lies in a
moduli space of dimension two, then the trajectories tend to it at all times together.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.finite_setOf_isTrajectory`: finitely many pairs of
  classes are joined by such trajectories.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_subseq_of_abs_rate_le`: **the limits**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The solutions within a set of variations have at most the dimension of the moduli space. -/
theorem HasDimensionWithin.le_of_hasDimension
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {a b : CriticalClass he u q}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)} (hT : 0 ∈ T)
    {m n : ℕ} (hm : HasDimensionWithin he u q T γ m) (hn : HasDimension he u q γ n) : m ≤ n := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  obtain ⟨w, hi, hw, -⟩ :=
    hm.exists_basis hu hu0 hq hγ (hN c hc.1) (hN c' hc'.1) h₀ h₁ hT
  obtain ⟨w', hi', -, hker⟩ := HasDimensionWithin.exists_basis hu hu0 hq hγ (hN c hc.1)
    (hN c' hc'.1) h₀ h₁ (mem_univ _) hn
  have : FiniteDimensional ℝ (Submodule.span ℝ (range w')) := .span_of_finite ℝ (finite_range _)
  rw [← Fintype.card_fin m, ← finrank_span_eq_card hi, ← Fintype.card_fin n,
    ← finrank_span_eq_card hi']
  exact Submodule.finrank_mono (Submodule.span_le.2 (range_subset_iff.2 fun i =>
    hker _ (hw i).1 (hw i).2.1 fun _ => mem_univ _))

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

section

variable (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {deg : D.BlownUpClass → ℤ} (hdeg : IsDegree D.isLocalFrameOn D.field D.perturbation deg)
include ha hdeg

/-- Reducible trajectories in moduli spaces of dimension at most two. -/
theorem exists_isLowWithin_iff_of_radius_eq_zero {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    (h : IsTrajectory _ _ _ a b γ) (h0 : ∀ t, (γ t).radius = 0) :
    (∃ T, IsLowWithin D.isLocalFrameOn D.field D.perturbation T γ) ↔
      deg a - boundaryShift _ _ _ a - (deg b - boundaryShift _ _ _ b) ≤ 2 := by
  obtain ⟨m, hm, h1, -⟩ := exists_sub_eq_of_radius_eq_zero ha hdeg h h0
  rw [h1]
  refine ⟨?_, fun h2 => ⟨_, ⟨a, b, h⟩, .inr ⟨rfl, h0⟩, m, by omega, hm⟩⟩
  rintro ⟨T, -, rfl | ⟨rfl, -⟩, n, hn, h2⟩
  · have := HasDimensionWithin.le_of_hasDimension D.contMDiff_field D.field_ne_zero D.isTame ha.1 h
      (T := boundaryVariations) (fun _ => rfl) hm h2
    omega
  · have := hdeg.sub_eq_of_radius_eq_zero h h0 h2
    omega

/-- Irreducible trajectories in moduli spaces of dimension at most two. -/
theorem exists_isLowWithin_iff_of_radius_ne_zero {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    (h : IsTrajectory _ _ _ a b γ) (h0 : ¬ ∀ t, (γ t).radius = 0) :
    (∃ T, IsLowWithin D.isLocalFrameOn D.field D.perturbation T γ) ↔ deg a - deg b ≤ 2 := by
  have hab : ¬ (a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _) := fun hab =>
    h0 (radius_eq_zero_of_isTrajectory h (.inl hab.1))
  constructor
  · rintro ⟨T, -, rfl | hT, n, hn, h2⟩
    · have := hdeg.sub_eq h hab h2
      omega
    · exact absurd hT.2 h0
  · obtain ⟨n, hn, h2, -⟩ := exists_sub_eq ha hdeg h hab
    exact fun h1 => ⟨_, ⟨a, b, h⟩, .inl rfl, n, by omega, hn⟩

/-- **Finitely many pairs of classes** are joined by trajectories in moduli spaces of dimension at
most two whose rate at time zero is bounded. -/
theorem finite_setOf_isTrajectory (hf : HasFlatConnection D.isLocalFrameOn D.field) (R : ℝ) :
    {p : D.BlownUpClass × D.BlownUpClass | ∃ γ T, IsTrajectory _ _ _ p.1 p.2 γ ∧
      IsLowWithin D.isLocalFrameOn D.field D.perturbation T γ ∧
      |rate D.isLocalFrameOn D.field D.perturbation (γ 0)| ≤ R}.Finite := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  obtain ⟨M, hM⟩ := exists_rate_le_add_of_isTrajectory hu hu0 hq hf ha.1
  choose r hr using fun a : D.BlownUpClass => show ∃ r, ∀ c, a.IsRepresentedBy _ _ _ c →
      rate D.isLocalFrameOn D.field D.perturbation c = r by
    obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep a
    have h : MonopoleFloer.CriticalClass.IsRepresentedBy _ _ _ (Quot.mk _ ⟨c, hc⟩) c := ⟨hc, rfl⟩
    exact ⟨_, fun c' hc' => (h.rate_eq hu hu0 hq hc').2⟩
  have hfin : {a | |r a| ≤ R + M}.Finite :=
    (finite_criticalClass hu hu0 hq ha.1 (R + M)).subset fun a h => by
      obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep a
      exact ⟨c, ⟨hc, rfl⟩, by rwa [hr _ c ⟨hc, rfl⟩]⟩
  have hpos {a : D.BlownUpClass} (h : a ∉ unstableClasses _ _ _) : 0 ≤ r a := by
    obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep a
    rw [← hr _ c ⟨hc, rfl⟩]
    by_contra h0
    have h1 : rate D.isLocalFrameOn D.field D.perturbation c * c.radius = 0 :=
      congrArg (fun v : Tangent D.Slice => v.2.1) hc.2
    exact h ⟨c, ⟨hc, rfl⟩, (mul_eq_zero.1 h1).resolve_left (not_le.1 h0).ne, not_le.1 h0⟩
  have hneg {a : D.BlownUpClass} (h : a ∈ unstableClasses _ _ _) : r a < 0 := by
    obtain ⟨c, hc, -, h⟩ := h
    rwa [← hr a c hc]
  -- the degrees of the classes at the late end are bounded above
  obtain ⟨N, hN⟩ : ∃ N, ∀ b, r b ≤ R + M → deg b ≤ N := by
    obtain ⟨N, hN⟩ := ((hfin.union (hdeg.finite_unstable 0)).image deg).bddAbove
    refine ⟨max N 0, fun b hb => ?_⟩
    by_cases hU : b ∈ unstableClasses _ _ _
    · rcases le_total (deg b) 0 with h | h
      exacts [h.trans (le_max_right _ _), (hN ⟨b, .inr ⟨hU, h⟩, rfl⟩).trans (le_max_left _ _)]
    · exact (hN ⟨b, .inl ((abs_of_nonneg (hpos hU)).trans_le hb), rfl⟩).trans (le_max_left _ _)
  have hA : {a | -(R + M) ≤ r a ∧ deg a ≤ N + 3}.Finite := by
    refine (hfin.union (hdeg.finite (N + 3))).subset fun a h => ?_
    by_cases hU : a ∈ unstableClasses _ _ _
    · exact .inl ((abs_of_neg (hneg hU)).trans_le (neg_le.1 h.1))
    · exact .inr ⟨hU, h.2⟩
  obtain ⟨N', hN'⟩ := (hA.image deg).bddBelow
  refine (hA.prod (hfin.union (hdeg.finite_unstable (N' - 3)))).subset
    fun ⟨a, b⟩ ⟨γ, T, h, hT, h0⟩ => ?_
  dsimp only at h
  have hab : deg a ≤ deg b + 3 := by
    by_cases h1 : ∀ t, (γ t).radius = 0
    · have h2 := (exists_isLowWithin_iff_of_radius_eq_zero ha hdeg h h1).1 ⟨T, hT⟩
      rw [boundaryShift, boundaryShift] at h2
      split_ifs at h2 <;> omega
    · have := (exists_isLowWithin_iff_of_radius_ne_zero ha hdeg h h1).1 ⟨T, hT⟩
      omega
  obtain ⟨c, hc, h1⟩ := h.2.2.2.1
  obtain ⟨d, hd, h2⟩ := h.2.2.2.2
  have ha1 : -(R + M) ≤ r a := by
    rw [← hr a c hc]
    refine ge_of_tendsto (tendsto_rate_of_isConfiguration hu hu0 hq h.2.1 hc.1.1 h1)
      ((eventually_le_atBot 0).mono fun s hs => ?_)
    linarith [hM a b γ h s 0 hs, (abs_le.1 h0).1]
  have hb1 : r b ≤ R + M := by
    rw [← hr b d hd]
    refine le_of_tendsto (tendsto_rate_of_isConfiguration hu hu0 hq h.2.1 hd.1.1 h2)
      ((eventually_ge_atTop 0).mono fun t ht => ?_)
    linarith [hM a b γ h 0 t ht, (abs_le.1 h0).2]
  have ha2 : a ∈ {a | -(R + M) ≤ r a ∧ deg a ≤ N + 3} := ⟨ha1, by linarith [hN b hb1]⟩
  refine ⟨ha2, ?_⟩
  by_cases hU : b ∈ unstableClasses _ _ _
  · exact .inr ⟨hU, by linarith [hN' ⟨a, ha2, rfl⟩]⟩
  · exact .inl ((abs_of_nonneg (hpos hU)).trans_le hb1)

end

/-- **Limits of trajectories of low dimension** through a window of the rate.  Nothing breaks off if
the limit lies in a moduli space of dimension two. -/
theorem exists_subseq_of_abs_rate_le (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (R : ℝ)
    {γ : ℕ → ℝ → BlownUp D.Slice}
    (hγ : ∀ i, ∃ T, IsLowWithin D.isLocalFrameOn D.field D.perturbation T (γ i))
    (hR : ∀ i, |rate D.isLocalFrameOn D.field D.perturbation (γ i 0)| ≤ R) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a b : D.BlownUpClass,
      (∀ i, IsTrajectory _ _ _ a b (γ (ψ i))) ∧ ∃ γ₀ : ℝ → BlownUp D.Slice,
      (∃ T, IsLowWithin D.isLocalFrameOn D.field D.perturbation T γ₀) ∧
      |rate D.isLocalFrameOn D.field D.perturbation (γ₀ 0)| ≤ R ∧
      (∃ g : ℕ → D.Slice → ℂ, (∀ i, g i ∈ gaugeGroup D.Slice) ∧
        TendsToPair D.frame (fun i => (γ (ψ i) 0).gauge D.isLocalFrameOn D.field (g i)) (γ₀ 0)) ∧
      ((∀ t, 0 < (γ₀ t).radius) ∧ HasDimension D.isLocalFrameOn D.field D.perturbation γ₀ 2 ∨
          (∀ t, (γ₀ t).radius = 0) ∧
            HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ₀ 2 →
        IsTrajectory _ _ _ a b γ₀ ∧
          ((∀ t, (γ₀ t).radius = 0) → ∀ i t, (γ (ψ i) t).radius = 0) ∧
          MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun i => γ (ψ i)) γ₀) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨deg, hdeg, -⟩ := exists_isDegree_lifts hf ha
  choose a b hab using fun i => (hγ i).choose_spec.1
  -- infinitely many of the trajectories have the same ends
  obtain ⟨⟨a₀, b₀⟩, h0⟩ : ∃ p : D.BlownUpClass × D.BlownUpClass, ∃ᶠ i in atTop, (a i, b i) = p := by
    by_contra! h
    obtain ⟨i, hi⟩ :=
      ((finite_setOf_isTrajectory ha hdeg hf R).eventually_all.2 fun p _ => h p).exists
    obtain ⟨T, hT⟩ := hγ i
    exact hi _ ⟨γ i, T, hab i, hT, hR i⟩ rfl
  have h1 (i : ℕ) (hi : (a i, b i) = (a₀, b₀)) : IsTrajectory _ _ _ a₀ b₀ (γ i) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
    exact hab i
  have hlim {φ : ℕ → ℕ} {γ₀ : ℝ → BlownUp D.Slice} {a' b' : D.BlownUpClass}
      (h : IsTrajectory _ _ _ a' b' γ₀) {g : ℕ → D.Slice → ℂ} (hg : ∀ i, g i ∈ gaugeGroup D.Slice)
      (ht : TendsToPair D.frame (fun i => (γ (φ i) 0).gauge D.isLocalFrameOn D.field (g i))
        (γ₀ 0)) : |rate D.isLocalFrameOn D.field D.perturbation (γ₀ 0)| ≤ R := by
    have hc (i : ℕ) := (hab (φ i)).2.1 0
    refine le_of_tendsto (ht.tendsto_rate hu hu0 hq
      (.of_forall fun i => (hc i).gauge hn (hg i) hu0) (h.2.1 0)).abs (.of_forall fun i => ?_)
    rw [rate_gauge hu hu0 hq (hg i) (hc i).1]
    exact hR _
  obtain h2 | h2 := frequently_or_distrib.1 <| h0.mono fun i hi =>
    (em (∀ t, (γ i t).radius = 0)).imp (And.intro hi) (And.intro hi)
  · -- the trajectories are reducible
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop h2
    obtain ⟨⟨ψ, hψ, a', b', γ₀, h, hI, ha', hb', ⟨g, hg, ht⟩, hp⟩, -⟩ :=
      exists_subseq hf ha (fun i => h1 _ (hφ' i).1) (.inr ⟨rfl, fun i => (hφ' i).2⟩)
    have h2 := h1 _ (hφ' 0).1
    have h3 := (exists_isLowWithin_iff_of_radius_eq_zero ha hdeg h2 (hφ' 0).2).1 (hγ _)
    have h4 := Reaches.degree_le_of_boundary ha hdeg ha'
    have h5 := Reaches.degree_le_of_boundary ha hdeg hb'
    refine ⟨φ ∘ ψ, hφ.comp hψ, a₀, b₀, fun i => h1 _ (hφ' _).1, γ₀,
      (exists_isLowWithin_iff_of_radius_eq_zero ha hdeg h hI).2 (by omega), hlim h hg ht,
      ⟨g, hg, ht⟩, ?_⟩
    rintro (h6 | h6)
    · exact absurd (hI 0) (h6.1 0).ne'
    · have h7 := hdeg.sub_eq_of_radius_eq_zero h hI h6.2
      obtain rfl : a₀ = a' := by
        by_contra h8
        have := h4.2 h8
        omega
      obtain rfl : b' = b₀ := by
        by_contra h8
        have := h5.2 h8
        omega
      exact ⟨h, fun _ i => (hφ' _).2, hp rfl rfl⟩
  · -- the trajectories are irreducible
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop h2
    obtain ⟨⟨ψ, hψ, a', b', γ₀, h, -, ha', hb', ⟨g, hg, ht⟩, hp⟩, -⟩ :=
      exists_subseq hf ha (fun i => h1 _ (hφ' i).1) (.inl rfl)
    have h2 := h1 _ (hφ' 0).1
    have h3 := (exists_isLowWithin_iff_of_radius_ne_zero ha hdeg h2 (hφ' 0).2).1 (hγ _)
    have hS : a₀ ∉ stableClasses _ _ _ := fun hS =>
      (hφ' 0).2 (radius_eq_zero_of_isTrajectory h2 (.inl hS))
    have hU : b₀ ∉ unstableClasses _ _ _ := fun hU =>
      (hφ' 0).2 (radius_eq_zero_of_isTrajectory h2 (.inr hU))
    have h4 := Reaches.degree_le ha hdeg ha'
    have h5 := Reaches.degree_le ha hdeg hb'
    have h6 (h6 : a₀ ≠ a') := h4.2 h6 (.inl hS)
    have h7 (h7 : b' ≠ b₀) := h5.2 h7 (.inr hU)
    -- a reducible limit lies in a reducible moduli space of dimension at most one
    have h8 (hI : ∀ t, (γ₀ t).radius = 0) :
        deg a' - boundaryShift _ _ _ a' - (deg b' - boundaryShift _ _ _ b') ≤ 1 := by
      have h9 : a₀ = a' → a' ∈ unstableClasses _ _ _ := by
        rintro rfl
        exact (mem_stableClasses_or hu hu0 hq hI ha.1 h.2.2.2.1).resolve_left hS
      have h10 : b' ∈ unstableClasses _ _ _ → b' ≠ b₀ := by
        rintro h10 rfl
        exact hU h10
      rw [boundaryShift, boundaryShift]
      split_ifs with h11 h12 h12
      · have := h7 (h10 h12)
        omega
      · omega
      · have := h6 fun h => h11 (h9 h)
        have := h7 (h10 h12)
        omega
      · have := h6 fun h => h11 (h9 h)
        omega
    refine ⟨φ ∘ ψ, hφ.comp hψ, a₀, b₀, fun i => h1 _ (hφ' _).1, γ₀, ?_, hlim h hg ht,
      ⟨g, hg, ht⟩, ?_⟩
    · by_cases hI : ∀ t, (γ₀ t).radius = 0
      · exact (exists_isLowWithin_iff_of_radius_eq_zero ha hdeg h hI).2 ((h8 hI).trans (by simp))
      · exact (exists_isLowWithin_iff_of_radius_ne_zero ha hdeg h hI).2 (by omega)
    · rintro (h9 | h9)
      · have h10 := hdeg.sub_eq h (fun h10 => (h9.1 0).ne'
          (radius_eq_zero_of_isTrajectory h (.inl h10.1) 0)) h9.2
        obtain rfl : a₀ = a' := by
          by_contra h11
          have := h6 h11
          omega
        obtain rfl : b' = b₀ := by
          by_contra h11
          have := h7 h11
          omega
        exact ⟨h, fun hI => absurd (hI 0) (h9.1 0).ne', hp rfl rfl⟩
      · have h10 := hdeg.sub_eq_of_radius_eq_zero h h9.1 h9.2
        have := h8 h9.1
        omega

end FurtherProofs.MonopoleKnot.SliceDatum
