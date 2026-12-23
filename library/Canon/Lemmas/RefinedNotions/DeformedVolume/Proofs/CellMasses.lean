/-
The volumes of the cells of a cone metric.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.ConeCells

/-!
# The volumes of the cells of a cone metric

The cells that cut the universal cover of the smooth part of a cone manifold have the same volumes
in the manifold and in hyperbolic space.  So in a cone metric of small angle the cells in a shell
about the singular locus have little of the volume.

## Main results

* `RefinedNotions.IsCellCover.exists_dist_lt`: a tuple with a weight is near an isometric copy.
* `RefinedNotions.IsCellCover.mul_sum_measure_le`: **the cells in a shell have little of the volume**.
-/

noncomputable section

open MeasureTheory Measure Set Metric Topology
open UniformSpace (Completion)
open scoped MatrixGroups NNReal

namespace RefinedNotions

open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace
open Hyperbolic.UpperHalfSpace (toOther)
open Canon.UpperHalfSpace3 (hyperbolicMeasure)

section LocallyIsometric

variable {E X : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] {f : E → X}

/-- A map that is isometric on a set preserves its volume. -/
theorem measure_image_of_dist_eq {A : Set E} (hf : ∀ a ∈ A, ∀ b ∈ A, dist (f a) (f b) = dist a b) :
    (μHE[3] : Measure X) (f '' A) = μHE[3] A := by
  have h1 := (Isometry.of_dist_eq fun a b : A => hf a a.2 b b.2).euclideanHausdorffMeasure_image
    (d := 3) univ
  have h2 := (isometry_subtype_coe : Isometry (Subtype.val : A → E)).euclideanHausdorffMeasure_image
    (d := 3) univ
  rw [image_univ, ← image_eq_range] at h1
  rw [image_univ, Subtype.range_coe] at h2
  exact h1.trans h2.symm

/-- An injective map that is isometric near each point preserves the volume. -/
theorem measure_image_of_injOn [PolishSpace E]
    (hf : ∀ p, ∃ ε > 0, ∀ a ∈ ball p ε, ∀ b ∈ ball p ε, dist (f a) (f b) = dist a b) {A : Set E}
    (hA : MeasurableSet A) (hinj : InjOn f A) :
    MeasurableSet (f '' A) ∧ (μHE[3] : Measure X) (f '' A) = μHE[3] A := by
  choose ε hε hiso using hf
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun p =>
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => by
      rw [NNReal.coe_one, one_mul, hiso p a ha b hb]).continuousOn.continuousAt
        (ball_mem_nhds p (hε p))
  have hmeas : ∀ B ⊆ A, MeasurableSet B → MeasurableSet (f '' B) := fun B hB hBm =>
    hBm.image_of_continuousOn_injOn hcont.continuousOn (hinj.mono hB)
  refine ⟨hmeas A subset_rfl hA, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, -⟩
  · simp
  obtain ⟨t, ht, hcov⟩ := TopologicalSpace.countable_cover_nhds (f := fun p => ball p (ε p))
    fun p => ball_mem_nhds p (hε p)
  obtain ⟨x₀, hx₀, -⟩ := mem_iUnion₂.1 (hcov.symm ▸ mem_univ p₀)
  obtain ⟨u, rfl⟩ := ht.exists_eq_range ⟨x₀, hx₀⟩
  rw [biUnion_range] at hcov
  set P := disjointed fun n => ball (u n) (ε (u n))
  have hP : ∀ n, MeasurableSet (A ∩ P n) := fun n =>
    hA.inter (MeasurableSet.disjointed (fun n => measurableSet_ball) n)
  have hdisj : Pairwise (Function.onFun Disjoint fun n => A ∩ P n) := fun i j hij =>
    (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  have hAP : A = ⋃ n, A ∩ P n := by
    rw [← inter_iUnion, iUnion_disjointed, hcov, inter_univ]
  rw [hAP, image_iUnion, measure_iUnion hdisj hP, measure_iUnion (fun i j hij => ?_)
    fun n => hmeas _ inter_subset_left (hP n)]
  · exact tsum_congr fun n => measure_image_of_dist_eq fun a ha b hb =>
      hiso (u n) a (disjointed_subset _ n ha.2) b (disjointed_subset _ n hb.2)
  · refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact disjoint_left.1 (hdisj hij) ha (hinj hb.1 ha.1 hab ▸ hb)

end LocallyIsometric

/-- The projection of the cover to a metric space is isometric near each point. -/
theorem exists_forall_dist_base_eq {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] {π : X → Y}
    {h : IsLiftCover π} (p : LiftedSpace h) :
    ∃ ε > 0, ∀ a ∈ ball p ε, ∀ b ∈ ball p ε, dist (base a) (base b) = dist a b := by
  obtain ⟨ε, hε, U, hU, hpU, -, -, -, hiso⟩ := exists_sheet h p
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (show U ∈ 𝓝 p from hU.mem_nhds hpU)
  have hb : ∀ a ∈ ball p (min δ (ε / 2)), dist (base a) (base p) < ε / 2 := fun a ha =>
    (lipschitz_base.dist_le_mul a p).trans_lt (by
      rw [NNReal.coe_one, one_mul]
      exact (mem_ball.1 ha).trans_le (min_le_right _ _))
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun a ha b hb' => ?_⟩
  have h1 := hiso a (hδU (ball_subset_ball (min_le_left _ _) ha)) b
    (hδU (ball_subset_ball (min_le_left _ _) hb')) (by
      have := hb a ha
      have := hb b hb'
      rw [dist_comm (π p)]
      show dist (base a) (base p) + dist (base b) (base p) < ε
      linarith)
  rw [dist_edist a, edist_eq, h1]
  exact dist_edist _ _

namespace IsCellCover

/-- **A tuple with a weight is near an isometric copy** of the configuration. -/
theorem exists_dist_lt {Γ E : Type*} [Group Γ] [MetricSpace E] [MulAction Γ E]
    {D : E → Canon.UpperHalfSpace3} {δ : E → ℝ} {r η : ℝ} {cell : E → Set E}
    (hc : IsCellCover Γ δ r η cell) (h : IsDevelopedSpace Γ D δ) (hηr : η ≤ r) {k : ℕ}
    {x : Fin k → Canon.UpperHalfSpace3} {κ : Fin k → E}
    (hw : cellWeight (fun e => D '' cell e) x κ ≠ 0) :
    ∃ g : SL(2, ℂ), ∀ j, dist (g • x j) (D (κ j)) < η := by
  obtain ⟨g, hg⟩ : {g : SL(2, ℂ) | ∀ j, g • x j ∈ D '' cell (κ j)}.Nonempty :=
    nonempty_iff_ne_empty.2 fun h0 => hw (by rw [cellWeight, h0, measureReal_empty])
  refine ⟨g, fun j => ?_⟩
  obtain ⟨p, hp, hpg⟩ := hg j
  rw [← hpg, h.dist_map (κ j) p (mem_ball.2 ((hc.dist_lt hp).trans_le
    (hηr.trans (hc.le_of_nonempty _ ⟨p, hp⟩)))) _ (mem_ball_self (h.pos _))]
  exact hc.dist_lt hp

variable {N : Type*} [MetricSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {h : IsLiftCover (coverMap S)} {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}
  {r η : ℝ} {cell : LiftedSpace h → Set (LiftedSpace h)} (hc : IsCellCover S.Γ (depth h) r η cell)
  (hD : IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h)) (hηr : η ≤ r)
include hc hD hηr

/-- The volume of a developed cell is that of the cell. -/
theorem measure_image_cell [MeasurableSpace (LiftedSpace h)] [BorelSpace (LiftedSpace h)]
    (e : LiftedSpace h) : hyperbolicMeasure ((fun p : LiftedSpace h => toOther (dev p)) '' cell e) =
      (μHE[3] : Measure (LiftedSpace h)) (cell e) := by
  have himg : (fun p : LiftedSpace h => toOther (dev p)) '' cell e =
      toOther '' ((fun p : LiftedSpace h => dev p) '' cell e) := image_comp toOther _ _
  have hB : MeasurableSet ((fun p : LiftedSpace h => dev p) '' cell e) := by
    rw [← toOther.toHomeomorph.toMeasurableEquiv.measurableSet_image]
    exact himg ▸ (hc.isCellFamily hD hηr).measurableSet e
  have hcell : ∀ a ∈ cell e, a ∈ ball e (depth h e) := fun a ha => mem_ball.2
    ((hc.dist_lt ha).trans_le (hηr.trans (hc.le_of_nonempty _ ⟨a, ha⟩)))
  rw [himg, Hyperbolic.UpperHalfSpace.hyperbolicMeasure_image_toOther hB,
    Hyperbolic.UpperHalfSpace.volume_eq_euclideanHausdorffMeasure]
  exact measure_image_of_dist_eq fun a ha b hb =>
    (toOther.dist_eq _ _).symm.trans (hD.dist_map e a (hcell a ha) b (hcell b hb))

/-- **The volume of cells** is the volume of what they cover in the manifold. -/
theorem sum_measure_image_cell [MeasurableSpace N] [BorelSpace N] {F : Set (LiftedSpace h)}
    (hF : ∀ e, ∃! γ : S.Γ, γ • e ∈ F) {t : Finset (LiftedSpace h)} (ht : ∀ e ∈ t, e ∈ F) :
    ∑ e ∈ t, hyperbolicMeasure ((fun p : LiftedSpace h => toOther (dev p)) '' cell e) =
      (μHE[3] : Measure N) (base '' ⋃ e ∈ t, cell e) := by
  let _ : MeasurableSpace (LiftedSpace h) := borel _
  have : BorelSpace (LiftedSpace h) := ⟨rfl⟩
  have : PolishSpace (LiftedSpace h) := inferInstanceAs (PolishSpace Hyperbolic.UpperHalfSpace)
  have hinj : InjOn (base : LiftedSpace h → N) (⋃ e ∈ t, cell e) := fun p hp q hq hpq => by
    obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
    obtain ⟨e', he', hqe⟩ := mem_iUnion₂.1 hq
    obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 (Subtype.ext hpq)
    have h1 : (⟨γ, hγ⟩ : S.Γ) • p = q := hγp
    have h2 := hc.eq_of_mem (h1 ▸ (hc.smul_mem_iff ⟨γ, hγ⟩ e p).2 hpe) hqe
    have h3 := (hF e).unique (y₁ := ⟨γ, hγ⟩) (y₂ := 1) (h2 ▸ ht e' he')
      (by rw [one_smul]; exact ht e he)
    rw [← h1, h3, one_smul]
  rw [(measure_image_of_injOn exists_forall_dist_base_eq
      (t.measurableSet_biUnion fun e _ => hc.measurableSet e) hinj).2,
    measure_biUnion_finset (fun e _ e' _ hne => disjoint_left.2 fun p hp hp' =>
      hne (hc.eq_of_mem hp hp')) fun e _ => hc.measurableSet e]
  exact Finset.sum_congr rfl fun e _ => hc.measure_image_cell hD hηr e

open Classical in
/-- **The cells in a shell have little of the volume**: at most one `n`-th of what the cells farther
out have, if there is room for `n` more shells in the tubes. -/
theorem mul_sum_measure_le [CompactSpace N] (hK : IsCompact K) {θ R : ℝ}
    (hS : ∀ y ∈ K, ∃ C : AxisChart N K y, C.angle = θ ∧ MeridianFree C (coverMap S))
    (hR : 10000 ≤ R) (hθ0 : 0 < θ) (hθ : θ ≤ Real.exp (-R) / 10) {F : Set (LiftedSpace h)}
    (hF : ∀ e, ∃! γ : S.Γ, γ • e ∈ F) (hη : 0 < η) {a b : ℝ} (hra : r ≤ a) (hab : a ≤ b)
    (hba : b + 3 * η < 2 * a) (n : ℕ) (hn : a + (n + 1) * (b - a + 2 * η) ≤ R) :
    n * ∑ e ∈ (hc.finite_fundamental hF).toFinset with a ≤ depth h e ∧ depth h e < b,
        hyperbolicMeasure.real ((fun p : LiftedSpace h => toOther (dev p)) '' cell e) ≤
      ∑ e ∈ (hc.finite_fundamental hF).toFinset with b ≤ depth h e,
        hyperbolicMeasure.real ((fun p : LiftedSpace h => toOther (dev p)) '' cell e) := by
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  set t := (hc.finite_fundamental hF).toFinset
  have htF : ∀ e ∈ t, e ∈ F := fun e he => ((Set.Finite.mem_toFinset _).1 he).1
  have htop := (hc.isCellFamily hD hηr).measure_ne_top
  have hnear : ∀ {p e : LiftedSpace h}, p ∈ cell e →
      depth h p < depth h e + η ∧ depth h e < depth h p + η := fun {p e} hp => by
    have h1 := hc.dist_lt hp
    have h2 := hD.le_add_dist p e
    have h3 := hD.le_add_dist e p
    rw [dist_comm] at h3
    exact ⟨by linarith, by linarith⟩
  have key := mul_measure_shell_le (h := h) (range_coverMap S) hK hS hR hθ0 hθ
    (r := a - η) (c := b - a + 2 * η) (by linarith) (by linarith) n (by linarith)
  rw [show a - η + (b - a + 2 * η) = b + η by ring] at key
  have h1 : ((n : ℕ) : ENNReal) * ∑ e ∈ t with a ≤ depth h e ∧ depth h e < b,
        hyperbolicMeasure ((fun p : LiftedSpace h => toOther (dev p)) '' cell e) ≤
      ∑ e ∈ t with b ≤ depth h e,
        hyperbolicMeasure ((fun p : LiftedSpace h => toOther (dev p)) '' cell e) := by
    rw [hc.sum_measure_image_cell hD hηr hF fun e he => htF e (Finset.mem_filter.1 he).1,
      hc.sum_measure_image_cell hD hηr hF fun e he => htF e (Finset.mem_filter.1 he).1]
    refine (mul_le_mul_right (measure_mono ?_) _).trans (key.trans (measure_mono ?_))
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
      have h2 := (Finset.mem_filter.1 he).2
      have h3 := hnear hpe
      exact ⟨p, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : b + η ≤ depth h p := hp
      obtain ⟨e, he⟩ := hc.exists_mem p (by linarith)
      obtain ⟨γ, hγ, -⟩ := hF e
      have h2 := (hc.smul_mem_iff γ e p).2 he
      refine ⟨γ • p, mem_iUnion₂.2 ⟨γ • e, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
        ⟨hγ, _, h2⟩, ?_⟩, h2⟩, congrArg Subtype.val (S.proj_apply_of_mem γ.2 p)⟩
      rw [hD.smul_eq]
      linarith [(hnear he).1]
  have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun e _ => htop e) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum fun e _ => htop e,
    ENNReal.toReal_sum fun e _ => htop e] at h2

end IsCellCover

end RefinedNotions
