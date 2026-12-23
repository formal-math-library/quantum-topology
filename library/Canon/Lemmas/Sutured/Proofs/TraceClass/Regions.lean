/-
Circles in a surface, their regions and the maps of the surface to the circle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CurveCount
import Canon.Lemmas.FloerAnalysis.SURG.SegmentJumps
import Canon.Lemmas.Links2.AttachingCircles.Rank
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Circles with bands and their regions

Disjoint circles in an oriented surface are given with bands about them.  The indicator of a region,
a component of the complement, jumps across the circles.  By the relation between such jumps and the
degrees of maps to the circle, the regions tell how maps of the surface turn along the circles.

## Main results

* `Sutured.TraceClass.isPreconnected_compl_core_iff`: a circle does not separate a closed surface
  exactly when some map to the circle turns once along it.
* `Sutured.TraceClass.degree_eq_iff`: all maps of a torus to the circle turn as often along one
  circle as along another one exactly when the bands of the two circles point into each region
  between them from opposite sides.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Isotopy Published2.Links.AttachingCircles
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.TraceClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g n : ℕ}

/-- The middle circle of band coordinates. -/
def core {G : ℝ × ℝ → S} (hG : IsBand G) : C(Circle, S) :=
  ⟨Manifold.circleDescent fun θ => G (θ, 0), (Manifold.contMDiff_circleDescent (n := ∞)
    (hG.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff)
    fun θ => hG.periodic θ 0).continuous⟩

theorem core_exp {G : ℝ × ℝ → S} (hG : IsBand G) (θ : ℝ) : core hG (Circle.exp θ) = G (θ, 0) :=
  Manifold.circleDescent_exp (γ := fun θ => G (θ, 0)) (fun θ => hG.periodic θ 0) θ

theorem mem_range_core {G : ℝ × ℝ → S} (hG : IsBand G) {x : S} :
    x ∈ range (core hG) ↔ ∃ θ : ℝ, G (θ, 0) = x := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ, (core_exp hG θ).symm⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨Circle.exp θ, core_exp hG θ⟩

variable {G : Fin n → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))

/-- The union of the middle circles. -/
def cores : Set S := ⋃ i, range (core (hG i))

theorem mem_cores {x : S} : x ∈ cores hG ↔ ∃ i, ∃ θ : ℝ, G i (θ, 0) = x := by
  simp only [cores, mem_iUnion, mem_range_core]

theorem disjoint_core (hd : ∀ i j p q, |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) :
    Pairwise fun i j => Disjoint (range (core (hG i))) (range (core (hG j))) := fun i j hij =>
  disjoint_left.2 fun x hi hj => by
    obtain ⟨θ, rfl⟩ := (mem_range_core (hG i)).1 hi
    obtain ⟨φ, h⟩ := (mem_range_core (hG j)).1 hj
    exact hij (hd i j (θ, 0) (φ, 0) (by simp) (by simp) h.symm)

theorem notMem_cores (hd : ∀ i j p q, |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) {i : Fin n}
    {p : ℝ × ℝ} (hp : |p.2| < 1) (hp0 : p.2 ≠ 0) : G i p ∉ cores hG := fun h => by
  obtain ⟨j, θ, h⟩ := (mem_cores hG).1 h
  obtain rfl := hd j i (θ, 0) p (by simp) hp h
  exact hp0 ((hG j).injective (θ, 0) p (by simp) hp h).1.symm

variable [RiemannSurface S]

theorem isSmoothEmbedding_core {G : ℝ × ℝ → S} (hG : IsBand G) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (core hG) := by
  have := SmoothEmbedding.isManifold_real S
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun θ : ℝ => (θ, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) (hG.contMDiff.comp hs)
    (fun θ => hG.periodic θ 0) (fun θ h0 => ?_)
    (fun s t h => (hG.injective (s, 0) (t, 0) (by simp) (by simp) h).2)
  have h1 := ((hG.contMDiff (θ, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp θ
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ (0 : ℝ)).hasMFDerivAt
  have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (θ, 0)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) = 0 :=
    h1.mfderiv.symm.trans h0
  have h3 := hG.bandDeriv_injective (p := (θ, 0)) (by simp) (a₁ := (1, 0)) (a₂ := 0)
    ((congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h2).trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h3)

theorem isClosed_cores : IsClosed (cores hG) :=
  isClosed_iUnion_of_finite fun i => (isCompact_range (core (hG i)).continuous).isClosed

theorem isCurveFamily_core (hd : ∀ i j p q, |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) :
    IsCurveFamily fun i => core (hG i) :=
  Diag.isCurveFamily_of_isSmoothEmbedding (fun i => isSmoothEmbedding_core (hG i))
    (disjoint_core hG hd)

/-- The jump of a locally constant function across a middle circle, read on the band. -/
theorem hasJump_core (hpos : ∀ i, IsPositiveAt (G i) 0)
    (hd : ∀ i j p q, |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) {f : S → ℤ}
    (hf : ∀ p ∉ cores hG, ∀ᶠ z in 𝓝 p, f z = f p) (i : Fin n) (θ : ℝ) :
    HasJump f (core (hG i)) θ (f (G i (0, 1 / 2)) - f (G i (0, -(1 / 2)))) := by
  have hcf := isCurveFamily_core hG hd
  obtain ⟨m, hm⟩ := exists_hasJump hcf hf
  have hconst : ∀ u ∈ (cores hG)ᶜ, ∀ v ∈ connectedComponentIn (cores hG)ᶜ u, f v = f u :=
    fun u hu v hv => by
      have hfc : ContinuousOn f (cores hG)ᶜ := fun z hz =>
        (tendsto_nhds_of_eventually_eq (hf z hz)).mono_left nhdsWithin_le_nhds
      exact isPreconnected_connectedComponentIn.constant
        (hfc.mono (connectedComponentIn_subset _ _)) hv (mem_connectedComponentIn hu)
  rw [(hG i).sub_eq_of_segment (hpos i) (isClosed_cores hG) hconst hcf (k := i) (w := fun _ => 0)
      (differentiableAt_const _) (.of_forall fun s => core_exp (hG i) s) (hm i 0)
      (C' := ⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (core (hG j)))
      ((toFinite _).isClosed_biUnion fun j _ => (isCompact_range (core (hG j)).continuous).isClosed)
      (fun x hx => ?_) (fun hx => ?_) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) fun r hr hr0 => notMem_cores hG hd
        (abs_lt.2 ⟨by simp; linarith [hr.1], by simp; linarith [hr.2]⟩) hr0]
  · exact hm i θ
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    by_cases h : j = i
    · exact .inl (h ▸ hj)
    · exact .inr (mem_biUnion (by simpa using h) hj)
  · simp only [mem_iUnion, mem_range_core] at hx
    obtain ⟨j, hj, θ, hθ⟩ := hx
    exact hj (hd j i (θ, 0) (0, 0) (by simp) (by simp) hθ)

/-- The indicator of the region of `z`. -/
def region (z p : S) : ℤ := open Classical in
  if p ∈ connectedComponentIn (cores hG)ᶜ z then 1 else 0

omit [RiemannSurface S] in
theorem region_eq_one {z p : S} :
    region hG z p = 1 ↔ p ∈ connectedComponentIn (cores hG)ᶜ z := by
  unfold region
  split_ifs with h <;> simp [h]

omit [RiemannSurface S] in
theorem region_eq_zero_or (z p : S) : region hG z p = 0 ∨ region hG z p = 1 := by
  unfold region
  split_ifs <;> simp

omit [RiemannSurface S] in
/-- The indicator is constant on connected sets off the circles. -/
theorem region_eq_of_isPreconnected {z p q : S} {T : Set S} (hT : IsPreconnected T)
    (hTc : Disjoint T (cores hG)) (hp : p ∈ T) (hq : q ∈ T) : region hG z p = region hG z q := by
  have hsub : T ⊆ (cores hG)ᶜ := hTc.subset_compl_right
  have key : region hG z p = 1 ↔ region hG z q = 1 := by
    rw [region_eq_one, region_eq_one]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [connectedComponentIn_eq h]
    exacts [hT.subset_connectedComponentIn hp hsub hq, hT.subset_connectedComponentIn hq hsub hp]
  rcases region_eq_zero_or hG z p with h1 | h1 <;> rcases region_eq_zero_or hG z q with h2 | h2 <;>
    simp_all

theorem eventually_region (z : S) {p : S} (hp : p ∉ cores hG) :
    ∀ᶠ q in 𝓝 p, region hG z q = region hG z p := by
  have := ChartedSpace.locallyConnectedSpace ℂ S
  filter_upwards [(isClosed_cores hG).isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn (F := (cores hG)ᶜ) hp)] with q hq
  have h := connectedComponentIn_eq hq
  have key : region hG z q = 1 ↔ region hG z p = 1 := by
    rw [region_eq_one, region_eq_one]
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [connectedComponentIn_eq h', ← h]
      exact mem_connectedComponentIn hp
    · rw [connectedComponentIn_eq h']
      exact hq
  rcases region_eq_zero_or hG z q with h1 | h1 <;> rcases region_eq_zero_or hG z p with h2 | h2 <;>
    simp_all

/-- A region without walls is the whole complement. -/
theorem isPreconnected_compl_cores [PreconnectedSpace S] (hpos : ∀ i, IsPositiveAt (G i) 0)
    (hd : ∀ i j p q, |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) {z : S} (hz : z ∉ cores hG)
    (h : ∀ i, region hG z (G i (0, 1 / 2)) = region hG z (G i (0, -(1 / 2)))) :
    IsPreconnected (cores hG)ᶜ := by
  have key : (cores hG)ᶜ = connectedComponentIn (cores hG)ᶜ z :=
    Subset.antisymm (fun y hy => by
      rw [← region_eq_one, ← (region_eq_one hG).2 (mem_connectedComponentIn hz)]
      exact eq_of_hasJump_zero (isCurveFamily_core hG hd) (fun p hp => eventually_region hG z hp)
        (fun i θ => by
          simpa only [h, sub_self] using
            hasJump_core hG hpos hd (fun p hp => eventually_region hG z hp) i θ) hy hz)
      (connectedComponentIn_subset _ _)
  rw [key]
  exact isPreconnected_connectedComponentIn

/-- **One circle.**  A circle in a closed surface does not separate it exactly when some map to the
circle turns along it. -/
theorem isPreconnected_compl_core_iff [CompactSpace S] [ConnectedSpace S] {G : ℝ × ℝ → S}
    (hG : IsBand G) (hpos : IsPositiveAt G 0) :
    IsPreconnected (range (core hG))ᶜ ↔
      ∃ u : C(S, Circle), Circle.degree (u.comp (core hG)) = 1 := by
  have hc : cores (fun _ : Fin 1 => hG) = range (core hG) := iUnion_const _
  have hd : ∀ i j : Fin 1, ∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 → G p = G q → i = j :=
    fun i j _ _ _ _ _ => Subsingleton.elim i j
  constructor
  · intro h
    obtain ⟨u, hu⟩ := exists_degree_eq_ite (fun _ : Fin 1 => isSmoothEmbedding_core hG)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (by rwa [iUnion_const])
    exact ⟨u 0, (hu 0 0).trans (if_pos rfl)⟩
  · rintro ⟨u, hu⟩
    rw [← hc]
    have hz : G (0, 1 / 2) ∉ cores (fun _ : Fin 1 => hG) :=
      notMem_cores (fun _ => hG) hd (i := 0) (by norm_num [abs_of_pos]) (by norm_num)
    refine isPreconnected_compl_cores _ (fun _ => hpos) hd hz fun i => ?_
    have h := sum_mul_degree_eq_zero (isCurveFamily_core (fun _ : Fin 1 => hG) hd)
      (fun p hp => eventually_region _ _ hp)
      (hasJump_core _ (fun _ => hpos) hd fun p hp => eventually_region _ (G (0, 1 / 2)) hp) u
    rw [Fin.sum_univ_one] at h
    have h' : (region (fun _ : Fin 1 => hG) (G (0, 1 / 2)) (G (0, 1 / 2)) -
      region (fun _ : Fin 1 => hG) (G (0, 1 / 2)) (G (0, -(1 / 2)))) *
        Circle.degree (u.comp (core hG)) = 0 := h
    rw [hu, mul_one, sub_eq_zero] at h'
    exact h'

/-- **Two circles in a torus.** -/
theorem degree_eq_iff (hS : Surface.IsOfType S 1 0 0) {G : Fin 2 → ℝ × ℝ → S}
    (hG : ∀ i, IsBand (G i)) (hpos : ∀ i, IsPositiveAt (G i) 0)
    (hd : ∀ i j p q, |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    (hns : ∀ i, ∃ u : C(S, Circle), Circle.degree (u.comp (core (hG i))) = 1) :
    (∀ u : C(S, Circle), Circle.degree (u.comp (core (hG 0))) =
      Circle.degree (u.comp (core (hG 1)))) ↔
      ∀ z ∉ cores hG, (G 0 (0, 1 / 2) ∈ connectedComponentIn (cores hG)ᶜ z ∧
          G 1 (0, -(1 / 2)) ∈ connectedComponentIn (cores hG)ᶜ z) ∨
        (G 0 (0, -(1 / 2)) ∈ connectedComponentIn (cores hG)ᶜ z ∧
          G 1 (0, 1 / 2) ∈ connectedComponentIn (cores hG)ᶜ z) := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have hcf := isCurveFamily_core hG hd
  -- the relation of a region
  have hrel : ∀ (z : S) (u : C(S, Circle)),
      (region hG z (G 0 (0, 1 / 2)) - region hG z (G 0 (0, -(1 / 2)))) *
          Circle.degree (u.comp (core (hG 0))) +
        (region hG z (G 1 (0, 1 / 2)) - region hG z (G 1 (0, -(1 / 2)))) *
          Circle.degree (u.comp (core (hG 1))) = 0 := fun z u => by
    have h := sum_mul_degree_eq_zero hcf (fun p hp => eventually_region hG z hp)
      (hasJump_core hG hpos hd fun p hp => eventually_region hG z hp) u
    rwa [Fin.sum_univ_two] at h
  obtain ⟨u₀, hu₀⟩ := hns 0
  obtain ⟨u₁, hu₁⟩ := hns 1
  -- both circles are walls of every region
  have hsep : ¬ IsPreconnected (cores hG)ᶜ := fun h => by
    have h2 := hS.card_le_of_isConnected_compl (a := fun i => range (core (hG i)))
      (fun i => ⟨core (hG i), (isSmoothEmbedding_core (hG i)).isEmbedding, rfl⟩)
      (disjoint_core hG hd) ⟨⟨_, notMem_cores hG hd (i := 0) (p := (0, 1 / 2))
        (by norm_num [abs_of_pos]) (by norm_num)⟩, h⟩
    omega
  have hwall : ∀ z ∉ cores hG,
      region hG z (G 0 (0, 1 / 2)) ≠ region hG z (G 0 (0, -(1 / 2))) ∧
        region hG z (G 1 (0, 1 / 2)) ≠ region hG z (G 1 (0, -(1 / 2))) := fun z hz => by
    have h0 := hrel z u₀
    have h1 := hrel z u₁
    rw [hu₀, mul_one] at h0
    rw [hu₁, mul_one] at h1
    have key : ¬(region hG z (G 0 (0, 1 / 2)) = region hG z (G 0 (0, -(1 / 2))) ∧
        region hG z (G 1 (0, 1 / 2)) = region hG z (G 1 (0, -(1 / 2)))) := fun h =>
      hsep (isPreconnected_compl_cores hG hpos hd hz (Fin.forall_fin_two.2 h))
    refine ⟨fun h => key ⟨h, ?_⟩, fun h => key ⟨?_, h⟩⟩
    · rwa [h, sub_self, zero_mul, zero_add, sub_eq_zero] at h1
    · rwa [h, sub_self, zero_mul, add_zero, sub_eq_zero] at h0
  have h01 := region_eq_zero_or hG
  simp only [← region_eq_one]
  constructor
  · intro h z hz
    have h0 := hrel z u₀
    rw [← h u₀, hu₀] at h0
    obtain ⟨w₀, w₁⟩ := hwall z hz
    have a := h01 z (G 0 (0, 1 / 2))
    have b := h01 z (G 0 (0, -(1 / 2)))
    have c := h01 z (G 1 (0, 1 / 2))
    have d := h01 z (G 1 (0, -(1 / 2)))
    omega
  · intro h u
    have hz := notMem_cores hG hd (i := 0) (p := (0, 1 / 2)) (by norm_num [abs_of_pos])
      (by norm_num)
    generalize G 0 (0, 1 / 2) = z at hz
    have h0 := hrel z u
    obtain ⟨w₀, w₁⟩ := hwall z hz
    have h1 := h z hz
    have a := h01 z (G 0 (0, 1 / 2))
    have b := h01 z (G 0 (0, -(1 / 2)))
    have c := h01 z (G 1 (0, 1 / 2))
    have d := h01 z (G 1 (0, -(1 / 2)))
    have key : (region hG z (G 0 (0, 1 / 2)) - region hG z (G 0 (0, -(1 / 2))) = 1 ∧
        region hG z (G 1 (0, 1 / 2)) - region hG z (G 1 (0, -(1 / 2))) = -1) ∨
        (region hG z (G 0 (0, 1 / 2)) - region hG z (G 0 (0, -(1 / 2))) = -1 ∧
        region hG z (G 1 (0, 1 / 2)) - region hG z (G 1 (0, -(1 / 2))) = 1) := by omega
    rcases key with ⟨k, l⟩ | ⟨k, l⟩ <;> rw [k, l] at h0 <;> linarith

end Sutured.TraceClass
