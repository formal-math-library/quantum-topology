/-
Sides of locally flat surfaces in 3-manifolds.
-/
import Canon.TopManifold.Submanifold
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.PartitionOfUnity

/-!
# Sides of locally flat surfaces

Near a point of a locally flat surface `S` of a 3-manifold the last coordinate of a flat chart
tells two sides apart, and two charts either agree or are opposite on them. Functions that agree
along the surface are glued by a partition of unity and give two disjoint open sides. The charts
with a choice of sign form a double covering of the surface, so a simply connected locally flat
surface has such sides.

## Main results

* `TopManifold.exists_sides_of_coherent`: functions that agree in sign near the surface give two
  open sides.
* `TopManifold.exists_sides_of_simplyConnected`: a simply connected locally flat surface has two
  open sides.
-/

noncomputable section

open Set Filter Topology Metric

namespace TopManifold

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- Two functions have the same sign off `S` near the point `y`. -/
def SameSideAt (S : Set M) (f g : M → ℝ) (y : M) : Prop :=
  ∀ᶠ p in 𝓝 y, p ∈ S ∨ 0 < f p * g p

/-- Having the same sign is transitive. -/
theorem SameSideAt.trans {f g h : M → ℝ} {y : M} (h₁ : SameSideAt S f g y)
    (h₂ : SameSideAt S g h y) : SameSideAt S f h y := by
  filter_upwards [h₁, h₂] with p hp hq
  rcases hp with hp | hp
  · exact Or.inl hp
  rcases hq with hq | hq
  · exact Or.inl hq
  · refine Or.inr ?_
    nlinarith [mul_pos hp hq, sq_nonneg (g p)]

/-- Having the same sign is symmetric. -/
theorem SameSideAt.symm {f g : M → ℝ} {y : M} (h : SameSideAt S f g y) : SameSideAt S g f y :=
  h.mono fun p hp => hp.imp id fun hp => mul_comm (f p) (g p) ▸ hp

/-- Having the same sign is unchanged by negating both functions. -/
theorem SameSideAt.neg {f g : M → ℝ} {y : M} (h : SameSideAt S f g y) :
    SameSideAt S (-f) (-g) y := by
  simpa [SameSideAt] using h

/-- A chart is flat for `S` when it carries `S` onto the plane `y₂ = 0`. -/
def IsFlatChart (S : Set M) (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ p ∈ Φ.source, p ∈ S ↔ Φ p 2 = 0

/-- A point with a flat chart has a chart that carries the surface onto the plane `y₂ = 0`. -/
theorem HasFlatChartAt.exists_isFlatChart {x : M} (h : HasFlatChartAt 3 2 S x) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Φ.source ∧ IsFlatChart S Φ := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  refine ⟨Φ, hx, fun p hp => ⟨fun hS => ?_, fun h2 => ?_⟩⟩
  · exact ((hΦ.subset ⟨p, ⟨hp, hS⟩, rfl⟩).2) 2 le_rfl
  · have hmem : Φ p ∈ Φ.target ∩ coordPlane 3 2 := ⟨Φ.map_source hp, fun i hi => by
      obtain rfl : i = 2 := Fin.ext (by have := i.2; simp only [Fin.val_two]; omega)
      exact h2⟩
    obtain ⟨q, ⟨hq, hqS⟩, hqp⟩ := hΦ.symm.subset hmem
    exact Φ.injOn hq hp hqp ▸ hqS

namespace IsFlatChart

variable {Φ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {y : M}

/-- The half of a ball about a chart image with last coordinate of sign `ε`. -/
theorem exists_halfBall (hy : y ∈ Φ.source) {O : Set M} (hO : O ∈ 𝓝 y) :
    ∃ r > 0, ball (Φ y) r ⊆ Φ.target ∧ Φ.symm '' ball (Φ y) r ⊆ O ∧
      Φ.symm '' ball (Φ y) r ∈ 𝓝 y := by
  have h₁ : Φ.target ∩ Φ.symm ⁻¹' O ∈ 𝓝 (Φ y) :=
    inter_mem (Φ.open_target.mem_nhds (Φ.map_source hy))
      ((Φ.continuousAt_symm (Φ.map_source hy)).preimage_mem_nhds (by rwa [Φ.left_inv hy]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h₁
  refine ⟨r, hr, hball.trans inter_subset_left, image_subset_iff.2 (hball.trans inter_subset_right),
    ?_⟩
  refine ((Φ.symm.isOpen_image_of_subset_source isOpen_ball ?_).mem_nhds
    ⟨Φ y, mem_ball_self hr, Φ.left_inv hy⟩)
  exact hball.trans inter_subset_left

/-- Every neighbourhood of a point of the surface has points on both sides of a flat chart. -/
theorem frequently_pos_and_neg (hΦ : IsFlatChart S Φ) (hy : y ∈ Φ.source) (hyS : y ∈ S) :
    (∃ᶠ p in 𝓝 y, p ∉ S ∧ 0 < Φ p 2) ∧ ∃ᶠ p in 𝓝 y, p ∉ S ∧ Φ p 2 < 0 := by
  have key : ∀ ε : ℝ, ε ≠ 0 → ∃ᶠ p in 𝓝 y, p ∉ S ∧ 0 < ε * Φ p 2 := fun ε hε => by
    refine frequently_iff.2 fun {U} hU => ?_
    obtain ⟨r, hr, hrt, hrU, -⟩ := exists_halfBall hy hU
    let v : (EuclideanSpace ℝ (Fin 3)) := Φ y + EuclideanSpace.single 2 (r / 2 * (ε / |ε|))
    have hv : v ∈ ball (Φ y) r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs,
        abs_mul, abs_div ε, abs_abs, div_self (abs_ne_zero.2 hε), mul_one,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hp : Φ.symm v ∈ Φ.source := Φ.map_target (hrt hv)
    have hval : Φ (Φ.symm v) 2 = r / 2 * (ε / |ε|) := by
      rw [Φ.right_inv (hrt hv)]
      simp [v, (hΦ y hy).1 hyS]
    refine ⟨_, hrU ⟨v, hv, rfl⟩, fun hS => ?_, ?_⟩
    · rw [(hΦ _ hp).1 hS] at hval
      exact (mul_ne_zero (half_pos hr).ne' (div_ne_zero hε (abs_ne_zero.2 hε))) hval.symm
    · rw [hval, show ε * (r / 2 * (ε / |ε|)) = r / 2 * (ε * ε / |ε|) by ring]
      exact mul_pos (half_pos hr) (div_pos (mul_self_pos.2 hε) (abs_pos.2 hε))
  exact ⟨(key 1 one_ne_zero).mono fun p hp => ⟨hp.1, by simpa using hp.2⟩,
    (key (-1) (by norm_num)).mono fun p hp => ⟨hp.1, by simpa using hp.2⟩⟩

/-- A chart has the same sign as itself at the points of its domain. -/
theorem sameSideAt_self (hΦ : IsFlatChart S Φ) (hy : y ∈ Φ.source) :
    SameSideAt S (fun p => Φ p 2) (fun p => Φ p 2) y := by
  filter_upwards [Φ.open_source.mem_nhds hy] with p hp
  by_cases hS : p ∈ S
  · exact Or.inl hS
  · exact Or.inr (mul_self_pos.2 fun h => hS ((hΦ p hp).2 h))

/-- A continuous function without zeros on a convex set of a chart target has constant sign
there. -/
theorem sign_const_of_convex {H : Set (EuclideanSpace ℝ (Fin 3))} (hH : Convex ℝ H) 
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContinuousOn g H) (h0 : ∀ v ∈ H, g v ≠ 0) :
    (∀ v ∈ H, 0 < g v) ∨ ∀ v ∈ H, g v < 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hc
  obtain ⟨v, hv, hv0⟩ := hH.isPreconnected.intermediate_value ha hb hg ⟨ha', hb'⟩
  exact h0 v hv hv0

/-- Two flat charts either agree or are opposite at a common point of the surface. -/
theorem sameSideAt_or (hΦ : IsFlatChart S Φ) (hΨ : IsFlatChart S Ψ) (hy : y ∈ Φ.source)
    (hy' : y ∈ Ψ.source) (hyS : y ∈ S) :
    SameSideAt S (fun p => Φ p 2) (fun p => Ψ p 2) y ∨
      SameSideAt S (fun p => Φ p 2) (-fun p => Ψ p 2) y := by
  obtain ⟨r, hr, hrt, hrΨ, hnhds⟩ := exists_halfBall (Φ := Φ) hy (Ψ.open_source.mem_nhds hy')
  let g : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun v => Ψ (Φ.symm v) 2
  have hg : ContinuousOn g (ball (Φ y) r) := by
    have h₁ : ContinuousOn (fun v => Ψ (Φ.symm v)) (ball (Φ y) r) :=
      Ψ.continuousOn.comp (Φ.continuousOn_symm.mono hrt) fun v hv => hrΨ ⟨v, hv, rfl⟩
    exact (PiLp.continuous_apply 2 _ 2).comp_continuousOn h₁
  have hl : IsLinearMap ℝ fun v : EuclideanSpace ℝ (Fin 3) => v 2 :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hcases : ∀ H ⊆ ball (Φ y) r, Convex ℝ H → (∀ v ∈ H, v 2 ≠ 0) →
      (∀ v ∈ H, 0 < g v) ∨ ∀ v ∈ H, g v < 0 := fun H hH hc hne =>
    sign_const_of_convex hc (hg.mono hH) fun v hv hv0 => hne v hv <| by
      have hS := (hΨ _ (hrΨ ⟨v, hH hv, rfl⟩)).2 hv0
      have := (hΦ _ (Φ.map_target (hrt (hH hv)))).1 hS
      rwa [Φ.right_inv (hrt (hH hv))] at this
  have hpos := hcases (ball (Φ y) r ∩ {v | 0 < v 2}) inter_subset_left
    ((convex_ball _ _).inter (convex_halfSpace_gt hl 0)) fun v hv => (hv.2).ne'
  have hneg := hcases (ball (Φ y) r ∩ {v | v 2 < 0}) inter_subset_left
    ((convex_ball _ _).inter (convex_halfSpace_lt hl 0)) fun v hv => (hv.2).ne
  have hev : ∀ᶠ p in 𝓝 y, p ∈ S ∨ ∃ v ∈ ball (Φ y) r, v 2 ≠ 0 ∧ Φ p 2 = v 2 ∧ Ψ p 2 = g v := by
    filter_upwards [hnhds] with p hp
    obtain ⟨v, hv, rfl⟩ := hp
    by_cases hS : Φ.symm v ∈ S
    · exact Or.inl hS
    · refine Or.inr ⟨v, hv, fun h => hS ?_, by rw [Φ.right_inv (hrt hv)], rfl⟩
      refine (hΦ _ (Φ.map_target (hrt hv))).2 ?_
      rw [Φ.right_inv (hrt hv)]
      exact h
  obtain ⟨hP, hN⟩ := hΨ.frequently_pos_and_neg hy' hyS
  rcases hpos with hpos | hpos <;> rcases hneg with hneg | hneg
  · obtain ⟨p, ⟨hpS, hp⟩, he⟩ := (hN.and_eventually hev).exists
    obtain ⟨v, hv, hv0, -, hval⟩ := he.resolve_left hpS
    rcases lt_or_gt_of_ne hv0 with h | h
    · have := hneg v ⟨hv, h⟩; linarith
    · have := hpos v ⟨hv, h⟩; linarith
  · refine Or.inl (hev.mono fun p hp => hp.imp id fun ⟨v, hv, hv0, h₁, h₂⟩ => ?_)
    show 0 < Φ p 2 * Ψ p 2
    rw [h₁, h₂]
    rcases lt_or_gt_of_ne hv0 with h | h
    · exact mul_pos_of_neg_of_neg h (hneg v ⟨hv, h⟩)
    · exact mul_pos h (hpos v ⟨hv, h⟩)
  · refine Or.inr (hev.mono fun p hp => hp.imp id fun ⟨v, hv, hv0, h₁, h₂⟩ => ?_)
    show 0 < Φ p 2 * -Ψ p 2
    rw [h₁, h₂]
    rcases lt_or_gt_of_ne hv0 with h | h
    · have := hneg v ⟨hv, h⟩; nlinarith
    · have := hpos v ⟨hv, h⟩; nlinarith
  · obtain ⟨p, ⟨hpS, hp⟩, he⟩ := (hP.and_eventually hev).exists
    obtain ⟨v, hv, hv0, -, hval⟩ := he.resolve_left hpS
    rcases lt_or_gt_of_ne hv0 with h | h
    · have := hneg v ⟨hv, h⟩; linarith
    · have := hpos v ⟨hv, h⟩; linarith

/-- Two flat charts do not both agree and disagree at a point of the surface. -/
theorem not_sameSideAt_both (hΦ : IsFlatChart S Φ) (hy : y ∈ Φ.source) (hyS : y ∈ S)
    {g : M → ℝ} (h : SameSideAt S (fun p => Φ p 2) g y) :
    ¬ SameSideAt S (fun p => Φ p 2) (-g) y := fun h' => by
  obtain ⟨p, ⟨hpS, -⟩, hp⟩ :=
    ((hΦ.frequently_pos_and_neg hy hyS).1.and_eventually (h.and h')).exists
  have h₁ := hp.1.resolve_left hpS
  have h₂ := hp.2.resolve_left hpS
  simp only [Pi.neg_apply, mul_neg] at h₂
  linarith

end IsFlatChart

/-- Functions on open sets covering the surface that agree in sign near it, each with points of
both signs near the surface, give two open sides of the surface. -/
theorem exists_sides_of_coherent {ι : Type*} [NormalSpace M] [ParacompactSpace M]
    (hS : IsClosed S) (U : ι → Set M) (f : ι → M → ℝ) (hU : ∀ i, IsOpen (U i))
    (hSU : S ⊆ ⋃ i, U i) (hf : ∀ i, ContinuousOn (f i) (U i))
    (hcoh : ∀ i j, ∀ y ∈ S, y ∈ U i → y ∈ U j → SameSideAt S (f i) (f j) y)
    (hboth : ∀ i, ∀ y ∈ S, y ∈ U i →
      (∃ᶠ p in 𝓝 y, p ∉ S ∧ 0 < f i p) ∧ ∃ᶠ p in 𝓝 y, p ∉ S ∧ f i p < 0) :
    ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      IsOpen (A ∪ S ∪ B) ∧ S ⊆ closure A ∧ S ⊆ closure B := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hS U hU hSU
  set g : M → ℝ := fun p => ∑ᶠ i, ρ i p • f i p with hgdef
  have hg : Continuous g := ρ.continuous_finsum_smul fun i p hp =>
    ((hf i).continuousAt ((hU i).mem_nhds (hρ i hp)))
  have key : ∀ y ∈ S, ∃ i, y ∈ U i ∧ SameSideAt S g (f i) y := fun y hy => by
    obtain ⟨i₀, hi₀⟩ := ρ.exists_pos hy
    have hyU : y ∈ U i₀ := hρ i₀ (subset_tsupport _ (Function.mem_support.2 hi₀.ne'))
    refine ⟨i₀, hyU, ?_⟩
    have hpos : ∀ᶠ p in 𝓝 y, 0 < ρ i₀ p :=
      ((ρ i₀).continuous.continuousAt).eventually_mem (isOpen_Ioi.mem_nhds hi₀)
    have hsame : ∀ᶠ p in 𝓝 y, ∀ i ∈ ρ.fintsupport y, p ∈ S ∨ 0 < f i p * f i₀ p :=
      (Finset.eventually_all _).2 fun i hi =>
        hcoh i i₀ y hy (hρ i ((ρ.mem_fintsupport_iff y i).1 hi)) hyU
    filter_upwards [hpos, hsame, ρ.eventually_fintsupport_subset y] with p hp hps hsub
    by_cases hpS : p ∈ S
    · exact Or.inl hpS
    refine Or.inr ?_
    have hsupp : (Function.support fun i => ρ i p • f i p) ⊆ ↑(ρ.fintsupport y) := fun i hi =>
      hsub ((ρ.mem_fintsupport_iff p i).2 (subset_tsupport _
        (Function.mem_support.2 fun h => hi (by simp [h]))))
    rw [hgdef]
    simp only
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_mul]
    refine Finset.sum_pos' (fun i hi => ?_) ⟨i₀, hsub ((ρ.mem_fintsupport_iff p i₀).2
      (subset_tsupport _ (Function.mem_support.2 hp.ne'))), ?_⟩
    · rw [smul_eq_mul, mul_assoc]
      exact mul_nonneg (ρ.nonneg i p) ((hps i hi).resolve_left hpS).le
    · rw [smul_eq_mul, mul_assoc]
      refine mul_pos hp ((hps i₀ ?_).resolve_left hpS)
      exact (ρ.mem_fintsupport_iff y i₀).2 (subset_tsupport _ (Function.mem_support.2 hi₀.ne'))
  refine ⟨{p | 0 < g p} \ S, {p | g p < 0} \ S, (isOpen_lt continuous_const hg).sdiff hS,
    (isOpen_lt hg continuous_const).sdiff hS, ?_, disjoint_sdiff_left, disjoint_sdiff_left, ?_,
    ?_, ?_⟩
  · exact disjoint_left.2 fun p hp hq => lt_asymm (show 0 < g p from hp.1) (show g p < 0 from hq.1)
  · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    rcases hy with (hy | hy) | hy
    · exact mem_of_superset (((isOpen_lt continuous_const hg).sdiff hS).mem_nhds hy)
        fun p hp => Or.inl (Or.inl hp)
    · obtain ⟨i, -, hi⟩ := key y hy
      refine mem_of_superset hi fun p hp => ?_
      by_cases hpS : p ∈ S
      · exact Or.inl (Or.inr hpS)
      rcases lt_trichotomy (g p) 0 with h | h | h
      · exact Or.inr ⟨h, hpS⟩
      · have := hp.resolve_left hpS
        simp [h] at this
      · exact Or.inl (Or.inl ⟨h, hpS⟩)
    · exact mem_of_superset (((isOpen_lt hg continuous_const).sdiff hS).mem_nhds hy)
        fun p hp => Or.inr hp
  · intro y hy
    obtain ⟨i, hyi, hi⟩ := key y hy
    refine mem_closure_iff_frequently.2 (((hboth i y hy hyi).1.and_eventually hi).mono ?_)
    rintro p ⟨⟨hpS, hp⟩, h⟩
    exact ⟨pos_of_mul_pos_left (h.resolve_left hpS) hp.le, hpS⟩
  · intro y hy
    obtain ⟨i, hyi, hi⟩ := key y hy
    refine mem_closure_iff_frequently.2 (((hboth i y hy hyi).2.and_eventually hi).mono ?_)
    rintro p ⟨⟨hpS, hp⟩, h⟩
    exact ⟨neg_of_mul_pos_left (h.resolve_left hpS) hp.le, hpS⟩

/-- The double covering of a locally flat surface by the two sides of its flat charts. -/
def sideCore (Φ : S → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hx : ∀ x : S, (x : M) ∈ (Φ x).source)
    (hΦ : ∀ x, IsFlatChart S (Φ x)) : FiberBundleCore S S Bool := by
  classical
  exact
  { baseSet := fun x => Subtype.val ⁻¹' (Φ x).source
    isOpen_baseSet := fun x => (Φ x).open_source.preimage continuous_subtype_val
    indexAt := id
    mem_baseSet_at := hx
    coordChange := fun i j y v =>
      if SameSideAt S (fun p => Φ i p 2) (fun p => Φ j p 2) (y : M) then v else !v
    coordChange_self := fun i y hy v => if_pos ((hΦ i).sameSideAt_self hy)
    continuousOn_coordChange := fun i j => by
      rintro ⟨y, v⟩ ⟨⟨hi, hj⟩, -⟩
      refine ContinuousAt.continuousWithinAt ?_
      rcases (hΦ i).sameSideAt_or (hΦ j) hi hj y.2 with h | h
      · refine (continuous_snd.continuousAt (x := (y, v))).congr ?_
        filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt
          (eventually_eventually_nhds.2 h)] with p hp
        exact (if_pos hp).symm
      · refine ((continuous_of_discreteTopology (f := Bool.not)).comp
          continuous_snd).continuousAt.congr ?_
        filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt
          (eventually_eventually_nhds.2 h), continuous_fst.continuousAt
          (((Φ i).open_source.preimage continuous_subtype_val).mem_nhds hi)] with p hp hpi
        exact (if_neg fun h' => (hΦ i).not_sameSideAt_both hpi p.1.2 h' hp).symm
    coordChange_comp := fun i j k y ⟨⟨hi, hj⟩, hk⟩ v => by
      rcases (hΦ i).sameSideAt_or (hΦ j) hi hj y.2 with h₁ | h₁ <;>
        rcases (hΦ j).sameSideAt_or (hΦ k) hj hk y.2 with h₂ | h₂
      · rw [if_pos h₁, if_pos h₂, if_pos (h₁.trans h₂)]
      · rw [if_pos h₁, if_neg fun h => (hΦ j).not_sameSideAt_both hj y.2 h h₂,
          if_neg fun h => (hΦ i).not_sameSideAt_both hi y.2 h (h₁.trans h₂)]
      · rw [if_neg fun h => (hΦ i).not_sameSideAt_both hi y.2 h h₁, if_pos h₂,
          if_neg fun h => (hΦ i).not_sameSideAt_both hi y.2 h (h₁.trans h₂.neg)]
      · rw [if_neg fun h => (hΦ i).not_sameSideAt_both hi y.2 h h₁,
          if_neg fun h => (hΦ j).not_sameSideAt_both hj y.2 h h₂, Bool.not_not, if_pos]
        simpa using h₁.trans h₂.neg }

/-- A simply connected locally flat surface in a 3-manifold has two open sides. -/
theorem exists_sides_of_simplyConnected [NormalSpace M] [ParacompactSpace M]
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] (hS : IsClosed S)
    (h : ∀ x ∈ S, HasFlatChartAt 3 2 S x) :
    ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      IsOpen (A ∪ S ∪ B) ∧ S ⊆ closure A ∧ S ⊆ closure B := by
  classical
  choose Φ hx hΦ using fun x : S => (h x x.2).exists_isFlatChart
  let Z := sideCore Φ hx hΦ
  have cov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  obtain ⟨a₀⟩ : Nonempty S := inferInstance
  obtain ⟨s, ⟨-, hs⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts (ContinuousMap.id S) a₀ ⟨a₀, true⟩ rfl
  have hproj : ∀ y, (s y).proj = y := fun y => congrFun hs y
  let σ : S → S → Bool := fun x y => (Z.localTriv x (s y)).2
  have hσ : ∀ x, ∀ y ∈ Z.baseSet x, σ x y = Z.coordChange y x y (s y).2 := fun x y _ => by
    show Z.coordChange (Z.indexAt (s y).proj) x (s y).proj (s y).2 = _
    rw [hproj y]
    rfl
  have hloc : ∀ x : S, ∃ V : Set M, IsOpen V ∧ (x : M) ∈ V ∧ V ⊆ (Φ x).source ∧
      ∀ y : S, (y : M) ∈ V → σ x y = σ x x := fun x => by
    have hc : ContinuousAt (σ x) x := by
      have h₁ : s x ∈ (Z.localTriv x).source := by
        rw [Bundle.Trivialization.mem_source]
        show (s x).proj ∈ _
        rw [hproj x]
        exact hx x
      exact continuous_snd.continuousAt.comp
        (((Z.localTriv x).continuousOn.continuousAt
          ((Z.localTriv x).open_source.mem_nhds h₁)).comp s.continuous.continuousAt)
    obtain ⟨V, hV, hVsub⟩ :=
      (mem_nhds_induced _ _ _).1 (hc (isOpen_discrete {σ x x} |>.mem_nhds rfl))
    refine ⟨interior V ∩ (Φ x).source, isOpen_interior.inter (Φ x).open_source,
      ⟨mem_interior_iff_mem_nhds.2 hV, hx x⟩, inter_subset_right, fun y hy => ?_⟩
    exact hVsub (interior_subset (s := V) hy.1)
  choose V hV hxV hVs hVσ using hloc
  refine exists_sides_of_coherent hS V (fun x p => (if σ x x then 1 else -1) * Φ x p 2) hV
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hxV _⟩) (fun x => ?_) (fun x z y hy hyx hyz => ?_)
    fun x y hy hyx => ?_
  · exact continuousOn_const.mul (((PiLp.continuous_apply 2 _ 2).comp_continuousOn
      (Φ x).continuousOn).mono (hVs x))
  · have hbx : (⟨y, hy⟩ : S) ∈ Z.baseSet x := hVs x hyx
    have hbz : (⟨y, hy⟩ : S) ∈ Z.baseSet z := hVs z hyz
    have hrel : σ z ⟨y, hy⟩ = Z.coordChange x z ⟨y, hy⟩ (σ x ⟨y, hy⟩) := by
      rw [hσ z _ hbz, hσ x _ hbx]
      exact (Z.coordChange_comp _ x z _ ⟨⟨Z.mem_baseSet_at _, hbx⟩, hbz⟩ _).symm
    rw [hVσ x ⟨y, hy⟩ hyx, hVσ z ⟨y, hy⟩ hyz] at hrel
    have hrel' : σ z z = if SameSideAt S (fun p => Φ x p 2) (fun p => Φ z p 2) y
        then σ x x else !σ x x := hrel
    rcases (hΦ x).sameSideAt_or (hΦ z) (hVs x hyx) (hVs z hyz) hy with h₁ | h₁
    · rw [if_pos h₁] at hrel'
      rw [hrel']
      refine h₁.mono fun p hp => hp.imp id fun hp => ?_
      cases σ x x <;> simpa [mul_comm, mul_left_comm] using hp
    · rw [if_neg fun h' => (hΦ x).not_sameSideAt_both (hVs x hyx) hy h' h₁] at hrel'
      rw [hrel']
      refine h₁.mono fun p hp => hp.imp id fun hp => ?_
      cases σ x x <;> simpa [mul_comm, mul_left_comm] using hp
  · obtain ⟨hP, hN⟩ := (hΦ x).frequently_pos_and_neg (hVs x hyx) hy
    cases σ x x
    · exact ⟨hN.mono fun p hp => ⟨hp.1, by simpa using hp.2⟩,
        hP.mono fun p hp => ⟨hp.1, by simpa using hp.2⟩⟩
    · exact ⟨hP.mono fun p hp => ⟨hp.1, by simpa using hp.2⟩,
        hN.mono fun p hp => ⟨hp.1, by simpa using hp.2⟩⟩

end TopManifold
