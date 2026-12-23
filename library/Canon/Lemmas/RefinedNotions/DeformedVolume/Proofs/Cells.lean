/-
Small cells on a space that develops to hyperbolic space.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.CellWeights
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Degree

/-!
# Cells of a developed space

Let `D` map a metric space `E`, on which a group acts, to hyperbolic space, so that it carries the
ball about `p` of a radius `δ p` isometrically onto a ball.  The part where `δ` is at least `r` is
cut into small cells that the group permutes, finitely many up to the group.  So a simplex is
smeared over `E`: the weights of the tuples of nearby cells make a cycle modulo the part where `δ`
is small.

## Main definitions

* `RefinedNotions.IsDevelopedSpace`: the space with its map.
* `RefinedNotions.IsCellCover`: the cells, named by points.
* `RefinedNotions.IsNearTuple`: tuples of cells at small distance.

## Main results

* `RefinedNotions.IsDevelopedSpace.exists_isCellCover`.
* `RefinedNotions.IsCellCover.finite_tuples`.
* `RefinedNotions.IsCellCover.sum_cellWeight_mul_boundary`: **the smeared simplex is a cycle**.
* `RefinedNotions.IsCellCover.sum_cellWeight_mul`: its mass.
-/

noncomputable section

open MeasureTheory Measure Set Metric Topology
open scoped MatrixGroups

namespace RefinedNotions

open Canon Canon.UpperHalfSpace3 Manifold3.GromovThurston

attribute [local instance] borelSpecialLinear

variable {Γ E : Type*} [Group Γ] [MetricSpace E] [MulAction Γ E]

/-- `D` carries the ball of radius `δ p` about each point `p` isometrically onto a ball, commutes
with a group that acts freely and properly, and the part where `δ` is bounded below is compact up to
the group. -/
structure IsDevelopedSpace (Γ : Type*) {E : Type*} [Group Γ] [MetricSpace E] [MulAction Γ E]
    (D : E → UpperHalfSpace3) (δ : E → ℝ) : Prop where
  countable : Countable Γ
  dist_smul : ∀ (γ : Γ) (p q : E), dist (γ • p) (γ • q) = dist p q
  eq_one_of_smul_eq : ∀ (γ : Γ) (p : E), γ • p = p → γ = 1
  finite_smul : ∀ K : Set E, IsCompact K → {γ : Γ | ∃ p ∈ K, γ • p ∈ K}.Finite
  exists_isCompact : ∀ r > 0, ∃ K : Set E, IsCompact K ∧ ∀ p, r ≤ δ p → ∃ γ : Γ, γ • p ∈ K
  pos : ∀ p, 0 < δ p
  smul_eq : ∀ (γ : Γ) (p : E), δ (γ • p) = δ p
  le_add_dist : ∀ p q, δ p ≤ δ q + dist p q
  dist_map : ∀ p, ∀ a ∈ ball p (δ p), ∀ b ∈ ball p (δ p), dist (D a) (D b) = dist a b
  image_ball : ∀ p, D '' ball p (δ p) = ball (D p) (δ p)
  exists_holonomy : ∀ γ : Γ, ∃ a : SL(2, ℂ), ∀ p, D (γ • p) = a • D p

namespace IsDevelopedSpace

variable {D : E → UpperHalfSpace3} {δ : E → ℝ} (h : IsDevelopedSpace Γ D δ)
include h

/-- The map is an open embedding of each of the balls. -/
theorem isOpenEmbedding (p : E) : IsOpenEmbedding fun a : ball p (δ p) => D a := by
  have hiso : Isometry fun a : ball p (δ p) => D a :=
    Isometry.of_dist_eq fun a b => h.dist_map p a a.2 b b.2
  refine ⟨hiso.isEmbedding, ?_⟩
  rw [← image_eq_range, h.image_ball]
  exact isOpen_ball

/-- Closed balls inside the isometric ones are compact. -/
theorem isCompact_closedBall {p : E} {ρ : ℝ} (hρ : ρ < δ p) : IsCompact (closedBall p ρ) := by
  have hsub : closedBall (D p) ρ ⊆ range fun a : ball p (δ p) => D a := by
    rw [← image_eq_range, h.image_ball]
    exact closedBall_subset_ball hρ
  have hc := ((h.isOpenEmbedding p).isInducing.isCompact_preimage_iff hsub).2
    (ProperSpace.isCompact_closedBall (D p) ρ)
  refine (hc.image continuous_subtype_val).of_isClosed_subset isClosed_closedBall fun a ha => ?_
  have ha' : a ∈ ball p (δ p) := closedBall_subset_ball hρ ha
  refine ⟨⟨a, ha'⟩, ?_, rfl⟩
  rw [mem_preimage, mem_closedBall, h.dist_map p a ha' p (mem_ball_self (h.pos p))]
  exact ha

/-- Every point has a small ball that meets none of its translates. -/
theorem exists_ball_disjoint (e : E) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ε ≤ η ∧ ∀ (γ : Γ), ∀ p ∈ ball e ε, γ • p ∈ ball e ε → γ = 1 := by
  have hδ := h.pos e
  have hfin := h.finite_smul _ (h.isCompact_closedBall (p := e) (half_lt_self hδ))
  obtain ⟨ε, hε, hmin⟩ : ∃ ε > 0, ∀ γ ∈ hfin.toFinset, γ ≠ 1 → ε ≤ dist (γ • e) e := by
    have hpos : ∀ γ : Γ, γ ≠ 1 → 0 < dist (γ • e) e := fun γ hγ =>
      dist_pos.2 fun h' => hγ (h.eq_one_of_smul_eq γ e h')
    classical
    rcases (hfin.toFinset.filter fun γ => γ ≠ 1).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun γ hγ hγ1 =>
        absurd (Finset.mem_filter.2 ⟨hγ, hγ1⟩) (by rw [h0]; exact Finset.notMem_empty γ)⟩
    · obtain ⟨γ₀, hγ₀, hle⟩ := Finset.exists_min_image _ (fun γ : Γ => dist (γ • e) e) hne
      exact ⟨_, hpos γ₀ (Finset.mem_filter.1 hγ₀).2, fun γ hγ hγ1 =>
        hle γ (Finset.mem_filter.2 ⟨hγ, hγ1⟩)⟩
  refine ⟨min η (min (δ e / 2) (ε / 2)), lt_min hη (lt_min (half_pos hδ) (half_pos hε)),
    min_le_left _ _, fun γ p hp hγp => by_contra fun hγ => ?_⟩
  have h1 : dist p e < min (δ e / 2) (ε / 2) := (mem_ball.1 hp).trans_le (min_le_right _ _)
  have h2 : dist (γ • p) e < min (δ e / 2) (ε / 2) := (mem_ball.1 hγp).trans_le (min_le_right _ _)
  have h3 := hmin γ (hfin.mem_toFinset.2 ⟨p, mem_closedBall.2 (h1.le.trans (min_le_left _ _)),
    mem_closedBall.2 (h2.le.trans (min_le_left _ _))⟩) hγ
  have h4 := dist_triangle (γ • e) (γ • p) e
  rw [h.dist_smul, dist_comm e p] at h4
  linarith [h1.trans_le (min_le_right _ _), h2.trans_le (min_le_right _ _)]

/-- The radius is continuous. -/
theorem continuous_radius : Continuous δ := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun p q => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  constructor
  · linarith [h.le_add_dist p q]
  · linarith [h.le_add_dist q p, dist_comm p q]

end IsDevelopedSpace

/-- Disjoint cells of diameter less than `2 η` that cover the part where `δ` is at least `r`; the
cell named by a point lies about that point. -/
structure IsCellCover (Γ : Type*) {E : Type*} [Group Γ] [MetricSpace E] [MulAction Γ E] (δ : E → ℝ)
    (r η : ℝ) (cell : E → Set E) : Prop where
  smul_mem_iff : ∀ (γ : Γ) (e p : E), γ • p ∈ cell (γ • e) ↔ p ∈ cell e
  eq_of_mem : ∀ {p e e' : E}, p ∈ cell e → p ∈ cell e' → e = e'
  exists_mem : ∀ p, r ≤ δ p → ∃ e, p ∈ cell e
  dist_lt : ∀ {p e : E}, p ∈ cell e → dist p e < η
  le_of_nonempty : ∀ e, (cell e).Nonempty → r ≤ δ e
  measurableSet : ∀ e, MeasurableSet[borel E] (cell e)
  exists_finset : ∃ t : Finset E, ∀ e, (cell e).Nonempty → ∃ γ : Γ, γ • e ∈ t

/-- **Cells exist.** -/
theorem IsDevelopedSpace.exists_isCellCover {D : E → UpperHalfSpace3} {δ : E → ℝ}
    (h : IsDevelopedSpace Γ D δ) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ cell : E → Set E, IsCellCover Γ δ r η cell := by
  classical
  have := h.countable
  choose ε hε hεη hU using fun e => h.exists_ball_disjoint e hη
  obtain ⟨K, hK, hcover⟩ := h.exists_isCompact r hr
  obtain ⟨t, ht, htK⟩ := (hK.inter_right (isClosed_Ici.preimage
    h.continuous_radius : IsClosed (δ ⁻¹' Ici r))).elim_nhds_subcover (fun e => ball e (ε e))
      fun e _ => ball_mem_nhds e (hε e)
  let f : Fin t.card → E := fun i => t.equivFin.symm i
  have hfr : ∀ i, r ≤ δ (f i) := fun i => (ht _ (t.equivFin.symm i).2).2
  have hft : ∀ e ∈ t, ∃ i, f i = e := fun e he =>
    ⟨t.equivFin ⟨e, he⟩, by simp [f]⟩
  let U : Fin t.card → Γ → Set E := fun i γ => (γ⁻¹ • ·) ⁻¹' ball (f i) (ε (f i))
  have hUo : ∀ i γ, IsOpen (U i γ) := fun i γ => isOpen_ball.preimage
    (Isometry.of_dist_eq fun p q => h.dist_smul γ⁻¹ p q).continuous
  let cell : E → Set E := fun e => {p | ∃ i γ, e = γ • f i ∧ p ∈ U i γ ∧ ∀ j < i, ∀ γ', p ∉ U j γ'}
  have hUsmul : ∀ i γ (g : Γ) p, g • p ∈ U i (g * γ) ↔ p ∈ U i γ := fun i γ g p => by
    simp only [U, mem_preimage, mul_inv_rev, mul_smul, inv_smul_smul]
  refine ⟨cell, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ∀ (g : Γ) (e p : E), p ∈ cell e → g • p ∈ cell (g • e) := by
      rintro g _ p ⟨i, γ, rfl, hp, hmin⟩
      refine ⟨i, g * γ, (mul_smul _ _ _).symm, (hUsmul i γ g p).2 hp, fun j hj γ' hp' => ?_⟩
      refine hmin j hj (g⁻¹ * γ') ((hUsmul j _ g p).1 ?_)
      rwa [mul_inv_cancel_left]
    refine fun g e p => ⟨fun hp => ?_, key g e p⟩
    simpa using key g⁻¹ _ _ hp
  · rintro p _ _ ⟨i, γ, rfl, hp, hmin⟩ ⟨i', γ', rfl, hp', hmin'⟩
    obtain rfl : i = i' := le_antisymm (not_lt.1 fun hlt => hmin _ hlt _ hp')
      (not_lt.1 fun hlt => hmin' _ hlt _ hp)
    have h1 := hU (f i) (γ'⁻¹ * γ) (γ⁻¹ • p) hp (by rw [mul_smul, smul_inv_smul]; exact hp')
    rw [inv_mul_eq_one.1 h1]
  · intro p hp
    obtain ⟨γ, hγ⟩ := hcover p hp
    obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 (htK ⟨hγ, show r ≤ δ (γ • p) by rwa [h.smul_eq]⟩)
    obtain ⟨i, rfl⟩ := hft e he
    obtain ⟨i₀, ⟨γ₀, hγ₀⟩, hmin⟩ := wellFounded_lt.has_min {i : Fin t.card | ∃ γ, p ∈ U i γ}
      ⟨i, γ⁻¹, by simpa [U] using hpe⟩
    exact ⟨_, i₀, γ₀, rfl, hγ₀, fun j hj γ' hp' => hmin j ⟨γ', hp'⟩ hj⟩
  · rintro p _ ⟨i, γ, rfl, hp, -⟩
    have h1 := h.dist_smul γ (γ⁻¹ • p) (f i)
    rw [smul_inv_smul] at h1
    exact h1.trans_lt ((mem_ball.1 hp).trans_le (hεη _))
  · rintro _ ⟨p, i, γ, rfl, -, -⟩
    rw [h.smul_eq]
    exact hfr i
  · intro e
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    have he : cell e = ⋃ (i : Fin t.card) (γ : Γ) (_ : e = γ • f i),
        U i γ \ ⋃ (j : Fin t.card) (_ : j < i) (γ' : Γ), U j γ' := by
      ext p
      simp only [cell, mem_ofPred_eq, mem_iUnion, mem_sdiff, exists_prop, not_exists, not_and]
    rw [he]
    exact .iUnion fun i => .iUnion fun γ => .iUnion fun _ => (hUo i γ).measurableSet.diff
      (.iUnion fun j => .iUnion fun _ => .iUnion fun γ' => (hUo j γ').measurableSet)
  · refine ⟨t, ?_⟩
    rintro _ ⟨p, i, γ, rfl, -, -⟩
    exact ⟨γ⁻¹, by rw [inv_smul_smul]; exact (t.equivFin.symm i).2⟩

/-- Non-empty cells named by points at distance at most `R` from each other. -/
def IsNearTuple (cell : E → Set E) (R : ℝ) {k : ℕ} (κ : Fin k → E) : Prop :=
  (∀ j, (cell (κ j)).Nonempty) ∧ ∀ i j, dist (κ i) (κ j) ≤ R

namespace IsCellCover

variable {D : E → UpperHalfSpace3} {δ : E → ℝ} {r r₁ η d : ℝ} {cell : E → Set E}
  (hc : IsCellCover Γ δ r η cell) (h : IsDevelopedSpace Γ D δ)
include hc h

/-- The group permutes the near tuples. -/
theorem isNearTuple_smul {R : ℝ} {k : ℕ} (γ : Γ) (κ : Fin k → E) (hκ : IsNearTuple cell R κ) :
    IsNearTuple cell R (γ • κ) :=
  ⟨fun j => (hκ.1 j).elim fun p hp => ⟨γ • p, (hc.smul_mem_iff γ _ p).2 hp⟩, fun i j =>
    (h.dist_smul γ (κ i) (κ j)).trans_le (hκ.2 i j)⟩

/-- The cells name finitely many points of a compact set. -/
theorem finite_inter {K : Set E} (hK : IsCompact K) : {e ∈ K | (cell e).Nonempty}.Finite := by
  obtain ⟨t, ht⟩ := hc.exists_finset
  have hG := h.finite_smul _ (hK.union t.finite_toSet.isCompact)
  refine (hG.image2 (fun (γ : Γ) e => γ • e) t.finite_toSet).subset fun e he => ?_
  obtain ⟨γ, hγ⟩ := ht e he.2
  exact ⟨γ⁻¹, ⟨γ • e, Or.inr hγ, by rw [inv_smul_smul]; exact Or.inl he.1⟩, γ • e, hγ,
    inv_smul_smul γ e⟩

omit h in
/-- A fundamental set names finitely many cells. -/
theorem finite_fundamental {F : Set E} (hF : ∀ e, ∃! γ : Γ, γ • e ∈ F) :
    {e ∈ F | (cell e).Nonempty}.Finite := by
  obtain ⟨t, ht⟩ := hc.exists_finset
  choose! g hg using ht
  refine Set.Finite.of_finite_image (f := fun e => g e • e)
    (t.finite_toSet.subset (image_subset_iff.2 fun e he => hg e he.2)) fun e he e' he' hee' => ?_
  have hone : ∀ e ∈ F, ∀ γ : Γ, γ • e ∈ F → γ = 1 := fun e he γ hγ =>
    (hF e).unique hγ (by rwa [one_smul])
  have h1 : ((g e')⁻¹ * g e) • e = e' := by
    rw [mul_smul, inv_smul_eq_iff]
    exact hee'
  have h2 := hone e he.1 _ (by rw [h1]; exact he'.1)
  rw [← h1, h2, one_smul]

/-- Up to the group there are finitely many near tuples. -/
theorem finite_tuples {F : Set E} (hF : ∀ e, ∃! γ : Γ, γ • e ∈ F) {R : ℝ} (hR : R < r) (k : ℕ) :
    {κ : Fin (k + 1) → E | κ 0 ∈ F ∧ IsNearTuple cell R κ}.Finite := by
  refine ((hc.finite_fundamental hF).biUnion fun e he => Set.Finite.pi' fun _ : Fin (k + 1) =>
    hc.finite_inter h (h.isCompact_closedBall
      (hR.trans_le (hc.le_of_nonempty e he.2)))).subset fun κ hκ => ?_
  exact mem_biUnion (x := κ 0) ⟨hκ.1, hκ.2.1 0⟩ fun j => ⟨mem_closedBall.2 (hκ.2.2 j 0), hκ.2.1 j⟩

/-- The developed cells are cells of hyperbolic space. -/
theorem isCellFamily (hηr : η ≤ r) : IsCellFamily Γ fun e => D '' cell e where
  measurableSet e := by
    rcases (cell e).eq_empty_or_nonempty with h0 | hne
    · rw [h0, image_empty]
      exact MeasurableSet.empty
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    have hsub : cell e ⊆ ball e (δ e) := fun p hp =>
      mem_ball.2 ((hc.dist_lt hp).trans_le (hηr.trans (hc.le_of_nonempty e hne)))
    have himg : D '' cell e = (fun a : ball e (δ e) => D a) '' (Subtype.val ⁻¹' cell e) := by
      rw [← Function.comp_def, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    rw [himg]
    exact (h.isOpenEmbedding e).measurableEmbedding.measurableSet_image.2
      (measurable_subtype_coe (hc.measurableSet e))
  measure_ne_top e := by
    have := isFiniteMeasureOnCompacts_hyperbolicMeasure
    rcases (cell e).eq_empty_or_nonempty with h0 | hne
    · simp [h0]
    refine measure_ne_top_of_subset (image_subset_iff.2 fun p hp => ?_)
      (ProperSpace.isCompact_closedBall (D e) η).measure_lt_top.ne
    have hlt := (hc.dist_lt hp).trans_le (hηr.trans (hc.le_of_nonempty e hne))
    rw [mem_preimage, mem_closedBall, h.dist_map e p hlt e (mem_ball_self (h.pos e))]
    exact (hc.dist_lt hp).le
  exists_smul_mem_iff γ := by
    obtain ⟨a, ha⟩ := h.exists_holonomy γ
    refine ⟨a, fun e p => ⟨?_, ?_⟩⟩
    · rintro ⟨q, hq, hqp⟩
      refine ⟨γ⁻¹ • q, ?_, ?_⟩
      · rwa [← hc.smul_mem_iff γ, smul_inv_smul]
      · have h1 := ha (γ⁻¹ • q)
        rw [smul_inv_smul, hqp] at h1
        exact (smul_left_cancel a h1).symm
    · rintro ⟨q, hq, rfl⟩
      exact ⟨γ • q, (hc.smul_mem_iff γ e q).2 hq, ha q⟩

variable (h0 : 0 < r) (hr : r + d + 3 * η ≤ r₁) {e₀ : E} (he₀ : r₁ ≤ δ e₀)
include h0 hr he₀

/-- Near a point where `δ` is large each developed point lies in one cell. -/
theorem eq_of_mem_image {v v' : E} (hv : dist v e₀ ≤ d + 2 * η) (hv' : dist v' e₀ ≤ d + 2 * η)
    {q : UpperHalfSpace3} (hq : q ∈ D '' cell v) (hq' : q ∈ D '' cell v') : v = v' := by
  obtain ⟨e, he, rfl⟩ := hq
  obtain ⟨e', he', hee'⟩ := hq'
  have hb : ∀ {v e : E}, dist v e₀ ≤ d + 2 * η → e ∈ cell v → e ∈ ball e₀ (δ e₀) :=
    fun {v e} hv he => by
      rw [mem_ball]
      linarith [dist_triangle e v e₀, hc.dist_lt he]
  have h1 := h.dist_map e₀ e (hb hv he) e' (hb hv' he')
  rw [hee', dist_self] at h1
  rw [dist_eq_zero.1 h1.symm] at he
  exact hc.eq_of_mem he he'

/-- An isometry that carries one vertex of a simplex into the cell of a point where `δ` is large
carries the others into cells nearby. -/
theorem exists_isNearTuple {k : ℕ} {y : Fin k → UpperHalfSpace3} (hy : ∀ i j, dist (y i) (y j) ≤ d)
    {j₀ : Fin k} {g : SL(2, ℂ)} (hg : g • y j₀ ∈ D '' cell e₀) :
    ∃ κ : Fin k → E, IsNearTuple cell (d + 2 * η) κ ∧ κ j₀ = e₀ ∧
      ∀ j, g • y j ∈ D '' cell (κ j) := by
  obtain ⟨p₀, hp₀, hp₀g⟩ := id hg
  have hη : 0 < η := dist_nonneg.trans_lt (hc.dist_lt hp₀)
  have hd : 0 ≤ d := dist_nonneg.trans (hy j₀ j₀)
  have hp₀δ : p₀ ∈ ball e₀ (δ e₀) := mem_ball.2 ((hc.dist_lt hp₀).trans_le (by linarith))
  have hex : ∀ j, ∃ p v, p ∈ cell v ∧ D p = g • y j ∧ dist p e₀ < d + η := fun j => by
    have h1 : dist (g • y j) (D e₀) < d + η := by
      have h2 := h.dist_map e₀ p₀ hp₀δ e₀ (mem_ball_self (h.pos e₀))
      have h3 := dist_triangle (g • y j) (D p₀) (D e₀)
      rw [h2, hp₀g, _root_.dist_smul] at h3
      linarith [hc.dist_lt hp₀, hy j j₀]
    obtain ⟨p, hp, hpg⟩ := (h.image_ball e₀).symm.subset
      (mem_ball.2 (h1.trans_le (by linarith : d + η ≤ δ e₀)))
    have h2 := h.dist_map e₀ p hp e₀ (mem_ball_self (h.pos e₀))
    rw [hpg] at h2
    obtain ⟨v, hv⟩ := hc.exists_mem p (by linarith [h.le_add_dist e₀ p, dist_comm p e₀])
    exact ⟨p, v, hv, hpg, h2 ▸ h1⟩
  choose p κ hpκ hpg hpd using hex
  have hpδ : ∀ j, p j ∈ ball e₀ (δ e₀) := fun j => mem_ball.2 ((hpd j).trans_le (by linarith))
  refine ⟨κ, ⟨fun j => ⟨p j, hpκ j⟩, fun i j => ?_⟩, ?_, fun j => ⟨p j, hpκ j, hpg j⟩⟩
  · have h1 := h.dist_map e₀ _ (hpδ i) _ (hpδ j)
    rw [hpg, hpg, _root_.dist_smul] at h1
    have h2 := dist_triangle4 (κ i) (p i) (p j) (κ j)
    linarith [hc.dist_lt (hpκ i), hc.dist_lt (hpκ j), hy i j, dist_comm (κ i) (p i)]
  · refine hc.eq_of_mem_image h h0 hr he₀ ?_ ?_ ⟨p j₀, hpκ j₀, hpg j₀⟩ hg
    · linarith [dist_triangle (κ j₀) (p j₀) e₀, hc.dist_lt (hpκ j₀), hpd j₀,
        dist_comm (κ j₀) (p j₀)]
    · rw [dist_self]
      linarith

omit [Group Γ] [MetricSpace E] [MulAction Γ E] hc h h0 hr he₀ in
/-- The mirror image has the same distances. -/
theorem dist_le_of_mem {x y : Fin 4 → UpperHalfSpace3} (hx : ∀ i j, dist (x i) (x j) ≤ d)
    (hy : y ∈ ({x, mirror x} : Set (Fin 4 → UpperHalfSpace3))) (i j : Fin 4) :
    dist (y i) (y j) ≤ d := by
  rcases hy with rfl | rfl
  · exact hx i j
  · exact (conjugation.dist_eq _ _).trans_le (hx i j)

omit he₀ in
/-- **The smeared simplex is a cycle.**  For an invariant function of three points that vanishes
when `δ` is small at all of them, the sum over the faces of the weighted tuples is zero. -/
theorem sum_cellWeight_mul_boundary {F : Set E} (hF : ∀ e, ∃! γ : Γ, γ • e ∈ F)
    {x : Fin 4 → UpperHalfSpace3} (hx : ∀ i j, dist (x i) (x j) ≤ d) {T : Finset (Fin 4 → E)}
    (hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ IsNearTuple cell (d + 2 * η) κ) {β : (Fin 3 → E) → ℝ}
    (hηr : η ≤ r) (hβ : ∀ (γ : Γ) τ, β (γ • τ) = β τ) (hβ₀ : ∀ τ, (∀ l, δ (τ l) < r₁) → β τ = 0) :
    ∑ κ ∈ T, (cellWeight (fun e => D '' cell e) x κ -
      cellWeight (fun e => D '' cell e) (mirror x) κ) *
        ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * β (κ ∘ i.succAbove) = 0 := by
  refine (hc.isCellFamily h hηr).sum_cellWeight_mul_boundary hF (hc.isNearTuple_smul h) hT hβ
    fun i κ hκ hne y hy g hg => ?_
  obtain ⟨l₀, hl₀⟩ : ∃ l, r₁ ≤ δ (κ (i.succAbove l)) := by
    by_contra hall
    push Not at hall
    exact hne (hβ₀ _ hall)
  obtain ⟨κ', hκ', he₀, hgκ'⟩ :=
    hc.exists_isNearTuple h h0 hr hl₀ (dist_le_of_mem hx hy) (hg l₀)
  have hface : κ' ∘ i.succAbove = κ ∘ i.succAbove := funext fun l => by
    refine hc.eq_of_mem_image h h0 hr hl₀ ?_ ?_ (hgκ' _) (hg l)
    · rw [← he₀]
      exact hκ'.2 _ _
    · exact hκ.2 _ _
  refine ⟨κ', ⟨⟨hκ', hface⟩, hgκ' i⟩, fun κ'' ⟨⟨hP, hface'⟩, hi⟩ => funext fun j => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
  · refine hc.eq_of_mem_image h h0 hr hl₀ ?_ ?_ hi (hgκ' j)
    · exact (congrArg (dist (κ'' j)) (congrFun hface' l₀)).symm.trans_le (hP.2 _ _)
    · rw [← he₀]
      exact hκ'.2 _ _
  · exact congrFun (hface'.trans hface.symm) l

omit he₀ in
/-- **The masses.**  The weights of the tuples whose `j`-th cell is a given one add up to the
measure of the isometries that carry the `j`-th vertex into that cell. -/
theorem sum_cellWeight_mul {F : Set E} (hF : ∀ e, ∃! γ : Γ, γ • e ∈ F)
    {y : Fin 4 → UpperHalfSpace3} (hy : ∀ i j, dist (y i) (y j) ≤ d) {T : Finset (Fin 4 → E)}
    (hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ IsNearTuple cell (d + 2 * η) κ) {u : E → ℝ} (hηr : η ≤ r)
    (hu : ∀ (γ : Γ) e, u (γ • e) = u e) (hu₀ : ∀ e, δ e < r₁ → u e = 0) (j : Fin 4) :
    ∑ κ ∈ T, cellWeight (fun e => D '' cell e) y κ * u (κ j) =
      ∑ e ∈ (hc.finite_fundamental hF).toFinset,
        (haar : Measure SL(2, ℂ)).real {g | g • y j ∈ D '' cell e} * u e := by
  classical
  have hA := hc.isCellFamily h hηr
  obtain ⟨T', hT', hsum⟩ := exists_sum_eq_sum hF (hc.isNearTuple_smul h) hT j
  rw [hsum _ fun γ κ => ?_, ← Finset.sum_fiberwise_of_maps_to (g := fun κ : Fin 4 → E => κ j)
    (t := (hc.finite_fundamental hF).toFinset) fun κ hκ => ?_]
  · refine Finset.sum_congr rfl fun e he => ?_
    by_cases hue : u e = 0
    · rw [hue, mul_zero]
      exact Finset.sum_eq_zero fun κ hκ => by rw [(Finset.mem_filter.1 hκ).2, hue, mul_zero]
    have he₀ : r₁ ≤ δ e := not_lt.1 fun hlt => hue (hu₀ e hlt)
    have heF := (Set.Finite.mem_toFinset _).1 he
    rw [Finset.sum_congr rfl fun κ hκ => by rw [(Finset.mem_filter.1 hκ).2], ← Finset.sum_mul]
    have hU : {g : SL(2, ℂ) | g • y j ∈ D '' cell e} =
        ⋃ κ ∈ T'.filter fun κ => κ j = e, {g | ∀ i, g • y i ∈ D '' cell (κ i)} := by
      ext g
      simp only [mem_iUnion, exists_prop, Finset.mem_filter]
      constructor
      · intro hg
        obtain ⟨κ, hκ, hκe, hgκ⟩ := hc.exists_isNearTuple h h0 hr he₀ hy hg
        exact ⟨κ, ⟨(hT' κ).2 ⟨hκe ▸ heF.1, hκ⟩, hκe⟩, hgκ⟩
      · rintro ⟨κ, ⟨-, rfl⟩, hg⟩
        exact hg j
    simp only [cellWeight]
    rw [hU, measureReal_biUnion_finset (fun κ hκ κ' hκ' hne => ?_)
      (fun κ _ => hA.measurableSet_setOf y κ) fun κ _ => hA.haar_ne_top y κ]
    have hd : ∀ κ ∈ T'.filter fun κ => κ j = e, ∀ i, dist (κ i) e ≤ d + 2 * η := fun κ hκ i => by
      rw [← (Finset.mem_filter.1 hκ).2]
      exact ((hT' κ).1 (Finset.mem_filter.1 hκ).1).2.2 i j
    exact disjoint_left.2 fun g hg hg' => hne (funext fun i =>
      hc.eq_of_mem_image h h0 hr he₀ (hd κ hκ i) (hd κ' hκ' i) (hg i) (hg' i))
  · exact (Set.Finite.mem_toFinset _).2 ⟨((hT' κ).1 hκ).1, ((hT' κ).1 hκ).2.1 j⟩
  · rw [hA.cellWeight_smul]
    exact congrArg _ (hu γ (κ j))

end IsCellCover

/-- The isometries that carry a point into a set have a fixed multiple of the volume of the set as
their measure. -/
theorem exists_haar_eq : ∃ c : ℝ, 0 < c ∧ ∀ (A : Set UpperHalfSpace3) (q : UpperHalfSpace3),
    MeasurableSet A → (haar : Measure SL(2, ℂ)).real {g | g • q ∈ A} =
      c * hyperbolicMeasure.real A := by
  obtain ⟨c, hc, h⟩ := exists_haar_orbitWindow_eq
  refine ⟨c, hc, fun A q hA => ?_⟩
  rw [← h A hA, measureReal_def, measureReal_def]
  have h1 : ∀ p : UpperHalfSpace3, (haar : Measure SL(2, ℂ)) {g | g • p ∈ A} =
      ((haar : Measure SL(2, ℂ)).map fun g => g • p) A := fun p =>
    (Measure.map_apply (continuous_orbitMap p).measurable hA).symm
  rw [h1, map_orbit_eq, ← h1]
  rfl

end RefinedNotions
