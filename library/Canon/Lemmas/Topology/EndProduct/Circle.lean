/-
Embeddings of half-open cylinders over a circle.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.EndProduct.Basic

/-!
# Half-open cylinders over a circle

An embedding of half-open cylinders over circles leaves a product: this is the annulus theorem.

## Main results

* `EndProduct.exists_isProductAbove_circle`: what is left is a product.
-/

open Set Topology Metric Jordan
open scoped unitInterval

namespace EndProduct

/-- The half-open cylinder over the circle as the closed unit disc without its centre. -/
private noncomputable def polar (p : Circle × Ioc (0 : ℝ) 1) : ℂ := (p.2 : ℝ) * p.1

private theorem norm_polar (p : Circle × Ioc (0 : ℝ) 1) : ‖polar p‖ = p.2 := by
  rw [polar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg p.2.2.1.le]

private theorem continuous_polar : Continuous polar := by unfold polar; fun_prop

private theorem polar_injective : Function.Injective polar := fun p q h => by
  have h2 : p.2 = q.2 := Subtype.ext (by rw [← norm_polar, ← norm_polar, h])
  refine Prod.ext (Circle.coe_injective ?_) h2
  have hne : ((p.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.2.2.1.ne'
  unfold polar at h
  rw [← h2] at h
  exact mul_left_cancel₀ hne h

private theorem range_polar : range polar = closedBall 0 1 \ {0} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨by simpa [norm_polar] using p.2.2.2, fun h => p.2.2.1.ne' (by
      rw [← norm_polar, mem_singleton_iff.1 h, norm_zero])⟩
  · rintro ⟨h1, h0⟩
    exact ⟨(dir z, ⟨‖z‖, norm_pos_iff.2 h0, by simpa using h1⟩), norm_mul_dir h0⟩

private theorem isInducing_polar : IsInducing polar := by
  refine isInducing_iff_nhds.2 fun p =>
    le_antisymm continuous_polar.continuousAt.tendsto.le_comap ?_
  have ha : 0 < (p.2 : ℝ) / 2 := half_pos p.2.2.1
  have ha' : (p.2 : ℝ) / 2 < p.2 := half_lt_self p.2.2.1
  have hlt (z : ℂ) : max ((p.2 : ℝ) / 2) (min 1 ‖z‖) ∈ Ioc (0 : ℝ) 1 :=
    ⟨ha.trans_le (le_max_left _ _), max_le (ha'.le.trans p.2.2.2) (min_le_left _ _)⟩
  have hinv (q : Circle × Ioc (0 : ℝ) 1) (hq : (p.2 : ℝ) / 2 < q.2) :
      (dir (polar q), (⟨_, hlt (polar q)⟩ : Ioc (0 : ℝ) 1)) = q := by
    have hn : ‖polar q‖ = q.2 := norm_polar q
    refine polar_injective ?_
    have h : max ((p.2 : ℝ) / 2) (min 1 ‖polar q‖) = ‖polar q‖ := by
      rw [hn, min_eq_right q.2.2.2, max_eq_right hq.le]
    show ((max ((p.2 : ℝ) / 2) (min 1 ‖polar q‖) : ℝ) : ℂ) * dir (polar q) = polar q
    rw [h]
    exact norm_mul_dir (norm_pos_iff.1 (by rw [hn]; exact q.2.2.1))
  have hc : ContinuousAt (fun z => (dir z, (⟨_, hlt z⟩ : Ioc (0 : ℝ) 1))) (polar p) := by
    refine (continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds ?_)).prodMk
      (Continuous.continuousAt (by fun_prop))
    exact norm_pos_iff.1 (by rw [norm_polar]; exact p.2.2.1)
  have ht := hc.tendsto.comp (Filter.tendsto_comap (f := polar))
  rw [hinv p ha'] at ht
  refine Filter.tendsto_id'.1 (ht.congr' ?_)
  have h := continuous_norm.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds (show (p.2 : ℝ) / 2 < ‖polar p‖ by rwa [norm_polar]))
  filter_upwards [Filter.preimage_mem_comap h] with q hq
  exact hinv q (by simpa [norm_polar] using hq)

private theorem isOpen_image_polar {U : Set (Circle × Ioc (0 : ℝ) 1)} (hU : IsOpen U)
    (h : ∀ p ∈ U, (p.2 : ℝ) < 1) : IsOpen (polar '' U) := by
  obtain ⟨V, hV, rfl⟩ := isInducing_polar.isOpen_iff.1 hU
  have he : polar '' (polar ⁻¹' V) = V ∩ (ball 0 1 \ {0}) := by
    refine subset_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨hp, by simpa [norm_polar] using h p hp, (range_polar.le (mem_range_self p)).2⟩
    · obtain ⟨p, rfl⟩ := range_polar.ge ⟨ball_subset_closedBall hz.2.1, hz.2.2⟩
      exact mem_image_of_mem _ hz.1
  rw [he]
  exact hV.inter (isOpen_ball.sdiff isClosed_singleton)

/-- The curve that an embedding of half-open cylinders leaves as the frontier. -/
private theorem inside_range {j : Circle × Ioc (0 : ℝ) 1 → Circle × Ioc (0 : ℝ) 1}
    (hj : IsEndEmbedding j) :
    inside (range fun ζ : Circle => polar (j (ζ, ⟨1, one_pos, le_rfl⟩))) =
      insert 0 (polar '' (j '' {q | (q.2 : ℝ) < 1})) := by
  set γ : Circle → ℂ := fun ζ => polar (j (ζ, ⟨1, one_pos, le_rfl⟩)) with hγ
  set S := polar '' (j '' {q | (q.2 : ℝ) < 1})
  have hγc : Continuous γ :=
    continuous_polar.comp (hj.isClosedEmbedding.continuous.comp (by fun_prop))
  have hγi : Function.Injective γ := fun ζ ζ' e =>
    congrArg Prod.fst (hj.isClosedEmbedding.injective (polar_injective e))
  have hp0 (p) : polar p ≠ 0 := (range_polar.le (mem_range_self p)).2
  have hS : IsOpen S := isOpen_image_polar hj.isOpen_image (by
    rintro _ ⟨q, -, rfl⟩
    exact hj.lt_one q)
  have hS1 : S ⊆ closedBall 0 1 := by
    rintro _ ⟨p, -, rfl⟩
    exact (range_polar.le (mem_range_self p)).1
  have hlt (q) (h : polar (j q) ∉ range γ) : (q.2 : ℝ) < 1 := by
    refine q.2.2.2.lt_of_ne fun e => h ⟨q.1, ?_⟩
    rw [hγ, show (⟨1, one_pos, le_rfl⟩ : Ioc (0 : ℝ) 1) = q.2 from Subtype.ext e.symm]
  obtain ⟨ε, hε, hball⟩ : ∃ ε : ℝ, 0 < ε ∧ ball (0 : ℂ) ε ⊆ insert 0 S := by
    obtain ⟨ε, hε, h⟩ := hj.exists_mem_range
    obtain ⟨δ, hδ, h'⟩ := Metric.isOpen_iff.1 (isCompact_range hγc).isClosed.isOpen_compl 0
      (by rintro ⟨ζ, e⟩; exact hp0 _ e)
    refine ⟨min 1 (min ε δ), by positivity, fun z hz => or_iff_not_imp_left.2 fun h0 => ?_⟩
    obtain ⟨p, rfl⟩ := range_polar.ge
      ⟨ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hz), h0⟩
    rw [mem_ball_zero_iff, lt_min_iff, lt_min_iff] at hz
    obtain ⟨q, rfl⟩ := h p (by rw [← norm_polar]; exact hz.2.1)
    exact mem_image_of_mem _ (mem_image_of_mem _ (hlt q (h' (mem_ball_zero_iff.2 hz.2.2))))
  have hU : insert 0 S = ball 0 ε ∪ S :=
    subset_antisymm (insert_subset (Or.inl (mem_ball_self hε)) subset_union_right)
      (union_subset hball (subset_insert _ _))
  have hSc : IsConnected S := by
    have : S = range fun p : Circle × Ioo (0 : ℝ) 1 =>
        polar (j (p.1, ⟨p.2, p.2.2.1, p.2.2.2.le⟩)) := by
      refine subset_antisymm ?_ (range_subset_iff.2 fun p =>
        mem_image_of_mem _ (mem_image_of_mem _ p.2.2.2))
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨(q.1, ⟨q.2, q.2.2.1, hq⟩), rfl⟩
    rw [this]
    have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Ioo one_pos)
    exact isConnected_range
      (continuous_polar.comp (hj.isClosedEmbedding.continuous.comp (by fun_prop)))
  refine IsJordanCurve.inside_eq_of_frontier_subset ⟨γ, hγc, hγi, rfl⟩ (hU ▸ isOpen_ball.union hS)
    ?_ (isBounded_closedBall.subset (insert_subset (by simp) hS1)) ?_ ?_
  · rw [hU]
    have h : ((ε / 2 : ℝ) : ℂ) ∈ ball 0 ε := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
    exact IsConnected.union ⟨_, h, (hball h).resolve_left
      (Complex.ofReal_ne_zero.2 (half_pos hε).ne')⟩ ⟨⟨_, h⟩, (convex_ball 0 ε).isPreconnected⟩ hSc
  · rintro z ⟨h1, h2⟩
    rw [(hU ▸ isOpen_ball.union hS : IsOpen (insert 0 S)).interior_eq, mem_insert_iff, not_or] at h2
    rw [insert_eq, closure_union, closure_singleton] at h1
    replace h1 := h1.resolve_left h2.1
    obtain ⟨p, rfl⟩ := range_polar.ge ⟨closure_minimal hS1 isClosed_closedBall h1, h2.1⟩
    have h3 : p ∈ closure (range j) := by
      refine closure_mono (image_subset_range _ _)
        ((isInducing_polar.closure_eq_preimage_closure_image _).ge h1)
    rw [hj.isClosedEmbedding.isClosed_range.closure_eq] at h3
    obtain ⟨q, rfl⟩ := h3
    by_contra h
    exact h2.2 (mem_image_of_mem _ (mem_image_of_mem _ (hlt q h)))
  · rw [disjoint_left]
    rintro _ h ⟨ζ, rfl⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := h.resolve_left (hp0 _)
    obtain rfl := hj.isClosedEmbedding.injective (polar_injective e)
    exact lt_irrefl (1 : ℝ) hq

/-- **An embedding of half-open cylinders over circles leaves a product.** -/
theorem exists_isProductAbove_circle {j : Circle × Ioc (0 : ℝ) 1 → Circle × Ioc (0 : ℝ) 1}
    (hj : IsEndEmbedding j) : ∃ Φ, IsProductAbove j univ Φ := by
  set γ : Circle → ℂ := fun ζ => polar (j (ζ, ⟨1, one_pos, le_rfl⟩)) with hγ
  have hγc : Continuous γ :=
    continuous_polar.comp (hj.isClosedEmbedding.continuous.comp (by fun_prop))
  have hγi : Function.Injective γ := fun ζ ζ' e =>
    congrArg Prod.fst (hj.isClosedEmbedding.injective (polar_injective e))
  have hin := inside_range hj
  obtain ⟨a, ha, hball⟩ : ∃ a : ℝ, 0 < a ∧ closedBall 0 a ⊆ inside (range γ) := by
    obtain ⟨a, ha, h⟩ := Metric.isOpen_iff.1 (isOpen_inside (isCompact_range hγc).isClosed) 0
      (hin ▸ mem_insert _ _)
    exact ⟨a / 2, half_pos ha, (closedBall_subset_ball (half_lt_self ha)).trans h⟩
  obtain ⟨G, hGc, hGi, hGr, hG0, hG1⟩ := exists_annulus_map_outer hγc hγi ha hball (b := 1) (by
    rintro _ ⟨ζ, rfl⟩
    rw [mem_ball_zero_iff, hγ, norm_polar]
    exact hj.lt_one _)
  set K := closedBall (0 : ℂ) 1 \ inside (range γ)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).diff (isOpen_inside (isCompact_range hγc).isClosed)
  have hKa : ∀ z ∈ K, a < ‖z‖ ∧ ‖z‖ ≤ 1 := fun z hz =>
    ⟨not_le.1 fun h => hz.2 (hball (by simpa using h)), by simpa using hz.1⟩
  have hKp : K = polar '' (j '' {q | (q.2 : ℝ) < 1})ᶜ := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rw [hin, mem_insert_iff, not_or] at h2
      obtain ⟨p, rfl⟩ := range_polar.ge ⟨h1, h2.1⟩
      exact ⟨p, fun h => h2.2 (mem_image_of_mem _ h), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' := range_polar.le (mem_range_self p)
      refine ⟨hp'.1, ?_⟩
      rw [hin]
      rintro (h | h)
      · exact hp'.2 h
      · exact hp (polar_injective.mem_set_image.1 h)
  -- the inverse of the annulus map
  let w (p : Circle × I) : ℂ := Function.invFunOn G K (p.1, p.2)
  have hw (p : Circle × I) : w p ∈ K ∧ G (w p) = (p.1, (p.2 : ℝ)) :=
    Function.invFunOn_pos (f := G) (s := K) (hGr.ge ⟨trivial, p.2.2⟩)
  have hwc : Continuous w :=
    (continuousOn_invFunOn hK hGc hGi).comp_continuous (by fun_prop) fun p =>
      hGr.ge ⟨trivial, p.2.2⟩
  have hlt (z : ℂ) : max a (min 1 ‖z‖) ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨ha.trans_le (le_max_left _ _), max_le ?_ (min_le_left _ _)⟩
    obtain ⟨h1, h2⟩ := hKa _ (hw (1, 0)).1
    exact (h1.trans_le h2).le
  let F (p : Circle × I) : Circle × Ioc (0 : ℝ) 1 := (dir (w p), ⟨_, hlt (w p)⟩)
  have hF (p : Circle × I) : polar (F p) = w p := by
    obtain ⟨h1, h2⟩ := hKa _ (hw p).1
    have h : max a (min 1 ‖w p‖) = ‖w p‖ := by rw [min_eq_right h2, max_eq_right h1.le]
    show ((max a (min 1 ‖w p‖) : ℝ) : ℂ) * dir (w p) = w p
    rw [h]
    exact norm_mul_dir (norm_pos_iff.1 (ha.trans h1))
  refine hj.exists_isProductAbove (G := F) ?_ (fun p q e => ?_) ?_ (fun p => ?_) fun p => ?_
  · refine (continuousOn_dir.comp_continuous hwc fun p => ?_).prodMk (by fun_prop)
    exact norm_pos_iff.1 (ha.trans (hKa _ (hw p).1).1)
  · have h : w p = w q := by rw [← hF, ← hF, e]
    have h' := (hw p).2.symm.trans ((congrArg G h).trans (hw q).2)
    exact Prod.ext (Prod.ext_iff.1 h').1 (Subtype.ext (Prod.ext_iff.1 h').2)
  · refine polar_injective.image_injective ?_
    rw [← hKp, ← range_comp, show polar ∘ F = w from funext hF]
    refine subset_antisymm (range_subset_iff.2 fun p => (hw p).1) fun z hz => ?_
    obtain ⟨-, ht⟩ := hGr.le (mem_image_of_mem G hz)
    exact ⟨((G z).1, ⟨(G z).2, ht⟩), hGi (hw _).1 hz (hw _).2⟩
  · rw [← norm_polar, hF]
    constructor
    · intro h
      have := hG1.le (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h))
      rw [(hw p).2] at this
      exact Subtype.ext this.2
    · intro h
      obtain ⟨z, hz, e⟩ := hG1.ge (show (p.1, (p.2 : ℝ)) ∈ univ ×ˢ {1} from ⟨trivial, by simp [h]⟩)
      have hzK : z ∈ K := by
        obtain ⟨q, rfl⟩ := range_polar.ge (show z ∈ closedBall (0 : ℂ) 1 \ {0} from
          ⟨sphere_subset_closedBall hz, fun h0 => by simp [mem_singleton_iff.1 h0] at hz⟩)
        rw [mem_sphere_zero_iff_norm, norm_polar] at hz
        rw [hKp]
        refine mem_image_of_mem _ ?_
        rintro ⟨q', -, rfl⟩
        exact (hj.lt_one q').ne hz
      rwa [← hGi hzK (hw p).1 (e.trans (hw p).2.symm), ← mem_sphere_zero_iff_norm]
  · constructor
    · rintro ⟨⟨ζ, t⟩, ht, e⟩
      obtain rfl : t = ⟨1, one_pos, le_rfl⟩ := Subtype.ext ht
      have h := (hw p).2.symm.trans ((congrArg G ((hF p).symm.trans (congrArg polar e.symm))).trans
        (hG0 ζ))
      exact Subtype.ext (Prod.ext_iff.1 h).2
    · intro h
      refine ⟨(p.1, ⟨1, one_pos, le_rfl⟩), rfl, polar_injective ?_⟩
      rw [hF]
      refine hGi ?_ (hw p).1 ((hG0 p.1).trans ((hw p).2.trans (by simp [h])).symm)
      rw [hKp]
      refine mem_image_of_mem _ ?_
      rintro ⟨q, hq, e⟩
      obtain rfl := hj.isClosedEmbedding.injective e
      exact lt_irrefl (1 : ℝ) hq

end EndProduct
