/-
A fixed meromorphic vector field with no zero or pole at two points, times the functions.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.VectorFields
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Jets
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Exists
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Fields of a curve as functions times one field

The functions with poles at the points of a pointed curve times one meromorphic vector field are
motions of the constant path.  The field can be taken with neither zero nor pole at two of the
points.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_isMotion_of_coefficients`: a meromorphic field
  given by coefficients, times every function with poles at the points.
* `FarTopology.ConformalBlocks.PointedCurve.exists_baseField`: the field at two points.
-/

noncomputable section

open Set Filter Topology BordismB CFT StableMappingClass.Moduli
open scoped Manifold ContDiff

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- **A meromorphic field times the functions.**  A family of coefficients transforming as a
vector field, meromorphic at the points and with finitely many zeros, has non-zero expansions `ℓ`
there, and `e ℓ` are the expansions of a motion of the constant path for every tuple `e` of
expansions of a function. -/
theorem exists_isMotion_of_coefficients (c : PointedCurve S m)
    (θ : c.complexStructure.chartedSpace.atlas → ℂ → ℂ)
    (hθa : ∀ e : c.complexStructure.chartedSpace.atlas, ∀ z ∈ e.1.target,
      e.1.symm z ∉ range c.point → AnalyticAt ℂ (θ e) z)
    (hθt : ∀ e e' : c.complexStructure.chartedSpace.atlas, ∀ z ∈ (e'.1.symm.trans e.1).source,
      e'.1.symm z ∉ range c.point →
        θ e ((e'.1.symm.trans e.1) z) = deriv (e'.1.symm.trans e.1) z * θ e' z)
    (hθm : letI := c.complexStructure.chartedSpace
      ∀ i, MeromorphicAt (θ (chartMem (c.point i))) (chartAt ℂ (c.point i) (c.point i)))
    (hθz : letI := c.complexStructure.chartedSpace
      {y | y ∉ range c.point ∧ θ (chartMem y) (chartAt ℂ y y) = 0}.Finite) :
    ∃ ℓ : PointIndex S m → LaurentSeries ℂ, (∀ i, ℓ i ≠ 0) ∧
      ∀ e ∈ c.insertion.expansions, ∀ t : ℝ, ∃ V, IsMotion (fun _ => c) t V (e * ℓ) := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  have hC := c.complexStructure.hasRegularCharts
  let P : InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  have hopen : IsOpen (range P.point)ᶜ := (finite_range P.point).isClosed.isOpen_compl
  have hmax : ∀ i, P.coord i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier := fun i => (P.2 i).1
  let a : S.surface.carrier → ℂ := fun y => θ (chartMem y) (chartAt ℂ y y)
  -- the coefficient in any chart
  have hθe : ∀ (e : atlas ℂ S.surface.carrier) (y : S.surface.carrier), y ∈ e.1.source →
      y ∉ range P.point → θ e (e.1 y) = deriv ((chartAt ℂ y).symm ≫ₕ e.1) (chartAt ℂ y y) * a y := by
    intro e y hy hyP
    have h := hθt e (chartMem y) (chartAt ℂ y y)
      ⟨(chartAt ℂ y).map_source (mem_chart_source ℂ y), by
        simpa [chartMem, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] using hy⟩
      (by rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]; exact hyP)
    simpa [chartMem, (chartAt ℂ y).left_inv (mem_chart_source ℂ y), a] using h
  -- a real field with these speeds
  have hexV : ∀ f : S.surface.carrier → ℂ, ∃ V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y,
      ∀ (e : atlas ℂ S.surface.carrier) (y : S.surface.carrier), y ∈ e.1.source →
        y ∉ range P.point → coordinateDifferential e.1 y (V y) = f y * θ e (e.1 y) := by
    intro f
    choose V hV using fun y : S.surface.carrier =>
      (hC _ (chart_mem_atlas ℂ y) y (mem_chart_source ℂ y)).2 (f y * a y)
    refine ⟨V, fun e y hy hyP => ?_⟩
    rw [coordinateDifferential_change hC (IsManifold.chart_mem_maximalAtlas y)
      (IsManifold.subset_maximalAtlas e.2) (mem_chart_source ℂ y) hy, hV y, hθe e y hy hyP]
    ring
  -- the expansions of the field in the coordinates
  have hmero : ∀ i, ∃ d : LaurentSeries ℂ, d ≠ 0 ∧ d.IsExpansionAtZero fun s =>
      deriv ((chartAt ℂ (P.point i)).symm ≫ₕ P.coord i) (chartAt ℂ (P.point i) ((P.coord i).symm s))
        * θ (chartMem (P.point i)) (chartAt ℂ (P.point i) ((P.coord i).symm s)) := by
    intro i
    obtain ⟨hφ, hsrc, hzero⟩ := P.2 i
    set e := chartAt ℂ (P.point i)
    have hψ := P.analyticAt_chart_coord_symm i
    have hsymm0 : (P.coord i).symm 0 = P.point i := by
      rw [← hzero]
      exact (P.coord i).left_inv hsrc
    have hψ0 : (e ∘ (P.coord i).symm) 0 = e (P.point i) := by simp [hsymm0]
    set v := e.symm ≫ₕ P.coord i
    have hvs : e (P.point i) ∈ v.source :=
      ⟨e.map_source (mem_chart_source ℂ _), by simpa [e, e.left_inv (mem_chart_source ℂ _)] using hsrc⟩
    have hd : DifferentiableOn ℂ v v.source :=
      differentiableOn_maximalAtlas_change (IsManifold.chart_mem_maximalAtlas _) hφ
    have hdv : AnalyticAt ℂ (deriv v) ((e ∘ (P.coord i).symm) 0) := by
      rw [hψ0]
      exact ((hd.deriv v.open_source).analyticAt (v.open_source.mem_nhds hvs))
    have hm : MeromorphicAt (fun z => deriv v z * θ (chartMem (P.point i)) z)
        ((e ∘ (P.coord i).symm) 0) :=
      hdv.meromorphicAt.mul (by rw [hψ0]; exact hθm i)
    obtain ⟨d, hd'⟩ := LaurentSeries.exists_isExpansionAtZero_of_meromorphicAt
      (hm.comp_analyticAt hψ)
    refine ⟨d, fun h0 => ?_, hd'⟩
    -- off the finitely many zeros the speed is not zero
    have hnz : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (P.coord i).symm s ∉ range P.point ∧
        a ((P.coord i).symm s) ≠ 0 := by
      have ht := tendsto_symm_nhdsNE (P.coord i) (zero_mem_coord_target P i)
      rw [hsymm0] at ht
      filter_upwards [ht.eventually (eventually_notMem_of_finite
        ((finite_range P.point).union hθz) (P.point i))] with s hs
      exact ⟨fun h => hs (Or.inl h), fun h => hs (Or.inr ⟨fun h' => hs (Or.inl h'), h⟩)⟩
    rw [h0] at hd'
    have hψt : Tendsto (e ∘ (P.coord i).symm) (𝓝[≠] (0 : ℂ)) (𝓝 ((e ∘ (P.coord i).symm) 0)) :=
      hψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev := (hψt.eventually
      (show ∀ᶠ z in 𝓝 ((e ∘ (P.coord i).symm) 0), z ∈ v.source by
        rw [hψ0]; exact v.open_source.mem_nhds hvs))
    obtain ⟨s, hs, ⟨hsP, hsa⟩, hsv, hst⟩ :=
      (hd'.and (hnz.and (hev.and (mem_nhdsWithin_of_mem_nhds (((P.coord i).continuousAt_symm
        (zero_mem_coord_target P i)).preimage_mem_nhds (e.open_source.mem_nhds
          (by rw [hsymm0]; exact mem_chart_source ℂ _))))))).exists
    have hs0 : (fun _ : ℤ => (0 : ℂ)) = fun n => (0 : LaurentSeries ℂ).coeff n * s ^ n :=
      funext fun n => by simp
    rw [← hs0] at hs
    rcases mul_eq_zero.1 (hs.unique hasSum_zero) with h | h
    · exact deriv_ne_zero_of_injOn v.open_source hd v.injOn hsv h
    · have := hθe (chartMem (P.point i)) _ (show (P.coord i).symm s ∈ e.source from hst) hsP
      rcases mul_eq_zero.1 (this.symm.trans h) with h' | h'
      · set w := (chartAt ℂ ((P.coord i).symm s)).symm ≫ₕ e
        refine deriv_ne_zero_of_injOn w.open_source (differentiableOn_maximalAtlas_change
          (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)) w.injOn
          ⟨(chartAt ℂ _).map_source (mem_chart_source ℂ _), ?_⟩ h'
        simpa [e, (chartAt ℂ _).left_inv (mem_chart_source ℂ ((P.coord i).symm s))] using hst
      · exact hsa h'
  choose ℓ hℓ0 hℓ using hmero
  refine ⟨ℓ, hℓ0, ?_⟩
  rintro ex ⟨f, hf, hfe⟩ t
  obtain ⟨V, hV⟩ := hexV f
  refine ⟨V, fun x hx => ?_, fun i => ?_⟩
  · set e := chartAt ℂ x
    refine ⟨fun _ => e, ?_, e.source ∩ (range P.point)ᶜ,
      (e.open_source.inter hopen).mem_nhds ⟨mem_chart_source ℂ x, hx⟩, ?_⟩
    · refine ⟨univ ×ˢ e.source, prod_mem_nhds univ_mem
        (e.open_source.mem_nhds (mem_chart_source ℂ x)), ?_, fun τ y hy => ?_, ?_⟩
      · exact (c.complexStructure.contMDiffOn_chart e (chart_mem_atlas ℂ x)).comp
          contMDiff_snd.contMDiffOn fun q hq => hq.2
      · exact mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) hy.2
      · exact bijective_coordinateDifferential_of_preservesAt
          (c.complexStructure.preservesAt_chart e (chart_mem_atlas ℂ x) x (mem_chart_source ℂ x))
    · intro y hy
      show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := S.surface.carrier) _ y
      refine ((hf y hy.2).mul ((mdifferentiableAt_iff_differentiableAt.2
        (hθa (chartMem x) (e y) (e.map_source hy.1) (by
          rw [show (chartMem x).1.symm (e y) = y from e.left_inv hy.1]; exact hy.2)).differentiableAt).comp y
        (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) hy.1))).congr_of_eventuallyEq ?_
      filter_upwards [(e.open_source.inter hopen).mem_nhds hy] with y' hy'
      show flowSpeed _ t V y' = _
      simp only [flowSpeed, deriv_const]
      exact (zero_add _).trans (hV (chartMem x) y' hy'.1 hy'.2)
  · refine ((hfe i).mul_series (hℓ i)).of_eventuallyEq ?_
    have ht := tendsto_symm_nhdsNE (P.coord i) (zero_mem_coord_target P i)
    filter_upwards [ht.eventually (eventually_notMem_of_finite (finite_range P.point) _),
      mem_nhdsWithin_of_mem_nhds ((P.coord i).open_target.mem_nhds (zero_mem_coord_target P i)),
      mem_nhdsWithin_of_mem_nhds (((P.coord i).continuousAt_symm
        (zero_mem_coord_target P i)).preimage_mem_nhds ((chartAt ℂ (P.point i)).open_source.mem_nhds
          (by rw [coord_symm_zero_eq_point P i]; exact mem_chart_source ℂ _)))] with s hs hst hse
    set y := (P.coord i).symm s
    show _ = flowSpeed (fun _ => c.coord i) t V y
    simp only [flowSpeed, deriv_const]
    refine Eq.trans ?_ (zero_add _).symm
    show _ = coordinateDifferential (P.coord i) y (V y)
    rw [coordinateDifferential_change hC (IsManifold.chart_mem_maximalAtlas (P.point i)) (hmax i)
      hse ((P.coord i).map_target hst), hV (chartMem (P.point i)) y hse hs]
    exact mul_left_comm _ _ _

/-- **The base field.**  On a pointed curve with a further point in every component, for two marked
points `p` and `q` there is a tuple `v` of expansions, at `p` and at `q` of order exactly zero,
such that for the expansions `e` of every function `e v` are those of a motion of the constant
path. -/
theorem exists_baseField (c : PointedCurve S m) {p q : S.points} (hpq : p ≠ q)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x) :
    ∃ v : PointIndex S m → LaurentSeries ℂ,
      (∀ b : Bool, (∀ j < (0 : ℤ), (v (Sum.inl (cond b q p))).coeff j = 0) ∧
        (v (Sum.inl (cond b q p))).coeff 0 ≠ 0) ∧
      ∀ e ∈ c.insertion.expansions, ∀ t : ℝ, ∃ V, IsMotion (fun _ => c) t V (e * v) := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  obtain ⟨θ, hθa, hθt, hθm, hθz⟩ := exists_polarField P c.exists_point_mem
  obtain ⟨ℓ, hℓ0, hℓ⟩ := c.exists_isMotion_of_coefficients θ hθa hθt hθm hθz
  have hk : ∀ p₀ : S.points, ∃ y : PointIndex S m, y ≠ Sum.inl p ∧ y ≠ Sum.inl q ∧
      P.point y ∈ connectedComponent (P.point (Sum.inl p₀)) := fun p₀ => by
    obtain ⟨k, hk⟩ := hp (c.point (Sum.inl p₀))
    exact ⟨Sum.inr k, Sum.inr_ne_inl, Sum.inr_ne_inl, hk⟩
  set dp := (ℓ (Sum.inl p)).order
  set dq := (ℓ (Sum.inl q)).order
  obtain ⟨f, hf, hfp, hfq⟩ := exists_expansions_jets P (fun h => hpq (Sum.inl_injective h))
    (hk p) (hk q) (HahnSeries.single (-dp) 1) (HahnSeries.single (-dq) 1) (|dp| + |dq| + 1)
  refine ⟨f * ℓ, ?_, fun e he t => ?_⟩
  · suffices h : ∀ (i : PointIndex S m) (d : ℤ), d = (ℓ i).order → d ≤ |dp| + |dq| →
        -d ≤ |dp| + |dq| → Propagation.VanishesBelow (|dp| + |dq| + 1)
          (f i - HahnSeries.single (-d) 1) →
        (∀ j < (0 : ℤ), ((f * ℓ) i).coeff j = 0) ∧ ((f * ℓ) i).coeff 0 ≠ 0 by
      intro b
      cases b
      · exact h _ dp rfl (by linarith [le_abs_self dp, abs_nonneg dq])
          (by linarith [neg_abs_le dp, abs_nonneg dq]) hfp
      · exact h _ dq rfl (by linarith [le_abs_self dq, abs_nonneg dp])
          (by linarith [neg_abs_le dq, abs_nonneg dp]) hfq
    intro i d hd _ hd' hjet
    have hrem : ∀ j ≤ (0 : ℤ), ((f i - HahnSeries.single (-d) 1) * ℓ i).coeff j = 0 := fun j hj =>
      LaurentSeries.coeff_mul_eq_zero_of_lt (a := 1 - d)
        (fun k hk' => hjet k (by omega))
        (fun k hk' => HahnSeries.coeff_eq_zero_of_lt_order (hd ▸ hk')) (by omega)
    have hval : ∀ j ≤ (0 : ℤ), ((f * ℓ) i).coeff j = (ℓ i).coeff (j + d) := fun j hj => by
      have h := hrem j hj
      rw [sub_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, sub_eq_zero,
        show j - -d = j + d by ring] at h
      exact h
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hval j hj.le]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    · rw [hval 0 le_rfl, zero_add, hd]
      exact HahnSeries.coeff_order_eq_zero.not.2 (hℓ0 i)
  · rw [← mul_assoc]
    exact hℓ _ (P.mul_mem_expansions he hf) t

end FarTopology.ConformalBlocks.PointedCurve

end
