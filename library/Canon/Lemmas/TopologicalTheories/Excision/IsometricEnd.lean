/-
Cylindrical ends of bifolds are isometric embeddings of products with half lines.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ExtendedMetric
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FreePoints

/-!
# Cylindrical ends and isometries

A cylindrical end of a Riemannian bifold is a piece which is isometric to the product of a half line
with a three-dimensional bifold.  `FarTopology.Excision.CylindricalEnd` asks in addition that the
atlas contains the product charts.  This is a matter of the atlas alone: the products of charts
belong to the bifold, so they may be added to any atlas of it.

## Main results

* `FoamBifolds.isChartOf_comp`: injective isomorphisms of bifolds carry charts to charts.
* `FarTopology.Excision.exists_cylindricalEnd_iff`: a Riemannian bifold has the given cylindrical
  ends, in some atlas of it, exactly when the collars are isometric embeddings.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {n : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {S : Set M} {S' : Set M'}
  {A : BifoldAtlas n I M S} {B : BifoldAtlas n I' M' S'} {f : M' → M} {D : Set (Coord n)}

/-- **Injective isomorphisms of bifolds carry charts to charts.** -/
theorem isChartOf_comp {i : B.Index} (hD : IsOpen D) (hDB : D ⊆ B.domain i)
    (hs : ∀ s ∈ signGroup (B.axes i), MapsTo (signAct s) D D) (hf : InjOn f (B.chart i '' D))
    (h : ∀ x ∈ D, B.IsIsoAt A f (B.chart i x)) :
    IsChartOf A (B.axes i) D (f ∘ B.chart i) := by
  have h1 {x} (hx : x ∈ D) : ∃ (j : A.Index) (ψ : Coord n → Coord n),
      IsChangeAt (A.domain j) (f ∘ B.chart i) (A.chart j) ψ x := by
    obtain ⟨j, y, hy, e⟩ := A.exists_chart (f (B.chart i x))
    obtain ⟨ψ, rfl, h2, h3⟩ := (h x hx).exists_lift (hDB hx) rfl hy e
    exact ⟨j, ψ, hy, h2, h3⟩
  have h2 {x} (hx : x ∈ D) : (f ∘ B.chart i) x ∈ S ↔ ¬ IsFree (B.axes i) x :=
    ((h x hx).mem_iff ((B.isOpen_image i D hD hDB).mem_nhds (mem_image_of_mem _ hx)) hf).trans
      (B.chart_mem_iff i x (hDB hx))
  have h3 {x} (hx : x ∈ D) (hfx : IsFree (B.axes i) x) {j : A.Index} {ψ : Coord n → Coord n}
      (hψ : IsChangeAt (A.domain j) (f ∘ B.chart i) (A.chart j) ψ x) :
      IsFree (A.axes j) (ψ x) := by
    by_contra h4
    rw [← A.chart_mem_iff j _ hψ.mem, hψ.chart_eq.self_of_nhds] at h4
    exact (h2 hx).1 h4 hfx
  refine ⟨⟨B.card_axes i, hD, hs, fun x hx => ?_, fun U hU hUD => ?_, fun x hx y hy => ?_,
    fun x hx => h2 hx, fun x hx hfx => ?_, fun x hx hfx => ?_⟩, h1⟩
  · obtain ⟨j, ψ, hψ⟩ := h1 hx
    exact (((A.continuousAt_chart hψ.mem).comp hψ.continuousAt).congr
      hψ.chart_eq).continuousWithinAt
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, ψ, hψ⟩ := h1 (hUD hx)
    rw [← hψ.chart_eq.self_of_nhds]
    refine A.nhds_le_map hψ.mem ?_
    rw [← hψ.isLocalDiffeomorphAt.map_nhds_eq', mem_map, mem_map]
    filter_upwards [hU.mem_nhds hx, hψ.chart_eq] with y hy e using ⟨y, hy, e.symm⟩
  · exact (hf.eq_iff (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).trans
      (B.chart_eq_iff i x (hDB hx) y (hDB hy))
  · obtain ⟨j, ψ, hψ⟩ := h1 hx
    exact ((A.contMDiffAt_chart j _ hψ.mem (h3 hx hfx hψ)).comp x
      hψ.isLocalDiffeomorphAt.contMDiffAt).congr_of_eventuallyEq (EventuallyEq.symm hψ.chart_eq)
  · obtain ⟨j, ψ, hψ⟩ := h1 hx
    have e : f ∘ B.chart i =ᶠ[𝓝 x] A.chart j ∘ ψ := EventuallyEq.symm hψ.chart_eq
    rw [e.mfderiv_eq, mfderiv_comp x ((A.contMDiffAt_chart j _ hψ.mem
      (h3 hx hfx hψ)).mdifferentiableAt (by simp))
        (hψ.isLocalDiffeomorphAt.mdifferentiableAt (by simp)),
      ← hψ.isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (A.bijective_mfderiv j _ hψ.mem (h3 hx hfx hψ)).comp
      (hψ.isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (by simp)).bijective

end FoamBifolds

namespace FarTopology.Excision

open GaugeAnalysis.WebProductCylinder FoamBifolds

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A}

section OneEnd

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T : Set ℝ}

/-- The collar of a cylindrical end is an isometry of the product. -/
theorem CylindricalEnd.isIsometryAt (e : CylindricalEnd g g₃ collar T) {t : ℝ} (ht : t ∈ T)
    (p : M) : (metric g₃).IsIsometryAt g collar (t, p) := by
  obtain ⟨i, x, hx, rfl⟩ := A₃.exists_chart p
  have hd : timeCons t x ∈ A.domain (e.index i) := by
    rw [e.domain_index]
    exact ⟨ht, hx⟩
  refine ⟨(none, i), e.index i, id, timeCons t x, ⟨trivial, hx⟩, rfl, hd,
    (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, ?_⟩
  filter_upwards [(A.isOpen_domain _).mem_nhds hd] with y hy
  rw [e.domain_index] at hy
  have h1 : timeCons (y 0) (spacePart y) = y := PiLp.ext (Fin.cases rfl fun _ => rfl)
  have h2 := e.chart_index i _ hy.1 _ hy.2
  have h3 := e.gram_index i _ hy.1 _ hy.2
  rw [h1] at h2 h3
  refine ⟨h2, ?_⟩
  rw [GaugeAnalysis.jacobian_id, Matrix.transpose_one, one_mul, mul_one]
  exact h3

/-- Over a half line, products of charts belong to a bifold in which the product is embedded. -/
private theorem isChartOf_product (hT : ∃ r, T = Iio r ∨ T = Ioi r)
    (hi : InjOn collar (T ×ˢ univ)) (h : ∀ t ∈ T, ∀ p, (atlas A₃).IsIsoAt A collar (t, p))
    (i : A₃.Index) : IsChartOf A ((A₃.axes i).map (Fin.succEmb 3))
      {z | z 0 ∈ T ∧ spacePart z ∈ A₃.domain i} (collar ∘ chartMap A₃ i) := by
  have hT' : IsOpen T := by
    obtain ⟨r, rfl | rfl⟩ := hT
    exacts [isOpen_Iio, isOpen_Ioi]
  refine isChartOf_comp (B := atlas A₃) (i := (none, i))
    ((hT'.preimage (PiLp.continuous_apply 2 _ 0)).inter
      ((A₃.isOpen_domain i).preimage CylinderModel.spaceProj.continuous))
    (fun z hz => ⟨trivial, hz.2⟩) (fun s hs z hz => ⟨?_, ?_⟩) (hi.mono ?_) fun z hz => h _ hz.1 _
  · simpa [(mem_signGroup_map.1 hs).1] using hz.1
  · exact ((atlas A₃).stable_domain (none, i) s hs ⟨trivial, hz.2⟩).2
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz.1, trivial⟩

end OneEnd

variable [T2Space W] [LindelofSpace W] {ι : Type} {M : ι → Type} [∀ a, TopologicalSpace (M a)]
  [∀ a, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M a)] {S : ∀ a, Set (M a)}
  {A₃ : ∀ a, BifoldAtlas 3 (𝓡 3) (M a) (S a)}

/-- **A Riemannian bifold has the given cylindrical ends, in some atlas of it, exactly when the
collars are isometric embeddings** of the products of half lines with the three-dimensional
bifolds. -/
theorem exists_cylindricalEnd_iff (g : BifoldMetric A) (g₃ : ∀ a, BifoldMetric (A₃ a))
    (collar : ∀ a, ℝ × M a → W) {T : ι → Set ℝ} (hT : ∀ a, ∃ r, T a = Iio r ∨ T a = Ioi r) :
    (∃ (B : BifoldAtlas 4 (𝓡 4) W S₄) (h : BifoldMetric B), (∀ p, g.IsIsometryAt h id p) ∧
      ∀ a, Nonempty (CylindricalEnd h (g₃ a) (collar a) (T a))) ↔
    ∀ a, InjOn (collar a) (T a ×ˢ univ) ∧
      ∀ t ∈ T a, ∀ p, (metric (g₃ a)).IsIsometryAt g (collar a) (t, p) := by
  refine ⟨fun ⟨B, h, hg, he⟩ a => ?_, fun H => ?_⟩
  · obtain ⟨e⟩ := he a
    exact ⟨e.injOn, fun t ht p => (e.isIsometryAt ht p).trans
      ((hg _).symm (k := id) (.of_forall fun _ => rfl))⟩
  -- the atlas with the products of charts
  let κ := A.Index ⊕ Σ a, (A₃ a).Index
  let J : κ → Finset (Fin 4) := Sum.elim A.axes fun i => ((A₃ i.1).axes i.2).map (Fin.succEmb 3)
  let D : κ → Set (Coord 4) := Sum.elim A.domain
    fun i => {z | z 0 ∈ T i.1 ∧ spacePart z ∈ (A₃ i.1).domain i.2}
  let c : κ → Coord 4 → W := Sum.elim A.chart fun i => collar i.1 ∘ chartMap (A₃ i.1) i.2
  have hc : ∀ k, IsChartOf A (J k) (D k) (c k) := Sum.rec
    (fun i => isChartOf_of_isIsoAt i (A.isOpen_domain i) subset_rfl (A.stable_domain i)
      fun _ _ => .refl A _)
    fun i => isChartOf_product (hT i.1) (H i.1).1 (fun t ht p => ((H i.1).2 t ht p).isIsoAt) i.2
  let B : BifoldAtlas 4 (𝓡 4) W S₄ := IsChartOf.atlas hc fun p => by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart p
    exact ⟨.inl i, x, hx, e⟩
  -- the same metric in this atlas
  have hB : IsMetricIn B Sum.inl fun i => g.gram i :=
    ⟨fun i => g.contDiffOn_gram i, fun {i x} => g.posDef_gram i x,
      fun {i k U ψ x} hl hx => g.gram_lift i k U ψ hl x hx⟩
  obtain ⟨h, hh⟩ := hB.exists_metric isClosed_univ fun p _ => by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart p
    exact mem_iUnion.2 ⟨i, x, hx, e⟩
  have hg (p : W) : g.IsIsometryAt h id p := by
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
    refine ⟨i, .inl i, id, x, hx, rfl, hx, (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, ?_⟩
    filter_upwards [(A.isOpen_domain i).mem_nhds hx] with y hy
    refine ⟨rfl, ?_⟩
    rw [GaugeAnalysis.jacobian_id, Matrix.transpose_one, one_mul, mul_one]
    exact hh i y hy trivial
  refine ⟨B, h, hg, fun a => ⟨{
    index := fun i => .inr ⟨a, i⟩
    index_injective := fun i k e =>
      sigma_mk_injective (β := fun a => (A₃ a).Index) (Sum.inr_injective e)
    injOn := (H a).1
    axes_index := fun _ => rfl
    domain_index := fun _ => rfl
    chart_index := fun i t _ x _ => congrArg (collar a)
      (Prod.ext rfl (congrArg ((A₃ a).chart i) (spaceProj_joinTime t x)))
    gram_index := fun i t ht x hx => ?_
    isHalfLine := hT a }⟩⟩
  -- a change of the product chart which is an isometry from the product metric
  have hz : timeCons t x ∈ B.domain (.inr ⟨a, i⟩) := ⟨ht, hx⟩
  obtain ⟨ψ, hψ, h1, h2⟩ := (((H a).2 t ht ((A₃ a).chart i x)).trans (hg _)).exists_lift
    (i := (none, i)) (x := timeCons t x) ⟨trivial, hx⟩ rfl hz rfl
  have h3 : IsChangeAt (B.domain (.inr ⟨a, i⟩)) (B.chart (.inr ⟨a, i⟩)) (B.chart (.inr ⟨a, i⟩)) ψ
      (timeCons t x) := ⟨hψ.symm ▸ hz, h1, h2.mono fun _ h => h.1⟩
  obtain ⟨U, hU, hxU, hUD, hm, hs, he⟩ :=
    h3.exists_isOpen (B.isOpen_domain _) (B.isOpen_domain _) hz
  rw [← h.gram_lift _ _ U ψ ⟨hU, hUD, hm, hs, he⟩ _ hxU]
  exact h2.self_of_nhds.2

end FarTopology.Excision
