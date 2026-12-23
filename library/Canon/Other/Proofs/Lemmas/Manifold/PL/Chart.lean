import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Charts of polyhedral manifolds

Consequences of invariance of domain for the charts of a subset of a vector space: dimensions
agree, an injectively embedded open set of Euclidean space consists of interior points, and the
boundary is seen alike in all charts.
-/

open Set Topology

namespace Canon

/-- An open nonempty set cannot be mapped continuously and injectively into a space of smaller
dimension. -/
theorem finrank_le_of_continuousOn_injOn {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {Ω : Set V} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {h : V → W} (hc : ContinuousOn h Ω)
    (hi : InjOn h Ω) : Module.finrank ℝ V ≤ Module.finrank ℝ W := by
  by_contra! hlt
  let k := Module.finrank ℝ V - Module.finrank ℝ W
  let e : (W × (Fin k → ℝ)) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [k]; omega)
  have hopen : IsOpen ((fun z ↦ e (h z, 0)) '' Ω) :=
    isOpen_image_of_continuousOn_injOn hΩ
      (e.continuous.comp_continuousOn (hc.prodMk continuousOn_const))
      fun a ha b hb hab ↦ hi ha hb (congrArg Prod.fst (e.injective hab))
  obtain ⟨z₀, hz₀⟩ := hne
  have hpre := hopen.preimage e.continuous
  have hmem : (h z₀, (0 : Fin k → ℝ)) ∈ e ⁻¹' ((fun z ↦ e (h z, 0)) '' Ω) := ⟨z₀, hz₀, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre _ hmem
  have hv : (h z₀, fun _ ↦ ε / 2) ∈ Metric.ball (h z₀, (0 : Fin k → ℝ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
    refine ⟨hε, (dist_pi_lt_iff hε).2 fun _ ↦ ?_⟩
    simp [abs_of_pos hε]
    linarith
  obtain ⟨w, -, hw⟩ := hball hv
  have := congrFun (congrArg Prod.snd (e.injective hw)) ⟨0, by simp [k]; omega⟩
  simp at this
  linarith

namespace IsPLChartOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} [NeZero n] {X U : Set E}
  {f : E → Fin n → ℝ} {x : E}

/-- A chart is continuous where it is defined. -/
theorem continuousOn (hf : IsPLChartOn n X U f) : ContinuousOn f (X ∩ U) :=
  hf.isPiecewiseAffineOn.1

/-- A chart is injective where it is defined. -/
theorem injOn (hf : IsPLChartOn n X U f) : InjOn f (X ∩ U) := fun a ha b hb h ↦
  congrArg Subtype.val (hf.isEmbedding.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)

/-- A chart takes values in the half-space. -/
theorem nonneg (hf : IsPLChartOn n X U f) (hx : x ∈ X ∩ U) : 0 ≤ f x 0 := by
  obtain ⟨W, -, hW⟩ := hf.exists_isOpen
  exact (hW.subset (mem_image_of_mem f hx)).2

/-- The inverse of a chart is continuous. -/
theorem continuousOn_invFunOn [Nonempty E] (hf : IsPLChartOn n X U f) :
    ContinuousOn (Function.invFunOn f (X ∩ U)) (f '' (X ∩ U)) := by
  let g : f '' (X ∩ U) → (X ∩ U : Set E) :=
    fun y ↦ ⟨Function.invFunOn f (X ∩ U) y, Function.invFunOn_mem y.2⟩
  have hg : Continuous g := hf.isEmbedding.continuous_iff.2 <|
    continuous_subtype_val.congr fun y ↦ (Function.invFunOn_eq y.2).symm
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hg)

/-- A chart restricts to a smaller open set. -/
theorem mono (hf : IsPLChartOn n X U f) {V : Set E} (hV : IsOpen V) (hVU : V ⊆ U) :
    IsPLChartOn n X V f where
  isOpen := hV
  isPiecewiseAffineOn := hf.isPiecewiseAffineOn.mono (inter_subset_inter_right X hVU)
  isEmbedding := hf.isEmbedding.comp (IsEmbedding.inclusion (inter_subset_inter_right X hVU))
  exists_isOpen := by
    obtain ⟨W, hW, hWeq⟩ := hf.exists_isOpen
    obtain ⟨O, hO, hOeq⟩ := hf.isEmbedding.isInducing.isOpen_iff.1
      (hV.preimage (continuous_subtype_val (p := (· ∈ X ∩ U))))
    refine ⟨W ∩ O, hW.inter hO, subset_antisymm ?_ ?_⟩
    · rintro _ ⟨y, ⟨hyX, hyV⟩, rfl⟩
      have := hWeq.subset (mem_image_of_mem f (⟨hyX, hVU hyV⟩ : y ∈ X ∩ U))
      exact ⟨⟨this.1, (hOeq.superset (show (⟨y, hyX, hVU hyV⟩ : (X ∩ U : Set E)) ∈ _ from hyV) :)⟩,
        this.2⟩
    · rintro z ⟨⟨hzW, hzO⟩, hz⟩
      obtain ⟨y, hy, rfl⟩ := hWeq.superset ⟨hzW, hz⟩
      have : (⟨y, hy⟩ : (X ∩ U : Set E)) ∈ (Subtype.val ⁻¹' V : Set _) := hOeq.subset hzO
      exact mem_image_of_mem f ⟨hy.1, this⟩

/-- An open subset of Euclidean space embedded continuously in the domain of a chart consists of
interior points and is open in the subset. -/
theorem openEmbedded (hf : IsPLChartOn n X U f) {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    {h : (Fin n → ℝ) → E} (hc : ContinuousOn h Ω) (hi : InjOn h Ω) (hm : MapsTo h Ω (X ∩ U))
    {z : Fin n → ℝ} (hz : z ∈ Ω) : 0 < f (h z) 0 ∧ h '' Ω ∈ 𝓝[X] h z := by
  have hopen : IsOpen ((f ∘ h) '' Ω) :=
    isOpen_image_of_continuousOn_injOn hΩ (hf.continuousOn.comp hc hm)
      (hf.injOn.comp hi hm)
  constructor
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ (mem_image_of_mem _ hz)
    obtain ⟨w, hw, hw'⟩ : f (h z) - Pi.single (0 : Fin n) (ε / 2) ∈ (f ∘ h) '' Ω := by
      refine hball ?_
      rw [Metric.mem_ball, Function.comp_apply, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        Pi.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    have h0 := hf.nonneg (hm hw)
    rw [show f (h w) = f (h z) - Pi.single (0 : Fin n) (ε / 2) from hw'] at h0
    simp at h0
    linarith
  · obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hf.continuousOn _ hopen
    have hzV : h z ∈ V :=
      (hVeq.subset (⟨mem_image_of_mem _ hz, hm hz⟩ : h z ∈ f ⁻¹' ((f ∘ h) '' Ω) ∩ (X ∩ U))).1
    refine Filter.mem_of_superset (inter_mem_nhdsWithin X
      ((hV.inter hf.isOpen).mem_nhds ⟨hzV, (hm hz).2⟩)) ?_
    rintro y ⟨hyX, hyV, hyU⟩
    obtain ⟨⟨w, hw, hwy⟩, -⟩ :=
      hVeq.superset (⟨hyV, hyX, hyU⟩ : y ∈ V ∩ (X ∩ U))
    exact ⟨w, hw, hf.injOn (hm hw) ⟨hyX, hyU⟩ hwy⟩

/-- A parametrised piece of the half-space through the value of a chart at a point pulls back to a
parametrised piece of the subset near that point. -/
theorem exists_param (hf : IsPLChartOn n X U f) {V : Set E} (hV : IsOpen V)
    (hx : x ∈ X ∩ U ∩ V) {Z : Type*} [TopologicalSpace Z] {c : Z → Fin n → ℝ} (hc : Continuous c)
    (hci : Function.Injective c) {G : Set Z} (hG : IsOpen G) {z₀ : Z} (hz₀ : z₀ ∈ G)
    (hcz : c z₀ = f x) (hpos : ∀ z ∈ G, 0 ≤ c z 0) :
    ∃ Ω, IsOpen Ω ∧ z₀ ∈ Ω ∧ Ω ⊆ G ∧ ∃ h : Z → E, ContinuousOn h Ω ∧ InjOn h Ω ∧
      MapsTo h Ω (X ∩ U ∩ V) ∧ h z₀ = x ∧ ∀ z ∈ Ω, f (h z) = c z := by
  have : Nonempty E := ⟨x⟩
  obtain ⟨W, hW, hWeq⟩ := hf.exists_isOpen
  let g := Function.invFunOn f (X ∩ U)
  let D := c ⁻¹' W ∩ G
  have hsub : MapsTo c D (f '' (X ∩ U)) := fun z hz ↦ hWeq.superset ⟨hz.1, hpos z hz.2⟩
  have hgc : ContinuousOn (g ∘ c) D := hf.continuousOn_invFunOn.comp hc.continuousOn hsub
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hgc V hV
  have hgx : g (c z₀) = x := by
    rw [hcz]
    exact hf.injOn (Function.invFunOn_mem (mem_image_of_mem f hx.1)) hx.1
      (Function.invFunOn_eq (mem_image_of_mem f hx.1))
  have hz₀D : z₀ ∈ D := ⟨show c z₀ ∈ W from hcz ▸ (hWeq.subset (mem_image_of_mem f hx.1)).1, hz₀⟩
  refine ⟨D ∩ O, ((hW.preimage hc).inter hG).inter hO, ⟨hz₀D, ?_⟩, fun z hz ↦ hz.1.2, g ∘ c,
    hgc.mono inter_subset_left, fun a ha b hb hab ↦ hci ?_,
    fun z hz ↦ ⟨Function.invFunOn_mem (hsub hz.1), (hOeq.superset ⟨hz.2, hz.1⟩).1⟩, hgx,
    fun z hz ↦ Function.invFunOn_eq (hsub hz.1)⟩
  · exact (hOeq.subset (⟨show g (c z₀) ∈ V from hgx.symm ▸ hx.2, hz₀D⟩ :
      z₀ ∈ g ∘ c ⁻¹' V ∩ D)).1
  · rw [← Function.invFunOn_eq (hsub ha.1), ← Function.invFunOn_eq (hsub hb.1)]
    exact congrArg f hab

/-- A point which one chart sends inside the half-space is sent inside by every chart. -/
theorem pos_of_pos (hf : IsPLChartOn n X U f) (hx : x ∈ X ∩ U) (h0 : 0 < f x 0) {V : Set E}
    {g : E → Fin n → ℝ} (hg : IsPLChartOn n X V g) (hxV : x ∈ V) : 0 < g x 0 := by
  obtain ⟨Ω, hΩ, hxΩ, -, h, hc, hi, hm, hh, -⟩ :=
    hf.exists_param hg.isOpen ⟨hx, hxV⟩ continuous_id Function.injective_id
      (isOpen_lt continuous_const (continuous_apply 0)) (z₀ := f x) h0 rfl
      fun z hz ↦ le_of_lt (show 0 < z 0 from hz)
  rw [← hh]
  exact (hg.openEmbedded hΩ hc hi (fun z hz ↦ ⟨(hm hz).1.1, (hm hz).2⟩) hxΩ).1

/-- Every neighbourhood of a point in the domain of a chart has points sent inside the
half-space. -/
theorem exists_pos_mem (hf : IsPLChartOn n X U f) {V : Set E} (hV : IsOpen V)
    (hx : x ∈ X ∩ U ∩ V) : ∃ y ∈ X ∩ U ∩ V, 0 < f y 0 := by
  obtain ⟨Ω, hΩ, hxΩ, -, h, -, -, hm, -, hval⟩ :=
    hf.exists_param hV hx (c := fun t : {y : Fin n → ℝ // 0 ≤ y 0} ↦ t.1) continuous_subtype_val
      Subtype.val_injective isOpen_univ (z₀ := ⟨f x, hf.nonneg hx.1⟩) trivial rfl fun z _ ↦ z.2
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hΩ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hxΩ
  have hy0 : 0 < (f x + Pi.single (0 : Fin n) (ε / 2) : Fin n → ℝ) 0 := by
    simp
    linarith [hf.nonneg hx.1]
  have hyO : (⟨_, hy0.le⟩ : {y : Fin n → ℝ // 0 ≤ y 0}) ∈ (Subtype.val ⁻¹' O : Set _) := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  exact ⟨_, hm hyO, by rw [hval _ hyO]; exact hy0⟩

/-- In the domain of a chart the boundary is where the first coordinate vanishes. -/
theorem mem_plBoundary_iff (hf : IsPLChartOn n X U f) (hx : x ∈ X ∩ U) :
    x ∈ plBoundary n X ↔ f x 0 = 0 := by
  refine ⟨?_, fun h ↦ ⟨hx.1, U, f, hf, hx.2, h⟩⟩
  rintro ⟨hxX, V, g, hg, hxV, hg0⟩
  refine le_antisymm (not_lt.1 fun h ↦ ?_) (hf.nonneg hx)
  exact (hf.pos_of_pos hx h hg hxV).ne' hg0

end IsPLChartOn

end Canon
