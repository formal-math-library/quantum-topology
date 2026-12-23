/-
Embeddings of half-open cylinders that are straight near finitely many lines have products above
them.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.InstantonFloer.SurfaceOrientation
import Canon.Lemmas.FurtherTheorems.AlexanderNorm.Proofs.FibreSurface
import Canon.Lemmas.Topology.EndProduct.HoledRest
import Canon.Lemmas.Topology.EndProduct.Proofs.Sphere
import Canon.Lemmas.Topology.EndProduct.Proofs.Surface

/-!
# Products above embeddings of half-open cylinders that are straight near some lines

An embedding of half-open cylinders on planar surfaces keeps finitely many lines and is straight
near them.  Above it there is a product that is vertical near these lines: holes are cut around
them, and the product over the surface with holes has the vertical one as its side.

## Main results

* `EndProduct.exists_isManifold_of_rOrientation`: surfaces with boundary are smooth.
* `EndProduct.exists_isProductAbove_holed`: the product over the surface with holes.
* `EndProduct.exists_isProductAbove_of_marked`: the product over the whole surface.
-/

open Set Function Topology TopManifold
open scoped Manifold ContDiff unitInterval

namespace EndProduct

/-- **Surfaces with boundary are smooth**: a compact connected topological surface with nonempty
boundary and orientable interior has a smooth structure. -/
theorem exists_isManifold_of_rOrientation {F : Type} [TopologicalSpace F] [CompactSpace F]
    [ConnectedSpace F] (hF : IsTopologicalManifold 2 F) (hb : (TopManifold.boundary 2 F).Nonempty)
    (μ : ROrientation ℤ 2 ↥(TopManifold.boundary 2 F)ᶜ) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) F, IsManifold (𝓡∂ 2) ∞ F := by
  have := hF.t2Space
  obtain ⟨b, hb⟩ := hb
  have hj := GluedCopies.isGlued_quotient
    (isClosed_boundary_of_forall_exists_chart hF.exists_halfSpace_chart)
  obtain ⟨h₁, h₂, hcov, h₁₂⟩ := id hj
  obtain ⟨ρ, -⟩ := ROrientation.exists_of_glued hF.exists_halfSpace_chart h₁ h₂ hcov h₁₂
    (h₁.continuous.comp continuous_subtype_val) (h₁.injective.comp Subtype.val_injective)
    (h₂.continuous.comp continuous_subtype_val) (h₂.injective.comp Subtype.val_injective) μ
  have : ConnectedSpace (Quotient (GluedCopies.setoid (TopManifold.boundary 2 F))) :=
    connectedSpace_iff_univ.2 (hcov ▸ IsConnected.union
      ⟨_, mem_range_self b, b, ((h₁₂ _ _).2 ⟨rfl, hb⟩).symm⟩
      (isConnected_range h₁.continuous) (isConnected_range h₂.continuous))
  obtain ⟨G, hG⟩ := NormalSurfaces.Conjugacy.exists_isOfType_of_rOrientation
    (isClosedManifold_of_glued hF h₁ h₂ hcov h₁₂) ρ
  obtain ⟨k, c, hinj, hdisj, hc⟩ := FurtherTheorems.AlexanderNorm.exists_circles_boundary hF
  obtain ⟨-, -, P, Φ, -⟩ := NormalSurfaces.Conjugacy.exists_smoothModel hF hj hG c hinj hdisj hc
  have hΦ := Φ.symm.isLocalHomeomorph
  exact ⟨hΦ.pullbackChartedSpace, hΦ.isManifold_pullbackChartedSpace (𝓡∂ 2) ∞⟩

variable {ι P Q : Type} [TopologicalSpace ι] [Finite ι] [DiscreteTopology ι] [TopologicalSpace P]
  [CompactSpace P] [ConnectedSpace P] [TopologicalSpace Q] [CompactSpace Q] [ConnectedSpace Q]
  {k : Q × Ioo (0 : ℝ) 2 → P × Ioc (0 : ℝ) 1} {φ : ι × EuclideanSpace ℝ (Fin 2) → P}
  {ψ : ι × EuclideanSpace ℝ (Fin 2) → Q} {r : Ioo (0 : ℝ) 1} {Φ₀ : P × I → P × Ioc (0 : ℝ) 1}

/-- **Above a half-open cylinder on a planar surface there is a product** over the surface with
holes around the straight lines. -/
theorem exists_isProductAbove_holed (hP : IsTopologicalManifold 2 P)
    (hQ : IsTopologicalManifold 2 Q)
    {f : ↥(TopManifold.boundary 2 P)ᶜ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : IsOpenEmbedding f)
    {g : ↥(TopManifold.boundary 2 Q)ᶜ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hg : IsOpenEmbedding g) (hk : IsOpenEmbedding k) (hj : IsEndEmbedding (k ∘ inclusion))
    (h : IsStraightNear (k ∘ inclusion) φ ψ r)
    (hb : (TopManifold.boundary 2 (holed φ)).Nonempty)
    (h₀ : IsProductAbove (k ∘ inclusion) (TopManifold.boundary 2 P ∪ φ '' {p | ‖p.2‖ = 1}) Φ₀) :
    ∃ Φ, IsProductAbove (k ∘ inclusion) (holed φ) Φ ∧
      ∀ x ∈ TopManifold.boundary 2 P ∪ φ '' {p | ‖p.2‖ = 1}, ∀ t, Φ (x, t) = Φ₀ (x, t) := by
  have := hP.t2Space
  have := hQ.t2Space
  have hφ := h.isOpenEmbedding
  have hψ := h.isOpenEmbedding_below
  obtain ⟨hP', hPb⟩ := isTopologicalManifold_holed hP hφ
  obtain ⟨hQ', hQb⟩ := isTopologicalManifold_holed hQ hψ
  obtain ⟨hX, hbd⟩ := isTopologicalManifold_holedRest hP hQ hk hj h
  have := compactSpace_holedRest hj hφ
  have := connectedSpace_holed hP hφ
  have := connectedSpace_holed hQ hψ
  have : CompactSpace (holed φ) := isCompact_iff_compactSpace.1 (isClosed_holed hφ).isCompact
  have : CompactSpace (holed ψ) := isCompact_iff_compactSpace.1 (isClosed_holed hψ).isCompact
  obtain ⟨⟨e₀, he₀⟩, e₁, he₁⟩ := exists_homotopyEquiv_holedRest hj h
  have hψj := hj.fst_apply_one_mem_iff hφ h.mem_image_iff h.apply_one
  have hr : ∀ p : holedRest (k ∘ inclusion) φ,
      p.1 ∈ range (fun y => (e₁ y).1) ↔ (p.1.1.1, p.1.2) ∈ range (k ∘ inclusion) := fun p => by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨_, (he₁ y).symm.trans (congrArg (Prod.map Subtype.val id) hy)⟩
    · intro hp
      obtain ⟨y, hy⟩ := exists_apply_one_eq p.2 hp
      have hyψ : y ∈ holed ψ := fun h' => p.1.1.2 (by
        have h1 := (hψj _ y).2 h'
        rwa [hy] at h1)
      have h1 := (he₁ ⟨y, hyψ⟩).trans hy
      exact ⟨⟨y, hyψ⟩, Prod.ext (Subtype.ext (congrArg Prod.fst h1 :)) (congrArg Prod.snd h1 :)⟩
  have hiQ : ∀ y, (e₁ y).1.1 ∈ TopManifold.boundary 2 (holed φ) ↔
      y ∈ TopManifold.boundary 2 (holed ψ) := fun y => by
    have h1 : (e₁ y).1.1.1 = _ := congrArg Prod.fst (he₁ y)
    rw [hPb, hQb, h1]
    exact or_congr ((or_iff_left (hj.lt_one _).ne).symm.trans (fst_mem_boundary_or_iff hP hQ hk _))
      (hψj _ y)
  have hbQ : (TopManifold.boundary 2 (holed ψ)).Nonempty := by
    obtain ⟨b, hb⟩ := hb
    rcases (hPb b).1 hb with hb | ⟨p, hp, -⟩
    · obtain ⟨ε, hε, hεj⟩ := hj.exists_mem_range
      obtain ⟨q, hq⟩ := hεj (b, ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _⟩)
        ((min_le_left _ _).trans_lt (half_lt_self hε))
      have hqb := (fst_mem_boundary_or_iff hP hQ hk (inclusion q)).1
        (.inl (by rwa [show k (inclusion q) = _ from hq]))
      have hqh : q.1 ∈ holed ψ := fun ⟨p, _, e⟩ => apply_notMem_boundary hψ p (e ▸ hqb)
      exact ⟨⟨q.1, hqh⟩, (hQb _).2 (.inl hqb)⟩
    · exact ⟨⟨ψ p, (apply_mem_holed hψ.injective p).2 (show ‖p.2‖ = 1 from hp).ge⟩,
        (hQb _).2 (.inr ⟨p, hp, rfl⟩)⟩
  -- the smooth structures
  obtain ⟨ν⟩ := InstantonFloer.nonempty_rOrientation_sphere
  obtain ⟨f', hf'⟩ := exists_isOpenEmbedding_compl_boundary_holed hP hφ
  obtain ⟨g', hg'⟩ := exists_isOpenEmbedding_compl_boundary_holed hQ hψ
  obtain ⟨μ, -⟩ := ROrientation.exists_map_eq _ (hf.comp hf') ν
  obtain ⟨μ', -⟩ := ROrientation.exists_map_eq _ (hg.comp hg') ν
  obtain ⟨_, _⟩ := exists_isManifold_of_rOrientation hP' hb μ
  obtain ⟨_, _⟩ := exists_isManifold_of_rOrientation hQ' hbQ μ'
  -- the side
  obtain ⟨s, hs, hsΦ, hsr, hs₀, hs₁, -⟩ := h₀.exists_side
  rw [boundary_eq_modelBoundary] at hb
  simp only [boundary_eq_modelBoundary (X := holed φ), boundary_eq_modelBoundary (X := holed ψ)]
    at hPb hiQ hbd
  have hA : ∀ x ∈ TopManifold.boundary 2 P ∪ φ '' {p | ‖p.2‖ = 1}, x ∈ holed φ := by
    rintro _ (hx | ⟨p, hp, rfl⟩)
    · exact fun ⟨p, _, e⟩ => apply_notMem_boundary hφ p (e ▸ hx)
    · exact (apply_mem_holed hφ.injective p).2 (show ‖p.2‖ = 1 from hp).ge
  let s' : C(↥((𝓡∂ 2).boundary (holed φ)) × I, holedRest (k ∘ inclusion) φ) :=
    ⟨fun q => ⟨(⟨(s (⟨q.1.1, (hPb _).1 q.1.2⟩, q.2)).1.1, hA _ ((hsr _).1 (mem_range_self _))⟩,
      (s (⟨q.1.1, (hPb _).1 q.1.2⟩, q.2)).1.2), (s (⟨q.1.1, (hPb _).1 q.1.2⟩, q.2)).2⟩, by fun_prop⟩
  have hs' : Injective s' := fun q q' e => by
    have h1 : s (⟨q.1.1, (hPb _).1 q.1.2⟩, q.2) = s (⟨q'.1.1, (hPb _).1 q'.1.2⟩, q'.2) :=
      Subtype.ext (congrArg (fun p => (p.1.1.1, p.1.2)) e)
    have h2 := Prod.ext_iff.1 (hs h1)
    exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Subtype.val h2.1 :))) h2.2
  have hs'r : ∀ p, p ∈ range s' ↔ p.1.1 ∈ (𝓡∂ 2).boundary (holed φ) := fun p => by
    constructor
    · rintro ⟨q, rfl⟩
      exact (hPb _).2 ((hsr _).1 (mem_range_self _))
    · intro hp
      obtain ⟨⟨x, t⟩, hx⟩ := (hsr ⟨(p.1.1.1, p.1.2), p.2⟩).2 ((hPb _).1 hp)
      refine ⟨(⟨⟨x, hA _ x.2⟩, (hPb _).2 x.2⟩, t), Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)⟩
      · exact congrArg (fun p => p.1.1) hx
      · exact congrArg (fun p => p.1.2) hx
  have hs'₀ : ∀ x, s' (x, 0) = e₀ x := fun x => by
    have h1 : (s (⟨x.1, (hPb _).1 x.2⟩, 0)).1 = (x.1.1, ⟨1, one_pos, le_rfl⟩) := by
      rw [hsΦ, unitInterval.symm_zero]
      exact h₀.apply_one _ ((hPb _).1 x.2)
    refine Subtype.ext (Eq.trans ?_ (he₀ x).symm)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (congrArg Prod.snd h1 :)
  have hU : holedRest (k ∘ inclusion) φ \ range (fun y => (e₁ y).1) =
      {p | (p.1.1, p.2) ∈ range (k ∘ inclusion)}ᶜ := by
    ext p
    exact ⟨fun h h' => h.2 ((hr ⟨p, h.1⟩).2 h'), fun h =>
      ⟨compl_range_subset_rest h, fun h' => h ((hr ⟨p, compl_range_subset_rest h⟩).1 h')⟩⟩
  have hc : IsPreconnected (holedRest (k ∘ inclusion) φ \ range (fun y => (e₁ y).1))ᶜ := by
    rw [hU, compl_compl]
    refine isPreconnected_range_holed hj h (isPreconnected_compl_finite hQ (Finite.image _ ?_))
    exact (finite_univ.prod (finite_singleton 0)).subset fun p hp => ⟨trivial, hp⟩
  obtain ⟨ε, hε, hεj⟩ := hj.exists_mem_range
  have hi : Injective fun y => (e₁ y).1 := fun y z e => by
    have h1 := (he₁ y).symm.trans ((congrArg (fun p => (p.1.1, p.2)) e).trans (he₁ z))
    exact Subtype.ext (congrArg Prod.fst (hj.isClosedEmbedding.injective h1) :)
  have hlt : ∀ y, ((e₁ y).1.2 : ℝ) < 1 := fun y => by
    have h1 := congrArg (fun p => (p.2 : ℝ)) (he₁ y)
    exact h1.trans_lt (hj.lt_one _)
  have ho : IsOpen (holedRest (k ∘ inclusion) φ \ range (fun y => (e₁ y).1)) := by
    rw [hU]
    exact (hj.isClosedEmbedding.isClosed_range.preimage (by fun_prop)).isOpen_compl
  obtain ⟨H, hH₀, hH₁, hHs⟩ := exists_homeomorph_prod hb hX hi hlt hiQ
    (fun p => by rw [hbd, hr]) ho hc hε
    (fun p hp => hU ▸ fun h => h (hεj (p.1.1, p.2) hp)) e₀ he₀ e₁
    (fun y => rfl) s' hs' hs'r hs'₀ (fun q => (hr _).trans (hs₁ _))
  classical
  let Φ : P × I → P × Ioc (0 : ℝ) 1 := fun q => if hq : q.1 ∈ holed φ then
    ((H (⟨q.1, hq⟩, σ q.2)).1.1.1, (H (⟨q.1, hq⟩, σ q.2)).1.2) else Φ₀ q
  have hΦ : ∀ (x : holed φ) t, Φ (x, t) = ((H (x, σ t)).1.1.1, (H (x, σ t)).1.2) :=
    fun x t => dif_pos x.2
  refine ⟨Φ, isProductAbove_of_homeomorph_holedRest hj H hH₀ (fun p => (hH₁ p).trans (hr p)) hΦ,
    fun x hx t => ?_⟩
  have h1 := hHs ⟨⟨x, hA x hx⟩, (hPb _).2 hx⟩ (σ t)
  rw [hΦ ⟨x, hA x hx⟩, h1]
  have h2 := hsΦ (⟨x, hx⟩, σ t)
  rwa [unitInterval.symm_symm] at h2

omit [ConnectedSpace P] in
/-- A compact surface without boundary that embeds in the sphere is the sphere. -/
theorem nonempty_homeomorph_sphere [Nonempty P] (hb : TopManifold.boundary 2 P = ∅)
    {f : ↥(TopManifold.boundary 2 P)ᶜ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : IsOpenEmbedding f) : Nonempty (P ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let e : P ≃ₜ ↥(TopManifold.boundary 2 P)ᶜ :=
    (Homeomorph.Set.univ P).symm.trans (Homeomorph.setCongr (by rw [hb, compl_empty]))
  have hF : IsOpenEmbedding (f ∘ e) := hf.comp e.isOpenEmbedding
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  exact ⟨hF.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 (IsClopen.eq_univ
    ⟨(isCompact_range hF.continuous).isClosed, hF.isOpen_range⟩ (range_nonempty _)))⟩

omit [Finite ι] [DiscreteTopology ι] [TopologicalSpace ι] in
/-- **Above a half-open cylinder on a planar surface there is a product**, with given values on the
side over the boundary, which is vertical near finitely many lines where the embedding is
straight. -/
theorem exists_isProductAbove_of_marked (hP : IsTopologicalManifold 2 P)
    (hQ : IsTopologicalManifold 2 Q)
    {f : ↥(TopManifold.boundary 2 P)ᶜ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : IsOpenEmbedding f)
    {g : ↥(TopManifold.boundary 2 Q)ᶜ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hg : IsOpenEmbedding g) (hk : IsOpenEmbedding k) (hj : IsEndEmbedding (k ∘ inclusion))
    (h₀ : IsProductAbove (k ∘ inclusion) (TopManifold.boundary 2 P) Φ₀) {B : Set P} {B' : Set Q}
    (hB : B.Finite) (hBb : Disjoint B (TopManifold.boundary 2 P))
    (hkB : ∀ q, (k q).1 ∈ B ↔ q.1 ∈ B') {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, ∀ t : Ioc (0 : ℝ) 1,
      (y, t) ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r) :
    ∃ Φ, IsProductAbove (k ∘ inclusion) univ Φ ∧
      (∀ x ∈ TopManifold.boundary 2 P, ∀ t, Φ (x, t) = Φ₀ (x, t)) ∧
      ∀ x ∈ B, ∀ᶠ y in 𝓝 x, ∀ t, (Φ (y, t)).1 = y ∧ ((Φ (y, t)).2 : ℝ) = r + (1 - r) * t := by
  have := hP.t2Space
  have := hQ.t2Space
  by_cases hne : (TopManifold.boundary 2 P ∪ B).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty, union_empty_iff] at hne
    obtain ⟨hPb, rfl⟩ := hne
    have hQb : TopManifold.boundary 2 Q = ∅ := eq_empty_of_forall_notMem fun y hy => by
      have h := (fst_mem_boundary_or_iff hP hQ hk (inclusion (y, ⟨1, one_pos, le_rfl⟩))).2 hy
      rw [hPb] at h
      exact h.elim id (hj.lt_one (y, ⟨1, one_pos, le_rfl⟩)).ne
    obtain ⟨eP⟩ := nonempty_homeomorph_sphere hPb hf
    obtain ⟨eQ⟩ := nonempty_homeomorph_sphere hQb hg
    obtain ⟨Φ, hΦ⟩ := exists_isProductAbove_of_sphere eP eQ hk hj
    exact ⟨Φ, hΦ, by simp [hPb], by simp⟩
  have : Finite B := hB
  let r' : Ioo (0 : ℝ) 1 := ⟨r, hr⟩
  obtain ⟨φ, hφ, hφ0, hφV⟩ := exists_discs hP hB hBb hs
  have hφB : φ '' {p | p.2 = 0} = B := by
    ext x
    refine ⟨?_, fun hx => ⟨(⟨x, hx⟩, 0), rfl, hφ0 _⟩⟩
    rintro ⟨⟨b, v⟩, rfl, rfl⟩
    rw [hφ0]
    exact b.2
  obtain ⟨ψ, h⟩ := hj.exists_isStraightNear (r := r') hφ (fun p t => hφV (mem_range_self p) t)
    (C := B') fun q => by rw [hφB]; exact hkB _
  obtain ⟨hP', hPb⟩ := isTopologicalManifold_holed hP hφ
  have hb : (TopManifold.boundary 2 (holed φ)).Nonempty := by
    obtain ⟨x, hx | hx⟩ := hne
    · exact ⟨⟨x, fun ⟨p, _, e⟩ => apply_notMem_boundary hφ p (e ▸ hx)⟩, (hPb _).2 (.inl hx)⟩
    · have h1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
      exact ⟨⟨φ (⟨x, hx⟩, EuclideanSpace.single 0 1), (apply_mem_holed hφ.injective _).2 h1.ge⟩,
        (hPb _).2 (.inr ⟨(⟨x, hx⟩, EuclideanSpace.single 0 1), h1, rfl⟩)⟩
  -- the vertical product over the discs
  classical
  let v : P × I → P × Ioc (0 : ℝ) 1 := fun q =>
    (q.1, heightBetween ⟨r, hr.1, hr.2.le⟩ ⟨1, one_pos, le_rfl⟩ q.2)
  have hc1 : IsClosed (φ '' {p | ‖p.2‖ ≤ 1}) := isClosed_image_norm_le hφ.continuous
  have h10 : φ '' {p | ‖p.2‖ ≤ 1} ∩ holed φ = φ '' {p | ‖p.2‖ = 1} := by
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      exact ⟨p, le_antisymm hp ((apply_mem_holed hφ.injective p).1 hx), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, (show ‖p.2‖ = 1 from hp).le, rfl⟩,
        (apply_mem_holed hφ.injective p).2 (show ‖p.2‖ = 1 from hp).ge⟩
  have hc0 : IsClosed (φ '' {p | ‖p.2‖ = 1}) := h10 ▸ hc1.inter (isClosed_holed hφ)
  have hcb := isClosed_boundary_of_forall_exists_chart hP.exists_halfSpace_chart
  have hd : ∀ x ∈ TopManifold.boundary 2 P, x ∉ range φ := fun x hx ⟨p, e⟩ =>
    apply_notMem_boundary hφ p (e ▸ hx)
  let Φ₁ : P × I → P × Ioc (0 : ℝ) 1 := fun q =>
    if q.1 ∈ TopManifold.boundary 2 P then Φ₀ q else v q
  have h₁ : IsProductAbove (k ∘ inclusion)
      (TopManifold.boundary 2 P ∪ φ '' {p | ‖p.2‖ = 1}) Φ₁ := by
    refine IsProductAbove.union (h₀.congr fun q hq => (if_pos hq.1).symm)
      (h.isProductAbove hj (image_subset_range _ _) fun x hx t => if_neg fun h' =>
        hd x h' (image_subset_range _ _ hx)) hcb hc0 fun x hx t h' =>
        absurd ?_ (hd (Φ₁ (x, t)).1 ?_)
    · exact image_subset_range _ _ h'
    · rw [show Φ₁ (x, t) = Φ₀ (x, t) from if_pos hx]
      exact (h₀.image_eq.le (mem_image_of_mem Φ₀ ⟨hx, trivial⟩)).1.1
  obtain ⟨Φ₂, h₂, h₂₁⟩ := exists_isProductAbove_holed hP hQ hf hg hk hj h hb h₁
  let Φ : P × I → P × Ioc (0 : ℝ) 1 := fun q => if q.1 ∈ φ '' {p | ‖p.2‖ ≤ 1} then v q else Φ₂ q
  have hΦ : ∀ x ∈ φ '' {p | ‖p.2‖ ≤ 1}, ∀ t, Φ (x, t) = v (x, t) := fun x hx t => if_pos hx
  have h₃ : IsProductAbove (k ∘ inclusion) (φ '' {p | ‖p.2‖ ≤ 1}) Φ :=
    h.isProductAbove hj (image_subset_range _ _) hΦ
  have h₄ : IsProductAbove (k ∘ inclusion) (holed φ) Φ := h₂.congr fun q hq => by
    by_cases hq1 : q.1 ∈ φ '' {p | ‖p.2‖ ≤ 1}
    · have hq0 : q.1 ∈ φ '' {p | ‖p.2‖ = 1} := h10 ▸ ⟨hq1, hq.1⟩
      exact (h₂₁ q.1 (.inr hq0) q.2).trans ((if_neg fun h' => hd _ h'
        (image_subset_range _ _ hq0)).trans (hΦ q.1 hq1 q.2).symm)
    · exact (if_neg hq1).symm
  have h₅ := IsProductAbove.union h₄ h₃ (isClosed_holed hφ) hc1 fun x hx t hx' => by
    have hxt : (x, t) ∈ holed φ ×ˢ (univ : Set I) := ⟨hx, trivial⟩
    have h0 := h₄.image_eq.le (mem_image_of_mem Φ hxt)
    have h1 : Φ (x, t) ∈ Φ '' ((φ '' {p | ‖p.2‖ ≤ 1}) ×ˢ univ) := by
      rw [h₃.image_eq]
      exact ⟨⟨hx', trivial⟩, h0.2⟩
    obtain ⟨⟨c, s⟩, ⟨hc, -⟩, e⟩ := h1
    have hc' : c ∈ holed φ := by
      have h2 := h0.1.1
      rwa [← e, hΦ c hc] at h2
    have h2 : c = x := congrArg Prod.fst (h₄.injOn ⟨hc', trivial⟩ hxt e)
    exact h2 ▸ hc
  refine ⟨Φ, ?_, fun x hx t => ?_, fun x hx => ?_⟩
  · convert h₅ using 1
    refine (eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => ?_).symm
    obtain ⟨p, hp, rfl⟩ := not_not.1 hx
    exact ⟨p, (show ‖p.2‖ < 1 from hp).le, rfl⟩
  · exact (if_neg fun h' => hd x hx (image_subset_range _ _ h')).trans
      ((h₂₁ x (.inl hx) t).trans (if_pos hx))
  · have h1 : φ '' {p | ‖p.2‖ < 1} ∈ 𝓝 x :=
      (hφ.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
        ⟨(⟨x, hx⟩, 0), by simp, hφ0 _⟩
    filter_upwards [h1] with y ⟨p, hp, e⟩ t
    rw [hΦ y ⟨p, (show ‖p.2‖ < 1 from hp).le, e⟩]
    refine ⟨rfl, ?_⟩
    simp only [v, heightBetween, smul_eq_mul]
    ring

end EndProduct
