import Canon.Lemmas.Topology.Conical.Folds.Covers
import Canon.Lemmas.Topology.Conical.Folds.RayPoints
import Canon.Lemmas.Topology.Conical.Folds.Rays

/-!
# Open mapping cylinders are conical at a wall

The rays of an open mapping cylinder at a wall, with the points of the wall, parametrise a
neighbourhood of the wall by an open part of the basic `E × C(Λ)`.

## Main results

* `Topology.Fold.IsRays.isOpenEmbedding_wallBasic`: this parametrisation is an open embedding.
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace Topology.Fold

variable {n : ℕ} {V V' T Λ J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace T] [TopologicalSpace Λ]
  {X₀ A₀ : Set V'} {X₁ U A : Set V} {p : V → V'} {s₀ : Set ℤˣ} {δ₀ δ η : ℝ}
  {c₀ : EuclideanSpace ℝ (Fin n) × ℝ → V'} {φ₀ : V' → EuclideanSpace ℝ (Fin n) × ℝ}
  {C : J → Chart (EuclideanSpace ℝ (Fin n)) V} {Q : J → Set ℤˣ}
  {S : J → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ} {i₀ : X₀ → T}
  {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → T}
  {κ : (EuclideanSpace ℝ (Fin n) × ℝ) × Λ → T} {lab : ∀ j, labels (C j).sides (Q j) δ → Λ}
  {ver : s₀ → Λ} {γ : EuclideanSpace ℝ (Fin n) → T}

/-- The points of the basic that lie over the coordinates of size less than `η`. -/
def basicPart (n : ℕ) (Λ : Type) (η : ℝ) : Set (EuclideanSpace ℝ (Fin n) × OpenCone Λ) :=
  {z | ‖z.1‖ < η ∧ (OpenCone.radius z.2 : ℝ) < η}

theorem isOpen_basicPart : IsOpen (basicPart n Λ η) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd))
      continuous_const)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] in
/-- Every point of the link is a label or a vertex. -/
theorem IsRays.eq_lab_or_ver (h : IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver) (x : Λ) :
    (∃ j l, lab j l = x) ∨ ∃ σ, ver σ = x := by
  have hx := h.union_eq.ge (mem_univ x)
  simpa using hx

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] in
/-- The points of the basic on the rays with labels. -/
theorem IsRays.wallBasic_lab (h : IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver)
    {u : EuclideanSpace ℝ (Fin n)} {c : ℝ≥0} (hu : ‖u‖ < η) (hc : 0 < c) (hcη : (c : ℝ) < η) (j l) :
    ∃ h, wallBasic η γ κ (u, OpenCone.mk c (lab j l)) =
      i₁ ⟨ray (C j) (Q j) (S j) ((u, c), l), h⟩ := by
  have := h.lab_eq j l (unstretch η (u, c))
  rw [stretch_unstretch (x := (u, (c : ℝ))) hu (NNReal.coe_pos.2 hc) hcη] at this
  rwa [wallBasic_mk u hc]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] in
/-- The points of the basic on the rays of the vertices. -/
theorem IsRays.wallBasic_ver (h : IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver)
    {u : EuclideanSpace ℝ (Fin n)} {c : ℝ≥0} (hu : ‖u‖ < η) (hc : 0 < c) (hcη : (c : ℝ) < η) (σ) :
    ∃ h, wallBasic η γ κ (u, OpenCone.mk c (ver σ)) = i₀ ⟨c₀ (u, (σ.1 : ℤ) * c), h⟩ := by
  have := h.ver_eq σ (unstretch η (u, c))
  rw [stretch_unstretch (x := (u, (c : ℝ))) hu (NNReal.coe_pos.2 hc) hcη] at this
  rwa [wallBasic_mk u hc]

omit [NormedSpace ℝ V] [NormedSpace ℝ V'] in
/-- The parts `X₀` and `X₁ × (0, 1)` are disjoint. -/
theorem IsOpenCylinder.ne (hT : IsOpenCylinder X₀ X₁ U p i₀ i₁) (x z) : i₀ x ≠ i₁ z := fun h =>
  hT.range_eq.le ⟨x, rfl⟩ ⟨z, h.symm⟩

theorem IsBoxChart.injOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X A : Set V}
    {s : Set ℤˣ} {c : E × ℝ → V} {φ : V → E × ℝ} (h : IsBoxChart X A s δ c φ) :
    InjOn c (sideBox E s δ) :=
  (show LeftInvOn φ c _ from h.left_inv).injOn

/-- The points near the wall in the box of the target. -/
theorem IsPolarCover.mem_sideBox (hc : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ < η) {σ : ℤˣ} (hσ : σ ∈ s₀) {c : ℝ} (h₀ : 0 ≤ c)
    (hcη : c < η) : (u, (σ : ℤ) * c) ∈ sideBox _ s₀ δ₀ := by
  have := hc.lt.trans_le hc.isCover.le
  refine ⟨⟨hu.trans this, ?_⟩, OpenCone.mem_range_height_iff.2 ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [abs_of_nonneg h₀] using hcη.trans this
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hσ, h₀]

theorem IsPolarCover.zero_mem_sideBox (hc : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ < η) : (u, 0) ∈ sideBox _ s₀ δ₀ := by
  have := hc.lt.trans_le hc.isCover.le
  refine ⟨⟨hu.trans this, ?_⟩, OpenCone.apex, rfl⟩
  simpa using hc.pos.trans this

/-- The parametrisation by the basic is injective. -/
theorem IsRays.injOn_wallBasic (h : IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver)
    (hc : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η)
    (hT : IsOpenCylinder X₀ X₁ U p i₀ i₁) (hγ : ∀ u, ‖u‖ < η → ∃ h, γ u = i₀ ⟨c₀ (u, 0), h⟩) :
    InjOn (wallBasic η γ κ) (basicPart n Λ η) := by
  -- a point of the wall is not on a ray
  have key {u u' : EuclideanSpace ℝ (Fin n)} {c : ℝ≥0} {x : Λ} (hu : ‖u‖ < η) (hu' : ‖u'‖ < η)
      (hc0 : 0 < c) (hcη : (c : ℝ) < η) : γ u ≠ wallBasic η γ κ (u', OpenCone.mk c x) := by
    obtain ⟨h₀, e⟩ := hγ u hu
    rw [e]
    rcases h.eq_lab_or_ver x with ⟨j, l, rfl⟩ | ⟨σ, rfl⟩
    · obtain ⟨h', e'⟩ := h.wallBasic_lab (γ := γ) hu' hc0 hcη j l
      exact e' ▸ hT.ne _ _
    · obtain ⟨h', e'⟩ := h.wallBasic_ver (γ := γ) hu' hc0 hcη σ
      rw [e']
      intro he
      have he := hc.isCover.isBoxChart.injOn (hc.zero_mem_sideBox hu)
        (hc.mem_sideBox hu' σ.2 c.2 hcη) (congrArg Subtype.val (hT.injective he))
      simp [hc0.ne'] at he
  rintro ⟨u, a⟩ hz ⟨u', a'⟩ hz' he
  rcases OpenCone.eq_apex_or_eq_mk a with rfl | ⟨c, x, hc0, rfl⟩ <;>
    rcases OpenCone.eq_apex_or_eq_mk a' with rfl | ⟨c', x', hc0', rfl⟩
  · obtain ⟨h₀, e⟩ := hγ u hz.1
    obtain ⟨h₀', e'⟩ := hγ u' hz'.1
    have := congrArg Subtype.val (hT.injective (e.symm.trans (he.trans e')))
    have := hc.isCover.isBoxChart.injOn (hc.zero_mem_sideBox hz.1) (hc.zero_mem_sideBox hz'.1) this
    exact Prod.ext (congrArg Prod.fst this :) rfl
  · exact absurd he (key hz.1 hz'.1 hc0' hz'.2)
  · exact absurd he.symm (key hz'.1 hz.1 hc0 hz.2)
  · rw [wallBasic_mk u hc0, wallBasic_mk u' hc0'] at he
    have he := Prod.ext_iff.1 (h.isOpenEmbedding.injective he)
    have := congrArg (stretch η) he.1
    rw [stretch_unstretch (x := (u, (c : ℝ))) hz.1 (NNReal.coe_pos.2 hc0) hz.2,
      stretch_unstretch (x := (u', (c' : ℝ))) hz'.1 (NNReal.coe_pos.2 hc0') hz'.2] at this
    obtain ⟨rfl, hcc⟩ := Prod.ext_iff.1 this
    obtain rfl : c = c' := NNReal.coe_injective hcc
    obtain rfl : x = x' := he.2
    rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] in
/-- Off the cone-locus the parametrisation by the basic is a local homeomorphism. -/
theorem IsRays.map_nhds_mk (h : IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver)
    {u : EuclideanSpace ℝ (Fin n)} {c : ℝ≥0} (hu : ‖u‖ < η) (hc : 0 < c) (hcη : (c : ℝ) < η)
    (x : Λ) : map (wallBasic η γ κ) (𝓝 (u, OpenCone.mk c x)) =
      𝓝 (wallBasic η γ κ (u, OpenCone.mk c x)) := by
  refine le_antisymm ?_ ?_
  · let e : EuclideanSpace ℝ (Fin n) × Ioi (0 : ℝ≥0) × Λ → EuclideanSpace ℝ (Fin n) × OpenCone Λ :=
      Prod.map id fun q => OpenCone.mk q.1 q.2
    have he : IsOpenEmbedding e := IsOpenEmbedding.id.prodMap OpenCone.isOpenEmbedding_mk
    refine (he.continuousAt_iff (x := (u, ⟨c, hc⟩, x))).1 ?_
    have hw : wallBasic η γ κ ∘ e = fun q => κ (unstretch η (q.1, (q.2.1 : ℝ≥0)), q.2.2) :=
      funext fun q => wallBasic_mk q.1 q.2.1.2 q.2.2
    rw [hw]
    have hO : IsOpen {y : EuclideanSpace ℝ (Fin n) × ℝ | ‖y.1‖ < η ∧ 0 < y.2 ∧ y.2 < η} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).and
        ((isOpen_lt continuous_const continuous_snd).and
          (isOpen_lt continuous_snd continuous_const))
    have hs : ContinuousAt (unstretch η) (u, (c : ℝ)) :=
      contDiffOn_unstretch.continuousOn.continuousAt
        (hO.mem_nhds ⟨hu, NNReal.coe_pos.2 hc, hcη⟩)
    have hf : Continuous fun q : EuclideanSpace ℝ (Fin n) × Ioi (0 : ℝ≥0) × Λ =>
        (q.1, ((q.2.1 : ℝ≥0) : ℝ)) := by fun_prop
    have hx : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × Ioi (0 : ℝ≥0) × Λ =>
        (unstretch η (q.1, ((q.2.1 : ℝ≥0) : ℝ)), q.2.2)) (u, ⟨c, hc⟩, x) :=
      (hs.tendsto.comp (hf.tendsto (u, ⟨c, hc⟩, x))).prodMk_nhds
        (continuous_snd.comp continuous_snd).continuousAt
    exact h.isOpenEmbedding.continuous.continuousAt.comp hx
  · let g (q : (EuclideanSpace ℝ (Fin n) × ℝ) × Λ) : EuclideanSpace ℝ (Fin n) × OpenCone Λ :=
      ((stretch η q.1).1, OpenCone.mk (stretch η q.1).2.toNNReal q.2)
    have hη : 0 < η := (NNReal.coe_nonneg c).trans_lt hcη
    have hs := (contDiff_stretch (n := n) η).continuous
    have hg : Continuous g := by
      exact (hs.comp continuous_fst).fst.prodMk (OpenCone.continuous_mk.comp
        ((continuous_real_toNNReal.comp (hs.comp continuous_fst).snd).prodMk continuous_snd))
    have hgκ : wallBasic η γ κ ∘ g = κ := funext fun q => by
      have := stretch_mem hη q.1
      rw [Function.comp_apply, wallBasic_mk _ (Real.toNNReal_pos.2 this.2.1),
        Real.coe_toNNReal _ this.2.1.le]
      exact congrArg (fun w => κ (w, q.2)) (unstretch_stretch hη q.1)
    have hgx : g (unstretch η (u, c), x) = (u, OpenCone.mk c x) := by
      simp only [g, stretch_unstretch (x := (u, (c : ℝ))) hu (NNReal.coe_pos.2 hc) hcη,
        Real.toNNReal_coe]
    rw [wallBasic_mk u hc, ← h.isOpenEmbedding.map_nhds_eq, ← hgκ, ← map_map, hgκ]
    exact map_mono (hgx ▸ hg.tendsto _)

/-- The parametrisation by the basic is continuous at the cone-locus. -/
theorem IsRays.tendsto_apex (h : IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver)
    (hc : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η) (hT : IsOpenCylinder X₀ X₁ U p i₀ i₁)
    (hγ : ∀ u, ‖u‖ < η → ∃ h, γ u = i₀ ⟨c₀ (u, 0), h⟩) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ < η) : Tendsto (wallBasic η γ κ) (𝓝 (u, OpenCone.apex)) (𝓝 (γ u)) := by
  obtain ⟨h₀, e⟩ := hγ u hu
  rw [e]
  have hcont : ContinuousAt c₀ (u, 0) := hc.isCover.isBoxChart.contDiffOn.continuousOn.continuousAt
    ((isOpen_thinBox δ₀ δ₀).mem_nhds (hc.zero_mem_sideBox hu).1)
  refine (hT.hasBasis ⟨_, h₀⟩).tendsto_right_iff.2 fun O ⟨hO₁, hO₂⟩ => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds hO₁)
  have hm {u' : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hu' : dist u' u < ε) (hc : |c| < ε) :
      c₀ (u', c) ∈ O.1 := hball (by simpa [Prod.dist_eq] using ⟨hu', hc⟩)
  have hr : Continuous fun z : EuclideanSpace ℝ (Fin n) × OpenCone Λ =>
      (OpenCone.radius z.2 : ℝ) :=
    NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)
  have hη : 0 < η := (norm_nonneg u).trans_lt hu
  filter_upwards
    [(continuous_fst.tendsto (u, OpenCone.apex)).eventually (Metric.ball_mem_nhds u hε),
    isOpen_basicPart.mem_nhds (show (u, OpenCone.apex) ∈ basicPart n Λ η from ⟨hu, hη⟩),
    (hr.tendsto (u, OpenCone.apex)).eventually (Iio_mem_nhds (lt_min hε hO₂))]
  rintro ⟨u', a⟩ hz₁ ⟨hz₂, hz₃⟩ hz₄
  rcases OpenCone.eq_apex_or_eq_mk a with rfl | ⟨c, x, hc0, rfl⟩
  · obtain ⟨h', e'⟩ := hγ u' hz₂
    exact .inl ⟨_, hm hz₁ (by simpa using hε), e'.symm⟩
  · obtain ⟨hcε, hcO⟩ := lt_min_iff.1 (show (c : ℝ) < _ from hz₄)
    rcases h.eq_lab_or_ver x with ⟨j, l, rfl⟩ | ⟨σ, rfl⟩
    · obtain ⟨h', e'⟩ := h.wallBasic_lab (γ := γ) hz₂ hc0 hz₃ j l
      obtain ⟨r, hr, e₁, e₂⟩ := (hc.isPolar j).ray_eq l.2 hz₂ (NNReal.coe_pos.2 hc0) hz₃
      have hf := hc.isCover.isFoldChart j
      refine .inr ⟨_, ?_, e'.symm⟩
      change (ray _ _ _ _).1 ∈ U ∧ p (ray _ _ _ _).1 ∈ O.1 ∧ (ray _ _ _ _).2 < O.2
      rw [e₁]
      refine ⟨?_, (hf.map_eq _ hr).2 ▸ hm hz₁ ?_, ?_⟩
      · obtain ⟨W, -, hW⟩ := hf.isBoxChart.exists_isOpen
        exact (hW.ge ⟨_, hr, rfl⟩).1
      · exact ((hc.isPolar j).abs_height_le hf (NNReal.coe_pos.2 hc0) hr e₂).trans_lt hcε
      · exact (mul_le_of_le_one_right c.2 (speed_le_one _ _)).trans_lt hcO
    · obtain ⟨h', e'⟩ := h.wallBasic_ver (γ := γ) hz₂ hc0 hz₃ σ
      refine .inl ⟨_, hm hz₁ ?_, e'.symm⟩
      rcases Int.units_eq_one_or σ.1 with h | h <;> simpa [h] using hcε

/-- The parametrisation by the basic is open at the cone-locus. -/
theorem IsRays.le_map_nhds_apex [CompactSpace Λ] (h : IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver)
    (hc : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η) (hp : MapsTo p U X₀)
    (hT : IsOpenCylinder X₀ X₁ U p i₀ i₁) (hγ : ∀ u, ‖u‖ < η → ∃ h, γ u = i₀ ⟨c₀ (u, 0), h⟩)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ < η) :
    𝓝 (γ u) ≤ map (wallBasic η γ κ) (𝓝 (u, OpenCone.apex)) := by
  obtain ⟨h₀, e⟩ := hγ u hu
  rw [e]
  refine le_map fun N hN => ?_
  -- the neighbourhood contains the points of small radius
  obtain ⟨ε, ⟨hε, hεu⟩, hεN⟩ : ∃ ε : ℝ, (0 < ε ∧ ε ≤ η - ‖u‖) ∧
      ∀ u' a, dist u' u < ε → (OpenCone.radius a : ℝ) < ε → (u', a) ∈ N := by
    obtain ⟨W, hW, W', hW', hN'⟩ := mem_nhds_prod_iff.1 hN
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.mem_nhds_iff.1 hW
    obtain ⟨I, hI, hIW⟩ := OpenCone.tendsto_nhds_apex (f := id) (X := Λ) tendsto_comap hW'
    obtain ⟨ε₂, hε₂, h₂⟩ := Metric.mem_nhds_iff.1 hI
    refine ⟨min (min ε₁ ε₂) (η - ‖u‖), ⟨lt_min (lt_min hε₁ hε₂) (sub_pos.2 hu), min_le_right _ _⟩,
      fun u' a h₃ h₄ => hN' ⟨h₁ ?_, hIW (h₂ ?_)⟩⟩
    · exact h₃.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · simpa [NNReal.dist_eq] using h₄.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨O, hO, hO'⟩ := hc.isCover.isBoxChart.exists_isOpen_image
    (Metric.isOpen_ball (x := (u, (0 : ℝ))) (ε := ε / (3 + δ)))
  have hδ := hc.pos.trans hc.lt
  have hε' : 0 < ε / (3 + δ) := by positivity
  refine mem_of_superset ((hT.hasBasis ⟨_, h₀⟩).mem_of_mem (i := (O, ε / (3 + δ)))
    ⟨hO.mem_nhds (hO'.ge ⟨_, ⟨hc.zero_mem_sideBox hu, Metric.mem_ball_self hε'⟩, rfl⟩).2, hε'⟩) ?_
  have hlt : ε / (3 + δ) < ε := div_lt_self hε (by linarith)
  have hεη : ε ≤ η := hεu.trans (sub_le_self _ (norm_nonneg u))
  -- the points of the chart of the target
  have key (y : V') (hy : y ∈ X₀ ∩ O) : ∃ u' c, (u', c) ∈ sideBox _ s₀ δ₀ ∧ c₀ (u', c) = y ∧
      dist u' u < ε / (3 + δ) ∧ |c| < ε / (3 + δ) := by
    rw [hO'] at hy
    obtain ⟨⟨u', c⟩, ⟨h₁, h₂⟩, rfl⟩ := hy
    have h₂ := max_lt_iff.1 (show max (dist u' u) (dist c 0) < _ from h₂)
    exact ⟨u', c, h₁, rfl, h₂.1, by simpa using h₂.2⟩
  have hu' {u' : EuclideanSpace ℝ (Fin n)} (h : dist u' u < ε / (3 + δ)) : ‖u'‖ < η := by
    have := norm_le_norm_add_norm_sub' u' u
    rw [← dist_eq_norm] at this
    linarith
  rintro _ (⟨y, hy, rfl⟩ | ⟨z, ⟨hz₁, hz₂, hz₃⟩, rfl⟩)
  · obtain ⟨u', c, h₁, h₂, h₃, h₄⟩ := key y ⟨y.2, hy⟩
    rcases eq_or_ne c 0 with rfl | hc0
    · obtain ⟨h', e'⟩ := hγ u' (hu' h₃)
      exact ⟨(u', OpenCone.apex), hεN _ _ (h₃.trans hlt) (by simpa using hε),
        e'.trans (congrArg i₀ (Subtype.ext h₂))⟩
    · obtain ⟨σ, hσ, hσc⟩ := exists_pos_of_mem_sideBox h₁ hc0
      have hσ' : ((σ : ℤ) : ℝ) * |c| = c := by
        rcases Int.units_eq_one_or σ with rfl | rfl
        · simpa using (show 0 < c by simpa using hσc).le
        · rw [abs_of_neg (by simpa using hσc)]
          simp
      obtain ⟨h', e'⟩ := h.wallBasic_ver (γ := γ) (c := ⟨|c|, abs_nonneg c⟩) (hu' h₃)
        (abs_pos.2 hc0) ((h₄.trans hlt).trans_le hεη) ⟨σ, hσ⟩
      exact ⟨(u', OpenCone.mk ⟨|c|, abs_nonneg c⟩ (ver ⟨σ, hσ⟩)), hεN _ _ (h₃.trans hlt)
        (h₄.trans hlt), e'.trans (congrArg i₀ (Subtype.ext
          ((congrArg (fun c => c₀ (u', c)) hσ').trans h₂)))⟩
  · obtain ⟨u', c, h₁, h₂, h₃, h₄⟩ := key _ ⟨hp hz₁, hz₂⟩
    obtain ⟨j, ⟨u'', r⟩, hw, e''⟩ := hc.covers z.1.1 hz₁
      ⟨(u', c), ⟨⟨hu' h₃, (h₄.trans hlt).trans_le hεη⟩, h₁.2⟩, h₂⟩
    have hw : (u'', r) ∈ sideBox _ (C j).sides δ :=
      ⟨⟨hw.1.1.trans (half_lt_self hδ), hw.1.2.trans (half_lt_self hδ)⟩, hw.2⟩
    have hf := hc.isCover.isFoldChart j
    obtain ⟨h₅, h₆⟩ := hf.map_eq _ hw
    obtain ⟨rfl, h₇⟩ := Prod.mk.inj (hc.isCover.isBoxChart.injOn h₅ h₁
      (h₆.symm.trans ((congrArg p e'').trans h₂.symm)))
    have hz₃ : z.1.2 < ε / (3 + δ) := hz₃
    have hz₀ : 0 < z.1.2 := z.2.2.1
    have hsq : (2 + δ ^ 2) * z.1.2 ^ 2 + (C j).height (u'', r) ^ 2 < ε ^ 2 := by
      rw [h₇]
      have h₈ : z.1.2 ^ 2 < (ε / (3 + δ)) ^ 2 := pow_lt_pow_left₀ hz₃ hz₀.le two_ne_zero
      have h₉ : c ^ 2 < (ε / (3 + δ)) ^ 2 := sq_lt_sq' (abs_lt.1 h₄).1 (abs_lt.1 h₄).2
      have : ε ^ 2 = (3 + δ) ^ 2 * (ε / (3 + δ)) ^ 2 := by
        rw [← mul_pow, mul_div_cancel₀]
        positivity
      rw [this]
      nlinarith [sq_nonneg δ]
    obtain ⟨l, hl, ρ, hρ, hρη, hρ', -, e₁⟩ := (hc.isPolar j).exists_ray_eq hf hw (hu' h₃) hz₀
      (hsq.trans_le (pow_le_pow_left₀ hε.le hεη 2))
    obtain ⟨h', e'⟩ := h.wallBasic_lab (γ := γ) (c := ⟨ρ, hρ.le⟩) (hu' h₃) hρ hρη j ⟨l, hl⟩
    exact ⟨(u'', OpenCone.mk ⟨ρ, hρ.le⟩ (lab j ⟨l, hl⟩)), hεN _ _ (h₃.trans hlt)
      (lt_of_pow_lt_pow_left₀ 2 hε.le (hρ'.trans_lt hsq)), e'.trans (congrArg i₁ (Subtype.ext
        (e₁.trans (Prod.ext e'' rfl))))⟩

/-- **The basic at a wall.**  The parametrisation of an open mapping cylinder at a wall by the basic
is an open embedding. -/
theorem IsRays.isOpenEmbedding_wallBasic [CompactSpace Λ]
    (h : IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver)
    (hc : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η) (hp : MapsTo p U X₀)
    (hT : IsOpenCylinder X₀ X₁ U p i₀ i₁) (hγ : ∀ u, ‖u‖ < η → ∃ h, γ u = i₀ ⟨c₀ (u, 0), h⟩) :
    IsOpenEmbedding ((basicPart n Λ η).domRestrict (wallBasic η γ κ)) := by
  have key (z : basicPart n Λ η) :
      map ((basicPart n Λ η).domRestrict (wallBasic η γ κ)) (𝓝 z) = 𝓝 (wallBasic η γ κ z) := by
    rw [domRestrict_eq, ← map_map, isOpen_basicPart.isOpenEmbedding_subtypeVal.map_nhds_eq]
    obtain ⟨⟨u, a⟩, hu, ha⟩ := z
    rcases OpenCone.eq_apex_or_eq_mk a with rfl | ⟨c, x, hc0, rfl⟩
    · exact le_antisymm (h.tendsto_apex hc hT hγ hu) (h.le_map_nhds_apex hc hp hT hγ hu)
    · exact h.map_nhds_mk hu hc0 ha x
  exact .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun z => (key z).le)
    (injOn_iff_injective.1 (h.injOn_wallBasic hc hT hγ))
    (isOpenMap_iff_nhds_le.2 fun z => (key z).ge)

end Topology.Fold

end
