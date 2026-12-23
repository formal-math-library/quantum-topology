import Canon.Other.Proofs.Manifold.Surface.Marked
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# The order along the boundary of a marked surface has no cycles

A path that follows the induced orientation of the boundary and returns to its start covers the
whole boundary circle of its start. So on a circle with a marked point no point comes before
itself.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- In every chart the boundary lies on the line where the first coordinate vanishes. -/
lemma extChartAt_boundary_zero {p y : S.carrier} (hy : y ∈ (extChartAt (𝓡∂ 2) p).source)
    (hb : y ∈ S.boundary) : extChartAt (𝓡∂ 2) p y 0 = 0 := by
  have hsrc : y ∈ (chartAt (EuclideanHalfSpace 2) p).source := by simpa using hy
  set e := chartAt (EuclideanHalfSpace 2) p
  set z := extChartAt (𝓡∂ 2) p y
  have hz : 0 ≤ z 0 := by
    have : z ∈ range (𝓡∂ 2) := ⟨e y, rfl⟩
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  by_contra h
  refine ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint y).1 hb) ?_
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p) hsrc,
    mem_interior]
  refine ⟨(𝓡∂ 2).symm ⁻¹' e.target ∩ {v | 0 < v 0}, fun v hv => ?_,
    (e.open_target.preimage (𝓡∂ 2).continuous_symm).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)), ?_, lt_of_le_of_ne hz (Ne.symm h)⟩
  · rw [OpenPartialHomeomorph.extend_target]
    exact ⟨hv.1, by rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (show (0 : ℝ) < v 0 from hv.2)⟩
  · show (𝓡∂ 2).symm ((𝓡∂ 2) (e y)) ∈ e.target
    rw [(𝓡∂ 2).left_inv]
    exact e.map_source hsrc

/-- Two positive boundary vectors at one point point the same way. -/
lemma IsPositiveBoundaryVector.mul_pos {x : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : IsPositiveBoundaryVector x v) (hw : IsPositiveBoundaryVector x w) : 0 < v 1 * w 1 := by
  obtain ⟨-, hv0, f, hf, hfo, hfv⟩ := hv
  obtain ⟨-, hw0, g, hg, hgo, hgw⟩ := hw
  obtain ⟨r, hr, hrg⟩ :=
    ((ray_eq_iff hf hg).1 (hfo.trans hgo.symm)).exists_pos_left hf hg
  set h := f.domDomCongr (finCongr finrank_euclideanSpace_fin)
  have key : ∀ u : EuclideanSpace ℝ (Fin 2), u 0 = 0 →
      f (fun i => ![u, EuclideanSpace.single 0 1] (Fin.cast finrank_euclideanSpace_fin i)) =
        u 1 * h ![EuclideanSpace.single 1 1, EuclideanSpace.single 0 1] := by
    intro u hu
    have : u = u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hu]
    show h ![u, EuclideanSpace.single 0 1] = _
    conv_lhs => rw [this]
    rw [AlternatingMap.map_vecCons_smul]
    rfl
  rw [key v hv0] at hfv
  rw [← hrg, AlternatingMap.smul_apply, smul_eq_mul, key w hw0] at hgw
  have hw' := pos_of_mul_pos_right hgw hr.le
  rcases lt_trichotomy (h ![EuclideanSpace.single 1 1, EuclideanSpace.single 0 1]) 0 with
    e | e | e
  · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hfv e.le) (neg_of_mul_pos_left hw' e.le)
  · rw [e, mul_zero] at hfv; exact absurd hfv (lt_irrefl _)
  · exact _root_.mul_pos (pos_of_mul_pos_left hfv e.le) (pos_of_mul_pos_left hw' e.le)

/-- Near its time `u` the last chart coordinate along a smooth path changes at the rate of the
last component of the velocity. -/
lemma hasDerivAt_extChartAt {γ : ℝ → S.carrier} {u : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ u) :
    HasDerivAt (fun v => extChartAt (𝓡∂ 2) (γ u) (γ v) 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (mfderiv 𝓘(ℝ) (𝓡∂ 2) γ u (1 : ℝ))) u := by
  have h := ((hγ.mdifferentiableAt (by simp)).hasMFDerivAt).2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq,
    ] at h
  have h' := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp u
    (hasFDerivWithinAt_univ.1 h)
  exact h'.hasDerivAt

/-- A path along the boundary that arrives at `p` and leaves it, in the same direction, covers a
neighbourhood of `p` in the boundary. -/
lemma mem_nhdsWithin_boundary {γ : ℝ → S.carrier} {J : Set ℝ} {p : S.carrier} {a b d d' : ℝ}
    (hJ : ∀ v ∈ J, γ v ∈ S.boundary) (ha : γ a = p) (hb : γ b = p)
    (hda : HasDerivAt (fun v => extChartAt (𝓡∂ 2) p (γ v) 1) d a)
    (hdb : HasDerivAt (fun v => extChartAt (𝓡∂ 2) p (γ v) 1) d' b) (hd : 0 < d * d')
    (hra : ∀ᶠ v in 𝓝[≥] a, v ∈ J ∧ ContinuousAt γ v)
    (hlb : ∀ᶠ v in 𝓝[≤] b, v ∈ J ∧ ContinuousAt γ v) :
    γ '' J ∈ 𝓝[S.boundary] p := by
  set φ := extChartAt (𝓡∂ 2) p
  set g : ℝ → ℝ := fun v => φ (γ v) 1
  have hsa : φ.source ∈ 𝓝 (γ a) := by rw [ha]; exact extChartAt_source_mem_nhds p
  have hsb : φ.source ∈ 𝓝 (γ b) := by rw [hb]; exact extChartAt_source_mem_nhds p
  have hca : ContinuousAt γ a := (hra.self_of_nhdsWithin self_mem_Ici).2
  have hcb : ContinuousAt γ b := (hlb.self_of_nhdsWithin self_mem_Iic).2
  obtain ⟨a', ha', hA⟩ : ∃ a' > a, Icc a a' ⊆
      {v | (v ∈ J ∧ ContinuousAt γ v) ∧ γ v ∈ φ.source ∧ (v = a ∨ 0 < d * (g v - g a))} := by
    have h2 : ∀ᶠ v in 𝓝[≥] a, v = a ∨ 0 < d * (g v - g a) := by
      have := ((hasDerivAt_iff_tendsto_slope.1 hda).const_mul d).eventually
        (Ioi_mem_nhds (mul_self_pos.2 (left_ne_zero_of_mul hd.ne')))
      rw [eventually_nhdsWithin_iff] at this ⊢
      filter_upwards [this] with v hv hva
      rcases eq_or_lt_of_le (mem_Ici.1 hva) with e | e
      · exact .inl e.symm
      · right
        have h := hv e.ne'
        rw [slope_def_field] at h
        have : d * (g v - g a) = d * ((g v - g a) / (v - a)) * (v - a) := by
          field_simp [(sub_pos.2 e).ne']
        rw [this]
        exact _root_.mul_pos h (sub_pos.2 e)
    exact mem_nhdsGE_iff_exists_Icc_subset.1
      (hra.and (((hca.eventually_mem hsa).filter_mono nhdsWithin_le_nhds).and h2))
  obtain ⟨b', hb', hB⟩ : ∃ b' < b, Icc b' b ⊆
      {v | (v ∈ J ∧ ContinuousAt γ v) ∧ γ v ∈ φ.source ∧ (v = b ∨ d' * (g v - g b) < 0)} := by
    have h2 : ∀ᶠ v in 𝓝[≤] b, v = b ∨ d' * (g v - g b) < 0 := by
      have := ((hasDerivAt_iff_tendsto_slope.1 hdb).const_mul d').eventually
        (Ioi_mem_nhds (mul_self_pos.2 (right_ne_zero_of_mul hd.ne')))
      rw [eventually_nhdsWithin_iff] at this ⊢
      filter_upwards [this] with v hv hvb
      rcases eq_or_lt_of_le (mem_Iic.1 hvb) with e | e
      · exact .inl e
      · right
        have h := hv e.ne
        rw [slope_def_field] at h
        have : d' * (g v - g b) = d' * ((g v - g b) / (v - b)) * (v - b) := by
          field_simp [(sub_neg.2 e).ne]
        rw [this]
        exact mul_neg_of_pos_of_neg h (sub_neg.2 e)
    exact mem_nhdsLE_iff_exists_Icc_subset.1
      (hlb.and (((hcb.eventually_mem hsb).filter_mono nhdsWithin_le_nhds).and h2))
  have hpos : 0 < d * (g a' - g a) := ((hA (right_mem_Icc.2 ha'.le)).2.2).resolve_left ha'.ne'
  have hneg : d' * (g b' - g b) < 0 := ((hB (left_mem_Icc.2 hb'.le)).2.2).resolve_left hb'.ne
  have hab : g b = g a := by show φ (γ b) 1 = φ (γ a) 1; rw [ha, hb]
  have hcont : ∀ v, ContinuousAt γ v → γ v ∈ φ.source → ContinuousAt g v := fun v hv hvs =>
    ((PiLp.continuous_apply 2 _ 1).continuousAt.comp
      (continuousAt_extChartAt' (I := 𝓡∂ 2) hvs)).comp hv
  have hnear : uIcc (g a) (g a') ∪ uIcc (g b') (g b) ∈ 𝓝 (g a) := by
    rw [hab] at hneg ⊢
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have x1 : g a < g a' := sub_pos.1 (pos_of_mul_pos_right hpos h1.le)
      have x2 : g b' < g a := sub_neg.1 (neg_of_mul_neg_right hneg h2.le)
      rw [uIcc_of_le x1.le, uIcc_of_le x2.le, union_comm, Icc_union_Icc_eq_Icc x2.le x1.le]
      exact Icc_mem_nhds x2 x1
    · have x1 : g a' < g a := sub_neg.1 (neg_of_mul_pos_right hpos h1.le)
      have x2 : g a < g b' := sub_pos.1 (by nlinarith)
      rw [uIcc_of_ge x1.le, uIcc_of_ge x2.le, Icc_union_Icc_eq_Icc x1.le x2.le]
      exact Icc_mem_nhds x1 x2
  have himg : ∀ r ∈ uIcc (g a) (g a') ∪ uIcc (g b') (g b),
      ∃ v ∈ J, γ v ∈ φ.source ∧ g v = r := by
    rintro r (hr | hr)
    · obtain ⟨v, hv, e⟩ := intermediate_value_uIcc (f := g) (a := a) (b := a')
        (fun v hv => (hcont v (hA (uIcc_of_le ha'.le ▸ hv)).1.2
          (hA (uIcc_of_le ha'.le ▸ hv)).2.1).continuousWithinAt) hr
      have hm := hA (uIcc_of_le ha'.le ▸ hv)
      exact ⟨v, hm.1.1, hm.2.1, e⟩
    · obtain ⟨v, hv, e⟩ := intermediate_value_uIcc (f := g) (a := b') (b := b)
        (fun v hv => (hcont v (hB (uIcc_of_le hb'.le ▸ hv)).1.2
          (hB (uIcc_of_le hb'.le ▸ hv)).2.1).continuousWithinAt) hr
      have hm := hB (uIcc_of_le hb'.le ▸ hv)
      exact ⟨v, hm.1.1, hm.2.1, e⟩
  have hmem : ∀ᶠ y in 𝓝 p, y ∈ φ.source ∧
      φ y 1 ∈ uIcc (g a) (g a') ∪ uIcc (g b') (g b) := by
    refine Filter.Eventually.and (extChartAt_source_mem_nhds p) ?_
    refine ((PiLp.continuous_apply 2 _ 1).continuousAt.comp
      (continuousAt_extChartAt (I := 𝓡∂ 2) p)).preimage_mem_nhds ?_
    show _ ∈ 𝓝 (φ p 1)
    rw [show φ p 1 = g a by show _ = φ (γ a) 1; rw [ha]]
    exact hnear
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [hmem] with y hy hyb
  obtain ⟨v, hvJ, hvs, hv⟩ := himg _ hy.2
  refine ⟨v, hvJ, φ.injOn hvs hy.1 ?_⟩
  ext i
  fin_cases i
  · exact (extChartAt_boundary_zero hvs (hJ v hvJ)).trans
      (extChartAt_boundary_zero hy.1 hyb).symm
  · exact hv

/-- On a boundary circle with a marked point two points do not come before each other. -/
theorem not_boundaryPrecedes_symm {x y : S.carrier}
    (hx : ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x) (hxy : BoundaryPrecedes x y) :
    ¬ BoundaryPrecedes y x := by
  rintro ⟨γ₂, s₂, t₂, hsm₂, hs₂, hst₂, ht₂, hγs₂, hγt₂, hγ₂⟩
  obtain ⟨γ₁, s₁, t₁, hsm₁, hs₁, hst₁, ht₁, hγs₁, hγt₁, hγ₁⟩ := hxy
  obtain ⟨m, hm, hmC⟩ := hx
  set γ : ℝ → S.carrier := fun v => if v < 1 then γ₁ v else γ₂ (v - 1)
  set J := Icc s₁ t₁ ∪ Icc (s₂ + 1) (t₂ + 1)
  have hd : ∀ u ∈ J, γ u ∉ S.marked ∧ ContinuousAt γ u ∧ ∃ d : EuclideanSpace ℝ (Fin 2),
      IsPositiveBoundaryVector (γ u) d ∧
        ∀ p, γ u = p → HasDerivAt (fun v => extChartAt (𝓡∂ 2) p (γ v) 1) (d 1) u := by
    rintro u (hu | hu)
    · have hI : u ∈ Ioo (0 : ℝ) 1 := ⟨hs₁.trans_le hu.1, hu.2.trans_lt ht₁⟩
      have he : γ =ᶠ[𝓝 u] γ₁ := by
        filter_upwards [Iio_mem_nhds hI.2] with v hv
        exact if_pos hv
      have hat := hsm₁.contMDiffAt (Ioo_mem_nhds hI.1 hI.2)
      rw [he.self_of_nhds]
      refine ⟨(hγ₁ u hI).1, hat.continuousAt.congr he.symm, _, (hγ₁ u hI).2, ?_⟩
      rintro _ rfl
      exact (hasDerivAt_extChartAt hat).congr_of_eventuallyEq
        (he.mono fun v hv => by simp only [hv])
    · have hI : u - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have he : γ =ᶠ[𝓝 u] fun v => γ₂ (v - 1) := by
        filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < u by linarith [hI.1])] with v hv
        exact if_neg (not_lt.2 (le_of_lt hv))
      have hat := hsm₂.contMDiffAt (Ioo_mem_nhds hI.1 hI.2)
      rw [he.self_of_nhds]
      refine ⟨(hγ₂ _ hI).1, ?_, _, (hγ₂ _ hI).2, ?_⟩
      · exact (hat.continuousAt.comp (f := fun v => v - 1)
          (continuous_id.sub continuous_const).continuousAt).congr he.symm
      · rintro _ rfl
        have h := (hasDerivAt_extChartAt hat).comp u ((hasDerivAt_id' u).sub_const 1)
        rw [mul_one] at h
        exact h.congr_of_eventuallyEq (he.mono fun v hv => by simp only [hv, Function.comp_apply])
  have hJ : ∀ v ∈ J, γ v ∈ S.boundary := fun v hv => by
    obtain ⟨-, -, d, hd, -⟩ := hd v hv
    exact hd.1
  have hcont : ∀ v ∈ J, ContinuousAt γ v := fun v hv => (hd v hv).2.1
  set K := γ '' J
  have hKc : IsClosed K := ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
    fun v hv => (hcont v hv).continuousWithinAt).isClosed
  have key : ∀ p a b, γ a = p → γ b = p → a ∈ J → b ∈ J → (∀ᶠ v in 𝓝[≥] a, v ∈ J) →
      (∀ᶠ v in 𝓝[≤] b, v ∈ J) → K ∈ 𝓝[S.boundary] p := by
    intro p a b ha hb haJ hbJ hra hlb
    obtain ⟨-, -, d, hd₁, hd₂⟩ := hd a haJ
    obtain ⟨-, -, d', hd₁', hd₂'⟩ := hd b hbJ
    exact mem_nhdsWithin_boundary hJ ha hb (hd₂ p ha) (hd₂' p hb)
      ((ha ▸ hd₁).mul_pos (hb ▸ hd₁')) (hra.mono fun v hv => ⟨hv, hcont v hv⟩)
      (hlb.mono fun v hv => ⟨hv, hcont v hv⟩)
  have e₁ : ∀ v ∈ Icc s₁ t₁, γ v = γ₁ v := fun v hv => if_pos (hv.2.trans_lt ht₁)
  have e₂ : ∀ v ∈ Icc s₂ t₂, γ (v + 1) = γ₂ v := fun v hv => by
    show ite _ _ _ = _
    rw [if_neg (by linarith [hv.1]), add_sub_cancel_right]
  have ms₁ : s₁ ∈ Icc s₁ t₁ := left_mem_Icc.2 hst₁.le
  have mt₁ : t₁ ∈ Icc s₁ t₁ := right_mem_Icc.2 hst₁.le
  have ms₂ : s₂ + 1 ∈ Icc (s₂ + 1) (t₂ + 1) := left_mem_Icc.2 (by linarith)
  have mt₂ : t₂ + 1 ∈ Icc (s₂ + 1) (t₂ + 1) := right_mem_Icc.2 (by linarith)
  have hKx : K ∈ 𝓝[S.boundary] x := key x s₁ (t₂ + 1) ((e₁ _ ms₁).trans hγs₁)
    ((e₂ _ (right_mem_Icc.2 hst₂.le)).trans hγt₂) (.inl ms₁) (.inr mt₂)
    (mem_of_superset (Icc_mem_nhdsGE hst₁) fun v hv => .inl hv)
    (mem_of_superset (Icc_mem_nhdsLE (by linarith)) fun v hv => .inr hv)
  have hKy : K ∈ 𝓝[S.boundary] y := key y (s₂ + 1) t₁
    ((e₂ _ (left_mem_Icc.2 hst₂.le)).trans hγs₂) ((e₁ _ mt₁).trans hγt₁) (.inr ms₂) (.inl mt₁)
    (mem_of_superset (Icc_mem_nhdsGE (by linarith)) fun v hv => .inr hv)
    (mem_of_superset (Icc_mem_nhdsLE hst₁) fun v hv => .inl hv)
  have hopen : ∀ z ∈ K, K ∈ 𝓝[S.boundary] z := by
    rintro _ ⟨v, hv | hv, rfl⟩
    · rcases eq_or_lt_of_le hv.1 with e | e
      · rwa [← e, e₁ _ ms₁, hγs₁]
      rcases eq_or_lt_of_le hv.2 with e' | e'
      · rwa [e', e₁ _ mt₁, hγt₁]
      exact key _ v v rfl rfl (.inl hv) (.inl hv)
        (nhdsWithin_le_nhds (mem_of_superset (Icc_mem_nhds e e') fun w hw => .inl hw))
        (nhdsWithin_le_nhds (mem_of_superset (Icc_mem_nhds e e') fun w hw => .inl hw))
    · rcases eq_or_lt_of_le hv.1 with e | e
      · rwa [← e, e₂ _ (left_mem_Icc.2 hst₂.le), hγs₂]
      rcases eq_or_lt_of_le hv.2 with e' | e'
      · rwa [e', e₂ _ (right_mem_Icc.2 hst₂.le), hγt₂]
      exact key _ v v rfl rfl (.inr hv) (.inr hv)
        (nhdsWithin_le_nhds (mem_of_superset (Icc_mem_nhds e e') fun w hw => .inr hw))
        (nhdsWithin_le_nhds (mem_of_superset (Icc_mem_nhds e e') fun w hw => .inr hw))
  have hxK : x ∈ K := ⟨s₁, .inl ms₁, (e₁ _ ms₁).trans hγs₁⟩
  have hU : ∀ z ∈ K, z ∈ _root_.interior (K ∪ S.boundaryᶜ) := fun z hz =>
    mem_interior_iff_mem_nhds.2 (by
      filter_upwards [mem_nhdsWithin_iff_eventually.1 (hopen z hz)] with w hw
      exact (em (w ∈ S.boundary)).imp hw id)
  have hxb : x ∈ S.boundary := (e₁ _ ms₁).trans hγs₁ ▸ hJ s₁ (.inl ms₁)
  have hmK : m ∉ K := fun ⟨u, hu, e⟩ => (hd u hu).1 (e ▸ hm)
  obtain ⟨z, hzC, hzU, hzK⟩ := isPreconnected_connectedComponentIn
    (_root_.interior (K ∪ S.boundaryᶜ)) Kᶜ isOpen_interior hKc.isOpen_compl
    (fun z _ => (em (z ∈ K)).imp (hU z) id)
    ⟨x, mem_connectedComponentIn hxb, hU x hxK⟩ ⟨m, hmC, hmK⟩
  rcases interior_subset hzU with h | h
  exacts [hzK h, h (connectedComponentIn_subset _ _ hzC)]

/-- On a boundary circle with a marked point no point comes before itself. -/
theorem not_boundaryPrecedes_self {x : S.carrier}
    (hx : ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x) : ¬ BoundaryPrecedes x x :=
  fun h => not_boundaryPrecedes_symm hx h h

end Canon.MarkedSurface

end
