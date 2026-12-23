/-
Colourings of a cone tiling with a given even set of edges as boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.ConeParity

/-!
# Colourings with prescribed boundary

A finite set of edges of a cone tiling with an even number of edges at each vertex bounds a
colouring of the triangles: the parity of the cones over its edges from a generic vector `q`
that contain a generic vector of the triangle changes at exactly the edges of the set.

## Main results

* `LowDimensionalTopology.Polyhedron.IsConeTiling.exists_colouring`
-/

open Set Topology MeasureTheory

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {α : Type*}

/-- A point of the open edge whose planes through `q` avoid finitely many given vectors. -/
theorem exists_pos_notMem_span {q x y : E3} (hxy : LinearIndependent ℝ ![x, y])
    (hq : q ∉ Submodule.span ℝ ({x, y} : Set E3)) (G : Finset E3) :
    ∃ r : ℝ, 0 < r ∧ ∀ g ∈ G, x + r • y ∉ Submodule.span ℝ ({q, g} : Set E3) := by
  have hsub : ∀ g, {r : ℝ | x + r • y ∈ Submodule.span ℝ ({q, g} : Set E3)}.Subsingleton := by
    intro g r hr r' hr'
    by_contra hne
    set W := Submodule.span ℝ ({q, g} : Set E3)
    have hy : y ∈ W := by
      have := W.smul_mem (r - r')⁻¹ (W.sub_mem hr hr')
      rwa [add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 hne)] at this
    have hx : x ∈ W := by simpa using W.sub_mem hr (W.smul_mem r hy)
    obtain ⟨a₁, a₂, ha⟩ := Submodule.mem_span_pair.1 hx
    obtain ⟨b₁, b₂, hb⟩ := Submodule.mem_span_pair.1 hy
    have hc : b₂ • x + -a₂ • y = (a₁ * b₂ - a₂ * b₁) • q := by
      rw [← ha, ← hb]
      module
    rcases eq_or_ne (a₁ * b₂ - a₂ * b₁) 0 with h0 | h0
    · rw [h0, zero_smul] at hc
      obtain ⟨hb₂, ha₂⟩ := LinearIndependent.pair_iff.1 hxy _ _ hc
      rw [neg_eq_zero] at ha₂
      rw [ha₂, zero_smul, add_zero] at ha
      rcases eq_or_ne a₁ 0 with h1 | h1
      · rw [h1, zero_smul] at ha
        exact (hxy.ne_zero 0) (by simp [← ha])
      · exact hq (Submodule.mem_span_pair.2 ⟨a₁⁻¹, 0, by
          rw [← ha, zero_smul, add_zero, inv_smul_smul₀ h1]⟩)
    · refine hq ?_
      rw [← inv_smul_smul₀ h0 q, ← hc]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_pair.2 ⟨_, _, rfl⟩)
  obtain ⟨r, hr, hr'⟩ := ((Ioi_infinite (0 : ℝ)).sdiff
    (G.finite_toSet.biUnion fun g _ => (hsub g).finite)).nonempty
  exact ⟨r, hr, fun g hg hmem => hr' (mem_iUnion₂.2 ⟨g, hg, hmem⟩)⟩

namespace IsConeTiling

variable {v : α → E3} {Ω : Set E3} {T : Set (Finset α)} [DecidableEq α]

/-- The planes of the other sides of a triangle avoid the open edge. -/
theorem notMem_span_erase (h : IsConeTiling v Ω T) {t e : Finset α} (ht : t ∈ T) (het : e ⊆ t)
    {m : E3} (hm : m ∈ openCone v e) {x : α} (hx : x ∈ e) :
    m ∉ Submodule.span ℝ (v '' ((t.erase x : Finset α) : Set α)) := by
  obtain ⟨w, hw, he⟩ := hm
  intro hmem
  have h1 : m - ∑ y ∈ e.erase x, w y • v y ∈
      Submodule.span ℝ (v '' ((t.erase x : Finset α) : Set α)) :=
    Submodule.sub_mem _ hmem (Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨y, Finset.mem_coe.2 (Finset.erase_subset_erase x het hy), rfl⟩))
  rw [he, ← Finset.add_sum_erase _ _ hx, add_sub_cancel_right] at h1
  have h2 := Submodule.smul_mem _ (w x)⁻¹ h1
  rw [inv_smul_smul₀ (hw x hx).ne', Finset.coe_erase] at h2
  exact linearIndepOn_iff_notMem_span.1 (h.linearIndepOn t ht) x (Finset.mem_coe.2 (het hx)) h2

/-- A point of an open edge is met by the cones of only the two triangles at the edge. -/
theorem eq_or_eq_of_mem_coneHull (h : IsConeTiling v Ω T) {t t' t'' e : Finset α} (ht : t ∈ T)
    (ht' : t' ∈ T) (hne : t ≠ t') (het : e ⊆ t) (het' : e ⊆ t') (hcard : e.card = 2)
    (ht'' : t'' ∈ T) {m : E3} (hm : m ∈ openCone v e) (hmem : m ∈ coneHull v t'') :
    t'' = t ∨ t'' = t' := by
  obtain ⟨w, hw, he⟩ := hm
  obtain ⟨w', hw', he'⟩ := hmem
  have hsub : e ⊆ t'' := fun x hx =>
    (h.subset_of_mem_openCone ht ht'' het hw hw' (he.symm.trans he') x hx).1
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc⟩ : ∃ c, t \ e = {c} := Finset.card_eq_one.1
    (by rw [Finset.card_sdiff_of_subset het, h.card_eq t ht, hcard])
  have hct : c ∈ t := (Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)).1
  have hce : t.erase c = e := by
    rw [Finset.erase_eq, ← hc, Finset.sdiff_sdiff_eq_self het]
  obtain ⟨t₁, -, huniq⟩ := h.existsUnique_other ht hct
  exact hcon.2 ((huniq t'' ⟨ht'', hcon.1, hce ▸ hsub⟩).trans
    (huniq t' ⟨ht', hne.symm, hce ▸ het'⟩).symm)

/-- Just to either side of a point of an open edge, in a direction `q` out of its plane, lie the
interiors of the two triangles at the edge. -/
theorem eventually_mem_openCone (h : IsConeTiling v Ω T) {t t' e : Finset α} (ht : t ∈ T)
    (ht' : t' ∈ T) (hne : t ≠ t') (het : e ⊆ t) (het' : e ⊆ t') (hcard : e.card = 2) {m q : E3}
    (hm : m ∈ openCone v e) (hq : q ∉ Submodule.span ℝ (v '' (e : Set α))) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), m + r • q ∈ openCone v t ∪ openCone v t' := by
  classical
  have hmspan : m ∈ Submodule.span ℝ (v '' (e : Set α)) := by
    obtain ⟨w, -, he⟩ := hm
    rw [he]
    exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨y, hy, rfl⟩)
  obtain ⟨x₀, hx₀⟩ : e.Nonempty := Finset.card_pos.1 (by omega)
  have hm0 : m ≠ 0 := fun h0 =>
    h.notMem_span_erase ht het hm hx₀ (by rw [h0]; exact Submodule.zero_mem _)
  have hmΩ : m ∈ Ω := by
    refine h.mem_of_mem_coneHull ht ?_ hm0
    obtain ⟨w, hw, he⟩ := hm
    refine ⟨fun x => if x ∈ e then w x else 0, fun x _ => ?_, ?_⟩
    · show (0 : ℝ) ≤ if x ∈ e then w x else 0
      split_ifs with hx
      exacts [(hw x hx).le, le_rfl]
    · rw [he, ← Finset.sum_subset het fun x _ hx => by simp [hx]]
      exact Finset.sum_congr rfl fun x hx => by simp [hx]
  obtain ⟨U, hU, -, hUm⟩ := h.exists_nhds_coneHull hmΩ
  have hlim : Filter.Tendsto (fun r : ℝ => m + r • q) (𝓝[≠] 0) (𝓝 m) :=
    (Continuous.tendsto' (by fun_prop) 0 m (by simp)).mono_left nhdsWithin_le_nhds
  have hT : ∀ t'' ∈ ({t, t'} : Finset (Finset α)), t'' ∈ T ∧ e ⊆ t'' := fun t'' ht'' => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht''
    rcases ht'' with rfl | rfl
    exacts [⟨ht, het⟩, ⟨ht', het'⟩]
  have hside : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ t'' ∈ ({t, t'} : Finset (Finset α)), ∀ x ∈ e,
      m + r • q ∉ Submodule.span ℝ (v '' ((t''.erase x : Finset α) : Set α)) :=
    (Filter.eventually_all_finset _).2 fun t'' ht'' => (Filter.eventually_all_finset _).2
      fun x hx => hlim.eventually_mem
          ((Submodule.closed_of_finiteDimensional _).isOpen_compl.mem_nhds
        (h.notMem_span_erase (hT t'' ht'').1 (hT t'' ht'').2 hm hx))
  have hr0 : ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hlim.eventually_mem hU, hlim.eventually_mem (h.isOpen.mem_nhds hmΩ), hside, hr0]
    with r hrU hrΩ hrside hr
  obtain ⟨t'', ht'', hmem⟩ := h.exists_mem_coneHull _ hrΩ
  have htt := h.eq_or_eq_of_mem_coneHull ht ht' hne het het' hcard ht'' hm
    (hUm t'' ht'' ⟨_, hmem, hrU⟩)
  have hin : t'' ∈ ({t, t'} : Finset (Finset α)) := by simpa using htt
  obtain ⟨w, hw, he⟩ := hmem
  have hw' : ∀ x ∈ t'', 0 < w x := fun x hx => (hw x hx).lt_of_ne fun h0 => by
    have hspan : m + r • q ∈
        Submodule.span ℝ (v '' ((t''.erase x : Finset α) : Set α)) := by
      rw [he, ← Finset.add_sum_erase _ _ hx, ← h0, zero_smul, zero_add]
      exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨y, Finset.mem_coe.2 hy, rfl⟩)
    by_cases hxe : x ∈ e
    · exact hrside t'' hin x hxe hspan
    · have he' : t''.erase x = e := (Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.2 ⟨(hT t'' hin).2, hxe⟩)
        (by rw [Finset.card_erase_of_mem hx, h.card_eq t'' ht'', hcard])).symm
      rw [he'] at hspan
      have := Submodule.smul_mem _ r⁻¹ (Submodule.sub_mem _ hspan hmspan)
      rw [add_sub_cancel_left, inv_smul_smul₀ hr] at this
      exact hq this
  rcases htt with rfl | rfl
  exacts [Or.inl ⟨w, hw', he⟩, Or.inr ⟨w, hw', he⟩]

/-- The cone from `q` over another edge contains both or neither of two points next to a point of
an open edge. -/
theorem eventually_joinCone_iff (h : IsConeTiling v Ω T) {t t₀ e e' : Finset α} (ht : t ∈ T)
    (ht₀ : t₀ ∈ T) (het : e ⊆ t) (het₀ : e' ⊆ t₀) (hcard : e.card = 2) (hcard' : e'.card = 2)
    (hne : e' ≠ e) {m q : E3} (hm : m ∈ openCone v e)
    (hq : q ∉ Submodule.span ℝ (v '' (e' : Set α)))
    (hoff : ∀ x ∈ e', m ∉ Submodule.span ℝ ({q, v x} : Set E3)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), (m + r • q ∈ joinCone q v e' ↔ m ∈ joinCone q v e') := by
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.1 hcard'
  rw [Finset.coe_pair, image_pair] at hq
  obtain ⟨F, G, H, hrep, huniq⟩ := exists_coord (h.linearIndependent_edge ht₀ hcd het₀) hq
  have hG : G m ≠ 0 := fun h0 => hoff d (by simp) (Submodule.mem_span_pair.2
    ⟨F m, H m, by conv_rhs => rw [hrep m, h0, zero_smul, add_zero]⟩)
  have hH : H m ≠ 0 := fun h0 => hoff c (by simp) (Submodule.mem_span_pair.2
    ⟨F m, G m, by conv_rhs => rw [hrep m, h0, zero_smul, add_zero]⟩)
  have hF : 0 < G m → 0 < H m → F m ≠ 0 := by
    intro hg hh h0
    obtain ⟨w, hw, he⟩ := hm
    have key := h.subset_of_mem_openCone ht ht₀ het hw
      (w' := fun x => if x = c then G m else if x = d then H m else 0)
      (fun x _ => ite_nonneg hg.le (ite_nonneg hh.le le_rfl)) (by
        rw [← he, ← Finset.sum_subset het₀ fun x _ hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [hx.1, hx.2], Finset.sum_pair hcd]
        simp only [if_true, if_neg hcd.symm]
        conv_lhs => rw [hrep m, h0, zero_smul, zero_add])
    refine hne (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
      (by rw [hcard, Finset.card_pair hcd])).symm
    by_contra hxe
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxe
    have := (key x hx).2
    simp only [if_neg hxe.1, if_neg hxe.2] at this
    linarith [hw x hx]
  have hlim : Filter.Tendsto (fun r : ℝ => m + r • q) (𝓝 0) (𝓝 m) :=
    Continuous.tendsto' (by fun_prop) 0 m (by simp)
  have hc : ∀ L : E3 →ₗ[ℝ] ℝ, Filter.Tendsto (fun r : ℝ => L (m + r • q)) (𝓝 0) (𝓝 (L m)) :=
    fun L => (L.continuous_of_finiteDimensional.tendsto m).comp hlim
  simp only [mem_joinCone_pair v hcd hrep huniq]
  rcases hG.lt_or_gt with hg | hg
  · filter_upwards [(hc G).eventually (Iio_mem_nhds hg)] with r hr
    constructor <;> rintro ⟨-, h2, -⟩ <;> linarith [show G (m + r • q) < 0 from hr]
  rcases hH.lt_or_gt with hh | hh
  · filter_upwards [(hc H).eventually (Iio_mem_nhds hh)] with r hr
    constructor <;> rintro ⟨-, -, h3⟩ <;> linarith [show H (m + r • q) < 0 from hr]
  rcases (hF hg hh).lt_or_gt with hf | hf
  · filter_upwards [(hc F).eventually (Iio_mem_nhds hf)] with r hr
    constructor <;> rintro ⟨h1, -, -⟩ <;> linarith [show F (m + r • q) < 0 from hr]
  · filter_upwards [(hc F).eventually (Ioi_mem_nhds hf), (hc G).eventually (Ioi_mem_nhds hg),
      (hc H).eventually (Ioi_mem_nhds hh)] with r h1 h2 h3
    exact iff_of_true ⟨h1, h2, h3⟩ ⟨hf, hg, hh⟩

/-- **Colourings with prescribed boundary.**  A finite set of edges with an even number of edges
at each vertex is the set of edges across which some colouring of the triangles changes. -/
theorem exists_colouring (h : IsConeTiling v Ω T) (z : Finset (Finset α))
    (hz : ∀ e ∈ z, e.card = 2 ∧ ∃ t ∈ T, e ⊆ t)
    (heven : ∀ x, Even (z.filter (x ∈ ·)).card) :
    ∃ X : Finset α → ZMod 2, ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → ∀ e, e ⊆ t → e ⊆ t' → e.card = 2 →
      X t + X t' = if e ∈ z then 1 else 0 := by
  classical
  set S₀ : Set (Submodule ℝ E3) :=
    ⋃ t ∈ T, ⋃ p ∈ (t ×ˢ t : Finset (α × α)), {Submodule.span ℝ ({v p.1, v p.2} : Set E3)}
  have hS₀ : S₀.Countable := h.countable.biUnion fun t _ =>
    (Finset.countable_toSet _).biUnion fun _ _ => countable_singleton _
  obtain ⟨q, -, hq⟩ := exists_notMem_of_countable isOpen_univ univ_nonempty hS₀ fun W hW => by
    simp only [S₀, mem_iUnion, mem_singleton_iff] at hW
    obtain ⟨_, _, _, _, rfl⟩ := hW
    exact span_pair_ne_top _ _
  have hqe : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, q ∉ Submodule.span ℝ ({v a, v b} : Set E3) :=
    fun t ht a ha b hb => hq _ (by
      simp only [S₀, mem_iUnion, mem_singleton_iff]
      exact ⟨t, ht, (a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩)
  have hqz : ∀ e ∈ z, q ∉ Submodule.span ℝ (v '' (e : Set α)) := fun e he => by
    obtain ⟨hcard, t, ht, het⟩ := hz e he
    obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 hcard
    rw [Finset.coe_pair, image_pair]
    exact hqe t ht a (het (by simp)) b (het (by simp))
  set V₀ : Finset E3 := insert q ((z.biUnion id).image v)
  have hV₀ : ∀ {e}, e ∈ z → ∀ {x}, x ∈ e → v x ∈ V₀ := fun {e} he {x} hx =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_biUnion.2 ⟨e, he, hx⟩))
  have hgood : ∀ t ∈ T, ∃ g ∈ openCone v t, ∀ x ∈ V₀,
      g ∉ Submodule.span ℝ ({q, x} : Set E3) := by
    intro t ht
    obtain ⟨g, hg, hg'⟩ := exists_notMem_of_countable (h.isOpen_openCone ht)
      (openCone_nonempty v t) (S := (fun x => Submodule.span ℝ ({q, x} : Set E3)) '' V₀)
      (V₀.countable_toSet.image _) (forall_mem_image.2 fun x _ => span_pair_ne_top q x)
    exact ⟨g, hg, fun x hx => hg' _ (mem_image_of_mem _ hx)⟩
  choose! g hg hg' using hgood
  refine ⟨fun t => coneCount q v z (g t), fun t ht t' ht' hne e het het' hcard => ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
  have hxy := h.linearIndependent_edge ht hab het
  have hqab := hqe t ht a (het (by simp)) b (het (by simp))
  obtain ⟨lam, hlam, hmG⟩ := exists_pos_notMem_span hxy hqab (insert (g t) (insert (g t') V₀))
  set m := v a + lam • v b with hm
  have hmcone : m ∈ openCone v {a, b} :=
    (mem_openCone_pair v hab).2 ⟨1, one_pos, lam, hlam, by rw [one_smul]⟩
  have hmoff : ∀ x ∈ insert (g t) (insert (g t') V₀), ∀ r : ℝ,
      m + r • q ∉ Submodule.span ℝ ({q, x} : Set E3) := fun x hx r hmem => hmG x hx (by
    have := Submodule.sub_mem _ hmem (Submodule.smul_mem _ r
      (Submodule.subset_span (Set.mem_insert q {x})))
    rwa [add_sub_cancel_right] at this)
  -- a small step along `q` to either side
  obtain ⟨τ, hτ, hin, hτz⟩ : ∃ τ : ℝ, 0 < τ ∧
      (∀ r ∈ ({τ, -τ} : Set ℝ), m + r • q ∈ openCone v t ∪ openCone v t') ∧
      ∀ e' ∈ z, e' ≠ {a, b} → ∀ r ∈ ({τ, -τ} : Set ℝ),
        (m + r • q ∈ joinCone q v e' ↔ m ∈ joinCone q v e') := by
    have hboth : ∀ {P : ℝ → Prop}, (∀ᶠ r in 𝓝[≠] (0 : ℝ), P r) →
        ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ r ∈ ({τ, -τ} : Set ℝ), P r := fun {P} hP => by
      have h1 : Filter.Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝[≠] 0) :=
        nhdsWithin_mono 0 fun x hx => ne_of_gt hx
      have h2 : Filter.Tendsto (fun τ : ℝ => -τ) (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Continuous.tendsto' continuous_neg 0 0 neg_zero).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun x hx => neg_ne_zero.2 (ne_of_gt hx))
      filter_upwards [h1.eventually hP, h2.eventually hP] with τ hτ₁ hτ₂
      rintro r (rfl | rfl)
      exacts [hτ₁, hτ₂]
    have hsides := hboth (h.eventually_mem_openCone ht ht' hne het het' hcard hmcone
      (by rwa [Finset.coe_pair, image_pair]))
    have hzall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ e' ∈ z.erase {a, b}, ∀ r ∈ ({τ, -τ} : Set ℝ),
        (m + r • q ∈ joinCone q v e' ↔ m ∈ joinCone q v e') :=
      (Filter.eventually_all_finset _).2 fun e' he' => by
        obtain ⟨hne', he''⟩ := Finset.mem_erase.1 he'
        obtain ⟨hcard', t₀, ht₀, het₀⟩ := hz e' he''
        exact hboth ((h.eventually_joinCone_iff ht ht₀ het het₀ hcard hcard' hne' hmcone
          (hqz e' he'') fun x hx => hmG _ (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (hV₀ he'' hx)))).filter_mono nhdsWithin_le_nhds)
    have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
    obtain ⟨τ, h0, h1, h2⟩ := (hpos.and (hsides.and hzall)).exists
    exact ⟨τ, h0, h1, fun e' he' hne' => h2 e' (Finset.mem_erase.2 ⟨hne', he'⟩)⟩
  have hnot : ∀ t'' ∈ T, {a, b} ⊆ t'' → m + τ • q ∈ openCone v t'' →
      m + -τ • q ∉ openCone v t'' := by
    intro t'' ht'' hsub h1 h2
    have hmid := convex_openCone v t'' h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • (m + τ • q) + (1 / 2 : ℝ) • (m + -τ • q) = m by module] at hmid
    exact h.notMem_coneHull_edge ht'' ht'' hsub (by omega) hmid
      (openCone_subset_coneHull v _ hmcone)
  have hchain : ∀ t'' ∈ ({t, t'} : Finset (Finset α)), ∀ r : ℝ, m + r • q ∈ openCone v t'' →
      coneCount q v z (m + r • q) = coneCount q v z (g t'') := by
    intro t'' ht'' r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht''
    have hT : t'' ∈ T := by rcases ht'' with rfl | rfl <;> assumption
    refine h.coneCount_eq z hz heven hqz hT (hg t'' hT) hr
      (fun e he x hx => hg' t'' hT _ (hV₀ he hx))
      (fun e he x hx => hmoff _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hV₀ he hx))) r) fun s hs hmem => ?_
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hmem
    refine hmoff (g t'') ?_ r (Submodule.mem_span_pair.2 ⟨s⁻¹ * k, -(s⁻¹ * (1 - s)), ?_⟩)
    · rcases ht'' with rfl | rfl <;> simp
    · rw [mul_smul, hk, smul_add, inv_smul_smul₀ hs.1.ne']
      module
  have hsum : coneCount q v z (m + τ • q) + coneCount q v z (m + -τ • q) =
      if {a, b} ∈ z then 1 else 0 := by
    rw [coneCount, coneCount, ← Finset.sum_add_distrib]
    have hz0 : ∀ e' ∈ z, e' ≠ {a, b} →
        (joinCone q v e').indicator (fun _ => (1 : ZMod 2)) (m + τ • q) +
          (joinCone q v e').indicator (fun _ => 1) (m + -τ • q) = 0 := fun e' he' hne' => by
      simp only [indicator_apply, hτz e' he' hne' τ (Or.inl rfl), hτz e' he' hne' (-τ) (Or.inr rfl),
        CharTwo.add_self_eq_zero]
    split_ifs with hez
    · rw [Finset.sum_eq_single_of_mem _ hez hz0]
      obtain ⟨F, G, H, hrep, huniq⟩ := exists_coord hxy hqab
      have hmr : ∀ r : ℝ, m + r • q = r • q + (1 : ℝ) • v a + lam • v b := fun r => by
        rw [hm]; module
      have hyes : m + τ • q ∈ joinCone q v {a, b} := by
        rw [mem_joinCone_pair v hab hrep huniq, hmr, (huniq τ 1 lam).1, (huniq τ 1 lam).2.1,
          (huniq τ 1 lam).2.2]
        exact ⟨hτ, one_pos, hlam⟩
      have hno : m + -τ • q ∉ joinCone q v {a, b} := by
        rw [mem_joinCone_pair v hab hrep huniq, hmr, (huniq (-τ) 1 lam).1]
        rintro ⟨h1, -⟩
        linarith
      rw [indicator_of_mem hyes, indicator_of_notMem hno, add_zero]
    · exact Finset.sum_eq_zero fun e' he' => hz0 e' he' fun e0 => hez (e0 ▸ he')
  rcases hin τ (Or.inl rfl) with h1 | h1
  · have h2 := (hin (-τ) (Or.inr rfl)).resolve_left (hnot t ht het h1)
    rw [hchain t (by simp) τ h1, hchain t' (by simp) (-τ) h2] at hsum
    exact hsum
  · have h2 := (hin (-τ) (Or.inr rfl)).resolve_right (hnot t' ht' het' h1)
    rw [hchain t' (by simp) τ h1, hchain t (by simp) (-τ) h2, add_comm] at hsum
    exact hsum

end IsConeTiling

end LowDimensionalTopology.Polyhedron
