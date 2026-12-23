/-
Motions that carry the edges of ribbon tangles to each other.
-/
import Canon.Lemmas.RibbonTangleFunctor.Isotopic
import Canon.Lemmas.RibbonTangleFunctor.NormalField
import Canon.Lemmas.RibbonTangleFunctor.SheetMaps
import Canon.Lemmas.Tangle.CarrierReparam

/-!
# Edges of ribbon tangles that are carried to each other

When a motion of the slab carries the edges of a ribbon tangle to those of another one, with their
colours and directions, then the components of the two tangles correspond, the bands end at the
same places, and the edges differ by increasing changes of parameter.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.FollowsEdge`: a map of space carries a point of an edge to a
  point of an edge.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.exists_equiv_of_followsEdge`: the components correspond.
* `ComparisonTheorems.RibbonTangleFunctor.exists_reparam_band`,
  `ComparisonTheorems.RibbonTangleFunctor.exists_reparam_annulus`: the changes of parameter.
-/

open Set Function Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor

universe w

section Components

variable {ι ι' X : Type*} [Finite ι'] [TopologicalSpace X] {E : ι → Set X} {E' : ι' → Set X}

/-- A connected set in a union of finitely many disjoint closed sets lies in one of them. -/
theorem exists_subset_of_iUnion_subset (hE : ∀ i, IsConnected (E i)) (hE' : ∀ i, IsClosed (E' i))
    (hd' : ∀ i j, (E' i ∩ E' j).Nonempty → i = j) (h : ⋃ i, E i ⊆ ⋃ i, E' i) (i : ι) :
    ∃ i', E i ⊆ E' i' := by
  obtain ⟨x, hx⟩ := (hE i).1
  obtain ⟨i', hi'⟩ := mem_iUnion.1 (h (mem_iUnion.2 ⟨i, hx⟩))
  exact ⟨i', TangleB.subset_of_isPreconnected_of_subset_iUnion hE' hd' (hE i).2
    ((subset_iUnion E i).trans h) ⟨x, hx, hi'⟩⟩

/-- Finitely many disjoint closed connected sets are determined by their union. -/
theorem exists_equiv_of_iUnion_eq [Finite ι] (hE : ∀ i, IsClosed (E i) ∧ IsConnected (E i))
    (hE' : ∀ i, IsClosed (E' i) ∧ IsConnected (E' i)) (hd : ∀ i j, (E i ∩ E j).Nonempty → i = j)
    (hd' : ∀ i j, (E' i ∩ E' j).Nonempty → i = j) (h : ⋃ i, E i = ⋃ i, E' i) :
    ∃ e : ι ≃ ι', ∀ i, E i ⊆ E' (e i) := by
  choose f hf using exists_subset_of_iUnion_subset (fun i => (hE i).2) (fun i => (hE' i).1) hd' h.le
  choose g hg using exists_subset_of_iUnion_subset (fun i => (hE' i).2) (fun i => (hE i).1) hd h.ge
  refine ⟨⟨f, g, fun i => ?_, fun i => ?_⟩, hf⟩
  · obtain ⟨x, hx⟩ := (hE i).2.1
    exact hd _ _ ⟨x, hg _ (hf i hx), hx⟩
  · obtain ⟨x, hx⟩ := (hE' i).2.1
    exact hd' _ _ ⟨x, hf _ (hg i hx), hx⟩

omit [Finite ι'] [TopologicalSpace X] in
/-- A bijection between disjoint unions that respects the summands is given by two bijections. -/
theorem exists_sumMap_eq {α β α' β' : Type*} (e : α ⊕ β ≃ α' ⊕ β')
    (h : ∀ x, (e x).isLeft = x.isLeft) :
    ∃ (ea : α ≃ α') (eb : β ≃ β'), ∀ x, e x = Sum.map ea eb x := by
  have h' : ∀ x, (e.symm x).isLeft = x.isLeft := fun x => by rw [← h, e.apply_symm_apply]
  choose f hf using fun a => Sum.isLeft_iff.1 (h (.inl a))
  choose g hg using fun b => Sum.isRight_iff.1 (Sum.isLeft_eq_false.1 (h (.inr b)))
  choose f' hf' using fun a => Sum.isLeft_iff.1 (h' (.inl a))
  choose g' hg' using fun b => Sum.isRight_iff.1 (Sum.isLeft_eq_false.1 (h' (.inr b)))
  refine ⟨⟨f, f', fun a => ?_, fun a => ?_⟩, ⟨g, g', fun b => ?_, fun b => ?_⟩, ?_⟩
  · exact Sum.inl_injective (by rw [← hf', ← hf, e.symm_apply_apply])
  · exact Sum.inl_injective (by rw [← hf, ← hf', e.apply_symm_apply])
  · exact Sum.inr_injective (by rw [← hg', ← hg, e.symm_apply_apply])
  · exact Sum.inr_injective (by rw [← hg, ← hg', e.apply_symm_apply])
  · rintro (a | b)
    exacts [hf a, hg b]

end Components

variable {Lab : Type w}

/-- The edges lie in the open slab, except for the ends of the bands. -/
theorem edge_mem_slab_iff (K : RibbonTangle Lab) {c : Fin K.bands ⊕ Fin K.annuli} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : K.edge c t ∈ slab ↔ ¬ (c.isLeft = true ∧ ∃ e, t = level e) := by
  refine ⟨?_, fun h => (K.edge_height ht).resolve_right h⟩
  rintro h ⟨hc, e, rfl⟩
  obtain ⟨b, rfl⟩ := Sum.isLeft_iff.1 hc
  obtain ⟨ε, hε, h1, -⟩ := K.exists_edge_end
  have h2 : (K.edge (.inl b) (level e)).2.2 ∈ Ioo (0 : ℝ) 1 := h
  rw [(h1 b e _ ht (by simpa using hε)).1] at h2
  generalize K.endTop b e = top at h2
  cases top <;> simp [level] at h2

/-- The map `F` of space carries the edge of the component `c` of `K` at the parameter `t` to the
edge of the component `c'` of `K'` at `t'`, with its colour and direction, and the image of `c` does
not lie opposite to `c'` there: for some vector `n` both lie on one side of the plane spanned by `n`
and the edge. -/
structure FollowsEdge (F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K K' : RibbonTangle Lab)
    (c : Fin K.bands ⊕ Fin K.annuli) (t : ℝ) (c' : Fin K'.bands ⊕ Fin K'.annuli) (t' : ℝ) :
    Prop where
  label : K'.label c' = K.label c
  edge : F (K.edge c t) = K'.edge c' t'
  velocity : ∃ x > (0 : ℝ), fderiv ℝ F (K.edge c t) (deriv (K.edge c) t) = x • deriv (K'.edge c') t'
  side : ∃ n, det3 (deriv (K'.edge c') t') (fderiv ℝ F (K.edge c t) (K.side c t)) n < 0 ∧
    det3 (deriv (K'.edge c') t') (K'.side c' t') n < 0

/-- The components of the tangles correspond. -/
theorem exists_equiv_of_followsEdge {K K' : RibbonTangle Lab} {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : Continuous F) (hi : Injective F) (hslab : ∀ p, F p ∈ slab ↔ p ∈ slab)
    (h : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c', ∃ t' ∈ Icc (0 : ℝ) 1, FollowsEdge F K K' c t c' t')
    (h' : ∀ c', ∀ t' ∈ Icc (0 : ℝ) 1, ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, F (K.edge c t) = K'.edge c' t') :
    ∃ (eb : Fin K.bands ≃ Fin K'.bands) (ea : Fin K.annuli ≃ Fin K'.annuli),
      ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
        FollowsEdge F K K' c t (Sum.map eb ea c) t' := by
  have hI : IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  have hK : ∀ (K : RibbonTangle Lab) c c',
      (K.edge c '' Icc 0 1 ∩ K.edge c' '' Icc 0 1).Nonempty → c = c' := by
    rintro K c c' ⟨_, ⟨t, ht, rfl⟩, t', ht', h⟩
    exact (K.edge_injective ht ht' h.symm).1
  obtain ⟨e, he⟩ := exists_equiv_of_iUnion_eq (E := fun c => F '' (K.edge c '' Icc 0 1))
    (E' := fun c => K'.edge c '' Icc 0 1)
    (fun c => ⟨((isCompact_Icc.image (K.contDiff_edge c).continuous).image hF).isClosed,
      (hI.image _ (K.contDiff_edge c).continuous.continuousOn).image _ hF.continuousOn⟩)
    (fun c => ⟨(isCompact_Icc.image (K'.contDiff_edge c).continuous).isClosed,
      hI.image _ (K'.contDiff_edge c).continuous.continuousOn⟩)
    (fun c c' => by
      rw [← image_inter hi]
      exact fun h => hK K c c' h.of_image)
    (hK K') (by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨c, _, ⟨t, ht, rfl⟩, rfl⟩
        obtain ⟨c', t', ht', h1⟩ := h c t ht
        exact ⟨c', t', ht', h1.edge.symm⟩
      · rintro ⟨c', t', ht', rfl⟩
        obtain ⟨c, t, ht, h1⟩ := h' c' t' ht'
        exact ⟨c, _, ⟨t, ht, rfl⟩, h1⟩)
  have he' : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, FollowsEdge F K K' c t (e c) t' :=
    fun c t ht => by
      obtain ⟨c', t', ht', h1⟩ := h c t ht
      obtain rfl : c' = e c := hK K' _ _ ⟨_, ⟨t', ht', h1.edge.symm⟩, he c ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩
      exact ⟨t', ht', h1⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨eb, ea, h1⟩ := exists_sumMap_eq e fun c => by
    rcases c with b | j
    · obtain ⟨t', ht', h1⟩ := he' (.inl b) 0 h0
      have h2 : F (K.edge (.inl b) 0) ∉ slab := by
        rw [hslab, edge_mem_slab_iff K h0, not_not]
        exact ⟨rfl, false, by simp [level]⟩
      rw [h1.edge, edge_mem_slab_iff K' ht', not_not] at h2
      exact h2.1
    · rw [Sum.isLeft_inr, ← Bool.not_eq_true]
      intro h1
      obtain ⟨c, t, ht, h2⟩ := h' (e (.inr j)) 0 h0
      obtain rfl : c = .inr j := e.injective
        (hK K' _ _ ⟨_, he c ⟨_, ⟨t, ht, rfl⟩, rfl⟩, 0, h0, h2.symm⟩)
      have h3 : F (K.edge (.inr j) t) ∈ slab := by
        rw [hslab, edge_mem_slab_iff K ht]
        simp
      rw [h2, edge_mem_slab_iff K' h0] at h3
      exact h3 ⟨h1, false, by simp [level]⟩
  exact ⟨eb, ea, fun c t ht => h1 c ▸ he' c t ht⟩

/-- An increasing change of parameter of `[0, 1]` that is the identity near the ends is continued by
the identity. -/
theorem exists_continued_id {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t)
    (h : ∀ e, ∀ᶠ t in 𝓝[Icc 0 1] level e, φ t = t) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, 0 < deriv r t) ∧ EqOn r φ (Icc 0 1) ∧
      ∃ ε > 0, ∀ t, t < ε ∨ 1 - ε < t → r t = t := by
  obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, t < ε ∨ 1 - ε < t → φ t = t := by
    obtain ⟨ε₀, hε₀, h₀⟩ := Metric.mem_nhdsWithin_iff.1 (h false)
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.mem_nhdsWithin_iff.1 (h true)
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun t ht h => ?_⟩
    rcases h with h | h
    · refine h₀ ⟨?_, ht⟩
      simpa [level, Real.dist_eq, abs_of_nonneg ht.1] using h.trans_le (min_le_left _ _)
    · refine h₁ ⟨?_, ht⟩
      have h2 := min_le_right ε₀ ε₁
      simp only [level, if_true, Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.2]
  set r : ℝ → ℝ := fun t => if t ∈ Icc (0 : ℝ) 1 then φ t else t with hr
  have h2 : ∀ t, t < ε ∨ 1 - ε < t → r t = t := fun t ht => by
    simp only [hr]
    split_ifs with h
    exacts [h1 t h ht, rfl]
  have h3 : ∀ t, r =ᶠ[𝓝 t] id ∨ r =ᶠ[𝓝 t] φ := fun t => by
    by_cases ht : t < ε ∨ 1 - ε < t
    · left
      filter_upwards [(isOpen_Iio.union isOpen_Ioi).mem_nhds (show t ∈ Iio ε ∪ Ioi (1 - ε) from ht)]
        with s hs
      exact h2 s hs
    · right
      push Not at ht
      filter_upwards [Ioo_mem_nhds (hε.trans_le ht.1) (show t < 1 by linarith [ht.2])] with s hs
      exact if_pos (Ioo_subset_Icc_self hs)
  refine ⟨r, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t ht => if_pos ht, ε, hε, h2⟩
  · rcases h3 t with h | h
    exacts [contDiffAt_id.congr_of_eventuallyEq h, hφ.contDiffAt.congr_of_eventuallyEq h]
  · rcases h3 t with h | h <;> rw [h.deriv_eq]
    exacts [by simp, hφ' t]

variable {K K' : RibbonTangle Lab} {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Corresponding bands start and end at the same places. -/
theorem FollowsEdge.end_eq (hF : ∀ p ∉ slab, F =ᶠ[𝓝 p] id) {b : Fin K.bands} {b' : Fin K'.bands}
    {e : Bool} {t' : ℝ} (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : FollowsEdge F K K' (.inl b) (level e) (.inl b') t') :
    t' = level e ∧ K'.endSlot b' e = K.endSlot b e ∧ K'.endUp b' e = K.endUp b e ∧
      K'.endTop b' e = K.endTop b e := by
  have he : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have h1 : K.edge (.inl b) (level e) ∉ slab := by
    rw [edge_mem_slab_iff K (he e), not_not]
    exact ⟨rfl, e, rfl⟩
  have h2 := h.edge
  rw [(hF _ h1).eq_of_nhds, id] at h2
  obtain ⟨e', rfl⟩ : ∃ e', t' = level e' := by
    rw [h2, edge_mem_slab_iff K' ht', not_not] at h1
    exact h1.2
  obtain ⟨x, hx, h3⟩ := h.velocity
  rw [(hF _ h1).fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply] at h3
  obtain ⟨ε, hε, h4, -⟩ := K.exists_edge_end
  obtain ⟨ε', hε', h5, -⟩ := K'.exists_edge_end
  obtain ⟨h6, h7, -⟩ := h4 b e _ (he e) (by simpa using hε)
  obtain ⟨h8, h9, -⟩ := h5 b' e' _ (he e') (by simpa using hε')
  simp only [h6, h8, sub_self, mul_zero, add_zero, Prod.mk.injEq, true_and] at h2
  simp only [h7, h9, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and] at h3
  have h10 : K'.endTop b' e' = K.endTop b e := by
    have := h2.2
    generalize K.endTop b e = top at this
    generalize K'.endTop b' e' = top' at this
    cases top <;> cases top' <;> simp [level] at this ⊢
  have h11 : K'.endUp b' e' = K.endUp b e := by
    generalize K.endUp b e = up at h3
    generalize K'.endUp b' e' = up' at h3
    cases up <;> cases up' <;> simp [outward] at h3 ⊢ <;> linarith
  have hup : ∀ (K : RibbonTangle Lab) b e, K.endUp b e = (e == K.endTop b e) := fun K b e => by
    unfold RibbonTangle.endUp RibbonTangle.endTop
    rcases K.slot (b, e) with k | k <;> cases e <;> rfl
  obtain rfl : e' = e := by
    rw [hup, hup, h10] at h11
    generalize K.endTop b e = top at h11
    cases e <;> cases e' <;> cases top <;> simp at h11 ⊢
  refine ⟨rfl, ?_, h11, h10⟩
  have h12 := h2.1
  rw [RibbonTangle.edgeEnd, RibbonTangle.edgeEnd, h11] at h12
  exact_mod_cast (sub_left_injective h12).symm

/-- The velocity of the image of a curve. -/
theorem deriv_comp_curve (hF : ContDiff ℝ ∞ F) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun t => F (γ t)) t = fderiv ℝ F (γ t) (deriv γ t) :=
  ((hF.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
    (hγ.differentiable (by simp) t).hasDerivAt).deriv

/-- The velocity of an edge does not vanish. -/
theorem deriv_edge_ne_zero (K : RibbonTangle Lab) {c : Fin K.bands ⊕ Fin K.annuli} {t : ℝ}
    (ht : (t, (0 : ℝ)) ∈ K.strip c) : deriv (K.edge c) t ≠ 0 :=
  (K.linearIndependent_edge ht).ne_zero 0

/-- The edge of a band is carried to that of the corresponding band by an increasing change of
parameter that is the identity near and beyond the ends. -/
theorem exists_reparam_band (hF : ContDiff ℝ ∞ F) (hi : Injective F)
    (hd : ∀ p, Injective (fderiv ℝ F p)) (hout : ∀ p ∉ slab, F =ᶠ[𝓝 p] id) {b : Fin K.bands}
    {b' : Fin K'.bands} (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      FollowsEdge F K K' (.inl b) t (.inl b') t') :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, 0 < deriv r t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, F (K.edge (.inl b) t) = K'.edge (.inl b') (r t)) ∧
      ∃ ε > 0, ∀ t, t < ε ∨ 1 - ε < t → r t = t := by
  have hI : ∀ (K : RibbonTangle Lab) (b : Fin K.bands), InjOn (K.edge (.inl b)) (Icc 0 1) :=
    fun K b t ht t' ht' h => (K.edge_injective ht ht' h).2.resolve_right (by simp)
  have hs : ∀ (K : RibbonTangle Lab) (b : Fin K.bands), ∀ t ∈ Icc (0 : ℝ) 1,
      (t, (0 : ℝ)) ∈ K.strip (.inl b) := fun K b t ht => ⟨ht, le_rfl, zero_le_one⟩
  have he : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hend : ∀ e, F (K.edge (.inl b) (level e)) = K'.edge (.inl b') (level e) ∧
      K'.endSlot b' e = K.endSlot b e ∧ K'.endUp b' e = K.endUp b e ∧
        K'.endTop b' e = K.endTop b e := fun e => by
    obtain ⟨t', ht', h1⟩ := h _ (he e)
    obtain ⟨rfl, h2⟩ := h1.end_eq hout ht'
    exact ⟨h1.edge, h2⟩
  obtain ⟨φ, ⟨hφ, hφ', -⟩, h0, h1, h2⟩ := TangleB.exists_isIncrDiffeo_of_image_subset
    (α := K'.edge (.inl b')) (β := fun t => F (K.edge (.inl b) t)) (K'.contDiff_edge _)
    (hF.comp (K.contDiff_edge _)) (hI K' b') (fun t ht t' ht' h => hI K b ht ht' (hi h))
    (fun t ht => deriv_edge_ne_zero K' (hs K' b' t ht)) (fun t ht => by
      rw [deriv_comp_curve hF (K.contDiff_edge _), Ne, map_eq_zero_iff _ (hd _)]
      exact deriv_edge_ne_zero K (hs K b t ht))
    (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨t', ht', h1⟩ := h t ht
      exact ⟨t', ht', h1.edge.symm⟩)
    (by simpa [level] using (hend false).1) (by simpa [level] using (hend true).1)
  have hφI : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have hm := (strictMono_of_deriv_pos hφ').monotone
    exact ⟨h0 ▸ hm ht.1, h1 ▸ hm ht.2⟩
  obtain ⟨r, hr, hr', hrφ, hε⟩ := exists_continued_id hφ hφ' fun e => by
    obtain ⟨ε, hε, h4, -⟩ := K.exists_edge_end
    obtain ⟨ε', hε', h5, -⟩ := K'.exists_edge_end
    obtain ⟨-, h6, h7, h8⟩ := hend e
    have h9 : ∀ᶠ t in 𝓝 (level e), |t - level e| < min ε ε' :=
      (by fun_prop : Continuous fun t => |t - level e|).continuousAt.eventually
        (gt_mem_nhds (by simp [hε, hε']))
    have h10 : K.edge (.inl b) (level e) ∉ slab := by
      rw [edge_mem_slab_iff K (he e), not_not]
      exact ⟨rfl, e, rfl⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h9, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((K.contDiff_edge (.inl b)).continuous.continuousAt.eventually (hout _ h10))]
      with t ht ht' hFt
    refine hI K' b' (hφI t ht') ht' ?_
    rw [← h2 t ht', hFt, id, (h4 b e t ht' (ht.trans_le (min_le_left _ _))).1,
      (h5 b' e t ht' (ht.trans_le (min_le_right _ _))).1, h6, h7, h8]
  exact ⟨r, hr, hr', fun t ht => by rw [hrφ ht, ← h2 t ht], hε⟩

/-- Distinct parameters of the edge of an annulus that give one point differ by an integer. -/
theorem exists_int_of_edge_eq (K : RibbonTangle Lab) {j : Fin K.annuli} {s t : ℝ}
    (h : K.edge (.inr j) s = K.edge (.inr j) t) : ∃ k : ℤ, s - t = k := by
  rw [K.edge_eq (K.mem_strip_inr j s), K.edge_eq (K.mem_strip_inr j t)] at h
  have h1 := K.isEmbedding.injective h
  simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, and_true] at h1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  refine ⟨m, ?_⟩
  have := Real.two_pi_pos.ne'
  field_simp at hm
  linarith

/-- The edge of an annulus is carried to that of the corresponding annulus by an increasing change
of parameter that respects the period. -/
theorem exists_reparam_annulus (hF : ContDiff ℝ ∞ F) (hi : Injective F)
    (hd : ∀ p, Injective (fderiv ℝ F p)) {j : Fin K.annuli} {j' : Fin K'.annuli}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      FollowsEdge F K K' (.inr j) t (.inr j') t') :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, 0 < deriv r t) ∧ (∀ t, r (t + 1) = r t + 1) ∧
      ∀ t, F (K.edge (.inr j) t) = K'.edge (.inr j') (r t) := by
  obtain ⟨t', ht', h0⟩ := h 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨x, hx, h1⟩ := h0.velocity
  obtain ⟨ψ, ⟨hψ, hψ', -⟩, hψ1, h2⟩ := TangleB.exists_isIncrDiffeo_of_range_subset_of_direction
    (γ := K'.edge (.inr j')) (γ' := fun t => F (K.edge (.inr j) t)) (K'.contDiff_edge _)
    (K'.periodic_edge j') (fun t => deriv_edge_ne_zero K' (K'.mem_strip_inr j' t))
    (fun _ _ => exists_int_of_edge_eq K')
    (hF.comp (K.contDiff_edge _)) (fun t => by simp only [K.periodic_edge j t]) (fun t => by
      rw [deriv_comp_curve hF (K.contDiff_edge _), Ne, map_eq_zero_iff _ (hd _)]
      exact deriv_edge_ne_zero K (K.mem_strip_inr j t))
    (fun _ _ h => exists_int_of_edge_eq K (hi h))
    (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨t', ht', h1⟩ := h (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have h2 := (K.periodic_edge j).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at h2
      exact ⟨t', by rw [← h1.edge, Int.fract, h2]⟩)
    ⟨0, t', h0.edge, x, hx, by rw [deriv_comp_curve hF (K.contDiff_edge _), h1]⟩
  exact ⟨ψ, hψ, hψ', hψ1, h2⟩

end ComparisonTheorems.RibbonTangleFunctor

end
