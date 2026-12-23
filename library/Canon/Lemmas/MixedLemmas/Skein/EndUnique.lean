/-
The ends of a link of a marked surface are determined by the set of their points.
-/
import Canon.Lemmas.Manifold.ArcReparam
import Canon.Lemmas.MixedLemmas.Skein.EndFrame

/-!
# Ends with the same set of points

The ends of a link over the marked points are recorded by framed points, in the order of the marked
points and of the heights (`MixedLemmas.Skein.IsEndFrame`).  Two such systems with the same set of
points have the same marked points and heights, and their arcs differ by changes of parameter.

## Main results

* `MixedLemmas.Skein.IsEndFrame.length_eq`, `MixedLemmas.Skein.IsEndFrame.list_eq`: the marked points
  and the heights of the ends are determined by the set of points of the ends.
* `MixedLemmas.Skein.IsEndFrame.exists_reparam`: the arcs differ by changes of parameter.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

/-- **Two parametrisations of one arc with the same direction at one point start at the same
point.**  The direction is read off from the values of a function `f` which increases along both
near the point. -/
theorem apply_neg_one_eq_of_image_eq {X : Type*} [TopologicalSpace X] [T2Space X] {γ γ' : ℝ → X}
    (hγ : ContinuousOn γ (Icc (-1) 1)) (hi : InjOn γ (Icc (-1) 1))
    (hγ' : ContinuousOn γ' (Icc (-1) 1)) (hi' : InjOn γ' (Icc (-1) 1))
    (him : γ '' Icc (-1) 1 = γ' '' Icc (-1) 1) {p p' : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (hp' : p' ∈ Icc (-1 : ℝ) 1) (hpp : γ p = γ' p') {N N' : Set ℝ} (hN : N ∈ 𝓝[Icc (-1) 1] p)
    (hN' : N' ∈ 𝓝[Icc (-1) 1] p') {f : X → ℝ} (hf : StrictMonoOn (f ∘ γ) N)
    (hf' : StrictMonoOn (f ∘ γ') N') : γ (-1) = γ' (-1) := by
  set J := Icc (-1 : ℝ) 1 with hJ
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have hm : (-1 : ℝ) ∈ J := left_mem_Icc.2 hlt.le
  -- the change of parameter
  set φ := invFunOn γ' J ∘ γ with hφ
  have hφmem : MapsTo φ J J := fun t ht => invFunOn_mem (him.subset (mem_image_of_mem γ ht))
  have hφeq : ∀ t ∈ J, γ' (φ t) = γ t :=
    fun t ht => invFunOn_eq (him.subset (mem_image_of_mem γ ht))
  have hφcont : ContinuousOn φ J := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨J ∩ γ ⁻¹' (γ' '' (J ∩ C)), ?_, ?_⟩
    · exact hγ.preimage_isClosed_of_isClosed isClosed_Icc
        (((isCompact_Icc.inter_right hC).image_of_continuousOn
          (hγ'.mono inter_subset_left)).isClosed)
    · ext t
      constructor
      · rintro ⟨htC, ht⟩
        exact ⟨⟨ht, φ t, ⟨hφmem ht, htC⟩, hφeq t ht⟩, ht⟩
      · rintro ⟨⟨-, r, ⟨hrJ, hrC⟩, hrt⟩, ht⟩
        refine ⟨?_, ht⟩
        change φ t ∈ C
        rwa [hi' (hφmem ht) hrJ ((hφeq t ht).trans hrt.symm)]
  have hφinj : InjOn φ J := fun t ht s hs h =>
    hi ht hs ((hφeq t ht).symm.trans ((congrArg γ' h).trans (hφeq s hs)))
  have hφp : φ p = p' := hi' (hφmem hp) hp' ((hφeq p hp).trans hpp)
  have hmono : StrictMonoOn φ J := by
    refine (hφcont.strictMonoOn_of_injOn_Icc' hlt.le hφinj).resolve_right fun hanti => ?_
    have hev : ∀ᶠ t in 𝓝[J] p, t ∈ N ∧ φ t ∈ N' := by
      refine (show ∀ᶠ t in 𝓝[J] p, t ∈ N from hN).and ?_
      have : Tendsto φ (𝓝[J] p) (𝓝[J] p') := by
        rw [← hφp]
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hφcont p hp)
          (eventually_mem_nhdsWithin.mono fun t ht => hφmem ht)
      exact this.eventually hN'
    have hpN : p ∈ N := mem_of_mem_nhdsWithin hp hN
    have hpN' : φ p ∈ N' := hφp ▸ mem_of_mem_nhdsWithin hp' hN'
    have hacc : (𝓝[J \ {p}] p).NeBot := accPt_principal_iff_nhdsWithin.1
      (isPreconnected_Icc.preperfect_of_nontrivial ⟨-1, hm, 1, right_mem_Icc.2 hlt.le,
        by norm_num⟩ p hp)
    obtain ⟨t, ⟨htN, htN'⟩, ht, htp⟩ := ((hev.filter_mono (nhdsWithin_mono p sdiff_subset)).and
      (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[J \ {p}] p, t ∈ J \ {p})).exists
    rcases lt_or_gt_of_ne (show t ≠ p from htp) with h | h
    · have h1 := hf htN hpN h
      have h2 := hf' hpN' htN' (hanti ht hp h)
      simp only [comp_apply, hφeq t ht, hφeq p hp] at h1 h2
      exact lt_asymm h1 h2
    · have h1 := hf hpN htN h
      have h2 := hf' htN' hpN' (hanti hp ht h)
      simp only [comp_apply, hφeq t ht, hφeq p hp] at h1 h2
      exact lt_asymm h1 h2
  obtain ⟨t, ht, htm⟩ : γ' (-1) ∈ γ '' J := him.symm.subset (mem_image_of_mem γ' hm)
  have h : φ t = -1 := hi' (hφmem ht) hm ((hφeq t ht).trans htm)
  have h2 : φ (-1) = -1 := le_antisymm ((hmono.monotoneOn hm ht ht.1).trans h.le) (hφmem hm).1
  rw [← hφeq _ hm, h2]

/-- A sub-arc which is a neighbourhood of `p` in terms of its end points is a neighbourhood of
`p` in the interval. -/
theorem image_mem_nhdsWithin {ψ : ℝ → ℝ} (hψ : IsSubArcParam ψ) {p : ℝ}
    (h₀ : ψ (-1) < p ∨ ψ (-1) = -1) (h₁ : p < ψ 1 ∨ ψ 1 = 1) :
    ψ '' Icc (-1) 1 ∈ 𝓝[Icc (-1) 1] p := by
  have e : Icc (ψ (-1)) (ψ 1) ⊆ ψ '' Icc (-1) 1 :=
    intermediate_value_Icc (by norm_num) hψ.1.continuousOn
  refine mem_of_superset ?_ e
  rw [← Ici_inter_Iic]
  refine inter_mem ?_ ?_
  · rcases h₀ with h | h
    · exact mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h)
    · exact mem_of_superset self_mem_nhdsWithin fun t ht => h.le.trans ht.1
  · rcases h₁ with h | h
    · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h)
    · exact mem_of_superset self_mem_nhdsWithin fun t ht => ht.2.trans h.ge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r k n m : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {β : Fin k → Fin r} {H : Fin k → ℝ} {ζ : Fin k → ℝ → F × ℝ} {ψ θ : Fin k → ℝ → ℝ}

/-- On the sub-arc the coordinate along the boundary increases. -/
theorem IsEndFrame.strictMonoOn_coord (h : IsEndFrame B κ β H ζ ψ θ) (hκ : IsEndCharts o B κ)
    (e : Fin k) :
    StrictMonoOn ((fun x : F × ℝ => (κ (β e) x.1).1 1) ∘ ζ e) (ψ e '' Icc (-1) 1) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ hss
  have hlt : s < s' := by
    by_contra hle
    exact hss.not_ge ((h.isSubArcParam e).strictMonoOn.monotoneOn hs' hs (not_lt.1 hle))
  have hval : ∀ s ∈ Icc (-1 : ℝ) 1, (κ (β e) (ζ e (ψ e s)).1).1 1 = θ e s := fun s hs => by
    rw [h.eq_endArc e hs, endArc, hκ.apply_symm, halfPoint_val_one]
  simp only [Function.comp_apply, hval s hs, hval s' hs']
  exact (h.isSubArcParam_coord e).strictMonoOn hs hs' hlt

/-- **The marked points of the ends.**  The list of charts and heights of the ends can be read off
from the set of their points. -/
theorem IsEndFrame.range_eq (h : IsEndFrame B κ β H ζ ψ θ) (hκ : IsEndCharts o B κ) :
    range (fun e => toLex (β e, H e)) =
      {q | ((κ (ofLex q).1).symm (halfPoint 0 0), (ofLex q).2) ∈ ⋃ e, ζ e '' Icc (-1) 1} := by
  ext q
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨p, hp, hpζ, -⟩ := (h.isEnd e).exists_mark
    exact mem_iUnion.2 ⟨e, p, hp, hpζ⟩
  · intro hq
    obtain ⟨e, t, ht, hte⟩ := mem_iUnion.1 hq
    obtain ⟨p, hp, hpζ, -, -, hpu⟩ := (h.isEnd e).exists_mark
    obtain rfl := hpu t ht (by rw [hte, ← hκ.range_eq]; exact mem_range_self _)
    have h1 := hte.symm.trans hpζ
    exact ⟨e, congrArg toLex (Prod.ext (hκ.eq_of_symm_eq (congrArg Prod.fst h1)).1.symm
      (congrArg Prod.snd h1).symm)⟩

/-- The list of charts and heights is strictly increasing. -/
theorem IsEndFrame.strictMono (h : IsEndFrame B κ β H ζ ψ θ) :
    StrictMono fun e => toLex (β e, H e) := fun e e' he => by
  rcases (h.monotone he.le).eq_or_lt with h1 | h1
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h1, h.increasing e e' he h1⟩)
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h1)

/-- Ends with the same set of points are equally many. -/
theorem IsEndFrame.length_eq {k' : ℕ} {β' : Fin k' → Fin r} {H' : Fin k' → ℝ}
    {ζ' : Fin k' → ℝ → F × ℝ} {ψ' θ' : Fin k' → ℝ → ℝ} (h : IsEndFrame B κ β H ζ ψ θ)
    (h' : IsEndFrame B κ β' H' ζ' ψ' θ') (hκ : IsEndCharts o B κ)
    (hS : ⋃ e, ζ e '' Icc (-1) 1 = ⋃ e, ζ' e '' Icc (-1) 1) : k = k' := by
  have e := h.range_eq hκ
  rw [hS, ← h'.range_eq hκ] at e
  have e₁ := Nat.card_range_of_injective h.strictMono.injective
  rw [e, Nat.card_range_of_injective h'.strictMono.injective, Nat.card_fin, Nat.card_fin] at e₁
  exact e₁.symm

/-- Ends with the same set of points have the same marked points and heights. -/
theorem IsEndFrame.list_eq {β' : Fin k → Fin r} {H' : Fin k → ℝ}
    {ζ' : Fin k → ℝ → F × ℝ} {ψ' θ' : Fin k → ℝ → ℝ} (h : IsEndFrame B κ β H ζ ψ θ)
    (h' : IsEndFrame B κ β' H' ζ' ψ' θ') (hκ : IsEndCharts o B κ)
    (hS : ⋃ e, ζ e '' Icc (-1) 1 = ⋃ e, ζ' e '' Icc (-1) 1) : β = β' ∧ H = H' := by
  have e := h.range_eq hκ
  rw [hS, ← h'.range_eq hκ] at e
  have e₁ := (h.strictMono.range_inj h'.strictMono).1 e
  exact ⟨funext fun i => congrArg (fun q => (ofLex q).1) (congrFun e₁ i),
    funext fun i => congrArg (fun q => (ofLex q).2) (congrFun e₁ i)⟩

/-- Ends with the same set of points and the same marked points are the same arcs. -/
theorem IsEndFrame.image_subset {ζ' : Fin k → ℝ → F × ℝ} {ψ' θ' : Fin k → ℝ → ℝ}
    (h : IsEndFrame B κ β H ζ ψ θ) (h' : IsEndFrame B κ β H ζ' ψ' θ')
    (hS : ⋃ e, ζ e '' Icc (-1) 1 = ⋃ e, ζ' e '' Icc (-1) 1) (e : Fin k) :
    ζ' e '' Icc (-1) 1 ⊆ ζ e '' Icc (-1) 1 := by
  have hcont : ∀ e, ContinuousOn (ζ e) (Icc (-1) 1) := fun e => (h.isFramedPoints.1 e).continuousOn
  have hcont' : ContinuousOn (ζ' e) (Icc (-1) 1) := (h'.isFramedPoints.1 e).continuousOn
  have hcl : ∀ e, IsClosed (ζ e '' Icc (-1) 1) := fun e =>
    (isCompact_Icc.image_of_continuousOn (hcont e)).isClosed
  obtain ⟨p, hp, hpζ, -⟩ := (h.isEnd e).exists_mark
  obtain ⟨p', hp', hpζ', -⟩ := (h'.isEnd e).exists_mark
  have hdisj : Disjoint (ζ e '' Icc (-1) 1) (⋃ i ∈ {i | i ≠ e}, ζ i '' Icc (-1) 1) := by
    refine disjoint_iUnion₂_right.2 fun i hi => disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
    exact hi (h.isFramedPoints.2.2.1 i e s hs t ht hst).1
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Icc.image _ hcont') _ _
    (hcl e) ((Set.toFinite {i | i ≠ e}).isClosed_biUnion fun i _ => hcl i) ?_ ?_).resolve_right
    fun hsub => ?_
  · refine (subset_iUnion (fun e => ζ' e '' Icc (-1) 1) e).trans (hS.ge.trans (iUnion_subset ?_))
    intro i
    by_cases hi : i = e
    · exact hi ▸ subset_union_left
    · exact (subset_biUnion_of_mem (u := fun i => ζ i '' Icc (-1) 1) hi).trans subset_union_right
  · rw [hdisj.inter_eq, inter_empty]
  · exact disjoint_left.1 hdisj ⟨p, hp, hpζ.trans hpζ'.symm⟩ (hsub ⟨p', hp', rfl⟩)

/-- **Ends with the same set of points differ by a change of parameter.** -/
theorem IsEndFrame.exists_reparam {ζ' : Fin k → ℝ → F × ℝ} {ψ' θ' : Fin k → ℝ → ℝ}
    (h : IsEndFrame B κ β H ζ ψ θ) (h' : IsEndFrame B κ β H ζ' ψ' θ') (hκ : IsEndCharts o B κ)
    (hS : ⋃ e, ζ e '' Icc (-1) 1 = ⋃ e, ζ' e '' Icc (-1) 1) : ∃ τ : Fin k → ℝ → ℝ,
      (∀ e, KRel.IsEndReparam (τ e)) ∧ ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, ζ' e t = ζ e (τ e t) := by
  have him : ∀ e, ζ' e '' Icc (-1) 1 = ζ e '' Icc (-1) 1 := fun e =>
    (h.image_subset h' hS e).antisymm (h'.image_subset h hS.symm e)
  have hinj : ∀ {ζ : Fin k → ℝ → F × ℝ}, IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ζ →
      ∀ e, InjOn (ζ e) (Icc (-1) 1) := fun hζ e t ht s hs hts => (hζ.2.2.1 e e t ht s hs hts).2
  have hex : ∀ e, ∃ τ : ℝ → ℝ, KRel.IsEndReparam τ ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ζ' e t = ζ e (τ t) := fun e => by
    obtain ⟨p, hp, hpζ, h₀, h₁, -⟩ := (h.isEnd e).exists_mark
    obtain ⟨p', hp', hpζ', h₀', h₁', -⟩ := (h'.isEnd e).exists_mark
    have hstart := apply_neg_one_eq_of_image_eq (h'.isFramedPoints.1 e).continuousOn
      (hinj h'.isFramedPoints e) (h.isFramedPoints.1 e).continuousOn (hinj h.isFramedPoints e)
      (him e) hp' hp (hpζ'.trans hpζ.symm) (image_mem_nhdsWithin (h'.isSubArcParam e) h₀' h₁')
      (image_mem_nhdsWithin (h.isSubArcParam e) h₀ h₁) (h'.strictMonoOn_coord hκ e)
      (h.strictMonoOn_coord hκ e)
    obtain ⟨τ, hτ, hd, hm, hp1, hτζ⟩ := Manifold.exists_reparam_of_image_eq
      (h'.isFramedPoints.1 e) (h'.isFramedPoints.2.1 e) (hinj h'.isFramedPoints e)
      (h.isFramedPoints.1 e) (h.isFramedPoints.2.1 e) (hinj h.isFramedPoints e) (him e) hstart
    refine ⟨τ, ⟨hτ.contDiffOn, fun t ht => ?_, hm, hp1⟩, hτζ⟩
    rw [(hτ.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
    exact hd t ht
  choose τ hτ hτζ using hex
  exact ⟨τ, hτ, hτζ⟩

end MixedLemmas.Skein
