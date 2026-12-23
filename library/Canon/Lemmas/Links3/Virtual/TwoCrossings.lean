/-
Two crosscuts of a Jordan curve that cross transversally at two points.
-/
import Canon.Lemmas.Jordan.LadderPush
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Two crosscuts that cross twice

Let a Jordan curve consist of two arcs from `p` to `q`.  A crosscut from `p` to `q` is crossed twice
by a crosscut whose ends lie on the first of the two arcs: the second crosscut enters the cell on
the other side and returns.  All pairs of such crosscuts with the same four ends are alike: a
homeomorphism of the closed Jordan domain that fixes the curve carries one pair onto the other.

## Main definitions

* `Published3.Links.FingerMoves.IsReturn`: a crosscut that crosses another one twice.

## Main results

* `Published3.Links.FingerMoves.IsReturn.exists_homeomorph_cell`: two pairs with the same ends
  differ by a homeomorphism.
* `Published3.Links.FingerMoves.not_eventually_mem_inside_left`: a transverse crossing changes the
  side.
* `Published3.Links.FingerMoves.isReturn_of_transverse`: two curves in a disc that cross
  transversally at two points form such a pair.
-/

open Set Filter Metric Topology Module Jordan

namespace Published3.Links.FingerMoves

/-- The crosscut `A` of the Jordan curve `J₁ ∪ J₂` goes from `p` to `q`, the common ends of the two
arcs.  The crosscut `B` goes from the point `r` of `J₁` to the point `s` of `J₁` and crosses `A`
twice: it consists of an arc in the cell of `J₁ ∪ A`, an arc in the cell of `J₂ ∪ A` and a further
arc in the first cell. -/
structure IsReturn (J₁ J₂ A B : Set ℂ) (p q r s : ℂ) : Prop where
  isCut : IsCut (J₁ ∪ J₂) J₁ J₂ A p q
  left_mem : r ∈ J₁ \ {p, q}
  right_mem : s ∈ J₁ \ {p, q}
  exists_split : ∃ x ∈ A \ {p, q}, ∃ y ∈ A \ {p, q}, ∃ B₁ B₂ B₃ : Set ℂ,
    (IsArc B₁ r x ∧ IsArc B₂ x y ∧ IsArc B₃ s y) ∧ B₁ ∪ B₂ ∪ B₃ = B ∧ Disjoint B₁ B₃ ∧
      B₁ ⊆ inside (J₁ ∪ A) ∪ {r, x} ∧ B₂ ⊆ inside (J₂ ∪ A) ∪ {x, y} ∧
      B₃ ⊆ inside (J₁ ∪ A) ∪ {s, y}

/-- **Two crosscuts that cross twice** are, with their ends on the curve, unique up to a
homeomorphism of the closed Jordan domain that fixes the curve. -/
theorem IsReturn.exists_homeomorph_cell {J₁ J₂ A A' B B' : Set ℂ} {p q r s : ℂ}
    (h : IsReturn J₁ J₂ A B p q r s) (h' : IsReturn J₁ J₂ A' B' p q r s) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell (J₁ ∪ J₂)) ∧ InjOn H (cell (J₁ ∪ J₂)) ∧
      H '' cell (J₁ ∪ J₂) = cell (J₁ ∪ J₂) ∧ (∀ z ∈ J₁ ∪ J₂, H z = z) ∧ H '' A = A' ∧
      H '' B = B' := by
  obtain ⟨hcut, hr, hs, x, hx, y, hy, B₁, B₂, B₃, ⟨a₁, a₂, a₃⟩, rfl, hd, b₁, b₂, b₃⟩ := h
  obtain ⟨hcut', -, -, x', hx', y', hy', B₁', B₂', B₃', ⟨a₁', a₂', a₃'⟩, rfl, hd', b₁', b₂', b₃'⟩ :=
    h'
  -- the first cell, with the identity on `J₁`
  obtain ⟨G, hGc, hGi, hGimg, hGJ, hGA, hGB⟩ := exists_homeomorph_cell_of_crosscuts_of_arc
    (Finset.univ : Finset Bool) hcut.left hcut.arc hcut.left_inter_arc hcut'.left hcut'.arc
    hcut'.left_inter_arc (h₀ := id) continuousOn_id (injOn_id _) (image_id _) rfl rfl
    (fun k => bif k then B₁ else B₃) (fun k => bif k then B₁' else B₃')
    (fun k => bif k then r else s) (fun k => bif k then x else y) (fun k => bif k then x' else y')
    (by rintro (_ | _) -; exacts [a₃, a₁]) (by rintro (_ | _) -; exacts [b₃, b₁])
    (by rintro (_ | _) -; exacts [hs, hr]) (by rintro (_ | _) -; exacts [hy, hx])
    (by rintro (_ | _) - (_ | _) - h; exacts [absurd rfl h, hd.symm, hd, absurd rfl h])
    (by rintro (_ | _) -; exacts [a₃', a₁']) (by rintro (_ | _) -; exacts [b₃', b₁'])
    (by rintro (_ | _) -; exacts [hy', hx'])
    (by rintro (_ | _) - (_ | _) - h; exacts [absurd rfl h, hd'.symm, hd', absurd rfl h])
  have hB₁ : G '' B₁ = B₁' := hGB true (Finset.mem_univ _)
  have hB₃ : G '' B₃ = B₃' := hGB false (Finset.mem_univ _)
  have hAc : A ⊆ cell (J₁ ∪ A) := subset_union_right.trans (subset_cell _)
  -- the ends of the arcs on the crosscut
  have hend : ∀ {C : Set ℂ} {c z w : ℂ}, C ⊆ inside (J₁ ∪ A') ∪ {c, z} → c ∈ J₁ \ {p, q} →
      w ∈ C → w ∈ A' → w = z := by
    intro C c z w hC hc hw hwA
    rcases hC hw with h | rfl | rfl
    · exact absurd (Or.inr hwA) (inside_subset_compl h)
    · exact absurd (hcut'.left_inter_arc.subset ⟨hc.1, hwA⟩) hc.2
    · rfl
  have hGx : G x = x' := hend b₁' hr (hB₁ ▸ mem_image_of_mem G a₁.right_mem)
    (hGA ▸ mem_image_of_mem G hx.1)
  have hGy : G y = y' := hend b₃' hs (hB₃ ▸ mem_image_of_mem G a₃.right_mem)
    (hGA ▸ mem_image_of_mem G hy.1)
  -- the second cell, with the identity on `J₂`
  obtain ⟨k, hkc, hki, hkimg, hkJ, hkA⟩ := hcut.symm.exists_glue_left hcut'.symm (h₀ := id)
    continuousOn_id (injOn_id _) (image_id _) rfl rfl (hGc.mono hAc) (hGi.mono hAc) hGA
    (hGJ hcut.left.left_mem) (hGJ hcut.left.right_mem)
  have hkx : k x = x' := (hkA hx.1).trans hGx
  have hky : k y = y' := (hkA hy.1).trans hGy
  obtain ⟨K, hKc, hKi, hKimg, hKeq, hKB⟩ := exists_homeomorph_cell_of_crosscuts
    (Finset.univ : Finset Unit) hcut.isJordanCurve_right hcut'.isJordanCurve_right hkc hki hkimg
    (fun _ => B₂) (fun _ => B₂') (fun _ => x) (fun _ => y) (fun _ _ => a₂) (fun _ _ => b₂)
    (fun _ _ => Or.inr hx.1) (fun _ _ => Or.inr hy.1) (fun _ _ _ _ h => absurd rfl h)
    (fun _ _ => by rwa [hkx, hky]) (fun _ _ => by rwa [hkx, hky]) fun _ _ _ _ h => absurd rfl h
  -- the two maps agree on the crosscut
  obtain ⟨H, hHc, hHi, hHimg, hH₁, hH₂⟩ := hcut.exists_glue hcut' hGc hGi hGimg hKc hKi hKimg
    (fun z hz => ((hKeq (Or.inr hz)).trans (hkA hz)).symm) hGA
  refine ⟨H, hHc, hHi, hHimg, ?_, (hH₁.mono hAc).image_eq.trans hGA, ?_⟩
  · rintro z (hz | hz)
    · exact (hH₁ (Or.inr (Or.inl hz))).trans (hGJ hz)
    · exact (hH₂ (Or.inr (Or.inl hz))).trans ((hKeq (Or.inl hz)).trans (hkJ hz))
  · have c₁ : B₁ ⊆ cell (J₁ ∪ A) := by
      rintro z hz
      rcases b₁ hz with h | rfl | rfl
      exacts [Or.inl h, Or.inr (Or.inl hr.1), Or.inr (Or.inr hx.1)]
    have c₂ : B₂ ⊆ cell (J₂ ∪ A) := by
      rintro z hz
      rcases b₂ hz with h | rfl | rfl
      exacts [Or.inl h, Or.inr (Or.inr hx.1), Or.inr (Or.inr hy.1)]
    have c₃ : B₃ ⊆ cell (J₁ ∪ A) := by
      rintro z hz
      rcases b₃ hz with h | rfl | rfl
      exacts [Or.inl h, Or.inr (Or.inl hs.1), Or.inr (Or.inr hy.1)]
    rw [image_union, image_union, (hH₁.mono c₁).image_eq, (hH₂.mono c₂).image_eq,
      (hH₁.mono c₃).image_eq, hB₁, hB₃, hKB () (Finset.mem_univ _)]

/-- Two independent vectors are the images of the standard ones under a linear isomorphism. -/
theorem exists_equiv_of_linearIndependent {v w : ℂ} (h : LinearIndependent ℝ ![v, w]) :
    ∃ E : (ℝ × ℝ) ≃L[ℝ] ℂ, (E : ℝ × ℝ →L[ℝ] ℂ) = (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w := by
  let A : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have hA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h0
    obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.1 h x y h0
    rfl
  exact ⟨(LinearMap.linearEquivOfInjective (A : ℝ × ℝ →ₗ[ℝ] ℂ) hA
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv, rfl⟩

/-- Near a point of a curve `α` with derivative `v` at `u`, the curve and its parallels in another
direction `w` are the lines of a chart. -/
theorem exists_chart_of_curve {α : ℝ → ℂ} {u : ℝ} {v w : ℂ} (hv : HasStrictDerivAt α v u)
    (hli : LinearIndependent ℝ ![v, w]) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ, (0, 0) ∈ e.source ∧
      (∀ z, e z = α (u + z.1) + z.2 • w) ∧
      ∀ (β : ℝ → ℂ) (t : ℝ), HasDerivAt β w t → β t = α u →
        HasDerivAt (fun s => (e.symm (β s)).2) 1 t := by
  obtain ⟨E, hE'⟩ := exists_equiv_of_linearIndependent hli
  have hE (z) : E z = z.1 • v + z.2 • w := DFunLike.congr_fun hE' z
  have hΨ : HasStrictFDerivAt (fun z : ℝ × ℝ => α (u + z.1) + z.2 • w) (E : ℝ × ℝ →L[ℝ] ℂ)
      (0, 0) := by
    have h1 : HasStrictFDerivAt (fun z : ℝ × ℝ => u + z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (0, 0) := hasStrictFDerivAt_fst.const_add u
    have h2 : HasStrictFDerivAt α (ContinuousLinearMap.toSpanSingleton ℝ v)
        (u + ((0, 0) : ℝ × ℝ).1) := by
      rw [add_zero]
      exact hv.hasStrictFDerivAt
    refine ((h2.comp (0, 0) h1).add (hasStrictFDerivAt_snd.smul_const w)).congr_fderiv ?_
    ext <;> simp [hE]
  refine ⟨hΨ.toOpenPartialHomeomorph _, hΨ.mem_toOpenPartialHomeomorph_source, fun z => rfl,
    fun β t hβ e => ?_⟩
  have h0 : α (u + ((0, 0) : ℝ × ℝ).1) + ((0, 0) : ℝ × ℝ).2 • w = β t := by simp [e]
  have h1 : HasFDerivAt (hΨ.toOpenPartialHomeomorph _).symm (E.symm : ℂ →L[ℝ] ℝ × ℝ) (β t) :=
    h0 ▸ hΨ.to_localInverse.hasFDerivAt
  have h2 := hasFDerivAt_snd.comp_hasDerivAt t (h1.comp_hasDerivAt t hβ)
  have h3 : E.symm w = (0, 1) := E.symm_apply_eq.2 (by simp [hE])
  rw [ContinuousLinearEquiv.coe_coe, h3] at h2
  exact h2

/-- A function with derivative one at a zero changes its sign there. -/
theorem eventually_sign_of_hasDerivAt_one {f : ℝ → ℝ} {t : ℝ} (h : HasDerivAt f 1 t)
    (h0 : f t = 0) : (∀ᶠ s in 𝓝[>] t, 0 < f s) ∧ ∀ᶠ s in 𝓝[<] t, f s < 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds one_pos)
  have h2 {s : ℝ} (hs : 0 < slope f t s) : 0 < (s - t)⁻¹ * f s := by
    simpa [slope_def_field, h0, div_eq_inv_mul] using hs
  constructor
  · filter_upwards [h1.filter_mono (nhdsWithin_mono t fun s hs => hs.ne'), self_mem_nhdsWithin]
      with s hs hst
    exact (pos_iff_pos_of_mul_pos (h2 hs)).1 (inv_pos.2 (sub_pos.2 hst))
  · filter_upwards [h1.filter_mono (nhdsWithin_mono t fun s hs => hs.ne), self_mem_nhdsWithin]
      with s hs hst
    exact (neg_iff_neg_of_mul_pos (h2 hs)).1 (inv_lt_zero.2 (sub_neg.2 hst))

/-- **A transverse crossing changes the side.**  A curve that meets a crosscut transversally is not
in the first cell both before and after the crossing. -/
theorem not_eventually_mem_inside_left {J J₁ J₂ A : Set ℂ} {p q : ℂ}
    (h : IsCut J J₁ J₂ A p q) {α β : ℝ → ℂ} {a b u t : ℝ} {v w : ℂ}
    (hα : ContinuousOn α (Icc a b)) (hi : InjOn α (Icc a b)) (hA : α '' Icc a b = A)
    (hu : u ∈ Ioo a b) (hx : α u ∈ inside J) (hv : HasStrictDerivAt α v u)
    (hw : HasDerivAt β w t) (hβ : β t = α u) (hli : LinearIndependent ℝ ![v, w]) :
    ¬∀ᶠ s in 𝓝[≠] t, β s ∈ inside (J₁ ∪ A) := by
  intro H
  obtain ⟨e, he0, he, hder⟩ := exists_chart_of_curve hv hli
  have hex : e (0, 0) = α u := by simp [he]
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 e.open_source _ he0
  -- a square of the chart in which the crosscut is a line
  have hC : IsCompact (α '' (Icc a b \ ball u δ)) :=
    (isCompact_Icc.diff isOpen_ball).image_of_continuousOn (hα.mono sdiff_subset)
  have hxC : α u ∉ J₁ ∪ α '' (Icc a b \ ball u δ) := by
    rintro (h1 | ⟨u', hu', e'⟩)
    · exact inside_subset_compl hx (h.left_subset h1)
    · obtain rfl := hi hu'.1 (Ioo_subset_Icc_self hu) e'
      exact hu'.2 (mem_ball_self hδ)
  have hW := (e.isOpen_inter_preimage (h.left.isClosed.union hC.isClosed).isOpen_compl).inter
    ((isOpen_Ioo (a := a) (b := b)).preimage (by fun_prop : Continuous fun z : ℝ × ℝ => u + z.1))
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hW (0, 0)
    ⟨⟨he0, by rwa [mem_preimage, hex]⟩, by simpa using hu⟩
  have hline {z : ℝ × ℝ} (hz : z ∈ ball (0, 0) ε) (hzA : e z ∈ J₁ ∪ A) : z.2 = 0 := by
    have hz' := (hεs hz).1
    rcases hzA with h1 | h1
    · exact absurd (Or.inl h1) hz'.2
    · rw [← hA] at h1
      obtain ⟨u', hu', e'⟩ := h1
      have hd : u' ∈ ball u δ := by
        by_contra hd
        exact hz'.2 (Or.inr ⟨u', ⟨hu', hd⟩, e'⟩)
      have hd' : (u' - u, (0 : ℝ)) ∈ e.source := hδs ((ball_prod_same (0 : ℝ) 0 δ).subset
        ⟨by simpa [Real.dist_eq] using hd, mem_ball_self hδ⟩)
      have := e.injOn hz'.1 hd' (by rw [← e', he]; simp)
      rw [this]
  -- the two halves of the square
  have half {P : ℝ → Prop} (hP : ∀ r, P r → r ≠ 0) (hc : Convex ℝ {r | P r}) {z : ℝ × ℝ}
      (hz : z ∈ ball (0, 0) ε) (hzP : P z.2) (hzi : e z ∈ inside (J₁ ∪ A)) :
      ∀ z ∈ ball (0, 0) ε, P z.2 → e z ∈ inside (J₁ ∪ A) := by
    have hcc : Convex ℝ (ball ((0, 0) : ℝ × ℝ) ε ∩ {z | P z.2}) :=
      (convex_ball _ _).inter (hc.linear_preimage (LinearMap.snd ℝ ℝ ℝ))
    have := subset_inside_of_isPreconnected (K := J₁ ∪ A)
      (hcc.isPreconnected.image e (e.continuousOn.mono fun z hz => (hεs hz.1).1.1))
      (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩ hzA; exact hP _ hz.2 (hline hz.1 hzA)))
      (mem_image_of_mem e ⟨hz, hzP⟩) hzi
    exact fun z hz hzP => this (mem_image_of_mem e ⟨hz, hzP⟩)
  -- the curve `β` meets both halves
  have hxt : α u ∈ e.target := hex ▸ e.map_source he0
  have hsym : e.symm (α u) = (0, 0) := by rw [← hex, e.left_inv he0]
  have hnear : ∀ᶠ s in 𝓝 t, e.symm (β s) ∈ ball (0, 0) ε ∧ e (e.symm (β s)) = β s := by
    have h1 : ∀ᶠ y in 𝓝 (α u), e.symm y ∈ ball (0, 0) ε ∧ e (e.symm y) = y :=
      ((e.continuousAt_symm hxt).eventually_mem (by rw [hsym]; exact ball_mem_nhds _ hε)).and
        (e.eventually_right_inverse hxt)
    exact (hβ ▸ hw.continuousAt : Tendsto β (𝓝 t) (𝓝 (α u))).eventually h1
  obtain ⟨hpos, hneg⟩ := eventually_sign_of_hasDerivAt_one (hder β t hw hβ) (by rw [hβ, hsym])
  obtain ⟨s₁, ⟨h1, h1'⟩, h2, h3⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and (hpos.and
    (H.filter_mono (nhdsWithin_mono t fun s hs => hs.ne')))).exists
  obtain ⟨s₂, ⟨h4, h4'⟩, h5, h6⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and (hneg.and
    (H.filter_mono (nhdsWithin_mono t fun s hs => hs.ne)))).exists
  have hp := half (P := fun r => 0 < r) (fun r hr => hr.ne') (convex_Ioi 0) h1 h2 (h1'.symm ▸ h3)
  have hn := half (P := fun r => r < 0) (fun r hr => hr.ne) (convex_Iio 0) h4 h5 (h4'.symm ▸ h6)
  -- but the second cell comes near the crossing, too
  have hcl : α u ∈ closure (inside (J₂ ∪ A)) := by
    rw [h.isJordanCurve_right.closure_inside]
    exact Or.inr (Or.inr (hA ▸ mem_image_of_mem α (Ioo_subset_Icc_self hu)))
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hcl _ (hex ▸ e.image_mem_nhds he0
    (ball_mem_nhds (0, 0) hε))
  obtain ⟨z, hz, rfl⟩ := hy
  rcases lt_trichotomy z.2 0 with h0 | h0 | h0
  · exact disjoint_left.1 h.disjoint_inside (hn z hz h0) hy'
  · refine inside_subset_compl hy' (Or.inr ?_)
    rw [he, h0, zero_smul, add_zero, ← hA]
    exact mem_image_of_mem α (Ioo_subset_Icc_self (hεs hz).2)
  · exact disjoint_left.1 h.disjoint_inside (hp z hz h0) hy'

/-- Two crosscuts that cross transversally at exactly two points, the ends of the second one on one
side of the first: the second crosscut enters the other cell and returns. -/
theorem isReturn_of_transverse {J₁ J₂ : Set ℂ} {α β : ℝ → ℂ} {a b c d t₁ t₂ : ℝ}
    (h : IsCut (J₁ ∪ J₂) J₁ J₂ (α '' Icc a b) (α a) (α b)) (hα : ContinuousOn α (Icc a b))
    (hαi : InjOn α (Icc a b)) (hβ : ContinuousOn β (Icc c d)) (hβi : InjOn β (Icc c d))
    (hin : ∀ t ∈ Ioo c d, β t ∈ inside (J₁ ∪ J₂)) (hc : β c ∈ J₁ \ {α a, α b})
    (hd : β d ∈ J₁ \ {α a, α b}) (h₁ : c < t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ < d)
    (hcross : ∀ t ∈ Icc c d, β t ∈ α '' Icc a b ↔ t = t₁ ∨ t = t₂)
    (htr : ∀ u ∈ Ioo a b, ∀ t ∈ Ioo c d, β t = α u → ∃ v w, HasStrictDerivAt α v u ∧
      HasDerivAt β w t ∧ LinearIndependent ℝ ![v, w]) :
    IsReturn J₁ J₂ (α '' Icc a b) (β '' Icc c d) (α a) (α b) (β c) (β d) := by
  have m₁ : t₁ ∈ Ioo c d := ⟨h₁, h₁₂.trans h₂⟩
  have m₂ : t₂ ∈ Ioo c d := ⟨h₁.trans h₁₂, h₂⟩
  have hJA : ∀ z ∈ inside (J₁ ∪ J₂), z ∉ ({α a, α b} : Set ℂ) := by
    rintro z hz (rfl | rfl)
    exacts [inside_subset_compl hz h.left_mem, inside_subset_compl hz h.right_mem]
  have e₁ : β t₁ ∈ α '' Icc a b \ {α a, α b} :=
    ⟨(hcross _ (Ioo_subset_Icc_self m₁)).2 (Or.inl rfl), hJA _ (hin _ m₁)⟩
  have e₂ : β t₂ ∈ α '' Icc a b \ {α a, α b} :=
    ⟨(hcross _ (Ioo_subset_Icc_self m₂)).2 (Or.inr rfl), hJA _ (hin _ m₂)⟩
  have s₁ : Icc c t₁ ⊆ Icc c d := Icc_subset_Icc_right m₁.2.le
  have s₂ : Icc t₁ t₂ ⊆ Icc c d := Icc_subset_Icc h₁.le h₂.le
  have s₃ : Icc t₂ d ⊆ Icc c d := Icc_subset_Icc_left m₂.1.le
  have a₁ : IsArc (β '' Icc c t₁) (β c) (β t₁) := IsArc.of_Icc h₁ (hβ.mono s₁) (hβi.mono s₁)
  have a₂ : IsArc (β '' Icc t₁ t₂) (β t₁) (β t₂) := IsArc.of_Icc h₁₂ (hβ.mono s₂) (hβi.mono s₂)
  have a₃ : IsArc (β '' Icc t₂ d) (β d) (β t₂) :=
    (IsArc.of_Icc h₂ (hβ.mono s₃) (hβi.mono s₃)).symm
  have b₁ : β '' Icc c t₁ ⊆ inside (J₁ ∪ α '' Icc a b) ∪ {β c, β t₁} := by
    refine h.subset_inside_left_of_inter_eq a₁ hc ?_ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with rfl | h0
      exacts [Or.inr (Or.inl rfl), Or.inl (hin t ⟨h0, ht.2.trans_lt m₁.2⟩)]
    · rintro _ ⟨⟨t, ht, rfl⟩, h0⟩
      rcases (hcross t (s₁ ht)).1 h0 with rfl | rfl
      exacts [rfl, absurd ht.2 h₁₂.not_ge]
    · exact singleton_subset_iff.2 ⟨a₁.right_mem, e₁.1⟩
  have b₃ : β '' Icc t₂ d ⊆ inside (J₁ ∪ α '' Icc a b) ∪ {β d, β t₂} := by
    refine h.subset_inside_left_of_inter_eq a₃ hd ?_ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl | h0
      exacts [Or.inr (Or.inl rfl), Or.inl (hin t ⟨m₂.1.trans_le ht.1, h0⟩)]
    · rintro _ ⟨⟨t, ht, rfl⟩, h0⟩
      rcases (hcross t (s₃ ht)).1 h0 with rfl | rfl
      exacts [absurd ht.1 h₁₂.not_ge, rfl]
    · exact singleton_subset_iff.2 ⟨a₃.right_mem, e₂.1⟩
  have b₂ : β '' Ioo t₁ t₂ ⊆ inside (J₁ ∪ α '' Icc a b) ∪ inside (J₂ ∪ α '' Icc a b) := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Ioo c d := ⟨h₁.trans ht.1, ht.2.trans h₂⟩
    have h0 := h.inside_eq.subset (hin t ht')
    refine h0.resolve_right fun h0 => ?_
    rcases (hcross t (Ioo_subset_Icc_self ht')).1 h0.1 with rfl | rfl
    exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
  refine ⟨h, hc, hd, β t₁, e₁, β t₂, e₂, _, _, _, ⟨a₁, a₂, a₃⟩, ?_, ?_, b₁, ?_, b₃⟩
  · rw [← image_union, ← image_union, Icc_union_Icc_eq_Icc h₁.le h₁₂.le,
      Icc_union_Icc_eq_Icc m₂.1.le h₂.le]
  · rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    obtain rfl := hβi (s₃ ht) (s₁ hs) e
    exact (hs.2.trans_lt h₁₂).not_ge ht.1
  · -- the middle arc is not in the first cell, as the crossing is transverse
    rcases (isPreconnected_Ioo.image β (hβ.mono (Ioo_subset_Icc_self.trans s₂))).subset_or_subset
      h.isJordanCurve_left.isOpen_inside h.isJordanCurve_right.isOpen_inside h.disjoint_inside b₂
      with h0 | h0
    · exfalso
      obtain ⟨u, hu, e⟩ := e₁.1
      have hu' : u ∈ Ioo a b := by
        refine ⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩
        · rintro rfl
          exact e₁.2 (Or.inl e.symm)
        · rintro rfl
          exact e₁.2 (Or.inr e.symm)
      obtain ⟨v, w, hv, hw, hli⟩ := htr u hu' t₁ m₁ e.symm
      refine not_eventually_mem_inside_left h hα hαi rfl hu' (e ▸ hin _ m₁) hv hw e.symm hli ?_
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds h₁ h₁₂), self_mem_nhdsWithin] with t ht ht'
      rcases lt_or_gt_of_ne ht' with h1 | h1
      · refine (b₁ (mem_image_of_mem β ⟨ht.1.le, h1.le⟩)).resolve_right ?_
        rintro (h2 | h2)
        · exact ht.1.ne' (hβi ⟨ht.1.le, (h1.trans m₁.2).le⟩ ⟨le_rfl, (m₁.1.trans m₁.2).le⟩ h2)
        · exact h1.ne (hβi ⟨ht.1.le, (h1.trans m₁.2).le⟩ (Ioo_subset_Icc_self m₁) h2)
      · exact h0 (mem_image_of_mem β ⟨h1, ht.2⟩)
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases ht.2.eq_or_lt with rfl | h2
        exacts [Or.inr (Or.inr rfl), Or.inl (h0 (mem_image_of_mem β ⟨h1, h2⟩))]

end Published3.Links.FingerMoves
