/-
Moving an arc of a ribbon of a diagram inside a chart, along a family of plane curves.
-/
import Canon.Lemmas.RibbonGraph.Tail.Cont

/-!
# Moving an arc of a ribbon inside a chart

Let an arc of a ribbon of a diagram without coupons be the image of a plane curve under a chart
of a surface, framed by the normal vector of the chart. If the plane curve is moved in a smooth
family of embedded curves that is fixed near the two ends of the arc, and the images of the
curves under the chart stay embedded and away from the rest of the diagram, then the diagrams of
the family exist and their tangles are fixed-end isotopic.

* `RibbonGraphB.linearIndependent_chartNormal`: the normal vector of an immersed chart is
  independent of every non-zero tangent vector.
* `RibbonGraphB.Diagram.exists_hasStrands_of_chartArc`: the diagram in which the arc is replaced
  by the image of a second plane curve.
* `RibbonGraphB.Diagram.exists_fixedEndIsotopic_of_chartFamily`: the isotopy along a family.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### The normal vector of a chart -/

/-- The normal vector of a chart at a point where the chart is an immersion is independent of
the image of every non-zero vector of the plane under the derivative of the chart. -/
theorem linearIndependent_chartNormal {K : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ}
    (hq : Function.Injective (fderiv ℝ K q)) {w : ℝ × ℝ} (hw : w ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ K q w, chartNormal K q] := by
  rw [fderiv_apply_eq_partials]
  refine linearIndependent_cross3 (linearIndependent_partials hq) ?_
  rw [← fderiv_apply_eq_partials]
  intro h0
  exact hw (hq (h0.trans (map_zero _).symm))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-! ### Replacing an arc by the image of a plane curve -/

/-- **Replacing an arc that lies in a chart.** Let `E` be a diagram without coupons and let the
ribbon `ρ`, not an annulus, be the image `K ∘ κ₀` of a plane curve under a chart `K` for the
parameters of a window `[a', b']` inside `(0, 1)`, framed there by the normal vector of the
chart. Let `κ` be a second plane curve that agrees with `κ₀` outside `(a, b)`, where
`a' < a` and `b < b'`. If `κ` is injective with non-zero velocity on the window, the chart is an
injective immersion on the image of the window under `κ`, and the points `K (κ s)` with
`a < s < b` lie in the open cube and on no other part of the diagram, then there is a diagram
with the same graph and colours whose ribbons are those of `E`, except that `ρ` is `K ∘ κ` on
the window, framed by the normal vector of the chart. -/
theorem exists_hasStrands_of_chartArc (E : Diagram A B) (h0 : E.graph.coupons = 0)
    (ρ : Fin E.graph.ribbons) (hρ : E.graph.annular ρ = false) {K : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hK : ContDiff ℝ ∞ K) {κ κ₀ : ℝ → ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ₀ : ContDiff ℝ ∞ κ₀)
    {a b a' b' : ℝ} (ha' : 0 < a') (haa : a' < a) (hbb : b < b') (hb' : b' < 1)
    (hstrand : ∀ s ∈ Icc a' b', E.strand ρ s = K (κ₀ s))
    (hframe : ∀ s ∈ Icc a' b', E.framing ρ s = chartNormal K (κ₀ s))
    (hfix : ∀ s, s ∉ Ioo a b → κ s = κ₀ s) (hinj : InjOn κ (Icc a' b'))
    (hreg : ∀ s ∈ Icc a' b', deriv κ s ≠ 0) (hKinj : InjOn K (κ '' Icc a' b'))
    (hKimm : ∀ s ∈ Icc a' b', Function.Injective (fderiv ℝ K (κ s)))
    (hcube : ∀ s ∈ Ioo a b, K (κ s) ∈ openCube)
    (hclear : ∀ s ∈ Ioo a b, ∀ r, ∀ s' ∈ Icc (0 : ℝ) 1, E.strand r s' = K (κ s) →
      r = ρ ∧ s' ∈ Icc a' b') :
    ∃ E' : Diagram A B, ∃ h : E'.HasStrands E.graph
        (fun r s => E.strand r s + if r = ρ then K (κ s) - K (κ₀ s) else 0)
        (fun r s => E.framing r s +
          if r = ρ then chartNormal K (κ s) - chartNormal K (κ₀ s) else 0),
      ∀ r, E'.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r := by
  classical
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin E.graph.ribbons → ℝ → ℝ × ℝ × ℝ, γ = fun r s =>
      E.strand r s + if r = ρ then K (κ s) - K (κ₀ s) else 0 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin E.graph.ribbons → ℝ → ℝ × ℝ × ℝ, ν = fun r s =>
      E.framing r s + if r = ρ then chartNormal K (κ s) - chartNormal K (κ₀ s) else 0 :=
    ⟨_, rfl⟩
  have hN := contDiff_chartNormal hK
  -- away from the moving arc nothing changes
  have F1 : ∀ r s, (r ≠ ρ ∨ s ∉ Ioo a b) → γ r s = E.strand r s ∧ ν r s = E.framing r s := by
    intro r s h
    rw [hγ, hν]
    by_cases hr : r = ρ
    · have hs : s ∉ Ioo a b := h.resolve_left (not_not.2 hr)
      simp [hr, hfix s hs]
    · simp [hr]
  -- on the window the ribbon is the image of the new curve
  have F2 : ∀ s ∈ Icc a' b', γ ρ s = K (κ s) ∧ ν ρ s = chartNormal K (κ s) := by
    intro s hs
    rw [hγ, hν]
    simp [hstrand s hs, hframe s hs]
  have hwin : ∀ s ∈ Ioo a b, s ∈ Icc a' b' := fun s hs =>
    ⟨(haa.trans hs.1).le, (hs.2.trans hbb).le⟩
  have hlev : ∀ e : Bool, level e ∉ Icc a b := by
    intro e
    cases e
    · simp only [level, Bool.false_eq_true, if_false, mem_Icc, not_and, not_le]
      intro h
      linarith
    · simp only [level, if_true, mem_Icc, not_and, not_le]
      intro h
      linarith
  have hγs : ∀ r, ContDiff ℝ ∞ (γ r) := by
    intro r
    rw [hγ]
    by_cases hr : r = ρ
    · simp only [hr, if_true]
      exact (E.strand_contDiff ρ).add ((hK.comp hκ).sub (hK.comp hκ₀))
    · simp only [hr, if_false]
      exact (E.strand_contDiff r).add contDiff_const
  have hνs : ∀ r, ContDiff ℝ ∞ (ν r) := by
    intro r
    rw [hν]
    by_cases hr : r = ρ
    · simp only [hr, if_true]
      exact (E.framing_contDiff ρ).add ((hN.comp hκ).sub (hN.comp hκ₀))
    · simp only [hr, if_false]
      exact (E.framing_contDiff r).add contDiff_const
  -- a point of the moved diagram on the moving arc is a point of the arc
  have key : ∀ r s, s ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Ioo a b, γ r s = K (κ t) → r = ρ ∧ s = t := by
    intro r s hs t ht h
    by_cases hw : r = ρ ∧ s ∈ Icc a' b'
    · obtain ⟨rfl, hsw⟩ := hw
      rw [(F2 s hsw).1] at h
      exact ⟨rfl, hinj hsw (hwin t ht)
        (hKinj (mem_image_of_mem _ hsw) (mem_image_of_mem _ (hwin t ht)) h)⟩
    · have hnm : r ≠ ρ ∨ s ∉ Ioo a b := by
        by_contra hc
        push Not at hc
        exact hw ⟨hc.1, hwin s hc.2⟩
      rw [(F1 r s hnm).1] at h
      exact absurd (hclear t ht r s hs h) hw
  refine ⟨{
    graph := E.graph
    colouring := E.colouring
    strand := γ
    framing := ν
    plaque := E.plaque
    boundary_covered := fun top p hp => by
      obtain ⟨e, he, he'⟩ := E.boundary_covered top p hp
      refine ⟨e, he, ?_⟩
      rw [(F1 e.1 (level e.2) (Or.inr fun h => hlev e.2 (Ioo_subset_Icc_self h))).1]
      exact he'
    plaque_upward := E.plaque_upward
    strand_contDiff := hγs
    framing_contDiff := hνs
    plaque_contDiff := E.plaque_contDiff
    framing_independent := fun r s hs => by
      by_cases hm : r = ρ ∧ s ∈ Ioo a' b'
      · obtain ⟨rfl, hs'⟩ := hm
        have hev : γ r =ᶠ[𝓝 s] fun s => K (κ s) := by
          filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with t ht
            using (F2 t (Ioo_subset_Icc_self ht)).1
        have hd : deriv (γ r) s = fderiv ℝ K (κ s) (deriv κ s) := by
          rw [hev.deriv_eq]
          exact ((hK.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
            (hκ.differentiable (by simp) s).hasDerivAt).deriv
        rw [hd, (F2 s (Ioo_subset_Icc_self hs')).2]
        exact linearIndependent_chartNormal (hKimm s (Ioo_subset_Icc_self hs'))
          (hreg s (Ioo_subset_Icc_self hs'))
      · have hout : r ≠ ρ ∨ s ∉ Icc a b := by
          by_contra hc
          push Not at hc
          exact hm ⟨hc.1, haa.trans_le hc.2.1, hc.2.2.trans_lt hbb⟩
        have hev : γ r =ᶠ[𝓝 s] E.strand r := by
          rcases hout with h | h
          · exact Filter.Eventually.of_forall fun t => (F1 r t (Or.inl h)).1
          · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with t ht
              using (F1 r t (Or.inr fun h' => ht (Ioo_subset_Icc_self h'))).1
        have hfr : ν r s = E.framing r s :=
          (F1 r s (hout.imp_right fun h h' => h (Ioo_subset_Icc_self h'))).2
        rw [hev.deriv_eq, hfr]
        exact E.framing_independent r s hs
    plaque_immersion := E.plaque_immersion
    annular_periodic := fun r hr => by
      have hrρ : r ≠ ρ := fun h => by
        rw [h, hρ] at hr
        exact Bool.false_ne_true hr
      have e1 : γ r = E.strand r := funext fun s => (F1 r s (Or.inl hrρ)).1
      have e2 : ν r = E.framing r := funext fun s => (F1 r s (Or.inl hrρ)).2
      rw [e1, e2]
      exact E.annular_periodic r hr
    strand_injective := fun r r' s s' hs hs' h => by
      by_cases hm : r = ρ ∧ s ∈ Ioo a b
      · obtain ⟨rfl, hsab⟩ := hm
        rw [(F2 s (hwin s hsab)).1] at h
        obtain ⟨h1, h2⟩ := key r' s' hs' s hsab h.symm
        exact ⟨h1.symm, Or.inl h2.symm⟩
      · by_cases hm' : r' = ρ ∧ s' ∈ Ioo a b
        · obtain ⟨rfl, hsab⟩ := hm'
          rw [(F2 s' (hwin s' hsab)).1] at h
          obtain ⟨h1, h2⟩ := key r s hs s' hsab h
          exact ⟨h1, Or.inl h2⟩
        · rw [(F1 r s (not_and_or.1 hm)).1, (F1 r' s' (not_and_or.1 hm')).1] at h
          exact E.strand_injective r r' s s' hs hs' h
    plaque_injective := E.plaque_injective
    strand_plaque := fun r c => (Fin.cast h0 c).elim0
    legs_attached := fun c => (Fin.cast h0 c).elim0
    strand_mem_openCube := fun r s hs h => by
      by_cases hm : r = ρ ∧ s ∈ Ioo a b
      · obtain ⟨rfl, hsab⟩ := hm
        rw [(F2 s (hwin s hsab)).1]
        exact hcube s hsab
      · rw [(F1 r s (not_and_or.1 hm)).1]
        exact E.strand_mem_openCube r s hs h
    plaque_mem_openCube := E.plaque_mem_openCube
    free_end := fun e he => by
      obtain ⟨top, p, hp, hcol, hdir, hv⟩ := E.free_end e he
      refine ⟨top, p, hp, hcol, hdir, ?_⟩
      have e0 := F1 e.1 (level e.2) (Or.inr fun h => hlev e.2 (Ioo_subset_Icc_self h))
      have hevn : ∀ᶠ s in 𝓝 (level e.2), s ∉ Icc a b :=
        isClosed_Icc.isOpen_compl.mem_nhds (hlev e.2)
      refine ⟨by rw [e0.1]; exact hv.1, by rw [e0.2]; exact hv.2.1, ?_⟩
      filter_upwards [hv.2.2, nhdsWithin_le_nhds hevn] with s hs hs'
      have e1 := F1 e.1 s (Or.inr fun h => hs' (Ioo_subset_Icc_self h))
      rw [e1.1, e1.2, e0.2]
      exact hs }, ⟨rfl, fun r t => ⟨?_, ?_⟩⟩, fun r => rfl⟩
  · show γ r t = _
    rw [hγ]
  · show ν r t = _
    rw [hν]

/-! ### The isotopy along a family of plane curves -/

/-- **Moving an arc inside a chart.** Let `E` be a diagram without coupons between centred
boundaries and let the ribbon `ρ`, not an annulus, be the image `K ∘ c (0, ·)` of a plane curve
under a chart `K` for the parameters of a window `[a', b']` inside `(0, 1)`, framed there by the
normal vector of the chart. Let `c (u, ·)` be a jointly smooth family of plane curves that do
not depend on `u` outside `(a, b)`, where `a' < a` and `b < b'`. Suppose that at every time
`u ∈ [0, 1]` the curve `c (u, ·)` is injective with non-zero velocity on the window, the chart
is an injective immersion on the image of the window, and the points `K (c (u, s))` with
`a < s < b` lie in the open cube and on no other part of the diagram `E`. Then there is a diagram
with the same graph and colours whose ribbons are those of `E`, except that `ρ` is
`K ∘ c (1, ·)` on the window, framed by the normal vector of the chart; and its tangles are
fixed-end isotopic to the tangles of `E`. -/
theorem exists_fixedEndIsotopic_of_chartFamily (hA : A.IsCentred) (hB : B.IsCentred)
    (E : Diagram A B) (h0 : E.graph.coupons = 0) (ρ : Fin E.graph.ribbons)
    (hρ : E.graph.annular ρ = false) {K : ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    {c : ℝ × ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) {a b a' b' : ℝ} (ha' : 0 < a') (haa : a' < a)
    (hbb : b < b') (hb' : b' < 1)
    (hstrand : ∀ s ∈ Icc a' b', E.strand ρ s = K (c (0, s)))
    (hframe : ∀ s ∈ Icc a' b', E.framing ρ s = chartNormal K (c (0, s)))
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, s ∉ Ioo a b → c (u, s) = c (0, s))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => c (u, s)) (Icc a' b'))
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a' b', deriv (fun s => c (u, s)) s ≠ 0)
    (hKinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn K ((fun s => c (u, s)) '' Icc a' b'))
    (hKimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a' b',
      Function.Injective (fderiv ℝ K (c (u, s))))
    (hcube : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo a b, K (c (u, s)) ∈ openCube)
    (hclear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo a b, ∀ r, ∀ s' ∈ Icc (0 : ℝ) 1,
      E.strand r s' = K (c (u, s)) → r = ρ ∧ s' ∈ Icc a' b') :
    ∃ E' : Diagram A B, ∃ h : E'.HasStrands E.graph
        (fun r s => E.strand r s + if r = ρ then K (c (1, s)) - K (c (0, s)) else 0)
        (fun r s => E.framing r s +
          if r = ρ then chartNormal K (c (1, s)) - chartNormal K (c (0, s)) else 0),
      (∀ r, E'.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
      ∀ {n k : ℕ} {T T' : FramedTangleB n k}, E.IsTangle T → E'.IsTangle T' →
        T.FixedEndIsotopic T' := by
  classical
  have hθ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hθs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hN := contDiff_chartNormal hK
  have hc0 : ContDiff ℝ ∞ fun s : ℝ => c (0, s) := hc.comp (contDiff_const.prodMk contDiff_id)
  have hcu : ∀ u : ℝ, ContDiff ℝ ∞ fun s : ℝ => c (u, s) := fun u =>
    hc.comp (contDiff_const.prodMk contDiff_id)
  -- the diagrams of the family
  have hE : ∀ u : ℝ, ∃ D : Diagram A B, ∃ h : D.HasStrands E.graph
      (fun r s => E.strand r s +
        if r = ρ then K (c (Real.smoothTransition u, s)) - K (c (0, s)) else 0)
      (fun r s => E.framing r s + if r = ρ then
        chartNormal K (c (Real.smoothTransition u, s)) - chartNormal K (c (0, s)) else 0),
      ∀ r, D.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r := fun u =>
    E.exists_hasStrands_of_chartArc h0 ρ hρ hK (hcu _) hc0 ha' haa hbb hb' hstrand hframe
      (hfix _ (hθ u)) (hinj _ (hθ u)) (hreg _ (hθ u)) (hKinj _ (hθ u)) (hKimm _ (hθ u))
      (hcube _ (hθ u)) (hclear _ (hθ u))
  obtain ⟨E', h', hcol⟩ := hE 1
  simp only [Real.smoothTransition.one] at h'
  refine ⟨E', h', hcol, fun {n k T T'} hT hT' => ?_⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ, γ = fun r z =>
      E.strand r z.2 +
        if r = ρ then K (c (Real.smoothTransition z.1, z.2)) - K (c (0, z.2)) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ, ν = fun r z =>
      E.framing r z.2 + if r = ρ then
        chartNormal K (c (Real.smoothTransition z.1, z.2)) - chartNormal K (c (0, z.2))
      else 0 := ⟨_, rfl⟩
  have hcθ : ContDiff ℝ ∞ fun z : ℝ × ℝ => c (Real.smoothTransition z.1, z.2) :=
    hc.comp ((hθs.comp contDiff_fst).prodMk contDiff_snd)
  have hc0' : ContDiff ℝ ∞ fun z : ℝ × ℝ => c (0, z.2) :=
    hc.comp (contDiff_const.prodMk contDiff_snd)
  have hγs : ∀ r, ContDiff ℝ ∞ (γ r) := by
    intro r
    rw [hγ]
    by_cases hr : r = ρ
    · simp only [hr, if_true]
      exact ((E.strand_contDiff ρ).comp contDiff_snd).add ((hK.comp hcθ).sub (hK.comp hc0'))
    · simp only [hr, if_false]
      exact ((E.strand_contDiff r).comp contDiff_snd).add contDiff_const
  have hνs : ∀ r, ContDiff ℝ ∞ (ν r) := by
    intro r
    rw [hν]
    by_cases hr : r = ρ
    · simp only [hr, if_true]
      exact ((E.framing_contDiff ρ).comp contDiff_snd).add ((hN.comp hcθ).sub (hN.comp hc0'))
    · simp only [hr, if_false]
      exact ((E.framing_contDiff r).comp contDiff_snd).add contDiff_const
  have hfam : ∀ u ∈ Ioo (-1 : ℝ) 2, ∃ D : Diagram A B,
      D.HasStrands E.graph (fun r t => γ r (u, t)) fun r t => ν r (u, t) := by
    intro u _
    obtain ⟨D, h, -⟩ := hE u
    refine ⟨D, ?_⟩
    rw [hγ, hν]
    exact h
  have hD0 : E.HasStrands E.graph (fun r t => γ r (0, t)) fun r t => ν r (0, t) := by
    refine ⟨rfl, fun r t => ⟨?_, ?_⟩⟩
    · rw [hγ]
      simp [Real.smoothTransition.zero]
    · rw [hν]
      simp [Real.smoothTransition.zero]
  have hD1 : E'.HasStrands E.graph (fun r t => γ r (1, t)) fun r t => ν r (1, t) := by
    rw [hγ, hν]
    simp only [Real.smoothTransition.one]
    exact h'
  exact IsTangle.fixedEndIsotopic_of_hasStrands h0 hA hB (a := -1) (b := 2)
    (fun r => (hγs r).contDiffOn) (fun r => (hνs r).contDiffOn) hfam (s := 0) (s' := 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hD0 hD1 hT hT'

end Diagram

end RibbonGraphB

end
