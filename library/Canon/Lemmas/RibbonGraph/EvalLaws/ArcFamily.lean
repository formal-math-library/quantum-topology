/-
Moving an arc of a ribbon of a diagram without coupons along a family of space curves.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Family

/-!
# Moving an arc of a ribbon

An arc of a ribbon of a diagram without coupons, away from the two ends of the ribbon, is
replaced by another framed arc with the same germs at its two ends. If the new arc is embedded,
lies in the open cube and meets no other part of the diagram, the result is a diagram with the
same graph. If the arc is moved in a smooth family of such arcs, the tangles of the first and
the last diagram are fixed-end isotopic.

* `RibbonGraphB.Diagram.exists_hasStrands_of_arc`: the diagram with the new arc.
* `RibbonGraphB.Diagram.exists_fixedEndIsotopic_of_arcFamily`: the isotopy along a family.
* `RibbonGraphB.Diagram.exists_fixedEndIsotopic_of_spaceChartFamily`: the same for a family of
  curves in a chart of space, framed by the images of vector fields of the chart.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- **Replacing an arc of a ribbon.** Let `E` be a diagram without coupons and `ρ` a ribbon of
`E` that is not an annulus. Let `g` be a smooth curve with a smooth vector field `n` that agree
with the ribbon `ρ` and its framing outside an open interval `(a, b)` with `0 < a` and
`b < 1`. If `g` is injective on `(a, b)`, its velocity and `n` are linearly independent on
`[a, b]`, and the points `g s` with `a < s < b` lie in the open cube and are not points of `E`
other than points of the arc of `ρ` over `(a, b)`, then there is a diagram with the same graph
and colours whose ribbons are those of `E`, except that `ρ` is replaced by `g`, framed by
`n`. -/
theorem exists_hasStrands_of_arc (E : Diagram A B) (h0 : E.graph.coupons = 0)
    (ρ : Fin E.graph.ribbons) (hρ : E.graph.annular ρ = false) {g n : ℝ → ℝ × ℝ × ℝ}
    (hg : ContDiff ℝ ∞ g) (hn : ContDiff ℝ ∞ n) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hfix : ∀ s, s ∉ Ioo a b → g s = E.strand ρ s ∧ n s = E.framing ρ s)
    (hinj : InjOn g (Ioo a b))
    (hind : ∀ s ∈ Icc a b, LinearIndependent ℝ ![deriv g s, n s])
    (hcube : ∀ s ∈ Ioo a b, g s ∈ openCube)
    (hclear : ∀ s ∈ Ioo a b, ∀ r, ∀ s' ∈ Icc (0 : ℝ) 1, E.strand r s' = g s →
      r = ρ ∧ s' ∈ Ioo a b) :
    ∃ E' : Diagram A B, ∃ h : E'.HasStrands E.graph (Function.update E.strand ρ g)
        (Function.update E.framing ρ n),
      ∀ r, E'.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r := by
  classical
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin E.graph.ribbons → ℝ → ℝ × ℝ × ℝ,
      γ = Function.update E.strand ρ g := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin E.graph.ribbons → ℝ → ℝ × ℝ × ℝ,
      ν = Function.update E.framing ρ n := ⟨_, rfl⟩
  have F2 : γ ρ = g ∧ ν ρ = n := by
    rw [hγ, hν]
    simp
  have F3 : ∀ r, r ≠ ρ → γ r = E.strand r ∧ ν r = E.framing r := by
    intro r hr
    rw [hγ, hν]
    simp [Function.update_of_ne hr]
  -- away from the moving arc nothing changes
  have F1 : ∀ r s, (r ≠ ρ ∨ s ∉ Ioo a b) → γ r s = E.strand r s ∧ ν r s = E.framing r s := by
    intro r s h
    by_cases hr : r = ρ
    · subst hr
      rw [F2.1, F2.2]
      exact hfix s (h.resolve_left (not_not.2 rfl))
    · rw [(F3 r hr).1, (F3 r hr).2]
      exact ⟨rfl, rfl⟩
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
    by_cases hr : r = ρ
    · subst hr
      rw [F2.1]
      exact hg
    · rw [(F3 r hr).1]
      exact E.strand_contDiff r
  have hνs : ∀ r, ContDiff ℝ ∞ (ν r) := by
    intro r
    by_cases hr : r = ρ
    · subst hr
      rw [F2.2]
      exact hn
    · rw [(F3 r hr).2]
      exact E.framing_contDiff r
  -- a point of the new diagram on the moving arc is a point of the arc
  have key : ∀ r s, s ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Ioo a b, γ r s = g t → r = ρ ∧ s = t := by
    intro r s hs t ht h
    by_cases hw : r = ρ ∧ s ∈ Ioo a b
    · obtain ⟨rfl, hsw⟩ := hw
      rw [F2.1] at h
      exact ⟨rfl, hinj hsw ht h⟩
    · rw [(F1 r s (not_and_or.1 hw)).1] at h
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
      by_cases hm : r = ρ ∧ s ∈ Icc a b
      · obtain ⟨rfl, hs'⟩ := hm
        rw [F2.1, F2.2]
        exact hind s hs'
      · have hout : r ≠ ρ ∨ s ∉ Icc a b := not_and_or.1 hm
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
      rw [(F3 r hrρ).1, (F3 r hrρ).2]
      exact E.annular_periodic r hr
    strand_injective := fun r r' s s' hs hs' h => by
      by_cases hm : r = ρ ∧ s ∈ Ioo a b
      · obtain ⟨rfl, hsab⟩ := hm
        rw [F2.1] at h
        obtain ⟨h1, h2⟩ := key r' s' hs' s hsab h.symm
        exact ⟨h1.symm, Or.inl h2.symm⟩
      · by_cases hm' : r' = ρ ∧ s' ∈ Ioo a b
        · obtain ⟨rfl, hsab⟩ := hm'
          rw [F2.1] at h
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
        rw [F2.1]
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

/-- **Moving an arc of a ribbon.** Let `E` be a diagram without coupons between centred
boundaries and `ρ` a ribbon of `E` that is not an annulus. Let `Γ (u, ·)` be a jointly smooth
family of curves with vector fields `N (u, ·)` that starts at the ribbon `ρ` with its framing
and agrees with them at all times `u ∈ [0, 1]` outside an open interval `(a, b)` with `0 < a`
and `b < 1`. Suppose that at every time the curve is injective on `(a, b)`, its velocity and the
vector field are linearly independent on `[a, b]`, and the points of the curve over `(a, b)` lie
in the open cube and are not points of `E` other than points of the arc of `ρ` over `(a, b)`.
Then there is a diagram with the same graph and colours whose ribbons are those of `E`, except
that `ρ` is replaced by `Γ (1, ·)`, framed by `N (1, ·)`; and its tangles are fixed-end isotopic
to the tangles of `E`. -/
theorem exists_fixedEndIsotopic_of_arcFamily (hA : A.IsCentred) (hB : B.IsCentred)
    (E : Diagram A B) (h0 : E.graph.coupons = 0) (ρ : Fin E.graph.ribbons)
    (hρ : E.graph.annular ρ = false) {Γ N : ℝ × ℝ → ℝ × ℝ × ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    (hN : ContDiff ℝ ∞ N) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hΓ0 : ∀ s, Γ (0, s) = E.strand ρ s) (hN0 : ∀ s, N (0, s) = E.framing ρ s)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, s ∉ Ioo a b →
      Γ (u, s) = E.strand ρ s ∧ N (u, s) = E.framing ρ s)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => Γ (u, s)) (Ioo a b))
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b,
      LinearIndependent ℝ ![deriv (fun s => Γ (u, s)) s, N (u, s)])
    (hcube : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo a b, Γ (u, s) ∈ openCube)
    (hclear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo a b, ∀ r, ∀ s' ∈ Icc (0 : ℝ) 1,
      E.strand r s' = Γ (u, s) → r = ρ ∧ s' ∈ Ioo a b) :
    ∃ E' : Diagram A B, ∃ h : E'.HasStrands E.graph
        (Function.update E.strand ρ fun s => Γ (1, s))
        (Function.update E.framing ρ fun s => N (1, s)),
      (∀ r, E'.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
      ∀ {n k : ℕ} {T T' : FramedTangleB n k}, E.IsTangle T → E'.IsTangle T' →
        T.FixedEndIsotopic T' := by
  classical
  have hθ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hθs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hΓu : ∀ u : ℝ, ContDiff ℝ ∞ fun s : ℝ => Γ (u, s) := fun u =>
    hΓ.comp (contDiff_const.prodMk contDiff_id)
  have hNu : ∀ u : ℝ, ContDiff ℝ ∞ fun s : ℝ => N (u, s) := fun u =>
    hN.comp (contDiff_const.prodMk contDiff_id)
  -- the diagrams of the family
  have hE : ∀ u : ℝ, ∃ D : Diagram A B, ∃ h : D.HasStrands E.graph
      (Function.update E.strand ρ fun s => Γ (Real.smoothTransition u, s))
      (Function.update E.framing ρ fun s => N (Real.smoothTransition u, s)),
      ∀ r, D.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r := fun u =>
    E.exists_hasStrands_of_arc h0 ρ hρ (hΓu _) (hNu _) ha hb (hfix _ (hθ u)) (hinj _ (hθ u))
      (hind _ (hθ u)) (hcube _ (hθ u)) (hclear _ (hθ u))
  obtain ⟨E', h', hcol⟩ := hE 1
  simp only [Real.smoothTransition.one] at h'
  refine ⟨E', h', hcol, fun {n k T T'} hT hT' => ?_⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ, γ = fun r z =>
      Function.update E.strand ρ (fun s => Γ (Real.smoothTransition z.1, s)) r z.2 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ, ν = fun r z =>
      Function.update E.framing ρ (fun s => N (Real.smoothTransition z.1, s)) r z.2 := ⟨_, rfl⟩
  have hpair : ContDiff ℝ ∞ fun z : ℝ × ℝ => (Real.smoothTransition z.1, z.2) :=
    (hθs.comp contDiff_fst).prodMk contDiff_snd
  have hγs : ∀ r, ContDiff ℝ ∞ (γ r) := by
    intro r
    rw [hγ]
    by_cases hr : r = ρ
    · subst hr
      simp only [Function.update_self]
      exact hΓ.comp hpair
    · simp only [Function.update_of_ne hr]
      exact (E.strand_contDiff r).comp contDiff_snd
  have hνs : ∀ r, ContDiff ℝ ∞ (ν r) := by
    intro r
    rw [hν]
    by_cases hr : r = ρ
    · subst hr
      simp only [Function.update_self]
      exact hN.comp hpair
    · simp only [Function.update_of_ne hr]
      exact (E.framing_contDiff r).comp contDiff_snd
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
      simp only [Real.smoothTransition.zero]
      have e : (fun s => Γ (0, s)) = E.strand ρ := funext hΓ0
      rw [e, Function.update_eq_self]
      rfl
    · rw [hν]
      simp only [Real.smoothTransition.zero]
      have e : (fun s => N (0, s)) = E.framing ρ := funext hN0
      rw [e, Function.update_eq_self]
      rfl
  have hD1 : E'.HasStrands E.graph (fun r t => γ r (1, t)) fun r t => ν r (1, t) := by
    rw [hγ, hν]
    simp only [Real.smoothTransition.one]
    exact h'
  exact IsTangle.fixedEndIsotopic_of_hasStrands h0 hA hB (a := -1) (b := 2)
    (fun r => (hγs r).contDiffOn) (fun r => (hνs r).contDiffOn) hfam (s := 0) (s' := 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hD0 hD1 hT hT'

/-- **Moving an arc inside a chart of space.** Let `E` be a diagram without coupons between
centred boundaries and let the ribbon `ρ`, not an annulus, be the image `Ψ ∘ c (0, ·)` of a
curve under a smooth map `Ψ` of space for the parameters of a window `[a', b']` inside `(0, 1)`,
framed there by the image of the vector field `w (0, ·)` under the derivative of `Ψ`. Let
`c (u, ·)`, `w (u, ·)` be jointly smooth families of curves and vector fields that do not depend
on `u` outside `(a, b)`, where `a' < a` and `b < b'`. Suppose that at every time `u ∈ [0, 1]`
the curve `c (u, ·)` is injective on `(a, b)` with velocity independent of `w (u, ·)` on
`[a, b]`, the map `Ψ` is injective on the image of `(a, b)` and its derivative is injective at
the points of the image of `[a, b]`, and the points `Ψ (c (u, s))` with `a < s < b` lie in the
open cube and are not points of `E` other than points of the arc of `ρ` over `(a, b)`. Then
there is a diagram with the same graph and colours whose ribbons are those of `E`, except that
`ρ` is `Ψ ∘ c (1, ·)` on the window, framed by the image of `w (1, ·)`; and its tangles are
fixed-end isotopic to the tangles of `E`. -/
theorem exists_fixedEndIsotopic_of_spaceChartFamily (hA : A.IsCentred) (hB : B.IsCentred)
    (E : Diagram A B) (h0 : E.graph.coupons = 0) (ρ : Fin E.graph.ribbons)
    (hρ : E.graph.annular ρ = false) {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    {c w : ℝ × ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c) (hw : ContDiff ℝ ∞ w) {a b a' b' : ℝ}
    (ha' : 0 < a') (haa : a' < a) (hbb : b < b') (hb' : b' < 1)
    (hstrand : ∀ s ∈ Icc a' b', E.strand ρ s = Ψ (c (0, s)))
    (hframe : ∀ s ∈ Icc a' b', E.framing ρ s = fderiv ℝ Ψ (c (0, s)) (w (0, s)))
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, s ∉ Ioo a b → c (u, s) = c (0, s) ∧ w (u, s) = w (0, s))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => c (u, s)) (Ioo a b))
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b,
      LinearIndependent ℝ ![deriv (fun s => c (u, s)) s, w (u, s)])
    (hΨinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn Ψ ((fun s => c (u, s)) '' Ioo a b))
    (hΨimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b, Function.Injective (fderiv ℝ Ψ (c (u, s))))
    (hcube : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo a b, Ψ (c (u, s)) ∈ openCube)
    (hclear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo a b, ∀ r, ∀ s' ∈ Icc (0 : ℝ) 1,
      E.strand r s' = Ψ (c (u, s)) → r = ρ ∧ s' ∈ Ioo a b) :
    ∃ E' : Diagram A B, ∃ h : E'.HasStrands E.graph
        (Function.update E.strand ρ fun s => E.strand ρ s + (Ψ (c (1, s)) - Ψ (c (0, s))))
        (Function.update E.framing ρ fun s => E.framing ρ s +
          (fderiv ℝ Ψ (c (1, s)) (w (1, s)) - fderiv ℝ Ψ (c (0, s)) (w (0, s)))),
      (∀ r, E'.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
      ∀ {n k : ℕ} {T T' : FramedTangleB n k}, E.IsTangle T → E'.IsTangle T' →
        T.FixedEndIsotopic T' := by
  have hc0 : ContDiff ℝ ∞ fun z : ℝ × ℝ => c (0, z.2) :=
    hc.comp (contDiff_const.prodMk contDiff_snd)
  have hw0 : ContDiff ℝ ∞ fun z : ℝ × ℝ => w (0, z.2) :=
    hw.comp (contDiff_const.prodMk contDiff_snd)
  have hdΨ : ∀ {c' w' : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ c' → ContDiff ℝ ∞ w' →
      ContDiff ℝ ∞ fun z : ℝ × ℝ => fderiv ℝ Ψ (c' z) (w' z) := fun h1 h2 =>
    ((hΨ.fderiv_right (m := ∞) (by simp)).comp h1).clm_apply h2
  have hwin : ∀ s ∈ Icc a b, s ∈ Ioo a' b' := fun s hs =>
    ⟨haa.trans_le hs.1, hs.2.trans_lt hbb⟩
  -- on the window the curves of the family are the images of the curves `c (u, ·)`
  have hΓw : ∀ u, ∀ s ∈ Icc a' b',
      E.strand ρ s + (Ψ (c (u, s)) - Ψ (c (0, s))) = Ψ (c (u, s)) := fun u s hs => by
    rw [hstrand s hs, add_sub_cancel]
  have hNw : ∀ u, ∀ s ∈ Icc a' b',
      E.framing ρ s + (fderiv ℝ Ψ (c (u, s)) (w (u, s)) - fderiv ℝ Ψ (c (0, s)) (w (0, s))) =
        fderiv ℝ Ψ (c (u, s)) (w (u, s)) := fun u s hs => by
    rw [hframe s hs, add_sub_cancel]
  have hin : ∀ s ∈ Ioo a b, s ∈ Icc a' b' := fun s hs =>
    Ioo_subset_Icc_self (hwin s (Ioo_subset_Icc_self hs))
  refine E.exists_fixedEndIsotopic_of_arcFamily hA hB h0 ρ hρ
    (Γ := fun z => E.strand ρ z.2 + (Ψ (c z) - Ψ (c (0, z.2))))
    (N := fun z => E.framing ρ z.2 +
      (fderiv ℝ Ψ (c z) (w z) - fderiv ℝ Ψ (c (0, z.2)) (w (0, z.2))))
    (((E.strand_contDiff ρ).comp contDiff_snd).add ((hΨ.comp hc).sub (hΨ.comp hc0)))
    (((E.framing_contDiff ρ).comp contDiff_snd).add ((hdΨ hc hw).sub (hdΨ hc0 hw0)))
    (lt_trans ha' haa) (lt_trans hbb hb') (fun s => by simp) (fun s => by simp)
    (fun u hu s hs => ?_) (fun u hu s hs t ht h => ?_) (fun u hu s hs => ?_)
    (fun u hu s hs => ?_) (fun u hu s hs r s' hs' h => ?_)
  · simp only [(hfix u hu s hs).1, (hfix u hu s hs).2, sub_self, add_zero, and_self]
  · simp only at h
    rw [hΓw u s (hin s hs), hΓw u t (hin t ht)] at h
    exact hinj u hu hs ht (hΨinj u hu (mem_image_of_mem _ hs) (mem_image_of_mem _ ht) h)
  · have hs' := hwin s hs
    have hev : (fun s => E.strand ρ s + (Ψ (c (u, s)) - Ψ (c (0, s)))) =ᶠ[𝓝 s]
        fun s => Ψ (c (u, s)) := by
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with t ht using hΓw u t (Ioo_subset_Icc_self ht)
    have hcu : ContDiff ℝ ∞ fun s : ℝ => c (u, s) := hc.comp (contDiff_const.prodMk contDiff_id)
    have hd : deriv (fun s => E.strand ρ s + (Ψ (c (u, s)) - Ψ (c (0, s)))) s =
        fderiv ℝ Ψ (c (u, s)) (deriv (fun s => c (u, s)) s) := by
      rw [hev.deriv_eq]
      exact ((hΨ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        (hcu.differentiable (by simp) s).hasDerivAt).deriv
    simp only
    rw [hd, hNw u s (Ioo_subset_Icc_self hs')]
    have hL := (hind u hu s hs).map' (fderiv ℝ Ψ (c (u, s)) : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ)
      (LinearMap.ker_eq_bot.2 (hΨimm u hu s hs))
    have e : ((fderiv ℝ Ψ (c (u, s)) : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ∘
        ![deriv (fun s => c (u, s)) s, w (u, s)] =
        ![fderiv ℝ Ψ (c (u, s)) (deriv (fun s => c (u, s)) s),
          fderiv ℝ Ψ (c (u, s)) (w (u, s))] := by
      funext i
      fin_cases i <;> rfl
    rw [e] at hL
    exact hL
  · simp only
    rw [hΓw u s (hin s hs)]
    exact hcube u hu s hs
  · simp only at h
    rw [hΓw u s (hin s hs)] at h
    exact hclear u hu s hs r s' hs' h

end Diagram

end RibbonGraphB

end
