/-
Diagrams without coupons with isotopic tangles are isomorphic up to their colours.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.BoxMotion
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.FramingPush
import Canon.Lemmas.RibbonGraph.TangleBridge.Stack
import Canon.Lemmas.RibbonGraph.EvalLaws.Recolour
import Canon.Lemmas.Tangle.FramedEndSets

/-!
# From classes of framed tangles back to diagrams

Let two diagrams without coupons between boundaries with the same points and directions, all on
the centre line, have tangles that are isotopic with free ends. Then the first is isomorphic to
the second with other colours. The isotopy of the tangles is realised inside the box of tangles
and then inside the cube, and the framing that remains is turned by a transverse coordinate.

* `RibbonGraphB.Diagram.exists_colourAt`: the colour of a diagram as a locally constant function
  of the point.
* `RibbonGraphB.Diagram.exists_isomorphic_of_freeEndIsotopic`: the statement.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C}

open Classical in
/-- The colour of a diagram is a locally constant function of the point of space on the set of
the points of its ribbons. -/
theorem exists_colourAt (D : Diagram A B) :
    ∃ κ : ℝ × ℝ × ℝ → C, (∀ z ∈ D.figure.1, z.2.2.2 = κ z.1) ∧
      IsLocallyConstant ((Prod.fst '' D.figure.1).domRestrict κ) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ × ℝ × ℝ → C, κ = fun p =>
      if h : ∃ z ∈ D.figure.1, z.1 = p then h.choose.2.2.2 else 𝟙_ C := ⟨_, rfl⟩
  have key : ∀ z ∈ D.figure.1, z.2.2.2 = κ z.1 := by
    intro z hz
    have h : ∃ z' ∈ D.figure.1, z'.1 = z.1 := ⟨z, hz, rfl⟩
    simp only [hκ, dif_pos h]
    exact (D.colour_eq_of_mem_figure h.choose_spec.1 hz h.choose_spec.2).symm
  refine ⟨κ, key, (IsLocallyConstant.iff_eventually_eq _).2 ?_⟩
  rintro ⟨_, z, hz, rfl⟩
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  obtain ⟨F, hF⟩ : ∃ F : Set (ℝ × ℝ × ℝ),
      F = ⋃ r' : {r' : Fin D.graph.ribbons // r' ≠ r}, D.strand r'.1 '' Icc 0 1 := ⟨_, rfl⟩
  have hFc : IsClosed F := hF ▸ isClosed_iUnion_of_finite fun r' =>
    (isCompact_Icc.image (D.strand_contDiff r'.1).continuous).isClosed
  have hnot : D.strand r s ∉ F := by
    simp only [hF, mem_iUnion, mem_image, not_exists, not_and]
    exact fun r' t ht e => r'.2 (D.strand_injective r'.1 r t s ht hs e).1
  filter_upwards [(hFc.isOpen_compl.preimage continuous_subtype_val).mem_nhds hnot]
  rintro ⟨_, z', hz', rfl⟩ hmem
  obtain ⟨r', t, ht, a', ha', b', hb', c', rfl⟩ := hz'
  have hr : r' = r := by_contra fun h => hmem (hF ▸ mem_iUnion.2 ⟨⟨r', h⟩, mem_image_of_mem _ ht⟩)
  subst hr
  have h1 := key _ ⟨r', s, hs, a, ha, b, hb, c, rfl⟩
  have h2 := key _ ⟨r', t, ht, a', ha', b', hb', c', rfl⟩
  exact h2.symm.trans h1

/-- The framing of the tangle of a diagram contains the rotated framing vector at every parameter
of every ribbon. -/
theorem mem_framing_tangleVia (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) {n c : ℕ}
    (ea : Fin n ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false})
    (ec : Fin c ≃ {r : Fin D.graph.ribbons // D.graph.annular r = true})
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (toBox (D.strand r s), toBoxL (D.framing r s)) ∈ (D.tangleVia h0 hA hB ea ec).framing := by
  have e : (toBox (D.strand r s), toBoxL (D.framing r s)) =
      (D.course r (dirParam (!D.graph.dir r) s), D.courseFrame r (dirParam (!D.graph.dir r) s)) := by
    simp only [course, courseFrame, dirParam_dirParam]
  rw [e]
  cases hr : D.graph.annular r
  · obtain ⟨i, hi⟩ : ∃ i, (ea i).1 = r := ⟨ea.symm ⟨r, hr⟩, by simp⟩
    subst hi
    exact (D.tangleVia h0 hA hB ea ec).mem_framing_arc i (dirParam_mem_Icc hs)
  · obtain ⟨j, hj⟩ : ∃ j, (ec j).1 = r := ⟨ec.symm ⟨r, hr⟩, by simp⟩
    subst hj
    exact (D.tangleVia h0 hA hB ea ec).mem_framing_circle j _

/-- **Isotopic tangles give isomorphic diagrams, up to colours.** If a tangle of a diagram `D`
without coupons is isotopic with free ends to a tangle of a diagram `E` without coupons, and the
boundaries of the two diagrams are centred and have the same points with the same directions,
then `D` is isomorphic to a diagram with the ribbons of `E`. -/
theorem exists_isomorphic_of_freeEndIsotopic (D : Diagram A B) (E : Diagram A' B')
    (h0 : D.graph.coupons = 0) (h0' : E.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred)
    (hshape : ∀ top : Bool, (fun a => (a.1, a.2.1, a.2.2.2)) '' (if top then B else A).pts =
      (fun a => (a.1, a.2.1, a.2.2.2)) '' (if top then B' else A').pts)
    {n c : ℕ} {S S' : FramedTangleB n c} (hS : D.IsTangle S) (hS' : E.IsTangle S')
    (h : S.FreeEndIsotopic S') :
    ∃ E₁ : Diagram A B, D.Isomorphic E₁ ∧
      (fun z => (z.1, z.2.1, z.2.2.1)) '' E₁.figure.1 =
        (fun z => (z.1, z.2.1, z.2.2.1)) '' E.figure.1 := by
  have hbd : ∀ top : Bool, ∀ a' ∈ (if top then B' else A').pts,
      ∃ a ∈ (if top then B else A).pts, a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧ a.2.2.2 = a'.2.2.2 := by
    intro top a' ha'
    have := mem_image_of_mem (fun a => (a.1, a.2.1, a.2.2.2)) ha'
    rw [← hshape top] at this
    obtain ⟨a, ha, e⟩ := this
    simp only [Prod.mk.injEq] at e
    exact ⟨a, ha, e⟩
  have hcen : ∀ top : Bool, ((if top then B' else A') : Boundary C).IsCentred := by
    intro top a' ha'
    obtain ⟨a, ha, e1, e2, -⟩ := hbd top a' ha'
    rw [← e1, ← e2]
    cases top
    · exact hA a ha
    · exact hB a ha
  have hA' : A'.IsCentred := hcen false
  have hB' : B'.IsCentred := hcen true
  -- the standard tangles
  obtain ⟨hn, hc⟩ := hS.components_eq (D.isTangle_tangle h0 hA hB)
  obtain ⟨hn', hc'⟩ := hS'.components_eq (E.isTangle_tangle h0' hA' hB')
  obtain ⟨S₁, hS₁, hS₁t, hv, hbb, hpt₁⟩ : ∃ S₁ : FramedTangleB n c, D.IsTangle S₁ ∧
      S₁ = D.tangleVia h0 hA hB ((finCongr hn).trans D.graph.arcEquiv)
        ((finCongr hc).trans D.graph.circleEquiv) ∧
      S₁.toTangleB.HasVerticalEnds ∧ S₁.HasBlackboardEnds ∧
      range S₁.toTangleB.endPoint =
        {q | ∃ top, ∃ a ∈ (if top then B else A).pts, q = (a.1.2, 0, level top)} := by
    refine ⟨_, D.isTangle_tangleVia h0 hA hB _ _, rfl, D.hasVerticalEnds_tangleVia h0 hA hB _ _,
      D.hasBlackboardEnds_tangleVia h0 hA hB _ _, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨e, rfl⟩
      obtain ⟨top, a, ha, he, -⟩ := D.exists_point_of_end h0 hA hB
        ((finCongr hn).trans D.graph.arcEquiv) ((finCongr hc).trans D.graph.circleEquiv) e
      exact ⟨top, a, ha, he⟩
    · rintro _ ⟨top, a, ha, rfl⟩
      obtain ⟨e, he, -⟩ := D.exists_end_of_point h0 hA hB
        ((finCongr hn).trans D.graph.arcEquiv) ((finCongr hc).trans D.graph.circleEquiv) top ha
      exact ⟨e, he⟩
  obtain ⟨S₂, hS₂, hS₂t, hv', hbb', hpt₂⟩ : ∃ S₂ : FramedTangleB n c, E.IsTangle S₂ ∧
      S₂ = E.tangleVia h0' hA' hB' ((finCongr hn').trans E.graph.arcEquiv)
        ((finCongr hc').trans E.graph.circleEquiv) ∧
      S₂.toTangleB.HasVerticalEnds ∧ S₂.HasBlackboardEnds ∧
      range S₂.toTangleB.endPoint =
        {q | ∃ top, ∃ a ∈ (if top then B else A).pts, q = (a.1.2, 0, level top)} := by
    refine ⟨_, E.isTangle_tangleVia h0' hA' hB' _ _, rfl,
      E.hasVerticalEnds_tangleVia h0' hA' hB' _ _, E.hasBlackboardEnds_tangleVia h0' hA' hB' _ _,
      Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨e, rfl⟩
      obtain ⟨top, a', ha', he, -⟩ := E.exists_point_of_end h0' hA' hB'
        ((finCongr hn').trans E.graph.arcEquiv) ((finCongr hc').trans E.graph.circleEquiv) e
      obtain ⟨a, ha, e1, -⟩ := hbd top a' ha'
      exact ⟨top, a, ha, he.trans (by rw [e1])⟩
    · rintro _ ⟨top, a, ha, rfl⟩
      have := mem_image_of_mem (fun a => (a.1, a.2.1, a.2.2.2)) ha
      rw [hshape top] at this
      obtain ⟨a', ha', e1⟩ := this
      obtain ⟨e, he, -⟩ := E.exists_end_of_point h0' hA' hB'
        ((finCongr hn').trans E.graph.arcEquiv) ((finCongr hc').trans E.graph.circleEquiv) top ha'
      exact ⟨e, he.trans (by rw [congrArg Prod.fst e1])⟩
  have hiso : S₁.FreeEndIsotopic S₂ := FramedTangleB.freeEndIsotopic_equivalence.trans
    (hS₁.fixedEndIsotopic hS).isotopic.freeEndIsotopic
    (FramedTangleB.freeEndIsotopic_equivalence.trans h
      (hS'.fixedEndIsotopic hS₂).isotopic.freeEndIsotopic)
  obtain ⟨-, -, H, V, ρ, hρ, hH, hV, hoff, img, hVnt, hV0, hV1⟩ :=
    FramedTangleB.IsInnerIsotopic.of_fixedEndIsotopic (hiso.fixedEndIsotopic_of_endPoints_eq
      (hS₁.1.trans hS₂.1.symm) (hS₁.2.1.trans hS₂.2.1.symm) (hpt₁.trans hpt₂.symm)) hv hv' hbb hbb'
  rw [hS₁.1, hS₁.2.1] at hoff
  obtain ⟨D₁, hD₁, hcar, hfr⟩ := D.exists_isotopicB_of_boxMotion h0 E hS₁ hS₂ hρ hH
    (fun u x hx => (hoff u x hx).1) img
  have h0₁ : D₁.graph.coupons = 0 :=
    (coupons_eq_zero_iff_of_isomorphic (Relation.EqvGen.rel _ _ hD₁)).1 h0
  -- points and tangent vectors agree
  have hpt : ∀ z ∈ E.figure.1, ∃ z' ∈ D₁.figure.1, z'.1 = z.1 ∧ z'.2.1 = z.2.1 := by
    intro z hz
    have : (toBox z.1, -toBoxL z.2.1) ∈ S₂.orientedCarrier := by
      rw [hS₂.2.2.1]
      exact mem_image_of_mem _ hz
    rw [← hcar] at this
    obtain ⟨z', hz', e⟩ := this
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ⟨z', hz', toBox_injective e1, toBoxL_injective (neg_injective e2)⟩
  -- the colours
  obtain ⟨κ, hκ, hκc⟩ := D₁.exists_colourAt
  have hmemfig : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s,
      outward (E.graph.dir r) • deriv (E.strand r) s, E.framing r s, E.colouring.ribbon r) ∈
        E.figure.1 := fun r s hs =>
    ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, by simp⟩
  have hmem₁ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, E.strand r s ∈ Prod.fst '' D₁.figure.1 := fun r s hs => by
    obtain ⟨z', hz', e, -⟩ := hpt _ (hmemfig r s hs)
    exact ⟨z', hz', e⟩
  have hconst : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, κ (E.strand r s) = κ (E.strand r 0) := by
    intro r s hs
    let g : Icc (0 : ℝ) 1 → (Prod.fst '' D₁.figure.1 : Set (ℝ × ℝ × ℝ)) :=
      fun t => ⟨E.strand r t, hmem₁ r t t.2⟩
    have hg : Continuous g :=
      (((E.strand_contDiff r).continuous).comp continuous_subtype_val).subtype_mk _
    exact (hκc.comp_continuous hg).apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ ⟨s, hs⟩) (mem_univ ⟨0, le_rfl, zero_le_one⟩)
  let col : E.graph.Colouring C :=
    ⟨fun r => κ (E.strand r 0), fun c => (h0' ▸ c : Fin 0).elim0⟩
  have hcov : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
      ∃ a₀ ∈ (if top then B' else A').pts, a₀.1 = a.1 := by
    intro top a ha
    have := mem_image_of_mem (fun a => (a.1, a.2.1, a.2.2.2)) ha
    rw [hshape top] at this
    obtain ⟨a', ha', e⟩ := this
    exact ⟨a', ha', (Prod.mk.inj e).1⟩
  have hfree : ∀ top : Bool, ∀ a₀ ∈ (if top then B' else A').pts, ∀ b, E.graph.IsFree b →
      E.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) →
      (a₀.1, a₀.2.1, col.ribbon b.1, a₀.2.2.2) ∈ (if top then B else A).pts := by
    intro top a₀ ha₀ b _ hb
    obtain ⟨a, ha, e1, e2, e3⟩ := hbd top a₀ ha₀
    obtain ⟨b', hb', hs'⟩ := D₁.boundary_covered top a ha
    obtain ⟨top', a'', ha'', hcol, -, hv1, -⟩ := D₁.free_end b' hb'
    have h1 := hv1.symm.trans hs'
    obtain rfl : top' = top := level_injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1)
    obtain rfl : a'' = a := (if top' then B else A).position_injective a'' ha'' a ha
      (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h1) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1))
    have hk : D₁.colouring.ribbon b'.1 = κ (D₁.strand b'.1 (level b'.2)) :=
      hκ _ ⟨b'.1, level b'.2, level_mem_Icc _, 1, one_pos, 1, one_pos, 0, rfl⟩
    have hc : κ (E.strand b.1 0) = a''.2.2.1 := by
      rw [← hconst b.1 _ (level_mem_Icc b.2), hb, ← e1, ← hcol, hk, hs']
    show (a₀.1, a₀.2.1, κ (E.strand b.1 0), a₀.2.2.2) ∈ _
    rw [← e1, ← e2, ← e3, hc]
    exact ha
  let E₁ : Diagram A B := E.recolour col hcov hfree
  refine ⟨E₁, Relation.EqvGen.trans _ D₁ _ (.rel _ _ hD₁) (.symm _ _ (.rel _ _ ?_)), ?_⟩
  · -- the framing
    refine isotopicB_of_framing_deform (E := E₁) h0' h0₁
      (V := fun w => ofBoxL (V (1 - w.1, toBox w.2) - V (1, toBox w.2))) ?_ (fun p => by simp) hρ
      ?_ ?_ ?_ ?_
    · exact ofBoxL.contDiff.comp
        ((hV.comp ((contDiff_const.sub contDiff_fst).prodMk (contDiff_toBox.comp contDiff_snd))).sub
          (hV.comp (contDiff_const.prodMk (contDiff_toBox.comp contDiff_snd))))
    · intro u p hp
      have hz : ∀ s, V (s, toBox p) = 0 := fun s => (hoff s _ (by
        rintro ⟨-, -, h5, h6⟩
        simp only [toBox] at h5 h6
        rcases hp with hp | hp <;> linarith)).2
      simp [hz]
    · intro u r s hs k hk
      have hq : (toBox (E.strand r s), -toBoxL (outward (E.graph.dir r) • deriv (E.strand r) s)) ∈
          S₂.orientedCarrier := by
        rw [hS₂.2.2.1]
        exact mem_image_of_mem _ (hmemfig r s hs)
      have hf : (toBox (E.strand r s), toBoxL (E.framing r s)) ∈ S₂.framing :=
        hS₂t ▸ E.mem_framing_tangleVia h0' hA' hB' _ _ r hs
      rw [← hV1] at hf
      obtain ⟨q', hq', e⟩ := hf
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine hVnt (1 - u) _ hq q' hq' e1.symm (-(k * outward (E.graph.dir r))) ?_
      have hk' := congrArg toBoxL (show E.framing r s +
        ofBoxL (V (1 - u, toBox (E.strand r s)) - V (1, toBox (E.strand r s))) =
          k • deriv (E.strand r) s from hk)
      rw [map_add, toBoxL_ofBoxL, ← e2, e1, map_smul] at hk'
      show q'.2 + V (1 - u, toBox (E.strand r s)) = _
      simp only
      rw [map_smul, smul_neg, ← neg_smul, neg_neg, smul_smul, mul_assoc, outward_mul_self,
        mul_one, ← hk']
      abel
    · intro r s hs
      have hf : (toBox (E.strand r s), toBoxL (E.framing r s)) ∈ S₂.framing :=
        hS₂t ▸ E.mem_framing_tangleVia h0' hA' hB' _ _ r hs
      rw [← hV1] at hf
      obtain ⟨q', hq', e⟩ := hf
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨z₁, hz₁, e3⟩ := hfr q' hq'
      obtain ⟨z₂, hz₂, e4, e5⟩ := hpt _ (hmemfig r s hs)
      simp only at e4 e5
      obtain ⟨e3a, e3b⟩ : q'.1 = toBox z₁.1 ∧ q'.2 = toBoxL z₁.2.2.1 := Prod.mk.inj e3
      have hp : z₂.1 = z₁.1 := toBox_injective (by rw [e4, ← e3a, e1])
      have hcv : z₂.2.2.2 = κ (E.strand r 0) := by
        rw [hκ z₂ hz₂, e4]
        exact hconst r s hs
      have hval : z₁.2.2.1 = E.framing r s +
          ofBoxL (V (1 - 1, toBox (E.strand r s)) - V (1, toBox (E.strand r s))) := by
        apply toBoxL_injective
        rw [map_add, toBoxL_ofBoxL, ← e3b, sub_self, ← e1, hV0 q' hq', zero_sub,
          ← e2, add_neg_cancel_right]
      have hm := D₁.mem_figure_of_mem_of_mem hz₂ hz₁ hp
      rw [e4, e5, hcv, hval] at hm
      exact hm
    · intro z hz
      have hc' : (toBox z.1, -toBoxL z.2.1) ∈ S₂.orientedCarrier := hcar ▸ mem_image_of_mem _ hz
      rw [hS₂.2.2.1] at hc'
      obtain ⟨z', hz', e⟩ := hc'
      exact toBox_injective (congrArg Prod.fst e) ▸ E.fst_mem_support_of_mem_figure hz'
  · ext w
    constructor
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩

end Diagram

end RibbonGraphB

end
