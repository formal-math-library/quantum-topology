/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.DividedArc
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Unique
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Retiled

/-!
# Collars of a coloured cobordism that follow its arcs

The arcs of a coloured `G`-graph that end on a coloured surface end there in squares around the
marked points.  The surface has a collar in which these arcs are the lines over the squares, and
which meets nothing else of the graph.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.EndsIn`: the arcs end in given squares.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Collar`: collars that follow the arcs.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.nonempty_collar`: there are such collars.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT Manifold
open FurtherTheorems.GraphHQFT (isClosed_image_of_isThick isCompact_box inward box_subset_within)
open FurtherTheorems.GraphHQFT.Thickening (endHalf endHalf_level isThick_endHalf exists_collar_faces
  mem_box_of_tile)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open RibbonGraph (level_mem)
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Free ends of arcs have disjoint squares. -/
theorem RibbonGraph.eq_of_arc_level {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    {a b : Fin Γ.arcs × Bool} {s z s' z' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hz' : z' ∈ Icc (-1 : ℝ) 1)
    (h : Γ.arc a.1 (s, level a.2, z) = Γ.arc b.1 (s', level b.2, z')) : a = b := by
  obtain ⟨r, e⟩ := a
  obtain ⟨r', e'⟩ := b
  have h₁ : ((s, level e, z) : ℝ × ℝ × ℝ) ∈ box := ⟨hs, level_mem e, hz⟩
  have h₂ : ((s', level e', z') : ℝ × ℝ × ℝ) ∈ box := ⟨hs', level_mem e', hz'⟩
  obtain rfl : r = r' := by_contra fun hr =>
    (Γ.arc_disjoint r r' hr).ne_of_mem (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂) h
  have h' : level e = level e' :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (Γ.injOn_thick (.inl r) h₁ h₂ h)
  refine Prod.ext rfl ?_
  cases e <;> cases e' <;> simp [level] at h' ⊢

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o)
  (T : M.marks → ℝ × ℝ → M.M)

/-- The boxes of the arcs end in the squares `T`. -/
def EndsIn : Prop :=
  ∀ a, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    f.toFun (T a q) = P.graph.arc (f.tip a).1 (q.1, level (f.tip a).2, q.2)

/-- **A collar of an end that follows the arcs**: they are the lines over the squares `T` around the
marked points, and nothing else of the graph is in the collar. -/
structure Collar where
  /-- The collar. -/
  map : EuclideanHalfSpace 1 × M.M → P.space.W
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ map
  injective : Function.Injective map
  map_zero : ∀ m, map (halfLineMk 0, m) = f.toFun m
  /-- The height in the arcs. -/
  height : ℝ → ℝ
  contDiff_height : ContDiff ℝ ∞ height
  deriv_height_pos : ∀ t, 0 < deriv height t
  height_zero : height 0 = 0
  height_lt : ∀ t, height t < 1 / 2
  map_square : ∀ a, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ t, map (t, T a q) =
    P.graph.arc (f.tip a).1 (q.1, inward (f.tip a).2 (height (halfLineCoord t)), q.2)
  exists_of_map_eq : ∀ t m b, ∀ p ∈ box, map (t, m) = P.graph.arc b p →
    ∃ a, (f.tip a).1 = b ∧ T a (p.1, p.2.2) = m ∧
      p.2.1 = inward (f.tip a).2 (height (halfLineCoord t))
  notMem_coupon : ∀ t m c, map (t, m) ∉ P.graph.coupon c '' box
  notMem_points : ∀ t m, map (t, m) ∉ P.points

variable {f T}

/-- An end of an arc meets the surface only if it is at a marked point. -/
theorem exists_tip_eq_of_toFun_eq {b : Fin P.graph.arcs × Bool} {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hb : ∀ c top, b ∉ P.graph.legs c top) {m : M.M}
    (h : f.toFun m = P.graph.arc b.1 (s, level b.2, z)) : ∃ a, f.tip a = b := by
  set D : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ {level b.2} ×ˢ Icc (-1) 1 with hD
  have hDb : D ⊆ box := fun p hp =>
    ⟨hp.1, (show p.2.1 = level b.2 from hp.2.1) ▸ level_mem _, hp.2.2⟩
  have hc : IsPreconnected (P.graph.arc b.1 '' D) :=
    ((convex_Icc (0 : ℝ) 1).prod ((convex_singleton (level b.2)).prod
      (convex_Icc (-1 : ℝ) 1))).isPreconnected.image _
        ((P.graph.continuousOn_thick (.inl b.1)).mono hDb)
  have hsub : P.graph.arc b.1 '' D ⊆
      range (endIncl P.space false) ∪ range (endIncl P.space true) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_arc b.1
    exact P.space.range_union.superset ((H p ⟨hU (hDb hp), box_subset_within _ (hDb hp)⟩).2.1.2
      ⟨b.2, fun c top => hb c top, hp.2.1⟩)
  have hcl : ∀ o, IsClosed (range (endIncl P.space o)) := fun o => by
    cases o
    exacts [P.space.isClosedEmbedding₀.isClosed_range, P.space.isClosedEmbedding₁.isClosed_range]
  have hdis : ∀ o, range (endIncl P.space o) ∩ range (endIncl P.space !o) = ∅ := fun o => by
    cases o
    exacts [P.space.disjoint_range.inter_eq, P.space.disjoint_range.symm.inter_eq]
  have hsub' : P.graph.arc b.1 '' D ⊆ range (endIncl P.space o) ∪ range (endIncl P.space !o) := by
    cases o
    exacts [hsub, union_comm (range (endIncl P.space false)) _ ▸ hsub]
  have hm : f.toFun m ∈ P.graph.arc b.1 '' D := ⟨(s, level b.2, z), ⟨hs, rfl, hz⟩, h.symm⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc _ _ (hcl o) (hcl !o) hsub'
    (by rw [hdis, inter_empty]) with h' | h'
  · obtain ⟨m', hm'⟩ := f.range_toFun.superset (h' ⟨(1 / 2, level b.2, 0),
      ⟨by norm_num, rfl, by norm_num⟩, rfl⟩)
    exact f.exists_tip_eq hm'
  · exact ((hdis o).subset ⟨⟨_, rfl⟩, h' hm⟩).elim

/-- **There are collars that follow the arcs.** -/
theorem nonempty_collar (hT : f.EndsIn T) : Nonempty (f.Collar T) := by
  let e : M.marks → Bool := fun j => (f.tip j).2
  let A : M.marks → ℝ × ℝ × ℝ → P.space.W := fun j => P.graph.arc (f.tip j).1 ∘ endHalf (e j)
  have hA : ∀ j, IsThick P.space {e j} (A j) := fun j =>
    isThick_endHalf (P.graph.isThick_arc _) fun c top => f.tip_notMem j c top
  have hAl : ∀ j s z, A j (s, level (e j), z) = P.graph.arc (f.tip j).1 (s, level (e j), z) :=
    fun j s z => congrArg (P.graph.arc _) (endHalf_level _ _ _)
  have hAd : Pairwise fun i j => Disjoint
      (face (A i) (e i) '' FurtherTheorems.GraphHQFT.Thickening.tile)
      (face (A j) (e j) '' FurtherTheorems.GraphHQFT.Thickening.tile) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    exact hij (f.injective_tip (P.graph.eq_of_arc_level hq.1 hq.2 hq'.1 hq'.2
      ((hAl i _ _).symm.trans (h.symm.trans (hAl j _ _)))))
  have := M.finite_marks.to_subtype
  obtain ⟨c, ε, hε, hc, hci, hc₀, hcA⟩ := exists_collar_faces hA hAd f.contMDiff f.injective
    f.mem_boundary f.injective_mfderiv
  -- the arcs in the collar
  have hline : ∀ a, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ t, halfLineCoord t ≤ ε →
      c (t, T a q) = P.graph.arc (f.tip a).1 (q.1, inward (f.tip a).2 (halfLineCoord t / 2), q.2) :=
    fun a q hq t ht => by
      refine (hcA a !₂[q.1, q.2] ⟨hq.1, hq.2⟩ _ ((hT a q hq).trans (hAl a q.1 q.2).symm) t ht).trans
        (congrArg (P.graph.arc _) (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · simp [endHalf, subBox]
      · simp only [endHalf, subBox, e]
        cases (f.tip a).2 <;> simp [inward, level] <;> ring
  -- the rest of the graph
  set δ : ℝ := min ε 1 / 2 with hδ
  have hδ₀ : 0 < δ := by positivity
  set D : Fin P.graph.arcs → Set (ℝ × ℝ × ℝ) := fun b =>
    box ∩ {p | ∀ a, (f.tip a).1 = b → δ ≤ |p.2.1 - level (f.tip a).2|} with hD
  set K : Set P.space.W := ((⋃ d, P.graph.coupon d '' box) ∪ ⋃ b, P.graph.arc b '' D b) ∪ P.points
    with hK
  have hKc : IsClosed K := ((isClosed_iUnion_of_finite fun d => isClosed_image_of_isThick
      (P.graph.isThick_coupon d) isCompact_box.isClosed subset_rfl).union
    (isClosed_iUnion_of_finite fun b => isClosed_image_of_isThick (P.graph.isThick_arc b) (by
      simp only [ofPred_forall]
      exact isCompact_box.isClosed.inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop))) inter_subset_left)).union P.finite_points.isClosed
  have hKf : ∀ m, f.toFun m ∉ K := fun m => by
    have hb := f.mem_boundary m
    rintro ((h | h) | h)
    · obtain ⟨d, p, hp, h⟩ := mem_iUnion.1 h
      obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_coupon d
      obtain ⟨_, h, -⟩ := (H p ⟨hU hp, box_subset_within _ hp⟩).2.1.1 (h ▸ hb)
      exact h
    · obtain ⟨b, p, ⟨hp, h₁⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_arc b
      obtain ⟨l, hl, hpl⟩ := (H p ⟨hU hp, box_subset_within _ hp⟩).2.1.1 (h ▸ hb)
      obtain ⟨a, ha⟩ := exists_tip_eq_of_toFun_eq (f := f) (b := (b, l)) hp.1 hp.2.2 hl
        (h.symm.trans (congrArg (fun t => P.graph.arc b (p.1, t, p.2.2)) hpl))
      have h₂ := h₁ a (congrArg Prod.fst ha)
      rw [ha, hpl, sub_self, abs_zero] at h₂
      exact h₂.not_gt hδ₀
    · exact disjoint_left.1 (P.point_mem _ h).2.1 mem_connectedComponent hb
  obtain ⟨η, hη, hcK⟩ : ∃ η > 0, ∀ t m, halfLineCoord t < η → c (t, m) ∉ K := by
    obtain ⟨u, v, hu, -, hu₀, hv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := halfLineMk 0)) (isCompact_univ (X := M.M))
      (hKc.isOpen_compl.preimage hc.contMDiff.continuous) (by
        rintro ⟨_, m⟩ ⟨rfl, -⟩
        exact (congrArg (· ∈ Kᶜ) (hc₀ m)).mpr (hKf m))
    obtain ⟨η, hη, h⟩ := exists_halfLineCoord_lt_subset hu (hu₀ rfl)
    exact ⟨η, hη, fun t m ht => huv ⟨h t ht, hv trivial⟩⟩
  obtain ⟨κ, hκ, hκd, hκi, hκl⟩ := exists_contDiff_squeeze (lt_min hη (lt_min hε one_pos))
  have hκ0 : κ 0 = 0 := hκi 0 (by positivity)
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκc : ∀ t, halfLineCoord (halfLineMap κ t) = κ (halfLineCoord t) := fun t =>
    halfLineCoord_map (hκ0 ▸ hκm.monotone (halfLineCoord_nonneg t))
  have hκε : ∀ t, κ t < ε := fun t => (hκl t).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hκ1 : ∀ t, κ t < 1 := fun t => (hκl t).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hoff : ∀ t m, c (halfLineMap κ t, m) ∉ K := fun t m =>
    hcK _ m ((hκc t).trans_lt ((hκl _).trans_le (min_le_left _ _)))
  refine ⟨{
    map := c ∘ Prod.map (halfLineMap κ) id
    isLocalDiffeomorph := fun q => (isLocalDiffeomorph_prodMap_halfLineMap hκ hκd hκ0 q).comp _ _
      (hc _)
    injective := hci.comp ((injective_halfLineMap hκm hκ0).prodMap Function.injective_id)
    map_zero := fun m => ?_
    height := fun t => κ t / 2
    contDiff_height := hκ.div_const 2
    deriv_height_pos := fun t => by
      rw [deriv_div_const]
      exact half_pos (hκd t)
    height_zero := by rw [hκ0, zero_div]
    height_lt := fun t => by linarith [hκ1 t]
    map_square := fun a q hq t => ?_
    exists_of_map_eq := fun t m b p hp h => ?_
    notMem_coupon := fun t m d h => hoff t m (.inl (.inl (mem_iUnion.2 ⟨d, h⟩)))
    notMem_points := fun t m h => hoff t m (.inr h) }⟩
  · have h0 : halfLineMap κ (halfLineMk 0) = halfLineMk 0 := halfLine_ext (by
      rw [hκc, halfLineCoord_mk_of_nonneg le_rfl, hκ0])
    show c (halfLineMap κ (halfLineMk 0), m) = f.toFun m
    rw [h0, hc₀]
  · refine (hline a q hq _ ((hκc t).trans_le (hκε _).le)).trans ?_
    rw [hκc]
  · have hpD : p ∉ D b := fun h' => hoff t m (.inl (.inr (mem_iUnion.2 ⟨b, p, h', h.symm⟩)))
    obtain ⟨a, ha, hpa⟩ : ∃ a, (f.tip a).1 = b ∧ |p.2.1 - level (f.tip a).2| < δ := by
      by_contra! h'
      exact hpD ⟨hp, h'⟩
    set d : ℝ := |p.2.1 - level (f.tip a).2| with hd
    have hd₀ : 0 ≤ d := abs_nonneg _
    have hdε : 2 * d ≤ ε := by linarith [min_le_left ε 1]
    have hpd : p.2.1 = inward (f.tip a).2 d := by
      have h₀ := hp.2.1.1
      have h₁ := hp.2.1.2
      cases h : (f.tip a).2 <;> simp only [h, level_false, level_true] at hd
      · rw [sub_zero, abs_of_nonneg h₀] at hd
        exact hd.symm
      · rw [abs_of_nonpos (sub_nonpos.2 h₁)] at hd
        show p.2.1 = 1 - d
        rw [hd]
        ring
    have h₁ : c (halfLineMap κ t, m) = c (halfLineMk (2 * d), T a (p.1, p.2.2)) := by
      rw [hline a (p.1, p.2.2) ⟨hp.1, hp.2.2⟩ _
        ((halfLineCoord_mk_of_nonneg (by positivity)).trans_le hdε),
        halfLineCoord_mk_of_nonneg (by positivity), mul_div_cancel_left₀ _ two_ne_zero, ← hpd, ha]
      exact h
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 (hci h₁)
    refine ⟨a, ha, h₃.symm, hpd.trans (congrArg _ ?_)⟩
    have h₄ := congrArg halfLineCoord h₂
    rw [hκc, halfLineCoord_mk_of_nonneg (by positivity)] at h₄
    rw [h₄]
    ring

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
