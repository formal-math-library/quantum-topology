import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryParity
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence.Arcs
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence.Faces
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.EventFan

/-!
# The parity of a chord in a face of the second frame

The path of a chord of the second system cuts its face, a disc, in two. The side of the surface
in the first frame, the parity of the part and a potential along the path add up to one value
along the whole path, also where it passes an event of the first frame.

## Main results

* `Canon.Flyping.FrameCells.IsDrawn.exists_faceParity`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Relation

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C₁ C₂ : Type} {F₁ : Frame C₁} {F₂ : Frame C₂} {S₁ : FrameCells F₁ E}
  {S₂ : FrameCells F₂ E} {R R₂ : Finset (Finset E)} {M₁ : Marks F₁} {A₂ : ArcSystem F₂}
  {Tr₂ : S₂.Trace S₁.whiteTriangles A₂.toMarks} {node : A₂.FaceItem → E}
  {side : Finset E → Bool} {x : E} {d : Finset E → ZMod 2}

/-- The triangles of a surface at an inner vertex of a part are in the part. -/
theorem mem_of_interior_vertex {P : Finset (Finset E)} (hR : IsSurface R) (hPR : P ⊆ R)
    (hP : IsSurface P) {v : E} (hv : v ∈ vertices P) (hvb : v ∉ vertices (boundary P))
    {s : Finset E} (hs : s ∈ R) (hvs : v ∈ s) : s ∈ P := by
  classical
  obtain ⟨s₀, hs₀, hvs₀⟩ := mem_vertices.1 hv
  have hj := hR.star_connected v s₀ (hPR hs₀) hvs₀ s hs hvs
  clear hvs
  induction hj with
  | refl => exact hs₀
  | @tail a b _ hab ih =>
    obtain ⟨ha, hb, c, hc, hvc, hca, hcb⟩ := hab
    have hcP : c ∈ edges P := mem_edges.2 ⟨(mem_edges.1 hc).1, a, ih ha, hca⟩
    have h2 := degree_eq_two hP.degree_le
      (mem_sdiff.2 ⟨hcP, fun hcb => hvb (mem_vertices.2 ⟨c, hcb, hvc⟩)⟩)
    have heq : P.filter (c ⊆ ·) = R.filter (c ⊆ ·) :=
      eq_of_subset_of_card_le (filter_subset_filter _ hPR) ((hR.degree_le c hc).trans h2.ge)
    exact (mem_filter.1 (heq ▸ mem_filter.2 ⟨hb, hcb⟩ : b ∈ P.filter (c ⊆ ·))).1

/-- The turning value of a triangle: the bit of its side and a parity. -/
private def turn (side : Finset E → Bool) (π : Finset E → ZMod 2) (s : Finset E) : ZMod 2 :=
  (bif side s then 1 else 0) + π s

omit [DecidableEq E] in
private theorem turn_flip (b : Bool) :
    (bif !b then 1 else 0 : ZMod 2) = (bif b then 1 else 0) + 1 := by
  revert b; decide

namespace IsDrawn

open Classical in
/-- **The parity of a chord.** In the part of its face the triangles have a parity that jumps at
the two ends of the chord alone. With the side and the value on the white edge there it gives one
value at both ends. -/
theorem exists_faceParity (hA : S₂.IsDrawn R₂ A₂ Tr₂ node) (h : S₁.IsCut S₂.whiteTriangles R)
    (hparts : ∀ l, IsSurfaceRefinement (surfacePart R (S₂.white l)) (S₂.white l))
    (hlink : S₂.linkSet = S₁.linkSet) (hred₁ : F₁.IsReduced) (hred₂ : F₂.IsReduced)
    (Tr₁ : S₁.Trace S₂.whiteTriangles M₁) (hs : Sided R (S₁.cutGraph R) side)
    (hpar : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S₁.parity z = 0))
    (hd : S₁.PathMarks R x d) {i : A₂.FaceItem}
    (hxi : ReflTransGen (EdgeLinked (S₁.whiteGraph R)) x (node i))
    (hne : node i ≠ node (A₂.faceMate i))
    (hbd : ∀ p, p = i ∨ p = A₂.faceMate i →
      node p ∈ vertices (boundary (surfacePart R (S₂.white (A₂.faceCorner i))))) :
    ∃ π : Finset E → ZMod 2, ∃ c : ZMod 2,
      (∀ v f g, f ∈ boundary (surfacePart R (S₂.white (A₂.faceCorner i))) →
        g ∈ boundary (surfacePart R (S₂.white (A₂.faceCorner i))) → f ≠ g → v ∈ f → v ∈ g →
        ∀ s ∈ surfacePart R (S₂.white (A₂.faceCorner i)),
        ∀ t ∈ surfacePart R (S₂.white (A₂.faceCorner i)), f ⊆ s → g ⊆ t →
          π s + π t = if v = node i ∨ v = node (A₂.faceMate i) then 1 else 0) ∧
      ∀ p, p = i ∨ p = A₂.faceMate i →
        ∀ s ∈ surfacePart R (S₂.white (A₂.faceCorner i)), node p ∈ s →
        ∀ e ∈ facePaths S₁ S₂ R (A₂.faceCorner i), node p ∈ e →
          (bif side s then 1 else 0) + π s + d e = c := by
  set l := A₂.faceCorner i
  set P := surfacePart R (S₂.white l)
  set B := facePaths S₁ S₂ R l
  have hl := hparts l
  have hP : IsDisc P := hl.isDisc (S₂.isDisc_white l)
  have hPR : P ⊆ R := surfacePart_subset
  have hBZ : B ⊆ S₁.whiteGraph R := facePaths_subset
  have hBle : ∀ v, (B.filter (v ∈ ·)).card ≤ 2 := fun v =>
    (card_le_card (filter_subset_filter _ hBZ)).trans (h.card_whiteGraph_le hred₁ Tr₁ v)
  have hBbd : ∀ v ∈ vertices (boundary P), (B.filter (v ∈ ·)).card ≤ 1 := fun v hv =>
    card_facePaths_boundary h hA.isCut hred₂ Tr₁ hl hlink hv
  have hB2 : ∀ e ∈ B, e.card = 2 := fun e he =>
    (mem_edges.1 (whiteGraph_subset_edges (hBZ he))).1
  obtain ⟨⟨g₀, hg₀, hig₀⟩, hchord⟩ := hA.linked_facePaths h hparts hlink hred₂ i
  -- the inner vertices
  have hinner : ∀ v, (∃ e ∈ B, v ∈ e) → v ∉ vertices (boundary P) →
      v ∉ S₁.linkSet ∧ (∀ s ∈ R, v ∈ s → s ∈ P) ∧
        B.filter (v ∈ ·) = (S₁.whiteGraph R).filter (v ∈ ·) ∧ (B.filter (v ∈ ·)).card = 2 := by
    rintro v ⟨e, he, hve⟩ hvb
    obtain ⟨he2, s₀, hs₀, hes₀⟩ := mem_edges.1 (mem_facePaths.1 he).2
    have hvP : v ∈ vertices P := mem_vertices.2 ⟨s₀, hs₀, hes₀ hve⟩
    have hstar : ∀ s ∈ R, v ∈ s → s ∈ P := fun s hs' hvs =>
      mem_of_interior_vertex h.refinement.isSurface hPR hP.toIsSurface hvP hvb hs' hvs
    have hvl : v ∉ S₁.linkSet := fun hvl => by
      obtain ⟨c, hc, hvc⟩ := mem_vertices.1
        (h.mem_vertices_boundary (mem_vertices.2 ⟨s₀, hPR hs₀, hes₀ hve⟩) hvl)
      obtain ⟨hcE, hc1⟩ := mem_filter.1 hc
      obtain ⟨hc2, s, hsR, hcs⟩ := mem_edges.1 hcE
      have h2 := degree_eq_two hP.degree_le (mem_sdiff.2
        ⟨mem_edges.2 ⟨hc2, s, hstar s hsR (hcs hvc), hcs⟩,
          fun hcb => hvb (mem_vertices.2 ⟨c, hcb, hvc⟩)⟩)
      have hle : degree P c ≤ degree R c := card_le_card (filter_subset_filter _ hPR)
      omega
    have heq : B.filter (v ∈ ·) = (S₁.whiteGraph R).filter (v ∈ ·) := by
      refine Subset.antisymm (filter_subset_filter _ hBZ) fun c hc => ?_
      obtain ⟨hc, hvc⟩ := mem_filter.1 hc
      obtain ⟨hc2, s, hsR, hcs⟩ := mem_edges.1 (whiteGraph_subset_edges hc)
      exact mem_filter.2
        ⟨mem_facePaths.2 ⟨hc, mem_edges.2 ⟨hc2, s, hstar s hsR (hcs hvc), hcs⟩⟩, hvc⟩
    refine ⟨hvl, hstar, heq, heq ▸ ?_⟩
    by_cases hax : ∃ c, ∃ ε ∈ chainEdges (S₁.axis c) (S₁.axisLength c), v ∈ openFace ε
    · obtain ⟨c, ε, hε, hvε⟩ := hax
      exact h.card_whiteGraph_axis hred₁ hε hvε (h.exists_triangle_of_edge (hBZ he) hve)
    · push Not at hax
      exact (h.card_whiteGraph_inner (hBZ he) hve hvl hax).2
  -- the path of the chord
  set Z := B.filter fun e => ∃ u ∈ e, ReflTransGen (EdgeLinked B) (node i) u
  have hZat : ∀ v, ReflTransGen (EdgeLinked B) (node i) v → Z.filter (v ∈ ·) = B.filter (v ∈ ·) :=
    fun v hv => by
      refine Subset.antisymm (filter_subset_filter _ (filter_subset _ _)) fun e he => ?_
      obtain ⟨he, hve⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨mem_filter.2 ⟨he, v, hve, hv⟩, hve⟩
  have hZoff : ∀ v, ¬ ReflTransGen (EdgeLinked B) (node i) v → Z.filter (v ∈ ·) = ∅ := fun v hv =>
    filter_eq_empty_iff.2 fun e he hve => by
      obtain ⟨heB, u, hue, hu⟩ := mem_filter.1 he
      exact hv (hu.tail ⟨e, heB, hue, hve⟩)
  have hedge : ∀ v, ReflTransGen (EdgeLinked B) (node i) v → ∃ e ∈ B, v ∈ e := fun v hv => by
    rcases hv.cases_tail with rfl | ⟨u, -, e, he, -, hve⟩
    exacts [⟨g₀, hg₀, hig₀⟩, ⟨e, he, hve⟩]
  have hends : ∀ v ∈ vertices (boundary P),
      (Z.filter (v ∈ ·)).card = if v = node i ∨ v = node (A₂.faceMate i) then 1 else 0 := by
    intro v hv
    by_cases hr : ReflTransGen (EdgeLinked B) (node i) v
    · have h1 : ∀ w ∈ vertices (boundary P), ReflTransGen (EdgeLinked B) (node i) w →
          (B.filter (w ∈ ·)).card = 1 := fun w hw hwr => by
        obtain ⟨e, he, hwe⟩ := hedge w hwr
        have := card_pos.2 ⟨e, (mem_filter.2 ⟨he, hwe⟩ : e ∈ B.filter (w ∈ ·))⟩
        have := hBbd w hw
        omega
      rw [hZat v hr, h1 v hv hr, if_pos]
      by_contra! hc
      obtain ⟨w, -, huniq⟩ := existsUnique_other_end hB2 hBle (h1 _ (hbd i (.inl rfl)) .refl)
      exact hc.2 ((huniq v ⟨hc.1, h1 v hv hr, hr⟩).trans
        (huniq _ ⟨hne.symm, h1 _ (hbd _ (.inr rfl)) hchord, hchord⟩).symm)
    · rw [hZoff v hr, card_empty, if_neg]
      rintro (rfl | rfl)
      exacts [hr .refl, hr hchord]
  obtain ⟨π, hjump, hbjump⟩ := hP.exists_parity (Z := Z)
    (fun e he => mem_interior_of_mem_facePaths h hl hlink (mem_filter.1 he).1)
    fun v hv => by
      obtain ⟨-, hvb⟩ := mem_sdiff.1 hv
      by_cases hr : ReflTransGen (EdgeLinked B) (node i) v
      · rw [hZat v hr, (hinner v (hedge v hr) hvb).2.2.2]
        exact even_two
      · rw [hZoff v hr, card_empty]
        exact ⟨0, rfl⟩
  -- across one edge at a vertex of the path
  have cross : ∀ v, ReflTransGen (EdgeLinked B) (node i) v →
      (∀ c ∈ S₁.cutGraph R, v ∈ c → c ∉ boundary R → c ∈ S₁.whiteGraph R) →
      ∀ s ∈ P, v ∈ s → ∀ t ∈ P, v ∈ t → turn side π s = turn side π t := by
    intro v hv hwhite s hsP hvs t htP hvt
    have hj := hP.star_connected v s hsP hvs t htP hvt
    clear hvt htP
    induction hj with
    | refl => rfl
    | @tail a b _ hab ih =>
      refine ih.trans ?_
      obtain ⟨ha, hb, c, hc, hvc, hca, hcb⟩ := hab
      rcases eq_or_ne a b with rfl | hab'
      · rfl
      have hcR : c ∈ edges R :=
        mem_edges.2 ⟨(mem_edges.1 hc).1, a, hPR ha, hca⟩
      have hcint : c ∈ interior P := mem_sdiff.2 ⟨hc, fun hcb' => hab'
        (card_le_one.1 (mem_filter.1 hcb').2.le a (mem_filter.2 ⟨ha, hca⟩) b
          (mem_filter.2 ⟨hb, hcb⟩))⟩
      have hcRb : c ∉ boundary R := fun hcb' => hab'
        (card_le_one.1 (mem_filter.1 hcb').2.le a (mem_filter.2 ⟨hPR ha, hca⟩) b
          (mem_filter.2 ⟨hPR hb, hcb⟩))
      have hπ := hjump c hcint a ha b hb hca hcb hab'
      have hside := hs.side_ne_iff c hcR a (hPR ha) b (hPR hb) hca hcb hab'
      by_cases hcG : c ∈ S₁.cutGraph R
      · have hcZ : c ∈ Z := mem_filter.2
          ⟨mem_facePaths.2 ⟨hwhite c hcG hvc hcRb, hc⟩, v, hvc, hv⟩
        rw [if_pos hcZ] at hπ
        have hne' : side b = !side a := Bool.eq_not.2 (Ne.symm (hside.2 hcG))
        have hπb : π b = π a + 1 := by
          rw [← hπ, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        simp only [turn, hne', turn_flip, hπb]
        ring_nf
        rw [show (2 : ZMod 2) = 0 from rfl, zero_add]
      · rw [if_neg fun hcZ => hcG (mem_sdiff.1
          (whiteGraph_subset (hBZ (mem_filter.1 hcZ).1))).1] at hπ
        simp only [turn, not_ne_iff.1 (fun hne' => hcG (hside.1 hne')),
          CharTwo.add_eq_zero.1 hπ]
  -- where two edges of the path meet
  have hwhite : ∀ v e, e ∈ B → v ∈ e →
      (∀ c, ∀ ε ∈ chainEdges (S₁.axis c) (S₁.axisLength c), v ∉ openFace ε) →
      ∀ c ∈ S₁.cutGraph R, v ∈ c → c ∉ boundary R → c ∈ S₁.whiteGraph R := by
    intro v e he hve hax c hc hvc hcb
    by_cases hvl : v ∈ S₁.linkSet
    · obtain ⟨q, rfl⟩ := h.exists_end_of_mem_linkSet Tr₁ (hBZ he) hve hvl
      obtain ⟨-, -, e', he', -, huniq⟩ := h.card_end Tr₁ q
      exact huniq c hc hvc hcb ▸ whiteEdges_subset_whiteGraph _ he'
    · have hc' : c ∈ (S₁.whiteGraph R).filter (v ∈ ·) :=
        (h.card_whiteGraph_inner (hBZ he) hve hvl hax).1 ▸ mem_filter.2 ⟨hc, hvc⟩
      exact (mem_filter.1 hc').1
  -- one value at each edge
  have same : ∀ v, ReflTransGen (EdgeLinked B) (node i) v → ∀ k ∈ B, v ∈ k → ∀ p ∈ P, k ⊆ p →
      ∀ q ∈ P, k ⊆ q → turn side π p = turn side π q := by
    intro v hv k hk hvk p hp hkp q hq hkq
    rcases eq_or_ne p q with rfl | hpq
    · rfl
    have hπ := hjump k (mem_interior_of_mem_facePaths h hl hlink hk) p hp q hq hkp hkq hpq
    rw [if_pos (mem_filter.2 ⟨hk, v, hvk, hv⟩)] at hπ
    have hne'' : side q = !side p := Bool.eq_not.2 (Ne.symm
      ((hs.side_ne_iff k (whiteGraph_subset_edges (hBZ hk)) p (hPR hp) q (hPR hq) hkp hkq
        hpq).2 (mem_sdiff.1 (whiteGraph_subset (hBZ hk))).1))
    have hπt : π q = π p + 1 := by
      rw [← hπ, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    simp only [turn, hne'', turn_flip, hπt]
    ring_nf
    rw [show (2 : ZMod 2) = 0 from rfl, zero_add]
  have step : ∀ v, ReflTransGen (EdgeLinked B) (node i) v →
      ∀ e ∈ B, v ∈ e → ∀ g ∈ B, v ∈ g → ∀ s ∈ P, e ⊆ s → ∀ t ∈ P, g ⊆ t →
        turn side π s + d e = turn side π t + d g := by
    intro v hv e he hve g hg hvg s hsP hes t htP hgt
    have hxv : ReflTransGen (EdgeLinked (S₁.whiteGraph R)) x v := hxi.trans
      (ReflTransGen.mono (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hBZ hc, ha, hb⟩) _ _ hv)
    have hle := h.card_whiteGraph_le hred₁ Tr₁ v
    by_cases hax : ∃ c, ∃ ε ∈ chainEdges (S₁.axis c) (S₁.axisLength c), v ∈ openFace ε
    swap
    · push Not at hax
      rw [cross v hv (hwhite v e he hve hax) s hsP (hes hve) t htP (hgt hvg)]
      rcases eq_or_ne e g with rfl | hne'
      · rfl
      have := hd.add_eq hle hxv hne' (hBZ he) hve (hBZ hg) hvg
      rw [axisMark_eq_zero hax, CharTwo.add_eq_zero] at this
      rw [this]
    rcases eq_or_ne e g with rfl | hne'
    · rw [same v hv e he hve s hsP hes t htP hgt]
    -- an event of the first frame
    have hvb : v ∉ vertices (boundary P) := fun hvb => hne' (card_le_one.1 (hBbd v hvb) e
      (mem_filter.2 ⟨he, hve⟩) g (mem_filter.2 ⟨hg, hvg⟩))
    obtain ⟨hvl, hstar, -, -⟩ := hinner v ⟨e, he, hve⟩ hvb
    obtain ⟨c, ε, hε, hvε⟩ := hax
    obtain ⟨t₀, ht₀, hvt₀⟩ := h.exists_triangle_of_edge (hBZ he) hve
    obtain ⟨-, -, hW⟩ := h.card_axis hred₁ hε hvε ⟨t₀, ht₀, hvt₀⟩
    obtain ⟨b, hb⟩ := exists_eq_axisEdge hε hvε (hBZ he) hve
    obtain ⟨b', hb'⟩ := exists_eq_axisEdge hε hvε (hBZ hg) hvg
    obtain rfl : b' = !b := Bool.eq_not.2 fun hbb => hne' (card_le_one.1 (hW b).1.le e
      (mem_filter.2 ⟨hb, hve⟩) g (mem_filter.2 ⟨hbb ▸ hb', hvg⟩))
    obtain ⟨e₁, he₁, f₁, hf₁, hve₁, hvf₁, s₁, hs₁, t₁, ht₁, hes₁, hft₁, hσs₁, hσt₁, hj₁⟩ :=
      h.exists_fan_upper hred₁ hs hpar (c, b) hε hvε ht₀ hvt₀
    obtain ⟨e₂, he₂, f₂, hf₂, hve₂, hvf₂, s₂, hs₂, t₂, ht₂, hes₂, hft₂, hσs₂, hσt₂, hj₂⟩ :=
      h.exists_fan_lower hred₁ hs hpar (c, !b) hε hvε ht₀ hvt₀
    obtain rfl : e₁ = e := card_le_one.1 (hW b).1.le e₁ (mem_filter.2 ⟨he₁, hve₁⟩) e
      (mem_filter.2 ⟨hb, hve⟩)
    obtain rfl : e₂ = g := card_le_one.1 (hW (!b)).1.le e₂ (mem_filter.2 ⟨he₂, hve₂⟩) g
      (mem_filter.2 ⟨hb', hvg⟩)
    rw [Frame.flip_apply, Bool.not_not] at hf₂
    obtain rfl : f₁ = f₂ := card_le_one.1 (hW b).2.le f₁ (mem_filter.2 ⟨hf₁, hvf₁⟩) f₂
      (mem_filter.2 ⟨hf₂, hvf₂⟩)
    -- in a fan the parity stays
    have hfan : ∀ {a b : Finset E}, v ∈ a → a ∈ R →
        ReflTransGen (Adj R fun g => v ∈ g ∧ g ∉ S₁.cutGraph R) a b → π a = π b := by
      intro a b hva haR hab
      induction hab with
      | refl => rfl
      | @tail p q _ hpq ih =>
        refine ih.trans ?_
        obtain ⟨hp, hq, k, hk, ⟨hvk, hkG⟩, hkp, hkq⟩ := hpq
        rcases eq_or_ne p q with rfl | hpq'
        · rfl
        have hpP := hstar p hp (hkp hvk)
        have hqP := hstar q hq (hkq hvk)
        have hkint : k ∈ interior P := mem_sdiff.2
          ⟨mem_edges.2 ⟨(mem_edges.1 hk).1, p, hpP, hkp⟩,
            fun hkb => hvb (mem_vertices.2 ⟨k, hkb, hvk⟩)⟩
        have hπ := hjump k hkint p hpP q hqP hkp hkq hpq'
        rw [if_neg fun hkZ => hkG (mem_sdiff.1
          (whiteGraph_subset (hBZ (mem_filter.1 hkZ).1))).1] at hπ
        exact CharTwo.add_eq_zero.1 hπ
    have hf : π t₁ = π t₂ := by
      have hne₁₂ : t₁ ≠ t₂ := fun e => by simp [e, hσt₂] at hσt₁
      have ht₁P := hstar t₁ ht₁ (hft₁ hvf₁)
      have hfint : f₁ ∈ interior P := mem_sdiff.2
        ⟨mem_edges.2 ⟨(mem_edges.1 ((mem_cutGraph.1 (mem_sdiff.1 (blackEdges_subset _ hf₁)).1
          ).resolve_left (mem_sdiff.1 (blackEdges_subset _ hf₁)).2).1).1, t₁, ht₁P, hft₁⟩,
          fun hkb => hvb (mem_vertices.2 ⟨f₁, hkb, hvf₁⟩)⟩
      have hπ := hjump f₁ hfint t₁ ht₁P t₂ (hstar t₂ ht₂ (hft₂ hvf₂)) hft₁ hft₂ hne₁₂
      rw [if_neg fun hfZ => ?_] at hπ
      · exact CharTwo.add_eq_zero.1 hπ
      · obtain ⟨k, hk⟩ := mem_whiteGraph.1 (hBZ (mem_filter.1 hfZ).1)
        exact disjoint_left.1 (h.disjoint_whiteEdges_blackEdges k (c, b)) hk hf₁
    have hπ₁₂ : π s₁ = π s₂ :=
      (hfan (hes₁ hve₁) hs₁ hj₁).trans (hf.trans (hfan (hes₂ hve₂) hs₂ hj₂).symm)
    rw [same v hv e₁ he hve s hsP hes s₁ (hstar s₁ hs₁ (hes₁ hve₁)) hes₁,
      same v hv e₂ hg hvg t htP hgt s₂ (hstar s₂ hs₂ (hes₂ hve₂)) hes₂]
    have := hd.add_eq hle hxv hne' (hBZ he) hve (hBZ hg) hvg
    have hmark : S₁.axisMark v = 1 := by
      unfold axisMark; exact if_pos ⟨c, ε, hε, hvε⟩
    rw [hmark] at this
    have hdg : d e₂ = d e₁ + 1 := by
      rw [← this, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    simp only [turn, hσs₁, hσs₂, cond_true, cond_false, hπ₁₂, hdg]
    ring
  -- so along the path
  obtain ⟨he2, s₀, hs₀, hgs₀⟩ := mem_edges.1 (mem_facePaths.1 hg₀).2
  have hall : ∀ u, ReflTransGen (EdgeLinked B) (node i) u → ∀ e ∈ B, u ∈ e → ∀ s ∈ P, e ⊆ s →
      turn side π s + d e = turn side π s₀ + d g₀ := by
    intro u hu
    induction hu with
    | refl => exact fun e he hue s hsP hes => step _ .refl e he hue g₀ hg₀ hig₀ s hsP hes s₀ hs₀ hgs₀
    | @tail a b hia hab ih =>
      intro e he hbe s hsP hes
      obtain ⟨g, hg, hag, hbg⟩ := hab
      obtain ⟨-, t, ht, hgt⟩ := mem_edges.1 (mem_facePaths.1 hg).2
      exact (step b (hia.tail ⟨g, hg, hag, hbg⟩) e he hbe g hg hbg s hsP hes t ht hgt).trans
        (ih g hg hag t ht hgt)
  refine ⟨π, turn side π s₀ + d g₀, fun v f g hf hg hfg hvf hvg s hsP t htP hfs hgt => ?_,
    fun p hp s hsP hps e he hpe => ?_⟩
  · rw [hbjump v f g hf hg hfg hvf hvg s hsP t htP hfs hgt,
      hends v (mem_vertices.2 ⟨f, hf, hvf⟩)]
    push_cast
    rfl
  · have hr : ReflTransGen (EdgeLinked B) (node i) (node p) := by
      rcases hp with rfl | rfl
      exacts [.refl, hchord]
    have hax : ∀ c, ∀ ε ∈ chainEdges (S₁.axis c) (S₁.axisLength c), node p ∉ openFace ε := by
      intro c ε hε hpε
      rcases p with q | v
      · refine notMem_linkSet_of_mem_axis hred₁ hε hpε ?_
        rw [hA.node_end, ← hlink]
        exact Tr₂.rim_mem_linkSet (Tr₂.endPlace_mem q).2.le
      · obtain ⟨ε₂, hε₂, hx₂, -⟩ := hA.exists_axis v
        have := axisMark_of_mem_axis h.isTransverse hred₂ hlink hε₂ hx₂
        rw [axisMark, if_pos ⟨c, ε, hε, hpε⟩] at this
        exact one_ne_zero this
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 (mem_facePaths.1 he).2
    rw [← hall _ hr e he hpe t ht het,
      ← cross _ hr (hwhite _ e he hpe hax) s hsP hps t ht (het hpe)]
    rfl

end IsDrawn

end Canon.Flyping.FrameCells
