/-
Tests for arc complexes and flip graphs.
-/
import Canon.MarkedSurface.TaggedArc.Arc.Sanity
import Canon.MarkedSurface.TaggedArc.Complex
import Canon.MarkedSurface.TaggedArc.Tagged.Sanity
import Canon.MarkedSurface.TaggedArc.Witnesses.Square
import Canon.Lemmas.FareySet.TaggedExchanges
import Canon.MarkedSurface.TaggedArc.Witnesses.DigonTagged
import Canon.Lemmas.MarkedSurface.TaggedArc.LoopDictionary
import Mathlib.Data.Fintype.Powerset

/-!
# Tests for arc complexes and flip graphs

Faces, three-element simplices and non-faces of the complexes on the half-plane with three
punctures and on the plane with four; maximal finite simplices and triangulations; the flip
graphs of the square, each one edge, two tagged triangulations of the half-plane that are not
adjacent and two ideal triangulations of the plane with four punctures that are not adjacent;
in the once-punctured digon the flips of the self-folded triangulation and the two tagged flips
of the pair of spokes, which change a tag; the four tagged triangulations of the digon, whose flips
form a cycle of length four.
-/

namespace MarkedSurface

noncomputable section

open Set
open scoped Manifold

section

variable {α : Type*}

/-- Two sets are neighbours exactly when they are a common set with one more element each, and
these elements differ. -/
theorem exchangeNeighbours_adj_iff (p : Set α → Prop) (T T' : {T : Set α // p T}) :
    (exchangeNeighbours p).Adj T T' ↔
      ∃ ρ a b, a ∉ ρ ∧ b ∉ ρ ∧ a ≠ b ∧ T.1 = insert a ρ ∧ T'.1 = insert b ρ := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := ncard_eq_one.1 h1
    obtain ⟨b, hb⟩ := ncard_eq_one.1 h2
    have ha' : a ∈ T.1 \ T'.1 := ha ▸ rfl
    have hb' : b ∈ T'.1 \ T.1 := hb ▸ rfl
    refine ⟨T.1 ∩ T'.1, a, b, fun h => ha'.2 h.2, fun h => hb'.2 h.1,
      fun h => hb'.2 (h ▸ ha'.1), ?_, ?_⟩
    · rw [insert_eq, union_comm, ← ha, inter_union_sdiff]
    · rw [insert_eq, union_comm, inter_comm, ← hb, inter_union_sdiff]
  · rintro ⟨ρ, a, b, ha, hb, hab, h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, h2, show insert a ρ \ insert b ρ = {a} by ext; simp; aesop, ncard_singleton]
    · rw [h1, h2, show insert b ρ \ insert a ρ = {b} by ext; simp; aesop, ncard_singleton]

end

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  (M : Finset S)

/-- The maximal sets of pairwise compatible tagged arcs are the tagged triangulations, and every
face lies in one. -/
theorem exists_isTaggedTriangulation_of_mem {s : Finset (TaggedArc I M)}
    (hs : s ∈ taggedArcComplex I M) :
    ∃ U : Set (TaggedArc I M), (s : Set (TaggedArc I M)) ⊆ U ∧ IsTaggedTriangulation U :=
  exists_isTaggedTriangulation_superset hs.2

variable {I M} in
/-- A set of pairwise compatible arcs lies in an ideal triangulation. -/
theorem exists_isIdealTriangulation_superset {T : Set (Arc I M)}
    (hT : T.Pairwise Arc.Compatible) : ∃ U, T ⊆ U ∧ IsIdealTriangulation U := by
  have hsymm : ∀ {a b : Arc I M}, a.Compatible b → b.Compatible a := by
    rintro a b (h | ⟨C, C', h1, h2, h3⟩)
    exacts [Or.inl h.symm, Or.inr ⟨C', C, h2, h1, inter_comm C C' ▸ h3⟩]
  obtain ⟨U, hsU, hU⟩ := zorn_subset_nonempty {U : Set (Arc I M) | U.Pairwise Arc.Compatible}
    (fun c hc hchain _ => ⟨⋃₀ c, (pairwise_sUnion hchain.directedOn).2 fun s hs => hc hs,
      fun s hs => subset_sUnion_of_mem hs⟩) T hT
  exact ⟨U, hsU, hU.prop, fun a ha => hU.mem_of_prop_insert
    (hU.prop.insert fun b hb _ => ⟨ha b hb, hsymm (ha b hb)⟩)⟩

/-- A pair is a simplex exactly when it is compatible. -/
theorem pair_mem_taggedArcComplex_iff [DecidableEq (TaggedArc I M)] (α β : TaggedArc I M) :
    {α, β} ∈ taggedArcComplex I M ↔ α.Compatible β := by
  constructor
  · rintro ⟨-, h⟩
    by_cases hab : α = β
    · exact hab ▸ α.compatible_refl
    · exact h (by simp) (by simp) hab
  · intro h
    refine ⟨⟨α, Finset.mem_insert_self _ _⟩, ?_⟩
    rw [Finset.coe_pair, pairwise_pair]
    exact fun _ => ⟨h, h.symm⟩

/-- A pair is a simplex of the arc complex exactly when it is compatible. -/
theorem pair_mem_arcComplex_iff [DecidableEq (Arc I M)] (a b : Arc I M) :
    {a, b} ∈ arcComplex I M ↔ a.Compatible b := by
  have hsymm : ∀ {a b : Arc I M}, a.Compatible b → b.Compatible a := by
    rintro a b (h | ⟨C, C', h1, h2, h3⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨C', C, h2, h1, inter_comm C C' ▸ h3⟩
  constructor
  · rintro ⟨-, h⟩
    by_cases hab : a = b
    · exact Or.inl hab
    · exact h (by simp) (by simp) hab
  · intro h
    refine ⟨⟨a, Finset.mem_insert_self _ _⟩, ?_⟩
    rw [Finset.coe_pair, pairwise_pair]
    exact fun _ => ⟨h, hsymm h⟩

/-- A triangle of pairwise compatible tagged arcs is filled in. -/
theorem triple_mem_taggedArcComplex [DecidableEq (TaggedArc I M)] {α β γ : TaggedArc I M}
    (h1 : α.Compatible β) (h2 : β.Compatible γ) (h3 : α.Compatible γ) :
    {α, β, γ} ∈ taggedArcComplex I M := by
  refine ⟨⟨α, Finset.mem_insert_self _ _⟩, ?_⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | assumption
    | exact h1.symm
    | exact h2.symm
    | exact h3.symm

/-- Adjacent tagged triangulations differ in one tagged arc on each side. -/
theorem taggedFlipGraph_adj_iff (T T' : {T : Set (TaggedArc I M) // IsTaggedTriangulation T}) :
    (taggedFlipGraph I M).Adj T T' ↔
      ∃ ρ a b, a ∉ ρ ∧ b ∉ ρ ∧ a ≠ b ∧ T.1 = insert a ρ ∧ T'.1 = insert b ρ :=
  exchangeNeighbours_adj_iff _ T T'

/-- Adjacent ideal triangulations differ in one arc on each side. -/
theorem flipGraph_adj_iff (T T' : {T : Set (Arc I M) // IsIdealTriangulation T}) :
    (flipGraph I M).Adj T T' ↔
      ∃ ρ a b, a ∉ ρ ∧ b ∉ ρ ∧ a ≠ b ∧ T.1 = insert a ρ ∧ T'.1 = insert b ρ :=
  exchangeNeighbours_adj_iff _ T T'

/-- The finite ideal triangulations are the simplices of the arc complex to which no arc can be
added. -/
theorem isIdealTriangulation_coe_iff {s : Finset (Arc I M)} (hs : s.Nonempty) :
    IsIdealTriangulation (s : Set (Arc I M)) ↔
      s ∈ arcComplex I M ∧ ∀ t ∈ arcComplex I M, s ⊆ t → t = s := by
  classical
  have hsymm : ∀ {a b : Arc I M}, a.Compatible b → b.Compatible a := by
    rintro a b (h | ⟨C, C', h1, h2, h3⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨C', C, h2, h1, inter_comm C C' ▸ h3⟩
  constructor
  · refine fun h => ⟨⟨hs, h.1⟩, fun t ht hst => (hst.antisymm
      fun a ha => h.2 a fun b hb => ?_).symm⟩
    by_cases hab : a = b
    · exact Or.inl hab
    · exact ht.2 ha (hst hb) hab
  · rintro ⟨h, hmax⟩
    refine ⟨h.2, fun a ha => ?_⟩
    have := hmax (insert a s) ⟨Finset.insert_nonempty a s, ?_⟩ (Finset.subset_insert a s)
    · exact this ▸ Finset.mem_insert_self a s
    · rw [Finset.coe_insert]
      exact h.2.insert fun b hb _ => ⟨ha b hb, hsymm (ha b hb)⟩

open Classical in
/-- The flip graph is the dual graph of the arc complex: two finite triangulations are joined
exactly when their common face misses one arc of each. -/
theorem flipGraph_adj_iff_common_face {s t : Finset (Arc I M)}
    (hs : IsIdealTriangulation (s : Set (Arc I M))) (ht : IsIdealTriangulation (t : Set (Arc I M))) :
    (flipGraph I M).Adj ⟨_, hs⟩ ⟨_, ht⟩ ↔
      (s ∩ t).card + 1 = s.card ∧ (s ∩ t).card + 1 = t.card := by
  show ((s : Set (Arc I M)) \ (t : Set (Arc I M))).ncard = 1 ∧
    ((t : Set (Arc I M)) \ (s : Set (Arc I M))).ncard = 1 ↔ _
  rw [← Finset.coe_sdiff, ← Finset.coe_sdiff, ncard_coe_finset, ncard_coe_finset]
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at h2
  omega

/-- A triangle of related elements is a face, a pair of unrelated ones is not. -/
theorem cliqueFaces_examples :
    (Finset.univ : Finset (Fin 3)) ∈ cliqueFaces (fun _ _ : Fin 3 => True) ∧
      ({0, 1} : Finset (Fin 3)) ∉ cliqueFaces (fun a b : Fin 3 => a = b) :=
  ⟨⟨Finset.univ_nonempty, fun _ _ _ _ _ => trivial⟩,
    fun h => absurd (h.2 (by simp : (0 : Fin 3) ∈ _) (by simp : (1 : Fin 3) ∈ _) (by decide))
      (by decide)⟩

/-- Two one-element subsets of a two-element set are neighbours. -/
theorem exchangeNeighbours_example :
    (exchangeNeighbours fun _ : Set Bool => True).Adj ⟨{true}, trivial⟩ ⟨{false}, trivial⟩ :=
  ⟨by simp [sdiff_singleton_eq_self], by simp [sdiff_singleton_eq_self]⟩

end

namespace HalfPlaneExample

attribute [local instance] t2Space

open Classical in
/-- The plain arc with a singly notched copy is an edge of the tagged arc complex, and so is the
pair of arcs `p q`, `p r` in the arc complex. -/
theorem edges :
    {taggedPQ ∅ (empty_subset _), taggedPQ {q} (by simp)} ∈ taggedArcComplex (𝓡∂ 2) M ∧
      {pq, pr} ∈ arcComplex (𝓡∂ 2) M :=
  ⟨(pair_mem_taggedArcComplex_iff _ _ _ _).2 compatible_plain_notched,
    (pair_mem_arcComplex_iff _ _ _ _).2 compatible_pq_pr⟩

/-- No face holds versions of `p q` notched at different single ends. -/
theorem nonEdge_of_opposite : ∀ s ∈ taggedArcComplex (𝓡∂ 2) M, ∀ α ∈ s, ∀ β ∈ s,
    α.arc = pq → β.arc = pq → α.notched = {p} → β.notched = {q} → False := by
  intro s hs α hα β hβ h1 h2 h3 h4
  have hne : α ≠ β := fun h => p_ne_q (singleton_injective (h3 ▸ h4 ▸ h ▸ rfl))
  obtain ⟨x, hx, hx'⟩ := (hs.2 hα hβ hne).2.2 (h1.trans h2.symm)
  rw [h1, ends_pq] at hx
  rw [h3, h4] at hx'
  rcases hx with rfl | rfl
  · exact p_ne_q (hx'.1 rfl)
  · exact p_ne_q (hx'.2 rfl).symm

open Classical in
/-- Versions notched at different single ends do not span an edge. -/
theorem nonEdge :
    {taggedPQ {p} (by simp), taggedPQ {q} (by simp)} ∉ taggedArcComplex (𝓡∂ 2) M :=
  fun h => not_compatible_opposite ((pair_mem_taggedArcComplex_iff _ _ _ _).1 h)

open Classical in
/-- The segments `p q`, `p r` and the loop at `p` around `q` are a simplex of the arc complex. -/
theorem triangle : {pp, pq, pr} ∈ arcComplex (𝓡∂ 2) M ∧ ({pp, pq, pr} : Finset _).card = 3 := by
  have h1 : pp.Compatible pq := by
    refine Or.inr ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
    rintro _ ⟨⟨t, rfl⟩, u, hu⟩
    have h := congrArg toC hu
    simp [toC_segPQ, toC_loop, Complex.ext_iff] at h
    obtain ⟨h0, h1⟩ := h
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ))
    have hu0 : (u : ℝ) = 0 := by nlinarith [u.2.1, u.2.2]
    have he : segPQ u = p := toC_injective (by
      rw [toC_segPQ, toC_p, hu0]; simp [Complex.ext_iff])
    exact hu ▸ he ▸ (mem_M.2 (Or.inl rfl))
  have h2 : pp.Compatible pr := by
    refine Or.inr ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
    rintro _ ⟨⟨t, rfl⟩, u, hu⟩
    have h := congrArg toC hu
    simp [toC_segPR, toC_loop, Complex.ext_iff] at h
    obtain ⟨h0, h1⟩ := h
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ))
    have hu0 : (u : ℝ) = 0 := by nlinarith [u.2.1, u.2.2]
    have he : segPR u = p := toC_injective (by
      rw [toC_segPR, toC_p, hu0]; simp [Complex.ext_iff])
    exact hu ▸ he ▸ (mem_M.2 (Or.inl rfl))
  have hne1 : pp ≠ pq := fun h => by
    have h' : q ∈ pp.ends := h ▸ (by simp [ends_pq])
    simp [ends_pp, p_ne_q.symm] at h'
  have hne2 : pp ≠ pr := fun h => by
    have h' : r ∈ pp.ends := h ▸ (by simp [ends_pr])
    simp [ends_pp, p_ne_r.symm] at h'
  have hsymm : ∀ {a b : Arc (𝓡∂ 2) M}, a.Compatible b → b.Compatible a := by
    rintro a b (h | ⟨C, C', h1, h2, h3⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨C', C, h2, h1, inter_comm C C' ▸ h3⟩
  refine ⟨⟨⟨pp, Finset.mem_insert_self _ _⟩, ?_⟩, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_pair]
    refine Set.Pairwise.insert (pairwise_pair.2 fun _ => ⟨compatible_pq_pr, hsymm compatible_pq_pr⟩)
      fun b hb _ => ?_
    rcases hb with rfl | rfl
    · exact ⟨h1, hsymm h1⟩
    · exact ⟨h2, hsymm h2⟩
  · rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair pq_ne_pr]

/-- Two tagged triangulations, one with `p q` and `p r` plain and one with both notched at both
ends, differ in at least two tagged arcs and are not joined by a flip. -/
theorem not_adj_plain_notched :
    ∃ U U' : {T : Set (TaggedArc (𝓡∂ 2) M) // IsTaggedTriangulation T},
      U ≠ U' ∧ ¬ (taggedFlipGraph (𝓡∂ 2) M).Adj U U' := by
  have compatible_plain :
      (taggedPQ ∅ (empty_subset _)).Compatible (taggedPR ∅ (empty_subset _)) :=
    ⟨compatible_pq_pr, fun _ x _ _ => by simp [taggedPQ, taggedPR], fun h => absurd h pq_ne_pr⟩
  have compatible_notched :
      (taggedPQ {p, q} subset_rfl).Compatible (taggedPR {p, r} subset_rfl) :=
    ⟨compatible_pq_pr, fun _ x hx hx' => by
      simp [taggedPQ, taggedPR, ends_pq, ends_pr] at hx hx' ⊢; tauto,
      fun h => absurd h pq_ne_pr⟩
  obtain ⟨U, hsub, hU⟩ := exists_isTaggedTriangulation_superset
    (T := {taggedPQ ∅ (empty_subset _), taggedPR ∅ (empty_subset _)})
    (pairwise_pair.2 fun _ => ⟨compatible_plain, compatible_plain.symm⟩)
  obtain ⟨U', hsub', hU'⟩ := exists_isTaggedTriangulation_superset
    (T := {taggedPQ {p, q} subset_rfl, taggedPR {p, r} subset_rfl})
    (pairwise_pair.2 fun _ => ⟨compatible_notched, compatible_notched.symm⟩)
  have ha : taggedPQ ∅ (empty_subset _) ∈ U := hsub (Or.inl rfl)
  have hb : taggedPR ∅ (empty_subset _) ∈ U := hsub (Or.inr rfl)
  have hna : taggedPQ ∅ (empty_subset _) ∉ U' := fun h => by
    have := hU'.1 h (hsub' (Or.inr rfl)) fun e => pq_ne_pr (congrArg TaggedArc.arc e)
    have := (this.2.1 pq_ne_pr p (by simp [taggedPQ, ends_pq]) (by simp [taggedPR, ends_pr])).2
      (by simp [taggedPR])
    simp [taggedPQ] at this
  have hnb : taggedPR ∅ (empty_subset _) ∉ U' := fun h => by
    have := hU'.1 h (hsub' (Or.inl rfl)) fun e => pq_ne_pr (congrArg TaggedArc.arc e).symm
    have := (this.2.1 pq_ne_pr.symm p (by simp [taggedPR, ends_pr])
      (by simp [taggedPQ, ends_pq])).2 (by simp [taggedPQ])
    simp [taggedPR] at this
  refine ⟨⟨U, hU⟩, ⟨U', hU'⟩, fun e => ?_, fun hadj => ?_⟩
  · have he : U = U' := congrArg Subtype.val e
    exact hna (he ▸ ha)
  obtain ⟨x, hx⟩ := ncard_eq_one.1 hadj.1
  have hx' : U \ U' = {x} := hx
  have e1 : taggedPQ ∅ (empty_subset _) = x :=
    mem_singleton_iff.1 (hx' ▸ mem_sdiff_of_mem ha hna)
  have e2 : taggedPR ∅ (empty_subset _) = x :=
    mem_singleton_iff.1 (hx' ▸ mem_sdiff_of_mem hb hnb)
  exact pq_ne_pr (congrArg TaggedArc.arc (e1.trans e2.symm))

end HalfPlaneExample

namespace PlanarExample

open PlanarCrossing

/-- No face of the arc complex holds two crossing arcs. -/
theorem nonFace_of_crossing : ∀ s ∈ arcComplex 𝓘(ℝ, ℂ) crossMarks,
    loopArc ∈ s → segmentArc ∈ s → False := fun _ hs h h' =>
  PlanarCrossing.not_compatible (hs.2 h h' fun he => PlanarCrossing.not_compatible (Or.inl he))

/-- No face of the tagged arc complex holds two crossing arcs. -/
theorem nonFace_of_crossing_tagged : ∀ s ∈ taggedArcComplex 𝓘(ℝ, ℂ) crossMarks,
    taggedLoop ∅ (empty_subset _) ∈ s → taggedSegment ∅ (empty_subset _) ∈ s → False :=
  fun _ hs h h' => not_compatible_plain (hs.2 h h' fun he => PlanarCrossing.not_compatible
    (Or.inl (congrArg TaggedArc.arc he)))

/-- A bump under the real axis between `-2` and `0`. -/
def dip : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, z.im + z.re * (z.re + 2)⟩
  invFun z := ⟨z.re, z.im - z.re * (z.re + 2)⟩
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun :=
    (Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
      (show Continuous fun z : ℂ => z.im + z.re * (z.re + 2) by fun_prop))).congr fun z => by
        simp [Complex.ext_iff]
  continuous_invFun :=
    (Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
      (show Continuous fun z : ℂ => z.im - z.re * (z.re + 2) by fun_prop))).congr fun z => by
        simp [Complex.ext_iff]

/-- The curve from `-2` to `0` below `-1/2` is an arc. -/
theorem isSimpleArcCurve_dip :
    IsSimpleArcCurve 𝓘(ℝ, ℂ) crossMarks (dip '' PlanarCurves.realSegment (-2) 0) := by
  have hp : ∀ t : unitInterval, (dip (PlanarCurves.segmentPath (-2) 0 t)).re = -2 + t * 2 ∧
      (dip (PlanarCurves.segmentPath (-2) 0 t)).im = (-2 + t * 2) * (t * 2) := fun t => by
    constructor <;> simp [dip, PlanarCurves.segmentPath]
  refine ⟨⟨dip ∘ PlanarCurves.segmentPath (-2) 0,
      dip.continuous.comp (PlanarCurves.continuous_segmentPath _ _),
    range_comp _ _, ?_, ?_, fun s t h => Or.inl ?_, fun t n0 n1 => ⟨fun hm => ?_, ?_⟩⟩, ?_⟩
  · simp [crossMarks, Complex.ext_iff, hp]
  · simp [crossMarks, Complex.ext_iff, hp]
  · have e := (hp s).1.symm.trans ((congrArg Complex.re h).trans (hp t).1)
    exact Subtype.ext (by linarith)
  · have ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := ⟨lt_of_le_of_ne t.2.1 fun e => n0 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => n1 (Subtype.ext e)⟩
    have him : (dip (PlanarCurves.segmentPath (-2) 0 t)).im ≠ 0 := by
      rw [(hp t).2]
      exact mul_ne_zero (by linarith) (by linarith)
    simp [crossMarks] at hm
    rcases hm with hm | hm | hm | hm <;> simp [hm] at him
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact notMem_empty _
  rintro ⟨e, hec, hei, hsub, hsup, hem⟩
  refine ArcSanity.not_cutsOut_realSegment (crossMarks.image dip.symm)
    (show (-2 : ℝ) < 0 by norm_num) ⟨dip.symm ∘ e, dip.symm.continuous.comp hec,
      fun z w hzw => ?_, ?_, ?_, fun z hz => ?_⟩
  · rcases hei z w (dip.symm.injective hzw) with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨Finset.mem_image_of_mem _ h, h'⟩
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hsub (mem_image_of_mem _ hx)
    exact ⟨z, hz, by simp [hzx]⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxe⟩ := (hsup ⟨z, hz, rfl⟩).resolve_right
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
    exact Or.inl (by rwa [Function.comp_apply, ← hxe, Homeomorph.symm_apply_apply])
  · obtain ⟨a, x, hx, hxe⟩ := hem z (by simpa [Finset.mem_image] using hz)
    exact ⟨a, by rwa [Function.comp_apply, ← hxe, Homeomorph.symm_apply_apply]⟩

/-- The arc from `-2` to `0` below `-1/2`. -/
def dipArc : Arc 𝓘(ℝ, ℂ) crossMarks := Arc.mk _ isSimpleArcCurve_dip

/-- Two ideal triangulations need not be joined: one holding the two arcs that the loop crosses and
one holding the loop differ in at least two arcs. -/
theorem flipGraph_exists_not_adj :
    ∃ T T' : {T : Set (Arc 𝓘(ℝ, ℂ) crossMarks) // IsIdealTriangulation T},
      T ≠ T' ∧ ¬ (flipGraph 𝓘(ℝ, ℂ) crossMarks).Adj T T' := by
  have hsymm : ∀ {a b : Arc 𝓘(ℝ, ℂ) crossMarks}, a.Compatible b → b.Compatible a := by
    rintro a b (h | ⟨C, C', h1, h2, h3⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨C', C, h2, h1, inter_comm C C' ▸ h3⟩
  have hends : dipArc.ends = {-2, 0} := by
    show dip '' PlanarCurves.realSegment (-2) 0 ∩ ↑crossMarks = _
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hm⟩
      obtain ⟨h0, h1, h2⟩ := (PlanarCurves.mem_realSegment_iff (by norm_num) w).1 hw
      simp [crossMarks, dip, Complex.ext_iff, h0] at hm ⊢
      rcases hm with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp_all <;> norm_num at *
    · rintro (rfl | rfl)
      · refine ⟨⟨-2, (PlanarCurves.mem_realSegment_iff (by norm_num) _).2
          ⟨by simp, by simp, by simp⟩, ?_⟩, by simp [crossMarks]⟩
        simp [dip, Complex.ext_iff]
      · refine ⟨⟨0, (PlanarCurves.mem_realSegment_iff (by norm_num) _).2
          ⟨by simp, by simp, by simp⟩, ?_⟩, by simp [crossMarks]⟩
        simp [dip, Complex.ext_iff]
  have hne : segmentArc ≠ dipArc := fun e => by
    have h : (0 : ℂ) ∈ segmentArc.ends := by rw [e, hends]; simp
    rw [ends_segmentArc] at h
    simp [Complex.ext_iff] at h
    norm_num at h
  have hcomp : segmentArc.Compatible dipArc := by
    refine Or.inr ⟨_, _, ⟨isSimpleArcCurve_segment, rfl⟩, ⟨isSimpleArcCurve_dip, rfl⟩, ?_⟩
    rintro _ ⟨hz, w, hw, rfl⟩
    obtain ⟨h0, h1, -⟩ := (PlanarCurves.mem_realSegment_iff (by norm_num) w).1 hw
    obtain ⟨g0, -, g2⟩ := (PlanarCurves.mem_realSegment_iff (by norm_num) (dip w)).1 hz
    simp [dip, h0] at g0 g2
    rcases g0 with g0 | g0
    · norm_num [g0] at g2
    · simp [crossMarks, dip, Complex.ext_iff, h0]
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, Or.inr g0⟩))
  obtain ⟨T, hT, hT1⟩ := exists_isIdealTriangulation_superset (T := {segmentArc, dipArc})
    (pairwise_pair.2 fun _ => ⟨hcomp, hsymm hcomp⟩)
  obtain ⟨T', hT', hT1'⟩ :=
    exists_isIdealTriangulation_superset (T := {loopArc}) (pairwise_singleton _ _)
  have hout : ∀ a, ¬ loopArc.Compatible a → a ∉ T' := fun a ha h => ha (by
    by_cases e : loopArc = a
    · exact Or.inl e
    · exact hT1'.1 (hT' rfl) h e)
  have ha := hout _ PlanarCrossing.not_compatible
  have hb := hout _ (not_compatible_of_ends (by simp [crossMarks]) (by simp) hends)
  refine ⟨⟨T, hT1⟩, ⟨T', hT1'⟩, fun e => ha ?_, fun hadj => hne ?_⟩
  · have he : T = T' := congrArg Subtype.val e
    exact he ▸ hT (Or.inl rfl)
  obtain ⟨x, hx⟩ := ncard_eq_one.1 hadj.1
  have hx' : T \ T' = {x} := hx
  exact (mem_singleton_iff.1 (hx' ▸ mem_sdiff_of_mem (hT (Or.inl rfl)) ha)).trans
    (mem_singleton_iff.1 (hx' ▸ mem_sdiff_of_mem (hT (Or.inr rfl)) hb)).symm

end PlanarExample

namespace DigonTest

open Manifold DigonModel
open SquareModel (Disc west ext_coords mem_boundary_iff)

open Classical in
/-- In the once-punctured digon the plain and the notched spoke span a maximal face of the tagged
arc complex. -/
theorem maximal_face_pair :
    {pair 0, pair 1} ∈ taggedArcComplex (𝓡∂ 2) marked ∧
      ∀ s ∈ taggedArcComplex (𝓡∂ 2) marked, pair 0 ∈ s → pair 1 ∈ s → s = {pair 0, pair 1} := by
  have h01 : pair 0 ∈ range pair ∧ pair 1 ∈ range pair := ⟨mem_range_self 0, mem_range_self 1⟩
  refine ⟨⟨⟨pair 0, by simp⟩, isTaggedTriangulation_pair.1.mono fun x hx => ?_⟩,
    fun s hs h0 h1 => Finset.ext fun α => ⟨fun hα => ?_, fun hα => ?_⟩⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    exacts [h01.1, h01.2]
  · obtain ⟨i, rfl⟩ := isTaggedTriangulation_pair.2 α (by
      rintro _ ⟨i, rfl⟩
      by_cases e : α = pair i
      · exact e ▸ α.compatible_refl
      · fin_cases i
        · exact hs.2 hα h0 e
        · exact hs.2 hα h1 e)
    fin_cases i <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    exacts [h0, h1]

/-- The ends of the loop and the punctures of the digon. -/
theorem centre_facts : centre ∉ (arcs 1).ends ∧
    ∀ x, IsPuncture (𝓡∂ 2) marked x → x = centre := by
  refine ⟨fun h => ?_, fun x hx => ?_⟩
  · have h' : centre ∈ range loopPath := h.1
    rw [mem_range_loopPath] at h'
    norm_num [centre] at h'
  · rcases mem_marked_iff'.1 hx.1 with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact SquareModel.ext_coords (by simp [centre, e0]) (by simp [centre, e1])
    all_goals
      exact absurd ((mem_boundary_iff x).2 (by rw [e0, e1]; norm_num))
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx.2)

/-- In the once-punctured digon every ideal triangulation has two arcs; an arc that misses the
puncture and is compatible with the spoke is one of the spoke and the loop; and the loop has one
flip. -/
theorem digon_triangulations :
    (∀ X : Set (Arc (𝓡∂ 2) marked), IsIdealTriangulation X → X.ncard = 2) ∧
      (∀ c : Arc (𝓡∂ 2) marked, centre ∈ c.ends → ¬ c.CutsOutOncePuncturedMonogon) ∧
      (∀ b : Arc (𝓡∂ 2) marked, b.Compatible (arcs 0) → centre ∉ b.ends → b ∈ range arcs) ∧
      (∀ b : Arc (𝓡∂ 2) marked, b ≠ arcs 0 → b.Compatible (arcs 1) →
        b.Compatible (arcs 0) ∧ centre ∉ b.ends) ∧
        ∃ a, a ≠ arcs 1 ∧ IsIdealTriangulation {arcs 0, a} ∧
          ∀ b, b ≠ arcs 1 → IsIdealTriangulation {arcs 0, b} → b = a := by
  classical
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, -, hinj, hA⟩ := realisation.exists_isPositiveLift
  have := T.isFareyAction
  have hι : T.HasEnoughEdges := fun _ _ _ _ => by
    simp [Nat.card_eq_fintype_card, realisation]
  have htri (X : Set (Arc (𝓡∂ 2) marked)) :
      (T.arcSystem hι).IsTriangulation (arcOrbit T '' X) ↔ IsIdealTriangulation X :=
    (isIdealTriangulation_iff_image_arcOrbit T X).symm
  have hcard : ∀ X : Set (Arc (𝓡∂ 2) marked), IsIdealTriangulation X →
      X.ncard = Nat.card {j // T.IsInnerEdge j} := fun X hX => by
    obtain ⟨lab, hl, he⟩ := T.exists_labelling_arcs hι ((htri X).2 hX)
    rw [← ncard_image_of_injective X (arcOrbit_injective T), ← he,
      ncard_range_of_injective hl]
  have hpair : range arcs = {arcs 0, arcs 1} := by
    ext; simp [Fin.exists_fin_two, eq_comm]
  obtain ⟨q, hq, hl⟩ := isLoopAround_of_isEnclosingLoop T isEnclosingLoop_loop
  refine ⟨fun X hX => ?_, fun c hc hm => ?_, fun b hb hbc => hA.2 b ?_, fun b hb0 hb => ?_, ?_⟩
  · rw [hcard X hX, ← hcard _ hA, ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · obtain ⟨o, r, h⟩ := (cutsOutOncePuncturedMonogon_iff T).1 hm
    obtain ⟨hr, r', hne, -, he⟩ := (T.arcSystem hι).ends_of_isLoop h
    have e1 := centre_facts.2 _ ((isPuncture_markedPoint_iff T r).2 hr)
    rw [ends_eq_image_markedPoint T, show (arcOrbit T c).ends = {r'} from he, image_singleton,
      mem_singleton_iff] at hc
    exact hne (markedPoint_injective T (hc.symm.trans e1.symm))
  · rw [hpair]
    rintro _ (rfl | rfl)
    · exact hb
    · by_cases e : b = arcs 0
      · exact e ▸ ((compatible_arcOrbit_iff T _ _).1
          ((T.arcSystem hι).compatible_of_isLoop hl).symm)
      refine (compatible_arcOrbit_iff T _ _).1 (((T.arcSystem hι).compatible_loop_iff hl
        fun h => e (arcOrbit_injective T h)).2 ⟨(compatible_arcOrbit_iff T _ _).2 hb, fun h =>
          hbc ?_⟩)
      rw [ends_eq_image_markedPoint T, ← hq]
      exact mem_image_of_mem _ h
  · obtain ⟨h0, hqb⟩ := ((T.arcSystem hι).compatible_loop_iff hl
      fun h => hb0 (arcOrbit_injective T h)).1 ((compatible_arcOrbit_iff T _ _).2 hb)
    refine ⟨(compatible_arcOrbit_iff T _ _).1 h0, fun h => hqb ?_⟩
    rw [ends_eq_image_markedPoint T, ← hq, (markedPoint_injective T).mem_set_image] at h
    exact h
  obtain ⟨x, ⟨hxne, hx⟩, huniq⟩ := (T.hasFlips_arcSystem hι).existsUnique_flip ((htri _).2 hA)
    (arcOrbit T (arcs 1)) (mem_image_of_mem _ (mem_range_self 1))
    fun _ _ _ h => (T.arcSystem hι).not_isLoop_of_isLoop h _ _ hl
  have hdiff : arcOrbit T '' range arcs \ {arcOrbit T (arcs 1)} = {arcOrbit T (arcs 0)} := by
    rw [hpair, image_pair, pair_comm, insert_sdiff_self_of_notMem
      (fun h => zero_ne_one (hinj (arcOrbit_injective T h.symm)) : arcOrbit T (arcs 1) ∉
        ({arcOrbit T (arcs 0)} : Set _))]
  obtain ⟨a, rfl⟩ := arcOrbit_surjective T x
  rw [hdiff, pair_comm, ← image_pair, htri] at hx
  refine ⟨a, fun e => hxne (congrArg _ e), hx, fun b hb hX => arcOrbit_injective T
    (huniq _ ⟨fun e => hb (arcOrbit_injective T e), ?_⟩)⟩
  rwa [hdiff, pair_comm, ← image_pair, htri]

/-- An arc of the digon through the puncture other than the spoke, compatible with it, forms with
it the only other triangulation through the spoke. -/
theorem exists_diagonal :
    ∃ a : Arc (𝓡∂ 2) marked, a ≠ arcs 0 ∧ centre ∈ a.ends ∧ ¬ a.CutsOutOncePuncturedMonogon ∧
      IsIdealTriangulation {arcs 0, a} ∧
        ∀ b : Arc (𝓡∂ 2) marked, b.Compatible (arcs 0) → b ≠ arcs 0 → centre ∈ b.ends → b = a := by
  obtain ⟨hcard, hmon, hmiss, -, a, hne, ha, huniq⟩ := digon_triangulations
  have ha0 : a ≠ arcs 0 := fun e => by
    have := hcard _ ha
    simp [e] at this
  have hc : centre ∈ a.ends := by
    by_contra h
    obtain ⟨i, hi⟩ := hmiss a (ha.1 (Or.inr rfl) (Or.inl rfl) ha0) h
    fin_cases i
    exacts [ha0 hi.symm, hne hi.symm]
  refine ⟨a, ha0, hc, hmon a hc, ha, fun b hb hb0 hbc => ?_⟩
  have hsymm : (arcs 0).Compatible b := by
    rcases hb with h | ⟨C, C', h1, h2, h3⟩
    exacts [Or.inl h.symm, Or.inr ⟨C', C, h2, h1, inter_comm C C' ▸ h3⟩]
  obtain ⟨U, hsub, hU⟩ := exists_isIdealTriangulation_superset (T := {arcs 0, b})
    (pairwise_pair.2 fun _ => ⟨hsymm, hb⟩)
  have hfin : U.Finite := finite_of_ncard_ne_zero (by rw [hcard U hU]; decide)
  have e : ({arcs 0, b} : Set _) = U := eq_of_subset_of_ncard_le hsub
    (by rw [hcard U hU, ncard_pair hb0.symm]) hfin
  exact huniq b (fun e' => centre_facts.1 (e' ▸ hbc)) (e ▸ hU)

/-- In the ideal flip graph of the once-punctured digon the spoke of the self-folded triangle has
no flip: its triangulation has one neighbour, in which the loop is exchanged for an arc to the
puncture. -/
theorem flipGraph_selfFolded :
    ∃ a : Arc (𝓡∂ 2) marked, a ≠ arcs 0 ∧ centre ∈ a.ends ∧
      ∃ T U : {T : Set (Arc (𝓡∂ 2) marked) // IsIdealTriangulation T},
        T.1 = {arcs 0, arcs 1} ∧ U.1 = {arcs 0, a} ∧
          ∀ V, (flipGraph (𝓡∂ 2) marked).Adj T V ↔ V = U := by
  obtain ⟨hcard, -, hmiss, hloop, -⟩ := digon_triangulations
  obtain ⟨a, ha0, hc, -, ha, huniq⟩ := exists_diagonal
  have hA : IsIdealTriangulation ({arcs 0, arcs 1} : Set _) := by
    rw [show ({arcs 0, arcs 1} : Set _) = range arcs by ext; simp [Fin.exists_fin_two, eq_comm]]
    exact realisation.isIdealTriangulation.2
  have h01 : arcs 0 ≠ arcs 1 := fun e => zero_ne_one (realisation.isIdealTriangulation.1 e)
  have ha1 : a ≠ arcs 1 := fun e => centre_facts.1 (e ▸ hc)
  refine ⟨a, ha0, hc, ⟨_, hA⟩, ⟨_, ha⟩, rfl, rfl, fun V => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨ρ, x, y, hx, hy, hxy, e1, e2⟩ := (flipGraph_adj_iff _ _ _ _).1 h
    change ({arcs 0, arcs 1} : Set _) = _ at e1
    have hρ : ρ = {arcs 0, arcs 1} \ {x} := by rw [e1, insert_sdiff_self_of_notMem hx]
    have hyV : y ∈ V.1 := e2 ▸ mem_insert _ _
    rcases (e1 ▸ mem_insert x ρ : x ∈ ({arcs 0, arcs 1} : Set _)) with rfl | rfl
    · -- the kept arc is the loop
      rw [insert_sdiff_self_of_notMem (by simpa using h01)] at hρ
      subst hρ
      have hy1 : y ≠ arcs 1 := by simpa using hy
      have hy0 : y ≠ arcs 0 := hxy.symm
      have hl : y.Compatible (arcs 1) := V.2.1 hyV (e2 ▸ Or.inr rfl) hy1
      obtain ⟨i, hi⟩ := hmiss y (hloop y hy0 hl).1 (hloop y hy0 hl).2
      fin_cases i
      exacts [absurd hi.symm hy0, absurd hi.symm hy1]
    · rw [pair_comm, insert_sdiff_self_of_notMem (by simpa using h01.symm)] at hρ
      subst hρ
      have hy0 : y ≠ arcs 0 := by simpa using hy
      have hcomp : y.Compatible (arcs 0) := V.2.1 hyV (e2 ▸ Or.inr rfl) hy0
      have hyc : centre ∈ y.ends := by
        by_contra hn
        obtain ⟨i, hi⟩ := hmiss y hcomp hn
        fin_cases i
        exacts [hy0 hi.symm, hxy hi]
      rw [huniq y hcomp hy0 hyc] at e2
      exact Subtype.ext (e2.trans (pair_comm _ _))
  · subst h
    exact (flipGraph_adj_iff _ _ _ _).2 ⟨{arcs 0}, arcs 1, a, by simpa using h01.symm,
      by simpa using ha0, ha1.symm, pair_comm _ _, pair_comm _ _⟩

/-- In the once-punctured digon the tagged triangulation of the plain and the notched spoke has
two flips: one puts a plain arc to the puncture for the notched spoke, the other a notched one for
the plain spoke. The two results are not adjacent. -/
theorem taggedFlipGraph_changes_tag :
    ∃ p n γ γ' : TaggedArc (𝓡∂ 2) marked,
      p.arc = n.arc ∧ γ.arc = γ'.arc ∧ γ.arc ≠ p.arc ∧ centre ∈ γ.arc.ends ∧
      p.notched = ∅ ∧ γ.notched = ∅ ∧ n.notched = {centre} ∧ γ'.notched = {centre} ∧
      ∃ T U U' : {T : Set (TaggedArc (𝓡∂ 2) marked) // IsTaggedTriangulation T},
        T.1 = {p, n} ∧ U.1 = {p, γ} ∧ U'.1 = {n, γ'} ∧
          (∀ V, (taggedFlipGraph (𝓡∂ 2) marked).Adj T V ↔ V = U ∨ V = U') ∧
          U ≠ U' ∧ ¬ (taggedFlipGraph (𝓡∂ 2) marked).Adj U U' := by
  obtain ⟨a, ha0, hc, hmon, ha, huniq⟩ := exists_diagonal
  have hsub : ∀ α : TaggedArc (𝓡∂ 2) marked, α.notched = ∅ ∨ α.notched = {centre} := fun α =>
    subset_singleton_iff_eq.1 fun x hx => centre_facts.2 x (α.notched_subset hx).2
  have hmemc : centre ∈ (arcs 0).ends := by simp [ends_spoke]
  have hne : ∀ (α β : TaggedArc (𝓡∂ 2) marked), α.arc ≠ β.arc → α ≠ β :=
    fun _ _ h e => h (congrArg _ e)
  let γ : Fin 2 → TaggedArc (𝓡∂ 2) marked :=
    ![⟨a, ∅, empty_subset _, hmon⟩,
      ⟨a, {centre}, singleton_subset_iff.2 ⟨hc, isPuncture_centre⟩, hmon⟩]
  have hp : ∀ i, (pair i).arc = arcs 0 := fun i => by fin_cases i <;> rfl
  have hγ : ∀ i, (γ i).arc = a := fun i => by fin_cases i <;> rfl
  have hn : ∀ i, (γ i).notched = (pair i).notched := fun i => by fin_cases i <;> rfl
  have hcomp : ∀ i, (pair i).Compatible (γ i) := fun i =>
    ⟨by rw [hp, hγ]; exact ha.1 (Or.inl rfl) (Or.inr rfl) ha0.symm,
      fun _ x _ _ => by rw [hn], fun e => absurd (by rw [hp, hγ] at e; exact e.symm) ha0⟩
  have htri : ∀ i, IsTaggedTriangulation {pair i, γ i} := fun i => by
    refine ⟨pairwise_pair.2 fun _ => ⟨hcomp i, (hcomp i).symm⟩, fun α hα => ?_⟩
    have h1 := hα _ (Or.inl rfl)
    have h2 := hα _ (Or.inr rfl)
    have hin : α.arc ∈ ({arcs 0, a} : Set _) := ha.2 _ (by
      rintro _ (rfl | rfl)
      exacts [hp i ▸ h1.1, hγ i ▸ h2.1])
    have key : ∀ β δ : TaggedArc (𝓡∂ 2) marked, α.arc = β.arc → α.arc ≠ δ.arc →
        centre ∈ α.arc.ends → centre ∈ δ.arc.ends → α.Compatible δ →
        (centre ∈ β.notched ↔ centre ∈ δ.notched) → α = β := by
      intro β δ e hne' hcα hcδ hαδ hiff
      refine TaggedArc.ext e ?_
      rcases hsub α with hα' | hα' <;> rcases hsub β with hβ' | hβ' <;>
        have := hαδ.2.1 hne' centre hcα hcδ <;>
        simp_all
    rcases hin with e | e
    · exact Or.inl (key _ (γ i) (e.trans (hp i).symm) (by rw [e, hγ]; exact ha0.symm)
        (e ▸ hmemc) (hγ i ▸ hc) h2 (by rw [hn]))
    · exact Or.inr (key _ (pair i) (e.trans (hγ i).symm)
        (by rw [show α.arc = a from e, hp]; exact ha0)
        ((show α.arc = a from e) ▸ hc) (hp i ▸ hmemc) h1 (by rw [hn]))
  have hT : IsTaggedTriangulation {pair 0, pair 1} := by
    rw [show ({pair 0, pair 1} : Set _) = range pair by ext; simp [Fin.exists_fin_two, eq_comm]]
    exact isTaggedTriangulation_pair
  have hp01 : pair 0 ≠ pair 1 := fun e => by
    simpa [pair] using (congrArg TaggedArc.notched e).symm
  have hpγ : ∀ i j, pair i ≠ γ j := fun i j => hne _ _ (by rw [hp, hγ]; exact ha0.symm)
  -- the tagged arc that replaces a version of the spoke
  have hflip : ∀ i j : Fin 2, i ≠ j → ∀ (V : Set (TaggedArc (𝓡∂ 2) marked)) (y), y ≠ pair j →
      y ≠ pair i → IsTaggedTriangulation V → V = insert y {pair i} → V = {pair i, γ i} := by
    intro i j hij V y hyj hyi hV hVe
    have hyV : y ∈ V := hVe ▸ mem_insert _ _
    have hyc := hV.1 hyV (hVe ▸ Or.inr rfl) hyi
    have hy0 : y.arc ≠ arcs 0 := fun e => by
      have : y = pair 0 ∨ y = pair 1 :=
        (hsub y).imp (fun h => TaggedArc.ext e h) fun h => TaggedArc.ext e h
      fin_cases i <;> fin_cases j <;> first | exact hij rfl | simp_all
    have hyce : centre ∈ y.arc.ends := by
      by_contra hn'
      have hx : ∀ k, y.Compatible (pair k) := fun k =>
        ⟨by rw [hp]; exact hp i ▸ hyc.1, fun _ x hx hx' => by
          refine iff_of_false (fun h => hn' (centre_facts.2 x (y.notched_subset h).2 ▸ hx))
            fun h => hn' ?_
          exact centre_facts.2 x ((pair k).notched_subset h).2 ▸ hx,
        fun e => absurd (e.trans (hp k)) hy0⟩
      rcases hT.2 y (by rintro _ (rfl | rfl) <;> exact hx _) with e | e <;>
        exact hy0 (e ▸ hp _)
    have e1 : y.arc = a := huniq _ (hp i ▸ hyc.1) hy0 hyce
    have e2 : y = γ i := TaggedArc.ext (e1.trans (hγ i).symm) (by
      have h := hyc.2.1 (by rw [hp]; exact hy0) centre hyce (hp i ▸ hmemc)
      rcases hsub y with h' | h' <;> rcases hsub (γ i) with h'' | h'' <;>
        rw [← hn] at h <;> simp_all)
    rw [hVe, e2, pair_comm]
  refine ⟨pair 0, pair 1, γ 0, γ 1, rfl, rfl, ?_, hc, rfl, rfl, rfl, rfl, ⟨_, hT⟩, ⟨_, htri 0⟩,
    ⟨_, htri 1⟩, rfl, rfl, rfl, fun V => ⟨fun h => ?_, ?_⟩, fun e => ?_, fun h => ?_⟩
  · exact ha0
  · obtain ⟨ρ, x, y, hx, hy, hxy, e1, e2⟩ := (taggedFlipGraph_adj_iff _ _ _ _).1 h
    change ({pair 0, pair 1} : Set _) = _ at e1
    have hρ : ρ = {pair 0, pair 1} \ {x} := by rw [e1, insert_sdiff_self_of_notMem hx]
    rcases (e1 ▸ mem_insert x ρ : x ∈ ({pair 0, pair 1} : Set _)) with rfl | rfl
    · rw [insert_sdiff_self_of_notMem (by simpa using hp01)] at hρ
      subst hρ
      exact Or.inr (Subtype.ext (hflip 1 0 (by decide) _ y hxy.symm (by simpa using hy) V.2 e2))
    · rw [pair_comm, insert_sdiff_self_of_notMem (by simpa using hp01.symm)] at hρ
      subst hρ
      exact Or.inl (Subtype.ext (hflip 0 1 (by decide) _ y hxy.symm (by simpa using hy) V.2 e2))
  · rintro (rfl | rfl)
    · exact (taggedFlipGraph_adj_iff _ _ _ _).2 ⟨{pair 0}, pair 1, γ 0, by simpa using hp01.symm,
        by simpa using (hpγ 0 0).symm, hpγ 1 0, pair_comm _ _, pair_comm _ _⟩
    · exact (taggedFlipGraph_adj_iff _ _ _ _).2 ⟨{pair 1}, pair 0, γ 1, by simpa using hp01,
        by simpa using (hpγ 1 1).symm, hpγ 0 1, rfl, pair_comm _ _⟩
  · have h0 : pair 0 ∈ ({pair 1, γ 1} : Set _) := Subtype.mk.inj e ▸ Or.inl rfl
    exact h0.elim hp01 (hpγ 0 1)
  · have hn0 : γ 0 ≠ γ 1 := fun e => by
      simpa [γ] using (congrArg TaggedArc.notched e).symm
    have h1 : ({pair 0, γ 0} : Set _) \ {pair 1, γ 1} = {pair 0, γ 0} :=
      sdiff_eq_left.2 (by simp [disjoint_left, hp01, hn0, hpγ, (hpγ _ _).symm])
    have := h.1
    rw [h1, ncard_pair (hpγ 0 0)] at this
    omega

/-- The tagged flip graph of the once-punctured digon is a cycle of length four. With `p`, `n` the
plain and notched versions of one arc to the puncture and `γ`, `γ'` those of the other, its
vertices are the four triangulations `{p, n}`, `{p, γ}`, `{γ, γ'}`, `{n, γ'}`, no others, and two
are joined exactly when they follow each other in this cycle. -/
theorem taggedFlipGraph_digon_cycle :
    ∃ (p n γ γ' : TaggedArc (𝓡∂ 2) marked)
      (V : Fin 4 → {T : Set (TaggedArc (𝓡∂ 2) marked) // IsTaggedTriangulation T}),
      p.arc = n.arc ∧ γ.arc = γ'.arc ∧ γ.arc ≠ p.arc ∧
      p.notched = ∅ ∧ γ.notched = ∅ ∧ n.notched = {centre} ∧ γ'.notched = {centre} ∧
      Function.Bijective V ∧ (V 0).1 = {p, n} ∧ (V 1).1 = {p, γ} ∧ (V 2).1 = {γ, γ'} ∧
      (V 3).1 = {n, γ'} ∧
      ∀ i j, (taggedFlipGraph (𝓡∂ 2) marked).Adj (V i) (V j) ↔ j = i + 1 ∨ i = j + 1 :=
  exists_taggedFlipGraph_cycle

/-- On some surface with marked points a tagged flip puts a plain arc for a notched
one, and two tagged triangulations of two arcs each are not adjacent. -/
theorem exists_taggedFlip_of_tags :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (M : Finset S) (c : S) (p n γ : TaggedArc (𝓡∂ 2) M),
      p.arc = n.arc ∧ γ.arc ≠ p.arc ∧ p.notched = ∅ ∧ γ.notched = ∅ ∧ n.notched = {c} ∧
      ∃ T U U' : {T : Set (TaggedArc (𝓡∂ 2) M) // IsTaggedTriangulation T},
        T.1 = {p, n} ∧ U.1 = {p, γ} ∧ (taggedFlipGraph (𝓡∂ 2) M).Adj T U ∧
          U ≠ U' ∧ ¬ (taggedFlipGraph (𝓡∂ 2) M).Adj U U' := by
  obtain ⟨p, n, γ, _, h1, -, h3, -, h5, h6, h7, -, T, U, U', eT, eU, -, hadj, hne, hn⟩ :=
    taggedFlipGraph_changes_tag
  exact ⟨Disc, inferInstance, inferInstance, marked, centre, p, n, γ, h1, h3, h5, h6, h7, T, U, U',
    eT, eU, (hadj U).2 (Or.inl rfl), hne, hn⟩

end DigonTest

namespace SquareExample

open Manifold SquareModel ArcSanity

/-- The flip graph of the square: two ideal triangulations, the two diameters, joined by a
flip. -/
theorem flipGraph_square :
    (∃ T T' : {T : Set (Arc (𝓡∂ 2) marked) // IsIdealTriangulation T},
      T.1 = {diameterArc 0} ∧ T'.1 = {diameterArc 1} ∧ (flipGraph (𝓡∂ 2) marked).Adj T T') ∧
    ∀ T T', (flipGraph (𝓡∂ 2) marked).Adj T T' ↔ T ≠ T' := by
  have h01 : diameterArc 0 ≠ diameterArc 1 := diameterArc_ne
  refine ⟨⟨⟨_, isIdealTriangulation_diagonal 0⟩, ⟨_, isIdealTriangulation_diagonal 1⟩, rfl, rfl,
    (flipGraph_adj_iff _ _ _ _).2 ⟨∅, _, _, notMem_empty _, notMem_empty _, h01, by simp,
      by simp⟩⟩, fun T T' => ⟨fun h => h.ne, fun hne => ?_⟩⟩
  rw [flipGraph_adj_iff]
  rcases (isIdealTriangulation_iff T.1).1 T.2 with e | e <;>
    rcases (isIdealTriangulation_iff T'.1).1 T'.2 with e' | e'
  · exact absurd (Subtype.ext (e.trans e'.symm)) hne
  · exact ⟨∅, _, _, notMem_empty _, notMem_empty _, h01, by simp [e], by simp [e']⟩
  · exact ⟨∅, _, _, notMem_empty _, notMem_empty _, h01.symm, by simp [e], by simp [e']⟩
  · exact absurd (Subtype.ext (e.trans e'.symm)) hne

/-- On some surface with marked points a flip exchanges the whole of a triangulation. -/
theorem exists_flip_disjoint :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (M : Finset S) (T T' : {T : Set (Arc (𝓡∂ 2) M) // IsIdealTriangulation T}),
      Disjoint T.1 T'.1 ∧ (flipGraph (𝓡∂ 2) M).Adj T T' := by
  obtain ⟨⟨T, T', e, e', h⟩, -⟩ := flipGraph_square
  exact ⟨SquareModel.Disc, inferInstance, inferInstance, marked, T, T',
    by simp [e, e', diameterArc_ne], h⟩

/-- Without punctures a tagged flip is a flip: in the square the two plain diameters are joined. -/
theorem taggedFlipGraph_square :
    ∃ U U' : {T : Set (TaggedArc (𝓡∂ 2) marked) // IsTaggedTriangulation T},
      U.1 = {taggedDiameter 0} ∧ U'.1 = {taggedDiameter 1} ∧
        (taggedFlipGraph (𝓡∂ 2) marked).Adj U U' := by
  have htri : ∀ k : Fin 2, IsTaggedTriangulation {taggedDiameter k} := fun k =>
    (isTaggedTriangulation_iff _).2 (by fin_cases k; exacts [Or.inl rfl, Or.inr rfl])
  refine ⟨⟨_, htri 0⟩, ⟨_, htri 1⟩, rfl, rfl, (taggedFlipGraph_adj_iff _ _ _ _).2
    ⟨∅, taggedDiameter 0, taggedDiameter 1, notMem_empty _, notMem_empty _, fun e => ?_, by simp,
      by simp⟩⟩
  exact diameterArc_ne (congrArg TaggedArc.arc e)

/-- The tagged arc complex of the square is its arc complex: two vertices and no edge. -/
theorem taggedArcComplex_square (s : Finset (TaggedArc (𝓡∂ 2) marked)) :
    open Classical in (s ∈ taggedArcComplex (𝓡∂ 2) marked ↔
        s.image TaggedArc.arc ∈ arcComplex (𝓡∂ 2) marked) ∧
      (s ∈ taggedArcComplex (𝓡∂ 2) marked ↔ s = {taggedDiameter 0} ∨ s = {taggedDiameter 1}) := by
  classical
  refine ⟨and_congr (Finset.image_nonempty).symm ?_, fun hs => ?_, ?_⟩
  · rw [Finset.coe_image, arc_bijective.1.injOn.pairwise_image]
    exact forall₅_congr fun α _ β _ _ => compatible_iff α β
  · have hne : ¬ (taggedDiameter 0 ∈ s ∧ taggedDiameter 1 ∈ s) := fun h =>
      tagged_arcs.2.2 (hs.2 h.1 h.2 tagged_arcs.2.1)
    obtain ⟨α, hα⟩ := hs.1
    rcases tagged_arcs.1 α with rfl | rfl
    · exact Or.inl (Finset.eq_singleton_iff_unique_mem.2 ⟨hα, fun β hβ =>
        (tagged_arcs.1 β).resolve_right fun e => hne ⟨hα, e ▸ hβ⟩⟩)
    · exact Or.inr (Finset.eq_singleton_iff_unique_mem.2 ⟨hα, fun β hβ =>
        (tagged_arcs.1 β).resolve_left fun e => hne ⟨e ▸ hβ, hα⟩⟩)
  · rintro (rfl | rfl) <;> exact (taggedArcComplex (𝓡∂ 2) marked).singleton_mem _

open Classical in
/-- The two tagged diameters span no edge. -/
theorem nonFace_square :
    {taggedDiameter 0, taggedDiameter 1} ∉ taggedArcComplex (𝓡∂ 2) marked := fun h =>
  tagged_arcs.2.2 ((pair_mem_taggedArcComplex_iff _ _ _ _).1 h)

/-- In the square different tagged triangulations are joined by a flip, as the ideal ones are. -/
theorem taggedFlipGraph_square_iff
    (U U' : {T : Set (TaggedArc (𝓡∂ 2) marked) // IsTaggedTriangulation T}) :
    ((taggedFlipGraph (𝓡∂ 2) marked).Adj U U' ↔
      (flipGraph (𝓡∂ 2) marked).Adj ⟨_, (isTaggedTriangulation_iff_image _).1 U.2⟩
        ⟨_, (isTaggedTriangulation_iff_image _).1 U'.2⟩) ∧
    ((taggedFlipGraph (𝓡∂ 2) marked).Adj U U' ↔ U ≠ U') := by
  have h1 : (taggedFlipGraph (𝓡∂ 2) marked).Adj U U' ↔ U ≠ U' := by
    refine ⟨fun h => h.ne, fun hne => ?_⟩
    rw [taggedFlipGraph_adj_iff]
    rcases (isTaggedTriangulation_iff U.1).1 U.2 with e | e <;>
      rcases (isTaggedTriangulation_iff U'.1).1 U'.2 with e' | e'
    · exact absurd (Subtype.ext (e.trans e'.symm)) hne
    · exact ⟨∅, _, _, notMem_empty _, notMem_empty _, tagged_arcs.2.1, by simp [e], by simp [e']⟩
    · exact ⟨∅, _, _, notMem_empty _, notMem_empty _, tagged_arcs.2.1.symm, by simp [e],
        by simp [e']⟩
    · exact absurd (Subtype.ext (e.trans e'.symm)) hne
  refine ⟨?_, h1⟩
  rw [h1, flipGraph_square.2]
  simp only [ne_eq, Subtype.ext_iff, (image_injective.2 arc_bijective.1).eq_iff]

end SquareExample

end

end MarkedSurface
