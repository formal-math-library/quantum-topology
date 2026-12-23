/-
The common edge of the two faces of a lune H-move and the link.
-/
import Canon.Lemmas.SpineCalculus.Moves.LinkedTriangulation
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Edges
import Canon.SpineCalculus.HMoves

/-!
# The split edge of a lune H-move

The two faces of a lune H-move have one edge in common and it becomes two edges. It is in the
link before the move exactly when one of the two is in the link after it, and then the other is
not: otherwise the two would be all of the new link at an end, and the common edge alone all of
the old one, where two edges of the link must meet.

## Main results

* `SpineCalculus.cornerPoint_keep_eq`: kept corners at one point before
  a 0–2 move are at one point after it.
* `SpineCalculus.LuneHMove.splitEdge_mem_iff`: the common edge is in the link exactly when just
  one of the two edges made from it is.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A corner lies on an edge exactly when it is one of the two corners of a representative. -/
theorem cornerPoint_mem_edgeSet_edge_iff (hT : T.IsQuasiRegular) (t u : T.Tet) (a : Fin 4)
    (s : TetEdge) :
    cornerPoint hT t a ∈ T.edgeSet (T.edge u s) ↔
      ∃ b ∈ s.1, cornerPoint hT t a = cornerPoint hT u b := by
  obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.1 s.2
  obtain rfl : s = ⟨{i, j}, Finset.card_pair hij⟩ := Subtype.ext hs
  rw [cornerPoint_mem_edgeSet_iff, ← edgeOf_eq hij, edgeEnds_edgeOf hT hij, Sym2.mem_iff]
  simp

section ZeroTwo

variable {M' : Type*} [TopologicalSpace M'] {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- A corner of a cut face and the same corner on the other side are one point after the move:
the two new tetrahedra carry the one to the other. -/
theorem cornerPoint_keep_cutSide (hT' : T'.IsQuasiRegular) (p i : Fin 2) {v : Fin 4}
    (hv : v ≠ cavityApex i) :
    cornerPoint hT' (m.keep (m.cutSide p i).1).1 (m.cutMap p i v) =
      cornerPoint hT' (m.pillow p) (m.label p v) := by
  obtain ⟨hn, hg⟩ := m.glue_pillow_outer p i
  have := cornerPoint_neighbourSide hT' (t := m.pillow p) ((m.label p).injective.ne hv)
  rw [hn, hg, Perm.mul_apply, Perm.inv_def, symm_apply_apply] at this
  exact this

/-- A named corner of the cavity is one point in both new tetrahedra. -/
theorem cornerPoint_pillow_succ (hT' : T'.IsQuasiRegular) (p : Fin 2) (v : Fin 4) :
    cornerPoint hT' (m.pillow (p + 1)) (m.label (p + 1) v) =
      cornerPoint hT' (m.pillow p) (m.label p v) := by
  obtain ⟨o, ho, hv⟩ : ∃ o, (o = 0 ∨ o = 1) ∧ v ≠ o := by
    have key : ∀ v : Fin 4, ∃ o, (o = 0 ∨ o = 1) ∧ v ≠ o := by decide
    exact key v
  obtain ⟨hn, hg⟩ := m.glue_pillow_inner p o ho
  have := cornerPoint_neighbourSide hT' (t := m.pillow p) ((m.label p).injective.ne hv)
  rw [hn, hg, Perm.mul_apply, Perm.inv_def, symm_apply_apply] at this
  exact this

/-- Kept corners glued before the move are one point after it. -/
theorem cornerPoint_keep_neighbourSide (hT' : T'.IsQuasiRegular) (t : T.Tet) {a b : Fin 4}
    (h : b ≠ a) :
    cornerPoint hT' (m.keep (T.neighbourSide t a).1).1 (T.gluingPerm t a b) =
      cornerPoint hT' (m.keep t).1 b := by
  rcases m.cut_or_glue_keep t a with ⟨p, i, hpi⟩ | ⟨hn, hg⟩
  · obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
    obtain rfl : a = (m.cutSide p i).2 := congrArg Prod.snd hpi
    obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective b
    have hv : v ≠ cavityApex i := fun e => h (by rw [e, m.cutMap_apex])
    rw [m.neighbourSide_cutSide, ← Perm.mul_apply, m.gluingPerm_cutSide,
      cornerPoint_keep_cutSide m hT' _ i hv, cornerPoint_keep_cutSide m hT' _ i hv,
      cornerPoint_pillow_succ m]
  · rw [← cornerPoint_neighbourSide hT' (t := (m.keep t).1) h, hn, hg]

/-- Kept corners at one point before the move are at one point after it. -/
theorem cornerPoint_keep_eq (hT : T.IsQuasiRegular) (hT' : T'.IsQuasiRegular) {t u : T.Tet}
    {a b : Fin 4} (h : cornerPoint hT t a = cornerPoint hT u b) :
    cornerPoint hT' (m.keep t).1 a = cornerPoint hT' (m.keep u).1 b := by
  let P : (Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) → Prop := fun q =>
    ∃ c, (q.2 : Fin 4 → ℝ) = Pi.single c 1 ∧
      cornerPoint hT' (m.keep q.1).1 c = cornerPoint hT' (m.keep t).1 a
  have hP : ∀ p q, GlueStep T.side T.perm T.ideal p q → (P p ↔ P q) := by
    rintro ⟨_, x⟩ ⟨_, y⟩ ⟨f, rfl, hx, rfl, hy⟩
    have glue : ∀ c, c ≠ (T.side (f, false)).2 →
        cornerPoint hT' (m.keep (T.side (f, true)).1).1 (T.perm f c) =
          cornerPoint hT' (m.keep (T.side (f, false)).1).1 c := fun c hc => by
      have := cornerPoint_keep_neighbourSide m hT' (T.side (f, false)).1 hc
      rwa [T.neighbourSide_side_false, T.gluingPerm_side_false] at this
    refine ⟨fun ⟨c, hc, he⟩ => ⟨T.perm f c, ?_, (glue c ?_).trans he⟩,
      fun ⟨c, hc, he⟩ =>
        ⟨(T.perm f).symm c, ?_, (glue _ ?_).symm.trans (by simpa using he)⟩⟩
    · funext d
      rw [hy, Function.comp_apply, hc]
      simp [Pi.single_apply, Equiv.symm_apply_eq]
    · rintro rfl
      exact one_ne_zero (((congrFun hc _).trans (Pi.single_eq_same _ _)).symm.trans hx)
    · funext d
      have := congrFun hy (T.perm f d)
      rw [hc, Function.comp_apply, Equiv.symm_apply_apply] at this
      rw [← this]
      simp [Pi.single_apply, Equiv.eq_symm_apply]
    · intro e
      have := congrFun hy c
      rw [hc, Function.comp_apply, e, hx, Pi.single_eq_same] at this
      exact one_ne_zero this
  obtain ⟨c, hc, he⟩ := (QuotInvariant.iff_of_mk_eq hP
    (a := ⟨t, simplexPoint hT t ⟨_, single_mem_stdSimplex ℝ a⟩⟩)
    (b := ⟨u, simplexPoint hT u ⟨_, single_mem_stdSimplex ℝ b⟩⟩) (T.homeo.injective h)).1
      ⟨a, rfl, rfl⟩
  obtain rfl : b = c := by
    by_contra hbc
    have h1 : (Pi.single b 1 : Fin 4 → ℝ) b = (Pi.single c 1 : Fin 4 → ℝ) b := congrFun hc b
    simp [hbc] at h1
  exact he.symm

end ZeroTwo

namespace LuneHMove

variable {M : Type*} [TopologicalSpace M] {L L' : Set M} {H : HTriangulation M L}
  {H' : HTriangulation M L'} (m : LuneHMove H H')

/-- The common edge is in the link exactly when one of the edges made from it is. -/
theorem splitEdge_mem_iff_exists :
    m.splitEdge ∈ H.linkEdges ↔ ∃ p, m.halfEdge p ∈ H'.linkEdges := by
  rw [ZeroTwoMove.splitEdge, joinEdge, m.link_iff]
  constructor
  · rintro ⟨t, s, he, hs⟩
    obtain ⟨a, c, hac, rfl⟩ := TetEdge.exists_join s
    obtain ⟨p, hp⟩ := m.exists_halfEdge t hac he
    exact ⟨p, hp ▸ hs⟩
  · rintro ⟨p, hp⟩
    refine ⟨(m.cutSide p 0).1, TetEdge.join (m.cutMap p 0 0) (m.cutMap p 0 1), ?_, ?_⟩
    · exact m.joinEdge_cutSide p 0 (v := 0) (w := 1) (by decide) (by decide) (by decide)
    · have := m.joinEdge_pillow_outer p 0 (v := 0) (w := 1) (by decide) (by decide) (by decide)
      exact Eq.mpr (congrArg (· ∈ H'.linkEdges) this) hp

/-- The two edges made from the common edge are not both in the link. -/
theorem not_halfEdges_mem (h₀ : m.halfEdge 0 ∈ H'.linkEdges) :
    m.halfEdge 1 ∉ H'.linkEdges := by
  intro h₁
  have hT := H.quasiRegular
  have hT' := H'.quasiRegular
  let A := cornerPoint hT' (m.pillow 0) (m.label 0 0)
  let B := cornerPoint hT (m.outerSide 0).1 (m.outerMap 0 0)
  have hA : ∀ p, A ∈ H'.tri.edgeSet (m.halfEdge p) := fun p => by
    refine (cornerPoint_mem_edgeSet_edge_iff hT' _ _ _ _).2 ⟨m.label p 0, ?_, ?_⟩
    · simp [TetEdge.join, TetEdge.mk', (m.label p).injective.ne (show (0 : Fin 4) ≠ 1 by decide)]
    · fin_cases p
      · rfl
      · exact (cornerPoint_pillow_succ m.toZeroTwoMove hT' 0 0).symm
  have hB : B ∈ H.tri.edgeSet m.splitEdge :=
    (cornerPoint_mem_edgeSet_edge_iff hT _ _ _ _).2 ⟨m.outerMap 0 0, by
      simp [TetEdge.join, TetEdge.mk',
        (m.outerMap 0).injective.ne (show (0 : Fin 4) ≠ 1 by decide)], rfl⟩
  -- the edges of the new link at `A` are the two edges made from the common edge
  have hAset : ({m.halfEdge 0, m.halfEdge 1} : Set H'.tri.Edge) =
      {e ∈ H'.linkEdges | A ∈ H'.tri.edgeSet e} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro e (rfl | rfl)
      exacts [⟨h₀, hA 0⟩, ⟨h₁, hA 1⟩]
    · rw [Set.ncard_pair m.halfEdge_ne]
      exact (H'.two_edges _ _ _ rfl).le
  -- so every edge of the old link at `B` is the common edge
  have hBset : {e ∈ H.linkEdges | B ∈ H.tri.edgeSet e} ⊆ {m.splitEdge} := by
    rintro e ⟨he, hBe⟩
    obtain ⟨t, s, rfl⟩ : ∃ t s, H.tri.edge t s = e := by
      obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep e
      exact ⟨t, s, rfl⟩
    obtain ⟨t', s', he', hs'⟩ := (m.link_iff t s).1 he
    rw [← he'] at hBe ⊢
    obtain ⟨b, hb, hBb⟩ := (cornerPoint_mem_edgeSet_edge_iff hT _ _ _ _).1 hBe
    have hAb : A = cornerPoint hT' (m.keep t').1 b := by
      refine Eq.trans ?_ (cornerPoint_keep_eq m.toZeroTwoMove hT hT' hBb)
      exact (cornerPoint_keep_cutSide m.toZeroTwoMove hT' 0 0 (v := 0) (by decide)).symm
    have hmem : H'.tri.edge (m.keep t').1 s' ∈ ({m.halfEdge 0, m.halfEdge 1} : Set _) := by
      rw [hAset]
      exact ⟨hs', (cornerPoint_mem_edgeSet_edge_iff hT' _ _ _ _).2 ⟨b, hb, hAb⟩⟩
    obtain ⟨g, hgk, hgp⟩ := m.exists_origin
    obtain ⟨a, c, hac, rfl⟩ := TetEdge.exists_join s'
    obtain ⟨p, hp⟩ : ∃ p, H'.tri.joinEdge (m.keep t').1 a c = m.halfEdge p := by
      rcases hmem with h | h <;> exact ⟨_, h⟩
    have hg := hgp p 0 1 (by decide)
    rw [← ZeroTwoMove.halfEdge, ← hp, hgk t' a c hac, ZeroTwoMove.pillowOrigin,
      if_neg (by decide), m.joinEdge_outerSide _ rfl, Option.some.injEq] at hg
    exact hg
  have h2 : {e ∈ H.linkEdges | B ∈ H.tri.edgeSet e}.ncard = 2 := H.two_edges _ _ _ rfl
  have h3 := Set.ncard_le_ncard hBset
  rw [Set.ncard_singleton] at h3
  omega

/-- **The split edge**: the common edge of the two faces is in the link exactly when just one of
the two edges made from it is in the link after the move. -/
theorem splitEdge_mem_iff :
    H.tri.edge (m.outerSide 0).1 (leadingEdge (m.outerMap 0)) ∈ H.linkEdges ↔
      ∃! p, H'.tri.edge (m.pillow p) (leadingEdge (m.label p)) ∈ H'.linkEdges := by
  simp only [edge_leadingEdge]
  refine m.splitEdge_mem_iff_exists.trans ⟨fun ⟨p, hp⟩ => ⟨p, hp, fun q hq => ?_⟩,
    fun h => h.exists⟩
  have := m.not_halfEdges_mem
  fin_cases p <;> fin_cases q <;>
    first | rfl | exact absurd hq (this hp) | exact absurd hp (this hq)

end LuneHMove

end SpineCalculus

end
