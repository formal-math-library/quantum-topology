/-
Ideal vertices of the children inside a new surface.
-/
import Canon.Lemmas.Manifold3.Pattern.CutRegionModel

/-!
# A chosen ideal vertex is isolated in its child

At a chosen inner edge of a finest triangle the two inner vertices, the third one and the middle
of the edge between their corners are an induced square in the child on either side, and each of
its sides lies in a small triangle: no other ideal vertex shares a side with it.

## Main results

* `Manifold3.Pattern.CutRegion.exists_isIsolated`: the square of a chosen edge.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- A face of the region on one of the two sides. -/
abbrev sideFace (s : Bool) (p : S.region.Face) : σ.Kept ⊕ S.New := .inr ((.inr p, s) : S.New)

/-- Faces of one side are adjacent as on the surface. -/
theorem adj_sideFace_iff {s : Bool} {p q : S.region.Face} :
    S.newFaces.childAdj.Adj (S.sideFace s p) (S.sideFace s q) ↔ S.faceGraph.Adj p q := by
  refine S.newFaces.childAdj_inr_inr.trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **The square of a chosen edge is isolated in its child**, and it is on one edge of the tree. -/
theorem exists_isIsolated {p q : S.region.Face} {t : Finset S.region.fineRegion.Vert}
    {a c : S.region.fineRegion.Vert} (hE : s(p, q) ∈ S.ideal) (hp : p.1 = .inner t a)
    (hq : q.1 = .inner t c) (hac : a ≠ c) (s : Bool) :
    ∃ r r' : S.region.Face, (∃ b ∈ t, b ≠ a ∧ b ≠ c ∧ r.1 = .inner t b) ∧ r'.1 = .mid {a, c} ∧
      IsIsolated S.newFaces.childAdj (S.sideFace s p) (S.sideFace s r) (S.sideFace s q)
        (S.sideFace s r') ∧
      ∀ x, x = r ∨ x = q ∨ x = r' →
        S.newEdge ((.inr x, s) : S.New) = S.newEdge ((.inr p, s) : S.New) := by
  obtain ⟨ht, h3, hat⟩ : Node.IsValid S.region.fineRegion.faces (.inner t a) := hp ▸ p.2
  obtain ⟨-, -, hct⟩ : Node.IsValid S.region.fineRegion.faces (.inner t c) := hq ▸ q.2
  obtain ⟨b, hbt, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, c} : Finset S.region.fineRegion.Vert).card < t.card by
      rw [Finset.card_pair hac, h3]; decide)
  have hsub : ({a, c} : Finset S.region.fineRegion.Vert) ⊆ t :=
    Finset.insert_subset hat (Finset.singleton_subset_iff.2 hct)
  have hcl : IsClosedComplex S.region.fineRegion.faces := isClosedComplex_cliques _
  have hmid : ∀ {x y}, x ∈ t → y ∈ t → x ≠ y →
      Node.IsValid S.region.fineRegion.faces (.mid {x, y}) := fun hx hy hne =>
    ⟨hcl t ht h3 _ (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
      (Finset.card_pair hne), Finset.card_pair hne⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  let r : S.region.Face := ⟨.inner t b, ht, h3, hbt⟩
  let r' : S.region.Face := ⟨.mid {a, c}, hmid hat hct hac⟩
  let m₁ : S.region.Face := ⟨.mid {a, b}, hmid hat hbt (Ne.symm hb.1)⟩
  let m₂ : S.region.Face := ⟨.mid {c, b}, hmid hct hbt (Ne.symm hb.2)⟩
  let oa : S.region.Face := ⟨.old a, trivial⟩
  let oc : S.region.Face := ⟨.old c, trivial⟩
  -- only edges of two inner vertices are deleted, and each on one of them at most
  have keep : ∀ {x y : S.region.Face}, (∀ u e, x.1 ≠ .inner u e) → s(x, y) ∉ S.ideal := by
    intro x y hx h
    obtain ⟨p', q', u, e, f, he, hp', hq', -⟩ := S.sparse.1 _ h
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx _ _ hp'
    · exact hx _ _ hq'
  have mk : ∀ {x y : S.region.Face}, Node.Adjacent x.1 y.1 → s(x, y) ∉ S.ideal →
      S.faceGraph.Adj x y := fun h h' => SimpleGraph.deleteEdges_adj.2 ⟨h, h'⟩
  have hneq : ∀ {x : S.region.Face} {e}, x.1 = .inner t e → e ≠ b → x ≠ r := fun hx he h =>
    he (Node.inner.inj (hx.symm.trans (congrArg Subtype.val h))).2
  have hpr : S.faceGraph.Adj p r :=
    mk (by rw [hp]; exact ⟨rfl, Ne.symm hb.1⟩) fun h => hneq hq (Ne.symm hb.2) (S.sparse.2 p q r hE h)
  have hrq : S.faceGraph.Adj r q :=
    mk (by rw [hq]; exact ⟨rfl, hb.2⟩) fun h => hneq hp (Ne.symm hb.1)
      (S.sparse.2 q p r (Sym2.eq_swap ▸ hE) (Sym2.eq_swap ▸ h))
  have hqr' : S.faceGraph.Adj q r' := by
    refine (mk (x := r') (y := q) ?_ (keep fun u e h => by cases h)).symm
    rw [hq]
    exact ⟨hsub, by simp⟩
  have hr'p : S.faceGraph.Adj r' p := by
    refine mk ?_ (keep fun u e h => by cases h)
    rw [hp]
    exact ⟨hsub, by simp⟩
  have hnpq : ¬ S.faceGraph.Adj p q := fun h => (SimpleGraph.deleteEdges_adj.1 h).2 hE
  have hnrr : ¬ S.faceGraph.Adj r r' := fun h => by
    have h' : ({a, c} : Finset S.region.fineRegion.Vert) ⊆ t ∧ b ∈ ({a, c} : Finset _) :=
      (SimpleGraph.deleteEdges_adj.1 h).1
    simpa [hb.1, hb.2] using h'.2
  have tri : ∀ {x y w : S.region.Face}, S.faceGraph.Adj w x → S.faceGraph.Adj w y →
      ∃ z, S.newFaces.childAdj.Adj (S.sideFace s x) z ∧
        S.newFaces.childAdj.Adj (S.sideFace s y) z := fun h h' =>
    ⟨_, S.adj_sideFace_iff.2 h.symm, S.adj_sideFace_iff.2 h'.symm⟩
  refine ⟨r, r', ⟨b, hbt, hb.1, hb.2, rfl⟩, rfl, ⟨⟨S.adj_sideFace_iff.2 hpr,
    S.adj_sideFace_iff.2 hrq, S.adj_sideFace_iff.2 hqr', S.adj_sideFace_iff.2 hr'p,
    fun h => hac ?_, fun h => ?_, fun h => hnpq (S.adj_sideFace_iff.1 h),
    fun h => hnrr (S.adj_sideFace_iff.1 h)⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have e : p = q := Sum.inr_injective (congrArg (fun n : S.New => n.1) (Sum.inr_injective h))
    exact (Node.inner.inj (hp.symm.trans ((congrArg Subtype.val e).trans hq))).2
  · have e : r = r' := Sum.inr_injective (congrArg (fun n : S.New => n.1) (Sum.inr_injective h))
    exact absurd (congrArg Subtype.val e) (by simp [r, r'])
  · refine tri (w := m₁) (mk ?_ (keep fun u e h => by cases h)) (mk ?_ (keep fun u e h => by cases h))
    · rw [hp]
      exact ⟨Finset.insert_subset hat (Finset.singleton_subset_iff.2 hbt), by simp⟩
    · exact ⟨Finset.insert_subset hat (Finset.singleton_subset_iff.2 hbt), by simp⟩
  · refine tri (w := m₂) (mk ?_ (keep fun u e h => by cases h)) (mk ?_ (keep fun u e h => by cases h))
    · exact ⟨Finset.insert_subset hct (Finset.singleton_subset_iff.2 hbt), by simp⟩
    · rw [hq]
      exact ⟨Finset.insert_subset hct (Finset.singleton_subset_iff.2 hbt), by simp⟩
  · refine tri (w := oc) (mk ?_ (keep fun u e h => by cases h)) (mk ?_ (keep fun u e h => by cases h))
    · rw [hq]; rfl
    · show c ∈ ({a, c} : Finset S.region.fineRegion.Vert)
      simp
  · refine tri (w := oa) (mk ?_ (keep fun u e h => by cases h)) (mk ?_ (keep fun u e h => by cases h))
    · show a ∈ ({a, c} : Finset S.region.fineRegion.Vert)
      simp
    · rw [hp]; rfl
  · rintro x (rfl | rfl | rfl)
    · exact S.newEdge_eq_of_adj (n := ((.inr r, s) : S.New)) (m := ((.inr p, s) : S.New)) ⟨rfl, hpr.symm⟩
    · exact (S.newEdge_eq_of_adj (n := ((.inr x, s) : S.New)) (m := ((.inr r, s) : S.New))
        ⟨rfl, hrq.symm⟩).trans
        (S.newEdge_eq_of_adj (n := ((.inr r, s) : S.New)) (m := ((.inr p, s) : S.New)) ⟨rfl, hpr.symm⟩)
    · exact S.newEdge_eq_of_adj (n := ((.inr r', s) : S.New)) (m := ((.inr p, s) : S.New))
        ⟨rfl, hr'p⟩

end CutRegion

end Manifold3.Pattern

end
