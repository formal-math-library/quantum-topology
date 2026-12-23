/-
Rows of vertices on decorated spheres.
-/
import Canon.Lemmas.Supplements.RTDefect.Shortcuts

/-!
# Rows of vertices

Points with tangent vectors can be put in a row, a path of edges in the regions along which their
tangent vectors point.

## Main definitions

* `Supplements.arrows l`: the pairs of neighbours in a row.
* `Supplements.HasTangent S p`: there is a tangent vector at `p`.

## Main results

* `Supplements.IsGuided.exists_row`: given points in a row.
* `Supplements.IsGuided.exists_row_from`: a row that begins at a given vertex in a region.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe u v

namespace Supplements

/-- A chain between related elements without repetitions. -/
theorem exists_nodup_chain {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ l, (a :: l).Nodup ∧ (a :: l).IsChain r ∧ b ∈ a :: l := by
  suffices ∃ l, (a :: l).Nodup ∧ (a :: l).IsChain r ∧ (a :: l).getLast? = some b by
    obtain ⟨l, h₁, h₂, h₃⟩ := this
    exact ⟨l, h₁, h₂, List.mem_of_getLast? h₃⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp, rfl⟩
  | @head a c h _ ih =>
    obtain ⟨l, h₁, h₂, h₃⟩ := ih
    by_cases ha : a ∈ c :: l
    · obtain ⟨s, t, hst⟩ := List.append_of_mem ha
      rw [hst] at h₁ h₂ h₃
      exact ⟨t, h₁.of_append_right, (List.isChain_append.1 h₂).2.1, by
        rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h₃⟩
    · exact ⟨c :: l, List.nodup_cons.2 ⟨ha, h₁⟩, List.isChain_cons_cons.2 ⟨h, h₂⟩,
        by rwa [List.getLast?_cons_cons]⟩

/-- The pairs of neighbours in a row. -/
def arrows (l : List ℕ) : Set (ℕ × ℕ) :=
  {r | [r.1, r.2] <:+: l}

theorem mem_arrows_pair {a b : ℕ} {r : ℕ × ℕ} : r ∈ arrows [a, b] ↔ r = (a, b) := by
  refine ⟨fun h => ?_, fun h => h ▸ List.infix_refl _⟩
  have h := List.IsInfix.eq_of_length h rfl
  simp only [List.cons.injEq, and_true] at h
  exact Prod.ext h.1 h.2

theorem fst_mem_of_mem_arrows {l : List ℕ} {e : ℕ} {r : ℕ × ℕ} (h : r ∈ arrows (l ++ [e])) :
    r.1 ∈ l := by
  rcases List.infix_concat_iff.1 h with h | h
  · obtain h | ⟨t, h, ht⟩ := List.suffix_concat_iff.1 h
    · simp at h
    · obtain ⟨rfl, -⟩ := List.append_inj' (s₁ := [r.1]) (t₁ := [r.2]) h rfl
      exact ht.subset (by simp)
  · exact h.subset (by simp)

theorem pathEdges_mono {l l' : List ℕ} (h : l <:+: l') : pathEdges l ⊆ pathEdges l' :=
  fun _ ⟨u, v, huv, e⟩ => ⟨u, v, huv.trans h, e⟩

theorem exists_mem_arrows {l : List ℕ} {e v : ℕ} (h : v ∈ l) : ∃ u, (v, u) ∈ arrows (l ++ [e]) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  obtain ⟨u, t', ht⟩ := List.exists_cons_of_ne_nil (List.concat_ne_nil e t)
  exact ⟨u, s, t', by simpa using ht.symm⟩

/-- The pairs in two rows with a common end. -/
theorem mem_arrows_append {A B : List ℕ} {e : ℕ} {r : ℕ × ℕ} (h : r ∈ arrows (A ++ e :: B)) :
    r ∈ arrows (A ++ [e]) ∨ r ∈ arrows (e :: B) := by
  induction A with
  | nil => exact .inr h
  | cons a A ih =>
    obtain ⟨t, h⟩ | h := List.infix_cons_iff.1 h
    · exact .inl (List.infix_cons_iff.2 (.inl (List.prefix_of_prefix_length_le
        (l₃ := a :: A ++ e :: B) ⟨t, h⟩ ⟨B, by simp⟩ (by simp))))
    · exact (ih h).imp_left fun h => List.infix_cons_iff.2 (.inr h)

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S S' : StratifiedComplex (HigherLabel P E) 1} {R : Set (ℕ × ℕ)} {M : Set ℕ} {a b w p q : ℕ}

/-- There is an edge in a region that is a tangent vector at `p`. -/
def HasTangent (S : StratifiedComplex (HigherLabel P E) 1) (p : ℕ) : Prop :=
  ∃ v, p ≠ v ∧ (∃ c, S.label {p, v} = some ⟨3, c⟩) ∧ IsTangent S p v

theorem HasTangent.mem_vertices (h : HasTangent S p) : p ∈ S.vertices := by
  obtain ⟨v, -, ⟨c, hc⟩, -⟩ := h
  exact mem_vertices_of_mem (mem_faces.2 (by rw [hc]; rfl)) (Finset.mem_insert_self p {v})

/-- An end of an edge has the new vertex as next vertex, after this edge is cut. -/
theorem isTangent_starEdge_iff (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices) :
    (S.starEdge a b w).label {a, w} = S.label {a, b} ∧
      (IsTangent (S.starEdge a b w) a w ↔ IsTangent S a b) := by
  have ha : a ∈ S.vertices := mem_vertices_of_mem he (by simp)
  have haw : a ≠ w := ne_of_mem_of_not_mem ha hw
  have hS' : IsDefectSphere (higherData P E).adjacency (i := 0) (S.starEdge a b w) :=
    FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hw he⟩ hS
  have hf : {a, w} ∈ (S.starEdge a b w).faces := by
    rw [mem_faces_starEdge, starParent, if_pos (by simp), Finset.pair_comm a w,
      Finset.erase_insert (by simpa using haw.symm), Finset.singleton_union, Finset.insert_idem]
    refine ⟨fun h => ?_, he⟩
    have h := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.elim (fun h => hw (h ▸ mem_vertices_of_mem he (by simp))) hab.symm
  exact ⟨(label_of_starName hab he hw (y := (a, w)) (if_pos rfl) hf).1,
    isTangent_iff (areRenamed_starName hab he hw hS' ha) hS hS' (if_pos rfl) ⟨haw.symm, hf⟩⟩

/-- Tangent vectors after an edge is cut. -/
theorem HasTangent.starEdge (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices) (h : HasTangent S p) :
    HasTangent (S.starEdge a b w) p := by
  obtain ⟨v, hpv, hc, hv⟩ := h
  have hf : {p, v} ∈ S.faces := by
    obtain ⟨c, hc⟩ := hc
    exact mem_faces.2 (by rw [hc]; rfl)
  have hp := ne_of_mem_of_not_mem (mem_vertices_of_mem hf (v := p) (by simp)) hw
  by_cases h : ({p, v} : Finset ℕ) = {a, b}
  · have h' : S.starEdge a b w = S.starEdge p v w := by
      rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at h
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
      exacts [rfl, starEdge_comm hab]
    rw [h']
    obtain ⟨h₁, h₂⟩ := isTangent_starEdge_iff hS hpv hf hw
    exact ⟨w, hp, h₁ ▸ hc, h₂.2 hv⟩
  · obtain ⟨h₁, h₂⟩ := label_and_isTangent_starEdge hab he hw hS (mem_vertices_of_mem hf (by simp))
      (mem_vertices_of_mem hf (by simp)) hpv h
    exact ⟨v, hpv, h₁ ▸ hc, (h₂ hf).2 hv⟩

/-- Edges of rows and tangent vectors after other edges are cut. -/
theorem IsGuided.of_isEdgeCut {B : Set (Finset ℕ)} (h : IsGuided S R M) (hM : M ⊆ S.vertices)
    (hR : ∀ r ∈ R, {r.1, r.2} ∈ B) (hc : Relation.ReflTransGen (IsEdgeCut B) S S') :
    IsFiner S S' ∧ IsGuided S' R M ∧ ∀ p, HasTangent S p → HasTangent S' p := by
  induction hc with
  | refl => exact ⟨.refl S, h, fun _ h => h⟩
  | tail _ hc ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    obtain ⟨a, b, w, hab, he, heB, hw, rfl⟩ := hc
    exact ⟨h₁.trans (isFiner_starEdge hab he hw), h₂.starEdge (hM.trans h₁.subset) hab he hw
      fun r hr e => heB (e ▸ hR r hr), fun p hp => (h₃ p hp).starEdge h₂.isDefectSphere hab he hw⟩

/-- A vertex at the end of a path can be joined by a row to a vertex in a region. -/
theorem IsGuided.exists_connection {H : List ℕ} {e : ℕ} (h : IsGuided S R M) (hM : M ⊆ S.vertices)
    (hH : H.Nodup) (hR : ∀ r ∈ R, {r.1, r.2} ∈ pathEdges H ∨ q ∈ ({r.1, r.2} : Finset ℕ))
    (he : e ∈ S.vertices) (hq : ∃ c, S.label {q} = some ⟨3, c⟩) (heq : e ≠ q) :
    ∃ S' W, IsFiner S S' ∧ IsGuided S' (R ∪ arrows (q :: W ++ [e])) M ∧ W.Nodup ∧
      (∀ w ∈ W, w ∉ S.vertices) ∧ ∀ p, HasTangent S p → HasTangent S' p := by
  have hqV : q ∈ S.vertices := by
    obtain ⟨c, hc⟩ := hq
    exact mem_faces.2 (by rw [hc]; rfl)
  obtain ⟨C⟩ := nonempty_cyclicOrder h.isDefectSphere he
  obtain ⟨C'⟩ := nonempty_cyclicOrder h.isDefectSphere hqV
  obtain ⟨l, hn, hl, ht⟩ := exists_nodup_chain (reflTransGen_areJoined h.isDefectSphere hH
    (triangle_mem_facesOf C 0) (triangle_mem_facesOf C' 0))
  obtain ⟨S', W, h₁, h₂, h₃, h₄⟩ := Supplements.exists_connection (D := higherData P E)
    h.isDefectSphere hn hl (triangle_mem_facesOf C 0) (Finset.mem_insert_self e _)
      ⟨_, ht, Finset.mem_insert_self q _⟩ heq hq
  obtain ⟨h₅, h₆, h₇⟩ := h.of_isEdgeCut hM hR h₁
  refine ⟨S', W.reverse, h₅, ?_, List.nodup_reverse.2 h₂, fun w hw => h₃ w (List.mem_reverse.1 hw),
    h₇⟩
  have hn : (q :: W.reverse ++ [e]).Nodup := by
    have hq : q ∉ W := fun h => h₃ q h hqV
    have he : ∀ a ∈ W, a ≠ e := fun a ha h => h₃ a ha (h ▸ he)
    simpa [List.nodup_append, h₂, hq, heq.symm] using he
  have hch : (q :: W.reverse ++ [e]).IsChain fun u v => ∃ c, S'.label {u, v} = some ⟨3, c⟩ := by
    have := List.isChain_reverse.2 (h₄.imp fun u v h => Finset.pair_comm u v ▸ h)
    simpa using this
  refine ⟨h₆.isDefectSphere, fun r hr => ?_, fun r hr => ?_, h₆.exists_piece⟩
  · rcases hr with hr | hr
    · exact h₆.exists_region r hr
    · exact ⟨by simpa using hn.sublist (List.IsInfix.sublist hr),
        List.isChain_pair.1 (hch.infix hr)⟩
  · rcases hr with hr | hr
    · exact h₆.isTangent r hr
    · intro x hx
      rcases List.mem_cons.1 (fst_mem_of_mem_arrows hr) with hr | hr
      · obtain ⟨c, hc⟩ := hq
        rw [hr, h₅.label_eq q hqV, hc] at hx
        simpa using congrArg (Option.map Sigma.fst) hx
      · exact absurd (h₅.mem_of_line _ _ hx) (h₃ _ (List.mem_reverse.1 hr))

theorem IsGuided.mono {R' : Set (ℕ × ℕ)} (h : IsGuided S R M) (hR : R' ⊆ R) : IsGuided S R' M :=
  ⟨h.isDefectSphere, fun r hr => h.exists_region r (hR hr), fun r hr => h.isTangent r (hR hr),
    h.exists_piece⟩

/-- Points with tangent vectors can be put in a row. -/
theorem IsGuided.exists_row {N : List ℕ} {H : List ℕ} {e : ℕ} (h : IsGuided S R M)
    (hM : M ⊆ S.vertices) (hH : (e :: H).Nodup) (hHS : ∀ v ∈ e :: H, v ∈ S.vertices)
    (hR : ∀ r ∈ R, {r.1, r.2} ∈ pathEdges (e :: H)) (hN : N.Nodup)
    (hNH : ∀ p ∈ N, HasTangent S p ∧ p ∉ e :: H) :
    ∃ S' L, IsFiner S S' ∧ IsGuided S' (R ∪ arrows (L ++ [e])) M ∧ (L ++ e :: H).Nodup ∧
      (∀ v ∈ L, v ∈ S'.vertices) ∧ N ⊆ L ∧ (∀ v ∈ L, v ∈ N ∨ v ∉ S.vertices) ∧
      ∀ p, HasTangent S p → HasTangent S' p := by
  induction N generalizing S R H e with
  | nil =>
    refine ⟨S, [], .refl S, h.mono (Set.union_subset subset_rfl fun r hr => ?_), hH, by simp,
      by simp, by simp, fun _ h => h⟩
    have := List.IsInfix.length_le hr
    simp at this
  | cons p N ih =>
    obtain ⟨⟨v, hpv, hc, hv⟩, hpH⟩ := hNH p List.mem_cons_self
    have hf : {p, v} ∈ S.faces := by
      obtain ⟨c, hc⟩ := hc
      exact mem_faces.2 (by rw [hc]; rfl)
    have hpS : p ∈ S.vertices := mem_vertices_of_mem hf (by simp)
    obtain ⟨r, hr⟩ := S.finite_vertices.exists_notMem
    obtain ⟨h₁, h₂⟩ := isTangent_starEdge_iff h.isDefectSphere hpv hf hr
    have hF := isFiner_starEdge hpv hf hr
    have hG : IsGuided (S.starEdge p v r) (insert (p, r) R) M := by
      have hG := h.starEdge hM hpv hf hr fun x hx e =>
        hpH (subset_of_mem_pathEdges (hR x hx) (e ▸ Finset.mem_insert_self p _))
      refine ⟨hG.isDefectSphere, ?_, ?_, hG.exists_piece⟩ <;> rintro x (rfl | hx)
      exacts [⟨ne_of_mem_of_not_mem hpS hr, h₁ ▸ hc⟩, hG.exists_region x hx, h₂.2 hv,
        hG.isTangent x hx]
    obtain ⟨S₂, W, h₃, h₄, h₅, h₆, h₇⟩ := hG.exists_connection (hM.trans hF.subset) hH (q := r)
      (by
        rintro x (rfl | hx)
        exacts [.inr (by simp), .inl (hR x hx)]) (hF.subset (hHS e List.mem_cons_self))
      (label_starEdge_new hpv ▸ hc) (ne_of_mem_of_not_mem (hHS e List.mem_cons_self) hr)
    have hSS := hF.trans h₃
    have hrV : r ∈ (S.starEdge p v r).vertices :=
      mem_faces.2 ((label_starEdge_new hpv).symm ▸ mem_faces.1 hf)
    have hW : ∀ v ∈ r :: W, v ∉ S.vertices := by
      rintro v (_ | hv)
      exacts [hr, fun h => h₆ v ‹_› (hF.subset h)]
    have hn : (p :: (r :: W ++ e :: H)).Nodup := by
      refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨List.nodup_cons.2
        ⟨fun h => h₆ r h hrV, h₅⟩, hH, fun a ha b hb e => hW a ha (e ▸ hHS b hb)⟩⟩
      exact fun h => (List.mem_append.1 h).elim (fun h => hW p h hpS) hpH
    have hV : ∀ v ∈ p :: r :: W, v ∈ S₂.vertices := by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hSS.subset hpS
      · obtain ⟨u, hu⟩ := exists_mem_arrows (e := e) hv
        obtain ⟨-, c, hc⟩ := h₄.exists_region _ (.inr hu)
        exact mem_vertices_of_mem (mem_faces.2 (by rw [hc]; rfl)) (Finset.mem_insert_self v _)
    obtain ⟨S₃, L, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := ih (S := S₂)
      (R := R ∪ arrows (p :: r :: W ++ [e])) (H := r :: W ++ e :: H) (e := p)
      (h₄.mono (by
        rintro x (hx | hx)
        · exact .inl (.inr hx)
        · rcases mem_arrows_append (A := [p]) hx with hx | hx
          · exact .inl (.inl (mem_arrows_pair.1 hx))
          · exact .inr hx)) (hM.trans hSS.subset) hn
      (fun v hv => (List.mem_append (s := p :: r :: W) (t := e :: H)).1 hv |>.elim (hV v)
        fun hv => hSS.subset (hHS v hv))
      (by
        rintro x (hx | hx)
        · exact pathEdges_mono ⟨p :: r :: W, [], by simp⟩ (hR x hx)
        · exact pathEdges_mono ⟨[], H, by simp⟩ ⟨x.1, x.2, hx, rfl⟩) hN.of_cons fun x hx => by
        obtain ⟨h₁, h₂⟩ := hNH x (List.mem_cons_of_mem p hx)
        refine ⟨h₇ x (h₁.starEdge h.isDefectSphere hpv hf hr), fun hx' => ?_⟩
        rcases List.mem_cons.1 hx' with rfl | hx'
        · exact (List.nodup_cons.1 hN).1 hx
        · exact (List.mem_append.1 hx').elim (fun hx => hW x hx h₁.mem_vertices) h₂
    refine ⟨S₃, L ++ p :: r :: W, hSS.trans h₈, h₉.mono ?_, by simpa using h₁₀, fun v hv => ?_, ?_,
      fun v hv => ?_, fun p hp => h₁₄ p (h₇ p (hp.starEdge h.isDefectSphere hpv hf hr))⟩
    · rintro x (hx | hx)
      · exact .inl (.inl hx)
      · rw [List.append_assoc] at hx
        exact (mem_arrows_append hx).elim .inr fun hx => .inl (.inr hx)
    · exact (List.mem_append.1 hv).elim (h₁₁ v) fun hv => h₈.subset (hV v hv)
    · exact List.cons_subset.2 ⟨by simp, fun x hx => List.mem_append_left _ (h₁₂ hx)⟩
    · rcases List.mem_append.1 hv with hv | hv
      · exact (h₁₃ v hv).imp (List.mem_cons_of_mem p) fun h h' => h (hSS.subset h')
      · exact (List.mem_cons.1 hv).imp (List.mem_cons.2 <| .inl ·) (hW v)

theorem IsGuided.mem_vertices {l : List ℕ} {e v : ℕ} (h : IsGuided S R M)
    (hR : arrows (l ++ [e]) ⊆ R) (hv : v ∈ l) : v ∈ S.vertices := by
  obtain ⟨u, hu⟩ := exists_mem_arrows (e := e) hv
  obtain ⟨-, c, hc⟩ := h.exists_region _ (hR hu)
  exact mem_vertices_of_mem (mem_faces.2 (by rw [hc]; rfl)) (Finset.mem_insert_self v _)

/-- A row with the points `N` from a given vertex in a region to the end of a path. -/
theorem IsGuided.exists_row_from {N : List ℕ} {H : List ℕ} {e : ℕ} (h : IsGuided S R M)
    (hM : M ⊆ S.vertices) (hH : (e :: H).Nodup) (hHS : ∀ v ∈ e :: H, v ∈ S.vertices)
    (hR : ∀ r ∈ R, {r.1, r.2} ∈ pathEdges (e :: H)) (hN : N.Nodup)
    (hNH : ∀ p ∈ N, HasTangent S p ∧ p ∉ e :: H) (hq : ∃ c, S.label {q} = some ⟨3, c⟩)
    (hqe : q ≠ e) (hqN : q ∉ N) :
    ∃ S' U, IsFiner S S' ∧ IsGuided S' (R ∪ arrows (q :: U ++ [e])) M ∧ (U ++ e :: H).Nodup ∧
      N ⊆ U ∧ (∀ v ∈ U, v ∈ N ∨ v ∉ S.vertices) ∧ ∀ p, HasTangent S p → HasTangent S' p := by
  have hqV : q ∈ S.vertices := by
    obtain ⟨c, hc⟩ := hq
    exact mem_faces.2 (by rw [hc]; rfl)
  obtain ⟨S₁, L, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h.exists_row hM hH hHS hR hN hNH
  obtain ⟨e', t, ht⟩ := List.exists_cons_of_ne_nil (List.concat_ne_nil e L)
  have he' : e' ∈ L ++ [e] := ht ▸ List.mem_cons_self
  have hsub : L ++ [e] ⊆ L ++ e :: H := by simp
  have hVL : ∀ v ∈ L ++ e :: H, v ∈ S₁.vertices := fun v hv =>
    (List.mem_append.1 hv).elim (h₄ v) fun h => h₁.subset (hHS v h)
  have hqe' : e' ≠ q := by
    rintro rfl
    rcases List.mem_append.1 he' with he' | he'
    · exact (h₆ e' he').elim hqN fun h => h hqV
    · exact hqe (List.mem_singleton.1 he')
  have hR' : ∀ r ∈ R ∪ arrows (L ++ [e]), {r.1, r.2} ∈ pathEdges (L ++ e :: H) := by
    rintro x (hx | hx)
    · exact pathEdges_mono ⟨L, [], by simp⟩ (hR x hx)
    · exact pathEdges_mono ⟨[], H, by simp⟩ ⟨x.1, x.2, hx, rfl⟩
  obtain ⟨S₂, W, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := h₂.exists_connection (hM.trans h₁.subset) h₃ (q := q)
    (e := e') (fun r hr => .inl (hR' r hr)) (hVL e' (hsub he')) (h₁.label_eq q hqV ▸ hq) hqe'
  refine ⟨S₂, W ++ L, h₁.trans h₈, h₉.mono ?_, ?_, fun x hx => List.mem_append_right W (h₅ hx),
    fun v hv => ?_, fun p hp => h₁₂ p (h₇ p hp)⟩
  · rintro x (hx | hx)
    · exact .inl (.inl hx)
    · rw [← List.cons_append, List.append_assoc, ht] at hx
      exact (mem_arrows_append hx).elim .inr fun hx => .inl (.inr (ht ▸ hx))
  · rw [List.append_assoc]
    exact List.nodup_append.2 ⟨h₁₀, h₃, fun a ha b hb e => h₁₁ a ha (e ▸ hVL b hb)⟩
  · exact (List.mem_append.1 hv).elim (fun hv => .inr fun h => h₁₁ v hv (h₁.subset h)) (h₆ v)

end Supplements

end
