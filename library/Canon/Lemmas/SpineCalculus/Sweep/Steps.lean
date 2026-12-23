/-
Sweeping a triangulated sphere one triangle at a time.
-/
import Canon.Lemmas.SpineCalculus.Sweep.Sphere

/-!
# Sweeping a triangulated sphere

A sphere is swept from a triangle to all triangles but a chosen one. At every step the swept part
and the rest are connected, so their common boundary is a simple cycle, and the next triangle
meets it in one side, with the third vertex outside the swept part, or in two sides, with their
common vertex inside afterwards. In the moves on triangulations these are 2–3 and 3–2 moves.

## Main results

* `SpineCalculus.LinkSphere.degree_cut`: the boundary cycle is simple.
* `SpineCalculus.LinkSphere.sweep_induction`: induction along a sweep.
-/

open Finset Matrix

namespace SpineCalculus.LinkSphere

variable {F E V : Type*} [Fintype F] [Fintype E] [Fintype V] [DecidableEq F] [DecidableEq E]
  [DecidableEq V] (S : LinkSphere F E V)

/-- The triangles with the vertex `v`. -/
def star (v : V) : Finset F := univ.filter fun t => ∃ e ∈ S.sides t, v ∈ S.ends e

/-- Membership in the star of a vertex. -/
theorem mem_star {v : V} {t : F} : t ∈ S.star v ↔ ∃ e ∈ S.sides t, v ∈ S.ends e := by simp [star]

/-- An edge between a triangle of `X` and one outside it is in the cut of `X`. -/
theorem mem_cut_of_sides {X : Finset F} {a b : F} {e : E} (ha : a ∈ X) (hb : b ∉ X)
    (hea : e ∈ S.sides a) (heb : e ∈ S.sides b) : e ∈ S.cut X := by
  rw [mem_cut]
  have hne : a ≠ b := fun h => hb (h ▸ ha)
  have hall : ({a, b} : Finset F) = univ.filter (e ∈ S.sides ·) :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff, hea, heb])
      (by rw [S.two_triangles, card_pair hne])
  refine card_eq_one.2 ⟨a, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨ha, hea⟩, fun t ht => ?_⟩⟩
  obtain ⟨htX, hte⟩ := mem_filter.1 ht
  have : t ∈ ({a, b} : Finset F) := hall ▸ mem_filter.2 ⟨mem_univ t, hte⟩
  simp only [mem_insert, mem_singleton] at this
  exact this.resolve_right fun h => hb (h ▸ htX)

/-- A set and its complement have the same cut. -/
theorem cut_compl (X : Finset F) : S.cut Xᶜ = S.cut X := by
  ext e
  rw [mem_cut, mem_cut]
  have hsum : (X.filter (e ∈ S.sides ·)).card + (Xᶜ.filter (e ∈ S.sides ·)).card = 2 := by
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
      union_compl, S.two_triangles]
  omega

/-- For a connected set with connected complement the cut has no smaller non-empty even part. -/
theorem cut_eq_of_isEven {X : Finset F} (hX : IsLinkedSet S.Adj X) (hY : IsLinkedSet S.Adj Xᶜ)
    {D : Finset E} (hD : S.IsEven D) (hsub : D ⊆ S.cut X) (hne : D.Nonempty) : D = S.cut X := by
  obtain ⟨Z, rfl⟩ := S.exists_cut_eq hD
  -- A connected set whose boundary contains the cut of `Z` lies in `Z` or misses it.
  have side : ∀ W, IsLinkedSet S.Adj W → S.cut Z ⊆ S.cut W → W ⊆ Z ∨ W ∩ Z = ∅ := by
    intro W hW hZW
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨a, ha, b, hb, e, hea, heb⟩ := hW (W ∩ Z) inter_subset_left
      (nonempty_iff_ne_empty.2 h2) (sdiff_nonempty.2 fun hsub => h1 fun w hw =>
        (mem_inter.1 (hsub hw)).2)
    obtain ⟨haW, haZ⟩ := mem_inter.1 ha
    obtain ⟨hbW, hbZ⟩ := mem_sdiff.1 hb
    have hbZ' : b ∉ Z := fun h => hbZ (mem_inter.2 ⟨hbW, h⟩)
    have he := S.mem_cut.1 (hZW (S.mem_cut_of_sides haZ hbZ' hea heb))
    have : ({a, b} : Finset F) ⊆ W.filter (e ∈ S.sides ·) := by
      simp [insert_subset_iff, haW, hbW, hea, heb]
    have := card_le_card this
    rw [card_pair fun h : a = b => hbZ' (h ▸ haZ), he] at this
    omega
  have hz : Z ≠ ∅ ∧ Z ≠ univ := by
    constructor <;> rintro rfl <;> obtain ⟨e, he⟩ := hne <;>
      simp [mem_cut, S.two_triangles] at he
  rcases side X hX hsub with h | h <;> rcases side Xᶜ hY (S.cut_compl X ▸ hsub) with h' | h'
  · refine absurd (univ_subset_iff.1 fun t _ => ?_) hz.2
    by_cases ht : t ∈ X
    · exact h ht
    · exact h' (mem_compl.2 ht)
  · rw [subset_antisymm (fun t ht => ?_) h]
    by_contra htX
    exact notMem_empty t (h' ▸ mem_inter.2 ⟨mem_compl.2 htX, ht⟩)
  · rw [← subset_antisymm h' fun t ht => ?_, cut_compl]
    exact mem_compl.2 fun htX => notMem_empty t (h ▸ mem_inter.2 ⟨htX, ht⟩)
  · refine absurd (eq_empty_of_forall_notMem fun t ht => ?_) hz.1
    by_cases htX : t ∈ X
    · exact notMem_empty t (h ▸ mem_inter.2 ⟨htX, ht⟩)
    · exact notMem_empty t (h' ▸ mem_inter.2 ⟨mem_compl.2 htX, ht⟩)

/-- An even set of edges without smaller non-empty even part is a simple cycle: at each vertex it
has no edge or two. -/
theorem degree_of_minimal {D : Finset E} (hD : S.IsEven D)
    (hmin : ∀ D', S.IsEven D' → D' ⊆ D → D'.Nonempty → D' = D) (v : V) :
    S.degree D v = 0 ∨ S.degree D v = 2 := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp [degree]
  set W := univ.filter fun v => S.degree D v ≠ 0 with hW
  set A : Matrix W D (ZMod 2) := Matrix.of fun u e => if u.1 ∈ S.ends e.1 then 1 else 0
  have hker : LinearMap.ker A.mulVecLin ≤ Submodule.span (ZMod 2) {1} := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    set D' := D.filter fun e => ∃ h : e ∈ D, x ⟨e, h⟩ = 1 with hD'
    have hsubD : D' ⊆ D := filter_subset _ _
    have heven : S.IsEven D' := fun u => by
      by_cases hu : u ∈ W
      · have := congrFun hx ⟨u, hu⟩
        have hsum : (A *ᵥ x) ⟨u, hu⟩ = (S.degree D' u : ZMod 2) := by
          rw [degree, hD', filter_filter, card_filter, Nat.cast_sum, ← sum_coe_sort D]
          simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
          refine sum_congr rfl fun e _ => ?_
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x e) with h | h <;> simp [h]
        rw [hsum] at this
        exact ZMod.natCast_eq_zero_iff_even.1 this
      · have h0 : S.degree D u = 0 := by simpa [hW] using hu
        have : S.degree D' u ≤ S.degree D u := card_le_card (filter_subset_filter _ hsubD)
        rw [show S.degree D' u = 0 by omega]
        exact Even.zero
    rw [Submodule.mem_span_singleton]
    rcases D'.eq_empty_or_nonempty with h | h
    · refine ⟨0, funext fun e => ?_⟩
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x e) with h' | h'
      · simp [h']
      · exact absurd (mem_filter.2 ⟨e.2, e.2, h'⟩ : e.1 ∈ D')
          (by rw [← hD', h]; exact notMem_empty _)
    · refine ⟨1, funext fun e => ?_⟩
      have he : e.1 ∈ D' := (hmin D' heven hsubD h).symm ▸ e.2
      obtain ⟨-, he'⟩ := mem_filter.1 he
      obtain ⟨_, h'⟩ := he'
      simp [h']
  set tot : Matrix Unit W (ZMod 2) := Matrix.of fun _ _ => 1 with htot
  have hends : ∀ e ∈ D, S.ends e ⊆ W := fun e he u hu => by
    simp only [hW, mem_filter, mem_univ, true_and, degree, ne_eq, card_eq_zero]
    exact ne_empty_of_mem (mem_filter.2 ⟨he, hu⟩)
  have hrange : LinearMap.range A.mulVecLin ≤ LinearMap.ker tot.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      show tot * A = 0 from ?_, Matrix.zero_mulVec]
    ext _ e
    rw [Matrix.mul_apply]
    simp only [htot, A, Matrix.of_apply, one_mul, Matrix.zero_apply]
    rw [sum_coe_sort W (fun u => if u ∈ S.ends e.1 then (1 : ZMod 2) else 0), sum_ite_mem,
      inter_eq_right.2 (hends e.1 e.2), sum_const, S.card_ends]
    rfl
  obtain ⟨u, hu⟩ : W.Nonempty := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨u, hu⟩ := card_pos.1 (by rw [S.card_ends e]; decide : 0 < (S.ends e).card)
    exact ⟨u, hends e he hu⟩
  have htotrange : 0 < Module.finrank (ZMod 2) (LinearMap.range tot.mulVecLin) := by
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, Pi.single ⟨u, hu⟩ 1, rfl⟩, fun h => ?_⟩
    have := congrFun (congrArg Subtype.val h) ()
    simp [htot, Matrix.mulVec, dotProduct] at this
  have h1 := A.mulVecLin.finrank_range_add_finrank_ker
  have h2 := tot.mulVecLin.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_mono hrange
  have h4 := (Submodule.finrank_mono hker).trans (finrank_span_le_card ({1} : Set (D → ZMod 2)))
  simp only [Set.toFinset_singleton, card_singleton] at h4
  rw [Module.finrank_pi, Fintype.card_coe] at h1 h2
  have hle : D.card ≤ W.card := by omega
  -- The degrees on `W` are at least two and add up to twice the number of edges.
  have hsum : ∑ u ∈ W, S.degree D u = ∑ u ∈ W, 2 := by
    refine le_antisymm ?_ (sum_le_sum fun u hu => ?_)
    · rw [sum_const, smul_eq_mul]
      have : ∑ u ∈ W, S.degree D u = ∑ e ∈ D, ((W.filter (· ∈ S.ends e)).card) := by
        simp only [degree, card_filter]
        exact sum_comm
      rw [this, sum_congr rfl fun e he => ?_, sum_const, smul_eq_mul]
      · exact Nat.mul_le_mul_right 2 hle
      · rw [filter_mem_eq_inter, inter_eq_right.2 (hends e he), S.card_ends]
    · obtain ⟨k, hk⟩ := hD u
      have := (mem_filter.1 hu).2
      omega
  by_cases hv : v ∈ W
  · right
    refine ((sum_eq_sum_iff_of_le fun u hu => ?_).1 hsum.symm v hv).symm
    obtain ⟨k, hk⟩ := hD u
    have := (mem_filter.1 hu).2
    omega
  · left
    simpa [hW] using hv

/-- The cut of a connected set with connected complement is a simple cycle. -/
theorem degree_cut {X : Finset F} (hX : IsLinkedSet S.Adj X) (hY : IsLinkedSet S.Adj Xᶜ) (v : V) :
    S.degree (S.cut X) v = 0 ∨ S.degree (S.cut X) v = 2 :=
  S.degree_of_minimal (S.isEven_cut X) (fun _ hD h hne => S.cut_eq_of_isEven hX hY hD h hne) v

/-- If no edge of the cut of `X` is at `v`, the star of `v` lies in `X` or misses it. -/
theorem star_subset_or_disjoint {X : Finset F} {v : V} (h : S.degree (S.cut X) v = 0) :
    S.star v ⊆ X ∨ Disjoint (S.star v) X := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  rw [disjoint_iff_inter_eq_empty] at h2
  obtain ⟨a, ha, b, hb, e, hea, heb, hev⟩ := S.ring v (S.star v ∩ X) inter_subset_left
    (nonempty_iff_ne_empty.2 h2) (sdiff_nonempty.2 fun hsub => h1 fun w hw =>
      (mem_inter.1 (hsub hw)).2)
  obtain ⟨-, haX⟩ := mem_inter.1 ha
  obtain ⟨hb, hb'⟩ := mem_sdiff.1 hb
  have he := S.mem_cut_of_sides haX (fun hbX => hb' (mem_inter.2 ⟨hb, hbX⟩)) hea heb
  rw [degree, card_eq_zero] at h
  exact notMem_empty e (h ▸ mem_filter.2 ⟨he, hev⟩)

/-- Adding a triangle exchanges its sides in the cut. -/
theorem mem_cut_insert {X : Finset F} {x : F} (hx : x ∉ X) (e : E) :
    e ∈ S.cut (insert x X) ↔ ¬(e ∈ S.cut X ↔ e ∈ S.sides x) := by
  have h2 := S.card_filter_le_two (insert x X) e
  rw [mem_cut, mem_cut, filter_insert]
  rw [filter_insert] at h2
  by_cases he : e ∈ S.sides x
  · rw [if_pos he, card_insert_of_notMem fun h => hx (mem_filter.1 h).1] at h2 ⊢
    simp only [he, iff_true]
    omega
  · rw [if_neg he] at h2 ⊢
    simp [he]

/-- The next triangle of a sweep meets the boundary cycle either in one side, the vertex off it
being on no triangle swept so far, or in two sides, all other triangles at their common vertex
being swept. -/
theorem sweep_step {X : Finset F} {x : F} (hx : x ∉ X) (hxY : (insert x X)ᶜ.Nonempty)
    (hp : ∃ p ∈ X, S.Adj p x) (hX : IsLinkedSet S.Adj X) (hY : IsLinkedSet S.Adj Xᶜ)
    (hX' : IsLinkedSet S.Adj (insert x X)) (hY' : IsLinkedSet S.Adj (insert x X)ᶜ) :
    (∃ e, S.sides x ∩ S.cut X = {e} ∧
      ∀ r, x ∈ S.star r → r ∉ S.ends e → Disjoint (S.star r) X) ∨
    ∃ e e' r, e ≠ e' ∧ S.sides x ∩ S.cut X = {e, e'} ∧ r ∈ S.ends e ∧ r ∈ S.ends e' ∧
      S.star r ⊆ insert x X := by
  set D := S.sides x ∩ S.cut X with hD
  have hne : D.Nonempty := by
    obtain ⟨p, hpX, e, hep, hex⟩ := hp
    exact ⟨e, mem_inter.2 ⟨hex, S.mem_cut_of_sides hpX hx hep hex⟩⟩
  have hins := S.mem_cut_insert (X := X) hx
  have h3 : D.card ≠ 3 := fun h => by
    have hall : S.sides x ⊆ S.cut X := fun e he =>
      (mem_inter.1 (show e ∈ D from
        (eq_of_subset_of_card_le inter_subset_left (by rw [h, S.card_sides]) :
          D = S.sides x).symm ▸ he)).2
    have heven : S.IsEven (S.sides x) := fun v => by
      rcases S.sides_at x v with h | h <;> rw [degree, h] <;> decide
    have hcut := S.cut_eq_of_isEven hX hY heven hall
      (card_pos.1 (by rw [S.card_sides]; decide))
    have : S.cut (insert x X) = ∅ :=
      eq_empty_of_forall_notMem fun e he => (hins e).1 he (by rw [hcut])
    rcases S.eq_empty_or_univ_of_cut_eq_empty this with h' | h'
    · exact insert_ne_empty x X h'
    · simp [h'] at hxY
  have hle : D.card ≤ 3 := (card_le_card inter_subset_left).trans (S.card_sides x).le
  have hpos := hne.card_pos
  rcases (by omega : D.card = 1 ∨ D.card = 2) with h | h
  · left
    obtain ⟨e, he⟩ := card_eq_one.1 h
    refine ⟨e, he, fun r hr hre => ?_⟩
    rw [mem_star] at hr
    obtain ⟨g, hg, hrg⟩ := hr
    have hsr : ((S.sides x).filter (r ∈ S.ends ·)).card = 2 :=
      (S.sides_at x r).resolve_left (card_ne_zero.2 ⟨g, mem_filter.2 ⟨hg, hrg⟩⟩)
    have hsub : (S.sides x).filter (r ∈ S.ends ·) ⊆
        (S.cut (insert x X)).filter (r ∈ S.ends ·) := by
      intro f hf
      obtain ⟨hf, hrf⟩ := mem_filter.1 hf
      refine mem_filter.2 ⟨(hins f).2 fun hiff => ?_, hrf⟩
      have : f ∈ D := mem_inter.2 ⟨hf, hiff.2 hf⟩
      rw [he, mem_singleton] at this
      exact hre (this ▸ hrf)
    have heq := eq_of_subset_of_card_le hsub (by
      rw [hsr]
      rcases S.degree_cut hX' hY' r with h' | h' <;> rw [degree] at h' <;> omega)
    have hdeg : S.degree (S.cut X) r = 0 :=
        card_eq_zero.2 <| eq_empty_of_forall_notMem fun f hf => by
      obtain ⟨hfc, hrf⟩ := mem_filter.1 hf
      by_cases hfx : f ∈ S.sides x
      · have hfD : f ∈ D := mem_inter.2 ⟨hfx, hfc⟩
        rw [he, mem_singleton] at hfD
        exact hre (hfD ▸ hrf)
      · exact hfx (mem_filter.1 (heq ▸ mem_filter.2
          ⟨(hins f).2 fun hiff => hfx (hiff.1 hfc), hrf⟩)).1
    exact (S.star_subset_or_disjoint hdeg).resolve_left fun hsub' =>
      hx (hsub' (S.mem_star.2 ⟨g, hg, hrg⟩))
  · right
    obtain ⟨e, e', hee, he⟩ := card_eq_two.1 h
    have hmem : ∀ f ∈ D, f ∈ S.sides x ∧ f ∈ S.cut X := fun f hf => mem_inter.1 hf
    obtain ⟨hex, hec⟩ := hmem e (by simp [he])
    obtain ⟨hex', hec'⟩ := hmem e' (by simp [he])
    obtain ⟨r, hr, hr'⟩ := S.exists_common_end hex hex'
    refine ⟨e, e', r, hee, he, hr, hr', ?_⟩
    have hsub : ({e, e'} : Finset E) ⊆ (S.cut X).filter (r ∈ S.ends ·) := by
      simp [insert_subset_iff, hec, hec', hr, hr']
    have heq := eq_of_subset_of_card_le hsub (by
      rw [card_pair hee]
      rcases S.degree_cut hX hY r with h' | h' <;> rw [degree] at h' <;> omega)
    have hsx : ({e, e'} : Finset E) = (S.sides x).filter (r ∈ S.ends ·) :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff, hex, hex', hr, hr']) (by
        rw [card_pair hee]
        rcases S.sides_at x r with h' | h' <;> omega)
    have hdeg : S.degree (S.cut (insert x X)) r = 0 :=
      card_eq_zero.2 <| eq_empty_of_forall_notMem fun f hf => by
        obtain ⟨hfc, hrf⟩ := mem_filter.1 hf
        have hiff := (hins f).1 hfc
        have h1 : f ∈ S.sides x ↔ f ∈ ({e, e'} : Finset E) := by simp [hsx, hrf]
        have h2 : f ∈ S.cut X ↔ f ∈ ({e, e'} : Finset E) := by simp [heq, hrf]
        exact hiff (h2.trans h1.symm)
    refine (S.star_subset_or_disjoint hdeg).resolve_right fun hdis => ?_
    exact disjoint_left.1 hdis (S.mem_star.2 ⟨e, hex, hr⟩) (mem_insert_self _ _)

/-- Induction along a sweep of a sphere from the triangle `t₀` to all triangles but `t'`. A
vertex of `t'` is never inside the swept part. -/
theorem sweep_induction {t₀ t' : F} (hne : t₀ ≠ t') {Q : Finset F → Prop} (base : Q {t₀})
    (oneSide : ∀ X x e, t₀ ∈ X → t' ∉ insert x X → x ∉ X →
      (∀ v, S.degree (S.cut X) v = 0 ∨ S.degree (S.cut X) v = 2) →
      S.sides x ∩ S.cut X = {e} → (∀ r, x ∈ S.star r → r ∉ S.ends e → Disjoint (S.star r) X) →
        Q X → Q (insert x X))
    (twoSides : ∀ X x e e' r, t₀ ∈ X → t' ∉ insert x X → x ∉ X →
      (∀ v, S.degree (S.cut X) v = 0 ∨ S.degree (S.cut X) v = 2) →
      e ≠ e' → S.sides x ∩ S.cut X = {e, e'} → r ∈ S.ends e → r ∈ S.ends e' →
      S.star r ⊆ insert x X → t' ∉ S.star r → Q X → Q (insert x X)) :
    Q (univ.erase t') := by
  refine growth_induction S.isLinkedSet_erase hne base
    fun X x hs ht hx hxt hp hX hY hX' hY' hQ => ?_
  have ht' : t' ∉ insert x X := by simp [ht, hxt.symm]
  rcases S.sweep_step hx ⟨t', mem_compl.2 ht'⟩ hp hX hY hX' hY' with
    ⟨e, he, hr⟩ | ⟨e, e', r, hee, he, hr, hr', hsub⟩
  · exact oneSide X x e hs ht' hx (S.degree_cut hX hY) he hr hQ
  · exact twoSides X x e e' r hs ht' hx (S.degree_cut hX hY) hee he hr hr' hsub
      (fun h => ht' (hsub h)) hQ

end SpineCalculus.LinkSphere
