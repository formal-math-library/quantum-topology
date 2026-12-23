/-
Homotopic edge paths of a fat graph differ by backtracks.
-/
import Canon.Lemmas.Surface.FatGraph.CoveringTree
import Canon.Lemmas.Surface.FatGraph.SpaceMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Edge paths are faithful

* `Surface.FatGraph.IsWalk.exists_lift`: edge paths lifted to the covering.
* `Surface.FatGraph.IsWalk.pathEquiv_iff_homotopicRel`: edge paths are homotopic relative to
  their ends exactly when they differ by backtracks.
* `Surface.FatGraph.exists_conj_of_freeHomotopy`: freely homotopic closed edge paths are
  conjugate by an edge path up to backtracks.
* `Surface.FatGraph.eq_rotate_of_conj`: conjugate cyclically reduced paths differ by a rotation.
-/

noncomputable section

open unitInterval

namespace Surface

namespace FatGraph

variable {G : FatGraph} {u v a : G.Dart} {l m : List G.Dart}

/-- The reduced word seen from the end of the path `l` with the word `s` at its start. -/
def endWord (l : List G.Dart) (s : G.ReducedWord) : G.ReducedWord :=
  ⟨G.reduce (G.revWalk l ++ s.1), isReduced_reduce _⟩

theorem endWord_cons (a : G.Dart) (l : List G.Dart) (s : G.ReducedWord) :
    endWord (a :: l) s = endWord l (pushEquiv (G.τ a) s) :=
  Subtype.ext <| pathEquiv_iff.1 <| by
    rw [revWalk_cons, List.append_assoc]
    exact (PathEquiv.refl _).append (pathEquiv_push (G.τ a) s.1)

/-- An edge path lifts to the covering, ending at the reversed path with the starting word. -/
theorem IsWalk.exists_lift (h : G.IsWalk u l v) (s : G.ReducedWord) :
    ∃ Γ : C(ℝ, G.Cover), (∀ x, Cover.proj (Γ x) = G.pathPoint u l x) ∧
      (∀ x ≤ 0, Γ x = Cover.mk s u 0) ∧
      ∀ x, (l.length : ℝ) ≤ x → Γ x = Cover.mk (endWord l s) v 0 := by
  induction l generalizing u s with
  | nil =>
    refine ⟨ContinuousMap.const ℝ (Cover.mk s u 0), fun x => ?_, fun x _ => rfl, fun x _ => ?_⟩
    · rw [pathPoint_nil]
      rfl
    · have hs : endWord [] s = s := Subtype.ext (by simpa [endWord] using s.2.reduce_eq)
      rw [hs]
      exact Cover.mk_sameVertex s h
  | cons a l ih =>
    obtain ⟨Γ, hproj, hleft, hright⟩ := ih h.2 (pushEquiv (G.τ a) s)
    have hone : Cover.mk s a 1 = Cover.mk (pushEquiv (G.τ a) s) (G.τ a) 0 := by
      rw [Cover.mk_rev s a 1, symm_one]
    refine ⟨⟨fun x => if x ≤ 1 then Cover.mk s a (Set.projIcc 0 1 zero_le_one x) else Γ (x - 1),
      ?_⟩, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · refine Continuous.if_le ((Cover.continuous_mk s a).comp continuous_projIcc)
        (Γ.continuous.comp (by fun_prop)) continuous_id continuous_const fun x hx => ?_
      change x = 1 at hx
      subst hx
      rw [hleft _ (by norm_num), Set.projIcc_right]
      exact hone
    · simp only [ContinuousMap.coe_mk]
      split_ifs with hx
      · exact (h.pathPoint_cons_of_le hx).symm
      · rw [hproj, h.pathPoint_cons_of_ge (le_of_not_ge hx)]
    · simp only [ContinuousMap.coe_mk, if_pos (hx.trans zero_le_one)]
      rw [Set.projIcc_of_le_left zero_le_one hx]
      exact (Cover.mk_sameVertex s h.1).symm
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hx
      have hl : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
      rw [endWord_cons]
      simp only [ContinuousMap.coe_mk]
      split_ifs with hx1
      · have hxe : x = 1 := le_antisymm hx1 (by linarith)
        subst hxe
        have h0 : (l.length : ℝ) ≤ 0 := by linarith
        rw [← hright 0 h0, hleft 0 le_rfl, Set.projIcc_right]
        exact hone
      · exact hright _ (by linarith)

/-- The lift of the map of an edge path. -/
theorem IsWalk.exists_liftMap (h : G.IsWalk u l v) (s : G.ReducedWord) :
    ∃ Γ : C(I, G.Cover), Cover.proj ∘ Γ = h.toMap ∧ Γ 0 = Cover.mk s u 0 ∧
      Γ 1 = Cover.mk (endWord l s) v 0 := by
  obtain ⟨Γ, hproj, hleft, hright⟩ := h.exists_lift s
  refine ⟨Γ.comp ⟨fun t : I => (l.length : ℝ) * t, by fun_prop⟩, funext fun t => hproj _,
    hleft _ (by simp), hright _ (by simp)⟩

theorem IsWalk.toMap_zero (h : G.IsWalk u l v) : h.toMap 0 = Space.mk u 0 := by
  rw [h.toMap_apply]
  exact h.pathPoint_of_le (by simp)

theorem IsWalk.toMap_one (h : G.IsWalk u l v) : h.toMap 1 = Space.mk v 0 := by
  rw [h.toMap_apply]
  exact h.pathPoint_of_ge (by simp)

/-- **Faithfulness.** Edge paths which are homotopic relative to their ends differ by
backtracks. -/
theorem IsWalk.pathEquiv_of_homotopicRel (h : G.IsWalk u l v) (h' : G.IsWalk u m v)
    (hh : h.toMap.HomotopicRel h'.toMap {0, 1}) : G.PathEquiv l m := by
  let s : G.ReducedWord := ⟨[], List.IsChain.nil⟩
  have cov : IsCoveringMap (Cover.proj : G.Cover → G.Space) := Cover.isCoveringMap_proj
  obtain ⟨Γ, hΓ, hΓ0, hΓ1⟩ := h.exists_liftMap s
  obtain ⟨Δ, hΔ, hΔ0, hΔ1⟩ := h'.exists_liftMap s
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hh (Cover.mk s u 0) h.toMap_zero
    h'.toMap_zero
  rw [← (cov.eq_liftPath_iff' h.toMap_zero).2 ⟨hΓ, hΓ0⟩,
    ← (cov.eq_liftPath_iff' h'.toMap_zero).2 ⟨hΔ, hΔ0⟩, hΓ1, hΔ1] at key
  have e := congrArg Subtype.val (Cover.mk_injective v key)
  simp only [endWord, s, List.append_nil] at e
  simpa using (pathEquiv_iff.2 e).revWalk

/-- Edge paths are homotopic relative to their ends exactly when they differ by backtracks. -/
theorem IsWalk.pathEquiv_iff_homotopicRel (h : G.IsWalk u l v) (h' : G.IsWalk u m v) :
    G.PathEquiv l m ↔ h.toMap.HomotopicRel h'.toMap {0, 1} :=
  ⟨h.homotopicRel_of_pathEquiv h', h.pathEquiv_of_homotopicRel h'⟩

/-! ### Closed paths -/

/-- The points of the covering whose word is an edge path to the vertex of `u`. -/
def Cover.IsRooted (u : G.Dart) : G.Cover → Prop :=
  Quot.lift (fun p => G.IsWalk p.2.1 p.1.1 u) <| by
    rintro _ _ (⟨s, d, t⟩ | ⟨s, d⟩)
    · refine propext ⟨fun h => ?_, fun h => ?_⟩
      · refine IsWalk.push ⟨SameVertex.refl G _, ?_⟩
        rwa [G.τ_τ]
      · have := IsWalk.push (a := d) (l := (pushEquiv (G.τ d) s).1) ⟨SameVertex.refl G _, h⟩
        have e : G.push d (pushEquiv (G.τ d) s).1 = s.1 :=
          congrArg Subtype.val (pushEquiv_pushEquiv_τ d s)
        rwa [e] at this
    · exact propext ⟨IsWalk.congr_start (sameVertex_σ d).symm,
        IsWalk.congr_start (sameVertex_σ d)⟩

theorem Cover.isClopen_isRooted (u : G.Dart) : IsClopen {z : G.Cover | Cover.IsRooted u z} := by
  have h : IsClopen (Quot.mk G.CoverGlue ⁻¹' {z : G.Cover | Cover.IsRooted u z}) :=
    (isClopen_discrete {q : G.ReducedWord × G.Dart | G.IsWalk q.2 q.1.1 u}).preimage
      (by fun_prop : Continuous fun p : G.ReducedWord × G.Dart × I => (p.1, p.2.1))
  exact ⟨isQuotientMap_quot_mk.isClosed_preimage.1 h.1,
    isQuotientMap_quot_mk.isOpen_preimage.1 h.2⟩

/-- Freely homotopic closed edge paths are conjugate by an edge path, up to backtracks. -/
theorem exists_conj_of_freeHomotopy (h : G.IsWalk u l u) (h' : G.IsWalk v m v)
    (K : C(I × I, G.Space)) (h0 : ∀ t, K (0, t) = h.toMap t) (h1 : ∀ t, K (1, t) = h'.toMap t)
    (hper : ∀ s, K (s, 0) = K (s, 1)) :
    ∃ w, G.IsWalk v w u ∧ G.PathEquiv m (w ++ l ++ G.revWalk w) := by
  let s₀ : G.ReducedWord := ⟨[], List.IsChain.nil⟩
  have cov : IsCoveringMap (Cover.proj : G.Cover → G.Space) := Cover.isCoveringMap_proj
  obtain ⟨Γ₀, hΓ₀, hΓ₀0, hΓ₀1⟩ := h.exists_liftMap s₀
  have hK : ∀ t, K (0, t) = Cover.proj (Γ₀ t) := fun t => (h0 t).trans (congrFun hΓ₀ t).symm
  set L := cov.liftHomotopy K Γ₀ hK
  have hL : ∀ p, Cover.proj (L p) = K p := fun p => congrFun (cov.liftHomotopy_lifts K Γ₀ hK) p
  have hL0 : ∀ t, L (0, t) = Γ₀ t := cov.liftHomotopy_zero K Γ₀ hK
  -- the two sides differ by the automorphism of the path `l`
  have hside : (fun x : I => L (x, 1)) = fun x => Cover.deck (G.revWalk l) (L (x, 0)) := by
    refine cov.eq_of_comp_eq (L.continuous.comp (by fun_prop))
      ((Cover.deck _).continuous.comp (L.continuous.comp (by fun_prop)))
      (funext fun x => ?_) 0 ?_
    · change Cover.proj (L (x, 1)) = Cover.proj (Cover.deck _ (L (x, 0)))
      rw [Cover.proj_deck, hL, hL, hper]
    · rw [hL0, hL0, hΓ₀0, hΓ₀1, Cover.deck_mk]
      congr 1
      exact Subtype.ext (by simp [endWord, Cover.appendWord, s₀])
  -- the word at the start of the second path
  obtain ⟨w, hw⟩ : ∃ w, L (1, 0) = Cover.mk w v 0 := by
    have hp : Cover.proj (L (1, 0)) = Space.mk v 0 := by rw [hL, h1, h'.toMap_zero]
    generalize L (1, 0) = z at hp
    induction z using Quot.ind with
    | mk p =>
      obtain ⟨e, he⟩ := Cover.exists_equiv_of_mk_eq (p := p.2) (q := (v, (0 : I))) hp
      exact ⟨e p.1, he p.1⟩
  have hroot : Cover.IsRooted u (Cover.mk w v 0) := by
    have hcl := (Cover.isClopen_isRooted u).preimage
      (L.continuous.comp (by fun_prop : Continuous fun x : I => (x, (0 : I))))
    have h00 : Cover.IsRooted u (L (0, 0)) := by
      rw [hL0, hΓ₀0]
      exact isWalk_refl u
    have := hcl.eq_univ ⟨0, h00⟩ |>.symm.subset (Set.mem_univ (1 : I))
    change Cover.IsRooted u (L (1, 0)) at this
    rwa [hw] at this
  obtain ⟨Δ, hΔ, hΔ0, hΔ1⟩ := h'.exists_liftMap w
  have hb : (fun t : I => L (1, t)) = Δ := by
    refine cov.eq_of_comp_eq (L.continuous.comp (by fun_prop)) Δ.continuous
      (funext fun t => ?_) 0 (hw.trans hΔ0.symm)
    change Cover.proj (L (1, t)) = (Cover.proj ∘ Δ) t
    rw [hΔ, hL, h1]
  have key : Cover.mk (endWord m w) v 0 = Cover.mk (Cover.appendWord (G.revWalk l) w) v 0 := by
    rw [← hΔ1, ← congrFun hb 1, congrFun hside 1, hw, Cover.deck_mk]
  have e : G.PathEquiv (G.revWalk m ++ w.1) (w.1 ++ G.revWalk l) :=
    pathEquiv_iff.2 (congrArg Subtype.val (Cover.mk_injective v key))
  refine ⟨w.1, hroot, ?_⟩
  have e' : G.PathEquiv (G.revWalk w.1 ++ m) (l ++ G.revWalk w.1) := by simpa using e.revWalk
  have e'' := (PathEquiv.refl w.1).append e'
  have hc := (pathEquiv_self_revWalk w.1).append (PathEquiv.refl m)
  simp only [List.append_assoc, List.nil_append] at e'' hc ⊢
  exact hc.symm.trans e''

/-! ### Rotations -/

theorem isReduced_append_iff {l m : List G.Dart} :
    G.IsReduced (l ++ m) ↔ G.IsReduced l ∧ G.IsReduced m ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ m.head?, y ≠ G.τ x :=
  List.isChain_append

theorem isReduced_rotate_one (h : G.IsReduced ((a :: l) ++ (a :: l))) :
    G.IsReduced ((l ++ [a]) ++ (l ++ [a])) := by
  have h3 : G.IsReduced ((a :: l) ++ (a :: l) ++ (a :: l)) :=
    List.IsChain.append_overlap h h (List.cons_ne_nil a l)
  have e : (a :: l) ++ (a :: l) ++ (a :: l) = [a] ++ ((l ++ [a]) ++ (l ++ [a])) ++ l := by simp
  rw [e] at h3
  exact (isReduced_append_iff.1 (isReduced_append_iff.1 h3).1).2.1

theorem isReduced_rotate (h : G.IsReduced (l ++ l)) (n : ℕ) :
    G.IsReduced (l.rotate n ++ l.rotate n) := by
  induction n generalizing l with
  | zero => simpa using h
  | succ n ih =>
    cases l with
    | nil => simpa using h
    | cons b l =>
      rw [List.rotate_cons_succ]
      exact ih (isReduced_rotate_one h)

theorem IsReduced.revWalk {l : List G.Dart} (h : G.IsReduced l) : G.IsReduced (G.revWalk l) := by
  rw [IsReduced, FatGraph.revWalk, List.isChain_map, List.isChain_reverse]
  exact h.imp fun x y hxy hyx => hxy (by rw [G.τ_τ] at hyx; exact hyx.symm)

/-- Conjugate cyclically reduced paths differ by a rotation. -/
theorem eq_rotate_of_conj {w : List G.Dart} (hl : G.IsReduced (l ++ l))
    (hm : G.IsReduced (m ++ m)) (h : G.PathEquiv l (w ++ m ++ G.revWalk w)) :
    ∃ n, l = m.rotate n := by
  induction hn : w.length using Nat.strong_induction_on generalizing w m with
  | _ k ih =>
  subst hn
  have hl' : G.IsReduced l := (isReduced_append_iff.1 hl).1
  by_cases hm0 : m = []
  · subst hm0
    refine ⟨0, ?_⟩
    rw [List.append_nil] at h
    simpa using (h.trans (pathEquiv_self_revWalk w)).eq_of_isReduced hl' List.IsChain.nil
  by_cases hwr : G.IsReduced w
  swap
  · -- shorten the conjugating path first
    have hlt : (G.reduce w).length < w.length := by
      by_contra hge
      refine hwr ?_
      have hred := reflTransGen_cancels_reduce w
      rcases hred.cases_head with he | ⟨x, hx, hx'⟩
      · exact he ▸ isReduced_reduce w
      · have hle : ∀ p q, Relation.ReflTransGen G.Cancels p q → q.length ≤ p.length := by
          intro p q hpq
          induction hpq with
          | refl => exact le_rfl
          | tail _ hc hi =>
            obtain ⟨p', q', c⟩ := hc
            simp only [List.length_append, List.length_cons] at hi ⊢
            omega
        have hxl : x.length < w.length := by
          obtain ⟨p', q', c⟩ := hx
          simp
        exact absurd ((hle _ _ hx').trans_lt hxl) hge
    exact ih _ hlt (w := G.reduce w) hm (h.trans (((pathEquiv_reduce w).append
      (PathEquiv.refl m)).append (pathEquiv_reduce w).revWalk)) rfl
  rcases eq_or_ne w [] with rfl | hw
  · exact ⟨0, by simpa using h.eq_of_isReduced hl' (by simpa using (isReduced_append_iff.1 hm).1)⟩
  obtain ⟨w', a, rfl⟩ : ∃ w' a, w = w' ++ [a] :=
    ⟨w.dropLast, w.getLast hw, (List.dropLast_append_getLast hw).symm⟩
  by_cases h₁ : m.head? = some (G.τ a)
  · -- the path starts by running back along the conjugating path
    obtain ⟨m', rfl⟩ : ∃ m', m = G.τ a :: m' := by
      cases m with
      | nil => simp at h₁
      | cons b m' => exact ⟨m', by simpa using h₁⟩
    have e : G.PathEquiv ((w' ++ [a]) ++ (G.τ a :: m') ++ G.revWalk (w' ++ [a]))
        (w' ++ (m' ++ [G.τ a]) ++ G.revWalk w') := by
      have := ((PathEquiv.refl w').append ((Cancels.intro [] (m' ++ [G.τ a]) a).pathEquiv)).append
        (PathEquiv.refl (G.revWalk w'))
      simpa [List.append_assoc] using this
    obtain ⟨n, hn'⟩ := ih w'.length (by simp) (isReduced_rotate_one hm) (h.trans e) rfl
    exact ⟨n + 1, by rw [List.rotate_cons_succ]; exact hn'⟩
  by_cases h₂ : m.getLast? = some a
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' ++ [a] := List.getLast?_eq_some_iff.1 h₂
    have hrot : (m' ++ [a]).rotate m'.length = a :: m' := by
      rw [List.rotate_append_length_eq]
      rfl
    have e : G.PathEquiv ((w' ++ [a]) ++ (m' ++ [a]) ++ G.revWalk (w' ++ [a]))
        (w' ++ (a :: m') ++ G.revWalk w') := by
      have := ((PathEquiv.refl (w' ++ [a] ++ m')).append
        ((Cancels.intro [] [] a).pathEquiv)).append (PathEquiv.refl (G.revWalk w'))
      simpa [List.append_assoc] using this
    obtain ⟨n, hn'⟩ := ih w'.length (by simp) (hrot ▸ isReduced_rotate hm m'.length :
      G.IsReduced ((a :: m') ++ (a :: m'))) (h.trans e) rfl
    exact ⟨m'.length + n, by rw [← List.rotate_rotate, hrot]; exact hn'⟩
  -- no cancellation, so the conjugate is no cyclically reduced path
  exfalso
  have hmid : G.IsReduced ((w' ++ [a]) ++ m ++ G.revWalk (w' ++ [a])) := by
    refine isReduced_append_iff.2 ⟨isReduced_append_iff.2 ⟨hwr, (isReduced_append_iff.1 hm).1,
      fun x hx y hy => ?_⟩, hwr.revWalk, fun x hx y hy => ?_⟩
    · obtain rfl : a = x := by simpa using hx
      intro hxy
      exact h₁ (by rw [← hxy]; exact hy)
    · obtain rfl : G.τ a = y := by simpa using hy
      intro hxy
      refine h₂ ?_
      rw [List.getLast?_append_of_ne_nil _ hm0] at hx
      rwa [show a = x by simpa [G.τ_τ] using congrArg G.τ hxy]
  have he := h.eq_of_isReduced hl' hmid
  obtain ⟨b, q, hq⟩ : ∃ b q, w' ++ [a] = b :: q := List.exists_cons_of_ne_nil (by simp)
  refine (isReduced_append_iff.1 hl).2.2 (G.τ b) ?_ b ?_ (G.τ_τ b).symm
  · rw [he, hq, show b :: q ++ m ++ G.revWalk (b :: q) =
      b :: q ++ m ++ G.revWalk q ++ [G.τ b] by simp, List.getLast?_concat]
    rfl
  · rw [he, hq]
    simp

end FatGraph

end Surface

end
