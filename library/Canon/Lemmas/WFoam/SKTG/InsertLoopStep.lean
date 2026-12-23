import Canon.Lemmas.WFoam.SKTG.InsertLoopFoam
import Canon.Lemmas.WFoam.SKTG.ClosingValue

/-!
# The step at a pair on the diagrams with the closed components cut open

Moving a pair behind the others, or joining the two edges at a pair when they are different,
sends slides across pairs to slides across pairs or to two writings of one diagram. So it is a
linear map of the diagrams with the closed components cut open, also on sums over directions and
on values.

## Main results

* `WFoamB.ArrowSpace.exists_openedPairStep`: the linear map.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG ChordRel
open IsFoamOf (toFoam)

namespace Diagram

variable {σ : Type}

/-- The new numbers of the ends after a step at a pair. -/
theorem pairPerm_spec {n₀ L p M j : ℕ} (hp : p < L) (hj : j < n₀ + 2 * (L + M)) :
    pairPerm n₀ L p M j < n₀ + 2 * (L + M) ∧
      ((j = n₀ + 2 * p ∨ j = n₀ + 2 * p + 1) ∨
        pairPerm n₀ L p M j < n₀ + 2 * (L + M) - 2) := by
  unfold pairPerm
  refine ⟨?_, ?_⟩ <;> split_ifs <;> omega

/-- Different ends get different new numbers. -/
theorem pairPerm_inj {n₀ L p M j j' : ℕ} (hp : p < L) (hj : j < n₀ + 2 * (L + M))
    (hj' : j' < n₀ + 2 * (L + M)) (h : pairPerm n₀ L p M j = pairPerm n₀ L p M j') : j = j' := by
  unfold pairPerm at h
  split_ifs at h <;> omega

/-- A pair keeps being one. -/
theorem pairPerm_pair {n₀ L p M k : ℕ} (hn : n₀ ≤ 2) (hn' : 0 < n₀) (hp : p < L) (h0 : 0 < k)
    (hk : k + 2 ≤ n₀ + 2 * (L + M)) (he : Even (n₀ + 2 * (L + M) - k)) :
    pairPerm n₀ L p M (k + 1) = pairPerm n₀ L p M k + 1 ∧ 0 < pairPerm n₀ L p M k ∧
      pairPerm n₀ L p M k + 2 ≤ n₀ + 2 * (L + M) ∧
      (k = n₀ + 2 * p ∨ pairPerm n₀ L p M k + 2 ≤ n₀ + 2 * (L + M) - 2) ∧
      Even (n₀ + 2 * (L + M) - pairPerm n₀ L p M k) := by
  rw [Nat.even_iff] at he ⊢
  unfold pairPerm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- **The step at a pair** acts on the diagrams with the closed components cut open. -/
theorem exists_openedPairStep {G : Diagram Unit} {n₀ L p M : ℕ} (direct : Bool) (hG : G.Valid)
    (hc : G.caps = 0) (he : G.ends = n₀ + 2 * (L + M)) (hl : G.loops = []) (h0 : 0 < n₀)
    (hn : n₀ ≤ 2) (hp : p < L) (hq : G.isOut (End.tangle (n₀ + 2 * p)) = true)
    (hq' : G.isOut (End.tangle (n₀ + 2 * p + 1)) = false)
    (harc : direct = false →
      (End.tangle (n₀ + 2 * p + 1), End.tangle (n₀ + 2 * p)) ∉ G.arcs) :
    ∃ U : Opened K →ₗ[K] Opened K,
      (∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges G D →
        U (toOpened K (of K true D)) = toOpened K (of K true
            ((pairClosing n₀ L p M G.vertices direct).finish
              (D.mapEnds (pairJoin (n₀ + 2 * p) direct)))) ∧
          ((pairClosing n₀ L p M G.vertices direct).finish
            (D.mapEnds (pairJoin (n₀ + 2 * p) direct))).Valid ∧
          U (toOpened K (mk K true (Orientation.orientSum K D))) =
            toOpened K (mk K true (Orientation.orientSum K
              ((pairClosing n₀ L p M G.vertices direct).finish
                (D.mapEnds (pairJoin (n₀ + 2 * p) direct)))))) ∧
      ∀ D : Diagram Bool, D.Valid → D.WenFree → SameEdges G D →
        ((pairClosing n₀ L p M G.vertices direct).finish
          (D.mapEnds (pairJoin (n₀ + 2 * p) direct))).Valid ∧
        ∀ (X : BoxValues K) (m : ℕ), U (toOpened K (value K true X D m)) =
          toOpened K (value K true X ((pairClosing n₀ L p M G.vertices direct).finish
            (D.mapEnds (pairJoin (n₀ + 2 * p) direct))) m) := by
  classical
  set q := n₀ + 2 * p with hqd
  set μ := pairJoin q direct with hμ
  set P := pairClosing n₀ L p M G.vertices direct with hP
  set N := n₀ + 2 * (L + M) with hN
  have hμfix : ∀ e, (∀ k, e ≠ End.tangle k) → μ e = e := fun e he => map_tangles_eq_self _ he
  have hμk : ∀ k, (direct = true ∨ k ≠ q + 1) → μ (End.tangle k) = End.tangle k := fun k hk =>
    congrArg End.tangle (if_neg fun h => by
      rcases hk with hk | hk
      · rw [hk] at h
        exact Bool.noConfusion h.1
      · exact hk h.2)
  have hμq : direct = false → μ (End.tangle (q + 1)) = End.tangle q := fun h =>
    congrArg End.tangle (if_pos ⟨h, rfl⟩)
  have hstop : End.tangle q ∈ G.stops := isOut_iff.1 hq
  have hstart : End.tangle (q + 1) ∈ G.starts := by
    obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1
      (hG.1.symm.subset (mem_skeletonEnds_tangle (show q + 1 < G.ends by omega)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hse
    rcases hse with hse | hse
    · exact List.mem_map.2 ⟨s, hs, hse.symm⟩
    · rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, hse.symm⟩)] at hq'
      cases hq'
  -- the ends that the step joins and keeps
  set rest : List ℕ := if direct then List.range N
    else List.range q ++ (List.range (N - q - 2)).map (· + (q + 2)) with hrest
  set R : List End := rest.map End.tangle ++ legsOf (List.range G.vertices.length) with hR
  have hfused : ∀ e ∈ P.fused, e = End.tangle q ∧ direct = false := fun e he => by
    cases direct <;> simp_all [pairClosing]
  have hrange : List.range N = List.range q ++ ([q, q + 1] ++
      (List.range (N - q - 2)).map (· + (q + 2))) := by
    have gen : ∀ a r : ℕ, List.range (a + (2 + r)) = List.range a ++ ([a, a + 1] ++
        (List.range r).map (· + (a + 2))) := fun a r => by
      rw [List.range_add, List.range_add, List.map_append, List.map_map]
      refine congrArg _ (congrArg₂ (· ++ ·) (by simp [List.range_succ]) ?_)
      exact List.map_congr_left fun j _ => by simp only [Function.comp_apply]; omega
    obtain ⟨r, hr⟩ : ∃ r, N = q + (2 + r) := ⟨N - q - 2, by omega⟩
    rw [show N - q - 2 = r by omega, hr, gen]
  have hlegs : (legsOf (List.range G.vertices.length)).map μ =
      legsOf (List.range G.vertices.length) := by
    refine (List.map_congr_left fun e he => hμfix e fun k h => ?_).trans (List.map_id' _)
    subst h
    simp only [legsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨v, -, e | e | e⟩ := he <;> exact Diagram.leg_ne_tangle _ _ _ e.symm
  have hE : (G.mapEnds μ).strandEnds.Perm (P.fused ++ P.fused ++ R) := by
    rw [strandEnds_mapEnds]
    refine (hG.1.map μ).trans ?_
    rw [skeletonEnds_eq, hc, he, skelEnds_eq_legsOf, List.map_append, hlegs, List.map_map, hR,
      ← List.append_assoc]
    refine List.Perm.append_right _ ?_
    cases hd : direct
    · subst hd
      simp only [hP, hrest, pairClosing, Bool.false_eq_true, if_false]
      rw [hrange, List.map_append, List.map_append, List.map_append, List.map_map]
      have key : ∀ l : List ℕ, (∀ j ∈ l, j ≠ q + 1) →
          l.map (μ ∘ End.tangle) = l.map End.tangle := fun l hl' =>
        List.map_congr_left fun j hj => hμk j (Or.inr (hl' j hj))
      rw [key _ (fun j hj => by have := List.mem_range.1 hj; omega),
        show List.map (μ ∘ End.tangle) [q, q + 1] = [End.tangle q, End.tangle q] by
          simp only [List.map_cons, List.map_nil, Function.comp_apply]
          rw [hμq rfl, hμk q (Or.inr (by omega))]]
      rw [List.map_map]
      rw [show List.map ((μ ∘ End.tangle) ∘ fun x => x + (q + 2)) (List.range (N - q - 2)) =
        List.map (End.tangle ∘ fun x => x + (q + 2)) (List.range (N - q - 2)) from
          List.map_congr_left fun j _ => hμk (j + (q + 2)) (Or.inr (by omega))]
      rw [List.perm_iff_count]
      intro z
      simp only [List.count_append, List.count_cons, List.count_nil, ← hqd]
      omega
    · subst hd
      simp only [hP, hrest, pairClosing, if_true, List.nil_append]
      exact List.Perm.of_eq (List.map_congr_left fun j _ => hμk j (Or.inl rfl))
  have hsd : ∀ e ∈ G.starts, e ∉ G.stops := fun e he' => HasSkeleton.not_mem_stops hG.1 he'
  have hready : P.Ready (G.mapEnds μ) := by
    refine ⟨?_, ?_, ?_, fun e hem => ?_⟩
    · rw [starts_mapEnds]
      refine nodup_map_of_moves (HasSkeleton.nodup_starts hG.1) (a := End.tangle (q + 1))
        fun e _ hne => ?_
      rcases e with k | ⟨v, l⟩ | c
      · cases hd : direct
        · by_cases hk : k = q + 1
          · subst hk
            exact ⟨rfl, fun h => hsd _ ((hμq hd) ▸ h : End.tangle q ∈ G.starts) hstop⟩
          · exact absurd (hμk k (Or.inr hk)) hne
        · exact absurd (hμk k (Or.inl hd)) hne
      · exact absurd rfl hne
      · exact absurd rfl hne
    · rw [stops_mapEnds]
      refine nodup_map_of_moves (HasSkeleton.nodup_stops hG.1) (a := End.tangle (q + 1))
        fun e hem hne => ?_
      rcases e with k | ⟨v, l⟩ | c
      · by_cases hk : k = q + 1
        · subst hk
          exact absurd hem (hsd _ hstart)
        · exact absurd (hμk k (Or.inr hk)) hne
      · exact absurd rfl hne
      · exact absurd rfl hne
    · cases direct <;> simp [hP, pairClosing]
    · obtain ⟨rfl, hd⟩ := hfused e hem
      rw [starts_mapEnds, stops_mapEnds]
      exact ⟨List.mem_map.2 ⟨_, hstart, hμq hd⟩,
        List.mem_map.2 ⟨_, hstop, hμk q (Or.inr (by omega))⟩⟩
  have hrestlt : ∀ j ∈ rest, j < N ∧ (direct = true ∨ (j ≠ q ∧ j ≠ q + 1)) := fun j hj => by
    cases direct
    · simp only [hrest, Bool.false_eq_true, if_false, List.mem_append, List.mem_map,
        List.mem_range] at hj
      rcases hj with hj | ⟨j, hj, rfl⟩ <;> exact ⟨by omega, Or.inr (by omega)⟩
    · simp only [hrest, if_true, List.mem_range] at hj
      exact ⟨hj, Or.inl rfl⟩
  have hRren : (R.map P.ren).Perm (skelEnds P.ends P.vertices.length 0) := by
    rw [skelEnds_eq_legsOf, hR, List.map_append, List.map_map]
    refine List.Perm.append ?_ (List.Perm.of_eq ?_)
    · rw [show P.ren ∘ End.tangle = End.tangle ∘ pairPerm n₀ L p M from rfl, ← List.map_map]
      refine List.Perm.map _ ?_
      have hnd : (rest.map (pairPerm n₀ L p M)).Nodup := by
        refine List.Nodup.map_on (fun j hj j' hj' h =>
          pairPerm_inj hp (hrestlt j hj).1 (hrestlt j' hj').1 h) ?_
        cases hd : direct
        · simp only [hrest, hd, Bool.false_eq_true, if_false]
          refine List.nodup_append.2 ⟨List.nodup_range,
            List.nodup_range.map (add_left_injective _), fun j hj j' hj' => ?_⟩
          obtain ⟨r, -, rfl⟩ := List.mem_map.1 hj'
          have := List.mem_range.1 hj
          omega
        · simp only [hrest, hd, if_true]
          exact List.nodup_range
      refine (hnd.subperm fun j hj => List.mem_range.2 ?_).perm_of_length_le (le_of_eq ?_)
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hj
        obtain ⟨hlt, hcase⟩ := hrestlt r hr
        have := pairPerm_spec (M := M) hp hlt
        cases direct
        · simp only [hP, pairClosing, Bool.false_eq_true, if_false]
          rcases hcase with h | h
          · exact Bool.noConfusion h
          · rcases this.2 with h' | h' <;> omega
        · simp only [hP, pairClosing, if_true]
          omega
      · cases direct
        · simp only [hP, hrest, pairClosing, Bool.false_eq_true, if_false, List.length_range,
            List.length_map, List.length_append]
          omega
        · simp [hP, hrest, pairClosing, hN]
    · refine (List.map_congr_left fun e he' => ?_).trans (List.map_id' _)
      refine map_tangles_eq_self _ fun k h => ?_
      subst h
      simp only [legsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he'
      obtain ⟨v, -, e | e | e⟩ := he' <;> exact Diagram.leg_ne_tangle _ _ _ e.symm
  have hmvμ : MovesTangles μ := movesTangles_map _
  have hmvP : MovesTangles P.ren := movesTangles_map _
  have hfusT : ∀ e ∈ P.fused, ∃ i, e = End.tangle i := fun e he' => ⟨q, (hfused e he').1⟩
  obtain ⟨Φ, hΦ⟩ := exists_closing_desc (K := K) hc μ P hready rfl hE hRren fun v l hv => by
    refine ⟨hμfix _ fun k => Diagram.leg_ne_tangle v l k, rfl, fun h => ?_, fun e _ h => ?_,
      fun e _ _ h => ?_⟩
    · exact Diagram.leg_ne_tangle v l q (hfused _ h).1
    · exact hmvμ.eq_of_apply (fun k => Diagram.leg_ne_tangle v l k) h
    · exact hmvP.eq_of_apply (fun k => Diagram.leg_ne_tangle v l k) h
  have hq0 : ∀ d d' : Diagram Unit, SameEdges d d' → (SameEdges G d' ↔ SameEdges G d) :=
    fun d d' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  obtain ⟨U, hU⟩ := exists_opened_desc (K := K) _ hq0 (toOpened K ∘ₗ Φ)
    fun D hD hw hDG k hk0 hk hev h1 h2 m hm => by
    have h3 := hDG.appendAt_bindMarks (End.tangle k) m
    set E := D.bindMarks (rmF m) with hE'
    have hva : (appendAt (End.tangle k) m E).Valid := valid_appendAt_bindMarks hD hw hm h1
    have hwa : (appendAt (End.tangle k) m E).WenFree :=
      wenFree_appendAt_bindMarks hw hm (End.tangle k)
    have hEs : E.HasSkeleton := StickShape.hasSkeleton_of_sameEdges (sameEdges_bindMarks _ D) hD.1
    have hEe : E.ends = N := h3.1.1.trans he
    have hDe : D.ends = N := hDG.1.trans he
    have e1 : E.isOut (End.tangle k) = true :=
      ((sameEdges_bindMarks (rmF m) D).isOut_eq _).trans h1
    have e2 : E.isOut (End.tangle (k + 1)) = false :=
      ((sameEdges_bindMarks (rmF m) D).isOut_eq _).trans h2
    have hvp := StickShape.valid_prependAt_of_appendAt hEs e1 e2 (by omega) hva
    obtain ⟨r1, v1⟩ := hΦ _ hva h3.2
    obtain ⟨r2, -⟩ := hΦ _ hvp (h3.1.trans (sameEdges_prependAt _ m E))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, r1, r2]
    have hES : ∀ e ∈ E.starts, e ∉ E.stops := fun e he' => HasSkeleton.not_mem_stops hEs he'
    have hk1 : End.tangle (k + 1) ∈ E.starts := by
      obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1
        (hEs.symm.subset (mem_skeletonEnds_tangle (show k + 1 < E.ends by omega)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hse
      rcases hse with hse | hse
      · exact List.mem_map.2 ⟨s, hs, hse.symm⟩
      · rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, hse.symm⟩)] at e2
        cases e2
    have hstk : End.tangle k ∈ E.stops := isOut_iff.1 e1
    have hqE : End.tangle q ∈ E.stops := h3.1.stops_perm.mem_iff.2 hstop
    -- only the start at `q + 1` moves, and it moves to a stop
    have hfix : ∀ v : End, v = End.tangle (q + 1) ∨ μ v = v := fun v => by
      rcases v with j | ⟨u, l⟩ | c
      · by_cases hj : j = q + 1
        · exact Or.inl (congrArg End.tangle hj)
        · exact Or.inr (hμk j (Or.inr hj))
      · exact Or.inr rfl
      · exact Or.inr rfl
    have hfixT : ∀ v ∈ E.stops, μ v = v := fun v hv =>
      (hfix v).resolve_left fun h => hsd _ hstart (h3.1.stops_perm.mem_iff.1 (h ▸ hv))
    have hto : μ (End.tangle (q + 1)) = End.tangle (q + 1) ∨
        μ (End.tangle (q + 1)) = End.tangle q := by
      cases hd : direct
      · exact Or.inr (hμq hd)
      · exact Or.inl (hμk _ (Or.inl hd))
    have m1 : (appendAt (End.tangle k) m E).mapEnds μ =
        appendAt (μ (End.tangle k)) m (E.mapEnds μ) :=
      mapEnds_appendAt (fun e he' heq => by rwa [hfixT e he', hfixT _ hstk] at heq) m
    have m2 : (prependAt (End.tangle (k + 1)) m E).mapEnds μ =
        prependAt (μ (End.tangle (k + 1))) m (E.mapEnds μ) :=
      mapEnds_prependAt (f := μ) (ε := End.tangle (k + 1)) (d := E) (fun e he' heq => by
        rcases hfix e with h1' | h1' <;> rcases hfix (End.tangle (k + 1)) with h2' | h2'
        · rw [h1', h2']
        · rw [h1', h2'] at heq
          rcases hto with h | h <;> rw [h] at heq
          · rw [h1', heq]
          · exact absurd (heq ▸ hqE) (hES _ hk1)
        · rw [h1', h2'] at heq
          rcases hto with h | h <;> rw [h] at heq
          · rw [heq, h2']
          · exact absurd (heq ▸ hqE) (hES _ he')
        · rwa [h1', h2'] at heq) m
    rw [m1] at v1 ⊢
    rw [m2]
    have hCr : P.Ready (E.mapEnds μ) := Closing.ready_of_sameEdges (h3.1.mapEnds μ) hready
    by_cases hcase : direct = false ∧ k = q
    · obtain ⟨hd, rfl⟩ := hcase
      rw [hμk q (Or.inr (by omega))] at v1 ⊢
      rw [hμq hd]
      have hfq : End.tangle q ∈ P.fused := by simp [hP, pairClosing, hd, ← hqd]
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ :=
        Closing.relisted_finish_appendAt_prependAt hCr hfq m
      have hlen : ∀ X : Diagram Unit, SameEdges G X → (P.finish (X.mapEnds μ)).loops = [] :=
        fun X hX => by
        show (P.fused.foldr fuse (X.mapEnds μ)).loops = []
        rw [show P.fused = [End.tangle q] by simp [hP, pairClosing, hd, ← hqd]]
        show (fuse (End.tangle q) (X.mapEnds μ)).loops = []
        rw [loops_fuse_of_not_mem fun h => harc hd (by
          obtain ⟨s, hs, hse⟩ := List.mem_map.1 h
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
          simp only [Prod.mk.injEq] at hse
          have hst : t.1 ∈ G.starts := hX.starts_perm.mem_iff.1 (List.mem_map_of_mem ht)
          have hsp : t.2.2 ∈ G.stops := hX.stops_perm.mem_iff.1 (List.mem_map_of_mem ht)
          have i1 : t.1 = End.tangle (q + 1) := by
            rcases h' : t.1 with j | ⟨u, l⟩ | c
            · rw [h'] at hse hst
              by_cases hj : j = q + 1
              · rw [hj]
                rfl
              · rw [show μ (Sum.inl j) = End.tangle j from hμk j (Or.inr hj)] at hse
                exact absurd hstop (hsd _ (hse.1 ▸ hst))
            · rw [h'] at hse
              exact absurd hse.1 fun h => by cases h
            · rw [h'] at hse
              exact absurd hse.1 fun h => by cases h
          have i2 : t.2.2 = End.tangle q := by
            rcases h' : t.2.2 with j | ⟨u, l⟩ | c
            · rw [h'] at hse hsp
              rw [show μ (Sum.inl j) = End.tangle j from
                hμk j (Or.inr fun hj => hsd _ hstart (hj ▸ hsp))] at hse
              exact hse.2
            · rw [h'] at hse
              exact absurd hse.2 fun h => by cases h
            · rw [h'] at hse
              exact absurd hse.2 fun h => by cases h
          exact hX.2.2.2.1.mem_iff.1 (List.mem_map.2 ⟨t, ht, by rw [i1, i2]⟩))]
        exact List.length_eq_zero_iff.1 (hX.2.2.2.2.trans (by rw [hl]; rfl))
      have hvp' := (hΦ _ hvp (h3.1.trans (sameEdges_prependAt _ m E))).2
      rw [m2, hμq hd] at hvp'
      refine congrArg (toOpened K) (of_eq_of_same K true v1 hvp'
        ⟨a1, a2, a3, a4, a5, List.Perm.of_eq ?_⟩)
      have q1 := hlen _ h3.2
      have q2 := hlen _ (h3.1.trans (sameEdges_prependAt (End.tangle (q + 1)) m E))
      rw [m1, hμk q (Or.inr (by omega))] at q1
      rw [m2, hμq hd] at q2
      rw [q1, q2]
    · have hkk : direct = true ∨ (k ≠ q ∧ k + 1 ≠ q + 1) := by
        cases direct
        · exact Or.inr ⟨fun h => hcase ⟨rfl, h⟩, fun h => hcase ⟨rfl, by omega⟩⟩
        · exact Or.inl rfl
      have hkne : k ≠ q + 1 := fun h => by
        rw [← h, (h3.1.isOut_eq _).symm.trans e1] at hq'
        exact absurd hq' (by decide)
      rw [hμk k (Or.inr hkne), hμk (k + 1) (hkk.imp_right fun h => h.2)] at *
      obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ :=
        pairPerm_pair (L := L) (M := M) hn h0 hp hk0 (by omega) (by rwa [hDe] at hev)
      have hstay : ∀ j, j < N → (direct = true ∨ (j ≠ q)) →
          P.Stays (End.tangle j) (E.mapEnds μ) := fun j hjN hj => by
        refine ⟨fun h => ?_, fun e hem hef heq => ?_⟩
        · obtain ⟨h, hd⟩ := hfused _ h
          rcases hj with hj | hj
          · rw [hj] at hd
            cases hd
          · exact hj (ChordRel.tangle_inj.1 h)
        · have hmem : e ∈ ((G.mapEnds μ).strandEnds) :=
            (h3.1.mapEnds μ).strandEnds_perm.mem_iff.1 ((List.mem_append.1 hem).elim
              mem_strandEnds_of_mem_starts mem_strandEnds_of_mem_stops)
          have := hE.subset hmem
          simp only [List.mem_append, hR, List.mem_map] at this
          rcases this with (h | h) | ⟨r, hr, rfl⟩ | h
          · exact absurd h hef
          · exact absurd h hef
          · exact congrArg End.tangle (pairPerm_inj hp (hrestlt r hr).1 hjN
              (ChordRel.tangle_inj.1 heq))
          · simp only [legsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
            obtain ⟨v, -, h | h | h⟩ := h <;> subst h <;> cases heq
      have hisoμ : ∀ j, (direct = true ∨ j ≠ q + 1) → (direct = true ∨ j ≠ q) →
          (E.mapEnds μ).isOut (End.tangle j) = E.isOut (End.tangle j) := fun j hj hjq => by
        rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, stops_mapEnds, List.mem_map]
        refine ⟨fun ⟨v, hv, hve⟩ => ?_, fun h => ⟨_, h, hμk j hj⟩⟩
        have hvG : v ∈ G.stops := h3.1.stops_perm.mem_iff.1 hv
        rcases v with r | ⟨u, l⟩ | c
        · rw [show μ (Sum.inl r) = End.tangle r from
            hμk r (Or.inr fun hr => hsd _ hstart (hr ▸ hvG))] at hve
          exact hve ▸ hv
        · cases hve
        · cases hve
      have hwf : (P.finish (appendAt (End.tangle k) m (E.mapEnds μ))).WenFree := fun h => by
        rw [← m1] at h
        exact hwa (marks_mapEnds' μ _ ▸ (P.marks_finish_perm _).subset h)
      refine toOpened_slide_finish hCr (hstay k (by omega) (hkk.imp_right fun h => h.1))
        (hstay (k + 1) (by omega) (hkk.imp_right fun _ hkq => ?_))
        (k' := pairPerm n₀ L p M k) rfl (congrArg End.tangle hp1)
        ((hisoμ k (Or.inr hkne) (hkk.imp_right fun h => h.1)).trans e1)
        ((hisoμ (k + 1) (hkk.imp_right fun h => h.2) (Or.inr fun h => ?_)).trans e2) hp2 ?_ ?_
        v1 hwf
      · rw [← hkq, (h3.1.isOut_eq _).symm.trans e2] at hq
        exact absurd hq (by decide)
      · rw [← h, (h3.1.isOut_eq _).symm.trans e2] at hq
        exact absurd hq (by decide)
      · cases hd : direct
        · simp only [hP, pairClosing, hd, Bool.false_eq_true, if_false]
          rcases hkk with h | h
          · rw [hd] at h; cases h
          · omega
        · simp only [hP, pairClosing, hd, if_true]
          omega
      · rw [Nat.even_iff] at hp5 ⊢
        cases hd : direct <;> simp only [hP, pairClosing, hd, if_true, Bool.false_eq_true,
          if_false] <;> omega
  refine ⟨U, fun D hD hw hs => ⟨?_, (hΦ D hD hs).2, ?_⟩, fun D hD hw hs => ?_⟩
  · rw [hU D hw hs, LinearMap.comp_apply, (hΦ D hD hs).1]
  · refine (map_orientSum_eq hD hw (f := U ∘ₗ toOpened K) (g := toOpened K ∘ₗ Φ)
      fun Y _ hYw hY => ?_).trans (congrArg (toOpened K) (map_orientSum_closing hΦ hD hs))
    exact hU Y hYw (hs.trans hY)
  · have hv := fun X => map_value_closing hΦ hmvμ hmvP hfusT hready rfl X hD hs
    refine ⟨(hv ⟨fun _ => 1, fun _ _ _ _ => 1, fun _ => 1⟩).1, fun X m => ?_⟩
    refine (map_value_eq X hD hw m (f := U ∘ₗ toOpened K) (g := toOpened K ∘ₗ Φ)
      fun Y _ hYw hY => ?_).trans (congrArg (toOpened K) ((hv X).2 m))
    exact hU Y hYw (hs.trans hY)

end ArrowSpace

end WFoamB
