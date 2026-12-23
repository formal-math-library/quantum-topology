/-
The growth of an efficient fat map is at most the growth of the loops of its mapping class.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Track
import Canon.Lemmas.Surface.FatGraph.Represents
import Canon.Lemmas.Surface.FatGraph.WalkClass
import Canon.Lemmas.Surface.LoopGrowthTransfer
import Canon.Lemmas.FundamentalGroup.GreatCircle

/-!
# Loops grow at least like an efficient fat map

A track which returns to its first dart is a closed edge path without backtracks, and so are its
images, whose lengths grow like the powers of the growth.  As edge paths without backtracks are
the shortest in their free homotopy classes, the loops of the surface grow at least as fast.

* `Surface.FatGraph.length_le_of_conj`: cyclically reduced edge paths are shortest.
* `Surface.FatGraph.FatMap.GluingData.exists_closedTrack`: a closed track.
* `Surface.FatGraph.FatMap.GluingData.growth_le_of_loopGrowthLE`: the bound.
-/

noncomputable section

open unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map)
open scoped Manifold

namespace Surface

namespace FatGraph

variable {G : FatGraph} {u v : G.Dart} {l m z : List G.Dart}

theorem length_reduce_le (l : List G.Dart) : (G.reduce l).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [reduce_cons, List.length_cons]
    cases h : G.reduce l with
    | nil => simp [push]
    | cons b k =>
      rw [h, List.length_cons] at ih
      rw [push]
      split_ifs
      · omega
      · simp only [List.length_cons]
        omega

/-- An edge path without backtracks is shortest in its class. -/
theorem IsReduced.length_le (hl : G.IsReduced l) (h : G.PathEquiv l m) :
    l.length ≤ m.length := by
  rw [← hl.reduce_eq, pathEquiv_iff.1 h]
  exact length_reduce_le m

/-- A cyclically reduced edge path is shortest among its conjugates. -/
theorem length_le_of_conj (hl : G.IsReduced (l ++ l))
    (h : G.PathEquiv l (z ++ m ++ G.revWalk z)) : l.length ≤ m.length := by
  let pow : List G.Dart → ℕ → List G.Dart := fun k j => (List.replicate j k).flatten
  have hpow : ∀ j, G.PathEquiv (pow l j) (z ++ pow m j ++ G.revWalk z) := by
    intro j
    induction j with
    | zero => simpa [pow] using (pathEquiv_self_revWalk z).symm
    | succ j ih =>
      have e := ((PathEquiv.refl (z ++ m)).append (pathEquiv_revWalk_self z)).append
        (PathEquiv.refl (pow m j ++ G.revWalk z))
      have := (h.append ih).trans (by simpa only [List.append_assoc, List.nil_append] using e)
      simpa [pow, List.replicate_succ, List.append_assoc] using this
  have hred : ∀ j, G.IsReduced (pow l j) := by
    intro j
    induction j with
    | zero => exact List.IsChain.nil
    | succ j ih =>
      cases j with
      | zero => simpa [pow] using (isReduced_append_iff.1 hl).1
      | succ j =>
        rcases eq_or_ne l [] with rfl | hne
        · simp [pow, IsReduced]
        have hs : ∀ i, pow l (i + 1) = l ++ pow l i := fun i => by simp [pow, List.replicate_succ]
        rw [hs] at ih
        rw [hs, hs, ← List.append_assoc]
        exact List.IsChain.append_overlap hl ih hne
  have hlen := (hred (2 * z.length + 1)).length_le (hpow _)
  have hmul : ∀ (k : List G.Dart) j, (pow k j).length = j * k.length := fun k j => by
    simp [pow, List.length_flatten]
  simp only [List.length_append, hmul, length_revWalk] at hlen
  nlinarith

namespace FatMap.GluingData

variable {g : FatMap G G} (D : g.GluingData)

include D in
theorem nonempty_dart : Nonempty G.Dart := by
  by_contra h
  have := not_nonempty_iff.1 h
  refine absurd D.one_lt_growth (not_lt.2 ?_)
  have huniv : {r | g.GrowthLE r} = Set.univ := Set.eq_univ_of_forall fun r =>
    ⟨fun _ => 1, ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim⟩
  rw [FatMap.growth, huniv, Real.sInf_univ]
  exact zero_le_one

theorem imageTrack_ne_nil {T : List (G.Dart × ℕ)} (hT : T ≠ []) : g.imageTrack T ≠ [] := by
  obtain ⟨e, T, rfl⟩ := List.exists_cons_of_ne_nil hT
  simp [imageTrack, imageBlock]

theorem iterate_imageTrack_ne_nil {T : List (G.Dart × ℕ)} (hT : T ≠ []) :
    ∀ n, g.imageTrack^[n] T ≠ []
  | 0 => hT
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact imageTrack_ne_nil (iterate_imageTrack_ne_nil hT n)

/-- Some track comes back to its first dart. -/
theorem exists_closedTrack : ∃ c, c ≠ [] ∧ D.IsTrack (c ++ c) := by
  classical
  obtain ⟨a⟩ := D.nonempty_dart
  obtain ⟨r, hr⟩ := D.exists_pos a
  set W := ∑ d, D.w d
  have hW : ∀ d, D.w d ≤ W := fun d =>
    Finset.single_le_sum (fun x _ => (D.isLength_w.1 x).le) (Finset.mem_univ d)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (Fintype.card G.Dart * W / D.w (G.τ a)) D.one_lt_growth
  set T := g.imageTrack^[n] [(a, r)] with hTdef
  have hT : D.IsTrack T := (isTrack_singleton (e := (a, r)) hr).iterate n
  have hsum := D.sum_iterate [(a, r)] n
  have hlt : Fintype.card G.Dart < T.length := by
    have h1 : (T.map fun e => D.w (G.τ e.1)).sum ≤ T.length * W := by
      refine (List.sum_le_card_nsmul _ W fun x hx => ?_).trans (by simp)
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      exact hW _
    rw [div_lt_iff₀ (D.isLength_w.1 _)] at hn
    have h2 : (Fintype.card G.Dart : ℝ) * W < T.length * W := by
      simp only [← hTdef, List.map_singleton, List.sum_singleton] at hsum
      linarith
    exact_mod_cast lt_of_mul_lt_mul_right h2 ((D.isLength_w.1 a).le.trans (hW a))
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin T.length => (T[(i : ℕ)]'i.2).1) (by simpa using hlt)
  wlog hlt' : (i : ℕ) < j generalizing i j
  · exact this j i hne.symm hij.symm (by
      have := Fin.val_ne_of_ne hne
      omega)
  have hj := j.2
  refine ⟨(T.take j).drop i, by simp; omega, ?_⟩
  have hc : D.IsTrack ((T.take j).drop i) := by
    have hp : D.IsTrack (T.take j) :=
      IsTrack.of_append_left (T' := T.drop j) (by rwa [List.take_append_drop])
    exact IsTrack.of_append_right (T := (T.take j).take i) (by rwa [List.take_append_drop])
  refine ⟨fun e he => hc.1 e ((List.mem_append.1 he).elim id id),
    List.isChain_append.2 ⟨hc.2, hc.2, fun x hx y hy => ?_⟩⟩
  have hlen : ((T.take j).drop i).length = j - i := by simp
  rw [List.getLast?_eq_getElem?, hlen, List.getElem?_drop,
    List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at hx
  rw [List.head?_drop, List.getElem?_take_of_lt hlt', List.getElem?_eq_getElem (by omega)] at hy
  rw [← Option.some.inj hx, ← Option.some.inj hy, hij]
  have := List.isChain_iff_getElem.1 hT.2 (i + (j - i - 1)) (by omega)
  rw [this]
  congr 3
  omega

variable {D} {c : List (G.Dart × ℕ)}

theorem IsTrack.iterate_closed (h : D.IsTrack (c ++ c)) (n : ℕ) :
    D.IsTrack (g.imageTrack^[n] c ++ g.imageTrack^[n] c) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← imageTrack_append]
    exact ih.image

theorem IsTrack.mateDart_getLast (h : D.IsTrack (c ++ c)) (hne : c ≠ []) :
    G.mateDart (c.getLast hne) = G.τ (c.head hne).1 :=
  (List.isChain_append.1 h.2).2.2 _ (List.getLast_mem_getLast? hne) _
    (List.head_mem_head? hne)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S}

/-- **An efficient representative is slowest.** If a fat map with gluing data represents the class
of a homeomorphism whose loops grow at most like `r ^ n`, its growth is at most `r`. -/
theorem growth_le_of_loopGrowthLE [PathConnectedSpace S] {f : HomeoMod o (∅ : Set S)}
    (hg : Represents g f) (D : g.GluingData) (φ : homeoGroup o (∅ : Set S))
    (hφ : (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f) {r : ℝ}
    (h : φ.1.LoopGrowthLE r) : g.growth ≤ r := by
  classical
  obtain ⟨θ, φ₀, gb, F, hφ₀, hgb, -, hF, hH⟩ := hg
  have hiso : ContinuousMap.Homotopic (φ.1 : C(S, S)) (φ₀.1 : C(S, S)) := by
    obtain ⟨J⟩ := HomeoMod.mk_eq_mk_iff.1 (hφ.trans hφ₀.symm)
    exact ⟨J.toHomotopy⟩
  obtain ⟨r₀, hr₀, hr₀'⟩ := G.blowUp.exists_retraction
  let e : C(G.blowUp.Space, S) := (θ : C(_, _)).comp G.blowUp.toThickening
  let R : C(S, G.blowUp.Space) := r₀.comp (θ.symm : C(_, _))
  have hRe : R.comp e = ContinuousMap.id _ := by
    rw [← hr₀]
    exact ContinuousMap.ext fun z => congrArg r₀ (θ.symm_apply_apply _)
  have : PathConnectedSpace G.blowUp.Space := Function.Surjective.pathConnectedSpace
    (fun z => ⟨e z, congrFun (congrArg DFunLike.coe hRe) z⟩) R.continuous
  obtain ⟨c, hc0, hc⟩ := D.exists_closedTrack
  let u : G.blowUp.Dart := .inl (G.τ (c.head hc0).1)
  have hconn : ∀ d, ∃ l, G.blowUp.IsWalk u l d := fun d =>
    let ⟨l, hl, _⟩ := exists_walk_homotopic
      (PathConnectedSpace.somePath (Space.mk u 0) (Space.mk d 0))
    ⟨l, hl⟩
  obtain ⟨q, hq⟩ : ∃ q, G.blowUp.IsWalk (gb.base u) q u :=
    let ⟨l, hl⟩ := hconn (gb.base u)
    ⟨_, hl.revWalk⟩
  -- the action on closed edge paths
  let ω := (fundamentalGroupMulEquivOfPath
    (hq.toPath.cast (hF.map_vertex u) rfl)).toMonoidHom.comp (map F (Space.mk u 0))
  have hstart : G.blowUp.IsWalk u (G.trackWord c) u := by
    have := (hc.of_append_left).isWalk hc0
    rwa [hc.mateDart_getLast hc0] at this
  have hiter : ∀ n, ∃ (W P : List G.blowUp.Dart) (hW : G.blowUp.IsWalk u W u),
      hW.toClass = ω^[n] hstart.toClass ∧ G.blowUp.PathEquiv W
        (P ++ G.trackWord (g.imageTrack^[n] c) ++ G.blowUp.revWalk P) := by
    intro n
    induction n with
    | zero => exact ⟨_, [], hstart, rfl, PathEquiv.of_eq (by simp)⟩
    | succ n ih =>
      obtain ⟨W, P, hW, hWc, hWP⟩ := ih
      have hn := hc.iterate_closed n
      have hne := iterate_imageTrack_ne_nil (g := g) hc0 n
      have himg := (hn.of_append_left).pathEquiv_wordImage hgb hne
      rw [hn.mateDart_getLast hne, ← g.revWalk_junction_rep,
        ← Function.iterate_succ_apply' g.imageTrack] at himg
      refine ⟨_, G.blowUp.revWalk q ++ gb.wordImage P ++ g.junction
          (g.first (rep G (G.τ ((g.imageTrack^[n] c).head hne).1)))
          (g.first (G.τ ((g.imageTrack^[n] c).head hne).1)),
        hq.revWalk.append ((gb.isWalk_wordImage hW).append hq), ?_, ?_⟩
      · rw [Function.iterate_succ_apply', ← hWc]
        exact (hW.transport_map_toClass hF hq).symm
      · have h1 := (gb.pathEquiv_wordImage hWP).trans (PathEquiv.of_eq (by
          rw [WalkMap.wordImage_append, WalkMap.wordImage_append, WalkMap.wordImage_revWalk]))
        have h2 := h1.trans (((PathEquiv.refl _).append himg).append (PathEquiv.refl _))
        refine ((PathEquiv.refl _).append (h2.append (PathEquiv.refl q))).trans
          (PathEquiv.of_eq ?_)
        simp only [revWalk_append, revWalk_revWalk, List.append_assoc]
  -- the fundamental group of the surface
  let x : S := e (Space.mk u 0)
  have hfg : Group.FG (FundamentalGroup S x) := by
    obtain ⟨E, hE, -⟩ := exists_finset_toClass hconn
    have : Group.FG (FundamentalGroup G.blowUp.Space (Space.mk u 0)) := ⟨E, hE⟩
    let he : ContinuousMap.HomotopyEquiv G.blowUp.Space S :=
      { toFun := e
        invFun := R
        left_inv := by rw [hRe]
        right_inv := by
          have hθ : ((θ : C(_, _)).comp
              ((G.blowUp.toThickening.comp r₀).comp (θ.symm : C(_, _)))).Homotopic
              (ContinuousMap.id S) := by
            refine ((ContinuousMap.Homotopic.refl _).comp
              (hr₀'.comp (ContinuousMap.Homotopic.refl _))).trans ?_
            rw [show ((θ : C(G.blowUp.Thickening, S)).comp
              ((ContinuousMap.id _).comp (θ.symm : C(S, G.blowUp.Thickening)))) =
              ContinuousMap.id S from ContinuousMap.ext θ.apply_symm_apply]
          exact hθ }
    exact Group.fg_of_surjective
      (f := (FundamentalGroup.mulEquivOfHomotopyEquiv he (Space.mk u 0)).toMonoidHom)
      (MulEquiv.surjective _)
  -- reading loops of the surface on the graph
  have hx : R x = Space.mk u 0 := congrFun (congrArg DFunLike.coe hRe) _
  let k := (fundamentalGroupMulEquivOfPath
    ((Path.refl (Space.mk u 0)).cast hx rfl)).toMonoidHom.comp (map R x)
  have hk : ∀ b, k (map e (Space.mk u 0) b) = b := by
    intro b
    have key : ∀ (j : C(G.blowUp.Space, G.blowUp.Space)) (_ : j = ContinuousMap.id _)
        (hj : j (Space.mk u 0) = Space.mk u 0), fundamentalGroupMulEquivOfPath
          ((Path.refl (Space.mk u 0)).cast hj rfl) (map j (Space.mk u 0) b) = b := by
      rintro j rfl hj
      rw [FundamentalGroup.map_id_apply]
      exact FundamentalGroup.fundamentalGroupMulEquivOfPath_refl b
    refine Eq.trans ?_ (key (R.comp e) hRe hx)
    rw [FundamentalGroup.map_comp_apply R e _ b]
    rfl
  let Φ := (fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (φ.1 x) x)).toMonoidHom.comp (map (φ.1 : C(S, S)) x)
  have hΦ : ∀ b, IsConj (Φ (map e (Space.mk u 0) b)) (map e (Space.mk u 0) (ω b)) := by
    intro b
    have hF' : ((φ.1 : C(S, S)).comp e).Homotopic (e.comp F) :=
      (hiso.comp (ContinuousMap.Homotopic.refl e)).trans hH.symm
    have := FundamentalGroup.isConj_transport_map_of_homotopic hF'
      (hq.toPath.cast (hF.map_vertex u) rfl) (PathConnectedSpace.somePath (φ.1 x) x)
      (Path.refl x) b
    rwa [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at this
  obtain ⟨T, hT⟩ := hfg.out
  have hshort : ∀ s, ∃ (l : List G.blowUp.Dart) (hl : G.blowUp.IsWalk u l u),
      hl.toClass = k s := fun s => exists_toClass_eq _
  choose lk hlk hlkc using hshort
  set L := (T ∪ T.image fun s => s⁻¹).sup fun s => (lk s).length
  obtain ⟨C, hC⟩ := h x (PathConnectedSpace.somePath (φ.1 x) x) T hT
    (map e (Space.mk u 0) hstart.toClass)
  -- the images of the closed track are short
  set W₀ := ∑ d, D.w d
  set s₀ := (c.map fun e => D.w (G.τ e.1)).sum
  have hW₀ : ∀ d, D.w d ≤ W₀ := fun d =>
    Finset.single_le_sum (fun x _ => (D.isLength_w.1 x).le) (Finset.mem_univ d)
  have hs₀ : 0 < s₀ := List.sum_pos _ (fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact D.isLength_w.1 _) (by simpa using hc0)
  have hbound : ∀ n : ℕ, g.growth ^ n * s₀ ≤ W₀ * L * C * r ^ n := by
    intro n
    obtain ⟨ls, hlen, hls, hconj⟩ := Group.exists_conjLength_eq hT (Φ^[n] (map e _ hstart.toClass))
    have h1 := k.map_isConj (hconj.trans (MonoidHom.isConj_iterate _ hΦ n hstart.toClass))
    rw [hk, map_list_prod] at h1
    obtain ⟨m, hm, hmc, hmlen⟩ := exists_toClass_list_prod (L := L) (ls.map k) fun b hb => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
      refine ⟨lk s, hlk s, hlkc s, Finset.le_sup (f := fun s => (lk s).length) ?_⟩
      rcases hls s hs with h' | h'
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h', inv_inv s⟩)
    obtain ⟨W, P, hW, hWc, hWP⟩ := hiter n
    rw [← hmc, ← hWc] at h1
    obtain ⟨z, -, hz⟩ := hm.exists_conj_of_isConj hW h1
    have hT' := hc.iterate_closed n
    have hle : (G.trackWord (g.imageTrack^[n] c)).length ≤ m.length := by
      refine length_le_of_conj (z := G.blowUp.revWalk P ++ z)
        (by rw [← trackWord_append]; exact hT'.isReduced) ?_
      have a := pathEquiv_revWalk_self P
      have b := (a.append (PathEquiv.refl (G.trackWord (g.imageTrack^[n] c)))).append a
      simp only [List.append_assoc, List.nil_append, List.append_nil] at b
      refine b.symm.trans (PathEquiv.trans ?_ ((((PathEquiv.refl (G.blowUp.revWalk P)).append
        hz).append (PathEquiv.refl P)).trans (PathEquiv.of_eq ?_)))
      · have := ((PathEquiv.refl (G.blowUp.revWalk P)).append hWP.symm).append (PathEquiv.refl P)
        simpa only [List.append_assoc] using this
      · simp only [revWalk_append, revWalk_revWalk, List.append_assoc]
    have hunb : (g.imageTrack^[n] c).length ≤ (G.trackWord (g.imageTrack^[n] c)).length := by
      have e1 := congrArg List.length (unblow_trackWord (g.imageTrack^[n] c))
      rw [List.length_map] at e1
      exact e1 ▸ List.length_filterMap_le _ _
    have h2 : ((g.imageTrack^[n] c).map fun e => D.w (G.τ e.1)).sum ≤
        (g.imageTrack^[n] c).length * W₀ := by
      refine (List.sum_le_card_nsmul _ W₀ fun y hy => ?_).trans (by simp)
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
      exact hW₀ _
    rw [D.sum_iterate] at h2
    rw [List.length_map] at hmlen
    have h3 : ((g.imageTrack^[n] c).length : ℝ) ≤ L * (ls.length : ℝ) := by
      exact_mod_cast hunb.trans (hle.trans hmlen)
    have h4 : (ls.length : ℝ) ≤ C * r ^ n := hlen ▸ hC n
    have hW0 : 0 ≤ W₀ := Finset.sum_nonneg fun x _ => (D.isLength_w.1 x).le
    calc g.growth ^ n * s₀ ≤ (g.imageTrack^[n] c).length * W₀ := h2
      _ ≤ L * (C * r ^ n) * W₀ := mul_le_mul_of_nonneg_right
          (h3.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))) hW0
      _ = _ := by ring
  -- compare the growths
  have hg1 := D.one_lt_growth
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt 0 r with hr | hr
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < s₀ / (|W₀ * L * C| + 1) by positivity)
      ((div_lt_one (zero_lt_one.trans hg1)).2 hlt : r / g.growth < 1)
    have hgn : 0 < g.growth ^ n := pow_pos (zero_lt_one.trans hg1) n
    rw [div_pow, div_lt_div_iff₀ hgn (by positivity)] at hn
    have := hbound n
    nlinarith [le_abs_self (W₀ * L * C), pow_nonneg hr n]
  · have h0 := hbound 0
    have h1 := hbound 1
    simp only [pow_zero, one_mul, mul_one, pow_one] at h0 h1
    nlinarith

end FatMap.GluingData

end FatGraph

end Surface

end
