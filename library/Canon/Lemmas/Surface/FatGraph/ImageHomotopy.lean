/-
Edge paths with homotopic images in a space, and the growth of loops there.
-/
import Canon.Lemmas.Surface.FatGraph.WalkClass
import Canon.Lemmas.Surface.LoopGrowthTransfer
import Mathlib.Algebra.Order.Field.Basic

/-!
# Edge paths up to homotopy of their images

A map of the space of a fat graph to a space identifies more edge paths than backtracks do.  If a
power of a map of graphs, followed by this identification, multiplies costs of darts by at most
`r ^ K`, loops of the space grow at most like `r ^ n` under the map of the space covered by it.

* `Surface.FatGraph.ImageHomotopic`: edge paths with homotopic images.
* `Surface.FatGraph.ImageHomotopic.wordImage`: it is preserved by maps covered in the space.
* `Surface.FatGraph.loopGrowthLE_of_cost`: the upper bound on the growth of loops.
-/

noncomputable section

open unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map)

namespace Surface

namespace FatGraph

variable {G : FatGraph} {X : Type*} [TopologicalSpace X] {m : C(G.Space, X)}
  {u v w u' v' : G.Dart} {l l' l'' k k' : List G.Dart}

/-- Two edge paths between the same vertices whose images are homotopic relative to the ends. -/
def ImageHomotopic (m : C(G.Space, X)) (u v : G.Dart) (l l' : List G.Dart) : Prop :=
  ∃ (h : G.IsWalk u l v) (h' : G.IsWalk u l' v),
    (h.toPath.map m.continuous).Homotopic (h'.toPath.map m.continuous)

theorem IsWalk.imageHomotopic_of_pathEquiv (h : G.IsWalk u l v) (h' : G.IsWalk u l' v)
    (he : G.PathEquiv l l') : ImageHomotopic m u v l l' :=
  ⟨h, h', (h.homotopic_toPath h' he).map m⟩

theorem IsWalk.imageHomotopic (h : G.IsWalk u l v) : ImageHomotopic m u v l l :=
  ⟨h, h, Path.Homotopic.refl _⟩

namespace ImageHomotopic

theorem left (h : ImageHomotopic m u v l l') : G.IsWalk u l v := h.1

theorem right (h : ImageHomotopic m u v l l') : G.IsWalk u l' v := h.2.1

theorem symm (h : ImageHomotopic m u v l l') : ImageHomotopic m u v l' l :=
  ⟨h.right, h.left, h.2.2.symm⟩

theorem trans (h : ImageHomotopic m u v l l') (h' : ImageHomotopic m u v l' l'') :
    ImageHomotopic m u v l l'' :=
  ⟨h.left, h'.right, h.2.2.trans h'.2.2⟩

theorem append (h : ImageHomotopic m u v l l') (h' : ImageHomotopic m v w k k') :
    ImageHomotopic m u w (l ++ k) (l' ++ k') := by
  refine ⟨h.left.append h'.left, h.right.append h'.right, ?_⟩
  refine ((h.left.homotopic_toPath_append h'.left).map m).trans ?_
  refine Path.Homotopic.trans ?_ ((h.right.homotopic_toPath_append h'.right).map m).symm
  rw [Path.map_trans, Path.map_trans]
  exact h.2.2.hcomp h'.2.2

theorem congr_ends (h : ImageHomotopic m u v l l') (hu : G.SameVertex u' u)
    (hv : G.SameVertex v v') : ImageHomotopic m u' v' l l' := by
  refine ⟨(h.left.congr_start hu).congr_end hv, (h.right.congr_start hu).congr_end hv, ?_⟩
  refine (homotopic_of_forall fun t => ?_).trans ((Path.Homotopic.pathCast h.2.2
    (congrArg m hu.mk_zero_eq) (congrArg m hv.symm.mk_zero_eq)).trans
      (homotopic_of_forall fun t => ?_))
  · exact congrArg m (h.left.toPath_congr_start hu t)
  · exact congrArg m (h.right.toPath_congr_start hu t).symm

theorem revWalk (h : ImageHomotopic m u v l l') :
    ImageHomotopic m v u (G.revWalk l) (G.revWalk l') := by
  refine ⟨h.left.revWalk, h.right.revWalk, ?_⟩
  rw [h.left.toPath_revWalk, h.right.toPath_revWalk, ← Path.map_symm, ← Path.map_symm]
  exact h.2.2.symm₂

/-- Equal images are carried to equal images by a map which is covered in the space. -/
theorem wordImage {g : WalkMap G G} {F : C(G.Space, G.Space)} (hF : g.IsSpaceMap F)
    {ψ : C(X, X)} (H : (m.comp F).Homotopic (ψ.comp m)) (h : ImageHomotopic m u v l l') :
    ImageHomotopic m (g.base u) (g.base v) (g.wordImage l) (g.wordImage l') := by
  obtain ⟨J⟩ := H
  -- the image of a path is the transported path, moved along the tracks of the ends
  have key : ∀ {l : List G.Dart} (hl : G.IsWalk u l v),
      ((hl.toPath.map F.continuous).map m.continuous).Homotopic
        (((J.evalAt (Space.mk u 0)).trans
            ((hl.toPath.map m.continuous).map ψ.continuous)).trans
          (J.evalAt (Space.mk v 0)).symm) := by
    intro l hl
    have h0 : ((hl.toPath.map F.continuous).map m.continuous).Homotopic
        (hl.toPath.map (m.comp F).continuous) := homotopic_of_forall fun t => rfl
    have h1 : (hl.toPath.map (ψ.comp m).continuous).Homotopic
        ((hl.toPath.map m.continuous).map ψ.continuous) := homotopic_of_forall fun t => rfl
    have h2 : (((hl.toPath.map (m.comp F).continuous).trans (J.evalAt (Space.mk v 0))).trans
        (J.evalAt (Space.mk v 0)).symm).Homotopic (hl.toPath.map (m.comp F).continuous) :=
      Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
        (Path.Homotopic.trans ((Path.Homotopic.refl _).hcomp
          ⟨(Path.Homotopy.reflTransSymm _).symm⟩) ⟨Path.Homotopy.transRefl _⟩)
    exact h0.trans (h2.symm.trans (((homotopic_trans_evalAt J hl.toPath).trans
      ((Path.Homotopic.refl _).hcomp h1)).hcomp (Path.Homotopic.refl _)))
  have h1 : ((h.left.toPath.map F.continuous).map m.continuous).Homotopic
      ((h.right.toPath.map F.continuous).map m.continuous) :=
    ((key h.left).trans ((((Path.Homotopic.refl _).hcomp (h.2.2.map ψ))).hcomp
      (Path.Homotopic.refl _))).trans (key h.right).symm
  have h2 := ((h.left.homotopic_map_toPath hF).map m).symm.trans
    (h1.trans ((h.right.homotopic_map_toPath hF).map m))
  refine ⟨g.isWalk_wordImage h.left, g.isWalk_wordImage h.right, ?_⟩
  exact ((homotopic_of_forall fun t => rfl).trans (Path.Homotopic.pathCast h2
    (congrArg m (hF.map_vertex u)).symm (congrArg m (hF.map_vertex v)).symm)).trans
      (homotopic_of_forall fun t => rfl)

/-- The same for iterates. -/
theorem iterate {g : WalkMap G G} {F : C(G.Space, G.Space)} (hF : g.IsSpaceMap F)
    {ψ : C(X, X)} (H : (m.comp F).Homotopic (ψ.comp m)) (h : ImageHomotopic m u v l l') :
    ∀ n, ImageHomotopic m (g.base^[n] u) (g.base^[n] v) (g.wordImage^[n] l) (g.wordImage^[n] l')
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (h.iterate hF H n).wordImage hF H

end ImageHomotopic

theorem iterate_wordImage_append (g : WalkMap G G) (l l' : List G.Dart) :
    ∀ n, g.wordImage^[n] (l ++ l') = g.wordImage^[n] l ++ g.wordImage^[n] l'
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_wordImage_append g l l' n, WalkMap.wordImage_append]

theorem iterate_wordImage_nil (g : WalkMap G G) : ∀ n, g.wordImage^[n] [] = []
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', iterate_wordImage_nil g n]; rfl

theorem sameVertex_iterate_base (g : WalkMap G G) (h : G.SameVertex u v) :
    ∀ n, G.SameVertex (g.base^[n] u) (g.base^[n] v)
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact g.sameVertex_base (sameVertex_iterate_base g h n)

/-- **An upper bound on the growth of loops.** If the `K`-th image of every dart is homotopic in
the space to an edge path of cost at most `r ^ K` times that of the dart, loops grow at most like
`r ^ n`. -/
theorem loopGrowthLE_of_cost [PathConnectedSpace X] {g : WalkMap G G} {F : C(G.Space, G.Space)}
    (hF : g.IsSpaceMap F) {ψ : X ≃ₜ X} (H : (m.comp F).Homotopic ((ψ : C(X, X)).comp m))
    (hconn : ∀ d, ∃ l, G.IsWalk u l d) (hsurj : Function.Surjective (map m (Space.mk u 0)))
    {cost : G.Dart → ℝ} (hcost : ∀ d, 0 < cost d) {r : ℝ} (hr : 1 ≤ r) {K : ℕ} (hK0 : 0 < K)
    (hK : ∀ d, ∃ R, ImageHomotopic m (g.base^[K] d) (g.base^[K] (G.τ d)) (g.wordImage^[K] [d]) R ∧
      (R.map cost).sum ≤ r ^ K * cost d) : ψ.LoopGrowthLE r := by
  classical
  -- replace the images of the darts of a path one by one
  have hstep : ∀ (W : List G.Dart) (a b : G.Dart), G.IsWalk a W b →
      ∃ R, ImageHomotopic m (g.base^[K] a) (g.base^[K] b) (g.wordImage^[K] W) R ∧
        (R.map cost).sum ≤ r ^ K * (W.map cost).sum := by
    intro W
    induction W with
    | nil =>
      intro a b h
      refine ⟨[], ?_, by simp⟩
      rw [iterate_wordImage_nil]
      exact IsWalk.imageHomotopic (l := []) (sameVertex_iterate_base g h K)
    | cons d W ih =>
      intro a b h
      obtain ⟨R, hR, hRc⟩ := hK d
      obtain ⟨R', hR', hRc'⟩ := ih _ _ h.2
      refine ⟨R ++ R', ?_, ?_⟩
      · rw [← List.singleton_append, iterate_wordImage_append]
        exact (hR.congr_ends (sameVertex_iterate_base g h.1 K) (SameVertex.refl _ _)).append hR'
      · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, mul_add]
        exact add_le_add hRc hRc'
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ d, ((g.word d).map cost).sum ≤ M * cost d := by
    obtain ⟨M, hM⟩ := (Finset.univ.image fun d => ((g.word d).map cost).sum / cost d).bddAbove
    refine ⟨max M 1, le_max_right _ _, fun d => ?_⟩
    rw [← div_le_iff₀ (hcost d)]
    exact (hM (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ d)))).trans
      (le_max_left _ _)
  have hMimage : ∀ W : List G.Dart, ((g.wordImage W).map cost).sum ≤ M * (W.map cost).sum := by
    intro W
    induction W with
    | nil => simp [WalkMap.wordImage]
    | cons d W ih =>
      rw [WalkMap.wordImage, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, mul_add]
      exact add_le_add (hM d) ih
  have hnonneg : ∀ W : List G.Dart, 0 ≤ (W.map cost).sum := fun W =>
    List.sum_nonneg (by simp [fun d => (hcost d).le])
  have hall : ∀ (n : ℕ) (W : List G.Dart) (a b : G.Dart), G.IsWalk a W b →
      ∃ R, ImageHomotopic m (g.base^[n] a) (g.base^[n] b) (g.wordImage^[n] W) R ∧
        (R.map cost).sum ≤ M ^ K * r ^ n * (W.map cost).sum := by
    intro n W a b h
    obtain ⟨R, hR, hRc⟩ : ∃ R, ImageHomotopic m (g.base^[K * (n / K)] a) (g.base^[K * (n / K)] b)
        (g.wordImage^[K * (n / K)] W) R ∧ (R.map cost).sum ≤
          r ^ (K * (n / K)) * (W.map cost).sum := by
      generalize n / K = q
      induction q with
      | zero => exact ⟨W, h.imageHomotopic, by simp⟩
      | succ q ih =>
        obtain ⟨R, hR, hRc⟩ := ih
        obtain ⟨R', hR', hRc'⟩ := hstep R _ _ hR.right
        refine ⟨R', ?_, hRc'.trans ?_⟩
        · rw [show K * (q + 1) = K + K * q by ring, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_add_apply]
          exact (hR.iterate hF H K).trans hR'
        · rw [show K * (q + 1) = K + K * q by ring, pow_add, mul_assoc]
          exact mul_le_mul_of_nonneg_left hRc (pow_nonneg (zero_le_one.trans hr) K)
    have hpow : ∀ i, ((g.wordImage^[i] R).map cost).sum ≤ M ^ i * (R.map cost).sum := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (hMimage _).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hM1))
    refine ⟨g.wordImage^[n % K] R, ?_, (hpow _).trans ?_⟩
    · have := hR.iterate hF H (n % K)
      rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, Nat.mod_add_div] at this
    · calc M ^ (n % K) * (R.map cost).sum ≤
            M ^ K * (r ^ n * (W.map cost).sum) := by
            refine mul_le_mul (pow_le_pow_right₀ hM1 (Nat.mod_lt n hK0).le) (hRc.trans ?_)
              (hnonneg R) (pow_nonneg (zero_le_one.trans hM1) K)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (Nat.mul_div_le n K))
              (hnonneg W)
        _ = _ := by ring
  -- loops of the space are images of edge paths
  intro x p T hT a
  obtain ⟨q, hq⟩ : ∃ q, G.IsWalk (g.base u) q u :=
    let ⟨l, hl⟩ := hconn (g.base u)
    ⟨_, hl.revWalk⟩
  let t := PathConnectedSpace.somePath (m (Space.mk u 0)) x
  let k := (fundamentalGroupMulEquivOfPath t).toMonoidHom.comp (map m (Space.mk u 0))
  let Φ := (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (map (ψ : C(X, X)) x)
  let ω := (fundamentalGroupMulEquivOfPath
    (hq.toPath.cast (hF.map_vertex u) rfl)).toMonoidHom.comp (map F (Space.mk u 0))
  have hΦ : ∀ b, IsConj (Φ (k b)) (k (ω b)) := fun b =>
    FundamentalGroup.isConj_transport_map_of_homotopic H.symm
      (hq.toPath.cast (hF.map_vertex u) rfl) p t b
  obtain ⟨b, rfl⟩ : ∃ b, k b = a := by
    obtain ⟨b, hb⟩ := hsurj ((fundamentalGroupMulEquivOfPath t).symm a)
    exact ⟨b, by simp [k, hb]⟩
  obtain ⟨W, hW, rfl⟩ := exists_toClass_eq b
  have hiter : ∀ n, ∃ (Q : List G.Dart) (hQ : G.IsWalk (g.base^[n] u) Q u)
      (hWn : G.IsWalk (g.base^[n] u) (g.wordImage^[n] W) (g.base^[n] u)),
      ω^[n] hW.toClass = (hQ.revWalk.append (hWn.append hQ)).toClass := by
    intro n
    induction n with
    | zero =>
      exact ⟨[], isWalk_refl u, hW, IsWalk.toClass_congr _ _ (PathEquiv.of_eq (by simp))⟩
    | succ n ih =>
      obtain ⟨Q, hQ, hWn, hn⟩ := ih
      have hQ' : G.IsWalk (g.base^[n + 1] u) (g.wordImage Q ++ q) u := by
        rw [Function.iterate_succ_apply']
        exact (g.isWalk_wordImage hQ).append hq
      have hWn' : G.IsWalk (g.base^[n + 1] u) (g.wordImage^[n + 1] W) (g.base^[n + 1] u) := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact g.isWalk_wordImage hWn
      refine ⟨_, hQ', hWn', ?_⟩
      rw [Function.iterate_succ_apply', hn]
      refine ((hQ.revWalk.append (hWn.append hQ)).transport_map_toClass hF hq).trans
        (IsWalk.toClass_congr _ _ (PathEquiv.of_eq ?_))
      simp only [WalkMap.wordImage_append, WalkMap.wordImage_revWalk, revWalk_append,
        List.append_assoc, Function.iterate_succ_apply']
  obtain ⟨E, hE, hEl⟩ := exists_finset_toClass hconn
  obtain ⟨c, hc⟩ := Group.exists_conjLength_map_le k hE hT
  choose P hP using hconn
  set L := Finset.univ.sup fun d => (P d).length
  obtain ⟨κ, hκ, hκc⟩ : ∃ κ, 0 < κ ∧ ∀ d, κ ≤ cost d := by
    obtain ⟨e, -, he⟩ := Finset.exists_min_image Finset.univ cost ⟨u, Finset.mem_univ u⟩
    exact ⟨cost e, hcost e, fun d => he d (Finset.mem_univ d)⟩
  refine ⟨c * (M ^ K * (W.map cost).sum / κ + 2 * L + 1), fun n => ?_⟩
  obtain ⟨Q, hQ, hWn, hn⟩ := hiter n
  obtain ⟨R, hR, hRc⟩ := hall n W u u hW
  set d := g.base^[n] u
  let hV := (hP d).append (hR.right.append (hP d).revWalk)
  have hconj : IsConj (k hV.toClass) (k (ω^[n] hW.toClass)) := by
    have hS := hQ.revWalk.append (hR.right.append hQ)
    have h1 : k hS.toClass = k (ω^[n] hW.toClass) := by
      rw [hn]
      exact congrArg (fundamentalGroupMulEquivOfPath t) (Quotient.sound
        (hQ.revWalk.imageHomotopic.append (hR.append hQ.imageHomotopic)).2.2.symm)
    rw [← h1]
    refine k.map_isConj (isConj_iff.2 ⟨((hP d).append hQ).toClass, ?_⟩)
    rw [← IsWalk.toClass_revWalk, ← IsWalk.toClass_append, ← IsWalk.toClass_append]
    refine IsWalk.toClass_congr _ _ ?_
    simp only [revWalk_append, List.append_assoc]
    refine (PathEquiv.refl (G.revWalk Q)).append ?_
    have e := ((pathEquiv_revWalk_self (P d)).append (PathEquiv.refl R)).append
      ((pathEquiv_revWalk_self (P d)).append (PathEquiv.refl Q))
    simp only [List.append_assoc, List.nil_append] at e
    exact e
  have hlen : Group.conjLength (T : Set (FundamentalGroup X x)) (Φ^[n] (k hW.toClass)) ≤
      c * (R.length + 2 * L + 1) := by
    rw [Group.conjLength_eq_of_isConj ((MonoidHom.isConj_iterate k hΦ n _).trans hconj.symm)]
    refine (hc _).trans (Nat.mul_le_mul_left c ?_)
    obtain ⟨ls, hls, hprod, hlslen⟩ := hEl _ hV
    refine (Group.conjLength_le (fun s hs => .inl (hls s hs)) (hprod ▸ IsConj.refl _)).trans ?_
    have hL : (P d).length ≤ L := Finset.le_sup (f := fun d => (P d).length) (Finset.mem_univ d)
    simp only [List.length_append, length_revWalk] at hlslen
    omega
  have hR' : (R.length : ℝ) ≤ (R.map cost).sum / κ := by
    rw [le_div_iff₀ hκ]
    have h := List.card_nsmul_le_sum (R.map cost) κ (by simp [hκc])
    rwa [List.length_map, nsmul_eq_mul] at h
  have hrn : 1 ≤ r ^ n := one_le_pow₀ hr
  refine (Nat.cast_le.2 hlen).trans ?_
  push_cast
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg c)
  have h2 : (R.map cost).sum / κ ≤ M ^ K * (W.map cost).sum / κ * r ^ n := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hRc.trans_eq (by ring)) hκ.le
  rw [add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add (hR'.trans h2)
    (le_mul_of_one_le_right (by positivity) hrn)) hrn

end FatGraph

end Surface

end
