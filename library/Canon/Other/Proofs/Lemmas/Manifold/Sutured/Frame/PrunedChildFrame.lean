import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChildFrame
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.SideBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PruneMap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Screen
import Canon.Other.Proofs.Lemmas.Topology.BandMerge

/-!
# Frames of children without negative pieces

Let a frame be transversal to a sheet, without being in position. At small widths a child has a
frame with the pieces of discs in it that reach a core or cross the new sutures at least twice: the
others have pockets, which separate their two sides, so leaving them out merges two different
regions each time.

## Main results

* `Canon.Sutured.Frame.IsTransversal.eventually_exists_prunedFrame`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

omit [SigmaCompactSpace N] in
/-- A piece with a pocket may be filled in: with a band about it the open cuts off the discs stay
simply connected. -/
private theorem simplyConnected_insert [LocallyConnectedSpace N] (hφ : P.IsSheet φ) {ε : ℝ}
    {U E B : Set N} (hU : IsOpen U) (hUcut : U ⊆ P.openCut φ)
    {z : N} {s σ : ℝ} {R : Set N} (hR : F.IsPocket φ z s σ R)
    (hUK : Disjoint U (F.openPiece φ z)) (hEK : E ⊆ F.openPiece φ z)
    (hUoff : ∀ y ∈ U, y ∉ E) (hBo : IsOpen B) (hBs : IsSimplyConnected B)
    (hB : ∀ y ∈ B, 0 < P.cutHeight φ ε y ∧ ((F.disc y).im = 0 → y ∈ E))
    (hBU : ∀ y ∈ B, (F.disc y).im ≠ 0 → y ∈ U)
    (hhalf : ∀ t : ℝ, t ≠ 0 → IsPathConnected (B ∩ {y | 0 < t * (F.disc y).im}))
    (hsc : ∀ x ∈ U, IsSimplyConnected (connectedComponentIn U x)) {x : N} (hx : x ∈ U ∪ B) :
    IsSimplyConnected (connectedComponentIn (U ∪ B) x) := by
  have him : Continuous fun y => (F.disc y).im :=
    Complex.continuous_im.comp F.contMDiff.continuous
  -- the band crosses the piece
  obtain ⟨p, hpB, hp0⟩ : ∃ p ∈ B, (F.disc p).im = 0 := by
    obtain ⟨a, ha, ha'⟩ := (hhalf 1 one_ne_zero).nonempty
    obtain ⟨b, hb, hb'⟩ := (hhalf (-1) (by norm_num)).nonempty
    simp only [mem_ofPred_eq, one_mul, neg_mul, Left.neg_pos_iff] at ha' hb'
    obtain ⟨p, hp, h0⟩ := hBs.isPathConnected.isConnected.isPreconnected.intermediate_value hb ha
      him.continuousOn ⟨le_of_lt hb', le_of_lt ha'⟩
    exact ⟨p, hp, h0⟩
  have hpE : p ∈ E := (hB p hpB).2 hp0
  -- next to it one half is in the pocket and the other is not
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) p) := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) p
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra! h
      exact F.regular p (F.openPiece_subset φ z (hEK hpE)).1 (ContinuousLinearMap.ext h)
    exact fun (t : ℝ) => ⟨(t / L v) • v, show L ((t / L v) • v) = t by simp [hv]⟩
  obtain ⟨W, -, hpW, hWsub, himg, -, -⟩ := exists_submersion_box
    (Complex.imCLM.contMDiff.comp F.contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im)
    hsurj
    (inter_mem (hBo.mem_nhds hpB) (hR.eventually_near hφ.contMDiff.continuous (hEK hpE)))
  have hpick : ∀ t : ℝ, t ≠ 0 → ∃ w ∈ B ∩ {y | 0 < t * (F.disc y).im},
      w ∈ R ↔ 0 < s * t := by
    intro t ht
    have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), t * r ∈ (fun y => (F.disc y).im) '' W :=
      ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
        (himg.mem_nhds ⟨p, hpW, hp0⟩)
    obtain ⟨r, ⟨w, hwW, hw⟩, hr⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0)).exists
    have hr' : (0 : ℝ) < r := hr
    refine ⟨w, ⟨(hWsub hwW).1, ?_⟩, (hWsub hwW).2.trans ?_⟩
    · show 0 < t * (F.disc w).im
      rw [show (F.disc w).im = t * r from hw, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 ht) hr'
    · rw [show (F.disc w).im = t * r from hw, ← mul_assoc]
      exact mul_pos_iff_of_pos_right hr'
  have hs : s ≠ 0 := fun h0 => by simpa [h0] using hR.mul_self_sign
  obtain ⟨w₁, hw₁, hw₁R⟩ := hpick s hs
  obtain ⟨w₂, hw₂, hw₂R⟩ := hpick (-s) (neg_ne_zero.2 hs)
  have hcap : B ∩ U =
      B ∩ {y | 0 < s * (F.disc y).im} ∪ B ∩ {y | 0 < -s * (F.disc y).im} := by
    ext y
    refine ⟨fun ⟨hy, hyU⟩ => ?_, ?_⟩
    · have h0 : s * (F.disc y).im ≠ 0 := mul_ne_zero hs fun h0 => hUoff y hyU ((hB y hy).2 h0)
      rcases h0.lt_or_gt with h | h
      · exact .inr ⟨hy, by show 0 < -s * _; linarith⟩
      · exact .inl ⟨hy, h⟩
    · rintro (⟨hy, h⟩ | ⟨hy, h⟩) <;>
        exact ⟨hy, hBU y hy fun h0 => by simp [h0] at h⟩
  have hne : connectedComponentIn U w₁ ≠ connectedComponentIn U w₂ := fun heq => by
    have hsub : connectedComponentIn U w₁ ⊆ R :=
      hR.subset_of_isPreconnected hφ.contMDiff.continuous isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans hUcut)
        (hUK.mono_left (connectedComponentIn_subset _ _))
        ⟨w₁, mem_connectedComponentIn (hcap.ge (.inl hw₁)).2,
          hw₁R.2 (mul_self_pos.2 hs)⟩
    have := hw₂R.1 (hsub (heq ▸ mem_connectedComponentIn (hcap.ge (.inr hw₂)).2))
    nlinarith [mul_self_nonneg s]
  exact isSimplyConnected_component_union_band hU hBo hcap hBs (hhalf s hs)
    (hhalf (-s) (neg_ne_zero.2 hs)) hw₁ hw₂ hne hsc hx

variable [SimplyConnectedSpace N]

/-- **Children of a frame not in position.** At small widths each child has a frame with the cores
that reach it and the pieces of discs in it that are not negative. -/
theorem IsTransversal.eventually_exists_prunedFrame (hpos : F.IsTransversal φ) (hφ : P.IsSheet φ)
    (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ) (hE : IsConnected P.edge)
    (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' → ∃ F' : Frame O P',
      F.IsPrunedFrameOfChild F' := by
  classical
  have : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  set S := discSet P F.core F.disc
  set T := S ∩ P.openCut φ
  filter_upwards [hpos.eventually_exists_frame hφ, hpos.eventually_simplyConnected_pieces hφ hinc,
    hpos.eventually_isDisc_pieces hφ, hpos.eventually_piece_eq hφ,
    hpos.eventually_two_le_crossings hφ hN hm hE hchild
      (B := {z | ∀ (s σ : ℝ) (R : Set N), ¬ F.IsPocket φ z s σ R}) (fun _ hz => hz),
    hpos.eventually_exists_sideBand hφ, self_mem_nhdsWithin]
    with ε hframe hregions hdisc heq htwo hband (hε : 0 < ε) P' hc
  set V := {y | 0 ≤ P.cutHeight φ ε y}
  set piece := fun x => connectedComponentIn (S ∩ V) x
  set Bad : Set (Set N) := {E | (∀ i, Disjoint E {y | F.core i y = 0}) ∧
    (E ∩ {y | P.cutHeight φ ε y = 0 ∧ P.cutSign φ y = 0}).ncard < 2}
  set all := piece '' (S ∩ V)
  set mine := piece '' (P'.side ∩ S)
  have hT : ∀ {x}, x ∈ S ∩ V → x ∈ T := fun hx =>
    ⟨hx.1, Piece.mem_openCut_of_cutHeight hε hx.2⟩
  have hmine : mine ⊆ all := image_mono fun x hx => ⟨hx.2, hc.cutHeight_nonneg hx.1⟩
  have hallfin : all.Finite :=
    ((hpos.finite_pieces hφ).image fun C => C ∩ V).subset fun E ⟨x, hx, hxE⟩ =>
      ⟨_, mem_image_of_mem _ (hT hx), (heq x hx).symm.trans hxE⟩
  have hpieceEq : ∀ E ∈ all, ∀ x ∈ E, piece x = E := by
    rintro _ ⟨x₀, -, rfl⟩ x hx
    exact (connectedComponentIn_eq hx).symm
  have hclosed : ∀ 𝒜 ⊆ all, IsClosed (⋃₀ 𝒜) := fun 𝒜 h𝒜 => by
    rw [sUnion_eq_biUnion]
    refine (hallfin.subset h𝒜).isClosed_biUnion fun E hE => ?_
    obtain ⟨x, hx, rfl⟩ := h𝒜 hE
    obtain ⟨d⟩ := hdisc x hx
    exact (isCompact_iff_compactSpace.2 d.symm.compactSpace).isClosed
  have hside : ∀ E ∈ mine, E ⊆ P'.side := by
    rintro _ ⟨x, hx, rfl⟩
    exact hc.subset_side_of_isPreconnected isPreconnected_connectedComponentIn
      (fun y hy => (connectedComponentIn_subset _ _ hy).2)
      ⟨x, mem_connectedComponentIn ⟨hx.2, hc.cutHeight_nonneg hx.1⟩, hx.1⟩
  set A := ⋃₀ (mine \ Bad)
  set D := ⋃₀ (mine ∩ Bad)
  have hmem : ∀ {x}, x ∈ P'.side ∩ S → x ∈ A ∨ x ∈ D := fun {x} hx => by
    have hxp : x ∈ piece x := mem_connectedComponentIn ⟨hx.2, hc.cutHeight_nonneg hx.1⟩
    by_cases hb : piece x ∈ Bad
    · exact .inr ⟨_, ⟨mem_image_of_mem _ hx, hb⟩, hxp⟩
    · exact .inl ⟨_, ⟨mem_image_of_mem _ hx, hb⟩, hxp⟩
  have hAsub : A ⊆ P'.side ∩ S := sUnion_subset fun E hE => by
    obtain ⟨x, hx, rfl⟩ := hE.1
    exact subset_inter (hside _ (mem_image_of_mem _ hx))
      fun y hy => (connectedComponentIn_subset _ _ hy).1
  have hApiece : ∀ x ∈ A, piece x ∈ mine \ Bad := fun x ⟨E, hE, hx⟩ =>
    (hpieceEq E (hmine hE.1) x hx).symm ▸ hE
  have hoff : IsClosed (P'.side ∩ offCores P F.core) := by
    refine P'.isCompact_side.isClosed.inter
      ((isClosed_le continuous_const P.continuous_height).inter ?_)
    show IsClosed {x | ∀ i, F.core i x ≤ 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (F.continuous_core i) continuous_const
  obtain ⟨ψ, hψs, hψ⟩ := exists_circleMap_eq_one_iff F.contMDiff (A := A) hoff
    (hclosed _ (sdiff_subset.trans hmine)) (hclosed _ (inter_subset_left.trans hmine))
    (disjoint_left.2 fun x hxA ⟨E, hE, hx⟩ =>
      (hApiece x hxA).2 ((hpieceEq E (hmine hE.1) x hx).symm ▸ hE.2))
    (fun x hx _ => F.norm_eq_one x hx.2)
    fun x hx hxD h1 => (hmem ⟨hx.1, hx.2, h1⟩).resolve_right hxD
  -- filling in the negative pieces one by one
  set U₀ := {y | 0 < P.cutHeight φ ε y ∧ ∀ i, F.core i y < 0}
  set U : Set (Set N) → Set N := fun Z => U₀ \ ⋃₀ (all \ Z)
  have hU₀ : IsOpen U₀ := by
    refine (isOpen_lt continuous_const (Piece.continuous_cutHeight hφ.contMDiff.continuous ε)).inter
      ?_
    show IsOpen {x | ∀ i, F.core i x < 0}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (F.continuous_core i) continuous_const
  have hU₀S : ∀ {y}, y ∈ U₀ → F.disc y = 1 → y ∈ S ∩ V := fun {y} hy h1 =>
    ⟨⟨⟨(Piece.pos_of_mem_openCut (Piece.mem_openCut_of_cutHeight hε (le_of_lt hy.1))).le,
      fun i => (hy.2 i).le⟩, h1⟩, le_of_lt hy.1⟩
  have hfill : ∀ Z ⊆ mine ∩ Bad, ∀ x ∈ U Z, IsSimplyConnected (connectedComponentIn (U Z) x) := by
    intro Z hZ
    induction Z, (hallfin.subset (hZ.trans (inter_subset_left.trans hmine))) using
      Set.Finite.induction_on with
    | empty =>
      have hset : U ∅ = F.regionSet ∩ {y | 0 < P.cutHeight φ ε y} := by
        ext y
        refine ⟨fun hy => ⟨⟨Piece.pos_of_mem_openCut
          (Piece.mem_openCut_of_cutHeight hε (le_of_lt hy.1.1)), hy.1.2, fun h1 => hy.2 ?_⟩,
          hy.1.1⟩, fun hy => ⟨⟨hy.2, hy.1.2.1⟩, ?_⟩⟩
        · exact ⟨_, ⟨mem_image_of_mem _ (hU₀S hy.1 h1), id⟩,
            mem_connectedComponentIn (hU₀S hy.1 h1)⟩
        · rintro ⟨E, ⟨⟨x, -, rfl⟩, -⟩, hyE⟩
          exact hy.1.2.2 (connectedComponentIn_subset _ _ hyE).1.2
      rw [hset]
      exact hregions
    | @insert E Z hEZ _ ih =>
      obtain ⟨⟨x₀, hx₀, rfl⟩, hfree, hcross⟩ := hZ (mem_insert E Z)
      have ih' := ih fun _ hZ' => hZ (mem_insert_of_mem _ hZ')
      have hx₀V : x₀ ∈ S ∩ V := ⟨hx₀.2, hc.cutHeight_nonneg hx₀.1⟩
      obtain ⟨s, σ, R, hR⟩ : ∃ s σ R, F.IsPocket φ x₀ s σ R := by
        by_contra! h
        exact (htwo x₀ hx₀V h hfree).not_gt hcross
      obtain ⟨B, hBo, hBs, hEB, hB, hhalf⟩ := hband x₀ hx₀V hfree
      have hUoff : ∀ y ∈ U Z, y ∉ piece x₀ := fun y hy hyE =>
        hy.2 ⟨_, ⟨mem_image_of_mem _ hx₀V, hEZ⟩, hyE⟩
      have hBU : ∀ y ∈ B, (F.disc y).im ≠ 0 → y ∈ U Z := fun y hy h0 =>
        ⟨⟨(hB y hy).1, (hB y hy).2.1⟩, fun ⟨_, ⟨⟨x, _, hxE⟩, _⟩, hyE⟩ =>
          h0 (by simp [show F.disc y = 1 from
            (connectedComponentIn_subset (S ∩ V) x (hxE.ge hyE)).1.2])⟩
      have hins : U (insert (piece x₀) Z) = U Z ∪ B := by
        ext y
        constructor
        · rintro ⟨hy₀, hy⟩
          by_cases hyE : y ∈ piece x₀
          · exact .inr (hEB ⟨hyE, hy₀.1⟩)
          · exact .inl ⟨hy₀, fun ⟨E', hE', hyE'⟩ => hy ⟨E', ⟨hE'.1, fun h => h.elim
              (fun h' => hyE (h' ▸ hyE')) hE'.2⟩, hyE'⟩⟩
        · rintro (hy | hy)
          · exact ⟨hy.1, fun ⟨E', hE', hyE'⟩ =>
              hy.2 ⟨E', ⟨hE'.1, fun h => hE'.2 (mem_insert_of_mem _ h)⟩, hyE'⟩⟩
          refine ⟨⟨(hB y hy).1, (hB y hy).2.1⟩, fun ⟨E', hE', hyE'⟩ => ?_⟩
          by_cases h0 : (F.disc y).im = 0
          · have hEE : E' = piece x₀ := (hpieceEq E' hE'.1 y hyE').symm.trans
              (hpieceEq _ (mem_image_of_mem _ hx₀V) y ((hB y hy).2.2 h0))
            exact hE'.2 (hEE ▸ mem_insert _ _)
          · exact (hBU y hy h0).2 ⟨E', ⟨hE'.1, fun h => hE'.2 (mem_insert_of_mem _ h)⟩, hyE'⟩
      rw [hins]
      intro x hx
      refine simplyConnected_insert hφ (hU₀.sdiff (hclosed _ sdiff_subset))
        (fun y hy => Piece.mem_openCut_of_cutHeight hε (le_of_lt hy.1.1)) hR
        (disjoint_left.2 fun y hy hyK => hUoff y hy ((heq x₀ hx₀V).ge ⟨hyK, le_of_lt hy.1.1⟩))
        ((heq x₀ hx₀V).le.trans inter_subset_left) hUoff hBo hBs
        (fun y hy => ⟨(hB y hy).1, (hB y hy).2.2⟩) hBU hhalf ih' hx
  -- the regions of the child
  have hreg : ∀ x ∈ U₀ \ A, x ∈ P'.side →
      SimplyConnectedSpace (connectedComponentIn (U₀ \ A) x) := by
    intro x hx hxs
    have hcongr : P'.side ∩ (U₀ \ A) = P'.side ∩ U (mine ∩ Bad) := by
      ext y
      refine and_congr_right fun hy => and_congr_right fun _ => not_congr ?_
      refine ⟨fun ⟨E, hE, hyE⟩ => ⟨E, ⟨hmine hE.1, fun h => hE.2 h.2⟩, hyE⟩,
        fun ⟨E, hE, hyE⟩ => ?_⟩
      have hyS : y ∈ P'.side ∩ S := ⟨hy, by
        obtain ⟨⟨x', -, rfl⟩, -⟩ := hE
        exact (connectedComponentIn_subset _ _ hyE).1⟩
      refine (hmem hyS).resolve_right fun ⟨E', hE', hyE'⟩ => hE.2 ?_
      rwa [← hpieceEq E hE.1 y hyE, hpieceEq E' (hmine hE'.1) y hyE']
    have hx' := (hcongr.le ⟨hxs, hx⟩).2
    rw [← hc.connectedComponentIn_inter_side
        (fun y hy => show (0 : ℝ) ≤ P.cutHeight φ ε y from le_of_lt hy.1.1) hx hxs,
      hcongr, hc.connectedComponentIn_inter_side
        (fun y hy => show (0 : ℝ) ≤ P.cutHeight φ ε y from le_of_lt hy.1.1) hx' hxs]
    exact hfill _ subset_rfl x hx'
  obtain ⟨F', -, he, hd⟩ := hframe P' hc ψ A hψs hAsub
    (fun x hx y hy => ⟨_, hApiece x hx, hy⟩)
    (fun x hx ⟨i, hi⟩ => (hmem hx).resolve_right fun ⟨E, hE, hxE⟩ =>
      disjoint_left.1 (hE.2.1 i) hxE hi)
    (fun x hx => ⟨(hψ x hx).1, (hψ x hx).2.1.trans
      ⟨And.right, fun h => ⟨(hAsub h).2.2, h⟩⟩, (hψ x hx).2.2⟩)
    (fun x hx hfree => not_lt.1 fun h => (hApiece x hx).2 ⟨hfree, h⟩) hreg
  refine ⟨F', he, hd.le.trans hAsub, fun W hW hWsub ⟨i, y, hyW, hy⟩ w hw => ?_⟩
  rw [hd]
  refine (hmem (x := w) (hWsub hw)).resolve_right ?_
  rintro ⟨E, hE, hwE⟩
  rw [← hpieceEq E (hmine hE.1) w hwE] at hE
  exact disjoint_left.1 (hE.2.1 i) (hW.subset_connectedComponentIn (F := S ∩ V) hw
    (fun v hv => ⟨(hWsub hv).2, hc.cutHeight_nonneg (hWsub hv).1⟩) hyW) hy

end Canon.Sutured.Frame

end
