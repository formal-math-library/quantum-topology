import Canon.Lemmas.SmallIndexSubfactors.Enumeration.TwistedWeights
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.VertFrameExists
import Canon.Lemmas.Subfactor.Gap.Branch
import Canon.Lemmas.Subfactor.Gap.DualGraph
import Canon.Lemmas.Subfactor.Gap.GradedFields
import Canon.Lemmas.Subfactor.Gap.Lattice

/-!
# Frames from a matching with given graphs

If the principal graphs of a λ-lattice and of its dual, with their weights and the twisted edges
between them, are matched with two given finite graphs and a vertical relation, the chosen
representatives of the vertices make frames of the rows `0` and `1` and a vertical frame between
them.

## Main definitions

* `SmallIndexSubfactors.IsShapeMatching L G H V f g`: the matching.

## Main results

* `SmallIndexSubfactors.IsShapeMatching.exists_frames`: the frames.
-/

open Module

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The bijections `f` and `g` match the principal graphs of `L` and of its dual, their weights
and the twisted edges between them with `G`, `H` and `V`. -/
structure IsShapeMatching (L : LambdaLattice 𝔄) (G H : GradedShape) (V : VertShape G H)
    (f : G.V ≃ L.PrincipalVertex) (g : H.V ≃ L.dual.PrincipalVertex) : Prop where
  depth_left : ∀ a, (f a).1 = G.depth a
  adj_left : ∀ a b, L.wgraph.adj (f a) (f b) = if G.adj a b then 1 else 0
  wt_left : ∀ a, L.wgraph.wt (f a) = G.weight a
  depth_right : ∀ c, (g c).1 = H.depth c
  adj_right : ∀ c d, L.dual.wgraph.adj (g c) (g d) = if H.adj c d then 1 else 0
  wt_right : ∀ c, L.dual.wgraph.wt (g c) = H.weight c
  twisted : ∀ a c, twistedAdj L (g c) (f a) = if V.vadj a c then 1 else 0

variable {L : LambdaLattice 𝔄}

/-- A matching of the principal graph gives the shape of the row `0`, with the chosen
representatives as projections. -/
theorem isRowShape_zero {G : GradedShape} (f : G.V ≃ L.PrincipalVertex)
    (hdepth : ∀ a, (f a).1 = G.depth a)
    (hadj : ∀ a b, L.wgraph.adj (f a) (f b) = if G.adj a b then 1 else 0)
    (hwt : ∀ a, L.wgraph.wt (f a) = G.weight a) :
    IsRowShape L 0 G fun a => (f a).2.out.1 := by
  classical
  have hmin : ∀ a, IsMinimalProjection (L.alg 0 (G.depth a)) (f a).2.out.1 ∧
      (f a).2.out.1 ∉ L.basicIdeal (G.depth a) := fun a =>
    L.isMinimalProjection_out _ (hdepth a)
  refine
    { sum_weight := fun a => ?_
      proj_base := eq_one_of_isMinimalProjection_alg_zero_zero (L := L) (by
        have h0 := (hmin G.base).1
        rwa [G.depth_base] at h0)
      proj_mem := fun a => by rw [Nat.zero_add]; exact (hmin a).1.1
      isStarProjection_proj := fun a => (hmin a).1.2.1
      sandwich := fun a x hx => (hmin a).1.2.2.2 x (by rwa [Nat.zero_add] at hx)
      tr_proj := fun a => ?_
      ortho := fun a b hab hd x hx => ?_
      ortho_e := fun a k hk x hx => ?_
      corner := fun a b hab hd => ?_ }
  · have h := (L.sum_adj_mul_traceWeight (f a) (Finset.univ.map f.toEmbedding)).2 fun w _ =>
      Finset.mem_map_equiv.2 (Finset.mem_univ _)
    rw [Finset.sum_map] at h
    rw [← hwt a]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h
    change _ = (L.wgraph.adj (f a) (f b) : ℝ) * L.wgraph.wt (f b)
    rw [hadj, hwt]
    split_ifs <;> simp
  · obtain ⟨r, -, hr⟩ := L.exists_tr_eq_pos (hmin a).1.2.1 (hmin a).1.2.2.1
    have hd := L.modulus_pos.ne'
    have hw : G.weight a = L.modulus ^ (f a).1 * (L.tr (f a).2.out.1).re := (hwt a).symm
    have hpow : L.modulus ^ (f a).1 = L.modulus ^ G.depth a := congrArg (L.modulus ^ ·) (hdepth a)
    rw [hr, Complex.ofReal_re, hpow] at hw
    rw [hr, hw]
    congr 1
    field_simp
  · rw [Nat.zero_add] at hx
    by_contra h0
    have heq := L.projectionEquiv_of_mul_mul_ne_zero (hmin a).1 (hd ▸ (hmin b).1) hx h0
    exact hab (f.injective (L.eq_of_projectionEquiv_out (hdepth a) ((hdepth b).trans hd.symm)
      heq.symm))
  · rw [Nat.zero_add] at hx ⊢
    have hz : L.e (k + 1) * star x ∈ L.basicIdeal (k + 2) :=
      Submodule.subset_span ⟨1, one_mem _, star x, star_mem hx,
        by rw [one_mul, show k + 2 - 1 = k + 1 from rfl]⟩
    have h := L.mul_eq_zero_of_mem_basicIdeal hz (hk ▸ (hmin a).1) (hk ▸ (hmin a).2)
    have h' := congrArg star h
    rwa [star_mul, star_mul, star_star, (hmin a).1.2.1.isSelfAdjoint.star_eq,
      (L.e_isStarProjection (k + 1) (by omega)).isSelfAdjoint.star_eq, star_zero,
      ← mul_assoc] at h'
  · have hne : finrank ℂ (L.corner (G.depth b) (f a).2.out.1 (f b).2.out.1) ≠ 0 := by
      have h := L.adj_eq_finrank_corner (hdepth a) ((hdepth b).trans hd)
      rw [show L.principalGraph.adj (f a) (f b) = L.wgraph.adj (f a) (f b) from rfl, hadj,
        if_pos hab, ← hd] at h
      omega
    obtain ⟨y, hy, hy0⟩ :=
      (L.corner (G.depth b) (f a).2.out.1 (f b).2.out.1).exists_mem_ne_zero_of_ne_bot
        fun hbot => hne (by rw [hbot]; exact finrank_bot ℂ 𝔄)
    obtain ⟨x, hx, rfl⟩ := (L.mem_corner _).1 hy
    exact ⟨x, by rwa [Nat.zero_add], hy0⟩

/-- The shape of the row `0` of the dual is the shape of the row `1`. -/
theorem isRowShape_one {H : GradedShape} {q : H.V → L.dualCarrier}
    (h : IsRowShape L.dual 0 H q) : IsRowShape L 1 H fun c => ((q c : L.dualCarrier) : 𝔄) := by
  have hmem : ∀ (x : L.dualCarrier) (n : ℕ),
      x ∈ L.dual.alg 0 (0 + n) ↔ (x : 𝔄) ∈ L.alg 1 (1 + n) := fun x n => by
    rw [Nat.zero_add, Nat.add_comm 1 n]
    exact Iff.rfl
  have hlift : ∀ (x : 𝔄) (n : ℕ), x ∈ L.alg 1 (1 + n) →
      ∃ y, y ∈ L.dual.alg 0 (0 + n) ∧ (y : 𝔄) = x := fun x n hx => by
    obtain ⟨y, hy, hyx⟩ := L.exists_dualCarrier_eq (i := 0) (j := n)
      (show x ∈ L.alg (0 + 1) (n + 1) by rwa [Nat.zero_add, Nat.add_comm n 1])
    exact ⟨y, by rwa [Nat.zero_add], hyx⟩
  refine
    { sum_weight := fun a => ?_
      proj_base := by rw [h.proj_base]; rfl
      proj_mem := fun a => (hmem _ _).1 (h.proj_mem a)
      isStarProjection_proj := fun a =>
        L.isStarProjection_coe_dualCarrier_iff.2 (h.isStarProjection_proj a)
      sandwich := fun a x hx => ?_
      tr_proj := fun a => ?_
      ortho := fun a b hab hd x hx => ?_
      ortho_e := fun a k hk x hx => ?_
      corner := fun a b hab hd => ?_ }
  · rw [h.sum_weight a, L.dual_modulus]
  · obtain ⟨y, hy, rfl⟩ := hlift x _ hx
    obtain ⟨c, hc⟩ := h.sandwich a y hy
    exact ⟨c, congrArg Subtype.val hc⟩
  · exact h.tr_proj a
  · obtain ⟨y, hy, rfl⟩ := hlift x _ hx
    exact congrArg Subtype.val (h.ortho a b hab hd y hy)
  · obtain ⟨y, hy, rfl⟩ := hlift x _ hx
    have h0 := congrArg Subtype.val (h.ortho_e a k hk y hy)
    have he : ((L.dual.e (0 + k + 1) : L.dualCarrier) : 𝔄) = L.e (1 + k + 1) := by
      rw [L.dual_e (by omega), show 0 + k + 1 + 1 = 1 + k + 1 by omega]
    rw [← he]
    exact h0
  · obtain ⟨y, hy, hne⟩ := h.corner a b hab hd
    exact ⟨(y : 𝔄), (hmem _ _).1 hy, fun h0 => hne (Subtype.ext h0)⟩

namespace IsShapeMatching

variable {G H : GradedShape} {V : VertShape G H} {f : G.V ≃ L.PrincipalVertex}
  {g : H.V ≃ L.dual.PrincipalVertex}

/-- Frames of the two rows that start at the chosen representatives have the vertical shape. -/
theorem isVertShape (h : IsShapeMatching L G H V f g) {F : RowFrame L 0 G} {E : RowFrame L 1 H}
    (hF : ∀ a, F.proj a (G.depth a) = (f a).2.out.1)
    (hE : ∀ c, E.proj c (H.depth c) = (((g c).2.out.1 : L.dualCarrier) : 𝔄)) :
    IsVertShape F E V := by
  classical
  refine ⟨fun c => ?_, fun a c hac => ?_⟩
  · have h' := sum_twistedAdj_mul_traceWeight L (g c) (Finset.univ.map f.toEmbedding)
      fun x _ => Finset.mem_map_equiv.2 (Finset.mem_univ _)
    rw [Finset.sum_map] at h'
    rw [← h.wt_right c]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h'
    change _ = (twistedAdj L (g c) (f a) : ℝ) * L.wgraph.wt (f a)
    rw [h.twisted, h.wt_left]
    split_ifs <;> simp
  · have htw : twistedAdj L (g c) (f a) = 1 := by rw [h.twisted, if_pos hac]
    have hfin : finrank ℂ (L.corner (H.depth c + 1) (((g c).2.out.1 : L.dualCarrier) : 𝔄)
        (F.proj a (H.depth c + 1))) = 1 := by
      rcases fst_eq_of_twistedAdj_ne_zero L (by rw [htw]; exact one_ne_zero) with hup | hdn
      · rw [h.depth_left, h.depth_right] at hup
        have := twistedAdj_eq_of_succ L (h.depth_right c) ((h.depth_left a).trans hup)
        rw [htw] at this
        rw [← hup, hF, hup]
        exact this.symm
      · rw [h.depth_left, h.depth_right] at hdn
        have := twistedAdj_eq_of_pred L ((h.depth_right c).trans hdn) (h.depth_left a)
        rw [htw] at this
        rw [hdn, show G.depth a + 1 + 1 = G.depth a + 2 from rfl,
          F.proj_succ_succ a _ (GradedShape.at_depth a), hF, Nat.zero_add]
        exact this.symm
    obtain ⟨y, hy, hy0⟩ :=
      (L.corner (H.depth c + 1) (((g c).2.out.1 : L.dualCarrier) : 𝔄)
        (F.proj a (H.depth c + 1))).exists_mem_ne_zero_of_ne_bot fun hbot => by
          rw [hbot, finrank_bot] at hfin
          exact zero_ne_one hfin
    obtain ⟨x, hx, rfl⟩ := (L.mem_corner _).1 hy
    exact ⟨x, by rwa [Nat.zero_add], by rw [hE]; exact hy0⟩

/-- **Frames from a matching.** -/
theorem exists_frames (h : IsShapeMatching L G H V f g) :
    ∃ (F : RowFrame L 0 G) (E : RowFrame L 1 H), (∀ a, F.proj a (G.depth a) = (f a).2.out.1) ∧
      (∀ c, E.proj c (H.depth c) = (((g c).2.out.1 : L.dualCarrier) : 𝔄)) ∧
      Nonempty (VertFrame F E V) := by
  obtain ⟨F, hF⟩ := exists_rowFrame (isRowShape_zero f h.depth_left h.adj_left h.wt_left)
  obtain ⟨E, hE⟩ := exists_rowFrame (isRowShape_one
    (isRowShape_zero (L := L.dual) g h.depth_right h.adj_right h.wt_right))
  exact ⟨F, E, hF, hE, exists_vertFrame (h.isVertShape hF hE)⟩

end IsShapeMatching

end SmallIndexSubfactors

end
