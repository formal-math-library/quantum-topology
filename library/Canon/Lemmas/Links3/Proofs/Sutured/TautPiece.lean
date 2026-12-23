import Canon.Bridge.Proofs.Sutured.NotTaut.NoSphereLevel
import Canon.Bridge.Proofs.Sutured.NotTaut.SplitHeight
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSideBalanced
import Canon.Bridge.Proofs.Sutured.PieceBridge.Taut
import Canon.Lemmas.Manifold3.IrreducibleInterior
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SidePieces
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Lines
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible

/-!
# Taut pieces and taut sutured manifolds

Proofs on sutured hierarchies use `Canon.Sutured.Piece.IsTaut`.  A piece is the side `0 ≤ height`
of a smooth function on a manifold without boundary, with the zeros of a second function on its edge
as sutures.  It is taut when spheres in it bound balls and no competitor has a greater Euler
characteristic than the two parts of the edge, which have the same.  The notion of the theorems is
`Sutured.SuturedManifold.IsTaut`, with incompressible and norm-minimising `R(γ)`.

They agree.  Let the piece have an edge, with a suture on each component.  Then its side is a
sutured manifold, and the piece is taut if and only if that sutured manifold is balanced and taut.

If the sutured manifold is not taut, some sided height has a zero level of greater Euler
characteristic than `R₊`, and it extends to a competitor.

## Main results

* `Published3.Links.TautPiece.isTaut_iff_of_isPieceModel`: for the piece of a balanced sutured
  manifold.
* `Published3.Links.TautPiece.isTaut_iff_of_isSideCopy`: for the sutured manifold on a side.
* `Published3.Links.TautPiece.exists_isTaut_iff`: every piece has such a sutured manifold.
-/

noncomputable section

open Set Filter Function Metric Topology
open Canon.Sutured (Piece)
open Sutured (SuturedManifold)
open scoped Manifold ContDiff

namespace Published3.Links.TautPiece

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N} {e : M → N}

/-- A sided height without sphere components that has the sign of the piece on the boundary is, once
extended, a competitor. -/
theorem isCompetitor_of_isSidedHeight [T2Space N] (hm : γ.IsPieceModel P e) {G : M → ℝ}
    (hG : Sutured.NotTaut.IsSidedHeight γ G)
    (hs : ∀ x ∈ (𝓡∂ 3).boundary M,
      (G x = 0 ↔ P.sign (e x) = 0) ∧ (0 < G x ↔ 0 < P.sign (e x)))
    (hn : ∀ y, ¬ Nonempty (connectedComponentIn (G ⁻¹' {0}) y ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {g : N → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hge : ∀ x, g (e x) = G x) :
    P.IsCompetitor g := by
  have hrange : ∀ {n : N}, 0 ≤ P.height n → ∃ x, e x = n := fun {n} h => hm.range_eq.ge h
  have hedge : ∀ {n : N}, P.height n = 0 → ∃ x ∈ (𝓡∂ 3).boundary M, e x = n := fun {n} h =>
    hm.image_boundary.ge h
  have hed : ∀ x, MDifferentiableAt (𝓡∂ 3) (𝓡 3) e x := fun x =>
    (hm.contMDiff x).mdifferentiableAt (by simp)
  have hgd : ∀ n, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g n := fun n => (hg n).mdifferentiableAt (by simp)
  have hchain : ∀ x (v : EuclideanSpace ℝ (Fin 3)), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (e x) (mfderiv (𝓡∂ 3) (𝓡 3) e x v) := fun x v => by
    have h := mfderiv_comp x (hgd (e x)) (hed x)
    rw [show g ∘ e = G from funext hge] at h
    rw [h]
    rfl
  refine ⟨hg, fun n hn0 h0 => ?_, fun n hn0 h0 => ?_, fun n hn0 => ?_, fun n hn0 => ?_,
    fun n hn0 => ⟨fun ψ => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hrange hn0
    obtain ⟨v, -, hv⟩ := hG.regular x ((hge x).symm.trans h0)
    exact fun h => hv (by rw [hchain, h]; rfl)
  · obtain ⟨x, hx, rfl⟩ := hedge hn0
    obtain ⟨v, hv0, hv⟩ := hG.regular x ((hge x).symm.trans h0)
    have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height (e x) :=
      (P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)
    let φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (e x)
    have hφ : Surjective φ.toLinearMap := LinearMap.surjective fun h =>
      P.isCompactSide.regular (e x) hn0 (ContinuousLinearMap.ext fun w => LinearMap.congr_fun h w)
    refine Canon.Sutured.surjective_prodMk_of_apply_eq_zero hh (hgd _) hφ
      (v := mfderiv (𝓡∂ 3) (𝓡 3) e x v) ?_ fun h => hv ((hchain x v).trans h)
    have h := Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary hx (hh.comp x (hed x))
      (Eventually.of_forall fun w hw =>
        (hm.image_boundary.le ⟨w, hw, rfl⟩ : P.height (e w) = 0).trans hn0.symm) (hv0 hx)
    rwa [mfderiv_comp x hh (hed x)] at h
  · obtain ⟨x, hx, rfl⟩ := hedge hn0
    rw [hge]
    exact (hs x hx).1
  · obtain ⟨x, hx, rfl⟩ := hedge hn0
    rw [hge]
    exact (hs x hx).2
  · obtain ⟨x, rfl⟩ := hrange hn0.1
    have hb : BijOn e (G ⁻¹' {0}) (P.side ∩ g ⁻¹' {0}) := by
      refine ⟨fun y hy => ⟨hm.range_eq.le (mem_range_self y), (hge y).trans hy⟩,
        hm.isEmbedding.injective.injOn, fun n hn => ?_⟩
      obtain ⟨y, rfl⟩ := hrange hn.1
      exact ⟨y, (hge y).symm.trans hn.2, rfl⟩
    obtain ⟨E⟩ := Canon.Chartwise.nonempty_homeomorph_connectedComponentIn
      (isClosed_singleton.preimage hG.contMDiff.continuous).isCompact
      hm.contMDiff.continuous.continuousOn hb (x := x) ((hge x).symm.trans hn0.2)
    exact hn x ⟨E.trans ψ⟩

/-- If spheres in the open piece bound balls there, the manifold is irreducible. -/
theorem isIrreducible_of_spheresBoundBalls [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
    (o₀ : Manifold.Orientation (𝓡 3) N) (hm : γ.IsPieceModel P e)
    (h : Canon.Chartwise.SpheresBoundBalls {n | 0 < P.height n}) : Manifold3.IsIrreducible M := by
  have := (𝓡 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have h1 : Canon.IsIrreducible ↥(Canon.manifoldInterior 3 M) :=
    (h.isIrreducible o₀.toOther (isOpen_lt continuous_const
      P.isCompactSide.contMDiff.continuous)).of_homeomorph
      ((hm.isEmbedding.homeomorphImage _).trans
        (Homeomorph.setCongr hm.image_manifoldInterior)).symm
  refine Manifold3.isIrreducible_of_compl_boundary ?_
  rw [TopManifold.boundary_eq_other_of_chartedSpace, Canon.manifoldBoundary, compl_compl]
  exact h1.toManifold3

/-- The boundary values of a straight height have the sign of the piece. -/
theorem rise_iff (hm : γ.IsPieceModel P e) (htori : γ.tori = ∅) {T : (𝓡∂ 3).boundary M → ℝ}
    (hT : Sutured.NotTaut.IsCoordinate γ T) (x : (𝓡∂ 3).boundary M) :
    (Sutured.Profile.rise (T x) = 0 ↔ P.sign (e x) = 0) ∧
      (0 < Sutured.Profile.rise (T x) ↔ 0 < P.sign (e x)) := by
  by_cases hx : ∃ i, (x : M) ∈ range (γ.collar i)
  · obtain ⟨i, p, hp⟩ := hx
    obtain rfl : x = γ.collarToBoundary i p := Subtype.ext hp.symm
    have hs : P.sign (e (γ.collarToBoundary i p)) = T (γ.collarToBoundary i p) :=
      (hm.sign_collar i p).trans (hT.apply_collar i p).symm
    rw [hs]
    set t := T (γ.collarToBoundary i p)
    have h0 : 0 < Sutured.Profile.rise t → 0 < t := fun h =>
      lt_of_le_of_ne (Sutured.NotTaut.rise_nonneg_iff.1 h.le) fun h' => by
        rw [← h', Sutured.Profile.rise_zero] at h
        exact h.false
    refine ⟨⟨fun h => ?_, fun h => h ▸ Sutured.Profile.rise_zero⟩, h0, Sutured.NotTaut.rise_pos⟩
    exact ((Sutured.NotTaut.rise_nonneg_iff.1 h.ge).antisymm
      (not_lt.1 fun h' => (Sutured.NotTaut.rise_pos h').ne' h)).symm
  · push Not at hx
    rcases hm.sign_off htori x.2 hx with ⟨h, -, h1⟩ | ⟨h, -, h1⟩
    · rw [hT.rise_eq_one h]
      exact ⟨iff_of_false one_ne_zero (by linarith), iff_of_true one_pos (by linarith)⟩
    · rw [hT.rise_eq_neg_one h]
      exact ⟨iff_of_false (by norm_num) (by linarith), iff_of_false (by norm_num) (by linarith)⟩

open Sutured.NotTaut in
/-- **Taut pieces and taut sutured manifolds.**  The piece of a balanced sutured manifold is taut if
and only if the sutured manifold is. -/
theorem isTaut_iff_of_isPieceModel [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
    (o₀ : Manifold.Orientation (𝓡 3) N) (hm : γ.IsPieceModel P e) (hb : γ.IsBalanced) :
    P.IsTaut ↔ γ.IsTaut := by
  refine ⟨fun hP => by_contra fun hnt => ?_, hm.isTaut o₀ hb⟩
  have htori := hb.tori_eq_empty
  have hM := isIrreducible_of_spheresBoundBalls o₀ hm hP.spheresBoundBalls
  obtain ⟨-, -, c, T, -, -, hcd, hco, hc0, hTs, hTc, hTp, hTm, -⟩ :=
    γ.exists_boundaryHeight_collar htori
  have hc : IsCollar c := ⟨hcd, hco, hc0⟩
  have hT : IsCoordinate γ T := ⟨hTs, hTc, hTp, hTm⟩
  obtain ⟨G, hG, hGs, hGU⟩ := exists_straightHeight hb hM hnt hc hT
  have hGy := hGs.apply_boundary hc
  obtain ⟨G', hG', heq, ⟨O, hO, hzero⟩, hn, hp⟩ := exists_flip hG hb.1
    (fun y hy h => exists_mem_rMinus_of_neg hT htori hGy hy h)
    (fun y hy h => exists_mem_rPlus_of_pos hT htori hGy hy h)
  obtain ⟨χ, hχ, hlt⟩ := hGU (G' ⁻¹' {0}) (hzero.subset.trans inter_subset_left)
    ⟨(isClosed_singleton.preimage hG'.contMDiff.continuous).preimage continuous_subtype_val, by
      convert hO.preimage continuous_subtype_val using 1
      rw [hzero]
      exact Set.ext fun x => and_iff_right x.2⟩
    fun y hy => (heq.self_of_nhdsSet y y.2).trans hy
  obtain ⟨g, hg, hge⟩ := FurtherProofs.PropertyP.exists_contMDiff_apply_eq (by simp)
    hm.contMDiff hm.isEmbedding.injective hm.injective_mfderiv hG'.contMDiff
  have hle := hP.chi_le g (isCompetitor_of_isSidedHeight hm hG' (fun x hx => by
    rw [heq.self_of_nhdsSet x hx, hGy ⟨x, hx⟩]
    exact rise_iff hm htori hT ⟨x, hx⟩)
    (hG'.not_nonempty_homeomorph_sphere_component hM hn hp) hg hge)
  have himg : e '' (G' ⁻¹' {0}) = P.side ∩ g ⁻¹' {0} := by
    rw [show G' ⁻¹' {0} = e ⁻¹' (g ⁻¹' {0}) from Set.ext fun x => by
        rw [mem_preimage, mem_preimage, mem_preimage, hge],
      image_preimage_eq_range_inter, hm.range_eq]
  rw [(hm.eulerCharacteristic_parts htori).1, (hχ.of_homeomorph
    ((hm.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr himg))).eulerCharacteristic_eq]
    at hle
  exact hle.not_gt hlt

/-- **A copy is a model.**  A sutured manifold that is a copy of the side of a piece with the sign
of the piece is modelled on a piece with the same side and the same parts of the edge. -/
theorem exists_isPieceModel_of_isSideCopy [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
    {o₀ : Manifold.Orientation (𝓡 3) N} (hc : γ.IsSideCopy o₀ P.height P.sign e) :
    ∃ Q : Piece N, γ.IsPieceModel Q e ∧ Q.side = P.side ∧ Q.rPlus = P.rPlus ∧
      Q.rMinus = P.rMinus := by
  obtain ⟨T, -, hTs, -, hTc, -, -, hTp, hTm, hT1, -, -⟩ := γ.exists_boundaryCoordinate hc.tori_eq
  obtain ⟨σ, hσ, hσT⟩ := Manifold.exists_contMDiff_boundary_extension (m := 2) hTs
  obtain ⟨S, hS, hSe⟩ := FurtherProofs.PropertyP.exists_contMDiff_apply_eq
    (E := EuclideanSpace ℝ (Fin 3)) (by simp)
    hc.contMDiff hc.isEmbedding.injective hc.injective_mfderiv hσ
  have hb : ∀ x (hx : x ∈ (𝓡∂ 3).boundary M), S (e x) = T ⟨x, hx⟩ := fun x hx =>
    (hSe x).trans (hσT ⟨x, hx⟩)
  have hR {x : M} (hx : x ∈ γ.rPlus ∪ γ.rMinus) : x ∈ (𝓡∂ 3).boundary M :=
    γ.boundary_eq.superset (.inl (.inl hx))
  have hcol : ∀ i p, S (e (γ.collar i p)) = Sutured.Profile.saturate p.2 := fun i p =>
    (hb _ (γ.collarToBoundary i p).2).trans (hTc i p)
  have hplus : ∀ x ∈ γ.rPlus, 1 ≤ S (e x) := fun x hx =>
    (hTp ⟨x, hR (.inl hx)⟩ hx).trans_eq (hb x _).symm
  have hminus : ∀ x ∈ γ.rMinus, S (e x) ≤ -1 := fun x hx =>
    (hb x _).trans_le (hTm ⟨x, hR (.inr hx)⟩ hx)
  have hsign : ∀ y, P.height y = 0 → (0 ≤ S y ↔ 0 ≤ P.sign y) ∧ (S y ≤ 0 ↔ P.sign y ≤ 0) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hc.image_boundary.ge hy
    obtain ⟨δ, hδ, -, hp, hm⟩ := hc.exists_width
    have hx' := γ.boundary_eq.le hx
    rw [hc.tori_eq, union_empty] at hx'
    have h0 := hδ.1
    rcases hx' with (hx' | hx') | hx'
    · have h1 := hplus x hx'
      have h2 := hp x hx'
      exact ⟨iff_of_true (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
    · have h1 := hminus x hx'
      have h2 := hm x hx'
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩
    · obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hx'
      rw [hcol]
      exact ⟨(Sutured.Profile.sign_saturate t).2.1.trans (hc.sign_collar_iff i z t).1.symm,
        (Sutured.Profile.sign_saturate t).2.2.trans (hc.sign_collar_iff i z t).2.symm⟩
  let Q : Piece N :=
    { height := P.height
      sign := S
      filled := ∅
      isCompactSide := P.isCompactSide
      contMDiff_sign := hS
      transverse := fun y hy hy1 => by
        obtain ⟨x, hx, rfl⟩ := hc.image_boundary.ge hy
        obtain ⟨i, z, t, ht, hxt⟩ := γ.exists_eq_collarToBoundary_of_abs_le hc.tori_eq hTc hTp hTm
          hT1 (y := ⟨x, hx⟩) (hb x hx ▸ hy1)
        obtain rfl : x = γ.collar i (z, t) := congrArg Subtype.val hxt
        refine FurtherProofs.PropertyP.surjective_mfderiv_prodMk P.isCompactSide.contMDiff hS
          (P.isCompactSide.regular _ hy) (t := t) (c := fun u => e (γ.collar i (z, t + u))) ?_
          (by rw [add_zero]) (.of_forall fun u => ?_) ?_
        · exact ((hc.contMDiff.comp (γ.collar i).contMDiff).comp
            (contMDiff_const.prodMk (contDiff_const.add contDiff_id).contMDiff)).mdifferentiableAt
              (by simp)
        · exact hc.image_boundary.le (mem_image_of_mem e (γ.collar_subset _ (mem_range_self _)))
        · filter_upwards [Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num) one_half_pos] with u hu
          exact (hcol _ _).trans (Sutured.Profile.saturate_of_abs_le (abs_le.2
            ⟨by linarith [(abs_le.1 ht).1, hu.1], by linarith [(abs_le.1 ht).2, hu.2]⟩))
      isConnected := P.isConnected
      filled_subset := empty_subset _
      filled_components := fun x hx => hx.elim }
  exact ⟨Q, ⟨hc.contMDiff, hc.injective_mfderiv, hc.isEmbedding, hc.range_eq, hc.image_boundary,
    hcol, hplus, hminus, rfl⟩, rfl, Set.ext fun y => and_congr_right fun hy => (hsign y hy).1,
    Set.ext fun y => and_congr_right fun hy => (hsign y hy).2⟩

/-- Tautness depends on the side and the two parts of its edge only. -/
theorem isTaut_iff_of_eq {P Q : Piece N} (h : Q.side = P.side) (hp : Q.rPlus = P.rPlus)
    (hm : Q.rMinus = P.rMinus) : Q.IsTaut ↔ P.IsTaut := by
  let forget (R : Piece N) : Piece N :=
    { R with
      filled := ∅
      filled_subset := empty_subset _
      filled_components := fun x hx => hx.elim }
  have hf (R : Piece N) : (forget R).IsTaut ↔ R.IsTaut :=
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun g ⟨h1, h2, h3, h4, h5, h6⟩ => c g ⟨h1, h2, h3, h4, h5, h6⟩⟩,
      fun ⟨a, b, c⟩ => ⟨a, b, fun g ⟨h1, h2, h3, h4, h5, h6⟩ => c g ⟨h1, h2, h3, h4, h5, h6⟩⟩⟩
  have hs : (forget P).HasSameSets (forget Q) := ⟨h, hp, hm, rfl⟩
  rw [← hf Q, ← hf P]
  exact ⟨hs.symm.isTaut, hs.isTaut⟩

/-- **Taut pieces are taut balanced sutured manifolds.**  Let a piece have an edge, with a suture on
each component.  It is taut if and only if the sutured manifold on its side is balanced and taut. -/
theorem isTaut_iff_of_isSideCopy [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
    {o₀ : Manifold.Orientation (𝓡 3) N} (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hne : P.edge.Nonempty) (hs : P.HasEdgeSutures) : P.IsTaut ↔ γ.IsBalanced ∧ γ.IsTaut := by
  obtain ⟨Q, hm, h, hp, hn⟩ := exists_isPieceModel_of_isSideCopy hc
  have hiff (hb : γ.IsBalanced) : P.IsTaut ↔ γ.IsTaut :=
    (isTaut_iff_of_eq h hp hn).symm.trans (isTaut_iff_of_isPieceModel o₀ hm hb)
  refine ⟨fun ht => ?_, fun ht => (hiff ht.1).2 ht.2⟩
  have hb : γ.IsBalanced := by
    refine hc.isBalanced (fun y hy => ?_) (fun y hy => ?_) ht.balanced
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, P.isConnected.isPreconnected.subset_connectedComponentIn hy subset_rfl
        (show P.height x = 0 from hx).ge, hx⟩
    · obtain ⟨x, hx, hx'⟩ := hs y hy
      exact ⟨x, hx, hx'.2⟩
  exact ⟨hb, (hiff hb).1 ht⟩

/-- Every piece with an edge and a suture on each component of it has a sutured manifold on its
side, which is balanced and taut if and only if the piece is taut. -/
theorem exists_isTaut_iff [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
    (o₀ : Manifold.Orientation (𝓡 3) N) (P : Piece N) (hne : P.edge.Nonempty)
    (hs : P.HasEdgeSutures) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (e : M → N),
      γ.IsSideCopy o₀ P.height P.sign e ∧ (P.IsTaut ↔ γ.IsBalanced ∧ γ.IsTaut) := by
  obtain ⟨M, _, _, _, _, _, o, γ, e, hc⟩ :=
    Sutured.exists_sideCopy o₀ P.isCompactSide P.contMDiff_sign P.transverse
  exact ⟨M, _, _, ‹_›, ‹_›, ‹_›, o, γ, e, hc, isTaut_iff_of_isSideCopy hc hne hs⟩

end Published3.Links.TautPiece
