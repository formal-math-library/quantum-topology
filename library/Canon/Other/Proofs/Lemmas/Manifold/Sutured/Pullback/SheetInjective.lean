import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SideDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.PositiveComponent

/-!
# A sheet with taut children has no compressing loop

Let a sheet of a taut piece with sutures have normal rim and taut children with sutures. Then the
open sheet is injective on fundamental groups into the open piece. Otherwise a loop of it, pushed
to a copy in the edge of a child, is the rim of a disc in that child, so by tautness of one in the
edge off the sutures. That disc does not stay in the copy, where the loop is essential, so it holds
a circle parallel to one of the rim; this one then bounds a disc in the piece and, by tautness,
one in the edge off the sutures, which a normal rim forbids.

## Main results

* `Canon.Sutured.Piece.IsSheet.injective_fundamentalGroup_sheet`
-/

noncomputable section

open Set Metric Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- The image of a disc map has no essential loops. -/
private theorem nullhomotopic_of_mapsTo_disc {D : ℂ → N} (hD : IsDiscMap D)
    (γ : C(Circle, D '' closedBall 0 1)) : γ.Nullhomotopic := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  let e : closedBall (0 : ℂ) 1 ≃ₜ D '' closedBall 0 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := (hD.injOn.bijOn_image).equiv D)
      ((hD.continuousOn.domRestrict).subtype_mk _)
  have h := ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_left
    ((e.symm : C(D '' closedBall 0 1, closedBall (0 : ℂ) 1)).comp γ)).comp_right
      (e : C(closedBall (0 : ℂ) 1, D '' closedBall 0 1))
  convert h using 1
  exact ContinuousMap.ext fun w => (e.apply_symm_apply _).symm

namespace CutCollar.Bounds.IsThin

variable {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}

/-- A disc in a thin cut off its sutures, closed off below the height and reaching half of it,
gives a circle of the rim off the sutures that bounds a disc in the piece. -/
theorem exists_disc_of_disc (hB : B.IsThin c ε) (hφ : P.IsSheet φ) {D : ℂ → N} (hD : IsDiscMap D)
    (hDZ : D '' closedBall 0 1 ⊆ {z | P.cutHeight φ ε z = 0} \ {z | P.cutSign φ z = 0})
    (habs : ∀ {S}, IsPreconnected S → S ⊆ {z | P.cutHeight φ ε z = 0 ∧ P.height z ≤ c} →
      (S ∩ D '' closedBall 0 1).Nonempty → S ⊆ D '' closedBall 0 1)
    {z : N} (hzD : z ∈ D '' closedBall 0 1) (hz : P.height z = c / 2) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
      InjOn f (sphere 0 1) ∧ f '' sphere 0 1 ⊆ P.rim φ ∩ {x | P.sign x ≠ 0} := by
  set K := D '' closedBall (0 : ℂ) 1
  have hK : IsPreconnected K := hD.isPreconnected_image
  have hKs : K ⊆ P.side := fun w hw => by
    have := (P.cutHeight_nonneg_subset hB.width_pos
      (show 0 ≤ P.cutHeight φ ε w from (hDZ hw).1.ge)).1
    exact (show 0 < P.height w from this).le
  let inc : C(K, P.side) := ⟨inclusion hKs, continuous_inclusion _⟩
  have hnull : ∀ γ : C(Circle, P.side), (∀ w, (γ w : N) ∈ K ∧ P.height (γ w) ≤ c) →
      γ.Nullhomotopic := fun γ hγ => by
    let γ' : C(Circle, K) := ⟨fun w => ⟨γ w, (hγ w).1⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    rw [show γ = inc.comp γ' from ContinuousMap.ext fun w => rfl]
    exact (nullhomotopic_of_mapsTo_disc hD γ').comp_right inc
  have hcs : Continuous (P.cutSign φ) := (P.contMDiff_cutSign hφ.contMDiff).continuous
  rcases hK.subset_or_subset (isOpen_lt continuous_const hcs) (isOpen_lt hcs continuous_const)
    (disjoint_left.2 fun y (h : 0 < P.cutSign φ y) (h' : P.cutSign φ y < 0) => lt_asymm h h')
    (fun y hy => (lt_or_gt_of_ne (hDZ hy).2).symm) with hpos | hneg
  · obtain ⟨f, hf, hfs, hfi, hfr⟩ := hB.exists_disc_of_positive hφ (fun w hw => (hDZ hw).1)
      (fun w hw => hpos hw) habs hzD hz hnull
    exact ⟨f, hf, hfs, hfi, fun x hx => ⟨(hfr hx).1, (hfr hx).2.ne'⟩⟩
  -- on the minus side exchange the parts
  have hcut : P.neg.cutHeight (starRingEnd ℂ ∘ φ) ε = P.cutHeight φ ε :=
    funext fun w => by simp only [Piece.cutHeight, Piece.cutGauge_conj]; rfl
  obtain ⟨f, hf, hfs, hfi, hfr⟩ := hB.neg.exists_disc_of_positive hφ.neg
    (K := K) (fun w hw => by rw [mem_ofPred_eq, hcut]; exact (hDZ hw).1)
    (fun w hw => by
      have e : P.neg.cutSign (starRingEnd ℂ ∘ φ) w = -P.cutSign φ w := by
        simp only [Piece.cutSign, Piece.cutGauge_conj, comp_apply, Complex.conj_im,
          show P.neg.sign w = -P.sign w from rfl, show P.neg.height w = P.height w from rfl]
        ring
      rw [e, neg_pos]
      exact hneg hw)
    (fun {S} hS hSZ hne => habs hS (hcut ▸ hSZ) hne) hzD hz hnull
  refine ⟨f, hf, hfs, hfi, fun x hx => ⟨?_, fun h0 => ?_⟩⟩
  · obtain ⟨h0, h1⟩ := (hfr hx).1
    exact ⟨h0, (CutCollar.conj_eq_one_iff x).1 h1⟩
  · have h := (hfr hx).2
    rw [mem_ofPred_eq, show P.neg.sign x = -P.sign x from rfl, h0] at h
    simp at h

end CutCollar.Bounds.IsThin

namespace Piece

omit [IsManifold (𝓡 3) ∞ N] in
/-- A loop of the open sheet is null there if its copy in the cut bounds a disc, off the sutures
of the cut and at least half the small height above the edge. -/
private theorem nullhomotopic_of_high_disc (hφ : P.IsSheet φ) {C : CutCollar P φ} {B : C.Bounds}
    {c ε : ℝ} (hB : B.IsFine c ε) {D : ℂ → N} (hD : IsDiscMap D)
    (hDZ : D '' closedBall 0 1 ⊆ {z | P.cutHeight φ ε z = 0} \ {z | P.cutSign φ z = 0})
    (hhigh : ∀ z ∈ D '' closedBall 0 1, c / 2 ≤ P.height z)
    {σ : ℝ} (hσ : σ ≠ 0) (l : C(Circle, {l // l ∈ P.sheet φ ∧ 0 < P.height l})) {f : ℂ → N}
    (hf : ContinuousOn f (sphere 0 1)) (hfD : ∀ w : Circle, f w ∈ D '' closedBall 0 1)
    (hl : ∀ w : Circle, ∃ s : Ioo (-1 : ℝ) 1, 0 < σ * s.1 ∧ C.sheetBand (l w, s) = f w) :
    l.Nullhomotopic := by
  set K := D '' closedBall (0 : ℂ) 1
  have hK : IsPreconnected K := hD.isPreconnected_image
  set e : Bool := decide (0 < σ)
  set σ' : ℝ := bif e then 1 else -1
  have hσ' : 0 < σ' * σ := by
    rcases lt_or_gt_of_ne hσ with h | h
    · simp [σ', e, h.not_gt, h]
    · simp [σ', e, h]
  have him : Continuous fun z => σ' * (φ z).im :=
    continuous_const.mul (Complex.continuous_im.comp hφ.contMDiff.continuous)
  have hne : ∀ z ∈ K, σ' * (φ z).im ≠ 0 := fun z hz =>
    mul_ne_zero (left_ne_zero_of_mul hσ'.ne')
      (hB.toIsThin.near_sheet hφ (hDZ hz).1 (hhigh z hz)).2.2.2.2
  have hside : ∀ z ∈ K, 0 ≤ σ' * (φ z).im := by
    intro z hz
    obtain ⟨s, hs, hb⟩ := hl 1
    have h1 : 0 < σ' * (φ (f (1 : Circle))).im := by
      rw [← hb, C.im_sheetBand, mul_left_comm]
      refine mul_pos C.width_pos (pos_of_mul_pos_left ?_ (sq_nonneg σ))
      rw [show σ' * s.1 * σ ^ 2 = (σ' * σ) * (σ * s.1) by ring]
      exact mul_pos hσ' hs
    by_contra! h2
    obtain ⟨y, hy, hy0⟩ := hK.intermediate_value hz (hfD 1) him.continuousOn
      (show (0 : ℝ) ∈ Icc (σ' * (φ z).im) (σ' * (φ (f (1 : Circle))).im) from ⟨h2.le, h1.le⟩)
    exact hne y hy hy0
  have hd : 2 * (c / 2) ≤ C.depth := by
    linarith [hB.four_mul_height_le, hB.height_pos]
  obtain ⟨Eg, hEg⟩ := hB.toIsThin.exists_sheetGraph hφ e le_rfl hd
  let γ : C(Circle, K) := ⟨fun w => ⟨f w, hfD w⟩, (hf.comp_continuous continuous_subtype_val
    fun w => mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)).subtype_mk _⟩
  let proj : C(K, {l // l ∈ P.sheet φ ∧ 0 < P.height l}) :=
    ⟨fun z => ⟨(Eg ⟨z.1, (hDZ z.2).1, hhigh _ z.2, hside _ z.2⟩).1, (Eg _).2.1,
      lt_of_lt_of_le (half_pos hB.height_pos) (Eg _).2.2⟩,
      (continuous_subtype_val.comp (Eg.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
  rw [show l = proj.comp γ from ContinuousMap.ext fun w => Subtype.ext ?_]
  · exact (nullhomotopic_of_mapsTo_disc hD γ).comp_right proj
  obtain ⟨s, -, hb⟩ := hl w
  obtain ⟨p, hp, hp1⟩ := hEg ⟨f w, (hDZ (hfD w)).1, hhigh _ (hfD w), hside _ (hfD w)⟩
  exact (congrArg (fun q => q.1.1) (C.isOpenEmbedding_sheetBand.injective (hb.trans hp.symm))).trans
    hp1

variable [SigmaCompactSpace N]

/-- The open sheet of a sheet of a taut piece with sutures, with normal rim and taut children with
sutures, is injective on fundamental groups into the open piece. -/
theorem IsSheet.injective_fundamentalGroup_sheet (hN : IsOrientableManifold 3 N)
    (hφ : P.IsSheet φ) (ht : P.IsTaut) (hs : P.sutures.Nonempty) (hn : P.HasNormalRim φ)
    (hc : ∀ Q, P.IsChild φ Q → Q.IsTaut) (hcs : ∀ Q, P.IsChild φ Q → Q.sutures.Nonempty)
    (a : {y | 0 < P.height y ∧ φ y = 1}) :
    Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a) := by
  by_contra ha
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨t, E, l, ht0, hE, hEm, hl, hln, hEl⟩ := hφ.exists_sideDisc C ha
  obtain ⟨c, ε, f, hB, hf, hfm, hfi, hfl⟩ := B.exists_disc_cut hφ ht0 hE hEm hl hEl
  have hc0 := hB.height_pos
  -- the disc lies in a child
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨Q, hQ, hQs⟩ := hφ.exists_isChildOfWidth hB.admissible (hfm h0).1
  have hfQ : MapsTo f (closedBall 0 1) Q.side := fun z hz => hQs.ge <|
    ((convex_closedBall _ _).isPreconnected.image f hf).subset_connectedComponentIn
      (mem_image_of_mem f h0) (by rintro _ ⟨w, hw, rfl⟩; exact (hfm hw).1) (mem_image_of_mem f hz)
  have hfrim : MapsTo f (sphere 0 1) (Q.edge \ Q.sutures) := fun z hz => by
    obtain ⟨s, hts, hb, hz0⟩ := hfl ⟨z, hz⟩
    have hh : c / 2 ≤ P.height (f z) := by
      linarith [(hfm (sphere_subset_closedBall hz)).2]
    refine ⟨hQ.edge_eq.ge ⟨hfQ (sphere_subset_closedBall hz), hz0⟩, fun hsut => ?_⟩
    have hne := (hB.toIsThin.near_sheet hφ hz0 hh).2.2.2.2
    obtain ⟨h1, h2⟩ := hB.toIsThin.cutSign_pos_iff_im hφ hz0 hh
    rw [(hQ.sutures_eq.le hsut).2, lt_self_iff_false, false_iff] at h1 h2
    exact hne (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
  -- so by tautness its rim bounds a disc in the edge of the child off the sutures
  obtain ⟨D, hD, hDm, hDrim⟩ := (hc Q ⟨ε, hQ⟩).exists_disc_edge hN (hcs Q ⟨ε, hQ⟩) hf hfQ hfi hfrim
  set K := D '' closedBall (0 : ℂ) 1
  have hDZ : K ⊆ {z | P.cutHeight φ ε z = 0} \ {z | P.cutSign φ z = 0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hQ.edge_eq.le (hDm hz).1).2, fun h => (hDm hz).2 (hQ.sutures_eq.ge ⟨(hDm hz).1, h⟩)⟩
  have hfD : ∀ w : Circle, f w ∈ K := fun w => image_mono sphere_subset_closedBall
    (hDrim.ge (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 (Circle.norm_coe w))))
  by_cases hhigh : ∀ z ∈ K, c / 2 ≤ P.height z
  · exact hln (nullhomotopic_of_high_disc hφ hB hD hDZ hhigh ht0 l
      (hf.mono sphere_subset_closedBall) hfD fun w => let ⟨s, h1, h2, _⟩ := hfl w; ⟨s, h1, h2⟩)
  push Not at hhigh
  obtain ⟨y, hy, hylow⟩ := hhigh
  obtain ⟨z, hzK, hz⟩ := hD.isPreconnected_image.intermediate_value hy (hfD 1)
    P.continuous_height.continuousOn (show c / 2 ∈ Icc (P.height y) (P.height (f (1 : Circle))) from
      ⟨hylow.le, by linarith [(hfm (mem_closedBall_zero_iff.2 (Circle.norm_coe 1).le)).2]⟩)
  -- below the height the disc is closed off, as its rim is above
  have habs : ∀ {S}, IsPreconnected S → S ⊆ {z | P.cutHeight φ ε z = 0 ∧ P.height z ≤ c} →
      (S ∩ K).Nonempty → S ⊆ K := fun {S} hS hSZ ⟨x, hxS, hxK⟩ => by
    obtain ⟨u, hu, rfl⟩ := hxK
    have hSe : S ⊆ Q.edge := by
      have hxQ : D u ∈ connectedComponentIn {y | 0 ≤ P.cutHeight φ ε y} (f 0) :=
        hQs.le (hDm hu).1.ge
      intro y hy
      refine hQ.edge_eq.ge ⟨hQs.ge ?_, (hSZ hy).1⟩
      rw [connectedComponentIn_eq hxQ]
      exact hS.subset_connectedComponentIn hxS (fun w hw => (hSZ hw).1.ge) hy
    rcases hD.subset_or_disjoint_of_disjoint_rim Q.hasPlaneCharts_edge (fun v hv => (hDm hv).1)
      hS hSe (disjoint_left.2 fun w hwS hwD => by
        obtain ⟨v, hv, rfl⟩ := hDrim.le hwD
        linarith [(hSZ hwS).2, (hfm (sphere_subset_closedBall hv)).2]) with h | h
    · exact h.trans (image_mono ball_subset_closedBall)
    · exact absurd (mem_image_of_mem D hu) (disjoint_left.1 h hxS)
  -- and gives a circle of the rim that bounds a disc in the edge off the sutures
  obtain ⟨g, hg, hgs, hgi, hgr⟩ := hB.toIsThin.exists_disc_of_disc hφ hD hDZ habs hzK hz
  obtain ⟨G, hG, hGm, hGrim⟩ := ht.exists_disc_edge hN hs hg hgs hgi fun v hv =>
    ⟨(hgr (mem_image_of_mem g hv)).1.1, fun h => (hgr (mem_image_of_mem g hv)).2 h.2⟩
  exact hn.1 G hG (fun v hv => ⟨(hGm hv).1, fun h => (hGm hv).2 (P.filled_subset h)⟩) fun v hv =>
    (hgr (hGrim.le (mem_image_of_mem G hv))).1

end Piece

end Canon.Sutured

end
