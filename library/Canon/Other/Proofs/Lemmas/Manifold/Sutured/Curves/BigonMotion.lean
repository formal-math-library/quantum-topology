import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.BigonPush
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Chord
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeMotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Finite

/-!
# A bigon on the edge is pushed off

A bigon of two crossing curve systems on the edge lies in a plane of the edge, where the plane
push removes it; the motion is extended to the manifold keeping the height.

## Main results

* `Canon.Sutured.Piece.exists_motion_bigon`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open PlaneCurves

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

section Plane

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]
  [IsManifold (𝓡 2) ∞ Z] {e : ℂ → Z}

omit [IsManifold (𝓡 2) ∞ Z] in
/-- An immersed plane in a surface has bijective differential. -/
private theorem bijective_mfderiv_plane
    (hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) (z : ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z) :=
  ⟨hd z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z).toLinearMap)
    (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])).1 (hd z)⟩

omit [IsManifold (𝓡 2) ∞ Z] in
/-- A motion of the plane of compact support is run in an embedded plane of a surface. -/
private theorem exists_motion_plane [T2Space Z] (he : IsOpenEmbedding e)
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e) (hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z))
    (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hT : ∀ s, ∀ x ∉ K, T.toFun s x = x) :
    ∃ S : LinkMotion (𝓡 2) Z, (∀ s z, S.toFun s (e z) = e (T.toFun s z)) ∧
      ∀ s, ∀ x ∉ e '' K, S.toFun s x = x := by
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e := fun z =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hes.contMDiffOn he.injective.injOn
      (fun w _ => bijective_mfderiv_plane hd w) (mem_univ z)
  have hTi : ∀ s, ∀ x ∉ K, T.invFun s x = x := fun s x hx => by
    conv_lhs => rw [← hT s x hx]
    exact T.left_inv s x
  have hK' : IsCompact (e '' K) := hK.image he.continuous
  have hc : ∀ (φ : ℝ → ℂ → ℂ) (t : ℝ) (a b : ℂ), e a = e b → e (φ t a) = e (φ t b) :=
    fun φ t a b h => by rw [he.injective h]
  have hcd : ∀ {φ : ℝ → ℂ → ℂ}, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × ℂ => φ p.1 p.2) → ContDiff ℝ ∞ fun p : ℝ × ℂ => φ p.1 p.2 := fun {φ} h => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have hinv : ∀ {α β : ℝ → ℂ → ℂ}, (∀ s x, α s (β s x) = x) → ∀ s x,
      extendById e (α s) (extendById e (β s) x) = x := fun {α β} h s x => by
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply_of_compatible (hc β), extendById_apply_of_compatible (hc α), h]
    · rw [extendById_of_notMem_range hx, extendById_of_notMem_range hx]
  refine ⟨{ toFun := fun s => extendById e (T.toFun s)
            invFun := fun s => extendById e (T.invFun s)
            contMDiff_toFun := contMDiff_extendById_of_compatible hloc hK'
              (hcd T.contMDiff_toFun) (hc _) hT
            contMDiff_invFun := contMDiff_extendById_of_compatible hloc hK'
              (hcd T.contMDiff_invFun) (hc _) hTi
            left_inv := hinv T.left_inv
            right_inv := hinv T.right_inv
            zero := fun x => ?_
            boundary := fun s x hx => absurd BoundarylessManifold.isInteriorPoint
              ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx) },
    fun s z => extendById_apply_of_compatible (hc _) s z,
    fun s x hx => extendById_of_notMem_image (hc _) hT hx s⟩
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    rw [extendById_apply_of_compatible (hc _), T.zero]
  · exact extendById_of_notMem_range hx 0

end Plane

namespace Piece

variable {P : Piece N} {A B C W : Set N}

/-- A closed subset of the edge which near each of its points in `W` is a regular zero set there. -/
structure IsCurveIn (P : Piece N) (W A : Set N) : Prop where
  subset_edge : A ⊆ P.edge
  isClosed : IsClosed A
  regular : ∀ x ∈ A ∩ W, ∃ (q : N → ℝ) (U : Set N), IsOpen U ∧ x ∈ U ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q ∧ A ∩ U = P.edge ∩ U ∩ q ⁻¹' {0} ∧
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, q y)) x)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A curve system is one in every set. -/
theorem IsCurve.isCurveIn (hA : P.IsCurve A) (W : Set N) : P.IsCurveIn W A :=
  ⟨hA.subset_edge, hA.isClosed, fun x hx => hA.regular x hx.1⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Crossing systems cross inside an open set. -/
theorem Crosses.inter_isOpen (hAB : P.Crosses A B) (hW : IsOpen W) :
    P.Crosses (A ∩ W) (B ∩ W) := fun x hx => by
  obtain ⟨q, p, U, hU, hxU, hq, hp, hAU, hBU, hs⟩ := hAB x ⟨hx.1.1, hx.2.1⟩
  refine ⟨q, p, U ∩ W, hU.inter hW, ⟨hxU, hx.1.2⟩, hq, hp, ?_, ?_, hs⟩ <;>
  · ext y
    have h1 := Set.ext_iff.1 hAU y
    have h2 := Set.ext_iff.1 hBU y
    simp only [mem_inter_iff, mem_preimage] at h1 h2 ⊢
    tauto

section Reading

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : N // P.height y = 0}]
  {e : ℂ → {y : N // P.height y = 0}}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A function with independent differential on the edge has surjective differential in a plane
of the edge. -/
private theorem surjective_fderiv_reading
    (hι : IsSurfaceIn (Subtype.val : {y : N // P.height y = 0} → N))
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e) (hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : N → V}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ q) {z : ℂ}
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, q y)) (e z : N))) :
    ContDiff ℝ ∞ (fun w => q (e w : N)) ∧ Surjective (fderiv ℝ (fun w => q (e w : N)) z) := by
  have := hι.isManifold
  have hqe : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ (q ∘ Subtype.val : {y : N // P.height y = 0} → V) :=
    hq.comp hι.contMDiff
  refine ⟨contMDiff_iff_contDiff.1 (hqe.comp hes), ?_⟩
  have h := (hι.surjective_mfderiv_comp_iff ((P.isCompactSide.contMDiff _).mdifferentiableAt
    (by simp)) (fun w => w.2) (P.isCompactSide.regular _ (e z).2)
    ((hq _).mdifferentiableAt (by simp))).2 hs
  rw [← mfderiv_eq_fderiv, show (fun w => q (e w : N)) = (q ∘ Subtype.val) ∘ e from rfl,
    mfderiv_comp z ((hqe _).mdifferentiableAt (by simp)) ((hes z).mdifferentiableAt (by simp))]
  exact h.comp (bijective_mfderiv_plane hd z).2

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A curve system is a regular curve in a plane of the edge. -/
private theorem isRegularCurveAt_reading
    (hι : IsSurfaceIn (Subtype.val : {y : N // P.height y = 0} → N))
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e) (hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z))
    (hA : P.IsCurveIn W A) {z : ℂ} (hz : (e z : N) ∈ A) (hzW : (e z : N) ∈ W) :
    IsRegularCurveAt {w | (e w : N) ∈ A} z := by
  obtain ⟨q, U, hU, hxU, hq, hAU, hs⟩ := hA.regular _ ⟨hz, hzW⟩
  obtain ⟨hc, hsur⟩ := surjective_fderiv_reading hι hes hd hq hs
  refine ⟨fun w => q (e w : N), (fun w => (e w : N)) ⁻¹' U,
    hU.preimage (continuous_subtype_val.comp hes.continuous), hxU, hc.contDiffOn, ?_,
    fun h0 => ?_⟩
  · ext w
    have := Set.ext_iff.1 hAU (e w : N)
    have hE : (e w : N) ∈ P.edge := (e w).2
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq] at this ⊢
    tauto
  · obtain ⟨v, hv⟩ := hsur 1
    rw [h0] at hv
    exact zero_ne_one hv

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Crossing systems cross in a plane of the edge. -/
private theorem crossesAt_reading
    (hι : IsSurfaceIn (Subtype.val : {y : N // P.height y = 0} → N))
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e) (hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z))
    (hAB : P.Crosses A B) {z : ℂ} (hzA : (e z : N) ∈ A) (hzB : (e z : N) ∈ B) :
    CrossesAt {w | (e w : N) ∈ A} {w | (e w : N) ∈ B} z := by
  obtain ⟨q, p, U, hU, hxU, hq, hp, hAU, hBU, hs⟩ := hAB _ ⟨hzA, hzB⟩
  obtain ⟨hc, hsur⟩ := surjective_fderiv_reading hι hes hd (hq.prodMk_space hp) hs
  refine ⟨fun w => q (e w : N), fun w => p (e w : N), (fun w => (e w : N)) ⁻¹' U,
    hU.preimage (continuous_subtype_val.comp hes.continuous), hxU,
    (contDiff_fst.comp hc).contDiffOn, (contDiff_snd.comp hc).contDiffOn, ?_, ?_, hsur⟩ <;>
  · ext w
    have h1 := Set.ext_iff.1 hAU (e w : N)
    have h2 := Set.ext_iff.1 hBU (e w : N)
    have hE : (e w : N) ∈ P.edge := (e w).2
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq] at h1 h2 ⊢
    tauto

end Reading

/-- One bigon is pushed off by a motion that keeps the height, moves only a compact part of a given
open set around it and keeps a third system; the crossings that remain are untouched. The systems
need be curves, crossing each other, only inside that open set. -/
theorem exists_motion_bigon {g : ℂ → N} (hA : P.IsCurveIn W A) (hB : P.IsCurveIn W B)
    (hC : P.IsCurveIn W C) (hAB : P.Crosses (A ∩ W) (B ∩ W)) (hAC : P.Crosses (A ∩ W) (C ∩ W))
    (hCB : P.Crosses (C ∩ W) (B ∩ W)) (htriple : A ∩ B ∩ C = ∅)
    (hg : IsBigon A B g) (hgE : MapsTo g (closedBall 0 1) P.edge)
    (hlow : ∀ z : ℂ, ‖z‖ = 1 → z.im < 0 → g z ∉ A)
    (hcor : ∀ z : ℂ, (z = 1 ∨ z = -1) → g z ∉ closure (A ∩ g '' ball 0 1))
    (hC₀ : NoTrivialCircle (g '' closedBall 0 1) C)
    (hCBb : ¬ HasBigon (g '' closedBall 0 1) C B) (hACb : ¬ HasBigon (g '' closedBall 0 1) A C)
    (hW : IsOpen W) (hgW : g '' closedBall 0 1 ⊆ W) :
    ∃ (T : LinkMotion (𝓡 3) N) (L : Set N), IsCompact L ∧ L ⊆ W ∧
      (∀ s x, P.height (T.toFun s x) = P.height x) ∧ (∀ s, ∀ x ∉ L, T.toFun s x = x) ∧
      T.toFun 1 '' C = C ∧ T.toFun 1 '' A ∩ B ⊆ (A ∩ B) \ {g 1, g (-1)} ∧
      ∀ x ∈ T.toFun 1 '' A ∩ B, ∃ O, IsOpen O ∧ x ∈ O ∧ T.toFun 1 '' A ∩ O = A ∩ O := by
  classical
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  have : CompactSpace {y : N // P.height y = 0} := isCompact_iff_compactSpace.1 P.isCompact_edge
  have : SecondCountableTopology {y : N // P.height y = 0} :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  have h0 : g 0 ∈ P.edge := hgE (mem_closedBall_self zero_le_one)
  set gZ : ℂ → {y : N // P.height y = 0} := fun v =>
    if h : P.height (g v) = 0 then ⟨g v, h⟩ else ⟨g 0, h0⟩
  have hgv : ∀ v ∈ closedBall (0 : ℂ) 1, (gZ v : N) = g v := fun v hv => by
    simp only [gZ, dif_pos (show P.height (g v) = 0 from hgE hv)]
  have hgZ : IsDiscMap gZ :=
    ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hg.isDiscMap.continuousOn.congr hgv),
      fun v hv w hw h => hg.isDiscMap.injOn hv hw (by rw [← hgv v hv, ← hgv w hw, h])⟩
  obtain ⟨e, he, hes, hd, hge, heW⟩ := hgZ.exists_smooth_plane
    (hW.preimage continuous_subtype_val) (by
      rintro _ ⟨v, hv, rfl⟩
      rw [mem_preimage, hgv v hv]
      exact hgW (mem_image_of_mem g hv))
  set j : ℂ → N := fun w => (e w : N)
  have hjW : ∀ w, j w ∈ W := fun w => heW (mem_range_self w)
  have hcrossAt : ∀ {S S' : Set N}, P.Crosses (S ∩ W) (S' ∩ W) → ∀ {z : ℂ}, j z ∈ S → j z ∈ S' →
      CrossesAt (j ⁻¹' S) (j ⁻¹' S') z := fun {S S'} hSS z h h' => by
    have hr := crossesAt_reading hι hes hd hSS ⟨h, hjW z⟩ ⟨h', hjW z⟩
    rwa [show {w | (e w : N) ∈ S ∩ W} = j ⁻¹' S from ext fun w => and_iff_left (hjW w),
      show {w | (e w : N) ∈ S' ∩ W} = j ⁻¹' S' from ext fun w => and_iff_left (hjW w)] at hr
  have hjc : Continuous j := continuous_subtype_val.comp he.continuous
  have hji : Injective j := Subtype.val_injective.comp he.injective
  set g' : ℂ → ℂ := fun v => invFun e (gZ v)
  have hg'v : ∀ v ∈ closedBall (0 : ℂ) 1, j (g' v) = g v := fun v hv => by
    show (e (invFun e (gZ v)) : N) = g v
    rw [invFun_eq (hge (mem_image_of_mem gZ hv)), hgv v hv]
  have hg'c : ContinuousOn g' (closedBall 0 1) :=
    he.isEmbedding.isInducing.continuousOn_iff.2 (hgZ.continuousOn.congr fun v hv =>
      invFun_eq (hge (mem_image_of_mem gZ hv)))
  have hdisc : IsDiscMap g' := ⟨hg'c, fun v hv w hw h => hg.isDiscMap.injOn hv hw (by
    rw [← hg'v v hv, ← hg'v w hw, h])⟩
  have himage : ∀ {S : Set ℂ}, S ⊆ closedBall 0 1 → j '' (g' '' S) = g '' S := fun {S} hS => by
    rw [image_image]
    exact image_congr fun v hv => hg'v v (hS hv)
  have hsphere : ∀ v : ℂ, ‖v‖ = 1 → j (g' v) = g v := fun v hv =>
    hg'v v (mem_closedBall_zero_iff.2 hv.le)
  have hbig : IsBigon (j ⁻¹' A) (j ⁻¹' B) g' :=
    ⟨hdisc, fun v hv => by rw [mem_preimage, hsphere v hv.1]; exact hg.upper hv,
      fun v hv => by rw [mem_preimage, hsphere v hv.1]; exact hg.lower hv⟩
  have hcorner : ∀ z : ℂ, z = 1 ∨ z = -1 → ‖z‖ = 1 ∧ g z ∈ A ∧ g z ∈ B := by
    rintro z (rfl | rfl) <;>
      exact ⟨by simp, hg.upper (by simp), hg.lower (by simp)⟩
  have hpush : IsPushBigon (j ⁻¹' A) (j ⁻¹' B) g' :=
    ⟨hbig, hA.isClosed.preimage hjc, hB.isClosed.preimage hjc,
      fun z hz => isRegularCurveAt_reading hι hes hd hA hz (hjW z),
      fun z hz => isRegularCurveAt_reading hι hes hd hB hz (hjW z),
      fun z hz => hcrossAt hAB
        (show j (g' z) ∈ A by rw [hsphere z (hcorner z hz).1]; exact (hcorner z hz).2.1)
        (show j (g' z) ∈ B by rw [hsphere z (hcorner z hz).1]; exact (hcorner z hz).2.2),
      fun z hz hzi hzA => hlow z hz hzi (hsphere z hz ▸ hzA),
      fun z hz hcl => hcor z hz (by
        rw [← hsphere z (hcorner z hz).1]
        refine closure_mono ?_ (image_closure_subset_closure_image hjc (mem_image_of_mem j hcl))
        rw [← himage ball_subset_closedBall, image_preimage_inter])⟩
  -- discs in the plane are discs of the edge inside the bigon
  have hout : ∀ {f : ℂ → ℂ}, IsDiscMap f →
      MapsTo f (closedBall 0 1) (g' '' closedBall 0 1) →
      IsDiscMap (j ∘ f) ∧ MapsTo (j ∘ f) (closedBall 0 1) (g '' closedBall 0 1) :=
    fun {f} hf hfm => ⟨⟨hjc.comp_continuousOn hf.continuousOn,
      fun v hv w hw h => hf.injOn hv hw (hji h)⟩,
      fun v hv => (himage subset_rfl).subset (mem_image_of_mem j (hfm hv))⟩
  obtain ⟨T, ⟨K, hK, -, hT⟩, hTC, hTA, hTO⟩ := exists_motion_planeBigon hpush
    (hC.isClosed.preimage hjc) (fun z hz => isRegularCurveAt_reading hι hes hd hC hz (hjW z))
    (fun z hz => hcrossAt hAC hz.1 hz.2)
    (fun z hz => hcrossAt hCB hz.1 hz.2)
    (by rw [← preimage_inter, ← preimage_inter, htriple, preimage_empty])
    (fun f hf hfm hfC => hC₀ _ (hout hf hfm).1 (hout hf hfm).2 fun v hv => hfC hv)
    (fun ⟨f, hf, hfm⟩ => hCBb ⟨j ∘ f, ⟨(hout hf.isDiscMap hfm).1, fun v hv => hf.upper hv,
      fun v hv => hf.lower hv⟩, (hout hf.isDiscMap hfm).2⟩)
    (fun ⟨f, hf, hfm⟩ => hACb ⟨j ∘ f, ⟨(hout hf.isDiscMap hfm).1, fun v hv => hf.upper hv,
      fun v hv => hf.lower hv⟩, (hout hf.isDiscMap hfm).2⟩)
    isOpen_univ (subset_univ _)
  obtain ⟨S, hSe, hS⟩ := exists_motion_plane he hes hd T hK hT
  obtain ⟨T', L, hLc, hLW, -, hTh, hTL, hTι⟩ := hι.exists_linkMotion_extension
    P.isCompactSide.contMDiff (fun z => z.2) S (hK.image he.continuous) hS
    (fun z _ => P.isCompactSide.regular _ z.2) hW
    (by rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩; exact heW (mem_range_self w))
    (fun y hy => ⟨⟨y, hy.2⟩, rfl⟩)
  have hTj : ∀ w, T'.toFun 1 (j w) = j (T.toFun 1 w) := fun w => by rw [hTι, hSe]
  have hTo : ∀ y ∈ P.edge, y ∉ range j → T'.toFun 1 y = y := fun y hy hyj => by
    rw [hTι 1 ⟨y, hy⟩, hS 1 _ fun ⟨w, _, hw⟩ => hyj ⟨w, congrArg Subtype.val hw⟩]
  -- images of parts of the edge are read in the plane
  have hin : ∀ {D : Set N}, D ⊆ P.edge → ∀ w,
      j w ∈ T'.toFun 1 '' D ↔ w ∈ T.toFun 1 '' (j ⁻¹' D) := fun {D} hD w => by
    constructor
    · rintro ⟨y, hy, hyw⟩
      by_cases hyj : y ∈ range j
      · obtain ⟨v, rfl⟩ := hyj
        exact ⟨v, hy, hji ((hTj v).symm.trans hyw)⟩
      · exact absurd ⟨w, hyw.symm.trans (hTo y (hD hy) hyj)⟩ hyj
    · rintro ⟨v, hv, rfl⟩
      exact ⟨j v, hv, hTj v⟩
  have hoff : ∀ {D : Set N}, D ⊆ P.edge → ∀ y, y ∉ range j →
      (y ∈ T'.toFun 1 '' D ↔ y ∈ D) := fun {D} hD y hyj => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxj : x ∈ range j
      · obtain ⟨v, rfl⟩ := hxj
        exact absurd ⟨_, (hTj v).symm⟩ hyj
      · rwa [hTo x (hD hx) hxj]
    · exact fun hy => ⟨y, hy, hTo y (hD hy) hyj⟩
  have hTA' : T'.toFun 1 '' A ⊆ P.edge := image_subset_iff.2 fun y hy => by
    rw [mem_preimage, Piece.edge, mem_ofPred_eq, hTh]
    exact hA.subset_edge hy
  refine ⟨T', L, hLc, hLW, hTh, hTL, Set.ext fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hyj : y ∈ range j
    · obtain ⟨w, rfl⟩ := hyj
      rw [hin hC.subset_edge, hTC]
      rfl
    · exact hoff hC.subset_edge y hyj
  · by_cases hyj : y ∈ range j
    · obtain ⟨w, rfl⟩ := hyj
      obtain ⟨hw, hne⟩ := hTA ⟨(hin hA.subset_edge w).1 hy.1, hy.2⟩
      refine ⟨hw, ?_⟩
      rintro (h | h)
      · exact hne (.inl (hji (h.trans (hsphere 1 (by simp)).symm)))
      · exact hne (.inr (hji (h.trans (hsphere (-1) (by simp)).symm)))
    · refine ⟨⟨(hoff hA.subset_edge y hyj).1 hy.1, hy.2⟩, ?_⟩
      rintro (rfl | rfl)
      exacts [hyj ⟨_, hsphere 1 (by simp)⟩, hyj ⟨_, hsphere (-1) (by simp)⟩]
  · by_cases hyj : y ∈ range j
    · obtain ⟨w, rfl⟩ := hyj
      obtain ⟨O₁, hO₁, hTO₁⟩ : ∃ O₁ ∈ 𝓝 w, ∀ v ∈ O₁, T.toFun 1 v = v :=
        ⟨_, hTO w ⟨(hin hA.subset_edge w).1 hy.1, hy.2⟩, fun v hv => hv⟩
      obtain ⟨O₀, hO₀s, hO₀, hwO⟩ := _root_.mem_nhds_iff.1 hO₁
      obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (he.isOpenMap _ hO₀)
      refine ⟨O, hO, hOe.ge (mem_image_of_mem e hwO), ?_⟩
      ext x
      refine and_congr_left fun hxO => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨v, hv, hvx⟩ : (⟨x, hTA' hx⟩ : {y : N // P.height y = 0}) ∈ e '' O₀ := hOe.le hxO
        obtain rfl : j v = x := congrArg Subtype.val hvx
        obtain ⟨u, hu, huv⟩ := (hin hA.subset_edge v).1 hx
        have : u = v := (LeftInverse.injective (T.left_inv 1))
          (huv.trans (hTO₁ v (hO₀s hv)).symm)
        exact this ▸ hu
      · obtain ⟨v, hv, hvx⟩ : (⟨x, hA.subset_edge hx⟩ : {y : N // P.height y = 0}) ∈ e '' O₀ :=
          hOe.le hxO
        obtain rfl : j v = x := congrArg Subtype.val hvx
        exact (hin hA.subset_edge v).2 ⟨v, hx, hTO₁ v (hO₀s hv)⟩
    · -- outside the plane the motion fixes a neighbourhood
      obtain ⟨M, hM, hMe⟩ : ∃ M, IsCompact M ∧ M = j '' K := ⟨_, hK.image hjc, rfl⟩
      refine ⟨Mᶜ, hM.isClosed.isOpen_compl,
        fun h => hyj (image_subset_range j K (hMe.subset h)), ?_⟩
      ext x
      refine and_congr_left fun hxM => ?_
      by_cases hxj : x ∈ range j
      · obtain ⟨v, rfl⟩ := hxj
        have hvK : v ∉ K := fun h => hxM (hMe.ge (mem_image_of_mem j h))
        rw [hin hA.subset_edge]
        refine ⟨fun ⟨u, hu, huv⟩ => ?_, fun hv => ⟨v, hv, hT 1 v hvK⟩⟩
        exact (LeftInverse.injective (T.left_inv 1)) (huv.trans (hT 1 v hvK).symm) ▸ hu
      · exact hoff hA.subset_edge x hxj

end Piece

end Canon.Sutured
