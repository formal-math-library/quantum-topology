/-
The web obtained by plugging a tangle at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.PlugEnds
import Canon.Lemmas.Skein.SLnCut.FramedPoints

/-!
# The web obtained by plugging a tangle at a wall

Plugging a tangle into a web with windows gives a web.  Its oriented framed points, vertices and
end points are the outer ones of the old web together with the images of those of the tangle.

## Main definitions

* `Skein.WallTangle.outerFrames`, `outerVertices`, `outerStates`: what is outside the windows.
* `Skein.WallTangle.IsBase.plug`: the plugged web.

## Main results

* `Skein.WallTangle.IsBase.isWebParam_plug`: the plugged drawing is an `n`-web.
* `Skein.WallTangle.IsBase.webFrames_plug`, `webVertices_plug`, `webStates_plug`: what it records.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

section FramedPointsAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The oriented framed points of a framed curve on `s` at the time `t`. -/
def framedPointsAt (F : ℝ → TangentBundle J M) (s : Set ℝ) (t : ℝ) : Set (TangentPair J M) :=
  {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
    x = ⟨(F t).proj, a • curveVelocity F s t, b • (F t).2 + c • curveVelocity F s t⟩}

/-- The framed points of a curve are the union of those at each time. -/
theorem framedPoints_eq_iUnion (F : ℝ → TangentBundle J M) (s : Set ℝ) :
    framedPoints F s = ⋃ t ∈ s, framedPointsAt F s t := by
  ext x
  simp only [mem_iUnion, exists_prop]
  rfl

/-- The oriented framed points at a time depend on the framed point and the direction only. -/
theorem framedPointsAt_congr {F G : ℝ → TangentBundle J M} {s s' : Set ℝ} {t t' r : ℝ}
    (h : F t = G t') (hr : 0 < r)
    (hv : @Eq E (curveVelocity F s t) (r • (show E from curveVelocity G s' t'))) :
    framedPointsAt F s t = framedPointsAt G s' t' := by
  have hp : (F t).proj = (G t').proj := congrArg Bundle.TotalSpace.proj h
  have h2 : @Eq E (F t).2 (G t').2 :=
    congrArg (fun p : TangentBundle J M => (show E from p.2)) h
  ext x
  constructor
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    refine ⟨a * r, b, c * r, mul_pos ha hr, hb, tangentPair_ext hp ?_ ?_⟩
    · exact (congrArg (a • · : E → E) hv).trans (smul_smul a r _)
    · exact (congrArg₂ (fun v w : E => b • v + c • w) h2 hv).trans
        (congrArg (b • (show E from (G t').2) + · : E → E) (smul_smul c r _))
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    have hc : ∀ a : ℝ, ∀ w : E, (a / r) • r • w = a • w := fun a w => by
      rw [smul_smul, div_mul_cancel₀ a hr.ne']
    refine ⟨a / r, b, c / r, div_pos ha hr, hb, tangentPair_ext hp.symm ?_ ?_⟩
    · exact ((congrArg ((a / r) • · : E → E) hv).trans (hc a _)).symm
    · exact ((congrArg₂ (fun v w : E => b • v + (c / r) • w) h2 hv).trans
        (congrArg (b • (show E from (G t').2) + · : E → E) (hc c _))).symm

end FramedPointsAt

namespace WallTangle

open WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n k m nC nE : ℕ}

/-- The oriented framed points of a web outside its windows. -/
def outerFrames (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (loc : Fin k → Fin nE × Bool) (δ : Fin k → ℝ) : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  (⋃ i, framedPoints (c i) univ) ∪
    ⋃ j, ⋃ t ∈ {t ∈ Icc (0 : ℝ) 1 | IsOuterTime loc δ j t}, framedPointsAt (e j) (Icc 0 1) t

/-- The vertices of a web outside its windows. -/
def outerVertices (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (loc : Fin k → Fin nE × Bool) : Set (S × ℝ) :=
  {p | p.1 ∈ I.interior S ∧ ∃ y, (∀ i, loc i ≠ y) ∧ (endFrame e y).proj = p}

/-- The end points with the state `l` of a web outside its windows. -/
def outerStates (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (s : Fin nE → Bool → Fin n) (loc : Fin k → Fin nE × Bool) (l : Fin n) : Set (S × ℝ) :=
  {p | p.1 ∈ I.boundary S ∧
    ∃ y, (∀ i, loc i ≠ y) ∧ (endFrame e y).proj = p ∧ s y.1 y.2 = l}

namespace IsBase

variable {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Fin nE → Bool → Fin n}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ} {line : Fin k → ℝ} {T : Data n k m}

/-- Plugging a tangle into a web with windows gives an `n`-web. -/
theorem isWebParam_plug (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) :
    IsWebParam n c (plugEdge ψ f e loc δ T) := by
  obtain ⟨hc, he, hcc, hce, hee, hfr, hht, hvx⟩ := hB.param
  have hint : ∀ {y : S}, y ∈ I.interior S ↔ y ∉ I.boundary S := fun {y} => by
    rw [← I.compl_boundary, mem_compl_iff]
  refine ⟨hc, fun J => ?_, hcc, fun i J t t' ht' => ?_, fun J J' t ht t' ht' heq => ?_,
    fun x hx => ?_, fun x y hx hy hcomp hh => ?_, fun x hx => ?_⟩
  · induction J using Fin.addCases with
    | left j => rw [plugEdge_castAdd]; exact hB.isFramedCurve_windowEdge hT j
    | right a =>
      rw [plugEdge_natAdd]
      refine ⟨hB.isFramedCurve_piece hT _, fun t ht => hint.2 fun hbd => ?_⟩
      exact (hT.interior (.inr a) t ht).ne'
        ((wallChart_mem_boundary_iff hB.halfDisc (hT.zero_le _ (Ioo_subset_Icc_self ht))).1 hbd)
  · rcases hB.plug_time_cases J ht' with ⟨j, rfl, ho⟩ | ⟨a, τ, h, rfl, rfl⟩
    · rw [plugEdge_castAdd, hB.windowEdge_of_outer hT ht' ho]
      exact hce i j t t' ht'
    · rw [hB.plugEdge_pieceEdge a (isCore_mem h)]
      exact hB.circle_notMem_box i t _ (pos_mem_box hT h)
  · rcases hB.plug_time_cases J ht with ⟨j, rfl, ho⟩ | ⟨a, τ, h, rfl, rfl⟩ <;>
      rcases hB.plug_time_cases J' ht' with ⟨j', rfl, ho'⟩ | ⟨a', τ', h', rfl, rfl⟩
    · rw [plugEdge_castAdd, plugEdge_castAdd, hB.windowEdge_of_outer hT ht ho,
        hB.windowEdge_of_outer hT ht' ho'] at heq
      rw [plugEdge_castAdd, hB.windowEdge_of_outer hT ht ho]
      rcases hee j j' t ht t' ht' heq with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr h
    · rw [plugEdge_castAdd, hB.windowEdge_of_outer hT ht ho,
        hB.plugEdge_pieceEdge a' (isCore_mem h')] at heq
      exact absurd heq (hB.outer_ne_core hT ht ho h')
    · rw [plugEdge_castAdd, hB.windowEdge_of_outer hT ht' ho',
        hB.plugEdge_pieceEdge a (isCore_mem h)] at heq
      exact absurd heq.symm (hB.outer_ne_core hT ht' ho' h)
    · rw [hB.plugEdge_pieceEdge a (isCore_mem h),
        hB.plugEdge_pieceEdge a' (isCore_mem h')] at heq
      rw [hB.plugEdge_pieceEdge a (isCore_mem h)]
      have hp := wallChart_injOn hB.halfDisc hB.height (pos_mem_box hT h) (pos_mem_box hT h') heq
      rcases hT.injective _ _ _ (isCore_mem h) _ (isCore_mem h') hp with
        ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨rfl, rfl⟩
      · have hend : ∀ {a : Fin k ⊕ Fin m} {τ : ℝ}, IsCore loc a τ → τ = 0 ∨ τ = 1 →
            pieceTime loc δ a τ = 0 ∨ pieceTime loc δ a τ = 1 := by
          rintro (i | a) τ hc h01
          · have hτ : τ = endTime (loc i).2 := by
              have := hc.2
              rcases h01 with rfl | rfl <;> cases hb : (loc i).2 <;> rw [hb] at this <;>
                simp [depth, endTime] at this ⊢ <;> norm_num at this
            subst hτ
            rw [hB.pieceTime_endTime (x := (Sum.inl i, (loc i).2)) rfl]
            cases (loc i).2 <;> simp [endTime]
          · exact h01
        refine .inr ⟨hend h h1, hend h' h2, hint.2 fun hbd => h3.ne' ?_⟩
        exact (wallChart_mem_boundary_iff hB.halfDisc (hT.zero_le _ (isCore_mem h))).1 hbd
  · rcases plug_end_cases loc x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · unfold endFraming
      rw [hB.endFrame_plug_outer hT hy] at hx ⊢
      exact hfr y hx
    · unfold endFraming
      rw [hB.endFrame_plug_inner hz] at hx ⊢
      have h0 := (wallChart_mem_boundary_iff hB.halfDisc
        (hT.zero_le _ (endTime_mem z.2))).1 hx
      obtain ⟨r, hr, hφ⟩ := hT.wall_framing z hz h0
      refine ⟨r * deriv f (T.endPos z).2, mul_pos hr (hB.height.2 _), ?_⟩
      show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f)
        (modelPoint (T.endPos z)) (T.endFraming z) = _
      rw [hφ, mfderiv_prodMap (hB.halfDisc.1.mdifferentiableAt (by simp))
        (hB.height.1.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      refine Prod.ext ?_ ?_
      · exact map_zero (mfderiv (𝓡∂ 2) I ψ (modelPoint (T.endPos z)).1)
      · show fderiv ℝ f (T.endPos z).2 r = _
        rw [fderiv_eq_smul_deriv, smul_eq_mul]
  · rcases plug_end_cases loc x with ⟨x', hx', rfl⟩ | ⟨z, hz, rfl⟩ <;>
      rcases plug_end_cases loc y with ⟨y', hy', rfl⟩ | ⟨w, hw, rfl⟩
    · rw [hB.endFrame_plug_outer hT hx'] at hx hcomp hh
      rw [hB.endFrame_plug_outer hT hy'] at hy hcomp hh
      obtain rfl := hht x' y' hx hy hcomp hh
      rfl
    · rw [hB.endFrame_plug_outer hT hx'] at hx hcomp hh
      rw [hB.endFrame_plug_inner hw] at hy hcomp hh
      have h0 := (wallChart_mem_boundary_iff hB.halfDisc
        (hT.zero_le _ (endTime_mem w.2))).1 hy
      refine absurd ?_ (hB.height_notMem x' hx' hx
        (hcomp.trans (connectedComponentIn_wallChart hB.halfDisc h0)))
      rw [hh]
      exact ⟨_, abs_le.1 (pos_mem_box hT (isCore_endTime hw)).2.2, rfl⟩
    · rw [hB.endFrame_plug_outer hT hy'] at hy hcomp hh
      rw [hB.endFrame_plug_inner hz] at hx hcomp hh
      have h0 := (wallChart_mem_boundary_iff hB.halfDisc
        (hT.zero_le _ (endTime_mem z.2))).1 hx
      refine absurd ?_ (hB.height_notMem y' hy' hy
        (hcomp.symm.trans (connectedComponentIn_wallChart hB.halfDisc h0)))
      rw [← hh]
      exact ⟨_, abs_le.1 (pos_mem_box hT (isCore_endTime hz)).2.2, rfl⟩
    · rw [hB.endFrame_plug_inner hz] at hx hh
      rw [hB.endFrame_plug_inner hw] at hy hh
      obtain rfl := hT.wall_height z w hz hw
        ((wallChart_mem_boundary_iff hB.halfDisc (hT.zero_le _ (endTime_mem z.2))).1 hx)
        ((wallChart_mem_boundary_iff hB.halfDisc (hT.zero_le _ (endTime_mem w.2))).1 hy)
        ((strictMono_of_deriv_pos hB.height.2).injective hh)
      rfl
  · rcases plug_end_cases loc x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [hB.endFrame_plug_outer hT hy] at hx
      obtain ⟨hcard, hall⟩ := hvx y hx
      have hset : {w | (endFrame (plugEdge ψ f e loc δ T) w).proj =
          (endFrame (plugEdge ψ f e loc δ T) (Fin.castAdd m y.1, y.2)).proj} =
          (fun y' : Fin nE × Bool => (Fin.castAdd m y'.1, y'.2)) ''
            {y' | (endFrame e y').proj = (endFrame e y).proj} := by
        ext w
        simp only [hB.endFrame_plug_outer hT hy, mem_ofPred_eq, mem_image,
          hB.endFrame_plug_eq_outer_iff hT hy w, eq_comm (a := w)]
      refine ⟨?_, fun w hw => ?_⟩
      · rw [hset, ncard_image_of_injective _ fun p q h => ?_, hcard]
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Prod.ext (Fin.castAdd_injective _ _ h1) h2
      · rw [hB.endFrame_plug_outer hT hy] at hw
        obtain ⟨y', hy'e, rfl⟩ := (hB.endFrame_plug_eq_outer_iff hT hy w).1 hw
        have hy' : ∀ i, loc i ≠ y' := by
          rintro i rfl
          obtain ⟨x, hx, hp⟩ := hB.window_mem_box i
          exact hB.outer_end_notMem_box hy hx (hy'e.symm.trans hp)
        obtain ⟨h1, h2, h3⟩ := hall y' hy'e
        unfold endFraming
        rw [hB.endFrame_plug_outer hT hy', hB.endFrame_plug_outer hT hy,
          hB.endVelocity_plug_outer hT hy', hB.endVelocity_plug_outer hT hy]
        exact ⟨h1, h2, h3.imp (fun h => by rw [h]) id⟩
    · rw [hB.endFrame_plug_inner hz] at hx
      have hpos := (hB.wallChart_interior_iff (hT.zero_le _ (endTime_mem z.2))).1 hx
      obtain ⟨hcard, hall⟩ := hT.vertex z hz hpos
      have hzp : (endFrame (plugEdge ψ f e loc δ T) (pieceEdge loc z.1, z.2)).proj =
          Prod.map ψ f (modelPoint (T.endPos z)) := by
        rw [hB.endFrame_plug_inner hz]
        rfl
      have hset : {w | (endFrame (plugEdge ψ f e loc δ T) w).proj =
          (endFrame (plugEdge ψ f e loc δ T) (pieceEdge loc z.1, z.2)).proj} =
          (fun z' : (Fin k ⊕ Fin m) × Bool => (pieceEdge loc z'.1, z'.2)) ''
            {z' | InnerEnd (fun i => (loc i).2) z' ∧ T.endPos z' = T.endPos z} := by
        ext w
        simp only [hzp, mem_ofPred_eq, mem_image,
          hB.endFrame_plug_eq_inner_iff hT hz w, eq_comm (a := w)]
      refine ⟨?_, fun w hw => ?_⟩
      · rw [hset, (hB.pieceEdge_injOn.mono fun z' h => h.1).ncard_image, hcard]
      · rw [hzp] at hw
        obtain ⟨z', ⟨hz', hp⟩, rfl⟩ := (hB.endFrame_plug_eq_inner_iff hT hz w).1 hw
        obtain ⟨h1, h2, h3⟩ := hall z' hz' hp
        have hfe : endFrame (plugEdge ψ f e loc δ T) (pieceEdge loc z'.1, z'.2) =
            endFrame (plugEdge ψ f e loc δ T) (pieceEdge loc z.1, z.2) := by
          rw [hB.endFrame_plug_inner hz', hB.endFrame_plug_inner hz]
          show tangentMap _ _ (Prod.map ψ f) ⟨modelPoint (T.endPos z'), T.endFraming z'⟩ =
            tangentMap _ _ (Prod.map ψ f) ⟨modelPoint (T.endPos z), T.endFraming z⟩
          rw [hp, h2]
        refine ⟨h1, hfe, ?_⟩
        rcases h3 with rfl | h3
        · exact .inl rfl
        refine .inr fun α r hα hv => ?_
        have key : ∀ (A : ModelVec →L[ℝ] E × ℝ), Function.Injective A →
            ∀ p q : ℝ, 0 < p → 0 < q → p • A (T.endVelocity z') ≠
              α • q • A (T.endVelocity z) + r • A (T.endFraming z) := by
          intro A hA p q hp hq he
          refine h3 (α * q / p) (r / p) (div_pos (mul_pos hα hq) hp) (hA ?_)
          rw [map_add, map_smul, map_smul, div_eq_inv_mul, div_eq_inv_mul, mul_smul p⁻¹,
            mul_smul p⁻¹, mul_smul α, ← smul_add, ← he, inv_smul_smul₀ hp.ne']
        unfold endFraming at hv
        rw [hB.endVelocity_plug_inner hT hz', hB.endVelocity_plug_inner hT hz,
          hB.endFrame_plug_inner hz, hp] at hv
        exact key _ (injective_mfderiv_wallChart hB.halfDisc hB.height
          (modelPoint (T.endPos z))) _ _ (hB.pieceRate_pos z'.1) (hB.pieceRate_pos z.1) hv

/-- Outside the windows the plugged drawing has the oriented framed points of the old web. -/
theorem framedPointsAt_plug_outer (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {j : Fin nE} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : IsOuterTime loc δ j t) :
    framedPointsAt (plugEdge ψ f e loc δ T (Fin.castAdd m j)) (Icc 0 1) t =
      framedPointsAt (e j) (Icc 0 1) t := by
  rw [plugEdge_castAdd]
  refine framedPointsAt_congr (hB.windowEdge_of_outer hT ht ho) one_pos ?_
  rw [one_smul]
  exact hB.curveVelocity_windowEdge_of_outer hT ht ho

/-- A piece has in the plugged drawing the oriented framed points of its image. -/
theorem framedPointsAt_plug_piece (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) (a : Fin k ⊕ Fin m) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    framedPointsAt (plugEdge ψ f e loc δ T (pieceEdge loc a)) (Icc 0 1) (pieceTime loc δ a τ) =
      framedPointsAt (pieceCurve (I := I) ψ f T a) (Icc 0 1) τ :=
  framedPointsAt_congr (hB.plugEdge_pieceEdge a hτ) (hB.pieceRate_pos a)
    (hB.curveVelocity_pieceEdge hT a hτ)

omit [FiniteDimensional ℝ E] in
/-- The image of the oriented framed points of a tangle consists of those of the images of its
pieces. -/
theorem image_frames (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) :
    tangentPairMap (Prod.map ψ f) '' frames T =
      ⋃ a, framedPoints (pieceCurve (I := I) ψ f T a) (Icc 0 1) := by
  rw [frames, image_iUnion]
  refine iUnion_congr fun a => (framedPoints_mapCurve (fun t _ => ?_) (fun t ht => ?_)
    (uniqueMDiffOn_Icc one_pos)).symm
  · exact (contMDiff_wallChart hB.halfDisc hB.height).mdifferentiableAt (by simp)
  · exact ((hT.isFramedCurve a).1 t ht).mdifferentiableWithinAt (by simp)

/-- The oriented framed points of the plugged drawing are those of the old web outside the
windows and the images of those of the tangle. -/
theorem webFrames_plug (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) :
    webFrames c (plugEdge ψ f e loc δ T) =
      outerFrames c e loc δ ∪ tangentPairMap (Prod.map ψ f) '' frames T := by
  rw [hB.image_frames hT, webFrames, outerFrames, union_assoc]
  congr 1
  simp only [framedPoints_eq_iUnion]
  refine subset_antisymm (iUnion_subset fun J => iUnion₂_subset fun t ht => ?_)
    (union_subset (iUnion_subset fun j => iUnion₂_subset fun t ht => ?_)
      (iUnion_subset fun a => iUnion₂_subset fun τ hτ => ?_))
  · rcases hB.plug_time_cases J ht with ⟨j, rfl, ho⟩ | ⟨a, τ, h, rfl, rfl⟩
    · rw [hB.framedPointsAt_plug_outer hT ht ho]
      exact fun x hx => .inl (mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨t, ⟨ht, ho⟩, hx⟩⟩)
    · rw [hB.framedPointsAt_plug_piece hT a (isCore_mem h)]
      exact fun x hx => .inr (mem_iUnion.2 ⟨a, mem_iUnion₂.2 ⟨τ, isCore_mem h, hx⟩⟩)
  · rw [← hB.framedPointsAt_plug_outer hT ht.1 ht.2]
    exact fun x hx => mem_iUnion.2 ⟨_, mem_iUnion₂.2 ⟨t, ht.1, hx⟩⟩
  · rw [← hB.framedPointsAt_plug_piece hT a hτ]
    exact fun x hx => mem_iUnion.2 ⟨_, mem_iUnion₂.2 ⟨_, hB.pieceTime_mem a hτ, hx⟩⟩

/-- The vertices of the plugged drawing. -/
theorem webVertices_plug (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) :
    webVertices (plugEdge ψ f e loc δ T) =
      outerVertices e loc ∪ Prod.map ψ f '' vertices (fun i => (loc i).2) T := by
  ext p
  constructor
  · rintro ⟨hp, x, rfl⟩
    rcases plug_end_cases loc x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [hB.endFrame_plug_outer hT hy] at hp ⊢
      exact .inl ⟨hp, y, hy, rfl⟩
    · rw [hB.endFrame_plug_inner hz] at hp ⊢
      exact .inr ⟨_, ⟨z, hz, (hB.wallChart_interior_iff (hT.zero_le _ (endTime_mem z.2))).1 hp,
        rfl⟩, rfl⟩
  · rintro (⟨hp, y, hy, rfl⟩ | ⟨_, ⟨z, hz, hpos, rfl⟩, rfl⟩)
    · exact ⟨hp, _, congrArg Bundle.TotalSpace.proj (hB.endFrame_plug_outer hT hy)⟩
    · exact ⟨(hB.wallChart_interior_iff hpos.le).2 hpos, _,
        congrArg Bundle.TotalSpace.proj (hB.endFrame_plug_inner hz)⟩

/-- Ends outside the windows keep their states. -/
theorem plugState_outer {y : Fin nE × Bool} (hy : ∀ i, loc i ≠ y) :
    plugState s loc T (Fin.castAdd m y.1) y.2 = s y.1 y.2 := by
  simp [plugState, Fin.append_left, hy]

omit [FiniteDimensional ℝ E] in
/-- The inner ends carry the states of the tangle. -/
theorem plugState_inner (hB : IsBase o ψ f n c e loc δ line) {z : (Fin k ⊕ Fin m) × Bool}
    (hz : InnerEnd (fun i => (loc i).2) z) :
    plugState s loc T (pieceEdge loc z.1) z.2 = T.state z.1 z.2 := by
  obtain ⟨i | a, b⟩ := z
  · obtain rfl : b = (loc i).2 := hz
    have h : ∃ i', loc i' = ((loc i).1, (loc i).2) := ⟨i, rfl⟩
    simp only [plugState, pieceEdge, Sum.elim_inl, Fin.append_left, dif_pos h]
    rw [hB.loc_injective h.choose_spec]
  · simp [plugState, pieceEdge]

/-- The end points with each state of the plugged drawing. -/
theorem webStates_plug (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) (l : Fin n) :
    webStates (plugEdge ψ f e loc δ T) (plugState s loc T) l =
      outerStates e s loc l ∪ Prod.map ψ f '' states (fun i => (loc i).2) T l := by
  ext p
  constructor
  · rintro ⟨hp, x, rfl, hs⟩
    rcases plug_end_cases loc x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [plugState_outer hy] at hs
      rw [hB.endFrame_plug_outer hT hy] at hp ⊢
      exact .inl ⟨hp, y, hy, rfl, hs⟩
    · rw [hB.plugState_inner hz] at hs
      rw [hB.endFrame_plug_inner hz] at hp ⊢
      exact .inr ⟨_, ⟨z, hz,
        (wallChart_mem_boundary_iff hB.halfDisc (hT.zero_le _ (endTime_mem z.2))).1 hp, rfl, hs⟩,
        rfl⟩
  · rintro (⟨hp, y, hy, rfl, hs⟩ | ⟨_, ⟨z, hz, h0, rfl, hs⟩, rfl⟩)
    · exact ⟨hp, _, congrArg Bundle.TotalSpace.proj (hB.endFrame_plug_outer hT hy),
        (plugState_outer hy).trans hs⟩
    · exact ⟨(wallChart_mem_boundary_iff hB.halfDisc h0.ge).2 h0, _,
        congrArg Bundle.TotalSpace.proj (hB.endFrame_plug_inner hz),
        (hB.plugState_inner hz).trans hs⟩

/-- The web obtained by plugging a tangle into a web with windows. -/
def plug (hB : IsBase o ψ f n c e loc δ line) (s : Fin nE → Bool → Fin n)
    (hT : IsTangle (fun i => (loc i).2) line T) : FramedWeb I S n where
  frames := webFrames c (plugEdge ψ f e loc δ T)
  vertices := webVertices (plugEdge ψ f e loc δ T)
  states := webStates (plugEdge ψ f e loc δ T) (plugState s loc T)
  exists_param := ⟨_, _, c, _, _, hB.isWebParam_plug hT, rfl, rfl, rfl⟩

end IsBase

end WallTangle

end Skein
