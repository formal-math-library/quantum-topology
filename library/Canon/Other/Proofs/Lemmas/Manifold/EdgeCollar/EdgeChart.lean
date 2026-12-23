import Canon.Other.Proofs.Lemmas.Manifold.Boundary.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BoundaryBand
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.EdgeBands
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.T2
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph

/-!
# A chart along an edge

Along every edge of a triangulation the punctured surface has coordinates: a plane for an interior
edge, a closed half plane for a boundary edge, in which the edge is the axis and each closed half
is a half band of a side on the edge. A horizontal move of these coordinates with compact support
extends by the identity to a motion of the punctured surface.

## Main declarations

* `Canon.IdealTriangulation.EdgeChart`
* `Canon.IdealTriangulation.exists_edgeChart`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The plane with the normal coordinate first, read with the normal coordinate last. -/
def normalLastEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 1, v 0)
      invFun := fun z => !₂[z.2, z.1]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun z => by simp }

/-- The coordinates are swapped. -/
@[simp] lemma normalLastEquiv_apply (v : EuclideanSpace ℝ (Fin 2)) :
    normalLastEquiv v = (v 1, v 0) := rfl

/-- A horizontal move that increases on each line has bijective differentials. -/
lemma bijective_fderivWithin_horizontal {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (univ ×ˢ J)) {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ J)
    (hpos : 0 < fderivWithin ℝ φ (univ ×ˢ J) z (1, 0)) :
    Bijective (fderivWithin ℝ (fun w => (φ w, w.2)) (univ ×ˢ J) z) := by
  have hu : UniqueDiffWithinAt ℝ (univ ×ˢ J) z := uniqueDiffOn_univ.prod hJ z hz
  have hd := ((hφ.differentiableOn (by simp) z hz).hasFDerivWithinAt.prodMk
    (hasFDerivWithinAt_snd (p := z) (s := univ ×ˢ J))).fderivWithin hu
  rw [hd]
  set A := fderivWithin ℝ φ (univ ×ˢ J) z
  have hi : Injective (A.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ : A v = 0 ∧ v.2 = 0 := Prod.mk.inj hv
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [h2])
    rw [e, map_smul, smul_eq_mul, mul_eq_zero] at h1
    exact Prod.ext (h1.resolve_right hpos.ne') h2
  exact ⟨hi, LinearMap.surjective_of_injective
    (f := (A.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap) hi⟩

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Coordinates along an edge: a parametrisation of a neighbourhood of the open edge by the plane
or by a closed half plane, with the edge as axis, each closed half the half band of a side on
the edge and, for an interior edge, each sign the band of a side; horizontal moves with compact
support extend to motions of the punctured surface. -/
structure EdgeChart (e : Fin T.numEdges) where
  /-- The range of the coordinate across the edge. -/
  heights : Set ℝ
  /-- The parametrisation. -/
  toFun : ℝ × ℝ → S.punctured
  heights_eq : heights = univ ∧ (T.edge e).IsInterior ∨ heights = Ici 0 ∧ (T.edge e).IsBoundary
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ toFun (univ ×ˢ heights)
  injOn : InjOn toFun (univ ×ˢ heights)
  isOpen_image : ∀ A, IsOpen A → IsOpen (toFun '' (A ∩ univ ×ˢ heights))
  contMDiffAt_coord : ∀ z ∈ univ ×ˢ heights,
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (invFunOn toFun (univ ×ˢ heights)) (toFun z)
  range_line : range (fun s => (toFun (s, 0) : S.carrier)) = (T.edge e).inner
  /-- The half of the parametrisation over a side on the edge. -/
  sign : Fin T.numFaces × Fin 3 → ℝ
  sign_eq : ∀ p, sign p = 1 ∨ sign p = -1
  mem_heights : ∀ p, T.side p.1 p.2 = e → ∀ y, 0 ≤ sign p * y → y ∈ heights
  /-- The half band of a side on the edge. -/
  halfBand : ∀ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = e → T.HalfBand p
  halfBand_eq : ∀ p (h : T.side p.1 p.2 = e), ∀ z : ℝ × ℝ, 0 ≤ z.2 →
    (halfBand p h).toFun z = toFun (sign p • z)
  exists_sideBand : ∀ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = e → (T.edge e).IsInterior →
    ∃ B : T.SideBand p, ∀ z : ℝ × ℝ, B.toFun z = toFun (sign p • z)
  exists_side : ∀ c : ℝ, c = 1 ∨ c = -1 → (∀ y, 0 ≤ c * y → y ∈ heights) →
    ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = e ∧ sign p = c
  exists_motion : ∀ (φ : ℝ → ℝ × ℝ → ℝ) (C : Set (ℝ × ℝ)),
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => φ q.1 q.2) (univ ×ˢ (univ ×ˢ heights)) →
    IsCompact C → (∀ s, ∀ z ∈ univ ×ˢ heights, z ∉ C → φ s z = z.1) →
    C ⊆ univ ×ˢ heights → (∀ z, φ 0 z = z.1) →
    (∀ s, ∀ y ∈ heights, Bijective fun x => φ s (x, y)) →
    (∀ s, ∀ z ∈ univ ×ˢ heights, 0 < fderivWithin ℝ (φ s) (univ ×ˢ heights) z (1, 0)) →
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ s, ∀ z ∈ univ ×ˢ heights, Φ s (toFun z) = toFun (φ s z, z.2)) ∧
      ∀ s x, x ∉ toFun '' C → Φ s x = x

variable {T}

/-- A horizontal move as a bijection of the strip. -/
lemma bijOn_horizontal {J : Set ℝ} {φ : ℝ × ℝ → ℝ}
    (h : ∀ y ∈ J, Bijective fun x => φ (x, y)) :
    BijOn (fun z => (φ z, z.2)) (univ ×ˢ J) (univ ×ˢ J) := by
  refine ⟨fun z hz => ⟨trivial, hz.2⟩, fun z hz w hw e => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj e
    obtain ⟨x, y⟩ := z
    obtain ⟨x', y'⟩ := w
    obtain rfl : y = y' := h2
    exact Prod.ext ((h y hz.2).1 h1) rfl
  · obtain ⟨x, hx⟩ := (h z.2 hz.2).2 z.1
    exact ⟨(x, z.2), ⟨trivial, hz.2⟩, Prod.ext hx rfl⟩

/-- The chart of an interior edge. -/
lemma exists_edgeChart_interior {p : Fin T.numFaces × Fin 3}
    (hint : (T.edge (T.side p.1 p.2)).IsInterior) (B : T.SideBand p) :
    Nonempty (T.EdgeChart (T.side p.1 p.2)) := by
  have hinv : invFunOn B.toPunctured (univ ×ˢ univ) ∘ B.toPunctured = id := funext fun z =>
    (B.isOpenEmbedding_toPunctured.injective.injOn (s := univ ×ˢ univ)).leftInvOn_invFunOn
      (show z ∈ univ ×ˢ univ by simp)
  classical
  refine ⟨⟨univ, B.toPunctured, .inl ⟨rfl, hint⟩, B.contMDiff_toPunctured.contMDiffOn,
    B.isOpenEmbedding_toPunctured.injective.injOn, fun A hA => ?_, fun z _ => ?_, B.range_line,
    fun q => if q = p then 1 else -1, fun q => ?_, fun q _ y _ => trivial,
    fun q hq => if h : q = p then h.symm ▸ B.toHalfBand else (B.reverse h hq).toHalfBand,
    fun q hq z _ => ?_,
    fun q hq _ => if h : q = p then ⟨h.symm ▸ B, ?_⟩ else ⟨B.reverse h hq, ?_⟩,
    fun c hc _ => ?_, fun φ C hφ hC hfix _ h0 hbij hpos => ?_⟩⟩
  · rw [univ_prod_univ, inter_univ]
    exact B.isOpenEmbedding_toPunctured.isOpenMap A hA
  · refine ((B.contMDiffAt_coord (mem_range_self z)).comp (f := Subtype.val) (B.toPunctured z)
      contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [B.isOpenEmbedding_toPunctured.isOpen_range.mem_nhds (mem_range_self z)]
      with x ⟨w, hw⟩
    subst hw
    exact (congrFun hinv w).trans (B.coord_toFun w).symm
  · by_cases h : q = p
    exacts [.inl (if_pos h), .inr (if_neg h)]
  · by_cases h : q = p
    · subst h
      simp [SideBand.toPunctured, SideBand.toHalfBand]
    · simp [h, SideBand.toPunctured, SideBand.toHalfBand, SideBand.reverse]
  · subst h
    simp [SideBand.toPunctured]
  · simp [h, SideBand.toPunctured, SideBand.reverse]
  · rcases hc with rfl | rfl
    · exact ⟨p, rfl, if_pos rfl⟩
    · obtain ⟨q, hqp, hq, -⟩ := B.lower (0, -1) (by norm_num)
      exact ⟨q, hq, if_neg hqp⟩
  · have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => φ q.1 q.2 :=
      contDiffOn_univ.1 (by simpa [univ_prod_univ] using hφ)
    have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        fun q : ℝ × ℝ × ℝ => (φ q.1 q.2, q.2.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (hsm.prodMk (contDiff_snd.comp contDiff_snd)).contMDiff
    obtain ⟨Φ, hΦ, hΦB, hΦid, hΦout⟩ := exists_diffeomorph_extend B.isOpenEmbedding_toPunctured
      B.contMDiff_toPunctured B.bijective_mfderiv_toPunctured
      (g := fun s z => (φ s z, z.2)) hg
      (fun s => bijOn_univ.1 (univ_prod_univ ▸ bijOn_horizontal fun y _ => hbij s y trivial))
      (fun s z => by
        rw [mfderiv_eq_fderiv, ← fderivWithin_univ, ← univ_prod_univ]
        exact bijective_fderivWithin_horizontal uniqueDiffOn_univ
          (hφ.comp (contDiff_prodMk_right s).contDiffOn fun w hw => ⟨trivial, hw⟩) (by simp)
          (hpos s z (by simp)))
      hC (fun s z hz => Prod.ext (hfix s z (by simp) hz) rfl)
    exact ⟨Φ, hΦ, hΦid 0 (funext fun z => Prod.ext (h0 z) rfl), fun s z _ => hΦB s z, hΦout⟩

/-- The chart of a boundary edge. -/
lemma exists_edgeChart_boundary {p : Fin T.numFaces × Fin 3}
    (hb : (T.edge (T.side p.1 p.2)).IsBoundary) (B : T.HalfBand p) :
    Nonempty (T.EdgeChart (T.side p.1 p.2)) := by
  set sw := normalLastEquiv
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.2}
  have hHdom : univ ×ˢ Ici (0 : ℝ) = H := by ext; simp [H]
  have hI : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ range (𝓡∂ 2) ↔ sw v ∈ H := fun v => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hmem : ∀ z ∈ H, B.toFun z ∉ S.marked := fun z hz => by
    rcases (show (0 : ℝ) ≤ z.2 from hz).eq_or_lt with h | h
    · obtain ⟨t, ht, hte⟩ : B.toFun z ∈ (T.edge (T.side p.1 p.2)).inner :=
        B.range_line ▸ ⟨z.1, by rw [show z = (z.1, (0 : ℝ)) from Prod.ext rfl h.symm]⟩
      exact hte ▸ (T.edge (T.side p.1 p.2)).notMem_marked t ht
    · obtain ⟨w, hw, hwe⟩ := B.upper z h
      exact hwe ▸ T.notMem_marked p.1 w hw.1
  set ψ : EuclideanHalfSpace 2 → S.punctured :=
    fun x => ⟨B.toFun (sw x.1), hmem _ ((hI _).1 (mem_range_self x))⟩
  have hswI : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ fun x : EuclideanHalfSpace 2 => sw ((𝓡∂ 2) x) :=
    sw.contDiff.contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2))
  have hψm : ∀ x : EuclideanHalfSpace 2, sw x.1 ∈ H := fun x => (hI _).1 (mem_range_self x)
  have hψs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ := fun x =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ x).1
      ((B.contMDiffOn.comp_contMDiff hswI fun y => hψm y) x)
  have hψinj : Injective ψ := fun x y h =>
    Subtype.ext (sw.injective (B.injOn (hψm x) (hψm y) (congrArg Subtype.val h)))
  have hψb : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → (𝓡∂ 2).IsBoundaryPoint (ψ x) := fun x hx => by
    refine (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb (B.range_line.subset ⟨x.1 1, ?_⟩))
    rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply,
      frontier_range_modelWithCornersEuclideanHalfSpace] at hx
    exact congrArg B.toFun (Prod.ext rfl (by simpa [sw] using hx))
  have hψd : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x) := fun x => by
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun H (sw ((𝓡∂ 2) x))
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) B.toFun H (sw ((𝓡∂ 2) x)) D :=
      ((B.contMDiffOn _ (hψm x)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ)
        (fun x : EuclideanHalfSpace 2 => sw ((𝓡∂ 2) x)) x
        ((sw : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      sw.hasFDerivAt.hasMFDerivAt.comp x ((𝓡∂ 2).hasMFDerivAt)
    have h3 := hasMFDerivWithinAt_univ.1
      (HasMFDerivWithinAt.comp (u := H) x h1 (h2.hasMFDerivWithinAt (s := univ))
        fun y _ => show sw ((𝓡∂ 2) y) ∈ H from hψm y)
    have hv : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : S.punctured → S.carrier) (ψ x) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have h4 := mfderiv_comp x hv ((hψs x).mdifferentiableAt (by simp))
    rw [show Subtype.val ∘ ψ = B.toFun ∘ (fun x : EuclideanHalfSpace 2 => sw ((𝓡∂ 2) x)) from rfl,
      h3.mfderiv] at h4
    set E : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x
    have hE : Injective E := fun v w h => by
      have := (DFunLike.congr_fun h4 v).trans ((congrArg
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : S.punctured → S.carrier) (ψ x))
        (show E v = E w from h)).trans (DFunLike.congr_fun h4 w).symm)
      exact sw.injective (B.injective_mfderivWithin _ (hψm x) this)
    exact ⟨hE, LinearMap.surjective_of_injective (f := E.toLinearMap) hE⟩
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  have : SecondCountableTopology S.punctured :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have hψo : IsOpenEmbedding ψ := .of_continuous_injective_isOpenMap hψs.continuous hψinj
    fun U hU => isOpen_image_of_boundary hU hψs.continuous.continuousOn hψinj.injOn
      fun x _ => hψb x
  have : Nonempty S.punctured := ⟨ψ ⟨0, le_rfl⟩⟩
  set toFun : ℝ × ℝ → S.punctured := fun z =>
    if h : z ∈ H then ⟨B.toFun z, hmem z h⟩ else ψ ⟨0, le_rfl⟩
  have htf : ∀ z (h : z ∈ H), toFun z = ψ ⟨sw.symm z, by
      have e : (sw.symm z) 0 = z.2 := congrArg Prod.snd (sw.apply_symm_apply z)
      exact e.symm ▸ h⟩ :=
    fun z h => by simp [toFun, h, ψ]
  have hψtf : ∀ x, toFun (sw x.1) = ψ x := fun x => dif_pos (hψm x)
  have htfinj : InjOn toFun H := fun z hz w hw h => by
    rw [htf z hz, htf w hw] at h
    exact sw.symm.injective (congrArg Subtype.val (hψinj h))
  have honly : ∀ q : Fin T.numFaces × Fin 3, T.side q.1 q.2 = T.side p.1 p.2 → q = p :=
    fun q hq => by
      obtain ⟨r, hr⟩ := Set.ncard_eq_one.1 (T.ncard_boundary _ hb)
      exact (hr.subset (show q ∈ _ from hq)).trans (hr.subset (show p ∈ _ from rfl)).symm
  refine ⟨⟨Ici 0, toFun, .inr ⟨rfl, hb⟩, ?_, hHdom ▸ htfinj, fun A hA => ?_, fun z hz => ?_, ?_,
    fun _ => 1, fun _ => .inl rfl, fun q _ y hy => by simpa using hy,
    fun q hq => (honly q hq).symm ▸ B, fun q hq z hz => ?_, fun q _ hi => ?_,
    fun c hc hsub => ?_, fun φ C hφ hC hfix hCsub h0 hbij hpos => ?_⟩⟩
  · rw [hHdom]
    intro z hz
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    exact (B.contMDiffOn z hz).congr (fun w hw => congrArg Subtype.val (dif_pos hw))
      (congrArg Subtype.val (dif_pos hz))
  · rw [hHdom, show toFun '' (A ∩ H) = ψ '' ((fun x => sw x.1) ⁻¹' A) from ?_]
    · exact hψo.isOpenMap _ (hA.preimage (sw.continuous.comp continuous_subtype_val))
    ext y
    constructor
    · rintro ⟨z, ⟨hzA, hzH⟩, rfl⟩
      refine ⟨_, ?_, (htf z hzH).symm⟩
      show sw (sw.symm z) ∈ A
      rwa [sw.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨hx, hψm x⟩, hψtf x⟩
  · rw [hHdom] at hz ⊢
    have hinv : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (invFun ψ) (range ψ) := by
      refine contMDiffOn_of_rightInvOn isOpen_univ hψo.isOpen_range hψs.contMDiffOn ?_
        (fun _ _ => mem_univ _) (fun y hy => invFun_eq hy) fun y _ => hψd _
      refine (continuousOn_open_iff hψo.isOpen_range).2 fun W hW => ?_
      rw [show range ψ ∩ invFun ψ ⁻¹' W = ψ '' W by
        ext y
        refine ⟨fun ⟨hy, hyW⟩ => ⟨_, hyW, invFun_eq hy⟩, ?_⟩
        rintro ⟨q, hq, rfl⟩
        exact ⟨mem_range_self q, by rwa [mem_preimage, leftInverse_invFun hψinj q]⟩]
      exact hψo.isOpenMap W hW
    have hr : toFun z ∈ range ψ := ⟨_, (htf z hz).symm⟩
    refine ((hswI _).comp _ (hinv.contMDiffAt (hψo.isOpen_range.mem_nhds hr))).congr_of_eventuallyEq
      ?_
    filter_upwards [hψo.isOpen_range.mem_nhds hr] with y ⟨x, hx⟩
    subst hx
    rw [comp_apply, leftInverse_invFun hψinj x, ← hψtf x]
    exact htfinj.leftInvOn_invFunOn (hψm x)
  · rw [← B.range_line]
    exact congrArg range (funext fun s => congrArg Subtype.val
      (dif_pos (show ((s, 0) : ℝ × ℝ) ∈ H from (le_refl (0 : ℝ) :))))
  · obtain rfl := honly q hq
    simp [toFun, show z ∈ H from hz]
  · obtain ⟨t, ht⟩ : ((T.edge (T.side p.1 p.2)).inner).Nonempty :=
      B.range_line ▸ range_nonempty _
    exact absurd (hb ht) ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hi ht))
  · refine ⟨p, rfl, (hc.resolve_right fun h => ?_).symm⟩
    have := hsub (-1) (by simp [h])
    norm_num at this
  · rw [hHdom] at hφ hfix hCsub hpos ⊢
    set G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun s v => sw.symm (φ s (sw v), (sw v).2)
    have hGm : ∀ s, MapsTo (G s) (range (𝓡∂ 2)) (range (𝓡∂ 2)) := fun s v hv => by
      rw [hI] at hv ⊢
      simpa [G, H] using hv
    have hGs : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => G q.1 q.2)
        (univ ×ˢ range (𝓡∂ 2)) :=
      sw.symm.contDiff.comp_contDiffOn ((hφ.comp
        (contDiff_fst.prodMk (sw.contDiff.comp contDiff_snd)).contDiffOn
          fun q hq => ⟨trivial, (hI _).1 hq.2⟩).prodMk
        (contDiff_snd.comp (sw.contDiff.comp contDiff_snd)).contDiffOn)
    set g : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun s => halfPlaneMap (G s)
    have hgv : ∀ s x, (𝓡∂ 2) (g s x) = G s ((𝓡∂ 2) x) := fun s x => coe_halfPlaneMap (hGm s) x
    have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        fun q : ℝ × EuclideanHalfSpace 2 => g q.1 q.2 := by
      refine (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2) (n := ∞)).comp_contMDiff
        (f := fun q : ℝ × EuclideanHalfSpace 2 => G q.1 ((𝓡∂ 2) q.2)) ?_
        fun q => hGm q.1 (mem_range_self q.2)
      exact hGs.contMDiffOn.comp_contMDiff (contMDiff_fst.prodMk_space
        ((ModelWithCorners.contMDiff (I := 𝓡∂ 2)).comp contMDiff_snd))
        fun q => ⟨trivial, mem_range_self q.2⟩
    have hgbij : ∀ s, Bijective (g s) := fun s => by
      have hb' := bijOn_horizontal (J := Ici (0 : ℝ)) fun y hy => hbij s y hy
      rw [hHdom] at hb'
      refine ⟨fun x y h => ?_, fun y => ?_⟩
      · have h' := congrArg (fun x => sw ((𝓡∂ 2) x)) h
        simp only [hgv, G, ContinuousLinearEquiv.apply_symm_apply] at h'
        exact (𝓡∂ 2).injective (sw.injective (hb'.injOn (hψm x) (hψm y) h'))
      · obtain ⟨z, hz, hzy⟩ := hb'.surjOn (hψm y)
        obtain ⟨x, hx⟩ := (hI (sw.symm z)).2 (by simpa using hz)
        exact ⟨x, (𝓡∂ 2).injective <| by
          rw [hgv, hx]; simp only [G, ContinuousLinearEquiv.apply_symm_apply, hzy]
          exact sw.symm_apply_apply _⟩
    have hgd : ∀ s x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g s) x) := fun s x => by
      have hφs : ContDiffOn ℝ ∞ (φ s) (univ ×ˢ Ici (0 : ℝ)) :=
        hHdom.symm ▸ hφ.comp (contDiff_prodMk_right s).contDiffOn fun w hw => ⟨trivial, hw⟩
      have hz : sw ((𝓡∂ 2) x) ∈ univ ×ˢ Ici (0 : ℝ) := hHdom.symm ▸ hψm x
      have hbd := bijective_fderivWithin_horizontal (uniqueDiffOn_Ici 0) hφs hz
        (by rw [hHdom]; exact hpos s _ (hψm x))
      have hmid : HasFDerivWithinAt (fun w => (φ s w, w.2))
          (fderivWithin ℝ (fun w => (φ s w, w.2)) (univ ×ˢ Ici (0 : ℝ)) (sw ((𝓡∂ 2) x)))
          (univ ×ˢ Ici (0 : ℝ)) (sw ((𝓡∂ 2) x)) :=
        ((hφs.prodMk contDiff_snd.contDiffOn).differentiableOn (by simp) _ hz).hasFDerivWithinAt
      have hG' : HasFDerivWithinAt (G s)
          ((sw.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
            ((fderivWithin ℝ (fun w => (φ s w, w.2)) (univ ×ˢ Ici (0 : ℝ)) (sw ((𝓡∂ 2) x))).comp
              (sw : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)))
          (range (𝓡∂ 2)) ((𝓡∂ 2) x) :=
        sw.symm.hasFDerivAt.comp_hasFDerivWithinAt _ (hmid.comp _ sw.hasFDerivAt.hasFDerivWithinAt
          fun v hv => hHdom.symm ▸ (hI v).1 hv)
      have hm : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (g s) x _ :=
        ⟨((hg.comp (contMDiff_const.prodMk contMDiff_id)).continuous).continuousAt,
          hG'.congr (by
            rintro _ ⟨y, rfl⟩
            show (𝓡∂ 2) (g s ((𝓡∂ 2).symm ((𝓡∂ 2) y))) = _
            rw [(𝓡∂ 2).left_inv, hgv]) (by
            show (𝓡∂ 2) (g s ((𝓡∂ 2).symm ((𝓡∂ 2) x))) = _
            rw [(𝓡∂ 2).left_inv, hgv])⟩
      rw [hm.mfderiv]
      exact sw.symm.bijective.comp (hbd.comp sw.bijective)
    obtain ⟨Φ, hΦ, hΦψ, hΦid, hΦout⟩ := exists_diffeomorph_extend hψo hψs hψd hg hgbij hgd
      (C := (fun x : EuclideanHalfSpace 2 => sw ((𝓡∂ 2) x)) ⁻¹' C)
      ((sw.toHomeomorph.isClosedEmbedding.comp (𝓡∂ 2).isClosedEmbedding).isCompact_preimage hC)
      fun s x hx => (𝓡∂ 2).injective <| by
        rw [hgv]
        have e : φ s (sw ((𝓡∂ 2) x)) = (sw ((𝓡∂ 2) x)).1 := hfix s _ (hψm x) hx
        simp only [G, e]
        exact sw.symm_apply_apply _
    refine ⟨Φ, hΦ, hΦid 0 (funext fun x => (𝓡∂ 2).injective <| by
      rw [hgv]; simp only [G, h0]; exact sw.symm_apply_apply _), fun s z hz => ?_,
      fun s y hy => hΦout s y fun ⟨x, hx, hxy⟩ => hy ⟨_, hx, (hψtf x).trans hxy⟩⟩
    rw [htf z hz, hΦψ, htf _ (show (φ s z, z.2) ∈ H from hz)]
    refine congrArg ψ ((𝓡∂ 2).injective ?_)
    rw [hgv]
    show G s (sw.symm z) = sw.symm (φ s z, z.2)
    simp only [G, ContinuousLinearEquiv.apply_symm_apply]

/-- Every edge has a chart along it. -/
theorem exists_edgeChart (T : IdealTriangulation S) (e : Fin T.numEdges) :
    Nonempty (T.EdgeChart e) := by
  obtain ⟨p, rfl⟩ := T.exists_side_eq e
  rcases (T.edge (T.side p.1 p.2)).isInterior_or_isBoundary with h | h
  · exact exists_edgeChart_interior h (T.exists_sideBand h isOpen_univ (subset_univ _)).choose
  · exact exists_edgeChart_boundary h (T.exists_halfBand p).some

end IdealTriangulation

end Canon

end
