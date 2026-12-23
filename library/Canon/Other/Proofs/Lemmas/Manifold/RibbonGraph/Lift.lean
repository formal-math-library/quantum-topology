import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OpenPiece
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# Ribbon graphs lifted into an embedded compact domain

A compact manifold, possibly with boundary, mapped injectively and smoothly with bijective
differentials into another receives every ribbon graph of that manifold which lies in the image,
with the coupons in its interior.

## Main definitions

* `Canon.EmbeddedRibbonGraph.lift`: the lifted graph, with the same numbering.

## Main results

* `Canon.contMDiffOn_invFun_range`: the inverse is smooth on the image;
* `Canon.EmbeddedRibbonGraph.strandsAlong_lift`, `Canon.EmbeddedRibbonGraph.couponsAlong_lift`,
  `Canon.EmbeddedRibbonGraph.image_image_lift`: what the lift covers.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {ι : L → M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ M] [IsManifold I ∞ L] in
/-- The image of a map with bijective differentials has unique derivatives. -/
theorem uniqueMDiffOn_range_of_bijective_differential (hι : ContMDiff I J ∞ ι)
    (hbij : ∀ z, Bijective (differential I J ι z)) : UniqueMDiffOn J (range ι) := by
  rw [← image_univ]
  exact UniqueMDiffOn.image_denseRange' uniqueMDiffOn_univ (f' := fun z ↦ mfderiv I J ι z)
    (fun z _ ↦ ((hι z).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt)
    fun z _ ↦ (hbij z).2.denseRange

variable [Nonempty L] [CompactSpace L] [T2Space M]

/-- The inverse of an injective map of a compact manifold with bijective differentials is smooth on
the image, also at the boundary. -/
theorem contMDiffOn_invFun_range (hι : ContMDiff I J ∞ ι) (hinj : Injective ι)
    (hbij : ∀ z, Bijective (differential I J ι z)) :
    ContMDiffOn J I ∞ (invFun ι) (range ι) := by
  have hemb := (hι.continuous.isClosedEmbedding hinj).isEmbedding
  have hc : ContinuousOn (invFun ι) (range ι) := by
    rw [continuousOn_iff_continuous_domRestrict, hemb.continuous_iff]
    exact continuous_subtype_val.congr fun y => (invFun_eq y.2).symm
  intro x hx
  set e := extChartAt J x
  have hs : ContMDiffOn 𝓘(ℝ, F) I ∞ (invFun ι ∘ e.symm) (e.target ∩ e.symm ⁻¹' range ι) :=
    contMDiffOn_of_comp_eq_on
      ((uniqueMDiffOn_range_of_bijective_differential hι hbij).uniqueDiffOn_target_inter x)
      isOpen_univ hι.contMDiffOn (fun z _ => hbij z)
      ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
      (hc.comp ((continuousOn_extChartAt_symm x).mono inter_subset_left) fun y hy => hy.2)
      (mapsTo_univ _ _) fun y hy => invFun_eq hy.2
  have hc' : ContMDiffOn J I ∞ ((invFun ι ∘ e.symm) ∘ e) (e.source ∩ range ι) :=
    hs.comp (contMDiffOn_extChartAt.mono (inter_subset_left.trans (extChartAt_source J x).subset))
      fun y hy => ⟨e.map_source hy.1, by rw [mem_preimage, e.left_inv hy.1]; exact hy.2⟩
  refine ((hc'.congr fun y hy => (congrArg (invFun ι) (e.left_inv hy.1)).symm) x
    ⟨mem_extChartAt_source x, hx⟩).mono_of_mem_nhdsWithin ?_
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds x)) self_mem_nhdsWithin

/-- Vectors of the target at points of the image, read in the source. -/
def liftVector (ι : L → M) (p : TangentBundle J M) : TangentBundle I L :=
  tangentMapWithin J I (invFun ι) (range ι) p

section Lift

variable (hι : ContMDiff I J ∞ ι) (hinj : Injective ι)
  (hbij : ∀ z, Bijective (differential I J ι z))

include hι hinj hbij

/-- A lifted vector is carried back to the vector. -/
theorem tangentMap_liftVector {p : TangentBundle J M} (hp : p.proj ∈ range ι) :
    tangentMap I J ι (liftVector (I := I) ι p) = p := by
  have hU := uniqueMDiffOn_range_of_bijective_differential hι hbij _ hp
  have h := tangentMapWithin_comp_at (I := J) (I' := I) (I'' := J) (f := invFun ι) (g := ι)
    (s := range ι) (u := univ) p (hι.mdifferentiable (by simp) _).mdifferentiableWithinAt
    (((contMDiffOn_invFun_range hι hinj hbij) _ hp).mdifferentiableWithinAt (by simp))
    (subset_univ _) hU
  rw [tangentMapWithin_univ] at h
  refine h.symm.trans ?_
  have hcongr : ∀ y ∈ range ι, (ι ∘ invFun ι) y = y := fun y hy => invFun_eq hy
  show (⟨(ι ∘ invFun ι) p.proj, mfderivWithin J J (ι ∘ invFun ι) (range ι) p.proj p.2⟩ :
    TangentBundle J M) = p
  rw [mfderivWithin_congr (f := id) (f₁ := ι ∘ invFun ι) hcongr (hcongr _ hp),
    mfderivWithin_id hU, hcongr _ hp]
  rfl

/-- Lifts of smooth framed curves in the image are smooth. -/
theorem contMDiffOn_liftVector {γ : ℝ → TangentBundle J M} {D : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) J.tangent ∞ γ D) (hm : ∀ t ∈ D, (γ t).proj ∈ range ι) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t => liftVector (I := I) ι (γ t)) D :=
  ((contMDiffOn_invFun_range hι hinj hbij).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    (uniqueMDiffOn_range_of_bijective_differential hι hbij)).comp hγ fun t ht => hm t ht

/-- The velocity of a lifted curve is carried to that of the curve. -/
theorem differential_velocity_lift {γ : ℝ → TangentBundle J M} {D : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) J.tangent ∞ γ D) (hm : ∀ t ∈ D, (γ t).proj ∈ range ι)
    (hD : UniqueDiffOn ℝ D) {t : ℝ} (ht : t ∈ D) :
    differential I J ι (invFun ι (γ t).proj)
        (mfderivWithin 𝓘(ℝ) I (fun u => (liftVector (I := I) ι (γ u)).proj) D t (1 : ℝ) : E) =
      (mfderivWithin 𝓘(ℝ) J (fun u => (γ u).proj) D t (1 : ℝ) : F) := by
  have hc : ContMDiffOn 𝓘(ℝ) I ∞ (fun u => (liftVector (I := I) ι (γ u)).proj) D :=
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : L → Type _)).comp_contMDiffOn
      (contMDiffOn_liftVector hι hinj hbij hγ hm)
  have h := mfderiv_comp_mfderivWithin t
    ((hι (liftVector (I := I) ι (γ t)).proj).mdifferentiableAt (by simp))
    ((hc t ht).mdifferentiableWithinAt (by simp)) (hD t ht).uniqueMDiffWithinAt
  rw [mfderivWithin_congr (f := fun u => (γ u).proj)
    (f₁ := ι ∘ fun u => (liftVector (I := I) ι (γ u)).proj) (fun u hu => invFun_eq (hm u hu))
    (invFun_eq (hm t ht))] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm

omit hι hinj hbij [FiniteDimensional ℝ E] [IsManifold I ∞ L] [FiniteDimensional ℝ F] [IsManifold J ∞ M]
  [CompactSpace L] [T2Space M] in
/-- A lifted framed curve is nowhere tangent to its field if the curve is not. -/
theorem linearIndependent_lift {p : M} {w f : F} {w' f' : E}
    (hw : differential I J ι (invFun ι p) w' = w) (hf : differential I J ι (invFun ι p) f' = f)
    (h : LinearIndependent ℝ ![w, f]) : LinearIndependent ℝ ![w', f'] := by
  refine LinearIndependent.of_comp (differential I J ι (invFun ι p)).toLinearMap ?_
  convert h using 1
  ext i
  fin_cases i <;> simp [hw, hf]

end Lift

namespace EmbeddedRibbonGraph

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (G : EmbeddedRibbonGraph κ Coupon J M) (hι : ContMDiff I J ∞ ι) (hinj : Injective ι)
  (hbij : ∀ z, Bijective (differential I J ι z)) (himage : G.image ⊆ range ι)
  (hint : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, range ι ∈ 𝓝 (G.coupon c p))

include himage in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty L] [CompactSpace L] [T2Space M]
  [TopologicalSpace L] in
/-- The strands lie in the image. -/
lemma band_proj_mem_range (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    (G.band e t).proj ∈ range ι :=
  himage (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))

include himage in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty L] [CompactSpace L] [T2Space M]
  [TopologicalSpace L] in
/-- The circles lie in the image. -/
lemma loop_proj_mem_range (i : Fin G.numLoops) {t : ℝ} (ht : t ∈ (univ : Set ℝ)) :
    (G.loop i t).proj ∈ range ι :=
  G.band_proj_mem_range himage (Sum.inl i) ht

include himage in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty L] [CompactSpace L] [T2Space M]
  [TopologicalSpace L] in
/-- The arcs lie in the image. -/
lemma edge_proj_mem_range (i : Fin G.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (G.edge i t).proj ∈ range ι :=
  G.band_proj_mem_range himage (Sum.inr i) ht

include hint in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty L] [CompactSpace L] [T2Space M]
  [TopologicalSpace L] in
/-- A square of a coupon extends into the interior of the image. -/
lemma exists_clamp_interior (c : Fin G.numCoupons) :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ (∀ p ∈ Icc (0 : ℝ × ℝ) 1, ρ =ᶠ[𝓝 p] id) ∧
      ∀ p, G.coupon c (ρ p) ∈ interior (range ι) :=
  exists_square_clamp (isOpen_interior.preimage (G.smooth_coupon c).continuous)
    fun p hp => mem_interior_iff_mem_nhds.2 (hint c p hp)

/-- The square of a coupon read in the source, extended inside the image. -/
def liftCoupon (c : Fin G.numCoupons) (p : ℝ × ℝ) : L :=
  invFun ι (G.coupon c ((G.exists_clamp_interior hint c).choose p))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompactSpace L] [T2Space M]
  [TopologicalSpace L] in
/-- On the square the lift is carried to the coupon. -/
lemma apply_liftCoupon (c : Fin G.numCoupons) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    ι (G.liftCoupon hint c p) = G.coupon c p := by
  rw [liftCoupon, ((G.exists_clamp_interior hint c).choose_spec.2.1 p hp).self_of_nhds]
  exact invFun_eq (mem_of_mem_nhds (hint c p hp) : G.coupon c p ∈ range ι)

include hι hinj hbij in
/-- The lifted square is smooth. -/
lemma contMDiff_liftCoupon (c : Fin G.numCoupons) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G.liftCoupon hint c) :=
  (contMDiffOn_invFun_range hι hinj hbij).comp_contMDiff
    ((G.smooth_coupon c).comp (G.exists_clamp_interior hint c).choose_spec.1.contMDiff)
    fun p => interior_subset ((G.exists_clamp_interior hint c).choose_spec.2.2 p)

include hι hinj hbij in
/-- The differential of the lifted square is carried to that of the coupon. -/
lemma differential_liftCoupon (c : Fin G.numCoupons) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (v : ℝ × ℝ) :
    differential I J ι (G.liftCoupon hint c p)
        (differential 𝓘(ℝ, ℝ × ℝ) I (G.liftCoupon hint c) p v) =
      differential 𝓘(ℝ, ℝ × ℝ) J (G.coupon c) p v := by
  have hev : ι ∘ G.liftCoupon hint c =ᶠ[𝓝 p] G.coupon c := by
    filter_upwards [(G.exists_clamp_interior hint c).choose_spec.2.1 p hp] with q hq
    show ι (invFun ι _) = _
    rw [invFun_eq (interior_subset ((G.exists_clamp_interior hint c).choose_spec.2.2 q) :
      _ ∈ range ι), hq, id]
  have h := mfderiv_comp p ((hι _).mdifferentiableAt (by simp))
    (((G.contMDiff_liftCoupon hι hinj hbij hint c) p).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq] at h
  exact (DFunLike.congr_fun h v).symm

/-- A graph in the image, lifted. -/
def lift : EmbeddedRibbonGraph κ Coupon I L where
  numLoops := G.numLoops
  numEdges := G.numEdges
  numCoupons := G.numCoupons
  numEnds := G.numEnds
  loop i t := liftVector ι (G.loop i t)
  edge i t := liftVector ι (G.edge i t)
  coupon := G.liftCoupon hint
  loopColour := G.loopColour
  edgeColour := G.edgeColour
  label := G.label
  endpoint := G.endpoint
  isFramedLinkBand :=
    { smooth := fun i => contMDiffOn_univ.1 (contMDiffOn_liftVector hι hinj hbij
        (G.isFramedLinkBand.smooth i).contMDiffOn
        fun t ht => G.loop_proj_mem_range himage i ht)
      periodic := fun i t => congrArg (liftVector ι) (G.isFramedLinkBand.periodic i t)
      injective := fun i j s t h => G.isFramedLinkBand.injective i j s t <| by
        rw [← invFun_eq (G.loop_proj_mem_range himage i (mem_univ s)),
          ← invFun_eq (G.loop_proj_mem_range himage j (mem_univ t))]
        exact congrArg ι h
      independent := fun i t => by
        have hm : ∀ u ∈ (univ : Set ℝ), (G.loop i u).proj ∈ range ι :=
          fun u hu => G.loop_proj_mem_range himage i hu
        have h1 := differential_velocity_lift hι hinj hbij
          (G.isFramedLinkBand.smooth i).contMDiffOn hm uniqueDiffOn_univ (mem_univ t)
        rw [mfderivWithin_univ, mfderivWithin_univ] at h1
        exact linearIndependent_lift (E := E) (F := F) h1 (congrArg (fun z : TangentBundle J M => (z.2 : F))
          (tangentMap_liftVector hι hinj hbij (hm t (mem_univ t))))
          (G.isFramedLinkBand.independent i t) }
  smooth_edge i := contMDiffOn_liftVector hι hinj hbij (G.smooth_edge i)
    fun t ht => G.edge_proj_mem_range himage i ht
  independent_edge i t ht := by
    have hm : ∀ u ∈ Icc (0 : ℝ) 1, (G.edge i u).proj ∈ range ι :=
      fun u hu => G.edge_proj_mem_range himage i hu
    exact linearIndependent_lift (E := E) (F := F)
      (differential_velocity_lift hι hinj hbij (G.smooth_edge i) hm
        (uniqueDiffOn_Icc zero_lt_one) ht)
      (congrArg (fun z : TangentBundle J M => (z.2 : F))
        (tangentMap_liftVector hι hinj hbij (hm t ht)))
      (G.independent_edge i t ht)
  smooth_coupon := G.contMDiff_liftCoupon hι hinj hbij hint
  immersed_coupon c p hp v w h := by
    refine G.immersed_coupon c p hp ?_
    rw [← G.differential_liftCoupon hι hinj hbij hint c hp v,
      ← G.differential_liftCoupon hι hinj hbij hint c hp w, h]
  injOn_edge x hx y hy h := G.injOn_edge hx hy <| by
    show (G.edge x.1 x.2).proj = (G.edge y.1 y.2).proj
    rw [← invFun_eq (G.edge_proj_mem_range himage x.1 hx),
      ← invFun_eq (G.edge_proj_mem_range himage y.1 hy)]
    exact congrArg ι h
  injOn_coupon x hx y hy h := G.injOn_coupon hx hy <| by
    show G.coupon x.1 x.2 = G.coupon y.1 y.2
    rw [← G.apply_liftCoupon hint x.1 hx, ← G.apply_liftCoupon hint y.1 hy]
    exact congrArg ι h
  loop_ne_edge i j s t ht h := G.loop_ne_edge i j s t ht <| by
    rw [← invFun_eq (G.loop_proj_mem_range himage i (mem_univ s)),
      ← invFun_eq (G.edge_proj_mem_range himage j ht)]
    exact congrArg ι h
  loop_notMem_coupon i s c := fun ⟨p, hp, h⟩ => G.loop_notMem_coupon i s c ⟨p, hp, by
    rw [← G.apply_liftCoupon hint c hp,
      ← invFun_eq (G.loop_proj_mem_range himage i (mem_univ s))]
    exact congrArg ι h⟩
  edge_notMem_coupon i t ht c := fun ⟨p, hp, h⟩ => G.edge_notMem_coupon i t ht c ⟨p, hp, by
    rw [← G.apply_liftCoupon hint c hp,
      ← invFun_eq (G.edge_proj_mem_range himage i (Ioo_subset_Icc_self ht))]
    exact congrArg ι h⟩
  end_notMem_coupon i b e he c := fun ⟨p, hp, h⟩ => G.end_notMem_coupon i b e he c ⟨p, hp, by
    rw [← G.apply_liftCoupon hint c hp,
      ← invFun_eq (G.edge_proj_mem_range himage i (arcEnd_mem_Icc b))]
    exact congrArg ι h⟩
  attached i b c p h := by
    obtain ⟨h1, h2, h3, a, e, ha, hae, hv, hf⟩ := G.attached i b c p h
    have hp := (G.label c).portPoint_mem p
    have hb := G.edge_proj_mem_range himage i (arcEnd_mem_Icc b)
    have hpt : (liftVector (I := I) ι (G.edge i ((b : ℕ) : ℝ))).proj =
        G.liftCoupon hint c ((G.label c).portPoint p) :=
      hinj ((invFun_eq hb).trans (h3.trans (G.apply_liftCoupon hint c hp).symm))
    refine ⟨h1, h2, hpt, a, e, ha, hae, ?_, ?_⟩
    · refine (hbij (invFun ι (G.edge i ((b : ℕ) : ℝ)).proj)).1 ?_
      rw [differential_velocity_lift hι hinj hbij (G.smooth_edge i)
        (fun u hu => G.edge_proj_mem_range himage i hu) (uniqueDiffOn_Icc zero_lt_one)
        (arcEnd_mem_Icc b), hv, map_smul,
        show invFun ι (G.edge i ((b : ℕ) : ℝ)).proj = _ from hpt,
        G.differential_liftCoupon hι hinj hbij hint c hp]
    · refine (hbij (invFun ι (G.edge i ((b : ℕ) : ℝ)).proj)).1 ?_
      refine (congrArg (fun z : TangentBundle J M => (z.2 : F))
        (tangentMap_liftVector hι hinj hbij hb)).trans (hf.trans ?_)
      rw [map_smul, show invFun ι (G.edge i ((b : ℕ) : ℝ)).proj = _ from hpt,
        G.differential_liftCoupon hι hinj hbij hint c hp]

/-- A lifted strand is carried back, with its framing. -/
theorem tangentMap_band_lift (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    tangentMap I J ι ((G.lift hι hinj hbij himage hint).band e t) = G.band e t := by
  rcases e with i | i <;>
    exact tangentMap_liftVector hι hinj hbij (G.band_proj_mem_range himage _ ht)

/-- The velocity of a lifted strand is carried to that of the strand. -/
theorem differential_velocity_lift_strand (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    differential I J ι ((G.lift hι hinj hbij himage hint).curve e t)
        ((G.lift hι hinj hbij himage hint).velocity e t : E) = (G.velocity e t : F) := by
  rcases e with i | i
  · exact differential_velocity_lift hι hinj hbij (G.isFramedLinkBand.smooth i).contMDiffOn
      (fun u hu => G.band_proj_mem_range himage (Sum.inl i) hu) uniqueDiffOn_univ ht
  · exact differential_velocity_lift hι hinj hbij (G.smooth_edge i)
      (fun u hu => G.band_proj_mem_range himage (Sum.inr i) hu) (uniqueDiffOn_Icc zero_lt_one) ht

/-- The lift covers the preimage. -/
theorem image_image_lift : ι '' (G.lift hι hinj hbij himage hint).image = G.image := by
  have hs : ∀ (e : G.Strand), ∀ t ∈ G.domain e,
      ι ((G.lift hι hinj hbij himage hint).curve e t) = G.curve e t := fun e t ht =>
    congrArg (fun z : TangentBundle J M => z.proj) (G.tangentMap_band_lift hι hinj hbij himage hint e ht)
  ext x
  constructor
  · rintro ⟨_, h | h, rfl⟩
    · obtain ⟨(e : G.Strand), t, (ht : t ∈ G.domain e), rfl⟩ := mem_iUnion.1 h
      exact .inl (mem_iUnion.2 ⟨e, t, ht, (hs e t ht).symm⟩)
    · obtain ⟨(c : Fin G.numCoupons), p, hp, rfl⟩ := mem_iUnion.1 h
      exact .inr (mem_iUnion.2 ⟨c, p, hp, (G.apply_liftCoupon hint c hp).symm⟩)
  · rintro (h | h)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩), hs e t ht⟩
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, .inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩), G.apply_liftCoupon hint c hp⟩

/-- Carried back, the coupons of the lift are those of the graph. -/
theorem couponsAlong_lift :
    (G.lift hι hinj hbij himage hint).couponsAlong ι = G.couponsAlong id :=
  congrArg range (funext fun c => Prod.ext rfl (funext fun p => G.apply_liftCoupon hint c p.2))

/-- Carried back, the strands of the lift cover what those of the graph cover. -/
theorem strandsAlong_lift :
    (G.lift hι hinj hbij himage hint).strandsAlong J ι univ = G.strandsAlong J id univ := by
  have key : ∀ (e : G.Strand), ∀ t ∈ G.domain e,
      (((G.lift hι hinj hbij himage hint).strandColour e,
        (⟨ι ((G.lift hι hinj hbij himage hint).curve e t),
          differential I J ι ((G.lift hι hinj hbij himage hint).curve e t)
            ((G.lift hι hinj hbij himage hint).band e t).2⟩ : TangentBundle J M),
        (fun a : ℝ => a • differential I J ι ((G.lift hι hinj hbij himage hint).curve e t)
          ((G.lift hι hinj hbij himage hint).velocity e t : E)) '' Ioi 0) :
          κ × TangentBundle J M × Set F) =
      (G.strandColour e, (⟨id (G.curve e t),
          differential J J id (G.curve e t) (G.band e t).2⟩ : TangentBundle J M),
        (fun a : ℝ => a • differential J J id (G.curve e t) (G.velocity e t : F)) '' Ioi 0) := by
    intro e t ht
    have hd : differential J J (id : M → M) (G.curve e t) = ContinuousLinearMap.id ℝ F :=
      mfderiv_id
    refine Prod.ext (by rcases e with i | i <;> rfl) (Prod.ext ?_ ?_)
    · rw [hd]
      exact G.tangentMap_band_lift hι hinj hbij himage hint e ht
    · rw [hd]
      simp only [G.differential_velocity_lift_strand hι hinj hbij himage hint e ht]
      rfl
  ext q
  constructor
  · rintro ⟨(e : G.Strand), t, (ht : t ∈ G.domain e), -, rfl⟩
    exact ⟨e, t, ht, mem_univ _, key e t ht⟩
  · rintro ⟨e, t, ht, -, rfl⟩
    exact ⟨e, t, ht, mem_univ _, (key e t ht).symm⟩

end EmbeddedRibbonGraph

end Canon

end
