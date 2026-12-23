/-
The pieces of a 3-manifold cut along a band as manifolds with boundary.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Band
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# The pieces beside a band

An open product neighbourhood `c : S × ℝ → M` of a compact set `S` in the interior of a
3-manifold leaves the complement of the open band `c (S × (-1, 1))`.  Each of its components is
open in it, and near each of its points off the two ends of the band it is all of `M`.  So it has
as boundary the ends and the boundary of `M` in it, it is orientable with `M`, and, if no
component of the ends lies in a ball, irreducible with `M`.

## Main results

* `NormalSurfaces.TorusUniqueness.manifoldBoundary_piece`
* `NormalSurfaces.TorusUniqueness.isTopologicalManifoldWithBoundary_piece`
* `NormalSurfaces.TorusUniqueness.isOrientableManifold_piece`
* `NormalSurfaces.TorusUniqueness.isIrreducible_piece`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace NormalSurfaces.TorusUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M} {c : ↥S × ℝ → M}

/-- The points of a thickened sphere are interior points. -/
theorem mem_manifoldInterior_of_sphere_prod {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (σ : Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {b : Z × Ioo (-1 : ℝ) 1 → Y}
    (hb : IsOpenEmbedding b) (q : Z × Ioo (-1 : ℝ) 1) : b q ∈ Canon.manifoldInterior 3 Y := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : Nonempty (Z × Ioo (-1 : ℝ) 1) := ⟨q⟩
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨q.2⟩
  have hsrc : b q ∈ ((hb.toOpenPartialHomeomorph b).symm).source := by simp
  refine (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff _ hsrc).2 ?_
  rw [hb.toOpenPartialHomeomorph_left_inv]
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨((σ.toOpenPartialHomeomorph.trans
      (chartAt (EuclideanSpace ℝ (Fin 2)) (σ q.1))).prod
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)).trans
      L.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

section Piece

variable (hS : IsCompact S) (hc : IsOpenEmbedding c) {x : M}
  (hx : x ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
include hS hc in
/-- The closed band of a collar of a compact set is closed. -/
theorem isClosed_band : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have h : {p : ↥S × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 := by ext p; simp
  rw [h]
  exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed

include hS hc hx in
/-- A piece is the cut manifold near each of its points. -/
theorem exists_isOpen_inter_cut :
    ∃ O, IsOpen O ∧ O ∩ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ =
      connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x := by
  have := (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)
    (M := M)).locallyPathConnectedSpace
  have := TorusFamily.locallyConnectedSpace_compl_band hc (isClosed_band hS hc)
  obtain ⟨O, hO, hO'⟩ := IsInducing.subtypeVal.isOpen_iff.1
    (isOpen_connectedComponent (x := (⟨x, hx⟩ : ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)))
  exact ⟨O, hO, by rw [connectedComponentIn_eq_image hx, ← hO', Subtype.image_preimage_coe,
    inter_comm]⟩

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
include hc hx in
/-- A piece is closed. -/
theorem isClosed_piece :
    IsClosed (connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) := by
  rw [connectedComponentIn_eq_image hx]
  exact (TorusFamily.isClosed_compl_band hc).isClosedEmbedding_subtypeVal.isClosedMap _
    isClosed_connectedComponent

include hS hc hx in
/-- Off the ends of the band a piece is open in the manifold. -/
theorem mem_nhds_piece {z : M}
    (hz : z ∈ connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x)
    (hze : z ∉ c '' {p | p.2 = 1 ∨ p.2 = -1}) :
    connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x ∈ 𝓝 z := by
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_inter_cut hS hc hx
  have hzB : z ∉ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
    rintro ⟨p, hp, rfl⟩
    refine connectedComponentIn_subset _ _ hz ⟨p, ⟨?_, ?_⟩, rfl⟩
    · exact hp.1.lt_of_ne fun e => hze ⟨p, .inr e.symm, rfl⟩
    · exact hp.2.lt_of_ne fun e => hze ⟨p, .inl e, rfl⟩
  refine Filter.mem_of_superset
    ((hO.inter (isClosed_band hS hc).isOpen_compl).mem_nhds ⟨(hOeq.symm ▸ hz :).1, hzB⟩) ?_
  rintro y ⟨hyO, hyB⟩
  exact hOeq ▸ ⟨hyO, fun ⟨p, hp, e⟩ => hyB ⟨p, Ioo_subset_Icc_self hp, e⟩⟩

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
include hS hc in
/-- The two ends of the band form a closed set. -/
theorem isClosed_ends : IsClosed (c '' {p | p.2 = 1 ∨ p.2 = -1}) :=
  TorusFamily.isClosed_image_of_subset_band hc (isClosed_band hS hc)
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const))
    fun p hp => by rcases hp with h | h <;> simp [h]

include hS hc hx in
/-- A piece less the ends of the band, as an open part of the manifold. -/
theorem exists_partialHomeomorph_piece :
    ∃ ι : OpenPartialHomeomorph ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) M,
      ι.source = Subtype.val ⁻¹' (c '' {p | p.2 = 1 ∨ p.2 = -1})ᶜ ∧ ∀ y, ι y = y := by
  classical
  let P := connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x
  let E := c '' {p : ↥S × ℝ | p.2 = 1 ∨ p.2 = -1}
  let p₀ : P := ⟨x, mem_connectedComponentIn hx⟩
  let inv : M → P := fun z => if h : z ∈ P then ⟨z, h⟩ else p₀
  have hinv : ∀ z, z ∈ P → (inv z : M) = z := fun z h => by simp [inv, h]
  exact ⟨{
    toFun := Subtype.val
    invFun := inv
    source := Subtype.val ⁻¹' Eᶜ
    target := P ∩ Eᶜ
    map_source' := fun y hy => ⟨y.2, hy⟩
    map_target' := fun z hz => show (inv z : M) ∈ Eᶜ from (hinv z hz.1).symm ▸ hz.2
    left_inv' := fun y _ => Subtype.ext (hinv y y.2)
    right_inv' := fun z hz => hinv z hz.1
    open_source := (isClosed_ends hS hc).isOpen_compl.preimage continuous_subtype_val
    open_target := isOpen_iff_mem_nhds.2 fun z hz => Filter.inter_mem
      (mem_nhds_piece hS hc hx hz.1 hz.2) ((isClosed_ends hS hc).isOpen_compl.mem_nhds hz.2)
    continuousOn_toFun := continuous_subtype_val.continuousOn
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
      (continuousOn_id.congr fun z hz => hinv z hz.1) }, rfl, fun _ => rfl⟩

include hS hc hx in
/-- Off the ends of the band the boundary of a piece is that of the manifold. -/
theorem mem_manifoldBoundary_piece_iff
    {y : ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x)}
    (hy : (y : M) ∉ c '' {p | p.2 = 1 ∨ p.2 = -1}) :
    y ∈ Canon.manifoldBoundary 3 ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) ↔
      (y : M) ∈ (𝓡∂ 3).boundary M := by
  obtain ⟨ι, hι, hιv⟩ := exists_partialHomeomorph_piece hS hc hx
  rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff ι (hι.symm ▸ hy), hιv,
    Canon.manifoldBoundary_eq_boundary]

include hc in
/-- The ends of the band are no interior points of the piece. -/
theorem mem_manifoldBoundary_piece_of_mem_ends
    {y : ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x)}
    (hy : (y : M) ∈ c '' {p | p.2 = 1 ∨ p.2 = -1}) :
    y ∈ Canon.manifoldBoundary 3 ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) := by
  rintro ⟨e, he⟩
  obtain ⟨⟨s, σ⟩, hσ, hp⟩ := hy
  have hf : ContinuousOn (fun v => (e.symm v : M)) e.target :=
    continuous_subtype_val.comp_continuousOn e.continuousOn_symm
  have hopen := (Canon.isOpen_image_and_subset_manifoldInterior
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace e.open_target hf
    (Subtype.val_injective.comp_injOn e.symm.injOn)).1
  have hσ' : c (s, σ) ∈ (fun v => (e.symm v : M)) '' e.target :=
    ⟨e y, e.map_source he, by show (e.symm (e y) : M) = _; rw [e.left_inv he]; exact hp.symm⟩
  have hcur : Filter.Tendsto (fun δ : ℝ => c (s, σ * (1 - δ))) (𝓝[>] 0) (𝓝 (c (s, σ))) :=
    ((hc.continuous.comp (by fun_prop : Continuous fun δ : ℝ => (s, σ * (1 - δ)))).tendsto' 0
      (c (s, σ)) (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, ⟨v, -, hv⟩, hδ⟩ := ((hcur.eventually (hopen.mem_nhds hσ')).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hmem := connectedComponentIn_subset _ _ (e.symm v).2
  exact hmem ⟨(s, σ * (1 - δ)), by
    rcases hσ with h | h <;> simp only at h <;> subst h <;> constructor <;>
      nlinarith [hδ.1, hδ.2], hv.symm⟩

include hS hc hx in
/-- The boundary of a piece consists of the ends of the band and of the boundary of the manifold
in it. -/
theorem manifoldBoundary_piece :
    Canon.manifoldBoundary 3 ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) =
      Subtype.val ⁻¹' (c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M) := by
  ext y
  by_cases hy : (y : M) ∈ c '' {p | p.2 = 1 ∨ p.2 = -1}
  · exact iff_of_true (mem_manifoldBoundary_piece_of_mem_ends hc hy) (.inl hy)
  · exact (mem_manifoldBoundary_piece_iff hS hc hx hy).trans
      ⟨.inr, fun h => h.resolve_left hy⟩

include hS hc hx in
/-- A piece beside a band about a surface is a manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_piece
    (hsurf : Canon.manifoldInterior 2 S = univ) :
    Canon.IsTopologicalManifoldWithBoundary 3
      ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) := by
  refine ⟨inferInstance, inferInstance, fun y => ?_⟩
  by_cases hy : (y : M) ∈ c '' {p | p.2 = 1 ∨ p.2 = -1}
  swap
  · obtain ⟨ι, hι, -⟩ := exists_partialHomeomorph_piece hS hc hx
    exact ⟨ι.trans (chartAt (EuclideanHalfSpace 3) (ι y)),
      by simp [hι, hy]⟩
  obtain ⟨⟨s, σ⟩, hσ, hp⟩ := hy
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> simp only at h <;> subst h <;> norm_num
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσσ
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_inter_cut hS hc hx
  obtain ⟨k, hk⟩ : s ∈ Canon.manifoldInterior 2 S := hsurf ▸ mem_univ _
  have : Nonempty (↥S × ℝ) := ⟨(s, σ)⟩
  let L : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun a => !₂[a.2, a.1 0, a.1 1]
      invFun := fun v => (!₂[v 1, v 2], v 0)
      left_inv := fun a => Prod.ext (PiLp.ext fun l => by fin_cases l <;> simp) (by simp)
      right_inv := fun v => PiLp.ext fun l => by fin_cases l <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let h : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ σ hσ0).trans (Homeomorph.addRight (-1))
  let K := hc.toOpenPartialHomeomorph c
  let B : Set M := O ∩ c '' {p | 0 < σ * p.2}
  have hB : IsOpen B :=
    hO.inter (hc.isOpenMap _ (isOpen_lt continuous_const (by fun_prop)))
  let e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    (K.symm.trans ((k.prod h.toOpenPartialHomeomorph).trans L.toOpenPartialHomeomorph)).restrOpen
      B hB
  have hK : ∀ p : ↥S × ℝ, K.symm (c p) = p := fun p => K.left_inv (mem_univ p)
  have hiff : ∀ z ∈ e.source,
      z ∈ connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x ↔ 0 ≤ e z 0 := by
    rintro _ ⟨-, hzO, ⟨u, t⟩, ht, rfl⟩
    have he0 : e (c (u, t)) 0 = σ * t - 1 := by
      show L ((k.prod h.toOpenPartialHomeomorph) (K.symm (c (u, t)))) 0 = σ * t - 1
      rw [hK]
      simp [L, h, sub_eq_add_neg]
    have ht' : 0 < σ * t := ht
    rw [he0, ← hOeq, sub_nonneg]
    refine ⟨fun hz => not_lt.1 fun hlt => hz.2 ⟨(u, t), abs_lt.1 ?_, rfl⟩, fun hle => ⟨hzO, ?_⟩⟩
    · rw [show |t| = |σ * t| by
        rw [abs_mul, show |σ| = 1 by rcases hσ with h | h <;> simp only at h <;> simp [h],
          one_mul], abs_of_pos ht']
      exact hlt
    · rintro ⟨q, hq, hqe⟩
      rw [hc.injective hqe] at hq
      rcases hσ with h | h <;> simp only at h <;> subst h <;> linarith [hq.1, hq.2]
  refine ⟨Canon.halfChart e y hiff, ?_⟩
  show (y : M) ∈ e.source
  rw [← hp]
  refine ⟨?_, (hOeq.symm ▸ (hp ▸ y.2) :).1, (s, σ), by show 0 < σ * σ; linarith, rfl⟩
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
    mem_preimage, hK]
  exact ⟨⟨(s, σ), trivial, rfl⟩, ⟨⟨hk, trivial⟩, trivial⟩⟩

include hS hc hx in
/-- A piece of an orientable manifold is orientable. -/
theorem isOrientableManifold_piece (hsurf : Canon.manifoldInterior 2 S = univ)
    (hM : Canon.IsOrientableManifold 3 M) :
    Canon.IsOrientableManifold 3
      ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) := by
  obtain ⟨ι, hι, -⟩ := exists_partialHomeomorph_piece hS hc hx
  refine Canon.isOrientableManifold_of_partialHomeomorph
    (isTopologicalManifoldWithBoundary_piece hS hc hx hsurf) hM ι fun y hy => ?_
  rw [hι]
  exact fun hye => mem_manifoldBoundary_piece_of_mem_ends hc hye hy

include hS hc hx in
/-- A piece of an irreducible manifold is irreducible when no component of the ends of the band
lies in a ball. -/
theorem isIrreducible_piece (hsurf : Canon.manifoldInterior 2 S = univ)
    (hM : Canon.IsIrreducible M)
    (hball : ∀ z ∈ c '' {p | p.2 = 1 ∨ p.2 = -1},
      ∀ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f →
      ¬ connectedComponentIn (c '' {p | p.2 = 1 ∨ p.2 = -1}) z ⊆ range f) :
    Canon.IsIrreducible ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) := by
  refine ⟨isTopologicalManifoldWithBoundary_piece hS hc hx hsurf, ?_⟩
  set P := connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x
  intro S₀ hS₀ ⟨b, hb, hb0⟩
  set E := c '' {p : ↥S × ℝ | p.2 = 1 ∨ p.2 = -1}
  obtain ⟨σ⟩ := hS₀
  obtain ⟨ι, hι, hιv⟩ := exists_partialHomeomorph_piece hS hc hx
  -- the bicollar misses the ends
  have hbE : ∀ q, (b q : M) ∉ E := fun q hq =>
    mem_manifoldBoundary_piece_of_mem_ends hc hq (mem_manifoldInterior_of_sphere_prod σ hb q)
  have hb' : IsOpenEmbedding fun q => (b q : M) := by
    refine ⟨IsEmbedding.subtypeVal.comp hb.isEmbedding, ?_⟩
    rw [range_comp' (Subtype.val : P → M) b,
      show (Subtype.val : P → M) '' range b = ι '' range b from image_congr fun y _ => (hιv y).symm]
    exact ι.isOpen_image_of_subset_source hb.isOpen_range
      (range_subset_iff.2 fun q => hι ▸ hbE q)
  -- the ball in the manifold
  let e₀ : S₀ ≃ₜ ↥(Subtype.val '' S₀) := IsEmbedding.subtypeVal.homeomorphImage S₀
  obtain ⟨f, hf, hfS⟩ := hM.2 (Subtype.val '' S₀) ⟨e₀.symm.trans σ⟩
    ⟨fun q => (b (e₀.symm q.1, q.2) : M), hb'.comp
      (e₀.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding, fun y => by
        show (b (e₀.symm y, _) : M) = y
        rw [hb0]
        exact congrArg Subtype.val (e₀.apply_symm_apply y)⟩
  classical
  let j : (EuclideanSpace ℝ (Fin 3)) → M := fun v =>
    if hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then f ⟨v, hv⟩
    else f ⟨0, mem_closedBall_self zero_le_one⟩
  have hjf : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, j p = f p := fun p => dif_pos p.2
  have hjc : ContinuousOn j (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    (hf.continuous.congr fun p => (hjf p).symm)
  have hji : InjOn j (closedBall 0 1) := fun v hv w hw e => congrArg Subtype.val
    (hf.injective ((hjf ⟨v, hv⟩).symm.trans (e.trans (hjf ⟨w, hw⟩))))
  have hopen : IsOpen (j '' ball 0 1) := (Canon.isOpen_image_and_subset_manifoldInterior
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace isOpen_ball
    (hjc.mono ball_subset_closedBall) (hji.mono ball_subset_closedBall)).1
  have hSP : ∀ z ∈ (Subtype.val : P → M) '' S₀, z ∈ P ∧ z ∉ E := by
    rintro _ ⟨y, hy, rfl⟩
    have h := hbE (⟨y, hy⟩, ⟨0, by simp⟩)
    rw [hb0] at h
    exact ⟨y.2, h⟩
  have hsplit : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      f p ∈ j '' ball 0 1 ∨ f p ∈ Subtype.val '' S₀ :=
    fun p => (mem_closedBall_zero_iff.1 p.2).lt_or_eq.imp
      (fun h => ⟨p, mem_ball_zero_iff.2 h, hjf p⟩) fun h => hfS ▸ mem_image_of_mem f h
  -- its interior misses the ends
  have hdisj : ∀ z ∈ j '' ball 0 1, z ∉ E := by
    intro z hz hzE
    refine hball z hzE f hf fun w hw => ?_
    have hcov : connectedComponentIn E z ⊆ j '' ball 0 1 ∪ (range f)ᶜ := fun u hu => by
      by_cases hur : u ∈ range f
      · obtain ⟨p, rfl⟩ := hur
        exact .inl ((hsplit p).resolve_right fun h =>
          (hSP _ h).2 (connectedComponentIn_subset _ _ hu))
      · exact .inr hur
    obtain ⟨v, hv, rfl⟩ := (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hopen (isCompact_range hf.continuous).isClosed.isOpen_compl
      (disjoint_left.2 fun u ⟨v, hv, e⟩ hu => hu
        ⟨⟨v, ball_subset_closedBall hv⟩, (hjf _).symm.trans e⟩)
      hcov ⟨z, mem_connectedComponentIn hzE, hz⟩) hw
    exact ⟨⟨v, ball_subset_closedBall hv⟩, (hjf _).symm⟩
  have hW : IsOpen (P \ E) := isOpen_iff_mem_nhds.2 fun z hz =>
    Filter.inter_mem (mem_nhds_piece hS hc hx hz.1 hz.2)
      ((isClosed_ends hS hc).isOpen_compl.mem_nhds hz.2)
  have hPc : IsClosed P := isClosed_piece hc hx
  have hOW : j '' ball 0 1 ⊆ P \ E := by
    refine (((convex_ball 0 1).isPreconnected).image j
      (hjc.mono ball_subset_closedBall)).subset_left_of_subset_union hW hPc.isOpen_compl
      (disjoint_compl_right.mono_left sdiff_subset) (fun z hz => ?_) ?_
    · exact (em (z ∈ P)).imp (fun h => ⟨h, hdisj z hz⟩) id
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := (EuclideanSpace ℝ (Fin 3))) (x := 0)
      (r := 1)).2 zero_le_one
    have hfv : f ⟨v, sphere_subset_closedBall hv⟩ ∈ P \ E := hSP _
      (hfS ▸ mem_image_of_mem f (mem_sphere_zero_iff_norm.1 hv))
    have hcl : v ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hv
    have := (hjc _ (sphere_subset_closedBall hv)).mono ball_subset_closedBall
      |>.mem_closure_image hcl
    rw [hjf ⟨v, sphere_subset_closedBall hv⟩] at this
    obtain ⟨z, hzW, hzO⟩ := mem_closure_iff.1 this _ hW hfv
    exact ⟨z, hzO, hzW⟩
  have hfP : ∀ p, f p ∈ P := fun p => (hsplit p).elim (fun h => (hOW h).1) fun h => (hSP _ h).1
  refine ⟨fun p => ⟨f p, hfP p⟩, hf.codRestrict _ hfP, image_injective.2 Subtype.val_injective ?_⟩
  rw [image_image]
  exact hfS

end Piece

end NormalSurfaces.TorusUniqueness
