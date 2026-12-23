/-
The limit on the manifold with ends of monopoles on long necks of a cut manifold.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Reference
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.SliceLimit
import Canon.Lemmas.SeibergWitten.Cylinder.EndPersistence.SobolevBound
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.LimitPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.LimitUnitary
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Glued
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Glued

/-!
# The limit at a reference near the monopoles

Along a subsequence in the unitary gauge the conjugated monopoles are monopoles of one field,
which has the direction of the necks near the middle tori.  One of them, cut off to the constant
solution there, is a configuration close in square mean to all later ones on all necks.  So they
approach, after gauge, the glued configurations of a monopole of the manifold with ends.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_endMonopole_limit`: the limit.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Function Module Manifold Quaternion MeasureTheory TopologicalSpace
open Manifold.FrameHodge

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)
private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

section Ends

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  [CompactSpace M.carrier] (N : C.Neck d) (h : C.IsMatched d r) {v : M.Field} {a : ℝ}
  {j : OpenPartialHomeomorph (endPiece (N.isCollar h)) M.carrier}
  {κ : M.carrier → Fin 3 → ℝ}
  (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)

include h in
omit [CompactSpace M.carrier] in
/-- A field read on the piece with the ends has the directions it has along the identifications. -/
private theorem direction_endPiece_field (hj0 : ⇑j = Subtype.val)
    (hid : IsFrameIdentification (endFrame (N.isCollar h))
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame) j)
    {x : endPiece (N.isCollar h)} (hx : x ∈ j.source) :
    direction (N.isCollar h).isLocalFrameOn_endFrame
        (fun y : endPiece (N.isCollar h) => (v (y : M.carrier) : E₃)) x =
      direction ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) v
        (j x) := by
  refine direction_eq_of_identification hid hx ?_
  rw [hj0, mfderiv_opens_subtype_val]
  rfl

include hκU in
omit [CompactSpace M.carrier] in
/-- The identifications and cut-offs of a neck glue the equations of a field. -/
private theorem isGlueing_field
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v x ≠ 0)
    {δ : ℝ} {χ : endPiece (N.isCollar h) → ℝ} {χ' : M.carrier → ℝ} (hj0 : ⇑j = Subtype.val)
    (hid : IsFrameIdentification (endFrame (N.isCollar h))
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame) j)
    (hcut : IsSharedCutoff (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a)
      N.frame) j δ χ χ') :
    IsGlueing ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
      (N.isCollar h).isLocalFrameOn_endFrame v
      (fun y : endPiece (N.isCollar h) => (v (y : M.carrier) : E₃))
      (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
        (cappedProfile a))
      (frameTwoForm (N.isCollar h).isLocalFrameOn_endFrame fun y => κ (y : M.carrier))
      j δ χ χ' (interior {x | χ x = 1})ᶜ := by
  refine ⟨hid, hcut, hv, fun x hx => N.direction_endPiece_field h hj0 hid hx, fun x _ k => ?_,
    isOpen_interior.measurableSet.compl, fun x _ hx => ?_⟩
  · rw [frameTwoForm_apply_succ, hj0]
    exact (N.stretchedForm_apply_eq h hκU (isNeckProfile_cappedProfile a) _ k).symm
  · have hev : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := mem_interior_iff_mem_nhds.1 (not_not.1 hx)
    refine ⟨hev.self_of_nhds, fun i => ?_⟩
    unfold frameDeriv
    rw [hev.mfderiv_eq, mfderiv_const]
    rfl

include hκU h in
omit [CompactSpace M.carrier] in
/-- Near the middle tori, where a field has the direction of the necks, it is parallel and the
constant spinor solves its equations. -/
private theorem isParallelRegion_seam (hr : 0 < r) {t : ℝ}
    (hvt : ∀ x ∈ C.seamRegion d 1, |C.seamHeight d x| < t →
      direction ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) v x =
        direction N.isFrame N.field x) :
    IsParallelRegion ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
        v {x ∈ C.seamRegion d 1 | |C.seamHeight d x| < t} ∧
      ∀ y ∈ C.seamRegion d 1, |C.seamHeight d y| < t → seibergWittenAt
        ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) v
        (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
          (cappedProfile a)) y ((((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0), fun _ => 0) = 0 := by
  have hC := N.isCollar h
  have hρ := isNeckProfile_cappedProfile a
  have hV : IsOpen {x ∈ C.seamRegion d 1 | |C.seamHeight d x| < t} :=
    hC.contMDiffOn.continuousOn.abs.isOpen_inter_preimage hC.isOpen isOpen_Iio
  have hflat := (hC.isRotatedFlatRegion_stretchFrame hρ).congr_direction hV (fun x hx => hx.1)
    fun x hx => (hvt x hx.1 hx.2).trans (congrFun (hC.direction_stretchFrame hρ) x).symm
  refine ⟨hflat.isParallelRegion, fun y hy hyt => ?_⟩
  refine (hflat.isParallelRegion.isParallelAt y ⟨hy, hyt⟩).seibergWittenAt_constant
    (hflat.areaComponent_direction ⟨hy, hyt⟩) hr.le fun k => ?_
  rw [N.stretchedForm_apply_eq h hκU hρ, hκU y hy, hvt y hy hyt, Pi.smul_apply, smul_eq_mul]

end Ends

/-- The square mean of a smooth difference bounds the norm of its value. -/
private theorem norm_jetValue_sub_le {M : TorusManifold} [CompactSpace M.carrier]
    {e : Fin 3 → M.Field} {he : IsLocalFrameOn (𝓡 3) E₃ ∞ e univ} {f g : M.carrier → C₇}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ g) {ε : ℝ}
    (hε : 0 ≤ ε) (hfg : ∫ x, ‖f x - g x‖ ^ 2 ∂frameVolume e ≤ ε ^ 2) :
    ‖jetValue he C₇ (smoothJet he hf - smoothJet he hg)‖ ≤ ε := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hε two_ne_zero).1 (le_of_eq_of_le ?_ hfg)
  rw [norm_sq_lp, map_sub]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (jetValue he C₇ (smoothJet he hf))
      (jetValue he C₇ (smoothJet he hg)),
    coeFn_jetValue he (smoothJet he hf), coeFn_jetValue he (smoothJet he hg),
    coeFn_smoothJet he hf, coeFn_smoothJet he hg] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, h5]

/-- The structure functions of a frame of a compact manifold have one bound. -/
private theorem exists_bound_structureFunction {M : TorusManifold} [CompactSpace M.carrier]
    {e : Fin 3 → M.Field} {he : IsLocalFrameOn (𝓡 3) E₃ ∞ e univ} :
    ∃ bd, ∀ (x : M.carrier) i l k, |structureFunction he i l k x| ≤ bd := by
  obtain ⟨bd, hbd⟩ := (isCompact_range (continuous_finsetSum Finset.univ fun p _ =>
    (contMDiff_structureFunction he p.1 p.2.1 p.2.2).continuous.abs :
      Continuous fun x => ∑ p : Fin 3 × Fin 3 × Fin 3,
        |structureFunction he p.1 p.2.1 p.2.2 x|)).bddAbove
  exact ⟨bd, fun x i l k => (Finset.single_le_sum
    (f := fun p : Fin 3 × Fin 3 × Fin 3 => |structureFunction he p.1 p.2.1 p.2.2 x|)
    (fun p _ => abs_nonneg _) (Finset.mem_univ (i, l, k))).trans (hbd ⟨x, rfl⟩)⟩

/-- A radius at which the tails in the slices are absorbed. -/
private theorem exists_small (s bd S₄ B : ℝ) : ∃ ε₀ : ℝ,
    sliceTailFactor s bd S₄ * √((max B 0 + |s|) * (2 * ε₀)) ≤ 1 / 2 ∧ 0 < ε₀ := by
  have hc : Continuous fun ε : ℝ =>
      sliceTailFactor s bd S₄ * √((max B 0 + |s|) * (2 * ε)) := by fun_prop
  exact ((eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto' 0 0 (by simp)).eventually
    (eventually_le_nhds one_half_pos))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists

section Limit

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  [CompactSpace M.carrier] [ConnectedSpace M.carrier]
  (N : C.Neck d) (h : C.IsMatched d r) (hr : 0 < r) {u : M.Field}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, u x ≠ 0)
  (hud : ∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x)
  {κ : M.carrier → Fin 3 → ℝ} (hκ : κ ∈ coclosedForms N.isFrame)
  (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
  {θ : M.carrier → Fin 3 → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
  (hθc : ∀ k x, frameCurl N.isFrame (fun i y => θ y i) k x = 0)
  (hθU : ∀ z ∈ C.seamRegion d 1, θ z = direction N.isFrame N.field z)
  {N₀ : ℝ} {j : ℝ → OpenPartialHomeomorph (endPiece (N.isCollar h)) M.carrier} {δ : ℝ → ℝ}
  {χ : ℝ → endPiece (N.isCollar h) → ℝ} {χ' : ℝ → M.carrier → ℝ}
  (hdata : ∀ a, N₀ ≤ a → ⇑(j a) = Subtype.val ∧
    IsFrameIdentification (endFrame (N.isCollar h))
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame) (j a) ∧
    IsSharedCutoff (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
      (j a) (δ a) (χ a) (χ' a))
  (hδ : Tendsto δ atTop (𝓝 0))
  (hone : ∀ K, IsCompact K → ∀ᶠ a in atTop, ∀ x ∈ K, χ a =ᶠ[𝓝 x] fun _ => 1)

include h hr hu hud hκ hκU hθ hθc hθU hdata hδ hone in
/-- **The limit.**  Monopoles on growing necks, conjugated by one map to one field with the
direction of the necks near the middle tori, approach after gauge and along a subsequence the
glued configurations of a monopole of the manifold with ends. -/
theorem exists_endMonopole_limit {φ : ℕ → ℝ} (hφ : Tendsto φ atTop atTop)
    (m : ∀ k, Configuration
      ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ k))))
    (hm : ∀ k, IsMonopole
      ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ k))) u
      (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
        (cappedProfile (φ k))) (m k)) :
    ∃ (ψ : ℕ → ℕ) (q : M.carrier → ℍ[ℝ]) (v : M.Field) (t : ℝ) (c : M.carrier → C₇)
      (hc : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ c) (F : endPiece (N.isCollar h) → C₇)
      (D : Configuration (N.isCollar h).isLocalFrameOn_endFrame)
      (l : ∀ k, Configuration
        ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k))))),
      StrictMono ψ ∧ (∀ k, N₀ ≤ φ (ψ k)) ∧ 0 < t ∧ t ≤ 1 ∧
      (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v x ≠ 0) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q ∧ (∀ x, normSq (q x) = 1) ∧
      (∀ k x, imQ (direction
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k))))
          v x) =
        star (q x) * imQ (direction N.isFrame u x) * q x) ∧
      (∀ k, ∀ x ∈ C.seamRegion d 1, |C.seamHeight d x| < t →
        direction ((N.isCollar h).isLocalFrameOn_stretchFrame
          (isNeckProfile_cappedProfile (φ (ψ k)))) v x = direction N.isFrame N.field x) ∧
      (∀ x : endPiece (N.isCollar h), (x : M.carrier) ∈ C.seamRegion d 1 →
        |C.seamHeight d x| < t →
        direction (N.isCollar h).isLocalFrameOn_endFrame
            (fun y : endPiece (N.isCollar h) => (v (y : M.carrier) : E₃)) x =
          direction N.isFrame N.field (x : M.carrier)) ∧
      (∀ x ∈ C.seamRegion d 1, |C.seamHeight d x| < t →
        c x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)) ∧
      IsEndMonopole (N.isCollar h).isLocalFrameOn_endFrame
        (fun y : endPiece (N.isCollar h) => (v (y : M.carrier) : E₃))
        (frameTwoForm (N.isCollar h).isLocalFrameOn_endFrame
          fun y : endPiece (N.isCollar h) => κ y)
        (fun y : endPiece (N.isCollar h) => c y) F ∧
      (∀ᵐ x : endPiece (N.isCollar h) ∂frameVolume (endFrame (N.isCollar h)), D.1 x =
        (F x - c x, fun i => frameDeriv (endFrame (N.isCollar h)) i F x -
          frameDeriv (endFrame (N.isCollar h)) i (fun y : endPiece (N.isCollar h) => c y) x)) ∧
      (∀ k, ∃ m' q' : Configuration
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k)))),
        GaugeEquivalent
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k))))
          u (m (ψ k)) m' ∧
        (∀ᵐ x ∂frameVolume
          (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (φ (ψ k))) N.frame),
          (q'.1 x).1 = ((m'.1 x).1.1 * q x, (m'.1 x).1.2 + conjugationForm
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k))))
            u q x)) ∧
        GaugeEquivalent
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k))))
          v q' (l k)) ∧
      ∀ z : ∀ k, Configuration
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k)))),
        (∀ k, IsGlued (j (φ (ψ k))) (χ' (φ (ψ k))) (smoothJet
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (ψ k)))) hc)
            D (z k)) →
          Tendsto (fun k => ‖l k - z k‖) atTop (𝓝 0) := by
  have hC := N.isCollar h
  have he := fun a : ℝ => hC.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E₃ M.carrier
  have : LocallyCompactSpace (endPiece hC) := (endPiece hC).isOpen.locallyCompactSpace
  have hU := N.isCollar_of_direction_eq h hud
  obtain ⟨ψ₀, q, t₀, B, f, hψ₀, ht₀, hq, hq1, hqt, hf, hfB, hgauge, hpieces, htails⟩ :=
    N.exists_unitary_subseq h hr hU hu hud hκ hκU hθ hθc hθU hφ m hm
  -- the field
  obtain ⟨n₀, v, hv, hvd⟩ := hU.exists_field_of_conjugation hu hq hq1 ht₀ hqt
  have hvt : ∀ a, n₀ ≤ a → ∀ x ∈ C.seamRegion d 1, |C.seamHeight d x| < t₀ →
      direction (he a) v x = direction N.isFrame N.field x := fun a ha x hx hxt =>
    ((hvd a ha x).2 hx hxt).trans (hud x hx)
  have hsource : ∀ K, IsCompact K → ∀ᶠ a in atTop, ∀ x ∈ K,
      x ∈ (j a).source ∧ χ a x = 1 ∧ ∀ i, frameDeriv (endFrame hC) i (χ a) x = 0 := fun K hK => by
    filter_upwards [hone K hK, eventually_ge_atTop N₀] with a ha haN x hx
    refine ⟨(hdata a haN).2.2.tsupport_subset (subset_tsupport _ ?_), (ha x hx).self_of_nhds,
      fun i => ?_⟩
    · rw [mem_support, (ha x hx).self_of_nhds]
      exact one_ne_zero
    · unfold frameDeriv
      rw [(ha x hx).mfderiv_eq, mfderiv_const]
      rfl
  have hvend : ∀ x : endPiece hC, (x : M.carrier) ∈ C.seamRegion d 1 →
      |C.seamHeight d x| < t₀ → direction hC.isLocalFrameOn_endFrame
        (fun y : endPiece hC => (v (y : M.carrier) : E₃)) x =
          direction N.isFrame N.field (x : M.carrier) := fun x hx hxt => by
    obtain ⟨a, ha, haN, han⟩ := ((hsource {x} isCompact_singleton).and
      ((eventually_ge_atTop N₀).and (eventually_ge_atTop n₀))).exists
    obtain ⟨hj0, hid, -⟩ := hdata a haN
    rw [N.direction_endPiece_field h hj0 hid (ha x rfl).1, hj0]
    exact hvt a han _ hx hxt
  -- the constants
  obtain ⟨S₄, hS₄, hS⟩ := hC.exists_eLpNorm_four_le_stretchFrame (V := V₈)
    finrank_euclideanSpace_fin
  obtain ⟨S', hS'⟩ := hC.exists_eLpNorm_four_le_endFrame (V := V₈) finrank_euclideanSpace_fin
  obtain ⟨bd, hbd⟩ := exists_bound_structureFunction (he := N.isFrame)
  obtain ⟨ε₀, hsmall, hε₀⟩ := exists_small (2 * √r) bd S₄ B
  -- the reference
  have hφ₀ : Tendsto (fun k => φ (ψ₀ k)) atTop atTop := hφ.comp hψ₀.tendsto_atTop
  obtain ⟨c, t, hc, ht, htT, hct, hnear⟩ := hC.exists_reference_near
    hφ₀ hf hpieces htails
    (lt_min ht₀ one_pos) hε₀
  have htt₀ : t ≤ t₀ := htT.trans (min_le_left _ _)
  obtain ⟨L, -, hLU, hend⟩ := hC.isCylindricalEnd_endExhaustion_sub ht
    fun x hx hxt => hvend x hx (hxt.trans_le htt₀)
  -- late indices
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hnear.and (hφ₀.eventually
    ((eventually_ge_atTop N₀).and ((eventually_ge_atTop n₀).and
      (hsource _ (hC.isCompact_endExhaustion_le L))))))
  choose hclose hN hn hL using fun k => hk₀ (k + k₀) (Nat.le_add_left k₀ k)
  have hφ₁t : Tendsto (fun k => φ (ψ₀ (k + k₀))) atTop atTop :=
    hφ₀.comp (tendsto_add_atTop_nat k₀)
  have hG := fun k => N.isGlueing_field h hκU hv (hdata _ (hN k)).1 (hdata _ (hN k)).2.1
    (hdata _ (hN k)).2.2
  have htail : ∀ k, tailSet (j (φ (ψ₀ (k + k₀))))
      (fun x : endPiece hC => endExhaustion (C.seamRegion d 1) (C.seamHeight d) (x : M.carrier) - L)
      0 ⊆ {x ∈ C.seamRegion d 1 | |C.seamHeight d x| < t} := fun k y hy => by
    have hj0 := (hdata _ (hN k)).1
    rcases hy with hy | ⟨hy, hyL⟩
    · by_cases hye : y ∈ endPiece hC
      · by_contra hyV
        refine hy ?_
        have hxs := (hL k ⟨y, hye⟩ (not_lt.1 fun hlt => hyV (hLU ⟨y, hye⟩ hlt))).1
        have := (j (φ (ψ₀ (k + k₀)))).map_source hxs
        rwa [hj0] at this
      · obtain ⟨hyU, hy1, hy2⟩ := not_not.1 (show ¬y ∉ C.seamRegion d 1 ∩
          C.seamHeight d ⁻¹' Icc (-0) 0 from hye)
        rw [neg_zero] at hy1
        have hy0 : C.seamHeight d y = 0 := le_antisymm hy2 hy1
        exact ⟨hyU, by rw [hy0, abs_zero]; exact ht⟩
    · obtain ⟨x, hx, rfl⟩ := (j (φ (ψ₀ (k + k₀)))).surjOn hy
      rw [mem_preimage, (j (φ (ψ₀ (k + k₀)))).left_inv hx, mem_ofPred_eq, sub_pos] at hyL
      rw [hj0]
      exact hLU x hyL
  have hreg := fun k => N.isParallelRegion_seam h hκU hr fun x hx hxt =>
    hvt _ (hn k) x hx (hxt.trans_le htt₀)
  have hmon : ∀ k, IsMonopole (he (φ (ψ₀ (k + k₀)))) v
      (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
        (cappedProfile (φ (ψ₀ (k + k₀)))))
      (smoothJet (he (φ (ψ₀ (k + k₀)))) (hf (k + k₀))) := fun k => by
    obtain ⟨m', hgm, hm'⟩ := hgauge (k + k₀)
    have h0 := seibergWittenAt_eq_zero_of_conjugation hu hv
      (N.contMDiff_stretchedForm_apply h hκU hκ (isNeckProfile_cappedProfile _)) hq hq1
      (fun x => by
        rw [hU.direction_stretchFrame (isNeckProfile_cappedProfile _)]
        exact (hvd _ (hn k) x).1)
      ((hgm.isMonopole_iff finrank_euclideanSpace_fin).1 (hm _)) (hf (k + k₀)) hm'
    filter_upwards [coeFn_smoothJet (he (φ (ψ₀ (k + k₀)))) (hf (k + k₀))] with x hx
    rw [hx]
    exact h0 x
  obtain ⟨ψ₁, F, D, l, hψ₁, hF, hD, hl, hz⟩ := exists_slice_limit finrank_euclideanSpace_fin
    hG (hδ.comp hφ₁t) hend ⟨contMDiff_opens_vectorField hv.1, fun x => hv.2 x⟩
    (fun i l => (isSmoothForm_frameTwoForm hC.isLocalFrameOn_endFrame fun i =>
      ((contMDiff_pi_space.1 hκ.1 i).comp contMDiff_subtype_val)).contMDiff_apply_vectorFields
        (contMDiff_totalSpace_of_isLocalFrameOn hC.isLocalFrameOn_endFrame i)
        (contMDiff_totalSpace_of_isLocalFrameOn hC.isLocalFrameOn_endFrame l))
    (fun m' => (hφ₁t.eventually (hsource _ (hC.isCompact_endExhaustion_le (m' + L)))).mono
      fun k hk x hx => hk x (sub_le_iff_le_add.1 hx))
    (S₄ := S₄) hS₄ (fun k J => hS _ (isNeckProfile_cappedProfile _) J) hS'
    (c := fun _ => c) (fun _ => hc) (fun k x _ => by rw [(hdata _ (hN k)).1]; rfl)
    (hc.comp contMDiff_subtype_val) (R₁ := 0) (b := bd) (s := 2 * √r) (by positivity)
    (fun k => ⟨_, (hreg k).1, htail k, fun x _ i l p => by
      rw [hC.structureFunction_stretchFrame (isNeckProfile_cappedProfile _)]
      exact hbd x i l p⟩)
    (fun k y hy => by
      obtain ⟨hyU, hyt⟩ := htail k hy
      have hev : c =ᶠ[𝓝 y] fun _ => (((2 * √r : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ)) :=
        eventually_of_mem ((hreg k).1.isOpen.mem_nhds ⟨hyU, hyt⟩) fun z hz => hct z hz.1 hz.2
      refine ⟨hct y hyU hyt, fun i => ?_, (hreg k).2 y hyU hyt⟩
      unfold frameDeriv
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl)
    hmon (le_max_right B 0)
    (fun k => (coeFn_smoothJet (he (φ (ψ₀ (k + k₀)))) (hf (k + k₀))).mono fun x hx => by
      rw [hx]
      exact (hfB _ x).trans (le_max_left _ _))
    (fun k => norm_jetValue_sub_le (hf (k + k₀)) hc hε₀.le (hclose k)) hsmall
  refine ⟨fun k => ψ₀ (ψ₁ k + k₀), q, v, t, c, hc, F, D, l,
    hψ₀.comp fun _ _ hab => Nat.add_lt_add_right (hψ₁ hab) k₀, fun k => hN (ψ₁ k), ht,
    htT.trans (min_le_right _ _), hv, hq, hq1, fun k x => (hvd _ (hn (ψ₁ k)) x).1,
    fun k x hx hxt => hvt _ (hn (ψ₁ k)) x hx (hxt.trans_le htt₀),
    fun x hx hxt => hvend x hx (hxt.trans_le htt₀), hct, hF, hD, fun k => ?_, hz⟩
  obtain ⟨m', hgm, hm'⟩ := hgauge (ψ₁ k + k₀)
  refine ⟨m', smoothJet (he (φ (ψ₀ (ψ₁ k + k₀)))) (hf (ψ₁ k + k₀)), hgm, ?_, hl k⟩
  filter_upwards [hm', coeFn_smoothJet (he (φ (ψ₀ (ψ₁ k + k₀)))) (hf (ψ₁ k + k₀))] with x h1 h2
  rw [h2, ← h1]

end Limit

end SeibergWitten.TorsionSide.TorusCut.Neck

end
