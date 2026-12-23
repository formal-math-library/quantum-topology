/-
Developing a block model along the lifted pieces.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.FaceReflection
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelChart
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceLifts
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Hyperbolic.Turnover.Neighbour

/-!
# The holonomy of a block model

A developing map of the block model moves each lifted piece by one isometry.  Across a hexagon
this isometry changes by the reflection in the face, across a triangle by the matching, so the
holonomy of a meridian is conjugate to the rotation about an edge of the tetrahedron.  For
irrational parameters these holonomies have infinite order.

## Main results

* `FundamentalShadowLink.BlockModel.exists_develop`, `develop_hexFlip`, `develop_cross`.
* `FundamentalShadowLink.BlockModel.holonomy_meridian`, `holonomy_meridian_moebius`.
* `FundamentalShadowLink.BlockModel.holonomy_meridian_zpow_ne_one`,
  `eq_zero_of_holonomy_zpow_eq`.
-/

noncomputable section

open Matrix Set Topology Filter Hyperbolic
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron Hyperbolic.Turnover

namespace FundamentalShadowLink.BlockModel

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  {Y : D.BlockModel a} {E : Type*} [TopologicalSpace E] {p : E → D.Complement}
  (hp : IsCoveringMap p) {dev : E → Hyperbolic.UpperHalfSpace}
  (hdev : ∀ e, ∃ U ∈ 𝓝 e, ∀ q ∈ U, ∀ q' ∈ U,
    dist (dev q) (dev q') = Y.metric.dist (toPunctured (p q)) (toPunctured (p q')))

include hp hdev in
/-- A developing map is continuous. -/
theorem continuous_dev : Continuous dev := by
  refine continuous_iff_continuousAt.2 fun e => ?_
  obtain ⟨U, hU, h⟩ := hdev e
  have hπ : Continuous fun q => (toPunctured (p q) : D.Punctured a) :=
    continuous_toPunctured.comp hp.continuous
  have hπe := hπ.tendsto e
  rw [← Y.metric_topology] at hπe
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  refine ((@tendsto_iff_dist_tendsto_zero _ _ Y.metric.toPseudoMetricSpace _ _ _).1 hπe).congr' ?_
  filter_upwards [hU] with q hq using (h q hq e (mem_of_mem_nhds hU)).symm

include hp hdev in
/-- A developing map is locally injective. -/
theorem exists_injOn_dev (e : E) : ∃ U, IsOpen U ∧ e ∈ U ∧ InjOn dev U := by
  obtain ⟨U, hU, h⟩ := hdev e
  obtain ⟨W, hWo, heW, hW⟩ := hp.isLocalHomeomorph.isLocallyInjective e
  refine ⟨_root_.interior U ∩ W, _root_.isOpen_interior.inter hWo,
    ⟨mem_interior_iff_mem_nhds.2 hU, heW⟩,
    fun q hq q' hq' he => hW hq.2 hq'.2 ?_⟩
  have h0 := h q (_root_.interior_subset hq.1) q' (_root_.interior_subset hq'.1)
  rw [he, dist_self] at h0
  exact Subtype.ext (congrArg Subtype.val (@eq_of_dist_eq_zero _ Y.metric _ _ h0.symm) :)

/-- Isometries agreeing on the charted points of a piece are equal. -/
theorem develop_unique {v : Fin g} {h h' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (he : ∀ q, h (Y.chart v q) = h' (Y.chart v q)) : h = h' := by
  rw [← inv_mul_eq_one]
  refine Hyperbolic.eq_one_of_forall_mem_apply_eq_self (Y.isOpen_interior v)
    (nonempty_interior v) fun X hX => ?_
  obtain ⟨q, -, rfl⟩ := image_innerPiece.symm.subset hX
  rw [IsometryEquiv.mul_apply, ← he, IsometryEquiv.inv_apply_self]

include hp hdev in
/-- **A developing map moves each lifted piece by an isometry.** -/
theorem exists_develop (L : D.PieceLift p) :
    ∃ h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      ∀ q, dev (L.toMap q) = h (Y.chart L.vertex q) := by
  classical
  set v := L.vertex
  have hdc := continuous_dev hp hdev
  have hinv : ∀ X : Y.interior v, ∃ q, Y.chart v q = X.1 := fun X => by
    obtain ⟨q, -, hq⟩ := image_innerPiece.symm.subset X.2
    exact ⟨q, hq⟩
  choose inv hinv using hinv
  have hinvc : Continuous inv := by
    rw [(isEmbedding_chart (Y := Y) (v := v)).continuous_iff]
    simp only [Function.comp_def, hinv]
    exact continuous_subtype_val
  have hloc : ∀ X₀ : Y.interior v,
      ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
        ∀ᶠ X in 𝓝 X₀, dev (L.toMap (inv X)) = g X.1 := fun X₀ => by
    obtain ⟨U, hU, hd⟩ := hdev (L.toMap (inv X₀))
    obtain ⟨r, hr, hr'⟩ := Y.exists_dist_glue_eq (v, L.layer) (Y.ofInterior (v, L.layer) X₀)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
      ((L.toMap.continuous.comp hinvc).continuousAt.preimage_mem_nhds hU)
      (Metric.ball_mem_nhds X₀ hr))
    obtain ⟨σ, hσ, hσI⟩ := Metric.isOpen_iff.1 (Y.isOpen_interior v) X₀.1 X₀.2
    set ε := min ρ σ
    have hε : 0 < ε := lt_min hρ hσ
    have hin : ∀ X ∈ Metric.ball X₀.1 ε, X ∈ Y.interior v := fun X hX =>
      hσI (Metric.ball_subset_ball (min_le_right _ _) hX)
    let φ := fun X => if h : X ∈ Y.interior v then dev (L.toMap (inv ⟨X, h⟩)) else X
    obtain ⟨g, hg⟩ := UpperHalfSpace.exists_isometryEquiv_eqOn Metric.isOpen_ball
      ⟨X₀.1, Metric.mem_ball_self hε⟩ (φ := φ) fun A hA B hB => by
        have hA' := hball (a := ⟨A, hin A hA⟩) (Metric.ball_subset_ball (min_le_left _ _) hA)
        have hB' := hball (a := ⟨B, hin B hB⟩) (Metric.ball_subset_ball (min_le_left _ _) hB)
        simp only [φ, dif_pos (hin A hA), dif_pos (hin B hB)]
        rw [hd (L.toMap (inv _)) hA'.1 (L.toMap (inv _)) hB'.1, L.proj, L.proj, ← glue_chart,
          ← glue_chart]
        refine (Eq.trans ?_ (hr' (Y.ofInterior (v, L.layer) ⟨A, hin A hA⟩) hA'.2
          (Y.ofInterior (v, L.layer) ⟨B, hin B hB⟩) hB'.2))
        congr 1 <;> exact congrArg (Y.glue _) (Subtype.ext (hinv _))
    refine ⟨g, ?_⟩
    filter_upwards [Metric.ball_mem_nhds X₀ hε] with X hX
    have h := hg X.1 hX
    simpa only [φ, dif_pos X.2, Subtype.coe_eta] using h
  choose G hG using hloc
  have hlc : IsLocallyConstant G := (IsLocallyConstant.iff_eventually_eq G).2 fun X₀ => by
    filter_upwards [eventually_eventually_nhds.2 (hG X₀)] with X hX
    obtain ⟨O, hO, hOo, hXO⟩ := eventually_nhds_iff.1 (hX.and (hG X))
    refine inv_mul_eq_one.1 (Hyperbolic.eq_one_of_forall_mem_apply_eq_self
      ((Y.isOpen_interior v).isOpenEmbedding_subtypeVal.isOpenMap O hOo)
      ⟨_, mem_image_of_mem _ hXO⟩ ?_)
    rintro _ ⟨Z, hZ, rfl⟩
    rw [IsometryEquiv.mul_apply, ← (hO Z hZ).1, (hO Z hZ).2, IsometryEquiv.inv_apply_self]
  have hconn : PreconnectedSpace (Y.interior v) :=
    isPreconnected_iff_preconnectedSpace.1 (by
      rw [← image_innerPiece]
      exact isPreconnected_innerPiece.image _ (Y.chart v).continuous.continuousOn)
  obtain ⟨X₁, hX₁⟩ := nonempty_interior (Y := Y) v
  refine ⟨G ⟨X₁, hX₁⟩, fun q => ?_⟩
  refine congrFun (Continuous.ext_on dense_innerPiece (hdc.comp L.toMap.continuous)
    ((G ⟨X₁, hX₁⟩).continuous.comp (Y.chart v).continuous) fun q hq => ?_) q
  have h := (hG ⟨_, chart_mem_interior hq⟩).self_of_nhds
  rw [hlc.apply_eq_of_preconnectedSpace _ ⟨X₁, hX₁⟩] at h
  rwa [isEmbedding_chart.injective (hinv ⟨_, chart_mem_interior hq⟩)] at h

variable {L : D.PieceLift p} {h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  (hh : ∀ q, dev (L.toMap q) = h (Y.chart L.vertex q))

include hp hdev hh in
/-- **Across a hexagon**: the reflection in the face. -/
theorem develop_hexFlip (j : Fin 4) (q : OpenPiece) :
    dev ((PieceLift.hexFlip hp L j).toMap q) =
      (h * (Y.tet L.vertex).faceReflection j) (Y.chart L.vertex q) := by
  set L' := PieceLift.hexFlip hp L j
  obtain ⟨h', hh'⟩ := exists_develop hp hdev L'
  rw [PieceLift.hexFlip_vertex hp] at hh'
  set v := L.vertex
  have key : h⁻¹ * h' = 1 ∨ h⁻¹ * h' = (Y.tet v).faceReflection j := by
    refine eq_one_or_eq_reflection_of_eventually_fixed
      ((Y.tet v).minkowskiPairing_unitNormal_self j) ((Y.tet v).sheetVector_faceReflection j)
      ((faceCoord_chart_eq_zero (Y := Y) (q := hexCentre j) j).2 (by simp)) ?_
    filter_upwards [eventually_exists_chart_hexagon (Y := Y) (v := v) j] with X hX hX0
    obtain ⟨r, hr, rfl⟩ := hX hX0
    rw [IsometryEquiv.mul_apply, ← hh', PieceLift.hexFlip_toMap hp hr, hh,
      IsometryEquiv.inv_apply_self]
  rcases key with hk | hk
  · exfalso
    rw [inv_mul_eq_one] at hk
    obtain ⟨U, hUo, hU, hinj⟩ := exists_injOn_dev hp hdev (L.toMap (hexCentre j))
    obtain ⟨r, hr, hrU⟩ := dense_innerPiece.exists_mem_open
      ((hUo.preimage L.toMap.continuous).inter (hUo.preimage L'.toMap.continuous))
      ⟨hexCentre j, hU, by
        show L'.toMap (hexCentre j) ∈ U
        rw [PieceLift.hexFlip_toMap hp (hexCentre_mem j)]
        exact hU⟩
    have heq : L.toMap r = L'.toMap r := hinj hrU.1 hrU.2 (by rw [hh, hh', hk])
    rcases PieceLift.neighbours hp heq with ⟨hL, -⟩ | ⟨k, hk', -⟩ | ⟨i, hi, -⟩
    · have := congrArg PieceLift.layer hL
      simp [L'] at this
    · exact (hr k).1.ne' hk'
    · exact (hr i).2.ne hi
  · rw [← hk, mul_inv_cancel_left, hh']

include hp hdev hh in
/-- **Across a triangle**: the matching. -/
theorem develop_cross (i : Fin 4) (q : OpenPiece) :
    dev ((PieceLift.cross hp L i).toMap q) = (h * (Y.across L.vertex i)⁻¹)
      (Y.chart (D.partner (L.vertex, i)).1 q) := by
  set L' := PieceLift.cross hp L i
  obtain ⟨h', hh'⟩ := exists_develop hp hdev L'
  rw [PieceLift.cross_vertex hp] at hh'
  set v := L.vertex
  set w := (D.partner (v, i)).1
  set γ := D.gluing (v, i)
  obtain ⟨e, ρ, he, hplane, hρe, hρc⟩ := (Y.tet v).exists_reflection_truncation i
  set K := h⁻¹ * (h' * Y.across v i) with hK
  have hii : (Y.tet v).vertexGram i i < 0 := (Y.tet v).minkowskiPairing_dualVertex_self_neg i
  have key : K = 1 ∨ K = ρ := by
    refine eq_one_or_eq_reflection_of_eventually_fixed he hρe
      (P := Y.chart v (triCentre i)) ((hplane _).2 ((mulVec_chart_eq_zero i).2 (by simp))) ?_
    filter_upwards [eventually_exists_chart_triangle (Y := Y) (v := v) i] with X hX hX0
    obtain ⟨r, hr, rfl⟩ := hX ((hplane X).1 hX0)
    rw [hK, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, across_chart hr, ← hh',
      PieceLift.cross_toMap hp hr, hh, IsometryEquiv.inv_apply_self]
  rcases key with hk | hk
  · rw [hK, inv_mul_eq_one] at hk
    rw [hh', hk, mul_inv_cancel_right]
  · exfalso
    -- the two pieces would lie on the same side of the triangle
    set T := Y.tet v
    set T' := Y.tet w
    set q₀ := triCentre i
    set P := Y.chart v q₀
    set P' := Y.chart w (permPiece γ q₀) with hP'
    have hq₀ : q₀ ∈ triangle i := triCentre_mem i
    have hρP : ρ P = P := (Y.tet v).eq_of_matched_coords (i := i) (fun j hj => (hρc P).1 j hj)
      (by rw [(hρc P).2, (mulVec_chart_eq_zero i).2 hq₀, neg_zero])
    have hfP : Y.across v i (ρ P) = P' := by rw [hρP, across_chart hq₀]
    have hu : ∀ (S : TruncatedTetrahedron) k, Continuous fun X => S.faceCoord X k :=
      fun S k => (continuous_apply k).comp S.continuous_faceCoord
    have hw : ∀ (S : TruncatedTetrahedron) k,
        Continuous fun X => (S.vertexGram *ᵥ S.faceCoord X) k :=
      fun S k => by simp only [mulVec, dotProduct]; fun_prop
    have hval : ∀ k, (permPiece γ q₀).1 k = if k = γ i then 2 / 3 else 1 / 9 := fun k => by
      rw [permPiece_apply, triCentre_apply]
      simp only [Equiv.symm_apply_eq]
    obtain ⟨U, hUo, hU, hinj⟩ := exists_injOn_dev hp hdev (L.toMap q₀)
    obtain ⟨O, hOo, hO⟩ := isEmbedding_chart.isInducing.isOpen_iff.1
      (hUo.preimage L'.toMap.continuous)
    have hf : Continuous fun r => Y.across v i (ρ (Y.chart v r)) :=
      (Y.across v i).continuous.comp (ρ.continuous.comp (Y.chart v).continuous)
    let W := {X : Hyperbolic.UpperHalfSpace | (∀ k, 0 < T'.faceCoord X k) ∧
      ∀ k, k ≠ γ i → 0 < (T'.vertexGram *ᵥ T'.faceCoord X) k}
    have hWo : IsOpen W := by
      simp only [W, ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (hu T' k)).inter
        (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
          isOpen_lt continuous_const (hw T' k))
    have hPW : P' ∈ W := by
      refine ⟨fun k => (chart_mem k).1.lt_of_ne fun e => ?_,
        fun k hk' => (chart_mem k).2.lt_of_ne fun e => ?_⟩
      · have := (faceCoord_chart_eq_zero k).1 e.symm
        rw [hval] at this
        split_ifs at this <;> norm_num at this
      · have := (mulVec_chart_eq_zero k).1 e.symm
        rw [hval, if_neg hk'] at this
        norm_num at this
    have hPO : P' ∈ O := by
      show permPiece γ q₀ ∈ Y.chart w ⁻¹' O
      rw [hO]
      show L'.toMap _ ∈ U
      rw [PieceLift.cross_toMap hp hq₀]
      exact hU
    have hsep : w = v → P' ≠ Y.chart v q₀ := fun hvw e => by
      have hne : γ i ≠ i := fun hγ => by
        refine D.partner_ne (v, i) (Prod.ext hvw ?_)
        rw [← D.gluing_apply]
        exact hγ
      rw [hP', hvw] at e
      have := congrFun (congrArg Subtype.val (isEmbedding_chart.injective e)) (γ i)
      rw [hval, if_pos rfl, triCentre_apply, if_neg hne] at this
      norm_num at this
    have hSo : IsOpen {r | w = v → Y.across v i (ρ (Y.chart v r)) ≠ Y.chart v r} := by
      by_cases hvw : w = v
      · simpa [hvw] using isOpen_ne_fun hf (Y.chart v).continuous
      · simp [hvw]
    obtain ⟨r, hr, hrN⟩ := dense_innerPiece.exists_mem_open
      (((hUo.preimage L.toMap.continuous).inter ((hOo.inter hWo).preimage hf)).inter hSo)
      ⟨q₀, ⟨hU, by
        show Y.across v i (ρ P) ∈ O ∩ W
        rw [hfP]
        exact ⟨hPO, hPW⟩⟩, fun hvw => by
        show Y.across v i (ρ P) ≠ _
        rw [hfP]
        exact hsep hvw⟩
    set X' := Y.across v i (ρ (Y.chart v r)) with hX'
    have hwi : 0 < (T'.vertexGram *ᵥ T'.faceCoord X') (γ i) := by
      have hs := Y.across_trunc v i (ρ (Y.chart v r))
      rw [(hρc _).2, neg_div, neg_neg] at hs
      have hpos := div_pos (chart_mem_interior (Y := Y) (v := v) hr i).2
        (Real.sqrt_pos.2 (neg_pos.2 hii))
      rw [← hs] at hpos
      exact (div_pos_iff_of_pos_right (Real.sqrt_pos.2
        (neg_pos.2 (T'.minkowskiPairing_dualVertex_self_neg _)))).1 hpos
    have hin : X' ∈ Y.interior w := fun k => ⟨hrN.1.2.2.1 k, by
      rcases eq_or_ne k (γ i) with rfl | hne
      · exact hwi
      · exact hrN.1.2.2.2 k hne⟩
    obtain ⟨r', hr', hrX⟩ := image_innerPiece.symm.subset hin
    have heq : L.toMap r = L'.toMap r' := hinj hrN.1.1 (by
      show r' ∈ L'.toMap ⁻¹' U
      rw [← hO]
      show Y.chart w r' ∈ O
      rw [hrX]
      exact hrN.1.2.1) (by
      rw [hh, hh', hrX, hX', show h = h' * Y.across v i * ρ by
        rw [← hk, hK]
        have : ρ * ρ = 1 := IsometryEquiv.ext fun X => (Y.tet v).eq_of_matched_coords (i := i)
          (fun j hj => ((hρc _).1 j hj).trans ((hρc X).1 j hj))
          (by rw [IsometryEquiv.mul_apply, (hρc _).2, (hρc X).2, neg_neg]; rfl)
        calc h = h * (K * K) := by rw [hk, this, mul_one]
          _ = _ := by rw [hK]; group]
      rfl)
    rcases PieceLift.neighbours hp heq with ⟨hL, hr_eq⟩ | ⟨k, hk', -⟩ | ⟨k, hk', -⟩
    · have hvw : w = v := by
        have := congrArg PieceLift.vertex hL
        simpa [L'] using this
      refine hrN.2 hvw ?_
      rw [← hX', ← hrX, hvw, hr_eq]
    · exact (hr k).1.ne' hk'
    · exact (hr k).2.ne hk'

variable {φ ψ : deckTransformations p}
  {G G' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- The holonomy of a power is the power of the holonomy. -/
theorem dev_zpow (hG : ∀ x, dev (φ.1 x) = G (dev x)) (n : ℤ) (x : E) :
    dev ((φ ^ n).1 x) = (G ^ n) (dev x) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [_root_.zpow_add_one, _root_.zpow_add_one, IsometryEquiv.mul_apply, ← hG, ← ih]
    rfl
  | pred n ih =>
    rw [_root_.zpow_sub_one, _root_.zpow_sub_one, IsometryEquiv.mul_apply]
    show dev ((φ ^ (-(n : ℤ))).1 (φ⁻¹.1 x)) = _
    rw [ih]
    congr 1
    refine G.injective ?_
    rw [← hG, IsometryEquiv.apply_inv_self]
    exact congrArg dev (φ.1.apply_symm_apply x)

variable [SimplyConnectedSpace E]

include hp hdev hh in
/-- **The holonomy of a meridian** is conjugate to the product of two reflections. -/
theorem holonomy_meridian (k l : Fin 4)
    (hG : ∀ x, dev ((PieceLift.meridian hp L k l).1 x) = G (dev x)) :
    G = h * ((Y.tet L.vertex).faceReflection k * (Y.tet L.vertex).faceReflection l) * h⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  refine develop_unique (Y := Y) (v := L.vertex) fun q => ?_
  have h1 := develop_hexFlip hp hdev hh k
  have h2 := develop_hexFlip hp hdev (L := PieceLift.hexFlip hp L k)
    (h := h * (Y.tet L.vertex).faceReflection k) (by simpa using h1) l q
  rw [← PieceLift.meridian_smul hp, PieceLift.smul_toMap, hG, hh, PieceLift.hexFlip_vertex,
    mul_assoc] at h2
  exact h2

include hp hdev hh in
/-- The holonomy of a meridian as the rotation about an edge. -/
theorem holonomy_meridian_moebius (c d : Fin 4)
    (hG : ∀ x, dev ((PieceLift.meridian hp L (faceThird c d) (faceFourth c d)).1 x) = G (dev x)) :
    G = h * moebius ((Y.tet L.vertex).edgeRotation c d) * h⁻¹ := by
  rw [holonomy_meridian hp hdev hh _ _ hG, (Y.tet L.vertex).moebius_edgeRotation]

omit [SimplyConnectedSpace E] in
/-- The angles of irrational parameters. -/
theorem irrational_angles (hirr : ∀ c, Irrational (a c)) (v : Fin g) (j : Fin 6) :
    Irrational ((Y.tet v).angles j / Real.pi) := by
  rw [Y.angles_eq, FundamentalShadowLink.edgeAngle, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  rcases abs_choice (a (D.strand v ((![3, 4, 2, 0, 1, 5] : Fin 6 → Fin 6) j))) with e | e <;>
    rw [e]
  · exact hirr _
  · exact (hirr _).neg

omit [SimplyConnectedSpace E] in
/-- The rotations of a block have infinite order for irrational parameters. -/
theorem zpow_rotation_ne_one (hirr : ∀ c, Irrational (a c)) (v : Fin g) {k l : Fin 4}
    (hkl : k ≠ l) {n : ℤ} (hn : n ≠ 0) :
    ((Y.tet v).faceReflection k * (Y.tet v).faceReflection l) ^ n ≠ 1 :=
  (Y.tet v).zpow_faceReflection_mul_ne_one hkl (irrational_angles hirr v _)
    (X₀ := Y.chart v (hexCentre k)) ((faceCoord_chart_eq_zero k).2 (by simp))
    (fun e => by simpa [hkl.symm] using (faceCoord_chart_eq_zero l).1 e) hn

include hp hdev hh in
/-- **For irrational parameters the holonomy of a meridian has infinite order.** -/
theorem holonomy_meridian_zpow_ne_one (hirr : ∀ c, Irrational (a c)) {k l : Fin 4} (hkl : k ≠ l)
    (hG : ∀ x, dev ((PieceLift.meridian hp L k l).1 x) = G (dev x)) {n : ℤ} (hn : n ≠ 0) :
    G ^ n ≠ 1 := by
  rw [holonomy_meridian hp hdev hh k l hG, conj_zpow, Ne, conj_eq_one_iff]
  exact zpow_rotation_ne_one hirr _ hkl hn

include hp hdev hh in
/-- For irrational parameters the meridians at an edge have infinite order. -/
theorem meridian_zpow_ne_one (hirr : ∀ c, Irrational (a c)) {k l : Fin 4} (hkl : k ≠ l)
    (hG : ∀ x, dev ((PieceLift.meridian hp L k l).1 x) = G (dev x)) {n : ℤ} (hn : n ≠ 0) :
    PieceLift.meridian hp L k l ^ n ≠ 1 := fun e => by
  refine holonomy_meridian_zpow_ne_one hp hdev hh hirr hkl hG hn ?_
  have hz := dev_zpow hG n
  simp only [e, OneMemClass.coe_one, Homeomorph.one_apply] at hz
  have hfix : ∀ r, (G ^ n) (h (Y.chart L.vertex r)) = h (Y.chart L.vertex r) := fun r => by
    rw [← hh, ← hz]
  have : G ^ n * h = h := develop_unique (Y := Y) (v := L.vertex) hfix
  rw [mul_eq_right] at this
  rw [this]

include hp hdev hh in
/-- **For irrational parameters the meridians at two edges of a face share no nontrivial
power.** -/
theorem eq_zero_of_holonomy_zpow_eq (hirr : ∀ c, Irrational (a c)) {k l m : Fin 4} (hkl : k ≠ l)
    (hkm : k ≠ m) (hlm : l ≠ m)
    (hG : ∀ x, dev ((PieceLift.meridian hp L k l).1 x) = G (dev x))
    (hG' : ∀ x, dev ((PieceLift.meridian hp L k m).1 x) = G' (dev x)) {n r : ℤ}
    (he : G ^ n = G' ^ r) : n = 0 ∧ r = 0 := by
  rw [holonomy_meridian hp hdev hh k l hG, holonomy_meridian hp hdev hh k m hG', conj_zpow,
    conj_zpow, mul_left_inj, mul_right_inj] at he
  exact ⟨(Y.tet L.vertex).eq_zero_of_zpow_eq_zpow hkl hlm
      (fun _ => zpow_rotation_ne_one hirr _ hkl) he,
    (Y.tet L.vertex).eq_zero_of_zpow_eq_zpow hkm hlm.symm
      (fun _ => zpow_rotation_ne_one hirr _ hkm) he.symm⟩

include hp hdev hh in
/-- The same for the meridians themselves. -/
theorem eq_zero_of_meridian_zpow_eq (hirr : ∀ c, Irrational (a c)) {k l m : Fin 4} (hkl : k ≠ l)
    (hkm : k ≠ m) (hlm : l ≠ m)
    (hG : ∀ x, dev ((PieceLift.meridian hp L k l).1 x) = G (dev x))
    (hG' : ∀ x, dev ((PieceLift.meridian hp L k m).1 x) = G' (dev x)) {n r : ℤ}
    (he : PieceLift.meridian hp L k l ^ n = PieceLift.meridian hp L k m ^ r) : n = 0 ∧ r = 0 := by
  refine eq_zero_of_holonomy_zpow_eq hp hdev hh hirr hkl hkm hlm hG hG' (mul_right_cancel (b := h)
    (develop_unique (Y := Y) (v := L.vertex) fun q => ?_))
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← hh, ← dev_zpow hG, ← dev_zpow hG', he]

omit [SimplyConnectedSpace E] in
/-- The cosine at the edge of two faces is that of the parameter of the strand between the two
other corners. -/
theorem minkowskiPairing_unitNormal_edge (v : Fin g) (e : Equiv.Perm (Fin 4)) :
    minkowskiPairing ((Y.tet v).unitNormal (e 0)) ((Y.tet v).unitNormal (e 1)) =
      Real.cos (Real.pi * |a (D.strand v (strandBetween (e 2) (e 3)))|) := by
  rw [(Y.tet v).minkowskiPairing_unitNormal, gramMatrix, of_apply,
    if_neg (e.injective.ne (by decide)), Y.angles_eq, D.edgeAngle_edgeIndex, neg_neg]

end FundamentalShadowLink.BlockModel
