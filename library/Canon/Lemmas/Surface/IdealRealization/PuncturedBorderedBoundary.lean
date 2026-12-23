/-
A glued space of finitely many ideal triangles, possibly with boundary, is a punctured bordered
surface.
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryCuspChartSmooth
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.PuncturedBorderedOfEmbedding

/-!
# Glued spaces of ideal triangles with boundary are punctured bordered surfaces

Let `side : F → Fin 3 → E` be a labelling of the sides of finitely many ideal triangles in which
no label is used three times.  The chart around the cusps
(`Surface.IdealRealization.bCuspMap`) identifies the neighbourhood
`Surface.IdealRealization.cuspDomain side` of the cusps of the glued space with a union of
punctured discs and of punctured half-discs of the half-plane, the half-discs being centred on
the boundary of the half-plane.  Gluing the discs and half-discs themselves to the glued space
along this chart (`Manifold.OpenGluing`) fills the cusps in: the result is a compact Hausdorff
smooth oriented surface with boundary, the glued space is the complement of finitely many points
in it, and every component of the boundary of the compact surface contains one of these points,
an end of a boundary side.  Hence the glued space is a punctured bordered surface.

## Main definitions

* `Surface.IdealRealization.bCuspDiscs side`: the union of the open discs and half-discs of
  radius `1 / 4` around the centres of the cusps, an open subset of the half-plane.
* `Surface.IdealRealization.bCuspGlue`: the chart around the cusps, with values in this open
  subset.

## Main statements

* `Surface.IdealRealization.isPuncturedBordered_of_sideLeTwo`: the glued space of a non-empty
  finite family of ideal triangles, with the orientation of its charts, is a punctured bordered
  surface.
-/

open Complex Function Topology Set Module Filter
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace IdealRealization

universe u v

variable {F : Type u} {E : Type v} (side : F → Fin 3 → E) [Finite F]
  [hs : Fact (SideLeTwo side)]

/-! ### The discs and half-discs around the centres of the cusps -/

/-- The union of the open discs of radius `1 / 4` around the centres of the cusps of the glued
space, as an open subset of the half-plane: a disc for a cusp in the interior, a half-disc for a
cusp on the boundary. -/
def bCuspDiscs : TopologicalSpace.Opens (EuclideanHalfSpace 2) where
  carrier := {y | ∃ c : F × Fin 3,
    ‖halfPlaneCoord y - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4}
  is_open' := by
    have e : {y : EuclideanHalfSpace 2 | ∃ c : F × Fin 3,
        ‖halfPlaneCoord y - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4} =
        ⋃ c : F × Fin 3, {y : EuclideanHalfSpace 2 |
          ‖halfPlaneCoord y - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4} := by
      ext y
      simp
    rw [e]
    exact isOpen_iUnion fun c =>
      isOpen_lt (continuous_halfPlaneCoord.sub continuous_const).norm continuous_const

variable {side}

/-- The point of the discs with a given complex coordinate. -/
def bDiscPoint (c : F × Fin 3) (w : ℂ)
    (hw : ‖w - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4) (hre : 0 ≤ w.re) :
    bCuspDiscs side :=
  ⟨⟨Complex.orthonormalBasisOneI.repr w, by
    have e : Complex.orthonormalBasisOneI.repr w 0 = w.re := by simp
    rw [e]
    exact hre⟩, ⟨c, by
    change ‖Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr w) - _‖
      < 1 / 4
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hw⟩⟩

/-- The point of the discs with the complex coordinate `w` has the complex coordinate `w`. -/
theorem halfPlaneCoord_bDiscPoint (c : F × Fin 3) (w : ℂ)
    (hw : ‖w - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4) (hre : 0 ≤ w.re) :
    halfPlaneCoord (bDiscPoint c w hw hre).1 = w :=
  LinearIsometryEquiv.symm_apply_apply _ _

/-- The complex coordinate is an embedding of the discs into the plane. -/
theorem isEmbedding_halfPlaneCoord_val :
    IsEmbedding fun y : bCuspDiscs side => halfPlaneCoord y.1 :=
  isEmbedding_halfPlaneCoord.comp IsEmbedding.subtypeVal

/-- A point of the discs is on the boundary exactly when its complex coordinate is on the
imaginary axis. -/
theorem mem_boundary_bCuspDiscs_iff (y : bCuspDiscs side) :
    y ∈ (𝓡∂ 2).boundary (bCuspDiscs side) ↔ (halfPlaneCoord y.1).re = 0 := by
  have h := IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞) (by simp)
    (Manifold.isLocalDiffeomorph_subtype_val (bCuspDiscs side))
  rw [← h, mem_preimage, Manifold.euclideanHalfSpace_mem_boundary_iff, re_halfPlaneCoord]

/-- The points of the discs at distance at most `1 / 8` from a centre form a compact set. -/
theorem isCompact_bCuspDiscs_le :
    IsCompact {y : bCuspDiscs side | ∃ c : F × Fin 3,
      ‖halfPlaneCoord y.1 - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ ≤ 1 / 8} := by
  rw [isEmbedding_halfPlaneCoord_val.isCompact_iff]
  have e : (fun y : bCuspDiscs side => halfPlaneCoord y.1) '' {y : bCuspDiscs side |
      ∃ c : F × Fin 3, ‖halfPlaneCoord y.1 - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ ≤ 1 / 8} =
      ⋃ c : F × Fin 3,
        Metric.closedBall (bCuspCentre hs.out (Sum.inl c.1, c.2)) (1 / 8) ∩ {w : ℂ | 0 ≤ w.re} := by
    ext w
    simp only [mem_image, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_closedBall_iff_norm]
    constructor
    · rintro ⟨y, ⟨c, hc⟩, rfl⟩
      exact ⟨c, hc, by rw [re_halfPlaneCoord]; exact y.1.2⟩
    · rintro ⟨c, hc, hre⟩
      have hw : ‖w - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4 := by linarith
      exact ⟨bDiscPoint c w hw hre, ⟨c, by rw [halfPlaneCoord_bDiscPoint]; exact hc⟩,
        halfPlaneCoord_bDiscPoint c w hw hre⟩
  rw [e]
  exact isCompact_iUnion fun c => (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)

/-! ### The chart around the cusps as a gluing map -/

variable [Nonempty F]

/-- The chart around the cusps takes its values in the discs around the centres of the cusps. -/
theorem bCuspMap_mem {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    bCuspMap z ∈ bCuspDiscs side := by
  obtain ⟨c, hc⟩ := exists_norm_bCuspMapC_sub hs.out hz
  exact ⟨c, by rw [halfPlaneCoord_bCuspMap hz, hc]; exact hz⟩

open Classical in
/-- The chart around the cusps, with values in the discs around the centres of the cusps; away
from the cusps its value is one of the centres. -/
def bCuspGlue (z : IdealRealization side) : bCuspDiscs side :=
  if h : z ∈ cuspDomain side then ⟨bCuspMap z, bCuspMap_mem h⟩
  else bDiscPoint (Classical.arbitrary F, 0) (bCuspCentre hs.out (Sum.inl (Classical.arbitrary F), 0))
    (by rw [sub_self, norm_zero]; norm_num) (re_bCuspCentre_nonneg hs.out _)

/-- On its domain the chart around the cusps with values in the discs is the chart with values
in the half-plane. -/
theorem coe_bCuspGlue {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    (bCuspGlue z).1 = bCuspMap z := by
  unfold bCuspGlue
  rw [dif_pos hz]

/-- On its domain the complex coordinate of the chart around the cusps with values in the
discs is the complex chart. -/
theorem halfPlaneCoord_bCuspGlue {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    halfPlaneCoord (bCuspGlue z).1 = bCuspMapC hs.out z := by
  rw [coe_bCuspGlue hz, halfPlaneCoord_bCuspMap hz]

/-- The chart around the cusps is injective on its domain. -/
theorem injOn_bCuspGlue : InjOn (bCuspGlue (side := side)) (cuspDomain side) := by
  intro z hz z' hz' h
  refine injOn_bCuspMapC hs.out hz hz' ?_
  rw [← halfPlaneCoord_bCuspGlue hz, ← halfPlaneCoord_bCuspGlue hz', h]

/-- Near a point of its domain, the chart with values in the discs is the chart with values in
the half-plane. -/
theorem eventually_coe_bCuspGlue {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    bCuspMap (side := side) =ᶠ[𝓝 z] (Subtype.val : bCuspDiscs side → EuclideanHalfSpace 2) ∘
      bCuspGlue := by
  filter_upwards [isOpen_cuspDomain.mem_nhds hz] with z' hz'
  exact (coe_bCuspGlue hz').symm

/-- The chart around the cusps is a local diffeomorphism into the discs at every point of its
domain. -/
theorem isLocalDiffeomorphAt_bCuspGlue {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (bCuspGlue (side := side)) z :=
  Manifold.isLocalDiffeomorphAt_of_comp_left (j := Subtype.val) Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val (bCuspDiscs side) (bCuspGlue z))
    (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_bCuspMap hz)
      (eventually_coe_bCuspGlue hz))

/-- The chart around the cusps preserves the orientation, for the standard orientation of the
discs. -/
theorem preservesAt_bCuspGlue {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    (orientation (side := side)).PreservesAt
      ((Manifold.Orientation.ofModel (𝓡∂ 2) planeOrientation).restrictOpens (bCuspDiscs side))
      bCuspGlue z :=
  Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    ((Manifold.Orientation.ofModel (𝓡∂ 2) planeOrientation).restrictOpens_preserves
      (bCuspDiscs side) (bCuspGlue z))
    (Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (preservesAt_bCuspMap hz)
      (eventually_coe_bCuspGlue hz))
    ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) (bCuspDiscs side)
      (bCuspGlue z)).mdifferentiableAt one_ne_zero)
    ((isLocalDiffeomorphAt_bCuspGlue hz).contMDiffAt.mdifferentiableAt (by simp))

/-- The image of the domain of the chart around the cusps: the discs without their centres. -/
theorem mem_image_bCuspGlue_iff {y : bCuspDiscs side} :
    y ∈ bCuspGlue '' cuspDomain side ↔ ∀ c : F × Fin 3,
      halfPlaneCoord y.1 ≠ bCuspCentre hs.out (Sum.inl c.1, c.2) := by
  constructor
  · rintro ⟨z, hz, rfl⟩ c hc
    rw [halfPlaneCoord_bCuspGlue hz] at hc
    have h1 := norm_bCuspMapC_sub_eq hs.out hz (c := (Sum.inl c.1, c.2))
      (by rw [hc, sub_self, norm_zero]; norm_num)
    rw [hc, sub_self, norm_zero] at h1
    exact (cuspRadius_pos z).ne h1
  · intro h
    obtain ⟨c, hc⟩ := y.2
    have hre : 0 ≤ (halfPlaneCoord y.1).re := by
      rw [re_halfPlaneCoord]
      exact y.1.2
    obtain ⟨z, hz, hzv⟩ := exists_bCuspMapC_eq hs.out c (h c) hc hre
    refine ⟨z, hz, isEmbedding_halfPlaneCoord_val.injective ?_⟩
    rw [halfPlaneCoord_bCuspGlue hz, hzv]

/-! ### The compactification -/

/-- **Glued spaces of ideal triangles are punctured bordered surfaces.**  The space obtained by
gluing the sides of a non-empty finite family of ideal triangles, every label being used at most
twice, with its smooth structure and the orientation of its charts, is a punctured bordered
surface: the complement of finitely many points in a compact oriented surface with boundary,
every boundary component of which contains one of these points. -/
theorem isPuncturedBordered_of_sideLeTwo : IsPuncturedBordered (orientation (side := side)) := by
  have : Nonempty (IdealRealization side) := ⟨mk side (Classical.arbitrary F) centre⟩
  have : T2Space (IdealRealization side) := t2Space hs.out
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt
    (I := 𝓡∂ 2) (n := ∞) ⟨cuspDomain side, isOpen_cuspDomain⟩ (bCuspGlue (side := side))
    injOn_bCuspGlue (fun x hx => isLocalDiffeomorphAt_bCuspGlue hx)
  have hmemU : ∀ x, x ∈ D.U ↔ x ∈ cuspDomain side := fun x => by rw [hDU]; rfl
  have hmemV : ∀ y : bCuspDiscs side, y ∈ D.V ↔
      ∀ c : F × Fin 3, halfPlaneCoord y.1 ≠ bCuspCentre hs.out (Sum.inl c.1, c.2) := fun y => by
    rw [← SetLike.mem_coe, hDV]
    exact mem_image_bCuspGlue_iff
  -- the glued space is Hausdorff
  have : T2Space D.Space := by
    refine D.t2Space fun x y hx hy => ?_
    refine ⟨{z | 1 / 8 < cuspRadius side z},
      {y' : bCuspDiscs side | ∃ c : F × Fin 3,
        ‖halfPlaneCoord y'.1 - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 8},
      isOpen_lt continuous_const continuous_cuspRadius, ?_, ?_, ?_, ?_⟩
    · have e : {y' : bCuspDiscs side | ∃ c : F × Fin 3,
          ‖halfPlaneCoord y'.1 - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 8} =
          ⋃ c : F × Fin 3, {y' : bCuspDiscs side |
            ‖halfPlaneCoord y'.1 - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 8} := by
        ext y'
        simp
      rw [e]
      exact isOpen_iUnion fun c => isOpen_lt
        ((continuous_halfPlaneCoord.comp continuous_subtype_val).sub continuous_const).norm
        continuous_const
    · have h1 : ¬ cuspRadius side x < 1 / 4 := fun h => hx ((hmemU x).2 h)
      change 1 / 8 < cuspRadius side x
      linarith [not_lt.1 h1]
    · have h1 : ¬ ∀ c : F × Fin 3,
          halfPlaneCoord y.1 ≠ bCuspCentre hs.out (Sum.inl c.1, c.2) :=
        fun h => hy ((hmemV y).2 h)
      push Not at h1
      obtain ⟨c, hc⟩ := h1
      exact ⟨c, by rw [hc, sub_self, norm_zero]; norm_num⟩
    · rintro x' hx' hx'U ⟨c, hc⟩
      have hx'd : x' ∈ cuspDomain side := (hmemU x').1 hx'U
      rw [hDσ, halfPlaneCoord_bCuspGlue hx'd] at hc
      have h1 := norm_bCuspMapC_sub_eq hs.out hx'd (c := (Sum.inl c.1, c.2)) (by linarith)
      have h2 : 1 / 8 < cuspRadius side x' := hx'
      linarith
  -- the glued space is compact
  have : CompactSpace D.Space := by
    refine D.compactSpace (isCompact_le_cuspRadius (side := side) (ε := 1 / 8) (by norm_num))
      isCompact_bCuspDiscs_le (fun z => ?_) (fun y => ?_)
    · by_cases h : 1 / 8 ≤ cuspRadius side z
      · exact Or.inl h
      · push Not at h
        have hz : z ∈ cuspDomain side := by
          change cuspRadius side z < 1 / 4
          linarith
        refine Or.inr ⟨(hmemU z).2 hz, ?_⟩
        obtain ⟨c, hc⟩ := exists_norm_bCuspMapC_sub hs.out hz
        refine ⟨c, ?_⟩
        rw [hDσ, halfPlaneCoord_bCuspGlue hz, hc]
        exact h.le
    · obtain ⟨c, hc⟩ := y.2
      by_cases h : ‖halfPlaneCoord y.1 - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ ≤ 1 / 8
      · exact Or.inl ⟨c, h⟩
      · push Not at h
        have hne : halfPlaneCoord y.1 ≠ bCuspCentre hs.out (Sum.inl c.1, c.2) := by
          intro h0
          rw [h0, sub_self, norm_zero] at h
          norm_num at h
        have hre : 0 ≤ (halfPlaneCoord y.1).re := by
          rw [re_halfPlaneCoord]
          exact y.1.2
        obtain ⟨z, hz, hzv⟩ := exists_bCuspMapC_eq hs.out c hne hc hre
        have hzy : bCuspGlue z = y := by
          refine isEmbedding_halfPlaneCoord_val.injective ?_
          rw [halfPlaneCoord_bCuspGlue hz, hzv]
        have hzU : z ∈ D.U := (hmemU z).2 hz
        have hyV : y ∈ D.V := by
          rw [← hzy, ← hDσ]
          exact D.σ_mem z hzU
        refine Or.inr ⟨hyV, ?_⟩
        have hτ : D.τ y = z := by
          rw [← hzy, ← hDσ]
          exact D.τ_σ z hzU
        rw [hτ]
        have h1 := norm_bCuspMapC_sub_eq hs.out hz (c := (Sum.inl c.1, c.2))
          (by rw [hzv]; linarith)
        rw [hzv] at h1
        change 1 / 8 ≤ cuspRadius side z
        linarith
  -- the smooth structure and the orientation
  have : IsManifold (𝓡∂ 2) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  have hD1 : D.IsSmooth (𝓡∂ 2) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have : IsManifold (𝓡∂ 2) 1 D.Space := Manifold.OpenGluing.isManifold hD1
  obtain ⟨oS, ho, -⟩ := Manifold.OpenGluing.exists_orientation hD1 (orientation (side := side))
    ((Manifold.Orientation.ofModel (𝓡∂ 2) planeOrientation).restrictOpens (bCuspDiscs side))
    (fun x hx => by rw [hDσ]; exact preservesAt_bCuspGlue ((hmemU x).1 hx))
  have hinl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ D.inl :=
    fun x => Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD x
  -- the points added to the glued space
  have hcompl : (range D.inl)ᶜ = D.inr '' {y | y ∉ D.V} := by
    ext p
    constructor
    · intro hp
      obtain ⟨x | y, rfl⟩ := D.surjective_proj p
      · exact absurd ⟨x, rfl⟩ hp
      · refine ⟨y, fun hy => hp ⟨D.τ y, ?_⟩, rfl⟩
        exact (D.inr_of_mem hy).symm
    · rintro ⟨y, hy, rfl⟩ ⟨x, hx⟩
      exact hy ((D.inl_eq_inr_iff.1 hx).2 ▸ D.σ_mem x (D.inl_eq_inr_iff.1 hx).1)
  have hfin : {y : bCuspDiscs side | y ∉ D.V}.Finite := by
    refine Set.Finite.of_finite_image ?_ isEmbedding_halfPlaneCoord_val.injective.injOn
    refine (Set.finite_range fun c : F × Fin 3 => bCuspCentre hs.out (Sum.inl c.1, c.2)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ¬ ∀ c : F × Fin 3,
        halfPlaneCoord y.1 ≠ bCuspCentre hs.out (Sum.inl c.1, c.2) :=
      fun h => hy ((hmemV y).2 h)
    push Not at h1
    obtain ⟨c, hc⟩ := h1
    exact ⟨c, hc.symm⟩
  have hcentre : ∀ c : F × Fin 3, ∃ y : bCuspDiscs side, y ∉ D.V ∧
      halfPlaneCoord y.1 = bCuspCentre hs.out (Sum.inl c.1, c.2) := by
    intro c
    have hw : ‖bCuspCentre hs.out (Sum.inl c.1, c.2) -
        bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4 := by
      rw [sub_self, norm_zero]
      norm_num
    refine ⟨bDiscPoint c _ hw (re_bCuspCentre_nonneg hs.out _), fun hV => ?_,
      halfPlaneCoord_bDiscPoint c _ hw _⟩
    exact (hmemV _).1 hV c (halfPlaneCoord_bDiscPoint c _ hw _)
  have hbdK := Manifold.OpenGluing.boundary_eq hD (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine isPuncturedBordered_of_isLocalDiffeomorph (K := D.Space) oS hinl D.inl_injective ho
    (P := (range D.inl)ᶜ) ?_ ?_ (compl_compl _).symm ?_
  · rw [hcompl]
    exact hfin.image _
  · obtain ⟨y, hy, -⟩ := hcentre (Classical.arbitrary F, 0)
    rw [hcompl]
    exact ⟨D.inr y, y, hy, rfl⟩
  · -- every boundary component contains an added point
    intro p hp
    by_cases hpP : p ∈ (range D.inl)ᶜ
    · exact ⟨p, mem_connectedComponentIn hp, hpP⟩
    rw [notMem_compl_iff] at hpP
    obtain ⟨z, rfl⟩ := hpP
    have hz : z ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
      have h := IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞)
        (by simp) hinl
      rw [← h]
      exact hp
    obtain ⟨f, x, rfl⟩ := exists_rep z
    obtain ⟨j, hj, hbj⟩ := (mk_mem_boundary_iff f x).1 hz
    -- the boundary side of the point
    set S : Set (IdealRealization side) :=
      mk side f '' {x' : idealTriangle | (x' : Fin 3 → ℝ) (j + 2) = 0} with hS
    have hSconn : IsConnected S :=
      (isConnected_side j).image _ (continuous_mk side f).continuousOn
    have hSbd : S ⊆ (𝓡∂ 2).boundary (IdealRealization side) := by
      rintro _ ⟨x', hx', rfl⟩
      exact (mk_mem_boundary_iff f x').2 ⟨j, hx', hbj⟩
    -- the cusp at the first end of the side
    obtain ⟨y, hyV, hyc⟩ := hcentre (f, j)
    have hm := isMixed_of_isBoundarySide hs.out hbj
    have hybd : y ∈ (𝓡∂ 2).boundary (bCuspDiscs side) := by
      rw [mem_boundary_bCuspDiscs_iff, hyc]
      exact re_bCuspCentre_of_isMixed hs.out hm
    -- the cusp is in the closure of the side
    have hcl : D.inr y ∈ closure (D.inl '' S) := by
      have h1 : y ∈ closure (bCuspGlue '' (S ∩ cuspDomain side)) := by
        rw [isEmbedding_halfPlaneCoord_val.isInducing.closure_eq_preimage_closure_image,
          mem_preimage, Metric.mem_closure_iff]
        intro ε hε
        set t : ℝ := min (ε / 2) (1 / 8) with ht
        have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
        have ht1 : t ≤ 1 / 8 := min_le_right _ _
        have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hmem : sideAt j t ∈ idealTriangle := sideAt_mem j ht0 (by linarith)
        have hcc : cornerCoord j (sideAt j t) = (t : ℂ) := by
          rw [cornerCoord_of_side (sideAt_add_two j t), sideAt_add_one]
        have hn : ‖cornerCoord j ((⟨sideAt j t, hmem⟩ : idealTriangle) : Fin 3 → ℝ)‖ < 1 / 4 := by
          rw [hcc, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          linarith
        have hzd : mk side f ⟨sideAt j t, hmem⟩ ∈ cuspDomain side :=
          mk_mem_cuspDomain_iff.2 ⟨j, hn⟩
        refine ⟨_, ⟨_, ⟨mk side f ⟨sideAt j t, hmem⟩,
          ⟨⟨_, sideAt_add_two j t, rfl⟩, hzd⟩, rfl⟩, rfl⟩, ?_⟩
        change dist (halfPlaneCoord y.1)
          (halfPlaneCoord (bCuspGlue (mk side f ⟨sideAt j t, hmem⟩)).1) < ε
        rw [halfPlaneCoord_bCuspGlue hzd, hyc, dist_comm, dist_eq_norm,
          bCuspMapC_mk_of_norm_lt hs.out hn, add_sub_cancel_left, norm_mul, norm_cuspTurn,
          one_mul, norm_cuspModel, hcc, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        exact htε
      have h2 : D.inr '' (bCuspGlue '' (S ∩ cuspDomain side)) ⊆ D.inl '' S := by
        rintro _ ⟨_, ⟨z', ⟨hz'S, hz'd⟩, rfl⟩, rfl⟩
        refine ⟨z', hz'S, ?_⟩
        have h3 := D.inr_σ ((hmemU z').2 hz'd)
        rw [hDσ] at h3
        exact h3.symm
      exact closure_mono h2 (image_closure_subset_closure_image D.continuous_inr ⟨y, h1, rfl⟩)
    -- the side with its end is a connected subset of the boundary
    have hT : IsPreconnected (insert (D.inr y) (D.inl '' S)) :=
      (hSconn.image _ D.continuous_inl.continuousOn).isPreconnected.subset_closure
        (subset_insert _ _) (insert_subset hcl subset_closure)
    have hTbd : insert (D.inr y) (D.inl '' S) ⊆ (𝓡∂ 2).boundary D.Space := by
      rw [hbdK]
      refine insert_subset (Or.inr ⟨y, hybd, rfl⟩) ?_
      exact (image_mono hSbd).trans subset_union_left
    have hpT : D.inl (mk side f x) ∈ insert (D.inr y) (D.inl '' S) :=
      Or.inr ⟨_, ⟨x, hj, rfl⟩, rfl⟩
    refine ⟨D.inr y, hT.subset_connectedComponentIn hpT hTbd (mem_insert _ _), ?_⟩
    rw [hcompl]
    exact ⟨y, hyV, rfl⟩

end IdealRealization

end Surface
