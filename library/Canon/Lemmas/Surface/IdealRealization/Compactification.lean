/-
The compactification of a glued space of ideal triangles without boundary: a disc is glued in
around each cusp.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspChartSmooth
import Canon.Lemmas.Surface.IdealRealization.Separated
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.TangentSection

/-!
# The compactification of a glued space of ideal triangles

Let `side : F → Fin 3 → E` be a labelling of the sides of finitely many ideal triangles in which
every label is carried by exactly two sides.  The chart around the cusps
(`Surface.IdealRealization.cuspMap`) identifies the neighbourhood
`Surface.IdealRealization.cuspDomain side` of the cusps of the glued space with a union of
punctured discs of the half-plane.  Gluing the discs themselves to the glued space along this
chart (`Manifold.OpenGluing`) fills the cusps in: the result is a compact Hausdorff smooth
oriented surface without boundary, and the glued space is the complement of finitely many
points in it, one for each cycle of corners.

## Main definitions

* `Surface.IdealRealization.cuspDiscs hb`: the union of the open discs of radius `1 / 4` around
  the centres of the cusps, an open subset of the half-plane.
* `Surface.IdealRealization.cuspGlue hb`: the chart around the cusps, with values in this open
  subset.

## Main statements

* `Surface.IdealRealization.exists_compactification`: the compact surface `K`, with the
  inclusion of the glued space as an injective orientation-preserving local diffeomorphism
  whose image is the complement of finitely many points, as many as there are cusps.
-/

open Complex Function Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-! ### The complex coordinate of the half-plane -/

/-- The complex coordinate of a point of the half-plane. -/
def halfPlaneCoord (y : EuclideanHalfSpace 2) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm y.1

/-- The complex coordinate of the half-plane is continuous. -/
theorem continuous_halfPlaneCoord : Continuous halfPlaneCoord :=
  Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val

/-- The complex coordinate of the half-plane is an embedding. -/
theorem isEmbedding_halfPlaneCoord : IsEmbedding halfPlaneCoord :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal

/-- The real part of the complex coordinate of a point of the half-plane is its first coordinate. -/
theorem re_halfPlaneCoord (y : EuclideanHalfSpace 2) : (halfPlaneCoord y).re = y.1 0 := by
  simp [halfPlaneCoord]

/-- A complex number at distance less than `1 / 4` from the centre of a cusp has real part
larger than `3 / 4`. -/
theorem lt_re_of_norm_sub_cuspCentre_lt {w : ℂ} {n : ℕ} (h : ‖w - cuspCentre n‖ < 1 / 4) :
    3 / 4 < w.re := by
  have h1 := abs_re_le_norm (w - cuspCentre n)
  rw [sub_re, cuspCentre_re] at h1
  have h2 := abs_lt.1 (lt_of_le_of_lt h1 h)
  linarith [h2.1]

/-- The centres of the cusps are different. -/
theorem cuspCentre_injective : Injective cuspCentre := by
  intro n n' h
  have h1 := congrArg Complex.im h
  rw [cuspCentre_im, cuspCentre_im] at h1
  have h2 : (n : ℝ) = n' := by linarith
  exact_mod_cast h2

namespace IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F]
  [hs : Fact (SideLeTwo side)] (hb : ∀ f k, ¬ IsBoundarySide side f k)

/-! ### The discs around the centres of the cusps -/

/-- The union of the open discs of radius `1 / 4` around the centres of the cusps, as an open
subset of the half-plane. -/
def cuspDiscs : TopologicalSpace.Opens (EuclideanHalfSpace 2) where
  carrier := {y | ∃ c : F × Fin 3,
    ‖halfPlaneCoord y - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c)‖ < 1 / 4}
  is_open' := by
    have e : {y : EuclideanHalfSpace 2 | ∃ c : F × Fin 3,
        ‖halfPlaneCoord y - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c)‖ < 1 / 4} =
        ⋃ c : F × Fin 3, {y : EuclideanHalfSpace 2 |
          ‖halfPlaneCoord y - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c)‖ < 1 / 4} := by
      ext y
      simp
    rw [e]
    exact isOpen_iUnion fun c =>
      isOpen_lt (continuous_halfPlaneCoord.sub continuous_const).norm continuous_const

/-- The point of the discs with a given complex coordinate. -/
def discPoint (c : F × Fin 3) (w : ℂ)
    (hw : ‖w - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c)‖ < 1 / 4) : cuspDiscs hb :=
  ⟨⟨Complex.orthonormalBasisOneI.repr w, by
    have h := lt_re_of_norm_sub_cuspCentre_lt hw
    have e : Complex.orthonormalBasisOneI.repr w 0 = w.re := by simp
    rw [e]
    linarith⟩, ⟨c, by
    have e : halfPlaneCoord ⟨Complex.orthonormalBasisOneI.repr w, by
        have h := lt_re_of_norm_sub_cuspCentre_lt hw
        have e : Complex.orthonormalBasisOneI.repr w 0 = w.re := by simp
        rw [e]
        linarith⟩ = w := LinearIsometryEquiv.symm_apply_apply _ _
    rw [e]
    exact hw⟩⟩

/-- The point of the discs with the complex coordinate `w` has the complex coordinate `w`. -/
theorem halfPlaneCoord_discPoint (c : F × Fin 3) (w : ℂ)
    (hw : ‖w - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c)‖ < 1 / 4) :
    halfPlaneCoord (discPoint hb c w hw).1 = w :=
  LinearIsometryEquiv.symm_apply_apply _ _

/-- The complex coordinate is injective on the discs. -/
theorem halfPlaneCoord_val_injective :
    Injective fun y : cuspDiscs hb => halfPlaneCoord y.1 :=
  isEmbedding_halfPlaneCoord.injective.comp Subtype.val_injective

/-- The discs around the centres of the cusps have no boundary. -/
theorem boundary_cuspDiscs : (𝓡∂ 2).boundary (cuspDiscs hb) = ∅ := by
  have h := IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞) (by simp)
    (Manifold.isLocalDiffeomorph_subtype_val (cuspDiscs hb))
  rw [← h]
  refine Set.eq_empty_of_forall_notMem fun y hy => ?_
  have h0 : y.1.1 0 = 0 := (Manifold.euclideanHalfSpace_mem_boundary_iff y.1).1 hy
  obtain ⟨c, hc⟩ := y.2
  have h1 := lt_re_of_norm_sub_cuspCentre_lt hc
  rw [re_halfPlaneCoord, h0] at h1
  norm_num at h1

/-- The points of the discs at distance at most `1 / 8` from a centre form a compact set. -/
theorem isCompact_cuspDiscs_le :
    IsCompact {y : cuspDiscs hb | ∃ c : F × Fin 3,
      ‖halfPlaneCoord y.1 - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c)‖ ≤ 1 / 8} := by
  have hemb : IsEmbedding fun y : cuspDiscs hb => halfPlaneCoord y.1 :=
    isEmbedding_halfPlaneCoord.comp IsEmbedding.subtypeVal
  rw [hemb.isCompact_iff]
  have e : (fun y : cuspDiscs hb => halfPlaneCoord y.1) '' {y : cuspDiscs hb | ∃ c : F × Fin 3,
      ‖halfPlaneCoord y.1 - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c)‖ ≤ 1 / 8} =
      ⋃ c : F × Fin 3,
        Metric.closedBall (cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c)) (1 / 8) := by
    ext w
    simp only [mem_image, mem_ofPred_eq, mem_iUnion, mem_closedBall_iff_norm]
    constructor
    · rintro ⟨y, ⟨c, hc⟩, rfl⟩
      exact ⟨c, hc⟩
    · rintro ⟨c, hc⟩
      have hw : ‖w - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c)‖ < 1 / 4 := by linarith
      exact ⟨discPoint hb c w hw, ⟨c, by rw [halfPlaneCoord_discPoint]; exact hc⟩,
        halfPlaneCoord_discPoint hb c w hw⟩
  rw [e]
  exact isCompact_iUnion fun c => isCompact_closedBall _ _

/-! ### The chart around the cusps as a gluing map -/

variable [Nonempty F]

/-- The complex coordinate of the value of the chart around the cusps. -/
theorem halfPlaneCoord_cuspMap (z : IdealRealization side) :
    halfPlaneCoord (cuspMap hb z) = cuspMapC hs.out hb z :=
  LinearIsometryEquiv.symm_apply_apply _ _

/-- The chart around the cusps takes its values in the discs around the centres of the cusps. -/
theorem cuspMap_mem (z : IdealRealization side) : cuspMap hb z ∈ cuspDiscs hb := by
  obtain ⟨c, hc⟩ := exists_norm_cuspMapC_sub_lt hs.out hb z
  exact ⟨c, by rw [halfPlaneCoord_cuspMap]; exact hc⟩

/-- The chart around the cusps, with values in the discs around the centres of the cusps. -/
def cuspGlue (z : IdealRealization side) : cuspDiscs hb :=
  ⟨cuspMap hb z, cuspMap_mem hb z⟩

/-- The complex coordinate of the chart around the cusps with values in the discs is the complex
chart `cuspMapC`. -/
theorem halfPlaneCoord_cuspGlue (z : IdealRealization side) :
    halfPlaneCoord (cuspGlue hb z).1 = cuspMapC hs.out hb z :=
  halfPlaneCoord_cuspMap hb z

/-- The chart around the cusps is injective on its domain. -/
theorem injOn_cuspGlue : InjOn (cuspGlue hb) (cuspDomain side) := by
  intro z hz z' hz' h
  refine injOn_cuspMapC hs.out hb hz hz' ?_
  rw [← halfPlaneCoord_cuspGlue hb z, ← halfPlaneCoord_cuspGlue hb z', h]

/-- The chart around the cusps is a local diffeomorphism into the discs at every point of its
domain. -/
theorem isLocalDiffeomorphAt_cuspGlue {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (cuspGlue hb) z :=
  Manifold.isLocalDiffeomorphAt_of_comp_left (j := Subtype.val) Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val (cuspDiscs hb) (cuspGlue hb z))
    (isLocalDiffeomorphAt_cuspMap hb hz)

/-- The chart around the cusps preserves the orientation, for the standard orientation of the
discs. -/
theorem preservesAt_cuspGlue {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    (orientation (side := side)).PreservesAt
      ((Manifold.Orientation.ofModel (𝓡∂ 2) planeOrientation).restrictOpens (cuspDiscs hb))
      (cuspGlue hb) z :=
  Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    ((Manifold.Orientation.ofModel (𝓡∂ 2) planeOrientation).restrictOpens_preserves
      (cuspDiscs hb) (cuspGlue hb z))
    (preservesAt_cuspMap hb hz)
    ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) (cuspDiscs hb)
      (cuspGlue hb z)).mdifferentiableAt one_ne_zero)
    ((isLocalDiffeomorphAt_cuspGlue hb hz).contMDiffAt.mdifferentiableAt (by simp))

/-- The image of the domain of the chart around the cusps: the discs without their centres. -/
theorem mem_image_cuspGlue_iff {y : cuspDiscs hb} :
    y ∈ cuspGlue hb '' cuspDomain side ↔ ∀ c : F × Fin 3,
      halfPlaneCoord y.1 ≠ cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c) := by
  constructor
  · rintro ⟨z, hz, rfl⟩ c hc
    rw [halfPlaneCoord_cuspGlue] at hc
    have h1 := norm_cuspMapC_sub_eq hs.out hb hz (c := c) (by rw [hc, sub_self, norm_zero]; norm_num)
    rw [hc, sub_self, norm_zero] at h1
    exact (cuspRadius_pos z).ne h1
  · intro h
    obtain ⟨c, hc⟩ := y.2
    obtain ⟨z, hz, hzv⟩ := exists_cuspMapC_eq hs.out hb c (h c) hc
    refine ⟨z, hz, halfPlaneCoord_val_injective hb ?_⟩
    change halfPlaneCoord (cuspGlue hb z).1 = halfPlaneCoord y.1
    rw [halfPlaneCoord_cuspGlue, hzv]

/-! ### The compactification -/

/-- **The compactification of a glued space of ideal triangles without boundary.**  There is a
compact Hausdorff smooth oriented surface `K` without boundary and an injective local
diffeomorphism `j` from the glued space into `K` which preserves the orientations and whose image
is the complement of finitely many points, as many as there are cycles of corners. -/
theorem exists_compactification :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (oK : Manifold.Orientation (𝓡∂ 2) K)
      (j : IdealRealization side → K),
      CompactSpace K ∧ T2Space K ∧ (𝓡∂ 2).boundary K = ∅ ∧
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧ Injective j ∧
      (orientation (side := side)).Preserves oK j ∧ (range j)ᶜ.Finite ∧
      (range j)ᶜ.ncard = (range (CuspCycle.label (cornerPerm hs.out hb))).ncard := by
  set σ := cornerPerm hs.out hb with hσdef
  have : Nonempty (IdealRealization side) := ⟨mk side (Classical.arbitrary F) centre⟩
  have : T2Space (IdealRealization side) := t2Space hs.out
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt
    (I := 𝓡∂ 2) (n := ∞) ⟨cuspDomain side, isOpen_cuspDomain⟩ (cuspGlue hb) (injOn_cuspGlue hb)
    (fun x hx => isLocalDiffeomorphAt_cuspGlue hb hx)
  have hmemU : ∀ x, x ∈ D.U ↔ x ∈ cuspDomain side := fun x => by rw [hDU]; rfl
  have hmemV : ∀ y : cuspDiscs hb, y ∈ D.V ↔
      ∀ c : F × Fin 3, halfPlaneCoord y.1 ≠ cuspCentre (CuspCycle.label σ c) := fun y => by
    rw [← SetLike.mem_coe, hDV]
    exact mem_image_cuspGlue_iff hb
  -- the glued space is Hausdorff
  have : T2Space D.Space := by
    refine D.t2Space fun x y hx hy => ?_
    refine ⟨{z | 1 / 8 < cuspRadius side z},
      {y' : cuspDiscs hb | ∃ c : F × Fin 3,
        ‖halfPlaneCoord y'.1 - cuspCentre (CuspCycle.label σ c)‖ < 1 / 8},
      isOpen_lt continuous_const continuous_cuspRadius, ?_, ?_, ?_, ?_⟩
    · have e : {y' : cuspDiscs hb | ∃ c : F × Fin 3,
          ‖halfPlaneCoord y'.1 - cuspCentre (CuspCycle.label σ c)‖ < 1 / 8} =
          ⋃ c : F × Fin 3, {y' : cuspDiscs hb |
            ‖halfPlaneCoord y'.1 - cuspCentre (CuspCycle.label σ c)‖ < 1 / 8} := by
        ext y'
        simp
      rw [e]
      exact isOpen_iUnion fun c => isOpen_lt
        ((continuous_halfPlaneCoord.comp continuous_subtype_val).sub continuous_const).norm
        continuous_const
    · have h1 : ¬ cuspRadius side x < 1 / 4 := fun h => hx ((hmemU x).2 h)
      change 1 / 8 < cuspRadius side x
      linarith [not_lt.1 h1]
    · have h1 : ¬ ∀ c : F × Fin 3, halfPlaneCoord y.1 ≠ cuspCentre (CuspCycle.label σ c) :=
        fun h => hy ((hmemV y).2 h)
      push Not at h1
      obtain ⟨c, hc⟩ := h1
      exact ⟨c, by rw [hc, sub_self, norm_zero]; norm_num⟩
    · rintro x' hx' hx'U ⟨c, hc⟩
      have hx'd : x' ∈ cuspDomain side := (hmemU x').1 hx'U
      rw [hDσ, halfPlaneCoord_cuspGlue] at hc
      have h1 := norm_cuspMapC_sub_eq hs.out hb hx'd (c := c) (by linarith)
      have h2 : 1 / 8 < cuspRadius side x' := hx'
      linarith
  -- the glued space is compact
  have : CompactSpace D.Space := by
    refine D.compactSpace (isCompact_le_cuspRadius (side := side) (ε := 1 / 8) (by norm_num))
      (isCompact_cuspDiscs_le hb) (fun z => ?_) (fun y => ?_)
    · by_cases h : 1 / 8 ≤ cuspRadius side z
      · exact Or.inl h
      · push Not at h
        have hz : z ∈ cuspDomain side := by
          change cuspRadius side z < 1 / 4
          linarith
        refine Or.inr ⟨(hmemU z).2 hz, ?_⟩
        obtain ⟨c, hc⟩ := exists_norm_cuspMapC_sub hs.out hb hz
        refine ⟨c, ?_⟩
        rw [hDσ, halfPlaneCoord_cuspGlue, hc]
        exact h.le
    · obtain ⟨c, hc⟩ := y.2
      by_cases h : ‖halfPlaneCoord y.1 - cuspCentre (CuspCycle.label σ c)‖ ≤ 1 / 8
      · exact Or.inl ⟨c, h⟩
      · push Not at h
        have hne : halfPlaneCoord y.1 ≠ cuspCentre (CuspCycle.label σ c) := by
          intro h0
          rw [h0, sub_self, norm_zero] at h
          norm_num at h
        obtain ⟨z, hz, hzv⟩ := exists_cuspMapC_eq hs.out hb c hne hc
        have hzy : cuspGlue hb z = y := by
          refine halfPlaneCoord_val_injective hb ?_
          change halfPlaneCoord (cuspGlue hb z).1 = halfPlaneCoord y.1
          rw [halfPlaneCoord_cuspGlue, hzv]
        have hzU : z ∈ D.U := (hmemU z).2 hz
        have hyV : y ∈ D.V := by
          rw [← hzy, ← hDσ]
          exact D.σ_mem z hzU
        refine Or.inr ⟨hyV, ?_⟩
        have hτ : D.τ y = z := by
          rw [← hzy, ← hDσ]
          exact D.τ_σ z hzU
        rw [hτ]
        have h1 := norm_cuspMapC_sub_eq hs.out hb hz (c := c) (by rw [hzv]; linarith)
        rw [hzv] at h1
        change 1 / 8 ≤ cuspRadius side z
        linarith
  -- the smooth structure and the orientation
  have : IsManifold (𝓡∂ 2) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  have hD1 : D.IsSmooth (𝓡∂ 2) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have : IsManifold (𝓡∂ 2) 1 D.Space := Manifold.OpenGluing.isManifold hD1
  obtain ⟨oS, ho, -⟩ := Manifold.OpenGluing.exists_orientation hD1 (orientation (side := side))
    ((Manifold.Orientation.ofModel (𝓡∂ 2) planeOrientation).restrictOpens (cuspDiscs hb))
    (fun x hx => by rw [hDσ]; exact preservesAt_cuspGlue hb ((hmemU x).1 hx))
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
  have himage : (fun y : cuspDiscs hb => halfPlaneCoord y.1) '' {y | y ∉ D.V} =
      cuspCentre '' range (CuspCycle.label σ) := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : ¬ ∀ c : F × Fin 3, halfPlaneCoord y.1 ≠ cuspCentre (CuspCycle.label σ c) :=
        fun h => hy ((hmemV y).2 h)
      push Not at h1
      obtain ⟨c, hc⟩ := h1
      exact ⟨_, ⟨c, rfl⟩, hc.symm⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      have hw : ‖cuspCentre (CuspCycle.label σ c) - cuspCentre (CuspCycle.label σ c)‖ < 1 / 4 := by
        rw [sub_self, norm_zero]
        norm_num
      refine ⟨discPoint hb c _ hw, fun hV => ?_, halfPlaneCoord_discPoint hb c _ hw⟩
      exact (hmemV _).1 hV c (halfPlaneCoord_discPoint hb c _ hw)
  have hfin : {y : cuspDiscs hb | y ∉ D.V}.Finite := by
    refine Set.Finite.of_finite_image ?_ (halfPlaneCoord_val_injective hb).injOn
    rw [himage]
    exact (Set.finite_range _).image _
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, oS, D.inl, inferInstance,
    inferInstance, ?_, fun x => Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD x,
    D.inl_injective, ho, ?_, ?_⟩
  · rw [Manifold.OpenGluing.boundary_eq hD (by simp), boundary_eq_empty hb, boundary_cuspDiscs,
      image_empty, image_empty, empty_union]
  · rw [hcompl]
    exact hfin.image _
  · rw [hcompl, Set.ncard_image_of_injective _ D.inr_injective,
      ← Set.ncard_image_of_injective _ (halfPlaneCoord_val_injective hb), himage,
      Set.ncard_image_of_injective _ cuspCentre_injective]

end IdealRealization

end Surface
