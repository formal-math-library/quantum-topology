/-
Gluing two 4-manifolds along solid tori in their boundaries.
-/
import Canon.Lemmas.TopManifold.DiscFold
import Canon.Lemmas.TopManifold.GlueCobordism

/-!
# Gluing 4-manifolds along solid tori in their boundaries

Let `j₁`, `j₂` embed `S¹ × ℂ` into the boundaries of compact 4-manifolds `W₁`, `W₂`.  The space
`SolidTorusGluing.Glued j₁ j₂` glues the two manifolds along the solid tori `S¹ × D²`.  It is a
compact 4-manifold whose boundary consists of the two boundaries without the open solid tori.

Route: the fold of `D² × [0, ∞)` onto `[0, ∞) × ℂ` turns collars of `S¹ × ℂ` into collars of the
solid tori; these give a two-sided collar `ℝ × S¹ × D²` of the seam, which supplies the charts
there; elsewhere the two pieces are open.

## Main results

* `TopManifold.SolidTorusGluing.exists_seamCollar`: the collar of a solid torus in the boundary.
* `TopManifold.SolidTorusGluing.isTopologicalManifold_glued`,
  `TopManifold.SolidTorusGluing.boundary_glued`,
  `TopManifold.SolidTorusGluing.connectedSpace_glued`: the glued manifold and its boundary.
-/

open Set Function Topology Metric
open scoped NNReal

namespace TopManifold.SolidTorusGluing

variable {W W₁ W₂ : Type*}

/-- The restriction of a map of `S¹ × ℂ` to the solid torus `S¹ × D²`. -/
def seam (j : Circle × ℂ → W) (p : Circle × closedBall (0 : ℂ) 1) : W := j (p.1, p.2)

/-- Two spaces glued along the solid tori given by `j₁` and `j₂`. -/
abbrev Glued (j₁ : Circle × ℂ → W₁) (j₂ : Circle × ℂ → W₂) :=
  GluedSpace (seam j₁) (seam j₂)

/-- The image of the seam map is the image of the solid torus. -/
theorem range_seam (j : Circle × ℂ → W) : range (seam j) = j '' {u | ‖u.2‖ ≤ 1} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, p.2), mem_closedBall_zero_iff.1 p.2.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu⟩), rfl⟩

variable [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {j : Circle × ℂ → W} {j₁ : Circle × ℂ → W₁} {j₂ : Circle × ℂ → W₂}

variable (j₁ j₂) in
/-- The inclusion of the first piece. -/
def inlMap : C(W₁, Glued j₁ j₂) := ⟨GluedSpace.inl _ _, GluedSpace.continuous_inl⟩

variable (j₁ j₂) in
/-- The inclusion of the second piece. -/
def inrMap : C(W₂, Glued j₁ j₂) := ⟨GluedSpace.inr _ _, GluedSpace.continuous_inr⟩

/-- The solid torus is closed in a Hausdorff space. -/
theorem isClosedEmbedding_seam [T2Space W] (hj : IsEmbedding j) : IsClosedEmbedding (seam j) :=
  (hj.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).continuous.isClosedEmbedding
    (hj.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).injective

omit [TopologicalSpace W] in
/-- The seam of an injective map is injective. -/
theorem seam_injective {f : Circle × ℂ → W} (hf : Injective f) : Injective (seam f) :=
  fun _ _ h => (Prod.ext_iff.1 (hf h)).elim fun h1 h2 => Prod.ext h1 (Subtype.ext h2)

/-- A point of the solid torus in the boundary lies outside the open solid torus exactly on its
torus. -/
theorem seam_mem_boundary_diff_iff {n : ℕ} [NeZero n] (hf : Injective j)
    (hsf : range j ⊆ boundary n W) (p : Circle × closedBall (0 : ℂ) 1) :
    seam j p ∈ boundary n W \ j '' {u | ‖u.2‖ < 1} ↔ ‖(p.2 : ℂ)‖ = 1 := by
  rw [seam, mem_sdiff, hf.mem_set_image]
  exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (not_lt.1 h.2),
    fun h => ⟨hsf (mem_range_self _), fun hlt => (show ‖(p.2 : ℂ)‖ < 1 from hlt).ne h⟩⟩

/-- Points of the two pieces agree exactly on the solid tori. -/
theorem inlMap_eq_inrMap_iff (hj₁ : Injective j₁) (hj₂ : Injective j₂) {x : W₁} {y : W₂} :
    inlMap j₁ j₂ x = inrMap j₁ j₂ y ↔ ∃ u, ‖u.2‖ ≤ 1 ∧ j₁ u = x ∧ j₂ u = y := by
  refine (GluedSpace.inl_eq_inr_iff (seam_injective hj₁) (seam_injective hj₂)).trans ⟨?_, ?_⟩
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨(p.1, p.2), mem_closedBall_zero_iff.1 p.2.2, rfl, rfl⟩
  · rintro ⟨u, hu, rfl, rfl⟩
    exact ⟨(u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu⟩), rfl, rfl⟩

/-- Every point of `S¹ × ℂ` has a chart into `ℝ³`. -/
theorem exists_chart_circle_prod_complex (u : Circle × ℂ) :
    ∃ φ : OpenPartialHomeomorph (Circle × ℂ) (EuclideanSpace ℝ (Fin 3)), u ∈ φ.source :=
  exists_chart_prod (k := 1) (m := 2) (exists_chart_circle u.1)
    ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩

/-- A solid torus in the boundary of a compact 4-manifold, sitting in a copy of `S¹ × ℂ`, has a
collar; it meets the boundary in its bottom and its side. -/
theorem exists_seamCollar [CompactSpace W] (hW : IsTopologicalManifold 4 W) (hj : IsEmbedding j)
    (hs : range j ⊆ boundary 4 W) :
    ∃ c : C(ℝ≥0 × (Circle × closedBall (0 : ℂ) 1), W), IsOpenEmbedding c ∧
      (∀ p, c (0, p) = seam j p) ∧
      ∀ p, c p ∈ boundary 4 W ↔ p.1 = 0 ∨ ‖(p.2.2 : ℂ)‖ = 1 := by
  obtain ⟨c, hc, hc0, hcb⟩ :=
    exists_collar_of_isEmbedding (n := 3) hW exists_chart_circle_prod_complex hj hs
  let e : ℝ≥0 × (Circle × closedBall (0 : ℂ) 1) ≃ₜ ℝ≥0 × (Circle × ℂ) :=
    (((Homeomorph.prodComm _ _).trans (Homeomorph.prodAssoc _ _ _)).trans
      ((Homeomorph.refl Circle).prodCongr discFold)).trans
      (((Homeomorph.prodAssoc _ _ _).symm.trans
        ((Homeomorph.prodComm _ _).prodCongr (Homeomorph.refl ℂ))).trans
          (Homeomorph.prodAssoc _ _ _))
  have he : ∀ r u w, e (r, (u, w)) = ((discFold (w, r)).1, (u, (discFold (w, r)).2)) :=
    fun _ _ _ => rfl
  refine ⟨c.comp (e : C(_, _)), hc.comp e.isOpenEmbedding, fun ⟨u, w⟩ => ?_,
    fun ⟨r, u, w⟩ => ?_⟩
  · show c (e (0, (u, w))) = _
    rw [he, discFold_zero, hc0]
    rfl
  · show c (e (r, (u, w))) ∈ _ ↔ _
    rw [he, ← discFold_fst_eq_zero_iff (w, r)]
    refine ⟨hcb _, fun h => ?_⟩
    show c ((discFold (w, r)).1, _) ∈ _
    rw [h, hc0]
    exact hs (mem_range_self _)

/-- `ℝ × (S¹ × D²)` has charts into the closed half-space, and its boundary is `ℝ × (S¹ × ∂D²)`. -/
theorem exists_halfSpaceChart_real_prod (p : ℝ × (Circle × closedBall (0 : ℂ) 1)) :
    (∃ Φ : OpenPartialHomeomorph (ℝ × (Circle × closedBall (0 : ℂ) 1)) (EuclideanHalfSpace 4),
        p ∈ Φ.source) ∧
      (p ∈ boundary 4 (ℝ × (Circle × closedBall (0 : ℂ) 1)) ↔ ‖(p.2.2 : ℂ)‖ = 1) := by
  obtain ⟨s, u, w⟩ := p
  have h3 := exists_halfSpaceChart_prod' (k := 2) (m := 1) (exists_chart_circle u)
    (Manifold3.exists_complexClosedBall_chart w)
  have hR : ∃ φ : OpenPartialHomeomorph ℝ (EuclideanSpace ℝ (Fin 1)), s ∈ φ.source :=
    ⟨(((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).symm).toOpenPartialHomeomorph, mem_univ _⟩
  refine ⟨exists_halfSpaceChart_prod' (k := 3) (m := 1) hR h3, ?_⟩
  refine (mem_boundary_prod_iff' (k := 3) (m := 1) hR h3).trans ?_
  refine (mem_boundary_prod_iff' (k := 2) (m := 1) (exists_chart_circle u)
    (Manifold3.exists_complexClosedBall_chart w)).trans ?_
  rw [boundary_complexClosedBall]
  rfl

variable [CompactSpace W₁] [CompactSpace W₂]
  (hW₁ : IsTopologicalManifold 4 W₁) (hj₁ : IsEmbedding j₁) (hs₁ : range j₁ ⊆ boundary 4 W₁)
  (hW₂ : IsTopologicalManifold 4 W₂) (hj₂ : IsEmbedding j₂) (hs₂ : range j₂ ⊆ boundary 4 W₂)

include hW₁ hj₁ hW₂ hj₂

/-- The glued space is Hausdorff. -/
theorem t2Space_glued : T2Space (Glued j₁ j₂) :=
  have := hW₁.t2Space
  have := hW₂.t2Space
  GluedSpace.t2Space (isClosedEmbedding_seam hj₁) (isClosedEmbedding_seam hj₂)

omit [CompactSpace W₁] [CompactSpace W₂] in
/-- The first piece is a closed subspace. -/
theorem isClosedEmbedding_inlMap : IsClosedEmbedding (inlMap j₁ j₂) :=
  have := hW₁.t2Space
  have := hW₂.t2Space
  GluedSpace.isClosedEmbedding_inl (isClosedEmbedding_seam hj₁) (isClosedEmbedding_seam hj₂)

omit [CompactSpace W₁] [CompactSpace W₂] in
/-- The second piece is a closed subspace. -/
theorem isClosedEmbedding_inrMap : IsClosedEmbedding (inrMap j₁ j₂) :=
  have := hW₁.t2Space
  have := hW₂.t2Space
  GluedSpace.isClosedEmbedding_inr (isClosedEmbedding_seam hj₁) (isClosedEmbedding_seam hj₂)

omit [CompactSpace W₁] [CompactSpace W₂] in
include hs₁ in
/-- The interior of the first piece is open in the glued space. -/
theorem isOpenEmbedding_inlMap_interior :
    IsOpenEmbedding ((boundary 4 W₁)ᶜ.domRestrict (inlMap j₁ j₂)) := by
  have := hW₁.t2Space
  have := hW₂.t2Space
  have ha := isClosedEmbedding_seam hj₁
  have hb := isClosedEmbedding_seam hj₂
  have hsub : (boundary 4 W₁)ᶜ ⊆ (range (seam j₁))ᶜ :=
    compl_subset_compl.2 fun x ⟨p, hp⟩ => hs₁ ⟨_, hp⟩
  have ho : IsOpen (boundary 4 W₁)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hW₁.exists_halfSpace_chart).isOpen_compl
  exact (GluedSpace.isOpenEmbedding_inl_compl ha hb).comp
    (IsOpenEmbedding.inclusion hsub (ho.preimage continuous_subtype_val))

omit [CompactSpace W₁] [CompactSpace W₂] in
include hs₂ in
/-- The interior of the second piece is open in the glued space. -/
theorem isOpenEmbedding_inrMap_interior :
    IsOpenEmbedding ((boundary 4 W₂)ᶜ.domRestrict (inrMap j₁ j₂)) := by
  have := hW₁.t2Space
  have := hW₂.t2Space
  have ha := isClosedEmbedding_seam hj₁
  have hb := isClosedEmbedding_seam hj₂
  have hsub : (boundary 4 W₂)ᶜ ⊆ (range (seam j₂))ᶜ :=
    compl_subset_compl.2 fun x ⟨p, hp⟩ => hs₂ ⟨_, hp⟩
  have ho : IsOpen (boundary 4 W₂)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hW₂.exists_halfSpace_chart).isOpen_compl
  exact (GluedSpace.isOpenEmbedding_inr_compl ha hb).comp
    (IsOpenEmbedding.inclusion hsub (ho.preimage continuous_subtype_val))

include hs₁ hs₂

private theorem isTopologicalManifold_and_boundary :
    IsTopologicalManifold 4 (Glued j₁ j₂) ∧ boundary 4 (Glued j₁ j₂) =
      inlMap j₁ j₂ '' (boundary 4 W₁ \ j₁ '' {u | ‖u.2‖ < 1}) ∪
        inrMap j₁ j₂ '' (boundary 4 W₂ \ j₂ '' {u | ‖u.2‖ < 1}) := by
  have := hW₁.t2Space
  have := hW₂.t2Space
  have ha := isClosedEmbedding_seam hj₁
  have hb := isClosedEmbedding_seam hj₂
  have := t2Space_glued hW₁ hj₁ hW₂ hj₂
  obtain ⟨c₁, hc₁, h₁, hb₁⟩ := exists_seamCollar hW₁ hj₁ hs₁
  obtain ⟨c₂, hc₂, h₂, hb₂⟩ := exists_seamCollar hW₂ hj₂ hs₂
  have eA := GluedSpace.isOpenEmbedding_inl_compl ha hb
  have eB := GluedSpace.isOpenEmbedding_inr_compl ha hb
  have eC := GluedSpace.isOpenEmbedding_bicollar ha.injective hb.injective hc₁ hc₂ h₁ h₂
  have hA := hW₁.of_isOpen ha.isClosed_range.isOpen_compl
  have hB := hW₂.of_isOpen hb.isClosed_range.isOpen_compl
  refine ⟨isTopologicalManifold_of_compactSpace fun x => ?_, ?_⟩
  · rcases GluedSpace.exists_eq_inl_compl_or_bicollar_or_inr_compl (c₂ := c₂) h₁ x with
      ⟨v, rfl⟩ | ⟨p, rfl⟩ | ⟨v, rfl⟩
    · exact hA.exists_halfSpace_chart_apply eA v
    · have : Nonempty (ℝ × (Circle × closedBall (0 : ℂ) 1)) := ⟨p⟩
      obtain ⟨Φ, hΦ⟩ := (exists_halfSpaceChart_real_prod p).1
      refine ⟨(eC.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨by simp, ?_⟩
      rw [mem_preimage, eC.toOpenPartialHomeomorph_left_inv]
      exact hΦ
    · exact hB.exists_halfSpace_chart_apply eB v
  ext x
  rcases GluedSpace.exists_eq_inl_compl_or_bicollar_or_inr_compl (c₂ := c₂) h₁ x with
    ⟨v, rfl⟩ | ⟨⟨s, y⟩, rfl⟩ | ⟨v, rfl⟩
  · refine (mem_boundary_iff_of_isOpenEmbedding eA v).trans ?_
    rw [boundary_subtype_of_isOpen ha.isClosed_range.isOpen_compl]
    constructor
    · refine fun hv => Or.inl ⟨v, ⟨hv, ?_⟩, rfl⟩
      rintro ⟨u, hu, huv⟩
      exact v.2 ((range_seam j₁).superset ⟨u, le_of_lt (show ‖u.2‖ < 1 from hu), huv⟩)
    · rintro (⟨z, hz, hzv⟩ | ⟨z, hz, hzv⟩)
      · rw [mem_preimage, ← GluedSpace.inl_injective ha.injective hb.injective hzv]
        exact hz.1
      · obtain ⟨y, hy, -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 hzv.symm
        exact absurd ⟨y, hy.symm⟩ v.2
  · refine (mem_boundary_iff_of_isOpenEmbedding eC (s, y)).trans ?_
    rw [(exists_halfSpaceChart_real_prod (s, y)).2]
    constructor
    · intro hy
      by_cases hs0 : s ≤ 0
      · rw [GluedSpace.bicollar_of_nonpos hs0]
        refine Or.inl ⟨_, ⟨(hb₁ _).2 (Or.inr hy), ?_⟩, rfl⟩
        rintro ⟨u, hu, huc⟩
        have hu' : ‖u.2‖ ≤ 1 := le_of_lt hu
        have hc : c₁ (0, (u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu'⟩)) = c₁ ((-s).toNNReal, y) :=
          (h₁ _).trans huc
        have hyu := congrArg (fun q => ‖(q.2.2 : ℂ)‖) (hc₁.injective hc)
        exact (show ‖u.2‖ < 1 from hu).ne (hyu.trans hy)
      · rw [GluedSpace.bicollar_of_nonneg h₁ h₂ (not_le.1 hs0).le]
        refine Or.inr ⟨_, ⟨(hb₂ _).2 (Or.inr hy), ?_⟩, rfl⟩
        rintro ⟨u, hu, huc⟩
        have hu' : ‖u.2‖ ≤ 1 := le_of_lt hu
        have hc : c₂ (0, (u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu'⟩)) = c₂ (s.toNNReal, y) :=
          (h₂ _).trans huc
        have hyu := congrArg (fun q => ‖(q.2.2 : ℂ)‖) (hc₂.injective hc)
        exact (show ‖u.2‖ < 1 from hu).ne (hyu.trans hy)
    · rintro (⟨z, hz, hzv⟩ | ⟨z, hz, hzv⟩)
      · obtain ⟨hs0, rfl⟩ :=
          (GluedSpace.inl_eq_bicollar_iff ha.injective hb.injective hc₂.injective h₂).1 hzv
        refine ((hb₁ _).1 hz.1).elim (fun h0 => ?_) id
        rw [show ((-s).toNNReal, y) = (0, y) from Prod.ext h0 rfl, h₁] at hz
        exact (seam_mem_boundary_diff_iff hj₁.injective hs₁ y).1 hz
      · obtain ⟨hs0, rfl⟩ :=
          (GluedSpace.inr_eq_bicollar_iff ha.injective hb.injective hc₁.injective h₁ h₂).1 hzv
        refine ((hb₂ _).1 hz.1).elim (fun h0 => ?_) id
        rw [show (s.toNNReal, y) = (0, y) from Prod.ext h0 rfl, h₂] at hz
        exact (seam_mem_boundary_diff_iff hj₂.injective hs₂ y).1 hz
  · refine (mem_boundary_iff_of_isOpenEmbedding eB v).trans ?_
    rw [boundary_subtype_of_isOpen hb.isClosed_range.isOpen_compl]
    constructor
    · refine fun hv => Or.inr ⟨v, ⟨hv, ?_⟩, rfl⟩
      rintro ⟨u, hu, huv⟩
      exact v.2 ((range_seam j₂).superset ⟨u, le_of_lt (show ‖u.2‖ < 1 from hu), huv⟩)
    · rintro (⟨z, hz, hzv⟩ | ⟨z, hz, hzv⟩)
      · obtain ⟨y, -, hy⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 hzv
        exact absurd ⟨y, hy.symm⟩ v.2
      · rw [mem_preimage, ← GluedSpace.inr_injective ha.injective hb.injective hzv]
        exact hz.1

/-- Gluing along solid tori in the boundaries gives a manifold. -/
theorem isTopologicalManifold_glued : IsTopologicalManifold 4 (Glued j₁ j₂) :=
  (isTopologicalManifold_and_boundary hW₁ hj₁ hs₁ hW₂ hj₂ hs₂).1

/-- The boundary of the glued manifold consists of the boundaries of the two pieces without the
open solid tori. -/
theorem boundary_glued : boundary 4 (Glued j₁ j₂) =
    inlMap j₁ j₂ '' (boundary 4 W₁ \ j₁ '' {u | ‖u.2‖ < 1}) ∪
      inrMap j₁ j₂ '' (boundary 4 W₂ \ j₂ '' {u | ‖u.2‖ < 1}) :=
  (isTopologicalManifold_and_boundary hW₁ hj₁ hs₁ hW₂ hj₂ hs₂).2

omit [CompactSpace W₁] [CompactSpace W₂] hW₁ hj₁ hs₁ hW₂ hj₂ hs₂ in
/-- Two connected spaces glued along solid tori form a connected space. -/
theorem connectedSpace_glued [ConnectedSpace W₁] [ConnectedSpace W₂] :
    ConnectedSpace (Glued j₁ j₂) := by
  have hu : range (inlMap j₁ j₂) ∪ range (inrMap j₁ j₂) = univ :=
    eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).imp
      (fun ⟨p, hp⟩ => ⟨p, hp.symm⟩) fun ⟨q, hq⟩ => ⟨q, hq.symm⟩
  rw [connectedSpace_iff_univ, ← hu]
  let p : Circle × closedBall (0 : ℂ) 1 := (1, ⟨0, mem_closedBall_self zero_le_one⟩)
  exact IsConnected.union ⟨_, mem_range_self (seam j₁ p), seam j₂ p, (GluedSpace.inl_seam p).symm⟩
    (isConnected_range (inlMap j₁ j₂).continuous) (isConnected_range (inrMap j₁ j₂).continuous)

end TopManifold.SolidTorusGluing
