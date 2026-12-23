import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Polygons
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.SmoothQuad
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.DiagonalNotIsotopic
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipSquare
import Canon.Other.Proofs.Lemmas.Topology.Plane.PlanePair

/-!
# The flip in a smooth quadrilateral

In a smooth chart of the quadrilateral of two adjacent faces the vertical diameter is the other
diagonal. It is an ideal arc, and with the right and the left half disc as new faces it gives the
diagonal exchange of the common edge.

## Main results

* `Canon.IdealTriangulation.IsSmoothQuad.exists_isFlip`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A set of points of the disc described in coordinates is carried onto its description. -/
lemma bijOn_planePair {s : Set SmoothDisc} {t : Set (ℝ × ℝ)}
    (h : ∀ z : SmoothDisc, z ∈ s ↔ planePair z.val ∈ t) (ht : t ⊆ seamClosedDisc) :
    BijOn (fun z : SmoothDisc => planePair z.val) s t := by
  refine ⟨fun z hz => (h z).1 hz, fun z _ w _ e => ?_, fun p hp => ?_⟩
  · simp only [planePair_apply, Prod.mk.injEq] at e
    exact SmoothDisc.val_injective (plane_ext e.1 e.2)
  · have hn : ‖planePoint p.1 p.2‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
      simpa [seamClosedDisc] using ht hp
    have e : planePair (SmoothDisc.clamp (planePoint p.1 p.2)).val = p := by
      rw [SmoothDisc.val_clamp hn]; simp
    exact ⟨_, (h _).2 (by rwa [e]), e⟩

/-- A quarter arc lies in the closed disc. -/
lemma quarterArc_subset (a b : ℝ) : quarterArc a b ⊆ seamClosedDisc := fun _ hp => hp.2.2.le

/-- The open vertical diameter of the disc. -/
def seamDiameter : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ p.2 ∈ Ioo (-1 : ℝ) 1}

/-- The open vertical diameter lies in the open disc. -/
lemma seamDiameter_subset : seamDiameter ⊆ seamDisc := fun p ⟨h₀, h₁, h₂⟩ => by
  show p.1 ^ 2 + p.2 ^ 2 < 1
  rw [h₀]
  nlinarith

/-- The open disc lies in the closed one. -/
lemma seamDisc_subset_closed : seamDisc ⊆ seamClosedDisc := fun p hp =>
  le_of_lt (show p.1 ^ 2 + p.2 ^ 2 < 1 from hp)

/-- The open right half disc, and the left one for `a = -1`. -/
def seamHalf (a : ℝ) : Set (ℝ × ℝ) := seamDisc ∩ {p | 0 < a * p.1}

open SmoothDisc in
/-- The three sides of the two half discs. -/
lemma bijOn_planePair_graphSet :
    BijOn (fun z : SmoothDisc => planePair z.val) (graphSet 1 (-1) 2 0) seamDiameter ∧
    BijOn (fun z : SmoothDisc => planePair z.val) (graphSet 1 1 (-1) 1) (quarterArc 1 (-1)) ∧
    BijOn (fun z : SmoothDisc => planePair z.val) (graphSet 1 0 (-1) 1) (quarterArc 1 1) ∧
    BijOn (fun z : SmoothDisc => planePair z.val) (graphSet 3 (-1) 2 0) seamDiameter ∧
    BijOn (fun z : SmoothDisc => planePair z.val) (graphSet 3 1 (-1) 1) (quarterArc (-1) 1) ∧
    BijOn (fun z : SmoothDisc => planePair z.val) (graphSet 3 0 (-1) 1)
      (quarterArc (-1) (-1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine bijOn_planePair (fun z => ?_)
      (by
        first
        | exact quarterArc_subset _ _
        | exact seamDiameter_subset.trans seamDisc_subset_closed) <;>
    simp only [graphSet_diameter, graphSet_right, graphSet_left, mem_ofPred_eq, quarterArc,
      seamDiameter, planePair_apply, coord_one_x, coord_one_y, coord_three_x, coord_three_y,
      mem_Ioo] <;>
    constructor <;> rintro ⟨h₀, h₁, h₂⟩ <;> (refine ⟨?_, ?_, ?_⟩ <;> linarith)

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {f₁ f₂ : Fin T.numFaces} {k₁ k₂ : Fin 3}
  {Φ : ℝ × ℝ → S.carrier}

namespace IsSmoothQuad

/-- Composed with a positive change of coordinates the chart still has positive frames. -/
lemma isPositiveFrame_comp (hQ : T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) {p : ℝ × ℝ} (hp : p ∈ seamDisc)
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)
    (hL : 0 < (L (EuclideanSpace.single 0 1)).1 * (L (EuclideanSpace.single 1 1)).2 -
      (L (EuclideanSpace.single 0 1)).2 * (L (EuclideanSpace.single 1 1)).1) :
    MarkedSurface.IsPositiveFrame (Φ p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p (L (EuclideanSpace.single 0 1)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p (L (EuclideanSpace.single 1 1))) := by
  obtain ⟨g, hg, hgo, hpos⟩ := hQ.isPositiveFrame p hp
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p
  refine ⟨g, hg, hgo, ?_⟩
  change 0 < g fun j => ![D (1, 0), D (0, 1)] (Fin.cast finrank_euclideanSpace_fin j) at hpos
  show 0 < g fun j => ![D (L (EuclideanSpace.single 0 1)), D (L (EuclideanSpace.single 1 1))]
    (Fin.cast finrank_euclideanSpace_fin j)
  rw [apply_planeFrame] at hpos ⊢
  have e : ∀ x : ℝ × ℝ, D x = x.1 • D (1, 0) + x.2 • D (0, 1) := fun x => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [e (L (EuclideanSpace.single 0 1)), e (L (EuclideanSpace.single 1 1))]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_pos hpos hL]

/-- The chart is an immersion along the vertical diameter. -/
lemma mfderiv_vertical_ne_zero (hQ : T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) {p : ℝ × ℝ}
    (hp : p ∈ seamDisc) {r : ℝ} (hr : r ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p (0, r) ≠ 0 := by
  intro h₀
  obtain ⟨g, hg, hgo, hpos⟩ := hQ.isPositiveFrame p hp
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p
  change 0 < g fun j => ![D (1, 0), D (0, 1)] (Fin.cast finrank_euclideanSpace_fin j) at hpos
  rw [apply_planeFrame] at hpos
  have h₁ : D (0, 1) = 0 := by
    refine (smul_eq_zero.1 (show r • D (0, 1) = 0 from ?_)).resolve_left hr
    rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact h₀
  simp [h₁] at hpos

/-- The quadrilateral of a chart. -/
lemma mem_quad (hQ : T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) {p : ℝ × ℝ} (hp : p ∈ seamDisc) :
    Φ p ∈ T.openFace f₁ ∪ T.openFace f₂ ∪ (T.edge (T.side f₁ k₁)).inner :=
  hQ.image_disc ▸ mem_image_of_mem Φ hp

/-- The quadrilateral has no marked point. -/
lemma notMem_marked (hQ : T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) {p : ℝ × ℝ} (hp : p ∈ seamDisc) :
    Φ p ∉ S.marked := by
  rcases hQ.mem_quad hp with (⟨z, hz, e⟩ | ⟨z, hz, e⟩) | ⟨t, ht, e⟩ <;> rw [← e]
  exacts [T.notMem_marked _ z hz, T.notMem_marked _ z hz, (T.edge _).notMem_marked t ht]

variable (hQ : T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) (hne : f₁ ≠ f₂)
  (h : T.side f₁ k₁ = T.side f₂ k₂)

include hQ hne h in
/-- The quadrilateral lies in the interior of the surface. -/
lemma mem_interior {p : ℝ × ℝ} (hp : p ∈ seamDisc) :
    Φ p ∈ S.interior := by
  rcases hQ.mem_quad hp with (hx | hx) | hx
  exacts [T.isInteriorPoint_of_mem_openFace hx, T.isInteriorPoint_of_mem_openFace hx,
    isInterior_of_sides (T := T) (a := T.side f₁ k₁) (fun e => hne (congrArg Prod.fst e)) rfl
      h.symm hx]

/-- The other diagonal of the quadrilateral, from south to north. -/
def diagonal : IdealArc S where
  toFun t := Φ (0, 2 * t - 1)
  continuousOn := hQ.continuousOn.comp (by fun_prop) fun t ht => by
    show (0 : ℝ) ^ 2 + (2 * t - 1) ^ 2 ≤ 1
    nlinarith [ht.1, ht.2]
  zero_mem := by
    rw [show ((0 : ℝ), 2 * (0 : ℝ) - 1) = (0, -1) by norm_num, hQ.south]
    exact T.face_vertex_mem_marked f₂ _
  one_mem := by
    rw [show ((0 : ℝ), 2 * (1 : ℝ) - 1) = (0, 1) by norm_num, hQ.north]
    exact T.face_vertex_mem_marked f₁ _
  injOn t ht s hs e := by
    have := congrArg Prod.snd (hQ.injOn
      (seamDiameter_subset ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩)
      (seamDiameter_subset ⟨rfl, by linarith [hs.1], by linarith [hs.2]⟩) e)
    simpa using this
  notMem_marked t ht := hQ.notMem_marked
    (seamDiameter_subset ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩)
  contMDiffOn := hQ.contMDiffOn.comp
    (ContDiff.contMDiff (by fun_prop)).contMDiffOn
    fun t ht => seamDiameter_subset ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩
  immersion t ht := by
    have hp : ((0 : ℝ), 2 * t - 1) ∈ seamDisc :=
      seamDiameter_subset ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩
    have hd : HasFDerivAt (fun t : ℝ => ((0 : ℝ), 2 * t - 1))
        ((0 : ℝ →L[ℝ] ℝ).prod ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) t :=
      (hasFDerivAt_const (0 : ℝ) t).prodMk (((hasFDerivAt_id t).const_mul 2).sub_const 1)
    have hΦ := (hQ.contMDiffOn.contMDiffAt (isOpen_seamDisc.mem_nhds hp)).mdifferentiableAt
      (by simp)
    show mfderiv 𝓘(ℝ) (𝓡∂ 2) (Φ ∘ fun t : ℝ => ((0 : ℝ), 2 * t - 1)) t (1 : ℝ) ≠ 0
    rw [(hΦ.hasMFDerivAt.comp t hd.hasMFDerivAt).mfderiv]
    have e : ((0 : ℝ →L[ℝ] ℝ).prod ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) = (0, 2) := by
      simp
    exact fun h₀ => hQ.mfderiv_vertical_ne_zero hp two_ne_zero (e ▸ h₀)
  interior_or_boundary := .inl fun t ht => hQ.mem_interior hne h
    (seamDiameter_subset ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩)

/-- The open diagonal is the image of the vertical diameter. -/
lemma inner_diagonal : (hQ.diagonal hne h).inner = Φ '' seamDiameter := by
  have e : seamDiameter = (fun t : ℝ => ((0 : ℝ), 2 * t - 1)) '' Ioo 0 1 := by
    ext p
    constructor
    · rintro ⟨h₀, h₁, h₂⟩
      exact ⟨(p.2 + 1) / 2, ⟨by linarith, by linarith⟩,
        Prod.ext h₀.symm (show 2 * ((p.2 + 1) / 2) - 1 = p.2 by ring)⟩
    · rintro ⟨t, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨rfl, by linarith, by linarith⟩
  rw [e, image_image]
  rfl

include hQ in
/-- The map of a turned standard triangle onto a half disc, followed by the chart. -/
lemma faceMap_spec {k : Fin 4} {a : ℝ}
    (hka : ∀ z : SmoothDisc, SmoothDisc.coord k z 1 = a * z.val 0) :
    let g := fun v => Φ (planePair (SmoothDisc.facePath k 1 0 v))
    ContinuousOn g stdTriangle ∧ InjOn g stdTriangleInterior ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ g stdTriangleInterior ∧
      (∀ v ∈ stdTriangleInterior, MarkedSurface.IsPositiveFrame (g v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g v (EuclideanSpace.single 0 (1 : ℝ)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g v (EuclideanSpace.single 1 (1 : ℝ)))) ∧
      g '' stdTriangleInterior = Φ '' seamHalf a ∧
      ∀ n {t : Set (ℝ × ℝ)} {u : Set S.carrier}, BijOn (fun z : SmoothDisc => planePair z.val)
        (SmoothDisc.graphSet k (SmoothDisc.sideStart n) (SmoothDisc.sideStep n)
          (SmoothDisc.sideLevel 1 0 n)) t → BijOn Φ t u → BijOn g (stdTriangleSide n) u := by
  intro g
  have hn : ∀ v ∈ stdTriangle, ‖SmoothDisc.facePath k 1 0 v‖ ≤ 1 := fun v hv =>
    SmoothDisc.norm_facePath_le one_pos (by norm_num) (by norm_num) hv
  have hg : ∀ v ∈ stdTriangle,
      g v = Φ (planePair (SmoothDisc.clamp (SmoothDisc.facePath k 1 0 v)).val) := fun v hv => by
    rw [SmoothDisc.val_clamp (hn v hv)]
  have hbij : BijOn (fun z : SmoothDisc => planePair z.val) (SmoothDisc.faceSet k 1 0)
      (seamHalf a) := by
    refine bijOn_planePair (fun z => ?_) fun p hp => seamDisc_subset_closed hp.1
    rw [SmoothDisc.mem_faceSet_upper, hka]
    rfl
  have hP : ∀ v ∈ stdTriangleInterior, planePair (SmoothDisc.facePath k 1 0 v) ∈ seamHalf a :=
    fun v hv => by
    have := hbij.mapsTo ((SmoothDisc.facePath_image_interior (k := k) one_pos (by norm_num)
      (by norm_num)).subset (mem_image_of_mem _ hv))
    rwa [SmoothDisc.val_clamp (hn v (SmoothDisc.stdTriangleInterior_subset hv))] at this
  have hF : ∀ v ∈ stdTriangleInterior, ContDiffAt ℝ ∞ (SmoothDisc.facePath k 1 0) v := fun v hv =>
    (SmoothDisc.turn k).contDiff.contDiffAt.comp v (SmoothDisc.contDiffAt_faceCore hv)
  have hΦ : ∀ v ∈ stdTriangleInterior, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ
      (planePair (SmoothDisc.facePath k 1 0 v)) := fun v hv =>
    hQ.contMDiffOn.contMDiffAt (isOpen_seamDisc.mem_nhds (hP v hv).1)
  refine ⟨?_, ?_, fun v hv => ?_, fun v hv => ?_, ?_, fun n t u ht hu => ?_⟩
  · refine hQ.continuousOn.comp (planePair.continuous.comp_continuousOn
      ((SmoothDisc.turn k).continuous.comp_continuousOn (SmoothDisc.continuousOn_faceCore 1 0)))
      fun v hv => ?_
    show (SmoothDisc.facePath k 1 0 v) 0 ^ 2 + (SmoothDisc.facePath k 1 0 v) 1 ^ 2 ≤ 1
    rw [← norm_sq_plane]
    nlinarith [hn v hv, norm_nonneg (SmoothDisc.facePath k 1 0 v)]
  · intro v hv w hw e
    have := hQ.injOn (hP v hv).1 (hP w hw).1 e
    simp only [planePair_apply, Prod.mk.injEq] at this
    refine SmoothDisc.injOn_facePath (k := k) (α := 1) (β := 0) one_pos (by norm_num) (by norm_num)
        hv hw ?_
    exact congrArg SmoothDisc.clamp (plane_ext this.1 this.2)
  · exact ((hΦ v hv).comp v ((planePair.contDiff.contDiffAt.comp v (hF v hv)).contMDiffAt)
      ).contMDiffWithinAt
  · have hd : HasFDerivAt (fun v => planePair (SmoothDisc.facePath k 1 0 v))
        (planePair.comp (fderiv ℝ (SmoothDisc.facePath k 1 0) v)) v :=
      planePair.hasFDerivAt.comp v ((hF v hv).differentiableAt (by simp)).hasFDerivAt
    show MarkedSurface.IsPositiveFrame _
      (mfderiv _ _ (Φ ∘ fun v => planePair (SmoothDisc.facePath k 1 0 v)) v _)
      (mfderiv _ _ (Φ ∘ fun v => planePair (SmoothDisc.facePath k 1 0 v)) v _)
    rw [(((hΦ v hv).mdifferentiableAt (by simp)).hasMFDerivAt.comp v hd.hasMFDerivAt).mfderiv]
    refine hQ.isPositiveFrame_comp (hP v hv).1 _ ?_
    have hpos := SmoothDisc.facePath_positive (k := k) (β := (0 : ℝ)) one_pos hv
    rw [show planePoint 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from
        plane_ext (by simp) (by simp),
      show planePoint 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from
        plane_ext (by simp) (by simp)] at hpos
    simpa [SmoothDisc.cross] using hpos
  · rw [← hbij.image_eq, ← SmoothDisc.facePath_image_interior (k := k) one_pos (by norm_num)
      (by norm_num), image_image, image_image]
    exact image_congr fun v hv => hg v (SmoothDisc.stdTriangleInterior_subset hv)
  · refine ((hu.comp ht).comp (SmoothDisc.bijOn_facePath_side (k := k) one_pos (by norm_num)
      (by norm_num) n)).congr fun v hv => ?_
    obtain ⟨θ, hθ, rfl⟩ := (SmoothDisc.stdTriangleSide_eq n).subset hv
    exact (hg _ (SmoothDisc.sidePoint_mem n hθ)).symm

end IsSmoothQuad

/-- The old slot of each side of the two new faces. -/
def quadSlot (f₁ : Fin T.numFaces) (k₁ : Fin 3) (f₂ : Fin T.numFaces) (k₂ : Fin 3)
    (p : Fin T.numFaces × Fin 3) : Fin T.numFaces × Fin 3 :=
  if p.1 = f₁ then ![(f₁, k₁), (f₂, k₂ + 2), (f₁, k₁ + 1)] p.2
  else if p.1 = f₂ then ![(f₂, k₂), (f₁, k₁ + 2), (f₂, k₂ + 1)] p.2 else p

/-- The slots of the new sides are all the slots. -/
lemma quadSlot_bijective (hne : f₁ ≠ f₂) :
    Function.Bijective (T.quadSlot f₁ k₁ f₂ k₂) := by
  refine Finite.surjective_iff_bijective.1 fun ⟨f, n⟩ => ?_
  have three : ∀ k m : Fin 3, m = k ∨ m = k + 1 ∨ m = k + 2 := by decide
  by_cases e₁ : f = f₁
  · subst e₁
    rcases three k₁ n with rfl | rfl | rfl
    exacts [⟨(f, 0), by simp [quadSlot]⟩, ⟨(f, 2), by simp [quadSlot]⟩,
      ⟨(f₂, 1), by simp [quadSlot, hne.symm]⟩]
  by_cases e₂ : f = f₂
  · subst e₂
    rcases three k₂ n with rfl | rfl | rfl
    exacts [⟨(f, 0), by simp [quadSlot, e₁]⟩, ⟨(f, 2), by simp [quadSlot, e₁]⟩,
      ⟨(f₁, 1), by simp [quadSlot]⟩]
  exact ⟨(f, n), by simp [quadSlot, e₁, e₂]⟩

namespace IsSmoothQuad

/-- **The flip in a smooth quadrilateral**: the other diagonal and the two half discs; the other
edges are kept as they are. -/
theorem exists_isFlip (hQ : T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) (hne : f₁ ≠ f₂)
    (h : T.side f₁ k₁ = T.side f₂ k₂) :
    ∃ (T' : IdealTriangulation S) (hn : T.numEdges = T'.numEdges),
      IsFlip T T' (T.side f₁ k₁) ∧
      T'.edge (Fin.cast hn (T.side f₁ k₁)) = hQ.diagonal hne h ∧
      ∀ j, j ≠ T.side f₁ k₁ → T'.edge (Fin.cast hn j) = T.edge j := by
  classical
  set i := T.side f₁ k₁ with hi
  set d := hQ.diagonal hne h
  have hd : d.inner = Φ '' seamDiameter := hQ.inner_diagonal hne h
  have hdi : d.IsInterior := by
    rintro _ ⟨t, ht, rfl⟩
    exact hQ.mem_interior hne h
      (seamDiameter_subset ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩)
  have sd : ∀ {f n}, T.side f n = i → (f, n) = (f₁, k₁) ∨ (f, n) = (f₂, k₂) := fun {f n} e => by
    rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f₁, k₁))
      (b := (f₂, k₂)) (c := (f, n)) (show T.side f₁ k₁ = i from rfl) h.symm e with e' | e' | e'
    exacts [absurd (congrArg Prod.fst e') hne, .inl e'.symm, .inr e'.symm]
  -- the outer sides are other edges
  have ne₁ : ∀ m, m ≠ 0 → T.side f₁ (k₁ + m) ≠ i := fun m hm e => by
    rcases sd e with e' | e'
    exacts [hm (by simpa using congrArg Prod.snd e'), hne (congrArg Prod.fst e')]
  have ne₂ : ∀ m, m ≠ 0 → T.side f₂ (k₂ + m) ≠ i := fun m hm e => by
    rcases sd e with e' | e'
    exacts [hne.symm (congrArg Prod.fst e'), hm (by simpa using congrArg Prod.snd e')]
  let edge' : Fin T.numEdges → IdealArc S := Function.update T.edge i d
  have eeq : edge' i = d := Function.update_self ..
  have ene : ∀ {j}, j ≠ i → edge' j = T.edge j := fun hj => Function.update_of_ne hj ..
  let side' : Fin T.numFaces → Fin 3 → Fin T.numEdges := fun f n =>
    T.side (T.quadSlot f₁ k₁ f₂ k₂ (f, n)).1 (T.quadSlot f₁ k₁ f₂ k₂ (f, n)).2
  have sl₁ : ∀ n, side' f₁ n = ![i, T.side f₂ (k₂ + 2), T.side f₁ (k₁ + 1)] n := fun n => by
    fin_cases n <;> simp [side', quadSlot, hi]
  have sl₂ : ∀ n, side' f₂ n = ![i, T.side f₁ (k₁ + 2), T.side f₂ (k₂ + 1)] n := fun n => by
    fin_cases n <;> simp [side', quadSlot, hne.symm, h]
  obtain ⟨c₁, i₁, s₁, p₁, im₁, b₁⟩ := hQ.faceMap_spec (k := 1) (a := 1) fun z => by simp
  obtain ⟨c₂, i₂, s₂, p₂, im₂, b₂⟩ := hQ.faceMap_spec (k := 3) (a := -1) fun z => by simp
  let face' : Fin T.numFaces → EuclideanSpace ℝ (Fin 2) → S.carrier := fun f =>
    if f = f₁ then fun v => Φ (planePair (SmoothDisc.facePath 1 1 0 v))
    else if f = f₂ then fun v => Φ (planePair (SmoothDisc.facePath 3 1 0 v)) else T.face f
  have fc₁ : face' f₁ = fun v => Φ (planePair (SmoothDisc.facePath 1 1 0 v)) := if_pos rfl
  have fc₂ : face' f₂ = fun v => Φ (planePair (SmoothDisc.facePath 3 1 0 v)) :=
    (if_neg hne.symm).trans (if_pos rfl)
  have fc₃ : ∀ {f}, f ≠ f₁ → f ≠ f₂ → face' f = T.face f := fun e₁ e₂ =>
    (if_neg e₁).trans (if_neg e₂)
  -- the parts of the quadrilateral
  have J₁ : face' f₁ '' stdTriangleInterior = Φ '' seamHalf 1 := by rw [fc₁]; exact im₁
  have J₂ : face' f₂ '' stdTriangleInterior = Φ '' seamHalf (-1) := by rw [fc₂]; exact im₂
  have hdisj : ∀ {s t : Set (ℝ × ℝ)}, s ⊆ seamDisc → t ⊆ seamDisc → Disjoint s t →
      Disjoint (Φ '' s) (Φ '' t) := fun hs ht hst => disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    exact hst.notMem_of_mem_left hp (hQ.injOn (ht hq) (hs hp) e ▸ hq)
  have hnew : ∀ f, f = f₁ ∨ f = f₂ →
      face' f '' stdTriangleInterior ⊆ Φ '' seamDisc ∧
        Disjoint (face' f '' stdTriangleInterior) d.inner := by
    rintro f (rfl | rfl)
    on_goal 1 => rw [J₁, hd]
    on_goal 2 => rw [J₂, hd]
    all_goals
      refine ⟨image_mono fun p hp => hp.1,
        hdisj (fun p hp => hp.1) seamDiameter_subset ?_⟩
      exact disjoint_left.2 fun p hp hp' => by simp [seamHalf, hp'.1] at hp
  have h12 : Disjoint (face' f₁ '' stdTriangleInterior) (face' f₂ '' stdTriangleInterior) := by
    rw [J₁, J₂]
    refine hdisj (fun p hp => hp.1) (fun p hp => hp.1) ?_
    exact disjoint_left.2 fun p hp hp' => by
      linarith [show 0 < 1 * p.1 from hp.2, show 0 < -1 * p.1 from hp'.2]
  have hface : ∀ {f}, f ≠ f₁ → f ≠ f₂ → Disjoint (Φ '' seamDisc) (T.openFace f) :=
    fun {f} e₁ e₂ => by
    rw [hQ.image_disc]
    exact disjoint_union_left.2 ⟨disjoint_union_left.2
      ⟨T.face_disjoint (Ne.symm e₁), T.face_disjoint (Ne.symm e₂)⟩, T.edge_face_disjoint i f⟩
  have hedge : ∀ {j}, j ≠ i → Disjoint (Φ '' seamDisc) (T.edge j).inner := fun {j} hj => by
    rw [hQ.image_disc]
    exact disjoint_union_left.2 ⟨disjoint_union_left.2
      ⟨(T.edge_face_disjoint j f₁).symm, (T.edge_face_disjoint j f₂).symm⟩,
      T.edge_disjoint (Ne.symm hj)⟩
  have hdsub : d.inner ⊆ Φ '' seamDisc := hd ▸ image_mono seamDiameter_subset
  have ncard : ∀ j, {p : Fin T.numFaces × Fin 3 | side' p.1 p.2 = j}.ncard =
      {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = j}.ncard := fun j =>
    Set.ncard_preimage_of_injective_subset_range (quadSlot_bijective hne).1
      (s := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = j})
      fun p _ => (quadSlot_bijective hne).2 p
  let T' : IdealTriangulation S :=
  { numEdges := T.numEdges
    numFaces := T.numFaces
    edge := edge'
    side := side'
    face := face'
    face_continuousOn := fun f => by
      by_cases e₁ : f = f₁
      · rw [e₁, fc₁]; exact c₁
      by_cases e₂ : f = f₂
      · rw [e₂, fc₂]; exact c₂
      rw [fc₃ e₁ e₂]; exact T.face_continuousOn f
    face_injOn := fun f => by
      by_cases e₁ : f = f₁
      · rw [e₁, fc₁]; exact i₁
      by_cases e₂ : f = f₂
      · rw [e₂, fc₂]; exact i₂
      rw [fc₃ e₁ e₂]; exact T.face_injOn f
    face_contMDiffOn := fun f => by
      by_cases e₁ : f = f₁
      · rw [e₁, fc₁]; exact s₁
      by_cases e₂ : f = f₂
      · rw [e₂, fc₂]; exact s₂
      rw [fc₃ e₁ e₂]; exact T.face_contMDiffOn f
    face_positive := fun f => by
      by_cases e₁ : f = f₁
      · rw [e₁, fc₁]; exact p₁
      by_cases e₂ : f = f₂
      · rw [e₂, fc₂]; exact p₂
      rw [fc₃ e₁ e₂]; exact T.face_positive f
    face_side := fun f n => by
      obtain ⟨bd, br, bl, bd', br', bl'⟩ := bijOn_planePair_graphSet
      have hdb : BijOn Φ seamDiameter d.inner :=
        hd ▸ (hQ.injOn.mono seamDiameter_subset).bijOn_image
      by_cases e₁ : f = f₁
      · rw [e₁, fc₁, sl₁]
        fin_cases n
        · refine eeq.symm ▸ b₁ 0 ?_ hdb
          simpa [SmoothDisc.sideStart, SmoothDisc.sideStep, SmoothDisc.sideLevel] using bd
        · refine (ene (ne₂ 2 (by decide))).symm ▸ b₁ 1 ?_ hQ.southEast
          simpa [SmoothDisc.sideStart, SmoothDisc.sideStep, SmoothDisc.sideLevel] using br
        · refine (ene (ne₁ 1 (by decide))).symm ▸ b₁ 2 ?_ hQ.northEast
          simpa [SmoothDisc.sideStart, SmoothDisc.sideStep, SmoothDisc.sideLevel] using bl
      by_cases e₂ : f = f₂
      · rw [e₂, fc₂, sl₂]
        fin_cases n
        · refine eeq.symm ▸ b₂ 0 ?_ hdb
          simpa [SmoothDisc.sideStart, SmoothDisc.sideStep, SmoothDisc.sideLevel] using bd'
        · refine (ene (ne₁ 2 (by decide))).symm ▸ b₂ 1 ?_ hQ.northWest
          simpa [SmoothDisc.sideStart, SmoothDisc.sideStep, SmoothDisc.sideLevel] using br'
        · refine (ene (ne₂ 1 (by decide))).symm ▸ b₂ 2 ?_ hQ.southWest
          simpa [SmoothDisc.sideStart, SmoothDisc.sideStep, SmoothDisc.sideLevel] using bl'
      have e : side' f n = T.side f n := by simp [side', quadSlot, e₁, e₂]
      rw [fc₃ e₁ e₂, e, ene fun e => (sd e).elim (fun e' => e₁ (congrArg Prod.fst e'))
        fun e' => e₂ (congrArg Prod.fst e')]
      exact T.face_side f n
    notMem_marked := fun f v hv => by
      by_cases hf : f = f₁ ∨ f = f₂
      · obtain ⟨p, hp, e⟩ := (hnew f hf).1 (mem_image_of_mem _ hv)
        exact e ▸ hQ.notMem_marked hp
      · simp only [not_or] at hf
        rw [fc₃ hf.1 hf.2]
        exact T.notMem_marked f v hv
    edge_disjoint := fun j j' hjj => by
      show Disjoint (edge' j).inner (edge' j').inner
      rcases eq_or_ne j i with rfl | hj
      · rw [eeq, ene hjj.symm]
        exact (hedge hjj.symm).mono_left hdsub
      rcases eq_or_ne j' i with rfl | hj'
      · rw [eeq, ene hj]
        exact ((hedge hj).mono_left hdsub).symm
      rw [ene hj, ene hj']
      exact T.edge_disjoint hjj
    face_disjoint := fun f g hfg => by
      show Disjoint (face' f '' stdTriangleInterior) (face' g '' stdTriangleInterior)
      by_cases hf : f = f₁ ∨ f = f₂
      · by_cases hg : g = f₁ ∨ g = f₂
        · rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
          exacts [absurd rfl hfg, h12, h12.symm, absurd rfl hfg]
        · simp only [not_or] at hg
          rw [fc₃ hg.1 hg.2]
          exact (hface hg.1 hg.2).mono_left (hnew f hf).1
      · simp only [not_or] at hf
        rw [fc₃ hf.1 hf.2]
        by_cases hg : g = f₁ ∨ g = f₂
        · exact ((hface hf.1 hf.2).mono_left (hnew g hg).1).symm
        · simp only [not_or] at hg
          rw [fc₃ hg.1 hg.2]
          exact T.face_disjoint hfg
    edge_face_disjoint := fun j f => by
      by_cases hf : f = f₁ ∨ f = f₂
      · rcases eq_or_ne j i with rfl | hj
        · rw [eeq]; exact (hnew f hf).2.symm
        · rw [ene hj]; exact ((hedge hj).mono_left (hnew f hf).1).symm
      · simp only [not_or] at hf
        rw [fc₃ hf.1 hf.2]
        rcases eq_or_ne j i with rfl | hj
        · rw [eeq]; exact (hface hf.1 hf.2).mono_left hdsub
        · rw [ene hj]; exact T.edge_face_disjoint j f
    cover := fun x => by
      have hquad : x ∈ Φ '' seamDisc →
          (∃ j, x ∈ (edge' j).inner) ∨ ∃ f, x ∈ face' f '' stdTriangleInterior := by
        rintro ⟨p, hp, rfl⟩
        rcases lt_trichotomy p.1 0 with c | c | c
        · exact .inr ⟨f₂, J₂.symm ▸ mem_image_of_mem Φ ⟨hp, show 0 < -1 * p.1 by linarith⟩⟩
        · refine .inl ⟨i, ?_⟩
          rw [eeq, hd]
          have hp' : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
          exact mem_image_of_mem Φ
            ⟨c, abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by rw [c] at hp'; simpa using hp'))⟩
        · exact .inr ⟨f₁, J₁.symm ▸ mem_image_of_mem Φ ⟨hp, show 0 < 1 * p.1 by linarith⟩⟩
      rw [hQ.image_disc] at hquad
      rcases T.cover x with hx | ⟨j, hj⟩ | ⟨f, hf⟩
      · exact .inl hx
      · rcases eq_or_ne j i with rfl | hji
        · exact .inr (hquad (.inr hj))
        · exact .inr (.inl ⟨j, by rwa [ene hji]⟩)
      · by_cases e₁ : f = f₁
        · exact .inr (hquad (.inl (.inl (e₁ ▸ hf))))
        by_cases e₂ : f = f₂
        · exact .inr (hquad (.inl (.inr (e₂ ▸ hf))))
        exact .inr (.inr ⟨f, by rwa [fc₃ e₁ e₂]⟩)
    ncard_boundary := fun j hj => by
      rcases eq_or_ne j i with rfl | hji
      · exact absurd ⟨hdi, eeq ▸ hj⟩ d.not_isInterior_and_isBoundary
      · rw [ene hji] at hj
        exact (ncard j).trans (T.ncard_boundary j hj)
    ncard_interior := fun j hj => by
      rcases eq_or_ne j i with rfl | hji
      · exact (ncard _).trans (T.ncard_interior _
          (isInterior_of_sides (T := T) (fun e => hne (congrArg Prod.fst e)) rfl h.symm))
      · rw [ene hji] at hj
        exact (ncard j).trans (T.ncard_interior j hj) }
  refine ⟨T', rfl, ⟨rfl, ?_, Homeomorph.refl _, .refl, fun j hj => ?_⟩, eeq, fun j hj => ene hj⟩
  · show ¬(T.edge i).IsIsotopic (edge' i)
    rw [eeq]
    obtain ⟨u, hu, hu'⟩ := hQ.south_lift
    obtain ⟨v, hv, hv'⟩ := hQ.north_lift
    refine fun hiso => T.not_isIsotopic_edge_of_across hne.symm h.symm d
      (u := fun s => u (2 * s - 1)) (v := fun s => v (2 * s - 1)) ?_ ?_ ?_ ?_ ?_ i hiso.symm
    · rw [← h, union_comm (T.openFace f₂), ← hQ.image_disc]
      exact hdsub
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
      exact hu _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · refine hu'.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (Continuous.tendsto' (by fun_prop) _ _ (by norm_num)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        show -1 < 2 * s - 1
        linarith [show (0 : ℝ) < s from hs]
    · filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
      exact hv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · refine hv'.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (Continuous.tendsto' (by fun_prop) _ _ (by norm_num)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        show 2 * s - 1 < 1
        linarith [show s < (1 : ℝ) from hs]
  · show _ = (edge' j).inner
    rw [ene hj]
    simp

end IsSmoothQuad

end IdealTriangulation

end Canon

end
