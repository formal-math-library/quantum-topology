import Canon.Other.Proofs.Lemmas.Analysis.CoordinateShear
import Canon.Other.Proofs.Lemmas.Analysis.PointMoves
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Rechart
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLinkUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeIndependence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Disk-leaves with the link removed

A disk-leaf that a link crosses in one point is, after a motion of its disc that carries the
centre to that point and fixes the hairpin and the joint, a leaf in the complement of the link.
So a simple clasper for a link becomes a graph clasper without disk-leaves whose region misses
the link, with the same hairpins and framing planes, and every map taming the clasper is the
gluing of a surgery on the new clasper, up to changes away from the link.

## Main results

* `Canon.Clasper.exists_punctureShift`: the motion of the disc;
* `Canon.GraphClasper.puncture`: the clasper with disk-leaves made leaves;
* `Canon.GraphClasper.exists_puncturedTree`.
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

namespace Clasper

/-- A motion of space along the horizontal coordinates that carries the vertical axis to the
vertical line over a point of the disc and fixes the hairpin and the joint. -/
structure IsPunctureShift (h : V → V) : Prop where
  /-- It is a positive embedding of every open set. -/
  positive : ∀ U : Set V, IsOpen U → IsPositiveEmbeddingOn (standardOrientation 3) U h
  /-- It keeps the height. -/
  height : ∀ q, h q 2 = q 2
  /-- It maps the box into itself. -/
  mapsTo : MapsTo h slab slab
  /-- It covers the box. -/
  surjOn : SurjOn h slab slab
  /-- It fixes the hairpin and the joint. -/
  eqOn : EqOn h id (hairpin ∪ joint)

/-- The identity is such a motion. -/
theorem isPunctureShift_id : IsPunctureShift id where
  positive U hU := isPositiveEmbeddingOn_of_det_pos hU contDiff_id.contDiffOn injective_id.injOn
    fun p _ => ⟨_, hasFDerivAt_id p, by simp⟩
  height _ := rfl
  mapsTo _ hp := hp
  surjOn := surjOn_id slab
  eqOn := eqOn_refl _ _

/-- A displacement along a coordinate by a cut-off move of that coordinate has slope above `-1`. -/
theorem slope_cutoffMove {k l : Fin 3} (hkl : l ≠ k) {β ψ : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ' : ∀ t, β t ∈ Icc (0 : ℝ) 1) (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ t, 0 < deriv ψ t) (q : V) :
    -1 < fderiv ℝ (fun q : V => β (q l) * (ψ (q k) - q k)) q (EuclideanSpace.single k 1) := by
  have hd : HasDerivAt (fun s : ℝ => β (q l) * (ψ (q k + s) - (q k + s)))
      (β (q l) * (deriv ψ (q k) - 1)) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => q k + s) 1 0 := (hasDerivAt_id' 0).const_add _
    have h1 := ((hψ.differentiable (by simp)) (q k + 0)).hasDerivAt.comp_const_add (q k) 0
    rw [add_zero] at h1
    exact (h1.sub h0).const_mul _
  have hf : ContDiff ℝ ∞ fun q : V => β (q l) * (ψ (q k) - q k) :=
    (hβ.comp (UnknotTube.contDiff_coord l)).mul
      ((hψ.comp (UnknotTube.contDiff_coord k)).sub (UnknotTube.contDiff_coord k))
  have hline : HasDerivAt (fun s : ℝ => q + s • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add q
  have hc := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  rw [zero_smul, add_zero] at hc
  have e : ((fun q : V => β (q l) * (ψ (q k) - q k)) ∘
      fun s : ℝ => q + s • EuclideanSpace.single k (1 : ℝ)) =
      fun s : ℝ => β (q l) * (ψ (q k + s) - (q k + s)) := by
    funext s
    simp [hkl]
  rw [e] at hc
  rw [hc.unique hd]
  rcases (hβ' (q l)).2.lt_or_eq with hlt | heq
  · nlinarith [mul_nonneg (hβ' (q l)).1 (hψ' (q k)).le]
  · rw [heq]; linarith [hψ' (q k)]

/-- The disc has a motion that carries its centre to any given point near the middle. -/
theorem exists_punctureShift {a : ℝ × ℝ} (ha₁ : a.1 ∈ Ioo (-1 / 2 : ℝ) 4)
    (ha₂ : a.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ∃ h : V → V, IsPunctureShift h ∧ ∀ q : V, q 0 = 0 → q 1 = 0 →
      h q 0 = a.1 ∧ h q 1 = a.2 := by
  obtain ⟨ψ, hψ, hψ', hψout, hψ0⟩ :=
    exists_move_point (p := (-3 / 4 : ℝ)) (q := 4) (x := 0) (y := a.1)
      ⟨by norm_num, by norm_num⟩ ⟨by linarith [ha₁.1], ha₁.2⟩
  obtain ⟨φ, hφ, hφ', hφout, hφ0⟩ :=
    exists_move_point (p := (-7 / 10 : ℝ)) (q := 7 / 10) (x := 0) (y := a.2)
      ⟨by norm_num, by norm_num⟩ ⟨by linarith [ha₂.1], by linarith [ha₂.2]⟩
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 7 / 10, by norm_num, by norm_num⟩
  have hr : (0 : ℝ) < min (a.1 + 3 / 4) (4 - a.1) :=
    lt_min (by linarith [ha₁.1]) (by linarith [ha₁.2])
  let γ : ContDiffBump a.1 := ⟨min (a.1 + 3 / 4) (4 - a.1) / 2, min (a.1 + 3 / 4) (4 - a.1),
    half_pos hr, half_lt_self hr⟩
  have hγ0 : ∀ t ∉ Ioo (-3 / 4 : ℝ) 4, γ t = 0 := fun t ht => γ.zero_of_le_dist (by
    show min (a.1 + 3 / 4) (4 - a.1) ≤ dist t a.1
    rw [Real.dist_eq]
    rcases not_and_or.1 ht with h | h <;> push Not at h
    · exact (min_le_left _ _).trans (le_trans (by linarith) (neg_le_abs _))
    · exact (min_le_right _ _).trans (le_trans (by linarith) (le_abs_self _)))
  have hβ0 : ∀ t ∉ Ioo (-7 / 10 : ℝ) (7 / 10), β t = 0 := fun t ht => β.zero_of_le_dist (by
    show (7 / 10 : ℝ) ≤ dist t 0
    rw [Real.dist_eq, sub_zero]
    rcases not_and_or.1 ht with h | h <;> push Not at h
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans h (le_abs_self _))
  let f₁ : V → ℝ := fun q => β (q 1) * (ψ (q 0) - q 0)
  let f₂ : V → ℝ := fun q => γ (q 0) * (φ (q 1) - q 1)
  have hf₁ : ContDiff ℝ ∞ f₁ :=
    (β.contDiff.comp (UnknotTube.contDiff_coord 1)).mul
      ((hψ.comp (UnknotTube.contDiff_coord 0)).sub (UnknotTube.contDiff_coord 0))
  have hf₂ : ContDiff ℝ ∞ f₂ :=
    (γ.contDiff.comp (UnknotTube.contDiff_coord 0)).mul
      ((hφ.comp (UnknotTube.contDiff_coord 1)).sub (UnknotTube.contDiff_coord 1))
  have hs₁ : ∀ q, -1 < fderiv ℝ f₁ q (EuclideanSpace.single 0 1) :=
    slope_cutoffMove (by decide) β.contDiff (fun t => ⟨β.nonneg, β.le_one⟩) hψ hψ'
  have hs₂ : ∀ q, -1 < fderiv ℝ f₂ q (EuclideanSpace.single 1 1) :=
    slope_cutoffMove (by decide) γ.contDiff (fun t => ⟨γ.nonneg, γ.le_one⟩) hφ hφ'
  set h : V → V := coordShear 1 f₂ ∘ coordShear 0 f₁ with hh
  have hinj : Injective h :=
    (injective_coordShear hf₂ hs₂).comp (injective_coordShear hf₁ hs₁)
  have hheight : ∀ q, h q 2 = q 2 := fun q => by
    rw [hh, comp_apply, coordShear_apply_ne (by decide), coordShear_apply_ne (by decide)]
  have hfix : ∀ q : V, (q 0 ∉ Ioo (-3 / 4 : ℝ) 4 ∨ q 1 ∉ Ioo (-7 / 10 : ℝ) (7 / 10)) →
      h q = q := by
    intro q hq
    have e₁ : coordShear 0 f₁ q = q := coordShear_of_eq_zero (by
      rcases hq with hq | hq
      · simp [f₁, hψout _ hq]
      · simp [f₁, hβ0 _ hq])
    have e₂ : coordShear 1 f₂ q = q := coordShear_of_eq_zero (by
      rcases hq with hq | hq
      · simp [f₂, hγ0 _ hq]
      · simp [f₂, hφout _ hq])
    rw [hh, comp_apply, e₁, e₂]
  have hslab : MapsTo h slab slab := by
    intro q hq
    by_cases hR : q 0 ∉ Ioo (-3 / 4 : ℝ) 4 ∨ q 1 ∉ Ioo (-7 / 10 : ℝ) (7 / 10)
    · rwa [hfix q hR]
    obtain ⟨h0, h1⟩ : h q 0 ∈ Ioo (-3 / 4 : ℝ) 4 ∧ h q 1 ∈ Ioo (-7 / 10 : ℝ) (7 / 10) := by
      by_contra hn
      rw [not_and_or] at hn
      exact hR (by rwa [hinj (hfix (h q) hn)] at hn)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [hheight]; exact hq.2.2⟩ <;>
      linarith [h0.1, h0.2, h1.1, h1.2]
  have hsurj : Surjective h :=
    (surjective_coordShear hf₂.continuous (a := -7 / 10) (b := 7 / 10) (by norm_num)
      fun q hq => by simp [f₂, hφout _ hq]).comp
    (surjective_coordShear hf₁.continuous (a := -3 / 4) (b := 4) (by norm_num)
      fun q hq => by simp [f₁, hψout _ hq])
  have honto : SurjOn h slab slab := fun q hq => by
    obtain ⟨p, rfl⟩ := hsurj q
    by_cases hR : p 0 ∉ Ioo (-3 / 4 : ℝ) 4 ∨ p 1 ∉ Ioo (-7 / 10 : ℝ) (7 / 10)
    · exact ⟨p, by rwa [hfix p hR] at hq, rfl⟩
    rw [not_or, not_not, not_not] at hR
    have h2 : p 2 ∈ Icc (-2 : ℝ) 2 := by rw [← hheight]; exact hq.2.2
    exact ⟨p, ⟨⟨by linarith [hR.1.1], by linarith [hR.1.2]⟩,
      ⟨by linarith [hR.2.1], by linarith [hR.2.2]⟩, h2⟩, rfl⟩
  have hhair : ∀ q ∈ hairpin, q 0 ∉ Ioo (-3 / 4 : ℝ) 4 ∨ q 1 ∉ Ioo (-7 / 10 : ℝ) (7 / 10) := by
    rintro q ⟨-, hq, -⟩
    by_contra hc
    push Not at hc
    obtain ⟨⟨h0, -⟩, h1, h1'⟩ := hc
    have hs0 := Real.smoothTransition.nonneg (2 * q 0 + 2)
    have hs1 := Real.smoothTransition.le_one (2 * q 0 + 2)
    rw [hairpinProfile] at hq
    nlinarith
  refine ⟨h, ⟨fun U hU => isPositiveEmbeddingOn_of_det_pos hU
    ((contDiff_coordShear hf₂).comp (contDiff_coordShear hf₁)).contDiffOn hinj.injOn
    fun p _ => ?_, hheight, hslab, honto, ?_⟩, ?_⟩
  · refine ⟨fderiv ℝ h p, (((contDiff_coordShear hf₂).comp (contDiff_coordShear hf₁)).differentiable
      (by simp) p).hasFDerivAt, ?_⟩
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    have e : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ h p).toLinearMap =
        coordMatrix (fderiv ℝ h p) := by
      ext i j
      simp [coordMatrix, LinearMap.toMatrix_apply]
    rw [e, hh, fderiv_comp p ((contDiff_coordShear hf₂).differentiable (by simp) _)
      ((contDiff_coordShear hf₁).differentiable (by simp) _), det_coordMatrix_comp]
    exact mul_pos (det_coordMatrix_coordShear_pos hf₂ hs₂ _)
      (det_coordMatrix_coordShear_pos hf₁ hs₁ _)
  · rintro q (hq | hq)
    · exact hfix q (hhair q hq)
    · exact hfix q (.inl fun hc => by linarith [hc.2, hq.1.1])
  · intro q hq0 hq1
    have e1 : coordShear 0 f₁ q 0 = a.1 := by
      rw [coordShear_apply_same]
      simp [f₁, hq0, hq1, hψ0, β.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
    have e2 : coordShear 0 f₁ q 1 = 0 := by rw [coordShear_apply_ne (by decide), hq1]
    refine ⟨?_, ?_⟩
    · rw [hh, comp_apply, coordShear_apply_ne (by decide), e1]
    · rw [hh, comp_apply, coordShear_apply_same]
      simp [f₂, e1, e2, hφ0,
        γ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)]

/-- The kind of a constituent after its disc is pierced: a disk-leaf becomes a leaf. -/
def Constituent.punctured : Constituent → Constituent
  | .diskLeaf => .leaf
  | k => k

/-- Piercing keeps the number of ends. -/
theorem Constituent.numEnds_punctured (k : Constituent) : k.punctured.numEnds = k.numEnds := by
  cases k <;> rfl

/-- Piercing keeps the coordinates at the ends. -/
theorem Constituent.turn_punctured (k : Constituent) (j : Fin k.punctured.numEnds) :
    k.punctured.turn j = k.turn (Fin.cast k.numEnds_punctured j) := by
  rw [Constituent.turn_eq, Constituent.turn_eq]
  rfl

/-- Piercing leaves nodes alone and makes no new ones. -/
theorem Constituent.punctured_eq_node_iff (k : Constituent) : k.punctured = .node ↔ k = .node := by
  cases k <;> simp [Constituent.punctured]

/-- No constituent is a disk-leaf after piercing. -/
theorem Constituent.punctured_ne_diskLeaf (k : Constituent) : k.punctured ≠ .diskLeaf := by
  cases k <;> simp [Constituent.punctured]

end Clasper

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} (G : GraphClasper o)

/-- A choice of motions of the discs of a clasper, none elsewhere. -/
structure Shifts where
  /-- The motions. -/
  map : Fin G.numConstituents → V → V
  isShift : ∀ v, IsPunctureShift (map v)
  eq_id : ∀ v, G.kind v ≠ .diskLeaf → map v = id

variable {G} (h : G.Shifts)

theorem Shifts.map_mem_region {v : Fin G.numConstituents} {p : V}
    (hp : p ∈ (G.kind v).punctured.region) : h.map v p ∈ (G.kind v).region := by
  by_cases hv : G.kind v = .diskLeaf
  · rw [hv] at hp ⊢
    exact (h.isShift v).mapsTo hp.1
  · rw [h.eq_id v hv]
    revert hp hv
    cases G.kind v <;> simp [Constituent.punctured]

theorem Shifts.map_turn {v : Fin G.numConstituents} (j : Fin (G.kind v).numEnds) {p : V}
    (hp : p ∈ hairpin ∪ joint) :
    h.map v ((G.kind v).turn j p) = (G.kind v).turn j p := by
  by_cases hv : G.kind v = .diskLeaf
  · rw [ClasperModels.turn_eq_self (by rw [hv]; decide)]
    exact (h.isShift v).eqOn hp
  · rw [h.eq_id v hv, id]

theorem Shifts.image_punctured_subset (v : Fin G.numConstituents) :
    (G.constituentChart v ∘ h.map v) '' (G.kind v).punctured.region ⊆
      G.constituentChart v '' (G.kind v).region := by
  rintro _ ⟨p, hp, rfl⟩
  exact mem_image_of_mem _ (h.map_mem_region hp)

/-- The clasper whose disk-leaves are made leaves round the images of their centres. -/
def puncture : GraphClasper o where
  numConstituents := G.numConstituents
  numEdges := G.numEdges
  kind v := (G.kind v).punctured
  endEquiv := (Equiv.sigmaCongrRight fun v =>
      finCongr (G.kind v).numEnds_punctured).trans G.endEquiv
  constituentChart v := G.constituentChart v ∘ h.map v
  edgeChart := G.edgeChart
  constituentChart_isPositiveEmbeddingOn v := by
    refine ((h.isShift v).positive _ (G.kind v).punctured.isOpen_chartDomain).comp_on
      (G.kind v).punctured.isOpen_chartDomain (G.kind v).isOpen_chartDomain ?_
      (G.constituentChart_isPositiveEmbeddingOn v)
    intro p hp
    by_cases hv : G.kind v = .diskLeaf
    · rw [hv]; exact mem_univ _
    · rw [h.eq_id v hv]
      revert hp hv
      cases G.kind v <;> simp [Constituent.punctured]
  edgeChart_isPositiveEmbeddingOn := G.edgeChart_isPositiveEmbeddingOn
  constituents_disjoint v w hvw :=
    (G.constituents_disjoint hvw).mono (h.image_punctured_subset v) (h.image_punctured_subset w)
  edges_disjoint := G.edges_disjoint
  joined x := by
    obtain ⟨s, hs⟩ := G.joined ⟨x.1, Fin.cast (G.kind x.1).numEnds_punctured x.2⟩
    refine ⟨s, fun p hp => ?_⟩
    show G.constituentChart x.1 (h.map x.1 ((G.kind x.1).punctured.turn x.2 p)) = _
    rw [Constituent.turn_punctured, h.map_turn _ (.inr hp)]
    exact hs p hp
  inter_subset v e := by
    rintro x ⟨⟨p, hp, rfl⟩, he⟩
    obtain ⟨j, hj, _, ⟨r, hr, rfl⟩, e'⟩ := by
      simpa only [mem_iUnion] using G.inter_subset v e
          ⟨mem_image_of_mem _ (h.map_mem_region hp), he⟩
    refine mem_iUnion₂.2 ⟨Fin.cast (G.kind v).numEnds_punctured.symm j, hj, ?_⟩
    refine ⟨_, mem_image_of_mem _ hr, ?_⟩
    show G.constituentChart v (h.map v ((G.kind v).punctured.turn _ r)) = _
    rw [Constituent.turn_punctured]
    show G.constituentChart v (h.map v ((G.kind v).turn j r)) = _
    rw [h.map_turn j (.inr hr)]
    exact e'

/-- The new chart at an end is the old one after the motion. -/
theorem puncture_chart_turn (v : Fin G.numConstituents) (j : Fin (G.kind v).numEnds) (p : V) :
    G.constituentChart v (h.map v
        ((G.kind v).punctured.turn (Fin.cast (G.kind v).numEnds_punctured.symm j) p)) =
      G.constituentChart v (h.map v ((G.kind v).turn j p)) := by
  rw [Constituent.turn_punctured]
  rfl

/-- The region shrinks. -/
theorem region_puncture_subset : (G.puncture h).region ⊆ G.region :=
  union_subset_union_left _ (iUnion_mono h.image_punctured_subset)

/-- Piercing keeps the hairpins. -/
theorem halfEdgeImage_puncture_hairpin (i : Fin G.numEdges × Bool) :
    (G.puncture h).halfEdgeImage i hairpin = G.halfEdgeImage i hairpin := by
  show (G.constituentChart _ ∘ h.map _) '' _ ∪ _ = _
  refine congrArg (· ∪ _) ?_
  show (G.constituentChart (G.endEquiv.symm i).1 ∘ h.map (G.endEquiv.symm i).1) ''
    ((G.kind (G.endEquiv.symm i).1).punctured.turn _ '' hairpin) = _
  rw [image_image, image_image]
  refine image_congr fun p hp => ?_
  exact (puncture_chart_turn h _ (G.endEquiv.symm i).2 p).trans
    (congrArg _ (h.map_turn (G.endEquiv.symm i).2 (.inl hp)))

/-- In the pierced region the framing planes are the pierced ones. -/
theorem framingPlane_puncture (i : Fin G.numEdges × Bool) :
    (G.puncture h).region ∩ G.halfEdgeImage i framingPlane ⊆
      (G.puncture h).halfEdgeImage i framingPlane := by
  rintro x ⟨hx, hx' | hx'⟩
  swap; · exact .inr hx'
  refine .inl ?_
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hx'
  set v := (G.endEquiv.symm i).1
  set j := (G.endEquiv.symm i).2
  by_cases hv : G.kind v = .diskLeaf
  swap
  · refine ⟨_, mem_image_of_mem _ hq, ?_⟩
    refine (puncture_chart_turn h v j q).trans ?_
    rw [h.eq_id v hv]
    rfl
  have hturn : (G.kind v).turn j = id :=
    funext fun p => ClasperModels.turn_eq_self (by rw [hv]; decide) j p
  have hinj : Injective (G.constituentChart v) := fun p p' e =>
    (G.constituentChart_isPositiveEmbeddingOn v).injOn (by rw [hv]; exact mem_univ _)
      (by rw [hv]; exact mem_univ _) e
  have key : ∀ r ∈ framingPlane, h.map v r = q →
      G.constituentChart v ((G.kind v).turn j q) ∈ (G.puncture h).constituentChart v ''
        (((G.puncture h).kind v).turn (Fin.cast (G.kind v).numEnds_punctured.symm j) ''
          framingPlane) := fun r hr e => by
    refine ⟨_, mem_image_of_mem _ hr, ?_⟩
    refine (puncture_chart_turn h v j r).trans ?_
    rw [hturn, id, e, id]
  rw [hturn, id] at hx
  rcases hx with hx | hx
  · obtain ⟨w, r, hr, e⟩ := mem_iUnion.1 hx
    obtain rfl : w = v := by
      by_contra hwv
      exact disjoint_left.1 (G.constituents_disjoint hwv) (mem_image_of_mem _ (h.map_mem_region hr))
        ⟨q, by rw [hv]; exact hq.1, e.symm⟩
    have hrq : h.map v r = q := hinj e
    refine key r ?_ hrq
    have hr' : r ∈ slab ∩ {p : V | 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2} := by
      have hr₀ : r ∈ (G.kind v).punctured.region := hr
      rw [hv] at hr₀
      exact hr₀
    exact ⟨hr'.1, by rw [← (h.isShift v).height r, hrq]; exact hq.2.1, hr'.2⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hx
    obtain ⟨k, _, _, ⟨r, hr, rfl⟩, e'⟩ := by
      simpa only [mem_iUnion] using
        G.inter_subset v e ⟨⟨q, by rw [hv]; exact hq.1, rfl⟩, he⟩
    have hrq : r = q := by
      have := hinj e'
      rwa [ClasperModels.turn_eq_self (by rw [hv]; decide)] at this
    exact key q hq (by rw [← hrq]; exact (h.isShift v).eqOn (.inr hr))

/-- Piercing keeps the components. -/
theorem inSameComponent_puncture {v w : Fin G.numConstituents} (hvw : G.InSameComponent v w) :
    (G.puncture h).InSameComponent v w := by
  induction hvw with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨i, j, e⟩ := hbc
    exact ih.tail ⟨Fin.cast (G.kind b).numEnds_punctured.symm i,
      Fin.cast (G.kind c).numEnds_punctured.symm j, e⟩

/-- Piercing keeps a connected clasper connected. -/
theorem isConnected_puncture (hc : G.IsConnected) : (G.puncture h).IsConnected :=
  ⟨hc.1, fun v w => inSameComponent_puncture h (hc.2 v w)⟩

/-- Piercing keeps the number of nodes. -/
theorem numNodes_puncture : (G.puncture h).numNodes = G.numNodes :=
  Nat.card_congr (Equiv.subtypeEquivRight fun v => (G.kind v).punctured_eq_node_iff)

/-- A connected clasper with a node gives an allowable one. -/
theorem isAllowable_puncture (hc : G.IsConnected) (hn : 1 ≤ G.numNodes) :
    (G.puncture h).IsAllowable := by
  obtain ⟨⟨w, hw⟩⟩ : Nonempty {v // G.kind v = .node} :=
    (Nat.card_pos_iff.1 hn).1
  exact ⟨fun v => (G.kind v).punctured_ne_diskLeaf,
    fun v => ⟨w, inSameComponent_puncture h (hc.2 v w), (G.kind w).punctured_eq_node_iff.2 hw⟩⟩

/-- A simple clasper for a set has motions that carry the centres of the discs to the points
where they cross it. -/
theorem IsSimpleFor.exists_shifts {γ : Set M} (hγ : G.IsSimpleFor γ) :
    ∃ h : G.Shifts, ∀ v, G.kind v = .diskLeaf → ∀ r ∈ slab,
      (G.constituentChart v (h.map v r) ∈ γ ↔ r 0 = 0 ∧ r 1 = 0) := by
  have key : ∀ v, ∃ f : V → V, IsPunctureShift f ∧ (G.kind v ≠ .diskLeaf → f = id) ∧
      (G.kind v = .diskLeaf → ∀ r ∈ slab,
        (G.constituentChart v (f r) ∈ γ ↔ r 0 = 0 ∧ r 1 = 0)) := by
    intro v
    by_cases hv : G.kind v = .diskLeaf
    swap; · exact ⟨id, isPunctureShift_id, fun _ => rfl, fun h' => absurd h' hv⟩
    obtain ⟨P, ⟨hP, hmeet⟩, hcard⟩ := hγ.2 v hv
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hcard
    obtain ⟨ha₁, ha₂⟩ := hP a (Finset.mem_singleton_self _)
    obtain ⟨f, hf, hf0⟩ := exists_punctureShift ha₁ ha₂
    refine ⟨f, hf, fun hv' => absurd hv hv', fun _ r hr => ?_⟩
    rw [hmeet (f r) (hf.mapsTo hr), Finset.mem_singleton]
    refine ⟨fun hmem => ?_, fun h0 => Prod.ext (hf0 r h0.1 h0.2).1 (hf0 r h0.1 h0.2).2⟩
    obtain ⟨e0, e1⟩ := hf0 !₂[0, 0, r 2] (by simp) (by simp)
    have e : f !₂[0, 0, r 2] = f r := by
      ext i
      fin_cases i
      · exact e0.trans (congrArg Prod.fst hmem).symm
      · exact e1.trans (congrArg Prod.snd hmem).symm
      · simp [hf.height]
    have hr0 := (hf.positive univ isOpen_univ).injOn (mem_univ _) (mem_univ _) e
    rw [← hr0]
    simp
  choose f hf hfid hfd using key
  exact ⟨⟨f, hf, hfid⟩, hfd⟩

/-- After motions that carry the centres of the discs to the crossings with a set, the pierced
clasper misses the set. -/
theorem Shifts.disjoint_puncture {γ : Set M} (hγ : G.IsFor γ)
    (hd : ∀ v, G.kind v = .diskLeaf → ∀ r ∈ slab,
      (G.constituentChart v (h.map v r) ∈ γ ↔ r 0 = 0 ∧ r 1 = 0)) :
    Disjoint (G.puncture h).region γ := by
  refine disjoint_left.2 ?_
  rintro x (hx | hx) hxγ
  · obtain ⟨v, r, hr, rfl⟩ := mem_iUnion.1 hx
    by_cases hv : G.kind v = .diskLeaf
    · change r ∈ (G.kind v).punctured.region at hr
      rw [hv] at hr
      obtain ⟨e0, e1⟩ := (hd v hv r hr.1).1 hxγ
      have h4 := hr.2.out
      rw [e0, e1] at h4
      norm_num at h4
    · exact disjoint_left.1 ((hγ.2 v).2 hv) (h.image_punctured_subset v ⟨r, hr, rfl⟩) hxγ
  · obtain ⟨e, hx⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (hγ.1 e) hx hxγ

variable [T2Space M]

/-- Tubes on the pierced clasper carry, for each taming map, a gluing map of a surgery that is
the taming map outside the pierced region. -/
theorem Shifts.exists_puncturedGluing :
    ∃ κ : Fin G.numEdges × Bool → Circle × ℂ → M, (G.puncture h).IsSurgeryLink κ ∧
      ∀ {ψ : M → M}, G.IsTamingMap ψ → ∃ σ χ, IsFramedSurgeryGluing o o κ σ χ ∧
        ∀ x ∉ (G.puncture h).region, χ x = ψ x := by
  obtain ⟨κ, hκ, hκτ⟩ := (G.puncture h).exists_canonicalLink
  refine ⟨κ, hκ, ?_⟩
  rintro ψ ⟨τ, σ, hτ, g, -⟩
  have hcore : ∀ i, coreCircle (τ i) = coreCircle (κ i) := fun i => by
    rw [(hκ.2 i).2.1, (hτ.2 i).2.1, halfEdgeImage_puncture_hairpin h i]
  have hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0,
      τ i (z, (t : ℂ)) ∈ (G.puncture h).halfEdgeImage i framingPlane := by
    intro i z
    have hcont : Continuous fun t : ℝ => τ i (z, (t : ℂ)) :=
      (hτ.1.tube i).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk Complex.continuous_ofReal)
    have h0 : τ i (z, ((0 : ℝ) : ℂ)) ∈ interior (G.puncture h).region := by
      rw [Complex.ofReal_zero]
      exact (hκ.2 i).1 (coreCircle_subset_range _ (hcore i ▸ ⟨z, rfl⟩))
    filter_upwards [hcont.continuousAt.eventually_mem (isOpen_interior.mem_nhds h0),
      Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t h1 h2
    exact framingPlane_puncture h i ⟨interior_subset h1, (hτ.2 i).2.2 z t h2⟩
  obtain ⟨σ', χ, g', hfix⟩ := g.exists_eqOn hκ.1 hcore
    (hκτ (fun i => hcore i ▸ hτ.1.tube i) (fun i => (hcore i).trans (hκ.2 i).2.1) hplane)
  exact ⟨σ', χ, g', fun x hx => hfix x fun i hi => hx (interior_subset ((hκ.2 i).1 hi))⟩

/-- A connected simple clasper with nodes gives an allowable clasper in the complement of the
link, surgery on which has gluing maps equal to the taming maps on the link and to the identity
outside the clasper. -/
theorem exists_puncturedTree {γ : Set M} (hγ : G.IsSimpleFor γ) (hc : G.IsConnected)
    (hn : 1 ≤ G.numNodes) :
    ∃ (G' : GraphClasper o) (κ : Fin G'.numEdges × Bool → Circle × ℂ → M),
      G'.IsConnected ∧ G'.IsAllowable ∧ G'.numNodes = G.numNodes ∧ G'.IsSurgeryLink κ ∧
      G'.region ⊆ G.region ∧ Disjoint G'.region γ ∧
      ∀ {ψ : M → M}, G.IsTamingMap ψ → ∃ σ χ, IsFramedSurgeryGluing o o κ σ χ ∧
        (∀ x ∈ γ, χ x = ψ x) ∧ ∀ x ∉ G.region, χ x = x := by
  obtain ⟨h, hh⟩ := hγ.exists_shifts
  have hd := h.disjoint_puncture hγ.1 hh
  obtain ⟨κ, hκ, hχ⟩ := h.exists_puncturedGluing
  refine ⟨G.puncture h, κ, isConnected_puncture h hc, isAllowable_puncture h hc hn,
    numNodes_puncture h, hκ, region_puncture_subset h, hd, ?_⟩
  intro ψ hψ
  obtain ⟨σ, χ, g, hfix⟩ := hχ hψ
  obtain ⟨-, -, -, -, hout⟩ := hψ
  exact ⟨σ, χ, g, fun x hx => hfix x fun hm => disjoint_left.1 hd hm hx, fun x hx =>
    (hfix x fun hm => hx (region_puncture_subset h hm)).trans (hout x hx)⟩

end GraphClasper

end Canon

end
