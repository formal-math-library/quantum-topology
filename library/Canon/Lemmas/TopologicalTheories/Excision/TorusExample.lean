/-
An excision from two three-tori to one.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.TopologicalTheories.Excision.ThreeTorusMaps

/-!
# Two three-tori cut and reglued into one

Each of two three-tori has the torus where the third angle vanishes and, crossing it once, the
circle where the first two vanish.  Cutting both along their tori and regluing crosswise gives one
three-torus whose third angle runs through the two copies, one half each: an excision along tori.
-/

noncomputable section

namespace FarTopology.Excision.TorusModel

open scoped Manifold ContDiff Topology
open Set Filter Module Topology
open InstantonWeb

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-- A collar is positive if in the coordinates of angles and height it preserves orientation. -/
theorem isPositiveCollar_collar {X : TwistedLink} {c : TorusLine → X.Y} {f : Coord 3 → X.Y}
    (hc : ∀ q, (c ∘ torusCoord) q = f q)
    (hf : ∀ q, spaceOrientation.PreservesAt X.orientation f q) : IsPositiveCollar X c := fun q => by
  have h := frameSign_of_preservesAt (hf q)
  rw [← funext hc] at h
  exact h

/-! ### The two twisted links -/

/-- The two three-tori with their circles and no link. -/
abbrev pairLink : TwistedLink where
  Y := Pair
  orientation := pairOrientation
  link := ∅
  curve := pairAxis
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := isLinkLocus_pairAxis

/-- The three-torus with one circle and no link. -/
abbrev torusLink : TwistedLink where
  Y := Torus
  orientation := orientation
  link := ∅
  curve := axis
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := isLinkLocus_axis

/-! ### The tori -/

/-- The two tori of the pair are where the third angle vanishes. -/
theorem mem_coreTori_collar_iff (k : Fin 2) (p : Torus) :
    copy k p ∈ coreTori collar ↔ (angles p).2.2 = 1 := by
  constructor
  · intro h
    obtain ⟨i, q, hq⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl⟩ := copy_injective_iff.1 hq
    simp [angles_mk, heightAngle]
  · intro h
    refine mem_iUnion.2 ⟨k, ((angles p).1, (angles p).2.1), ?_⟩
    show collar k _ = _
    rw [collar_eq]
    congr 1
    conv_rhs => rw [← mk_angles p]
    simp [heightAngle, h]

/-- The two tori of the one torus are where the third angle is `0` or a half turn. -/
theorem mem_coreTori_collar'_iff (p : Torus) :
    p ∈ coreTori collar' ↔ (angles p).2.2 = 1 ∨ (angles p).2.2 = Circle.exp Real.pi := by
  constructor
  · intro h
    obtain ⟨i, q, rfl⟩ := mem_iUnion.1 h
    fin_cases i <;> simp [collar', angles_mk, heightAngle]
  · rintro (h | h)
    · refine mem_iUnion.2 ⟨0, ((angles p).1, (angles p).2.1), ?_⟩
      conv_rhs => rw [← mk_angles p]
      simp [collar', heightAngle, h]
    · refine mem_iUnion.2 ⟨1, ((angles p).1, (angles p).2.1), ?_⟩
      conv_rhs => rw [← mk_angles p]
      simp [collar', heightAngle, h]

/-- Off the two tori the third angle is off the real axis. -/
theorem im_ne_zero_of_notMem {p : Torus} (h : p ∉ coreTori collar') :
    ((angles p).2.2 : ℂ).im ≠ 0 := by
  rw [mem_coreTori_collar'_iff, not_or] at h
  exact im_ne_zero_of_ne h.1 h.2

/-- The collars in the pair are disjoint positive collars crossed once by the circles. -/
theorem isCollarPair_collar : IsCollarPair pairLink {(1, 1)} collar := by
  refine ⟨fun i => ⟨?_, contMDiff_collar i, ?_, disjoint_empty _, ?_⟩, ?_⟩
  · exact (isOpenEmbedding_copy i).comp
      (isOpenEmbedding_mk (isOpenEmbedding_heightAngle two_pos le_rfl 0))
  · refine isPositiveCollar_collar (X := pairLink)
      (f := (copy i ∘ cover) ∘ heightMap (heightAngle 2 0)) (fun q => ?_) fun q => ?_
    · show copy i (mk _ _ _) = copy i (cover _)
      rw [cover_eq]
      simp [heightMap, torusCoord]
    · exact (preservesAt_copy_cover i _).comp
        (preservesAt_heightMap (by positivity) (hasDerivAt_heightAngle 2 0 _))
        (((contMDiff_copy i _).comp _ (contMDiff_cover _)).mdifferentiableAt (by simp))
        ((contMDiffAt_heightMap (contDiff_heightAngle 2 0).contDiffAt).mdifferentiableAt (by simp))
  · ext ⟨⟨a, b⟩, h⟩
    show copy i _ ∈ pairAxis ↔ _
    rw [mem_pairAxis_iff, pairAngles_copy, angles_mk]
    simp
  · rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', hq⟩
    exact absurd ((copy_injective_iff (k := 1) (l := 0)).1 hq).1 (by decide)

/-- So are the collars in the one torus. -/
theorem isCollarPair_collar' : IsCollarPair torusLink {(1, 1)} collar' := by
  refine ⟨fun i => ⟨?_, contMDiff_collar' i, ?_, disjoint_empty _, ?_⟩, ?_⟩
  · exact isOpenEmbedding_mk (isOpenEmbedding_heightAngle one_pos one_le_two _)
  · refine isPositiveCollar_collar (X := torusLink)
      (f := cover ∘ heightMap (heightAngle 1 (if i = 0 then 0 else Real.pi)))
      (fun q => ?_) fun q => ?_
    · show mk _ _ _ = cover _
      rw [cover_eq]
      simp [heightMap, torusCoord]
    · exact (preservesAt_cover _).comp
        (preservesAt_heightMap (by positivity) (hasDerivAt_heightAngle 1 _ _))
        ((contMDiff_cover _).mdifferentiableAt (by simp))
        ((contMDiffAt_heightMap (contDiff_heightAngle 1 _).contDiffAt).mdifferentiableAt (by simp))
  · ext ⟨⟨a, b⟩, h⟩
    show (_ = _ ∧ _ = _) ↔ _
    simp [collar', angles_mk]
  · rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', hq⟩
    have h := congrArg (fun y => ((angles y).2.2 : ℂ).re) hq
    simp only [collar', angles_mk, coe_exp_re, heightAngle, one_mul] at h
    rw [if_neg (by decide), Real.cos_add_pi] at h
    simp only [if_true, add_zero] at h
    linarith [Real.cos_arctan_pos q.2, Real.cos_arctan_pos q'.2]

/-! ### The excision -/

/-- The excision from two three-tori to one. -/
def torusExample : TorusExcision pairLink torusLink where
  feet := {(1, 1)}
  collar := collar
  collar' := collar'
  cut := cut
  uncut := uncut
  odd_feet := by simp
  isCollarPair := isCollarPair_collar
  isCollarPair' := isCollarPair_collar'
  contMDiffOn_cut := by
    intro y hy
    obtain ⟨k, p, rfl⟩ := exists_copy y
    rw [mem_compl_iff, mem_coreTori_collar_iff] at hy
    exact (contMDiffAt_cut k hy).contMDiffWithinAt
  contMDiffOn_uncut := fun y hy => (contMDiffAt_uncut (im_ne_zero_of_notMem hy)).contMDiffWithinAt
  mapsTo_cut := by
    intro y hy
    obtain ⟨k, p, rfl⟩ := exists_copy y
    rw [mem_compl_iff, mem_coreTori_collar_iff] at hy
    have h := half_im (k := k) hy
    show ¬ cut (copy k p) ∈ coreTori collar'
    rw [mem_coreTori_collar'_iff, cut_copy, angles_mk]
    rintro (e | e) <;> simp only at e <;> rw [e] at h <;> split_ifs at h <;>
      simp at h
  mapsTo_uncut := by
    intro y hy
    show ¬ copy _ (mk _ _ _) ∈ coreTori collar
    rw [mem_coreTori_collar_iff, angles_mk]
    exact mul_self_ne_one (im_ne_zero_of_notMem hy)
  uncut_cut := by
    intro y hy
    obtain ⟨k, p, rfl⟩ := exists_copy y
    replace hy : (angles p).2.2 ≠ 1 := fun e => hy ((mem_coreTori_collar_iff k p).2 e)
    have h := half_im (k := k) hy
    show uncut (cut (copy k p)) = copy k p
    rw [cut_copy]
    simp only [uncut, point, angles_mk, half_mul_self, mk_angles]
    congr 1
    fin_cases k
    · exact if_neg (lt_asymm h)
    · exact if_pos h
  cut_uncut := by
    intro y hy
    show cut (copy _ (mk _ _ _)) = y
    rw [cut_copy]
    simp only [angles_mk, half_mul_self_eq (im_ne_zero_of_notMem hy), mk_angles]
  preserves_cut := by
    intro y hy
    obtain ⟨k, p, rfl⟩ := exists_copy y
    exact preservesAt_cut k fun e => hy ((mem_coreTori_collar_iff k p).2 e)
  preserves_uncut := fun y hy => preservesAt_uncut (im_ne_zero_of_notMem hy)
  cut_neg i p s hs := by rw [cut_collar i p hs.ne, if_pos hs]
  cut_pos i p s hs := by rw [cut_collar i p hs.ne', if_neg hs.not_gt]
  image_link := image_empty cut
  cut_mem_curve_iff := by
    intro y _
    obtain ⟨k, p, rfl⟩ := exists_copy y
    show cut (copy k p) ∈ axis ↔ copy k p ∈ pairAxis
    rw [mem_pairAxis_iff, pairAngles_copy, cut_copy]
    show (_ = _ ∧ _ = _) ↔ _
    rw [angles_mk]

end FarTopology.Excision.TorusModel

end
