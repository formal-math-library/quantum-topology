/-
The ball as a doubled tetrahedron, with hyperbolic space as its interior.
-/
import Canon.Hyperbolic.CanonicalDecomposition
import Canon.Geometry.RegularTriangulation
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Lemmas.Topology.TruncatedDoubledTetrahedron
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The ball as a doubled tetrahedron

Two tetrahedra truncated at the vertex `0` and glued along all four sides by the identity
triangulate the closed hemisphere, whose interior is hyperbolic space.  The two tetrahedra, less
the corners at all vertices, lift to hyperbolic space uniquely.

## Main definitions

* `TuraevViro.GluedTetrahedra.DoubledBall.triangulation`: the triangulation.
* `TuraevViro.GluedTetrahedra.DoubledBall.hyperbolicStructure`: the structure of the interior.
* `TuraevViro.GluedTetrahedra.DoubledBall.liftMap`: the lifts of the two tetrahedra.
* `TuraevViro.GluedTetrahedra.DoubledBall.simplex`, `reflected`, `flat`: the vertices of ideal
  tetrahedra to give to the lifts.
-/

noncomputable section

open scoped Manifold
open TruncatedDouble Hyperbolic

namespace TuraevViro.GluedTetrahedra.DoubledBall

/-- The sides of the faces: the face `f` is the side `f` of both tetrahedra. -/
@[reducible] def side : Fin 4 × Bool ≃ Fin 2 × Fin 4 where
  toFun x := (if x.2 then 1 else 0, x.1)
  invFun y := (y.2, decide (y.1 = 1))
  left_inv := by decide
  right_inv := by decide

/-- The ideal vertices. -/
@[reducible] def ideal (_ : Fin 2) (a : Fin 4) : Prop :=
  a = 0

theorem trunc_eq : truncatedTetrahedron (fun a : Fin 4 => a = 0) = TruncatedDouble.Trunc := by
  ext x
  simp [truncatedTetrahedron, TruncatedDouble.Trunc]

/-- The gluing, in both directions. -/
def Identified (p q : Σ _ : Fin 2, truncatedTetrahedron fun a : Fin 4 => a = 0) : Prop :=
  GlueStep side (fun _ => 1) ideal p q ∨ GlueStep side (fun _ => 1) ideal q p

theorem glueStep_iff (p q : Σ _ : Fin 2, truncatedTetrahedron fun a : Fin 4 => a = 0) :
    GlueStep side (fun _ => 1) ideal p q ↔
      p.1 = 0 ∧ q.1 = 1 ∧ p.2.1 = q.2.1 ∧ ∃ j, p.2.1 j = 0 := by
  constructor
  · rintro ⟨f, hp, h0, hq, he⟩
    exact ⟨hp, hq, he.symm, f, h0⟩
  · rintro ⟨hp, hq, he, j, h0⟩
    exact ⟨j, hp, h0, hq, he.symm⟩

theorem gluesFaces : GluesFaces Identified := by
  rintro ⟨i, x⟩ ⟨i', x'⟩
  simp only [Identified, glueStep_iff]
  constructor
  · rintro (⟨rfl, rfl, h, hj⟩ | ⟨rfl, rfl, h, hj⟩)
    · exact ⟨h, by decide, hj⟩
    · exact ⟨h.symm, by decide, by simpa only [← h] using hj⟩
  · rintro ⟨h, hne, hj⟩
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl, h, hj⟩
    · exact Or.inr ⟨rfl, rfl, h.symm, by simpa only [← h] using hj⟩
    · exact absurd rfl hne

/-- The glued space is the hemisphere. -/
def spaceHomeomorph : GluedSpace side (fun _ => 1) ideal ≃ₜ Hemisphere :=
  (show GluedSpace side (fun _ => 1) ideal ≃ₜ Quot Identified from
    { toFun := Quot.lift (Quot.mk Identified) fun _ _ h => Quot.sound (Or.inl h)
      invFun := Quot.lift (Quot.mk _) fun _ _ h =>
        h.elim Quot.sound fun h => (Quot.sound h).symm
      left_inv := Quot.ind fun _ => rfl
      right_inv := Quot.ind fun _ => rfl
      continuous_toFun := continuous_quot_lift _ continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_quot_mk }).trans
    (spaceHomeo trunc_eq gluesFaces)

/-- The doubled tetrahedron as a triangulation of the hemisphere. -/
@[reducible] def triangulation : GluedTetrahedra Hemisphere where
  Tet := Fin 2
  Face := Fin 4
  side := side
  perm _ := 1
  perm_apex _ := rfl
  ideal := ideal
  ideal_perm _ _ _ := Iff.rfl
  homeo := spaceHomeomorph

theorem neighbourSide_triangulation (t : Fin 2) (b : Fin 4) :
    triangulation.neighbourSide t b = (if t = 0 then 1 else 0, b) := by
  revert t b
  unfold neighbourSide
  decide

theorem gluingPerm_triangulation (t : Fin 2) (b : Fin 4) : triangulation.gluingPerm t b = 1 := by
  revert t b
  unfold gluingPerm
  decide

theorem mem_interior_iff (w : Hemisphere) : w ∈ (𝓡∂ 3).interior Hemisphere ↔ 0 < w.1 0 := by
  have h : w ∈ (𝓡∂ 3).interior Hemisphere ↔ w ∉ (𝓡∂ 3).boundary Hemisphere := by
    rw [← ModelWithCorners.compl_boundary]
    rfl
  rw [h, boundary_hemisphere]
  exact ⟨fun h' => lt_of_le_of_ne w.2.2 (Ne.symm h'), fun h' => h'.ne'⟩

theorem sqNorm_affine_pos (x : EuclideanSpace ℝ (Fin 3)) :
    0 < sqNorm ![1, x 0, x 1, x 2] := by
  simp [sqNorm]
  positivity

/-- The open hemisphere is space, by the central projection. -/
def centralProjection : ↥((𝓡∂ 3).interior Hemisphere) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun w := WithLp.toLp 2 ![w.1.1 1 / w.1.1 0, w.1.1 2 / w.1.1 0, w.1.1 3 / w.1.1 0]
  invFun x := ⟨⟨fun i => ![1, x 0, x 1, x 2] i / Real.sqrt (sqNorm ![1, x 0, x 1, x 2]),
      sqNorm_div_sqrt (sqNorm_affine_pos x),
      div_nonneg zero_le_one (Real.sqrt_nonneg _)⟩,
    (mem_interior_iff _).2 (div_pos one_pos (Real.sqrt_pos.2 (sqNorm_affine_pos x)))⟩
  left_inv w := by
    have h0 : 0 < w.1.1 0 := (mem_interior_iff _).1 w.2
    have hn : w.1.1 0 ^ 2 + w.1.1 1 ^ 2 + w.1.1 2 ^ 2 + w.1.1 3 ^ 2 = 1 := w.1.2.1
    have hs : Real.sqrt (sqNorm ![1, w.1.1 1 / w.1.1 0, w.1.1 2 / w.1.1 0, w.1.1 3 / w.1.1 0]) =
        1 / w.1.1 0 := by
      rw [Real.sqrt_eq_iff_eq_sq (by simp [sqNorm]; positivity) (by positivity)]
      simp [sqNorm]
      field_simp
      linarith
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs ⊢
    rw [hs]
    fin_cases i <;> simp <;> field_simp
  right_inv x := by
    have h : 0 < sqNorm ![1, x 0, x 1, x 2] := by simp [sqNorm]; positivity
    have := (Real.sqrt_pos.2 h).ne'
    ext i
    fin_cases i <;> simp <;> field_simp
  continuous_toFun := by
    have hc : ∀ i : Fin 4, Continuous fun w : ↥((𝓡∂ 3).interior Hemisphere) => w.1.1 i :=
      fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hne : ∀ w : ↥((𝓡∂ 3).interior Hemisphere), w.1.1 0 ≠ 0 :=
      fun w => ((mem_interior_iff _).1 w.2).ne'
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hc 1).div (hc 0) hne
    · exact (hc 2).div (hc 0) hne
    · exact (hc 3).div (hc 0) hne
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    refine Continuous.div ?_ (Real.continuous_sqrt.comp (by simp [sqNorm]; fun_prop)) fun x => ?_
    · fin_cases i <;> simp <;> fun_prop
    · exact (Real.sqrt_pos.2 (by simp [sqNorm]; positivity)).ne'

/-- The interior of the ball as hyperbolic space. -/
def hyperbolicStructure : CompleteStructure ↥((𝓡∂ 3).interior Hemisphere) where
  Γ := ⊥
  free _ hg _ _ := Subgroup.mem_bot.1 hg
  properlyDiscontinuous _ _ := (Set.finite_singleton 1).subset fun _ hg => Subgroup.mem_bot.1 hg.1
  homeomorph := (centralProjection.trans CoordinateModels.logChartHomeomorph).trans
    CoordinateModels.botQuotient

theorem proj_eq (p : UpperHalfSpace) : hyperbolicStructure.proj p =
    centralProjection.symm (CoordinateModels.logChartHomeomorph.symm p) := rfl

theorem mem_truncated {x : Fin 4 → ℝ} (h : x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3) :
    x ∈ truncatedTetrahedron fun a : Fin 4 => a = 0 :=
  ⟨h.1, fun a _ => (h.2 a).le⟩

theorem homeo_mem_interior (t : Fin 2)
    (x : {x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3}) :
    triangulation.homeo (Quot.mk _ ⟨t, ⟨x.1, mem_truncated x.2⟩⟩) ∈
      (𝓡∂ 3).interior Hemisphere := by
  rw [mem_interior_iff]
  show (0 : ℝ) < (spaceHomeo trunc_eq gluesFaces
    (Quot.mk Identified ⟨t, ⟨x.1, mem_truncated x.2⟩⟩)).1 0
  refine lt_of_le_of_ne (spaceHomeo trunc_eq gluesFaces
    (Quot.mk Identified ⟨t, ⟨x.1, mem_truncated x.2⟩⟩)).2.2 fun h => ?_
  have := (spaceHomeo_zero_eq_zero_iff trunc_eq gluesFaces ⟨t, ⟨x.1, mem_truncated x.2⟩⟩).1 h.symm
  exact absurd this (x.2.2 0).ne

/-- The lift of the tetrahedron `t`, less its corners. -/
def liftMap (t : Fin 2) :
    C({x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3}, UpperHalfSpace) where
  toFun x := CoordinateModels.logChartHomeomorph
    (centralProjection ⟨_, homeo_mem_interior t x⟩)
  continuous_toFun := by
    refine CoordinateModels.logChartHomeomorph.continuous.comp (centralProjection.continuous.comp
      (Continuous.subtype_mk (triangulation.homeo.continuous.comp (continuous_quot_mk.comp ?_)) _))
    exact continuous_sigmaMk.comp (Continuous.subtype_mk continuous_subtype_val _)

theorem proj_liftMap (t : Fin 2)
    (x : {x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3}) :
    (hyperbolicStructure.proj (liftMap t x) : Hemisphere) =
      triangulation.homeo (Quot.mk _ ⟨t, ⟨x.1, mem_truncated x.2⟩⟩) := by
  rw [proj_eq]
  simp [liftMap]

/-- A lift is determined by its projection. -/
theorem eq_of_proj_eq {p q : UpperHalfSpace}
    (h : (hyperbolicStructure.proj p : Hemisphere) = hyperbolicStructure.proj q) : p = q := by
  have := Subtype.ext h
  rw [proj_eq, proj_eq] at this
  exact CoordinateModels.logChartHomeomorph.symm.injective (centralProjection.symm.injective this)

theorem liftMap_eq {t t' : Fin 2}
    (x y : {x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3})
    (h : t ≠ t') {b : Fin 4} (hb : x.1 b = 0) (hy : y.1 = x.1) :
    liftMap t' y = liftMap t x := by
  obtain rfl : y = x := Subtype.ext hy
  refine eq_of_proj_eq ?_
  rw [proj_liftMap, proj_liftMap]
  have hG := (gluesFaces ⟨t', ⟨y.1, mem_truncated y.2⟩⟩ ⟨t, ⟨y.1, mem_truncated y.2⟩⟩).2
    ⟨rfl, h.symm, b, hb⟩
  rcases hG with hG | hG
  · exact congrArg _ (Quot.sound hG)
  · exact congrArg _ (Quot.sound hG).symm

/-- Near a point away from the truncation triangle of the vertex `0` the lift tends to a point of
hyperbolic space. -/
theorem exists_tendsto_liftMap (t : Fin 2) {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    (h0 : y 0 < 2 / 3) : ∃ p, Filter.Tendsto (liftMap t)
      (Filter.comap Subtype.val (nhds y)) (nhds p) := by
  let Z := {x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ x 0 < 2 / 3}
  have hZ : ∀ x : Z, x.1 ∈ truncatedTetrahedron fun a : Fin 4 => a = 0 := fun x =>
    ⟨x.2.1, fun a ha => ha ▸ x.2.2.le⟩
  have hint : ∀ x : Z, spaceHomeo trunc_eq gluesFaces (Quot.mk Identified ⟨t, ⟨x.1, hZ x⟩⟩) ∈
      (𝓡∂ 3).interior Hemisphere := fun x => by
    rw [mem_interior_iff]
    refine lt_of_le_of_ne (spaceHomeo trunc_eq gluesFaces
      (Quot.mk Identified ⟨t, ⟨x.1, hZ x⟩⟩)).2.2 fun h => ?_
    exact absurd ((spaceHomeo_zero_eq_zero_iff trunc_eq gluesFaces _).1 h.symm) x.2.2.ne
  let F : Z → UpperHalfSpace := fun x => CoordinateModels.logChartHomeomorph
    (centralProjection ⟨_, hint x⟩)
  have hF : Continuous F := CoordinateModels.logChartHomeomorph.continuous.comp
    (centralProjection.continuous.comp (Continuous.subtype_mk
      ((spaceHomeo trunc_eq gluesFaces).continuous.comp (continuous_quot_mk.comp
        (continuous_sigmaMk.comp (Continuous.subtype_mk continuous_subtype_val _)))) _))
  let j : {x : Fin 4 → ℝ | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, x a < 2 / 3} → Z :=
    fun x => ⟨x.1, x.2.1, x.2.2 0⟩
  refine ⟨F ⟨y, hy, h0⟩, ?_⟩
  show Filter.Tendsto (F ∘ j) _ _
  refine (hF.tendsto _).comp ?_
  rw [tendsto_subtype_rng]
  exact Filter.tendsto_comap

/-! ### Tetrahedra at infinity -/

open Complex OnePoint

/-- The vertices `0, 1, i, ∞`. -/
def simplex : Fin 4 → OnePoint ℂ :=
  ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((I : ℂ) : OnePoint ℂ), ∞]

/-- The vertices `1, 0, -i, ∞`, of the reflection of the tetrahedron `0, 1, i, ∞`. -/
def reflected : Fin 4 → OnePoint ℂ :=
  ![((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ((-I : ℂ) : OnePoint ℂ), ∞]

/-- The vertices `0, 1, 2, ∞` of a flat tetrahedron. -/
def flat : Fin 4 → OnePoint ℂ :=
  ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ), ∞]

theorem positive_values : IsPositiveTetrahedron simplex ∧ IsPositiveTetrahedron reflected ∧
    ¬IsPositiveTetrahedron (simplex ∘ Equiv.swap 0 1) ∧ ¬IsPositiveTetrahedron flat := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [IsPositiveTetrahedron, simplex, reflected, flat, Matrix.det_fin_three, kleinPoint,
      idealPointMatrix, Equiv.swap_apply_def]

theorem mem_range_values : ((-I : ℂ) : OnePoint ℂ) ∉ Set.range simplex ∧
    ((I : ℂ) : OnePoint ℂ) ∉ Set.range reflected ∧
    ((I : ℂ) : OnePoint ℂ) ∉ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞} :
      Set (OnePoint ℂ)) := by
  simp [simplex, reflected, Complex.ext_iff]
  norm_num

theorem kleinPoint_simplex : kleinPoint ∘ simplex =
    ![![0, 0, -1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
  funext a
  fin_cases a <;> ext j <;> fin_cases j <;> simp [simplex, kleinPoint, idealPointMatrix] <;>
    norm_num

theorem kleinPoint_reflected : kleinPoint ∘ reflected =
    ![![1, 0, 0], ![0, 0, -1], ![0, -1, 0], ![0, 0, 1]] := by
  funext a
  fin_cases a <;> ext j <;> fin_cases j <;> simp [reflected, kleinPoint, idealPointMatrix] <;>
    norm_num

/-- A tetrahedron at infinity with independent vertices is triangulated by itself. -/
theorem isRegular_range {w : Fin 4 → OnePoint ℂ} {R : Set (Set (Fin 3 → ℝ))}
    (hw : AffineIndependent ℝ (kleinPoint ∘ w)) (hR : R = {kleinPoint '' Set.range w}) :
    Geometry.IsRegularTriangulation (kleinPoint '' Set.range w) R := by
  have hA := hw.range
  subst hR
  rw [← Set.range_comp]
  have key : ∀ F, Geometry.IsLowerFacet (Set.range (kleinPoint ∘ w)) 0 F ↔
      F = Set.range (kleinPoint ∘ w) := by
    intro F
    constructor
    · rintro ⟨f, -, rfl, hF⟩
      refine Set.ext fun p => ⟨fun h => h.1, fun hp => ⟨hp, ?_⟩⟩
      by_contra hfp
      refine hA.notMem_affineSpan_sdiff ⟨p, hp⟩ Set.univ (affineSpan_mono ℝ ?_
        (hF ▸ subset_affineSpan ℝ _ hp))
      rintro q ⟨hq, hfq⟩
      exact ⟨⟨q, hq⟩, ⟨Set.mem_univ _, fun h => hfp (by
        have e : q = p := congrArg Subtype.val h
        exact e ▸ hfq)⟩, rfl⟩
    · rintro rfl
      exact ⟨AffineMap.const ℝ _ 0, fun p _ => le_refl _, by ext; simp, rfl⟩
  exact ⟨Set.finite_range _, 0, fun F hF => (key F).1 hF ▸ hA,
    Set.ext fun F => (key F).symm⟩

theorem affineIndependent_values :
    AffineIndependent ℝ (kleinPoint ∘ simplex) ∧ AffineIndependent ℝ (kleinPoint ∘ reflected) := by
  rw [kleinPoint_simplex, kleinPoint_reflected]
  constructor <;>
  · rw [affineIndependent_iff_of_fintype]
    intro w hw hv
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
    simp only [Fin.sum_univ_four] at hw
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp [Fin.sum_univ_four] at h0 h1 h2
    intro a
    fin_cases a <;> simp <;> linarith

/-- The five vertices of two adjacent tetrahedra, with heights above their common face, are
triangulated by the two. -/
theorem isRegular_pair : Geometry.IsRegularTriangulation
    (kleinPoint '' (Set.range simplex ∪ Set.range reflected))
    {kleinPoint '' Set.range simplex, kleinPoint '' Set.range reflected} := by
  let A : Set (Fin 3 → ℝ) := kleinPoint '' (Set.range simplex ∪ Set.range reflected)
  have hA : A = {![0, 0, -1], ![1, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, -1, 0]} := by
    simp only [A, Set.image_union, ← Set.range_comp, kleinPoint_simplex, kleinPoint_reflected]
    ext p
    simp
    tauto
  have hS : kleinPoint '' Set.range simplex =
      {![0, 0, -1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by
    rw [← Set.range_comp, kleinPoint_simplex]
    ext p
    simp
    tauto
  have hR : kleinPoint '' Set.range reflected =
      {![1, 0, 0], ![0, 0, -1], ![0, -1, 0], ![0, 0, 1]} := by
    rw [← Set.range_comp, kleinPoint_reflected]
    ext p
    simp
    tauto
  have hspanA : affineSpan ℝ A = ⊤ := by
    refine eq_top_iff.2 fun x _ => affineSpan_mono ℝ (Set.image_mono Set.subset_union_left) ?_
    rw [← Set.range_comp,
      affineIndependent_values.1.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)]
    trivial
  let h : (Fin 3 → ℝ) → ℝ := fun p => |p 1|
  let π : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).toAffineMap
  have hupS : Geometry.IsLowerFacet A h (kleinPoint '' Set.range simplex) := by
    refine ⟨π, fun p _ => le_abs_self _, ?_, ?_⟩
    · rw [hS, hA]
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp [π, h]
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hp⟩ <;> simp [π, h] at hp ⊢
        norm_num at hp
    · rw [hspanA, ← Set.range_comp]
      exact affineIndependent_values.1.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
  have hupR : Geometry.IsLowerFacet A h (kleinPoint '' Set.range reflected) := by
    refine ⟨-π, fun p _ => neg_le_abs _, ?_, ?_⟩
    · rw [hR, hA]
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp [π, h]
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hp⟩ <;> simp [π, h] at hp ⊢
        norm_num at hp
    · rw [hspanA, ← Set.range_comp]
      exact affineIndependent_values.2.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
  have honly : ∀ F, Geometry.IsLowerFacet A h F →
      F = kleinPoint '' Set.range simplex ∨ F = kleinPoint '' Set.range reflected := by
    rintro F ⟨f, hle, hF, hspan⟩
    -- a facet misses no vertex of the common face, and holds one of the apexes
    have hg : ∀ (a b c d : ℝ), (∀ p ∈ F, a * p 0 + b * p 1 + c * p 2 = d) →
        a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c d hz
      let g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
        (a • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
          b • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
          c • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).toAffineMap
      have : g = AffineMap.const ℝ _ d := AffineMap.ext_on (hspan.trans hspanA) fun p hp => by
        simpa [g] using hz p hp
      have e : ∀ p, g p = d := fun p => by rw [this]; rfl
      have e0 := e 0
      have e1 := e ![1, 0, 0]
      have e2 := e ![0, 1, 0]
      have e3 := e ![0, 0, 1]
      simp [g] at e0 e1 e2 e3
      exact ⟨by linarith, by linarith, by linarith⟩
    have l₁ := hle ![0, 0, -1] (by rw [hA]; simp)
    have l₂ := hle ![1, 0, 0] (by rw [hA]; simp)
    have l₃ := hle ![0, 0, 1] (by rw [hA]; simp)
    have l₄ := hle ![0, 1, 0] (by rw [hA]; simp)
    have l₅ := hle ![0, -1, 0] (by rw [hA]; simp)
    have hmem : ∀ p, p ∈ F ↔ p ∈ A ∧ f p = h p := fun p => by rw [hF]; rfl
    have hlin : ∀ p, f p = f.linear p + f 0 := fun p => by
      simpa using f.map_vadd 0 p
    have hdec : ∀ p : Fin 3 → ℝ, f p = p 0 * f.linear ![1, 0, 0] + p 1 * f.linear ![0, 1, 0] +
        p 2 * f.linear ![0, 0, 1] + f 0 := fun p => by
      rw [hlin]
      congr 1
      rw [← smul_eq_mul, ← smul_eq_mul, ← smul_eq_mul, ← _root_.map_smul, ← _root_.map_smul,
          ← _root_.map_smul,
        ← map_add, ← map_add]
      congr 1
      ext i
      fin_cases i <;> simp
    rw [hdec] at l₁ l₂ l₃ l₄ l₅
    simp [h] at l₁ l₂ l₃ l₄ l₅
    set a := f.linear ![1, 0, 0]
    set b := f.linear ![0, 1, 0]
    set c := f.linear ![0, 0, 1]
    set e := f 0
    have hnot : ¬(b + e = 1 ∧ -b + e = 1) := fun ⟨_, _⟩ => by linarith
    have cases5 : ∀ p ∈ F, p = ![0, 0, -1] ∧ -c + e = 0 ∨ p = ![1, 0, 0] ∧ a + e = 0 ∨
        p = ![0, 0, 1] ∧ c + e = 0 ∨ p = ![0, 1, 0] ∧ b + e = 1 ∨
        p = ![0, -1, 0] ∧ -b + e = 1 := by
      intro p hp
      obtain ⟨hp, he⟩ := (hmem p).1 hp
      rw [hA] at hp
      rw [hdec] at he
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [h] at he
      · exact Or.inl ⟨rfl, by linarith⟩
      · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by linarith⟩)))
    have apex : b + e = 1 ∨ -b + e = 1 := by
      by_contra hc
      push Not at hc
      have := (hg 0 1 0 0 fun p hp => by
        rcases cases5 p hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
          simp <;> tauto).2.1
      exact one_ne_zero this
    have h₁ : -c + e = 0 := by
      by_contra hc
      rcases apex with ha | ha
      · have := (hg 1 1 1 1 fun p hp => by
          rcases cases5 p hp with ⟨rfl, h'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h'⟩ <;>
            simp <;> tauto).1
        exact one_ne_zero this
      · have := (hg 1 (-1) 1 1 fun p hp => by
          rcases cases5 p hp with ⟨rfl, h'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h'⟩ | ⟨rfl, _⟩ <;>
            simp <;> tauto).1
        exact one_ne_zero this
    have h₂ : a + e = 0 := by
      by_contra hc
      rcases apex with ha | ha
      · have := (hg 1 0 0 0 fun p hp => by
          rcases cases5 p hp with ⟨rfl, _⟩ | ⟨rfl, h'⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h'⟩ <;>
            simp <;> tauto).1
        exact one_ne_zero this
      · have := (hg 1 0 0 0 fun p hp => by
          rcases cases5 p hp with ⟨rfl, _⟩ | ⟨rfl, h'⟩ | ⟨rfl, _⟩ | ⟨rfl, h'⟩ | ⟨rfl, _⟩ <;>
            simp <;> tauto).1
        exact one_ne_zero this
    have h₃ : c + e = 0 := by
      by_contra hc
      rcases apex with ha | ha
      · have := (hg 1 1 (-1) 1 fun p hp => by
          rcases cases5 p hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h'⟩ | ⟨rfl, _⟩ | ⟨rfl, h'⟩ <;>
            simp <;> tauto).1
        exact one_ne_zero this
      · have := (hg 1 (-1) (-1) 1 fun p hp => by
          rcases cases5 p hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, _⟩ <;>
            simp <;> tauto).1
        exact one_ne_zero this
    rcases apex with ha | ha
    · left
      rw [hS]
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hp => ?_, fun hp => (hmem p).2 ?_⟩
      · rcases cases5 p hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h'⟩ <;>
          simp <;> tauto
      · rw [hA, hdec]
        rcases hp with rfl | rfl | rfl | rfl <;> simp [h] <;> linarith
    · right
      rw [hR]
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hp => ?_, fun hp => (hmem p).2 ?_⟩
      · rcases cases5 p hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h'⟩ | ⟨rfl, _⟩ <;>
          simp <;> tauto
      · rw [hA, hdec]
        rcases hp with rfl | rfl | rfl | rfl <;> simp [h] <;> linarith
  refine ⟨Set.toFinite _, h, fun F hF => ?_, Set.ext fun F => ⟨fun hF => ?_, honly F⟩⟩
  · rcases honly F hF with rfl | rfl <;> rw [← Set.range_comp]
    exacts [affineIndependent_values.1.range, affineIndependent_values.2.range]
  · rcases hF with rfl | rfl
    exacts [hupS, hupR]

/-- Every regular triangulation of the tetrahedron `0, 1, i, ∞` has a member. -/
theorem not_isRegular_empty :
    ¬Geometry.IsRegularTriangulation (kleinPoint '' Set.range simplex) ∅ := by
  rintro ⟨-, h, -, hR⟩
  let c : ℝ := (h ![0, 0, 1] + h ![0, 0, -1]) / 2
  let f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
    ((h ![1, 0, 0] - c) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
      (h ![0, 1, 0] - c) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
      ((h ![0, 0, 1] - h ![0, 0, -1]) / 2) •
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).toAffineMap +
      AffineMap.const ℝ _ c
  have hf : ∀ p ∈ kleinPoint '' Set.range simplex, f p = h p := by
    rw [← Set.range_comp, kleinPoint_simplex]
    rintro _ ⟨a, rfl⟩
    fin_cases a <;> simp [f, c] <;> ring
  have hF : Geometry.IsLowerFacet (kleinPoint '' Set.range simplex) h
      (kleinPoint '' Set.range simplex) := by
    refine ⟨f, fun p hp => (hf p hp).le, (Set.sep_eq_self_iff_mem_true.2 hf).symm, rfl⟩
  exact hR.symm.subset hF

end TuraevViro.GluedTetrahedra.DoubledBall

end
