/-
A box cut into four cells, two of them along a wavy surface.
-/
import Canon.Models.ChainFactorization.BlobGluing.Basic
import Canon.Lemmas.BlobComplex.CircleGluing
import Canon.Lemmas.TopManifold.Closed
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A ball decomposition of a box into four cells

A slab is the part of space over an interval of the first coordinate between the graphs of two
functions of the third.  The box `[-1, 1] × [-1, 1] × [0, 1]` is obtained from four slabs in two
steps: first each half `x ≥ 0`, `x ≤ 0` from its upper and lower cell, the second half cut along
the graph of `z ↦ exp (-1 / z²) sin (1 / z)`, then the box from the halves.
-/

open Set Topology

noncomputable section

namespace ChainFactorization.BlobGluing

open BlobComplex

/-- The square. -/
abbrev square : Manifold 2 := ManifoldSanity.interval.prodInterval

/-- The cube. -/
abbrev cube : Manifold 3 := square.prodInterval

/-- A point of the cube with a first coordinate at an end is a boundary point. -/
theorem mem_boundary_cube {s t u : unitInterval} (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) :
    (((s, t), u) : cube) ∈ cube.boundarySet := by
  have h₂ := TopManifold.IsTopologicalManifold.boundary_prod_unitInterval
    (k := 2) square.isTopologicalManifold
  have h₁ := TopManifold.IsTopologicalManifold.boundary_prod_unitInterval
    (k := 1) ManifoldSanity.interval.isTopologicalManifold
  refine h₂.symm.subset (Or.inl (h₁.symm.subset ?_))
  rcases h with h | h | h | h
  · exact Or.inl (TopManifold.boundary_unitInterval.symm.subset (by simp [h]))
  · exact Or.inl (TopManifold.boundary_unitInterval.symm.subset (by simp [h]))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The cube is a ball. -/
theorem isBall_cube : cube.IsBall := by
  let e : (unitInterval × unitInterval) × unitInterval ≃ₜ (Fin 3 → unitInterval) :=
    { toFun := fun q => ![q.1.1, q.1.2, q.2]
      invFun := fun c => ((c 0, c 1), c 2)
      left_inv := fun q => rfl
      right_inv := fun c => by ext i; fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcont (i : Fin 3) : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y i :=
    PiLp.continuous_apply 2 _ i
  let s : Set (EuclideanSpace ℝ (Fin 3)) := {y | ∀ i, y i ∈ Icc (0 : ℝ) 1}
  let c : (Fin 3 → unitInterval) ≃ₜ s :=
    { toFun := fun c => ⟨WithLp.toLp 2 fun i => (c i : ℝ), fun i => (c i).2⟩
      invFun := fun y i => ⟨y.1 i, y.2 i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i))).subtype_mk _
      continuous_invFun := continuous_pi fun i =>
        ((hcont i).comp continuous_subtype_val).subtype_mk _ }
  have hk : IsCompact s := isCompact_iff_compactSpace.2 c.compactSpace
  have hc : Convex ℝ s := by
    intro y hy z hz a b ha hb hab i
    show (a • y + b • z) i ∈ Icc (0 : ℝ) 1
    simp only [PiLp.add_apply, PiLp.smul_apply]
    exact convex_Icc (0 : ℝ) 1 (hy i) (hz i) ha hb hab
  have hn : (interior s).Nonempty := by
    refine ⟨WithLp.toLp 2 fun _ => 1 / 2, mem_interior.2
      ⟨⋂ i : Fin 3, {y : EuclideanSpace ℝ (Fin 3) | y i ∈ Ioo (0 : ℝ) 1}, ?_, ?_, ?_⟩⟩
    · intro y hy i
      exact Ioo_subset_Icc_self (mem_iInter.1 hy i)
    · exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (hcont i)
    · refine mem_iInter.2 fun i => ?_
      show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
      constructor <;> norm_num
  obtain ⟨h, -, h₂, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hn hk.isBounded
  rw [hk.isClosed.closure_eq] at h₂
  exact ⟨((e.trans c).trans (h.image s)).trans (Homeomorph.setCongr h₂)⟩

/-- The data of a slab: an interval and two ordered graphs over `ℝ`. -/
structure SlabShape where
  /-- Left end. -/
  a : ℝ
  /-- Right end. -/
  b : ℝ
  /-- The lower graph. -/
  lo : C(ℝ, ℝ)
  /-- The upper graph. -/
  hi : C(ℝ, ℝ)
  a_lt_b : a < b
  lo_lt_hi : ∀ z, lo z < hi z

namespace SlabShape

variable (S : SlabShape)

/-- The points of a slab. -/
def points : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc S.a S.b ∧ p.2.1 ∈ Icc (S.lo p.2.2) (S.hi p.2.2) ∧ p.2.2 ∈ Icc (0 : ℝ) 1}

theorem sub_pos (z : ℝ) : 0 < S.hi z - S.lo z := _root_.sub_pos.2 (S.lo_lt_hi z)

/-- A slab is a cube in the coordinates given by its ends and its two graphs. -/
def toCube : S.points ≃ₜ (unitInterval × unitInterval) × unitInterval where
  toFun p := ((⟨(p.1.1 - S.a) / (S.b - S.a),
      div_nonneg (by linarith [p.2.1.1]) (by linarith [S.a_lt_b]),
      (div_le_one (_root_.sub_pos.2 S.a_lt_b)).2 (by linarith [p.2.1.2])⟩,
    ⟨(p.1.2.1 - S.lo p.1.2.2) / (S.hi p.1.2.2 - S.lo p.1.2.2),
      div_nonneg (by linarith [p.2.2.1.1]) (S.sub_pos _).le,
      (div_le_one (S.sub_pos _)).2 (by linarith [p.2.2.1.2])⟩), ⟨p.1.2.2, p.2.2.2⟩)
  invFun q := ⟨(S.a + (S.b - S.a) * q.1.1,
      S.lo q.2 + (S.hi q.2 - S.lo q.2) * q.1.2, q.2),
    ⟨by nlinarith [q.1.1.2.1, S.a_lt_b], by nlinarith [q.1.1.2.2, S.a_lt_b]⟩,
    ⟨by show _ ≤ S.lo q.2 + (S.hi q.2 - S.lo q.2) * q.1.2
        nlinarith [q.1.2.2.1, S.sub_pos q.2],
      by show S.lo q.2 + (S.hi q.2 - S.lo q.2) * q.1.2 ≤ _
         nlinarith [q.1.2.2.2, S.sub_pos q.2]⟩, q.2.2⟩
  left_inv p := by
    have h₁ := (_root_.sub_pos.2 S.a_lt_b).ne'
    have h₂ := (S.sub_pos p.1.2.2).ne'
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show S.a + (S.b - S.a) * ((p.1.1 - S.a) / (S.b - S.a)) = p.1.1
      field_simp
      ring
    · show S.lo p.1.2.2 + (S.hi p.1.2.2 - S.lo p.1.2.2) *
        ((p.1.2.1 - S.lo p.1.2.2) / (S.hi p.1.2.2 - S.lo p.1.2.2)) = p.1.2.1
      field_simp
      ring
  right_inv q := by
    have h₁ := (_root_.sub_pos.2 S.a_lt_b).ne'
    have h₂ := (S.sub_pos q.2).ne'
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) rfl
    · show (S.a + (S.b - S.a) * q.1.1 - S.a) / (S.b - S.a) = q.1.1
      field_simp
      ring
    · show (S.lo q.2 + (S.hi q.2 - S.lo q.2) * q.1.2 - S.lo q.2) /
        (S.hi q.2 - S.lo q.2) = q.1.2
      field_simp
      ring
  continuous_toFun := by
    have h : ∀ p : S.points, S.hi p.1.2.2 - S.lo p.1.2.2 ≠ 0 := fun p => (S.sub_pos _).ne'
    fun_prop (disch := assumption)
  continuous_invFun := by fun_prop

/-- A slab, as a manifold. -/
def manifold : Manifold 3 where
  carrier := S.points
  compactSpace := S.toCube.symm.compactSpace
  isTopologicalManifold := cube.isTopologicalManifold.of_homeomorph S.toCube.symm

/-- The homeomorphism of a slab with the cube. -/
def equiv : S.manifold ≃ₜ cube := S.toCube

theorem isBall : S.manifold.IsBall :=
  ⟨S.equiv.trans isBall_cube.some⟩

/-- A face of a slab, parametrised by the square. -/
def face (i : C(square, cube)) (h : ∀ p, i p ∈ cube.boundarySet) :
    C(square, S.manifold.boundary) :=
  ⟨fun p => ⟨S.equiv.symm (i p),
      (Manifold.image_boundarySet S.equiv.symm).subset (mem_image_of_mem _ (h p))⟩,
    (S.equiv.symm.continuous.comp i.continuous).subtype_mk _⟩

theorem face_injective (i : C(square, cube)) (h) (hi : Function.Injective i) :
    Function.Injective (S.face i h) := fun _ _ e =>
  hi (S.equiv.symm.injective (congrArg Subtype.val e))

/-- An inclusion of slabs. -/
def incl {T : SlabShape} (h : S.points ⊆ T.points) : C(S.manifold, T.manifold) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

theorem incl_injective {S T : SlabShape} (h : S.points ⊆ T.points) :
    Function.Injective (S.incl h) :=
  Set.inclusion_injective h

end SlabShape

/-- The faces of the cube on which the first, or the second, coordinate is fixed. -/
def firstFace (s : unitInterval) : C(square, cube) :=
  ⟨fun p : unitInterval × unitInterval => (((s, p.1), p.2) : (_ × _) × _), by fun_prop⟩

/-- The face on which the second coordinate is fixed. -/
def secondFace (t : unitInterval) : C(square, cube) :=
  ⟨fun p : unitInterval × unitInterval => (((p.1, t), p.2) : (_ × _) × _), by fun_prop⟩

theorem firstFace_injective (s : unitInterval) : Function.Injective (firstFace s) := fun _ _ h =>
  Prod.ext (congrArg (fun q : (unitInterval × unitInterval) × unitInterval => q.1.2) h)
    (congrArg (fun q : (unitInterval × unitInterval) × unitInterval => q.2) h)

theorem secondFace_injective (t : unitInterval) : Function.Injective (secondFace t) := fun _ _ h =>
  Prod.ext (congrArg (fun q : (unitInterval × unitInterval) × unitInterval => q.1.1) h)
    (congrArg (fun q : (unitInterval × unitInterval) × unitInterval => q.2) h)

/-- An upper and a lower slab with a common graph glue to their union. -/
def glueVertical {a b : ℝ} (hab : a < b) (f g h : C(ℝ, ℝ)) (hfg : ∀ z, f z < g z)
    (hgh : ∀ z, g z < h z) :
    Gluing ((SlabShape.mk a b g h hab hgh).manifold.sum (SlabShape.mk a b f g hab hfg).manifold)
      (SlabShape.mk a b f h hab fun z => (hfg z).trans (hgh z)).manifold :=
  let U := SlabShape.mk a b g h hab hgh
  let L := SlabShape.mk a b f g hab hfg
  union (U.incl fun _ hp => ⟨hp.1, ⟨(hfg _).le.trans hp.2.1.1, hp.2.1.2⟩, hp.2.2⟩)
    (L.incl fun _ hp => ⟨hp.1, ⟨hp.2.1.1, hp.2.1.2.trans (hgh _).le⟩, hp.2.2⟩)
    (SlabShape.incl_injective _) (SlabShape.incl_injective _)
    (fun w => (le_total (g w.1.2.2) w.1.2.1).elim
      (fun hw => Or.inl ⟨⟨w.1, w.2.1, ⟨hw, w.2.2.1.2⟩, w.2.2.2⟩, rfl⟩)
      fun hw => Or.inr ⟨⟨w.1, w.2.1, ⟨w.2.2.1.1, hw⟩, w.2.2.2⟩, rfl⟩)
    (U.face (secondFace 0) fun _ => mem_boundary_cube (by tauto))
    (L.face (secondFace 1) fun _ => mem_boundary_cube (by tauto))
    (U.face_injective _ _ (secondFace_injective 0)) (L.face_injective _ _ (secondFace_injective 1))
    (fun p => Subtype.ext (Prod.ext rfl (Prod.ext (by
      show g _ + (h _ - g _) * (0 : ℝ) = f _ + (g _ - f _) * (1 : ℝ)
      ring_nf
      rfl) rfl)))
    fun x y e => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      obtain rfl : x = y := congrArg (fun w : Subtype _ => w.1) e
      have hg : x.2.1 = g x.2.2 := le_antisymm hy.2.1.2 hx.2.1.1
      refine ⟨((U.toCube ⟨x, hx⟩).1.1, (U.toCube ⟨x, hx⟩).2), U.equiv.eq_symm_apply.2 ?_,
        L.equiv.eq_symm_apply.2 ?_⟩
      · exact Prod.ext (Prod.ext rfl (Subtype.ext (by
          show (x.2.1 - g x.2.2) / (h x.2.2 - g x.2.2) = 0
          rw [hg, sub_self, zero_div]))) rfl
      · exact Prod.ext (Prod.ext rfl (Subtype.ext (by
          show (x.2.1 - f x.2.2) / (g x.2.2 - f x.2.2) = 1
          rw [hg, div_self (sub_pos.2 (hfg _)).ne']))) rfl

/-- A right and a left slab with the same graphs glue to their union. -/
def glueHorizontal {a b c : ℝ} (hab : a < b) (hbc : b < c) (f g : C(ℝ, ℝ))
    (hfg : ∀ z, f z < g z) :
    Gluing ((SlabShape.mk b c f g hbc hfg).manifold.sum (SlabShape.mk a b f g hab hfg).manifold)
      (SlabShape.mk a c f g (hab.trans hbc) hfg).manifold :=
  let R := SlabShape.mk b c f g hbc hfg
  let L := SlabShape.mk a b f g hab hfg
  union (R.incl fun _ hp => ⟨⟨hab.le.trans hp.1.1, hp.1.2⟩, hp.2⟩)
    (L.incl fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans hbc.le⟩, hp.2⟩)
    (SlabShape.incl_injective _) (SlabShape.incl_injective _)
    (fun w => (le_total b w.1.1).elim
      (fun hw => Or.inl ⟨⟨w.1, ⟨hw, w.2.1.2⟩, w.2.2⟩, rfl⟩)
      fun hw => Or.inr ⟨⟨w.1, ⟨w.2.1.1, hw⟩, w.2.2⟩, rfl⟩)
    (R.face (firstFace 0) fun _ => mem_boundary_cube (by tauto))
    (L.face (firstFace 1) fun _ => mem_boundary_cube (by tauto))
    (R.face_injective _ _ (firstFace_injective 0)) (L.face_injective _ _ (firstFace_injective 1))
    (fun p => Subtype.ext (Prod.ext (by
      show b + (c - b) * (0 : ℝ) = a + (b - a) * (1 : ℝ)
      ring) rfl))
    fun x y e => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      obtain rfl : x = y := congrArg (fun w : Subtype _ => w.1) e
      have hb : x.1 = b := le_antisymm hy.1.2 hx.1.1
      refine ⟨((R.toCube ⟨x, hx⟩).1.2, (R.toCube ⟨x, hx⟩).2), R.equiv.eq_symm_apply.2 ?_,
        L.equiv.eq_symm_apply.2 ?_⟩
      · exact Prod.ext (Prod.ext (Subtype.ext (by
          show (x.1 - b) / (c - b) = 0
          rw [hb, sub_self, zero_div])) rfl) rfl
      · exact Prod.ext (Prod.ext (Subtype.ext (by
          show (x.1 - a) / (b - a) = 1
          rw [hb, div_self (sub_pos.2 hab).ne'])) rfl) rfl

/-- The function `z ↦ exp (-1 / z²) sin (1 / z)`, zero at zero. -/
def wave : C(ℝ, ℝ) where
  toFun z := Real.exp (-(1 / z ^ 2)) * Real.sin (1 / z)
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · have h0 : Real.exp (-(1 / (0 : ℝ) ^ 2)) * Real.sin (1 / 0) = 0 := by simp
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (a := fun z : ℝ => z ^ 2) (fun z => ?_) ?_
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
        rcases eq_or_ne z 0 with rfl | hz
        · simp
        have hz2 : 0 < z ^ 2 := by positivity
        calc Real.exp (-(1 / z ^ 2)) * |Real.sin (1 / z)|
            ≤ Real.exp (-(1 / z ^ 2)) * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = (Real.exp (1 / z ^ 2))⁻¹ := by rw [mul_one, Real.exp_neg]
          _ ≤ (1 / z ^ 2)⁻¹ := by
              gcongr
              linarith [Real.add_one_le_exp (1 / z ^ 2)]
          _ = z ^ 2 := by rw [one_div, inv_inv]
      · simpa using (continuous_pow 2).tendsto (0 : ℝ)
    · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
      fun_prop (disch := assumption)

theorem abs_wave_lt_one (z : ℝ) : |wave z| < 1 := by
  show |Real.exp (-(1 / z ^ 2)) * Real.sin (1 / z)| < 1
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [abs_mul, Real.abs_exp]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)).trans_lt ?_
  exact Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))

/-- The constant graphs at heights `-1`, `0` and `1`. -/
abbrev level (c : ℝ) : C(ℝ, ℝ) := ContinuousMap.const ℝ c

/-- The cell `x ≥ 0`, `y ≥ 0`. -/
def cellA : SlabShape := ⟨0, 1, level 0, level 1, zero_lt_one, fun _ => by simp⟩
/-- The cell `x ≥ 0`, `y ≤ 0`. -/
def cellB : SlabShape := ⟨0, 1, level (-1), level 0, zero_lt_one, fun _ => by simp⟩
/-- The cell `x ≤ 0` above the wave. -/
def cellC : SlabShape :=
  ⟨-1, 0, wave, level 1, by norm_num, fun z => (abs_lt.1 (abs_wave_lt_one z)).2⟩
/-- The cell `x ≤ 0` below the wave. -/
def cellD : SlabShape :=
  ⟨-1, 0, level (-1), wave, by norm_num, fun z => (abs_lt.1 (abs_wave_lt_one z)).1⟩
/-- The half `x ≥ 0` of the box. -/
def halfAB : SlabShape := ⟨0, 1, level (-1), level 1, zero_lt_one, fun _ => by simp⟩
/-- The half `x ≤ 0` of the box. -/
def halfCD : SlabShape := ⟨-1, 0, level (-1), level 1, by norm_num, fun _ => by simp⟩
/-- The whole box. -/
def box : SlabShape := ⟨-1, 1, level (-1), level 1, by norm_num, fun _ => by simp⟩

/-- The four cells. -/
def fourCells : Manifold 3 :=
  (cellA.manifold.sum cellB.manifold).sum (cellC.manifold.sum cellD.manifold)

/-- The two halves. -/
def twoHalves : Manifold 3 := halfAB.manifold.sum halfCD.manifold

/-- Each half is glued from its two cells. -/
def firstStep : Gluing fourCells twoHalves :=
  sum (glueVertical cellA.a_lt_b (level (-1)) (level 0) (level 1) cellB.lo_lt_hi cellA.lo_lt_hi)
    (glueVertical cellC.a_lt_b (level (-1)) wave (level 1) cellD.lo_lt_hi cellC.lo_lt_hi)

/-- The box is glued from its halves. -/
def secondStep : Gluing twoHalves box.manifold :=
  glueHorizontal halfCD.a_lt_b halfAB.a_lt_b (level (-1)) (level 1) box.lo_lt_hi

/-- The decomposition of the box into four cells. -/
def decomposition : GluingSequence fourCells box.manifold :=
  .glue firstStep (.glue secondStep (.homeo (Homeomorph.refl _)))

end ChainFactorization.BlobGluing

end
