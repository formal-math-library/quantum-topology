/-
A triangulated space with a representation of non-abelian image.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# A representation of non-abelian image and its cocycle

The cube cut into six tetrahedra along its diagonal gives, after the translations along two axes
and the translation along the third composed with their exchange, a glued space of six tetrahedra
with one vertex. The coordinates `(z, x - y)` map it to the quotient of the plane by the group of
motions `(a, b) ↦ (a + m, (-1)^m b + n)`, a covering. Lifting paths gives a representation `rho` of
the fundamental group in `PSL(2, ℂ)` whose image is not abelian, and a cocycle in its class.

## Main results

* `SpineCalculus.KleinMonodromy.frame_trans_edge`, `frame_trans_loop`: a frame that edges move by
  the cocycle and loops by `rho`.
* `SpineCalculus.KleinMonodromy.rho_not_commute`: the image of `rho` is not abelian.
-/

noncomputable section

open TuraevViro
open scoped unitInterval Topology

namespace SpineCalculus.KleinMonodromy

/-- The group `PSL(2, ℂ)`. -/
private abbrev G₂ : Type := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ

/-- The motion `(a, b) ↦ (a + shift, (-1)^shift b + rise)` of the plane. -/
@[ext] structure Motion where
  /-- The translation of the first coordinate. -/
  shift : ℤ
  /-- The translation of the second coordinate. -/
  rise : ℤ
  deriving DecidableEq

namespace Motion

/-- Composition of motions. -/
instance : Mul Motion :=
  ⟨fun g h => ⟨g.shift + h.shift, (g.shift.negOnePow : ℤ) * h.rise + g.rise⟩⟩

/-- The trivial motion. -/
instance : One Motion := ⟨⟨0, 0⟩⟩

/-- The inverse motion. -/
instance : Inv Motion := ⟨fun g => ⟨-g.shift, -((g.shift.negOnePow : ℤ) * g.rise)⟩⟩

/-- The product of two motions. -/
theorem mul_def (g h : Motion) :
    g * h = ⟨g.shift + h.shift, (g.shift.negOnePow : ℤ) * h.rise + g.rise⟩ :=
  rfl

/-- The trivial motion. -/
theorem one_def : (1 : Motion) = ⟨0, 0⟩ := rfl

/-- The inverse of a motion. -/
theorem inv_def (g : Motion) : g⁻¹ = ⟨-g.shift, -((g.shift.negOnePow : ℤ) * g.rise)⟩ := rfl

/-- The motions form a group. -/
instance : Group Motion where
  mul_assoc a b c := by
    refine Motion.ext (add_assoc _ _ _) ?_
    show ((a.shift + b.shift).negOnePow : ℤ) * c.rise +
        ((a.shift.negOnePow : ℤ) * b.rise + a.rise) =
      (a.shift.negOnePow : ℤ) * ((b.shift.negOnePow : ℤ) * c.rise + b.rise) + a.rise
    rw [Int.negOnePow_add, Units.val_mul]; ring
  one_mul a := Motion.ext (zero_add _)
    (by show ((0 : ℤ).negOnePow : ℤ) * a.rise + 0 = a.rise; simp)
  mul_one a := Motion.ext (add_zero _)
    (by show (a.shift.negOnePow : ℤ) * 0 + a.rise = a.rise; simp)
  inv_mul_cancel a := Motion.ext (neg_add_cancel _) (by
    show ((-a.shift).negOnePow : ℤ) * a.rise + -((a.shift.negOnePow : ℤ) * a.rise) = 0
    rw [Int.negOnePow_neg]; ring)

/-- Shifts add. -/
theorem mul_shift (g h : Motion) : (g * h).shift = g.shift + h.shift := rfl

/-- The rise of a product. -/
theorem mul_rise (g h : Motion) :
    (g * h).rise = (g.shift.negOnePow : ℤ) * h.rise + g.rise :=
  rfl

/-- A motion moves a point of the plane. -/
instance : SMul Motion (ℝ × ℝ) :=
  ⟨fun g p => (p.1 + g.shift, ((g.shift.negOnePow : ℤ) : ℝ) * p.2 + g.rise)⟩

/-- The action of a motion on the plane. -/
theorem smul_def (g : Motion) (p : ℝ × ℝ) :
    g • p = (p.1 + g.shift, ((g.shift.negOnePow : ℤ) : ℝ) * p.2 + g.rise) :=
  rfl

/-- The motions act on the plane. -/
instance : MulAction Motion (ℝ × ℝ) where
  one_smul p := Prod.ext
    (by show p.1 + ((0 : ℤ) : ℝ) = p.1; simp)
    (by show (((0 : ℤ).negOnePow : ℤ) : ℝ) * p.2 + ((0 : ℤ) : ℝ) = p.2; simp)
  mul_smul g h p := Prod.ext
    (by simp only [smul_def, mul_shift]; push_cast; ring)
    (by simp only [smul_def, mul_shift, mul_rise, Int.negOnePow_add, Units.val_mul]
        push_cast; ring)

/-- Each motion is continuous. -/
instance : ContinuousConstSMul Motion (ℝ × ℝ) :=
  ⟨fun g => by simp only [smul_def]; fun_prop⟩

/-- The motion as a matrix `!![I^m, n I^(-m); 0, I^(-m)]` acting by `z ↦ (-1)^m z + n`. -/
def toSL (g : Motion) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![Complex.I ^ g.shift, g.rise * Complex.I ^ (-g.shift); 0, Complex.I ^ (-g.shift)], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← zpow_add₀ Complex.I_ne_zero, add_neg_cancel,
      zpow_zero]⟩

/-- The homomorphism of the motions to `PSL(2, ℂ)`. -/
def toPSL : Motion →* G₂ :=
  (QuotientGroup.mk' _).comp <| MonoidHom.mk' toSL fun g h => by
    have e : ∀ m : ℤ, Complex.I ^ m = ((m.negOnePow : ℤ) : ℂ) * Complex.I ^ (-m) := fun m => by
      have : ((m.negOnePow : ℤ) : ℂ) = Complex.I ^ (2 * m) := by
        rw [Int.cast_negOnePow, zpow_mul]; norm_num [Complex.I_sq]
      rw [this, ← zpow_add₀ Complex.I_ne_zero]; congr 1; ring
    refine Subtype.ext ?_
    show _ = (toSL g).1 * (toSL h).1
    have z : ∀ a b : ℤ, Complex.I ^ (a + b) = Complex.I ^ a * Complex.I ^ b :=
      zpow_add₀ Complex.I_ne_zero
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toSL, mul_shift, mul_rise,
        Matrix.mul_apply, Fin.sum_univ_two, z,
      neg_add_rev]
    · have e := e g.shift
      simp [zpow_neg] at e
      linear_combination (-(h.rise : ℂ) * (Complex.I ^ h.shift)⁻¹) * e
    · ring

/-- Two motions with different images in `PSL(2, ℂ)`. -/
theorem toPSL_ne : toPSL ⟨1, -1⟩ ≠ toPSL ⟨1, 1⟩ := by
  intro h
  have hmem : (toSL ⟨1, -1⟩)⁻¹ * toSL ⟨1, 1⟩ ∈
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℂ) := QuotientGroup.eq.1 h
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hmem
  have := congrFun (congrFun hr 0) 1
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv] at this
  simp [toSL, Matrix.adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two] at this
  norm_num at this

end Motion

/-- The quotient of the plane by the motions. -/
abbrev Klein : Type := Quotient (MulAction.orbitRel Motion (ℝ × ℝ))

/-- The projection of the plane. -/
def proj (p : ℝ × ℝ) : Klein := Quotient.mk _ p

/-- The projection of the plane is a quotient covering. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap proj Motion where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    refine ⟨Metric.ball e (1 / 4), Metric.ball_mem_nhds e (by norm_num), ?_⟩
    rintro g ⟨-, ⟨p, hp, rfl⟩, hq⟩
    simp only [Metric.mem_ball, Prod.dist_eq, Motion.smul_def, Real.dist_eq, max_lt_iff,
      abs_lt] at hp hq
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hq
    have hm : g.shift = 0 := by
      have h1 : (g.shift : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < g.shift := by linarith
      norm_cast at h1 h2
      omega
    simp only [hm, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul] at b3 b4
    have hn : g.rise = 0 := by
      have h1 : (g.rise : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < g.rise := by linarith
      norm_cast at h1 h2
      omega
    exact Motion.ext (hm.trans rfl) (hn.trans rfl)

/-- The motion carrying the origin to each vertex of each of the six tetrahedra. -/
def place : Fin 6 → Fin 4 → Motion :=
  ![![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ![⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩],
    ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩], ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩],
    ![⟨0, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨1, 0⟩], ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, -1⟩, ⟨1, 0⟩]]

/-- The sides of the twelve faces: six inside the cube, six between opposite squares. -/
def sides : Fin 12 × Bool → Fin 6 × Fin 4 := fun p =>
  match p.2 with
  | false => ![(0, 1), (2, 1), (4, 1), (0, 2), (1, 2), (3, 2),
      (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] p.1
  | true => ![(1, 1), (3, 1), (5, 1), (2, 2), (4, 2), (5, 2),
      (4, 3), (2, 3), (5, 3), (1, 3), (3, 3), (0, 3)] p.1

/-- The gluings: identities inside the cube, the shift of the four places between squares. -/
def glue (f : Fin 12) : Equiv.Perm (Fin 4) :=
  if f.1 < 6 then 1 else (finRotate 4).symm

/-- The motions that carry each first side to the second. -/
def jump : Fin 12 → Motion :=
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩]

/-- The jump of a face carries the places of its vertices. -/
theorem jump_place : ∀ (f : Fin 12) (b : Fin 4), b ≠ (sides (f, false)).2 →
    jump f * place (sides (f, false)).1 b = place (sides (f, true)).1 (glue f b) := by
  decide

/-- The glued space of the six tetrahedra. -/
abbrev Space : Type :=
  GluedSpace (Equiv.ofBijective sides (by decide)) glue fun _ _ => False

/-- Its triangulation. -/
def tri : GluedTetrahedra Space where
  Tet := Fin 6
  Face := Fin 12
  side := Equiv.ofBijective sides (by decide)
  perm := glue
  perm_apex := by
    show ∀ f, glue f (sides (f, false)).2 = (sides (f, true)).2
    decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- No vertex is ideal. -/
theorem not_ideal (t : tri.Tet) (a : Fin 4) : ¬ tri.ideal t a := id

/-- The vertex `a` of the tetrahedron `t` in the glued space. -/
def vertex (t : Fin 6) (a : Fin 4) : Space :=
  Quot.mk _ ⟨t, ⟨Pi.single a 1, single_mem_stdSimplex ℝ a, fun _ h => h.elim⟩⟩

/-- The point of the plane at the vertex `a` of the tetrahedron `t`. -/
def vert (t : Fin 6) (a : Fin 4) : ℝ × ℝ := place t a • (0 : ℝ × ℝ)

/-- The affine development of a tetrahedron in the plane. -/
def dev (t : Fin 6) (x : Fin 4 → ℝ) : ℝ × ℝ :=
  (∑ a, x a * (vert t a).1, ∑ a, x a * (vert t a).2)

/-- The developments agree across each face up to its jump. -/
theorem dev_glue (f : Fin 12) (x : Fin 4 → ℝ) (h0 : x (sides (f, false)).2 = 0)
    (h1 : ∑ a, x a = 1) :
    dev (sides (f, true)).1 (x ∘ (glue f).symm) = jump f • dev (sides (f, false)).1 x := by
  have hv : ∀ b, b ≠ (sides (f, false)).2 → vert (sides (f, true)).1 (glue f b) =
      jump f • vert (sides (f, false)).1 b := fun b hb => by
    rw [vert, vert, ← jump_place f b hb, mul_smul]
  simp only [dev, Motion.smul_def]
  refine Prod.ext ?_ ?_
  · show (∑ a, x ((glue f).symm a) * (vert (sides (f, true)).1 a).1) = _
    rw [← Equiv.sum_comp (glue f)]
    simp only [Equiv.symm_apply_apply]
    calc _ = ∑ b, (x b * (vert (sides (f, false)).1 b).1 + x b * (jump f).shift) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b = (sides (f, false)).2
          · simp [hb, h0]
          · simp [hv b hb, Motion.smul_def]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
  · show (∑ a, x ((glue f).symm a) * (vert (sides (f, true)).1 a).2) = _
    rw [← Equiv.sum_comp (glue f)]
    simp only [Equiv.symm_apply_apply]
    calc _ = ∑ b, (((jump f).shift.negOnePow : ℤ) * (x b * (vert (sides (f, false)).1 b).2) +
          x b * (jump f).rise) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b = (sides (f, false)).2
          · simp [hb, h0]
          · simp [hv b hb, Motion.smul_def]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h1, one_mul]

/-- The map of the glued space to the quotient of the plane. -/
def toKlein : C(Space, Klein) where
  toFun := Quot.lift (fun p => proj (dev p.1 p.2.1)) fun p q ⟨f, hp, h0, hq, he⟩ => by
    rw [Equiv.ofBijective_apply] at hp hq h0
    show proj (dev p.1 p.2.1) = proj (dev q.1 q.2.1)
    rw [hq, hp, he, dev_glue f _ h0 p.2.2.1.2, proj, proj]
    exact Quotient.sound ((MulAction.orbitRel Motion (ℝ × ℝ)).symm' ⟨jump f, rfl⟩)
  continuous_toFun := continuous_quot_lift _ <| continuous_sigma fun t => by
    refine (isQuotientCoveringMap_proj.continuous).comp (g := proj) ?_
    show Continuous fun x : truncatedTetrahedron _ => dev t x.1
    have h : ∀ a, Continuous fun x : truncatedTetrahedron (fun _ : Fin 4 => False) => x.1 a :=
      fun a => (continuous_apply a).comp continuous_subtype_val
    exact (continuous_finsetSum _ fun a _ => (h a).mul continuous_const).prodMk
      (continuous_finsetSum _ fun a _ => (h a).mul continuous_const)

/-- The base point: the one vertex. -/
def base : Space := vertex 0 0

/-- Every vertex lies over the origin. -/
theorem toKlein_vertex (t : Fin 6) (a : Fin 4) :
    toKlein (vertex t a) = proj 0 := by
  show proj (dev t (Pi.single a 1)) = proj 0
  have : dev t (Pi.single a 1) = place t a • (0 : ℝ × ℝ) := by
    simp [dev, vert, Pi.single_apply]
  rw [this]
  exact isQuotientCoveringMap_proj.map_smul (place t a)

open Classical in
/-- A point of the plane over each point of the glued space, the origin over the vertex. -/
def lift (p : Space) : ℝ × ℝ :=
  if toKlein p = proj 0 then 0 else (toKlein p).out

/-- The chosen lift lies over the point. -/
theorem proj_lift (p : Space) : proj (lift p) = toKlein p := by
  unfold lift
  split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq _

/-- The lift of a vertex is the origin. -/
theorem lift_vertex (t : Fin 6) (a : Fin 4) : lift (vertex t a) = 0 :=
  if_pos (toKlein_vertex t a)

/-- The chosen point as a point of the fibre. -/
def fibre (p : Space) : proj ⁻¹' {toKlein p} := ⟨lift p, proj_lift p⟩

/-- The motion by which the lift of a class of paths from the base point ends. -/
def motion (p : Space) (ξ : Path.Homotopic.Quotient base p) : Motion :=
  isQuotientCoveringMap_proj.fiberEquivGroup (fibre p)
    (isQuotientCoveringMap_proj.isCoveringMap.monodromy (ξ.map toKlein) (fibre base))

/-- The lift of a class of paths ends at its motion applied to the chosen point. -/
theorem monodromy_fibre (p : Space) (ξ : Path.Homotopic.Quotient base p) :
    (isQuotientCoveringMap_proj.isCoveringMap.monodromy (ξ.map toKlein) (fibre base) : ℝ × ℝ) =
      motion p ξ • lift p :=
  (isQuotientCoveringMap_proj.fiberEquivGroup_smul_self (fibre p)).symm

/-- The motion is determined by the end of the lift. -/
theorem motion_eq {p : Space} {ξ : Path.Homotopic.Quotient base p} {g : Motion}
    (h : (isQuotientCoveringMap_proj.isCoveringMap.monodromy (ξ.map toKlein) (fibre base) : ℝ × ℝ) =
      g • lift p) : motion p ξ = g :=
  (isQuotientCoveringMap_proj.fiberEquivGroup_eq_iff _ _ _).2 h

/-- A motion of the start of a lift moves its end. -/
theorem monodromy_smul {x y : Klein} (γ : Path.Homotopic.Quotient x y) (g : Motion)
    (e e' : proj ⁻¹' {x}) (h : (e' : ℝ × ℝ) = g • (e : ℝ × ℝ)) :
    (isQuotientCoveringMap_proj.isCoveringMap.monodromy γ e' : ℝ × ℝ) =
      g • (isQuotientCoveringMap_proj.isCoveringMap.monodromy γ e : ℝ × ℝ) := by
  have he : e' = isQuotientCoveringMap_proj.toPermFiber x g e := Subtype.ext h
  rw [he, isQuotientCoveringMap_proj.monodromy_toPermFiber]
  rfl

/-- Mapping to the quotient respects composition. -/
theorem map_trans' {x y z : Space} (ξ : Path.Homotopic.Quotient x y)
    (η : Path.Homotopic.Quotient y z) :
    (ξ.trans η).map toKlein = (ξ.map toKlein).trans (η.map toKlein) := by
  obtain ⟨a⟩ := ξ
  obtain ⟨b⟩ := η
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans a b toKlein.continuous)

/-- Mapping to the quotient respects constant paths. -/
theorem map_refl' (x : Space) :
    (Path.Homotopic.Quotient.refl x).map toKlein = Path.Homotopic.Quotient.refl (toKlein x) :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl))

/-- A loop in front multiplies the motion. -/
theorem motion_trans_loop (p : Space) (ℓ : Path.Homotopic.Quotient base base)
    (ξ : Path.Homotopic.Quotient base p) :
    motion p (ℓ.trans ξ) = motion base ℓ * motion p ξ := by
  refine motion_eq ?_
  rw [map_trans', IsCoveringMap.monodromy_trans_apply,
    monodromy_smul _ (motion base ℓ) (fibre base) _ (monodromy_fibre base ℓ), monodromy_fibre,
    mul_smul]

/-- The constant path has trivial motion. -/
theorem motion_refl : motion base (Path.Homotopic.Quotient.refl base) = 1 := by
  refine motion_eq ?_
  rw [map_refl', IsCoveringMap.monodromy_refl, one_smul]
  rfl

/-- The representation of non-abelian image. -/
def rho : FundamentalGroup Space base →* G₂ where
  toFun ℓ := (Motion.toPSL (motion base (FundamentalGroup.toPath ℓ)))⁻¹
  map_one' := by
    show (Motion.toPSL (motion base (Path.Homotopic.Quotient.refl base)))⁻¹ = 1
    rw [motion_refl, map_one, inv_one]
  map_mul' ℓ ℓ' := by
    show (Motion.toPSL (motion base ((FundamentalGroup.toPath ℓ').trans
      (FundamentalGroup.toPath ℓ))))⁻¹ = _
    rw [motion_trans_loop, map_mul, mul_inv_rev]

/-- The cocycle: on each edge the motion between the places of its ends. -/
def cocycle (t : Fin 6) (a b : Fin 4) : G₂ :=
  Motion.toPSL ((place t a)⁻¹ * place t b)

/-- The cocycle relation in a tetrahedron. -/
theorem cocycle_mul (t : Fin 6) (a b c : Fin 4) :
    cocycle t a b * cocycle t b c = cocycle t a c := by
  simp [cocycle, ← map_mul, mul_assoc]

/-- The cocycle agrees on glued edges. -/
theorem cocycle_glue (f : Fin 12) (a b : Fin 4) (ha : a ≠ (sides (f, false)).2)
    (hb : b ≠ (sides (f, false)).2) :
    cocycle (sides (f, true)).1 (glue f a) (glue f b) = cocycle (sides (f, false)).1 a b := by
  rw [cocycle, cocycle, ← jump_place f a ha, ← jump_place f b hb, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

/-- The straight lift of an edge. -/
def segment (t : Fin 6) (a b : Fin 4) :
    Path (0 : ℝ × ℝ) (((place t a)⁻¹ * place t b) • (0 : ℝ × ℝ)) where
  toFun s := (place t a)⁻¹ • dev t fun i =>
    (1 - (s : ℝ)) * (Pi.single a 1 : Fin 4 → ℝ) i + (s : ℝ) * (Pi.single b 1 : Fin 4 → ℝ) i
  continuous_toFun := by
    refine (continuous_const_smul _).comp ?_
    unfold dev
    fun_prop
  source' := by simp [dev, vert, Pi.single_apply]
  target' := by simp [dev, vert, Pi.single_apply, mul_smul]

/-- An edge multiplies the motion by the motion between the places of its ends. -/
theorem motion_trans_edge (t : Fin 6) (a b : Fin 4) (e : Path (vertex t a) (vertex t b))
    (he : ∀ s : I, toKlein (e s) = proj (dev t fun i =>
      (1 - (s : ℝ)) * (Pi.single a 1 : Fin 4 → ℝ) i + (s : ℝ) * (Pi.single b 1 : Fin 4 → ℝ) i))
    (ξ : Path.Homotopic.Quotient base (vertex t a)) :
    motion _ (ξ.trans (Path.Homotopic.Quotient.mk e)) =
      motion _ ξ * ((place t a)⁻¹ * place t b) := by
  have hseg : (isQuotientCoveringMap_proj.isCoveringMap.monodromy
      ((Path.Homotopic.Quotient.mk e).map toKlein)
      (fibre (vertex t a)) : ℝ × ℝ) = ((place t a)⁻¹ * place t b) • (0 : ℝ × ℝ) := by
    refine congrArg Subtype.val (isQuotientCoveringMap_proj.isCoveringMap.monodromy_eq_of_map_eq
      (ey := ⟨((place t a)⁻¹ * place t b) • (0 : ℝ × ℝ), ?_⟩)
      (Path.Homotopic.Quotient.mk ((segment t a b).cast (lift_vertex t a) rfl)) ?_)
    · exact (isQuotientCoveringMap_proj.map_smul _).trans (toKlein_vertex t b).symm
    · refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
      exact (isQuotientCoveringMap_proj.map_smul (place t a)⁻¹).trans (he s).symm
  refine motion_eq ?_
  rw [map_trans', IsCoveringMap.monodromy_trans_apply,
    monodromy_smul _ (motion _ ξ) (fibre (vertex t a)) _ (monodromy_fibre _ ξ),
    hseg, lift_vertex, ← mul_smul]

/-- The frame of the cocycle. -/
def frame (p : Space) (ξ : Path.Homotopic.Quotient base p) : G₂ :=
  Motion.toPSL (motion p ξ)

/-- A loop in front moves the frame by the inverse of its value. -/
theorem frame_trans_loop (p : Space) (ℓ : Path.Homotopic.Quotient base base)
    (ξ : Path.Homotopic.Quotient base p) :
    frame p (ℓ.trans ξ) = (rho (FundamentalGroup.fromPath ℓ))⁻¹ * frame p ξ := by
  show _ = ((Motion.toPSL (motion base ℓ))⁻¹)⁻¹ * _
  rw [inv_inv, frame, frame, motion_trans_loop, map_mul]

/-- An edge moves the frame by the cocycle. -/
theorem frame_trans_edge (t : Fin 6) (a b : Fin 4) (e : Path (vertex t a) (vertex t b))
    (he : ∀ s : I, toKlein (e s) = proj (dev t fun i =>
      (1 - (s : ℝ)) * (Pi.single a 1 : Fin 4 → ℝ) i + (s : ℝ) * (Pi.single b 1 : Fin 4 → ℝ) i))
    (ξ : Path.Homotopic.Quotient base (vertex t a)) :
    frame _ (ξ.trans (Path.Homotopic.Quotient.mk e)) = frame _ ξ * cocycle t a b :=
  (congrArg Motion.toPSL (motion_trans_edge t a b e he ξ)).trans (map_mul _ _ _)

/-- Glued vertices are one point. -/
theorem vertex_glue (f : Fin 12) (a : Fin 4) (ha : a ≠ (sides (f, false)).2) :
    vertex (sides (f, true)).1 (glue f a) = vertex (sides (f, false)).1 a := by
  refine (Quot.sound ⟨f, rfl, Pi.single_eq_of_ne (Ne.symm ha) 1, rfl, ?_⟩).symm
  funext i
  simp [Pi.single_apply, Equiv.symm_apply_eq]

/-- The vertex `0` of the tetrahedron `4` is the base point. -/
theorem vertex_four : vertex 4 0 = base :=
  calc vertex 4 0 = vertex 5 0 :=
        (vertex_glue 2 0 (by decide)).symm
    _ = vertex 3 0 := vertex_glue 5 0 (by decide)
    _ = vertex 2 0 := vertex_glue 1 0 (by decide)
    _ = base := vertex_glue 3 0 (by decide)

/-- The vertex `1` of the tetrahedron `0` is the base point. -/
theorem vertex_zero_one : vertex 0 1 = base :=
  (vertex_glue 6 1 (by decide)).symm.trans vertex_four

/-- The vertex `0` of the tetrahedron `3` is the base point. -/
theorem vertex_three_zero : vertex 3 0 = base :=
  (vertex_glue 1 0 (by decide)).trans (vertex_glue 3 0 (by decide))

/-- The vertex `1` of the tetrahedron `3` is the base point. -/
theorem vertex_three_one : vertex 3 1 = base :=
  (vertex_glue 9 1 (by decide)).symm.trans (vertex_glue 0 0 (by decide))

/-- The straight path along an edge. -/
def edgeLine (t : Fin 6) (a b : Fin 4) : Path (vertex t a) (vertex t b) where
  toFun s := Quot.mk _ ⟨t, ⟨fun i => (1 - (s : ℝ)) * (Pi.single a 1 : Fin 4 → ℝ) i +
      (s : ℝ) * (Pi.single b 1 : Fin 4 → ℝ) i,
    convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b)
      (sub_nonneg.2 s.2.2) s.2.1 (by ring), fun _ h => h.elim⟩⟩
  continuous_toFun := continuous_quot_mk.comp (continuous_sigmaMk.comp
    (Continuous.subtype_mk (continuous_pi fun i => by fun_prop) _))
  source' := congrArg (Quot.mk _) (congrArg (Sigma.mk t)
    (Subtype.ext (funext fun i => by simp)))
  target' := congrArg (Quot.mk _) (congrArg (Sigma.mk t)
    (Subtype.ext (funext fun i => by simp)))

/-- The value of `rho` on the loop of an edge at the base point. -/
theorem rho_edge (t : Fin 6) (a b : Fin 4) (ha : vertex t a = base) (hb : vertex t b = base) :
    rho (FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk (edgeLine t a b)).cast ha.symm hb.symm)) =
      (cocycle t a b)⁻¹ := by
  have key : ∀ (x y : Space) (e : Path.Homotopic.Quotient x y) (hx : x = base) (hy : y = base)
      (g : G₂), (∀ ξ, frame y (ξ.trans e) = frame x ξ * g) →
      rho (FundamentalGroup.fromPath (e.cast hx.symm hy.symm)) = g⁻¹ := by
    intro x y e hx hy g h
    subst hx hy
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    have h' := h (Path.Homotopic.Quotient.refl _)
    rw [Path.Homotopic.Quotient.refl_trans, frame, frame, motion_refl, map_one, one_mul] at h'
    exact congrArg Inv.inv h'
  exact key _ _ _ ha hb _ (frame_trans_edge t a b (edgeLine t a b) fun _ => rfl)

/-- The values of the cocycle on two loops do not commute. -/
theorem cocycle_not_commute : cocycle 0 0 1 * cocycle 3 0 1 ≠ cocycle 3 0 1 * cocycle 0 0 1 := by
  intro h
  apply Motion.toPSL_ne
  simp only [cocycle, ← map_mul] at h
  have e1 : (place 0 0)⁻¹ * place 0 1 * ((place 3 0)⁻¹ * place 3 1) = (⟨1, 1⟩ : Motion) := by decide
  have e2 : (place 3 0)⁻¹ * place 3 1 * ((place 0 0)⁻¹ * place 0 1) =
      (⟨1, -1⟩ : Motion) := by decide
  rw [e1, e2] at h
  exact h.symm

/-- The image of `rho` is not abelian. -/
theorem rho_not_commute : ∃ ℓ ℓ', rho ℓ * rho ℓ' ≠ rho ℓ' * rho ℓ :=
  ⟨FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (edgeLine 3 0 1)).cast
      vertex_three_zero.symm vertex_three_one.symm),
    FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (edgeLine 0 0 1)).cast
      rfl vertex_zero_one.symm), by
    rw [rho_edge 3 0 1 vertex_three_zero vertex_three_one, rho_edge 0 0 1 rfl vertex_zero_one]
    intro h
    rw [← mul_inv_rev, ← mul_inv_rev, inv_inj] at h
    exact cocycle_not_commute h⟩

end SpineCalculus.KleinMonodromy
