/-
The picture of the trivial knot as a ribbon diagram in the cube.
-/
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Isotopy
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.LoopSystem
import Canon.Lemmas.Skein.SLnCounit.InteriorPictures

/-!
# The relation of the trivial knot

The closure of a vertical strand is the round annulus up to isotopy, and the round annulus is
turned onto the picture of the trivial knot by rigid motions. So the diagram of the picture has
as value the cup, the crossing, the twist and the cap, which is a multiple of the identity.

## Main results

* `Skein.SLnCounit.presentedVal_roundAnnulus`: the value of the round annulus.
* `Skein.SLnCounit.exists_unknot_diagrams`: the relation of the trivial knot.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-! ### The value of the round annulus -/

/-- A scalar twist may be taken on either strand of a circle. -/
theorem circle_smul {V : Type*} [Category V] [Preadditive V] [Linear R V] [MonoidalCategory V]
    [MonoidalPreadditive V] [MonoidalLinear R V] {U A B : V} (cup : U ⟶ A ⊗ B)
    (cross : A ⊗ B ⟶ B ⊗ A) (cap : B ⊗ A ⟶ U) (k : R) :
    cup ≫ ((𝟙 A ≫ (k • 𝟙 A)) ⊗ₘ 𝟙 B) ≫ cross ≫ cap = cup ≫ cross ≫ ((k • 𝟙 B) ▷ A) ≫ cap := by
  simp [tensorHom_id, MonoidalLinear.smul_whiskerRight, id_whiskerRight]

/-- The value of the closure of a strand: the circle. -/
theorem eval_closure_colour (hn : 0 < n) :
    RibbonDiagramB.eval (VectorCat.twist R n v)
        (RibbonDiagramB.id (FreeMonoidalCategory.of ((colour v : VectorCat R n v), true))).closure =
      ((-1) ^ (n - 1) *
          ∑ k ∈ Finset.range n, ((((v ^ 2) ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R)) •
        𝟙 (𝟙_ (VectorCat R n v)) := by
  refine GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext ?_)
  show (VectorCat.cup v false ≫
      ((𝟙 (⟨.gen false⟩ : VectorCat R n v) ≫ (VectorCat.twist R n v).hom.app ⟨.gen false⟩) ⊗ₘ
        𝟙 (⟨.gen true⟩ : VectorCat R n v)) ≫
        (β_ (⟨.gen false⟩ : VectorCat R n v) ⟨.gen true⟩).hom ≫ VectorCat.cap v false).1.1 =
      _ • 𝟙 (𝟙_ (RMat R))
  rw [← VectorCat.circle v false]
  refine congrArg (fun f : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.unit⟩ => f.1.1) ?_
  rw [VectorCat.twist_gen_eq v hn false, VectorCat.twist_gen_eq v hn (!false)]
  exact circle_smul (VectorCat.cup v false) _ (VectorCat.cap v false) _

/-- **The value of the round annulus** of the vector representation. -/
theorem presentedVal_roundAnnulus (hn : 0 < n)
    (hθ : TensorCat.IsRibbon (VectorCat.twist R n v)) :
    (Diagram.roundAnnulus (colour v : VectorCat R n v) true).presentedVal hθ
        Boundary.isCentred_empty Boundary.isCentred_empty =
      ((-1) ^ (n - 1) *
          ∑ k ∈ Finset.range n, ((((v ^ 2) ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R)) •
        𝟙 (Boundary.empty : Boundary (VectorCat R n v)).evalObj := by
  obtain ⟨D, hD, hiso⟩ :=
    RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus (colour v : VectorCat R n v)
  rw [← (hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty).presentedVal_eq hθ]
  have h := RibbonDiagramB.hasValue_presentedVal hθ
    (RibbonDiagramB.id (FreeMonoidalCategory.of ((colour v : VectorCat R n v), true))).closure D hD
  rw [eval_closure_colour v hn] at h
  refine h.trans ?_
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  rfl

/-! ### Turning the round annulus onto the picture -/

/-- A rotation about the bisector of the first and the third axis: the image of the first axis. -/
def turnX (t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + Real.cos (Real.pi * t)) / 2, Real.sqrt 2 / 2 * Real.sin (Real.pi * t),
    (1 - Real.cos (Real.pi * t)) / 2)

/-- The same rotation: the image of the second axis. -/
def turnY (t : ℝ) : ℝ × ℝ × ℝ :=
  (-(Real.sqrt 2 / 2 * Real.sin (Real.pi * t)), Real.cos (Real.pi * t),
    Real.sqrt 2 / 2 * Real.sin (Real.pi * t))

/-- The same rotation: the image of the third axis. -/
def turnZ (t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - Real.cos (Real.pi * t)) / 2, -(Real.sqrt 2 / 2 * Real.sin (Real.pi * t)),
    (1 + Real.cos (Real.pi * t)) / 2)

/-- The standard inner product of space. -/
def dot (p q : ℝ × ℝ × ℝ) : ℝ :=
  p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

/-- The rotated axes are orthonormal. -/
theorem orthonormal_turn (t : ℝ) :
    dot (turnX t) (turnX t) = 1 ∧ dot (turnY t) (turnY t) = 1 ∧ dot (turnZ t) (turnZ t) = 1 ∧
      dot (turnX t) (turnY t) = 0 ∧ dot (turnX t) (turnZ t) = 0 ∧ dot (turnY t) (turnZ t) = 0 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * t)
  simp only [dot, turnX, turnY, turnZ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (Real.sin (Real.pi * t) ^ 2 / 4) * h2 + (1 / 2 : ℝ) * h1
  · linear_combination (Real.sin (Real.pi * t) ^ 2 / 2) * h2 + h1
  · linear_combination (Real.sin (Real.pi * t) ^ 2 / 4) * h2 + (1 / 2 : ℝ) * h1
  · ring
  · linear_combination (-(Real.sin (Real.pi * t) ^ 2) / 4) * h2 - (1 / 2 : ℝ) * h1
  · ring

/-- The circle on the way from the round annulus to the picture. -/
def turnedStrand (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, 1 / 2) + (1 / 4 - z.1 / 12) •
    (Real.cos (2 * Real.pi * z.2) • turnX z.1 + Real.sin (2 * Real.pi * z.2) • turnY z.1)

/-- The circle depends smoothly on the parameters. -/
theorem contDiff_turnedStrand : ContDiff ℝ ∞ turnedStrand := by
  unfold turnedStrand turnX turnY
  fun_prop

/-- The velocity of the circle. -/
theorem deriv_turnedStrand (t s : ℝ) :
    deriv (fun s => turnedStrand (t, s)) s = ((1 / 4 - t / 12) * (2 * Real.pi)) •
      ((-Real.sin (2 * Real.pi * s)) • turnX t + Real.cos (2 * Real.pi * s) • turnY t) := by
  have hc : HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).cos
  have hs : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s))
      (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).sin
  refine ((((hc.smul_const (turnX t)).add (hs.smul_const (turnY t))).const_smul
    (1 / 4 - t / 12)).const_add ((1 : ℝ) / 2, (1 : ℝ) / 2, (1 : ℝ) / 2)).deriv.trans ?_
  simp only [smul_add, smul_smul]
  congr 2 <;> ring

/-- The circles form loop systems, framed by the rotated third axis. -/
theorem isLoopSystem_turnedStrand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLoopSystem (fun (_ : Fin 1) s => turnedStrand (t, s)) fun _ _ => turnZ t := by
  obtain ⟨hXX, hYY, hZZ, hXY, hXZ, hYZ⟩ := orthonormal_turn t
  simp only [dot] at hXX hYY hZZ hXY hXZ hYZ
  have hr : 0 < 1 / 4 - t / 12 := by linarith [ht.2]
  refine ⟨fun _ => contDiff_turnedStrand.comp (contDiff_const.prodMk contDiff_id),
    fun _ => contDiff_const, fun _ => ⟨fun s => ?_, fun _ => rfl⟩, fun _ s _ => ?_,
    fun _ _ s hs s' hs' e => ⟨Subsingleton.elim _ _, ?_⟩, fun _ s _ => ?_⟩
  · simp only [turnedStrand, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [deriv_turnedStrand, LinearIndependent.pair_iff]
    intro a b h
    simp only [smul_add, smul_smul, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at h
    obtain ⟨h1, h2, h3⟩ := h
    set p := a * ((1 / 4 - t / 12) * (2 * Real.pi)) with hp
    have hb : b = 0 := by
      linear_combination (turnZ t).1 * h1 + (turnZ t).2.1 * h2 + (turnZ t).2.2 * h3 - b * hZZ +
        p * Real.sin (2 * Real.pi * s) * hXZ - p * Real.cos (2 * Real.pi * s) * hYZ
    have hps : p * Real.sin (2 * Real.pi * s) = 0 := by
      linear_combination -((turnX t).1 * h1 + (turnX t).2.1 * h2 + (turnX t).2.2 * h3) -
        p * Real.sin (2 * Real.pi * s) * hXX + p * Real.cos (2 * Real.pi * s) * hXY + b * hXZ
    have hpc : p * Real.cos (2 * Real.pi * s) = 0 := by
      linear_combination (turnY t).1 * h1 + (turnY t).2.1 * h2 + (turnY t).2.2 * h3 +
        p * Real.sin (2 * Real.pi * s) * hXY - p * Real.cos (2 * Real.pi * s) * hYY - b * hYZ
    have hp0 : p = 0 := by
      linear_combination Real.sin (2 * Real.pi * s) * hps + Real.cos (2 * Real.pi * s) * hpc -
        p * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    exact ⟨(mul_eq_zero.1 hp0).resolve_right (by positivity), hb⟩
  · have e' : Real.cos (2 * Real.pi * s) • turnX t + Real.sin (2 * Real.pi * s) • turnY t =
        Real.cos (2 * Real.pi * s') • turnX t + Real.sin (2 * Real.pi * s') • turnY t :=
      smul_right_injective _ hr.ne' (add_left_cancel e)
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at e'
    obtain ⟨h1, h2, h3⟩ := e'
    have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by
      linear_combination (turnX t).1 * h1 + (turnX t).2.1 * h2 + (turnX t).2.2 * h3 +
        (Real.cos (2 * Real.pi * s') - Real.cos (2 * Real.pi * s)) * hXX +
        (Real.sin (2 * Real.pi * s') - Real.sin (2 * Real.pi * s)) * hXY
    have hs0 : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') := by
      linear_combination (turnY t).1 * h1 + (turnY t).2.1 * h2 + (turnY t).2.2 * h3 +
        (Real.cos (2 * Real.pi * s') - Real.cos (2 * Real.pi * s)) * hXY +
        (Real.sin (2 * Real.pi * s') - Real.sin (2 * Real.pi * s)) * hYY
    obtain ⟨k, hk⟩ := roundStrand_eq_iff.1
      (show roundStrand s = roundStrand s' by simp only [roundStrand, hc, hs0])
    have h1' : (-2 : ℤ) < k := by exact_mod_cast (show (-2 : ℝ) < k by linarith [hs.1, hs'.2])
    have h2' : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by linarith [hs.2, hs'.1])
    interval_cases k
    · exact Or.inr (by rw [hk]; norm_num)
    · exact Or.inl (by simpa [sub_eq_zero] using hk)
    · exact Or.inr (by rw [hk]; norm_num)
  · have hb : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
        1 / 2 + (1 / 4 - t / 12) *
          (Real.cos (2 * Real.pi * s) * x + Real.sin (2 * Real.pi * s) * y) ∈ Ioo (0 : ℝ) 1 := by
      intro x y h
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
      have hu : Real.cos (2 * Real.pi * s) * x + Real.sin (2 * Real.pi * s) * y ≤ 1 := by
        nlinarith [sq_nonneg (Real.cos (2 * Real.pi * s) - x),
          sq_nonneg (Real.sin (2 * Real.pi * s) - y)]
      have hl : -1 ≤ Real.cos (2 * Real.pi * s) * x + Real.sin (2 * Real.pi * s) * y := by
        nlinarith [sq_nonneg (Real.cos (2 * Real.pi * s) + x),
          sq_nonneg (Real.sin (2 * Real.pi * s) + y)]
      constructor <;> nlinarith [ht.1]
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * t)
    simp only [turnedStrand, openCube, openSquare, mem_ofPred_eq, mem_prod, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨hb _ _ ?_, hb _ _ ?_⟩, hb _ _ ?_⟩ <;>
      simp only [turnX, turnY, neg_sq, mul_pow, div_pow, Real.sq_sqrt (zero_le_two (α := ℝ))] <;>
      nlinarith [sq_nonneg (1 - Real.cos (Real.pi * t)), sq_nonneg (Real.sin (Real.pi * t)),
        sq_nonneg (1 + Real.cos (Real.pi * t))]

/-- At the start the circle is the round annulus. -/
theorem turnedStrand_zero : (fun s => turnedStrand (0, s)) = roundStrand ∧ turnZ 0 = (0, 0, 1) := by
  refine ⟨funext fun s => ?_, ?_⟩
  · simp [turnedStrand, turnX, turnY, roundStrand]
  · simp [turnZ]

/-- At the end the circle is the picture, in the cube. -/
theorem turnedStrand_one (s : ℝ) : turnedStrand (1, s) =
      ballCube !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0] ∧
    turnZ 1 = (1, 0, 0) := by
  refine ⟨?_, ?_⟩
  · simp [turnedStrand, turnX, turnY, ballCube_apply]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · simp [turnZ]

/-- **The figure of the picture of the trivial knot.** -/
theorem ballCubeFigure_unknot :
    ballCubeFigure v WebPicture.unknot = (curveFigure (fun s => turnedStrand (1, s))
      (fun _ => turnZ 1) 1 (colour v : VectorCat R n v)).1 := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]
  have hγ : Differentiable ℝ γ := by
    refine differentiable_euclidean.2 fun j => ?_
    fin_cases j
    · exact Real.differentiable_cos.comp (differentiable_id.const_mul _)
    · exact Real.differentiable_sin.comp (differentiable_id.const_mul _)
    · exact differentiable_const _
  have hc : (fun s => turnedStrand (1, s)) = fun s => ballCube (γ s) :=
    funext fun s => (turnedStrand_one s).1
  have hd : ∀ s, deriv (fun s => turnedStrand (1, s)) s = ballCubeLin (deriv γ s) := fun s => by
    rw [hc]
    exact ((ballCubeLin.hasFDerivAt.comp_hasDerivAt s (hγ s).hasDerivAt).add_const _).deriv
  have hball : ∀ t, γ t ∈ standardBall := fun t k => by
    have := Real.abs_cos_le_one (2 * Real.pi * t)
    have := Real.abs_sin_le_one (2 * Real.pi * t)
    fin_cases k <;> simp [γ] <;> linarith
  have hN : ballCubeLin (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = (6 : ℝ)⁻¹ • turnZ 1 := by
    simp [ballCubeLin_apply, (turnedStrand_one 0).2]
  have hper : Function.Periodic (fun s => turnedStrand (1, s)) 1 :=
    ((isLoopSystem_turnedStrand (right_mem_Icc.2 zero_le_one)).periodic 0).1
  ext z
  constructor
  · rintro ⟨_, ⟨⟨t, -, a, b, c, ha, hb, rfl⟩, -⟩, rfl⟩
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, a, ha, b / 6,
      by positivity, c, ?_⟩
    have e : turnedStrand (1, Int.fract t) = turnedStrand (1, t) := by
      rw [Int.fract]
      simpa using hper.sub_int_mul_eq (x := t) ⌊t⌋
    have e' : deriv (fun s => turnedStrand (1, s)) (Int.fract t) =
        deriv (fun s => turnedStrand (1, s)) t := by
      have hpd : Function.Periodic (deriv fun s => turnedStrand (1, s)) 1 := fun x => by
        conv_rhs => rw [← funext hper]
        exact (deriv_comp_add_const (fun s => turnedStrand (1, s)) 1 x).symm
      rw [Int.fract]
      simpa using hpd.sub_int_mul_eq (x := t) ⌊t⌋
    simp only [curveVelocity_univ, mul_one, e, e']
    refine Prod.ext (congrFun hc t).symm (Prod.ext ((map_smul ballCubeLin _ _).trans
      (by rw [hd]; rfl)) (Prod.ext ?_ rfl))
    show ballCubeLin (b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + c • _) = _
    rw [map_add, map_smul, map_smul, hN, smul_smul, hd, div_eq_mul_inv]
    rfl
  · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨⟨s, mem_univ _, x, y * 6, w, hx, by positivity, rfl⟩, hball s⟩, ?_⟩
    simp only [curveVelocity_univ, mul_one, hd]
    refine Prod.ext (congrFun hc s).symm (Prod.ext (map_smul ballCubeLin _ _) (Prod.ext ?_ rfl))
    show ballCubeLin ((y * 6) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + w • _) = _
    rw [map_add, map_smul, map_smul, hN, smul_smul,
      show y * 6 * (6 : ℝ)⁻¹ = y by ring]
    rfl

/-- **The relation of the trivial knot**: the pictures of the trivial knot and of nothing are the
figures of diagrams between empty objects, whose values satisfy the relation at `p = v ^ 2`. -/
theorem exists_unknot_diagrams (hn : 0 < n) (hθ : TensorCat.IsRibbon (VectorCat.twist R n v)) :
    ∃ E : Fin 2 → Diagram (Boundary.empty : Boundary (VectorCat R n v)) Boundary.empty,
      (∀ i, (E i).strandFigure = ballCubeFigure v (![WebPicture.unknot, ∅] i) ∧
        (E i).couponFigure = ∅) ∧
      ∑ i, ![(1 : R), -((-1) ^ (n - 1) *
          ∑ k ∈ Finset.range n, ((((v ^ 2) ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R))] i •
        (E i).presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty = 0 := by
  set c : VectorCat R n v := colour v
  set T := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
    Diagram.ofLoops (isLoopSystem_turnedStrand ht) fun _ => c
  have hdef : (T 0 (left_mem_Icc.2 zero_le_one)).IsDeformableTo
      (T 1 (right_mem_Icc.2 zero_le_one)) :=
    Diagram.isDeformableTo_ofLoops (γ := fun _ => turnedStrand) (ν := fun _ z => turnZ z.1)
      (fun _ => contDiff_turnedStrand) (fun _ => by unfold turnZ; fun_prop)
      (fun t ht => isLoopSystem_turnedStrand ht) fun _ => c
  have h0 : (T 0 (left_mem_Icc.2 zero_le_one)).figure = (Diagram.roundAnnulus c true).figure := by
    rw [Diagram.figure_ofLoops, iUnion_const, turnedStrand_zero.1, turnedStrand_zero.2]
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun z => ⟨False.elim, ?_⟩)
    · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨(0 : Fin 1), s, hs, a, ha, b, hb, e, rfl⟩
    · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨s, hs, a, ha, b, hb, e, rfl⟩
    · rintro ⟨d, -⟩
      exact d.elim0
  have hK : (T 1 (right_mem_Icc.2 zero_le_one)).figure =
      (ballCubeFigure v WebPicture.unknot, ∅) := by
    rw [Diagram.figure_ofLoops, iUnion_const, ballCubeFigure_unknot]
  have hnone : IsLoopSystem (n := 0) (fun r => Fin.elim0 r) fun r => Fin.elim0 r :=
    ⟨fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
      fun r => r.elim0⟩
  let S : Diagram (Boundary.empty : Boundary (VectorCat R n v)) Boundary.empty :=
    Diagram.ofLoops hnone fun r => Fin.elim0 r
  have hSv : S.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty = 𝟙 _ :=
    ((isCentredEvaluation_presentedVal hθ).monotone Boundary.isCentred_empty
      Boundary.isCentred_empty S rfl rfl fun r => r.elim0).trans (eqToHom_refl _ _)
  refine ⟨![T 1 (right_mem_Icc.2 zero_le_one), S], fun i => ?_, ?_⟩
  · fin_cases i
    · exact ⟨congrArg Prod.fst hK, congrArg Prod.snd hK⟩
    · refine ⟨?_, congrArg Prod.snd (Diagram.figure_ofLoops hnone _)⟩
      exact (congrArg Prod.fst (Diagram.figure_ofLoops hnone _)).trans
        ((iUnion_of_empty _).trans (ballCubeFigure_empty v).symm)
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hSv]
    rw [← hdef.presentedVal_eq hθ, Diagram.presentedVal_eq_of_figure_eq hθ _ _ h0,
      presentedVal_roundAnnulus v hn hθ, one_smul, neg_smul, add_neg_cancel]

end Skein.SLnCounit

end
