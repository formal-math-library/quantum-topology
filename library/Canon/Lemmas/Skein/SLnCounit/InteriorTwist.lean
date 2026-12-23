/-
The picture of a strand with a full turn of the framing as a ribbon diagram in the cube.
-/
import Canon.Lemmas.RibbonGraph.BalancePaths
import Canon.Lemmas.Skein.SLnCounit.InteriorPictures

/-!
# The twist relation

The strand whose framing makes one full turn and the straight strand are the figures of two
diagrams between the same centred objects. The first is moved onto the full turn of the square,
so its value is the twist, which is a multiple of the identity.

## Main result

* `Skein.SLnCounit.exists_twist_diagrams`: the twist relation.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The scale of the framing along the homotopy from the picture of the twist to the full turn. -/
def kinkScale (z : ℝ × ℝ) : ℝ :=
  1 + z.1 * (Block.turnScale z.2 - 1)

/-- The angle of the framing along the homotopy from the picture of the twist to the full turn. -/
def kinkAngle (z : ℝ × ℝ) : ℝ :=
  (1 - z.1) * (2 * Real.pi * Real.smoothTransition (3 * z.2 - 1)) + z.1 * Block.turnAngle z.2

/-- The framing along the homotopy from the picture of the twist to the full turn. -/
def kinkFrame (z : ℝ × ℝ) : ℝ × ℝ :=
  (kinkScale z * Real.cos (kinkAngle z), kinkScale z * Real.sin (kinkAngle z))

/-- The framing depends smoothly on the parameter and the time. -/
theorem contDiff_kinkFrame : ContDiff ℝ ∞ kinkFrame := by
  have h1 : ContDiff ℝ ∞ kinkScale :=
    contDiff_const.add (contDiff_fst.mul
      ((Block.contDiff_turnScale.comp contDiff_snd).sub contDiff_const))
  have h2 : ContDiff ℝ ∞ kinkAngle :=
    ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_snd).sub contDiff_const)))).add
      (contDiff_fst.mul (Block.contDiff_turnAngle.comp contDiff_snd))
  exact (h1.mul (Real.contDiff_cos.comp h2)).prodMk (h1.mul (Real.contDiff_sin.comp h2))

/-- The framing does not vanish. -/
theorem kinkFrame_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : kinkFrame (u, t) ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hs : 0 < kinkScale (u, t) := by
    have a := smoothStep_le_one (1 / 9) (2 / 9) t
    have b := smoothStep_nonneg (7 / 9) (8 / 9) t
    simp only [kinkScale, Block.turnScale]
    nlinarith [hu.1, hu.2]
  have := Real.sin_sq_add_cos_sq (kinkAngle (u, t))
  rw [(mul_eq_zero.1 h1).resolve_left hs.ne', (mul_eq_zero.1 h2).resolve_left hs.ne'] at this
  norm_num at this

/-- The framing rests at the first coordinate direction near both ends. -/
theorem kinkFrame_rest (u : ℝ) {t : ℝ} (ht : t ≤ 1 / 9 ∨ 8 / 9 ≤ t) :
    kinkFrame (u, t) = (1, 0) := by
  simp only [kinkFrame, kinkScale, kinkAngle, Block.turnScale, Block.turnAngle]
  rcases ht with ht | ht
  · rw [smoothStep_of_le (by norm_num) ht, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · rw [smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) ht,
      smoothStep_of_ge (by norm_num) (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    have e : (1 - u) * (2 * Real.pi) + u * (2 * Real.pi) = 2 * Real.pi := by ring
    simp [e]

variable {C : Type*}

/-- A point at the centre whose framing makes a full turn, at a parameter of the homotopy. -/
def kinkPoints (c : C) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : MovingPoints (Fin 1) C where
  pos _ _ := (1 / 2, 1 / 2)
  frame _ t := kinkFrame (u, t)
  colour _ := c
  dir _ := true
  pos_contDiff _ := contDiff_const
  frame_contDiff _ := contDiff_kinkFrame.comp (contDiff_const.prodMk contDiff_id)
  pos_mem _ _ := by norm_num [openSquare]
  frame_ne_zero _ := kinkFrame_ne_zero hu
  pos_injective i j _ _ := Subsingleton.elim i j
  const_near := ⟨1 / 9, by norm_num, fun _ t =>
    ⟨fun ht => ⟨rfl, by rw [kinkFrame_rest u (Or.inl ht), kinkFrame_rest u (Or.inl (by norm_num))]⟩,
      fun ht => ⟨rfl, by
        rw [kinkFrame_rest u (Or.inr (by linarith)), kinkFrame_rest u (Or.inr (by norm_num))]⟩⟩⟩

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- The straight strand as lanes. -/
def straightLane : Lanes 1 :=
  pictureLanes (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => by simp) (fun _ => by simp)
    (fun _ => by simp) (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j)
    fun _ _ h => absurd h (lt_irrefl _)

/-- The start and the end of the straight strand. -/
theorem straightLane_pos (i : Fin 1) :
    straightLane.pos i 0 = (1 / 2, 1 / 2) ∧ straightLane.pos i 1 = (1 / 2, 1 / 2) := by
  refine ⟨(pictureLanes_pos_zero _ _ _ _ _ _ i).trans ?_,
    (pictureLanes_pos_one _ _ _ _ _ _ i).trans ?_⟩ <;> norm_num

/-- **The figure of the picture of the twist.** -/
theorem ballCubeFigure_twist :
    ballCubeFigure v WebPicture.twist = (kinkPoints (colour v : VectorCat R n v)
      (left_mem_Icc.2 zero_le_one)).figure.1 := by
  rw [MovingPoints.figure_eq_iSup_curveFigure, ciSup_unique]
  set N : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    !₂[0, -Real.sin (2 * Real.pi * Real.smoothTransition ((t + 1) / 2)),
      Real.cos (2 * Real.pi * Real.smoothTransition ((t + 1) / 2))]
  refine (ballCubeFigure_framedPoints v (fun t => !₂[t, 0, 0]) N ?_ (fun t => by simp)
    (fun t => by simp) (fun t => by simp)).trans ?_
  · refine differentiable_euclidean.2 fun j => ?_
    fin_cases j
    · exact differentiable_id
    · exact differentiable_const _
    · exact differentiable_const _
  have hc : (fun s => ballCube (!₂[6 * s - 3, 0, 0] : EuclideanSpace ℝ (Fin 3))) =
      (kinkPoints (colour v : VectorCat R n v) (left_mem_Icc.2 zero_le_one)).curve default := by
    funext s
    simp [ballCube_apply, MovingPoints.curve, kinkPoints]
    norm_num
  have hN : ∀ s, ballCubeLin (N (6 * s - 3)) = (6 : ℝ)⁻¹ •
      (kinkPoints (colour v : VectorCat R n v) (left_mem_Icc.2 zero_le_one)).normal default s :=
    fun s => by
      simp [N, ballCubeLin_apply, MovingPoints.normal, kinkPoints, kinkFrame, kinkScale, kinkAngle,
        show (2 : ℝ)⁻¹ * (6 * s - 3 + 1) = 3 * s - 1 by ring, div_eq_inv_mul]
  rw [hc]
  ext z
  simp only [curveFigure, curveFigureOn, mem_ofPred_eq, hN, smul_smul, kinkPoints, outward,
    if_true]
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y * 6⁻¹, by positivity, e, rfl⟩
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y * 6, by positivity, e,
      by rw [show y * 6 * (6 : ℝ)⁻¹ = y by ring]⟩

/-- **The twist relation**: the pictures of a strand with a full turn and of a straight strand
are the figures of diagrams between the same centred objects, whose values satisfy the relation
of the twist at `p = v ^ 2`. -/
theorem exists_twist_diagrams (hn : 0 < n) (hθ : TensorCat.IsRibbon (VectorCat.twist R n v)) :
    ∃ (X : Boundary (VectorCat R n v)) (hX : X.IsCentred) (E : Fin 2 → Diagram X X),
      (∀ i, (E i).strandFigure = ballCubeFigure v
          (![WebPicture.twist, WebPicture.straight] i) ∧ (E i).couponFigure = ∅) ∧
      ∑ i, ![(1 : R), -((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R))] i •
        (E i).presentedVal hθ hX hX = 0 := by
  set c : VectorCat R n v := colour v
  set T := straightLane
  set X := (T.points c).boundary 0
  have hX := T.isCentred_zero c
  have hXp : X.pts = {(((1 : ℝ) / 2, (1 : ℝ) / 2), ((1 : ℝ), (0 : ℝ)), c, true)} :=
    range_unique.trans (congrArg _ (Prod.ext (straightLane_pos default).1 rfl))
  have hT : X.pts = ((T.points c).boundary 1).pts :=
    congrArg range (funext fun i =>
      Prod.ext ((straightLane_pos i).1.trans (straightLane_pos i).2.symm) rfl)
  have hW : ∀ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ), (t = 0 ∨ t = 1) →
      X.pts = ((kinkPoints c hu).boundary t).pts := fun {u} hu t ht => by
    refine hXp.trans (Eq.symm (range_unique.trans (congrArg _ ?_)))
    show ((_ : ℝ × ℝ), kinkFrame (u, t), c, true) = _
    rw [kinkFrame_rest u (by rcases ht with rfl | rfl <;> norm_num)]
    rfl
  obtain ⟨K, hK⟩ := (kinkPoints c (left_mem_Icc.2 zero_le_one)).exists_diagram X X
    (hW _ 0 (Or.inl rfl)) (hW _ 1 (Or.inr rfl))
  obtain ⟨K', hK'⟩ := (kinkPoints c (right_mem_Icc.2 zero_le_one)).exists_diagram X X
    (hW _ 0 (Or.inl rfl)) (hW _ 1 (Or.inr rfl))
  obtain ⟨S, hS⟩ := (T.points c).exists_diagram X X rfl hT
  have hturn : (kinkPoints c (right_mem_Icc.2 zero_le_one)).figure =
      X.tubeFigure Block.fullTurn := by
    refine Prod.ext (Set.ext fun z => ?_) (by simp [MovingPoints.figure, Boundary.tubeFigure_snd])
    set W := kinkPoints c (right_mem_Icc.2 (zero_le_one (α := ℝ)))
    have hpt : ∀ s, Block.tube Block.fullTurn ((1 : ℝ) / 2, (1 : ℝ) / 2, s) = W.curve default s :=
      fun s => by
        simp only [Block.tube, Block.fullTurn_app_centre]
        rfl
    have hlin : ∀ t, (Block.fullTurn t).lin ((1 : ℝ), (0 : ℝ)) = W.frame default t := fun t => by
      simp [W, kinkPoints, kinkFrame, kinkScale, kinkAngle, Block.fullTurn_eq_spin, Block.spin,
        Block.lin]
    simp only [Boundary.mem_tubeFigure_fst _ Block.contDiff_fullTurn, hXp, mem_singleton_iff,
      exists_eq_left, hpt, hlin, W.deriv_curve]
    constructor
    · rintro ⟨i, h⟩
      obtain rfl := Subsingleton.elim i default
      exact h
    · exact fun h => ⟨default, h⟩
  have hev := isCentredEvaluation_presentedVal hθ
  have happ : ∀ A : VectorCat R n v, A = c → (VectorCat.twist R n v).hom.app A =
      ((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R)) • 𝟙 A := by
    rintro _ rfl
    exact VectorCat.twist_gen_eq v hn false
  have hKv : K.presentedVal hθ hX hX =
      ((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R)) • 𝟙 X.evalObj := by
    rw [MovingPoints.presentedVal_eq_of_homotopy hθ (fun _ _ => (1 / 2, 1 / 2))
      (fun _ => kinkFrame) (fun _ => contDiff_const) (fun _ => contDiff_kinkFrame)
      (fun _ _ _ _ => by norm_num [openSquare]) (fun _ _ hu => kinkFrame_ne_zero hu)
      (fun i j _ _ _ _ => Subsingleton.elim i j)
      ⟨1 / 9, by norm_num, fun _ u _ t => ⟨fun ht => ⟨rfl, by
          rw [kinkFrame_rest u (Or.inl ht), kinkFrame_rest 0 (Or.inl (by norm_num))]⟩,
        fun ht => ⟨rfl, by
          rw [kinkFrame_rest u (Or.inr (by linarith)), kinkFrame_rest 0 (Or.inr (by norm_num))]⟩⟩⟩
      (kinkPoints c (left_mem_Icc.2 zero_le_one))
      (kinkPoints c (right_mem_Icc.2 zero_le_one)) rfl rfl (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ => ⟨rfl, rfl⟩) hX hX (hW _ 0 (Or.inl rfl)) (hW _ 1 (Or.inr rfl)) hK hK',
      hev.twist X c true hXp hX K' (hK'.trans hturn)]
    exact happ _ (Lanes.evalObj_eq c (L := T) (t := 0) rfl)
  have hSv : S.presentedVal hθ hX hX = 𝟙 X.evalObj := by
    have h : T.value hθ c = 𝟙 _ := by
      rw [← Lanes.value_straight hθ c 1]
      exact Lanes.value_eq_of_perm hθ c T _ (rank := fun _ => (0 : ℝ))
        (fun i j _ => Subsingleton.elim i j)
        (fun _ _ _ _ h => absurd h (lt_irrefl _)) (fun _ _ _ _ h => absurd h (lt_irrefl _)) 1
        (Subsingleton.strictMono _) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
        (Subsingleton.strictMono _)
    rw [Lanes.presentedVal_eq hθ c T hX hX rfl hT hS, h]
    exact (congrArg _ (Category.id_comp _)).trans (eqToHom_trans _ _)
  refine ⟨X, hX, ![K, S], fun i => ?_, ?_⟩
  · fin_cases i
    · exact ⟨(congrArg Prod.fst hK).trans (ballCubeFigure_twist v).symm, congrArg Prod.snd hK⟩
    · refine ⟨(congrArg Prod.fst hS).trans ((ballCubeFigure_strands v _ _ _ _ _ _).symm.trans ?_),
        congrArg Prod.snd hS⟩
      exact congrArg _ (iUnion_const _)
  · rw [Fin.sum_univ_two]
    simp [hKv, hSv]

end Skein.SLnCounit

end
