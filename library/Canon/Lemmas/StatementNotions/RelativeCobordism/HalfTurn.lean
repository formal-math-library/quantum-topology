/-
The half turn of a cobordism about the vertical axis, and the cube as a left unit.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCube
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorUnit

/-!
# The half turn of a cobordism

The half turn about the third axis carries every standard surface and every model surface to
itself, with the handles in the opposite order.  Turning the parametrisation of a cobordism
exchanges the factors of a sum along the side, so the cube is a unit on the left because it is one
on the right.

## Main definitions

* `StatementNotions.RelativeCobordism.turned`: a cobordism with its parametrisation turned.

## Main results

* `StatementNotions.RelativeCobordism.isTensor_turned`: turning exchanges the factors.
* `StatementNotions.RelativeCobordism.cube_tensor`: a cube on the left does not change the class.
* `StatementNotions.RelativeCobordism.identity_zero_tensor`: nor does the product over the disc.
-/

open Set Topology TopManifold FiniteTypeFoundations

noncomputable section

namespace StatementNotions.RelativeCobordism

variable {g f h k g' f' : ℕ}

/-- The half turn of three-space about the third axis. -/
def halfTurn (q : Space) : Space :=
  !₂[-q 0, -q 1, q 2]

@[fun_prop]
theorem continuous_halfTurn : Continuous halfTurn := by
  unfold halfTurn; fun_prop

theorem halfTurn_halfTurn (q : Space) : halfTurn (halfTurn q) = q :=
  space_ext (neg_neg _) (neg_neg _) rfl

/-- The half turn exchanges the handles. -/
theorem coreDistSq_halfTurn (i : Fin g) (q : Space) :
    coreDistSq g i (halfTurn q) = coreDistSq g i.rev q := by
  have hi : ((i.rev : ℕ) : ℝ) = g - (i + 1) := by
    rw [Fin.val_rev, Nat.cast_sub i.isLt]; push_cast; ring
  have hc : handleCoord g i (halfTurn q) = -handleCoord g i.rev q := by
    simp only [handleCoord, hi]
    show ((g : ℝ) + 1) / 2 * (-q 0 + 1) - _ = _
    ring
  rw [coreDistSq, coreDistSq, hc, neg_sq]
  show (√(_ + q 2 ^ 2) - 1 / 4) ^ 2 + (-q 1) ^ 2 = _
  rw [neg_sq]

theorem halfTurn_mem_standardSurface {q : Space} (hq : q ∈ standardSurface g) :
    halfTurn q ∈ standardSurface g := by
  obtain ⟨h0, h1, h2, hq⟩ := hq
  refine ⟨(abs_neg _).trans_le h0, (abs_neg _).trans_le h1, h2, ?_⟩
  rcases hq with ⟨hz, hq⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨hz, fun i => (hq i.rev).trans_eq (coreDistSq_halfTurn i q).symm⟩
  · exact Or.inr ⟨i.rev, by rw [coreDistSq_halfTurn, Fin.rev_rev, hi]⟩

theorem halfTurn_mem_sideFaces {q : Space} (hq : q ∈ sideFaces) : halfTurn q ∈ sideFaces :=
  ⟨by show max |-q 0| |-q 1| = 1; rw [abs_neg, abs_neg]; exact hq.1, hq.2⟩

theorem halfTurn_mem_modelSurface {q : Space} (hq : q ∈ modelSurface g f) :
    halfTurn q ∈ modelSurface g f := by
  rcases hq with (⟨p, hp, rfl⟩ | hq) | ⟨p, hp, rfl⟩
  · exact Or.inl (Or.inl ⟨halfTurn p, halfTurn_mem_standardSurface hp,
      space_ext (by simp [halfTurn, vertical]) (by simp [halfTurn, vertical])
        (by simp [halfTurn, vertical])⟩)
  · exact Or.inl (Or.inr (halfTurn_mem_sideFaces hq))
  · exact Or.inr ⟨halfTurn p, halfTurn_mem_standardSurface hp,
      space_ext (by simp [halfTurn, vertical]) (by simp [halfTurn, vertical])
        (by simp [halfTurn, vertical])⟩

/-- The half turn of the standard surface. -/
def turnSurface (q : standardSurface g) : standardSurface g :=
  ⟨halfTurn q, halfTurn_mem_standardSurface q.2⟩

/-- The half turn of the side. -/
def turnSide (q : sideFaces) : sideFaces :=
  ⟨halfTurn q, halfTurn_mem_sideFaces q.2⟩

/-- The half turn of the model surface, the genera being renamed. -/
def turnModel (e : g' = g) (e' : f' = f) : modelSurface g' f' ≃ₜ modelSurface g f where
  toFun p := ⟨halfTurn p, by subst e e'; exact halfTurn_mem_modelSurface p.2⟩
  invFun p := ⟨halfTurn p, by subst e e'; exact halfTurn_mem_modelSurface p.2⟩
  left_inv p := Subtype.ext (halfTurn_halfTurn _)
  right_inv p := Subtype.ext (halfTurn_halfTurn _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The cobordism `M` with its parametrisation **turned** about the vertical axis, the genera
being renamed. -/
def turned (M : Cobordism g f) (e : g' = g) (e' : f' = f) : Cobordism g' f' :=
  have := M.compactSpace
  have hm : IsEmbedding (M.param.comp (turnModel e e' : C(modelSurface g' f', modelSurface g f))) :=
    M.isEmbedding_param.comp (turnModel e e').isEmbedding
  have hr : range (M.param.comp (turnModel e e' : C(modelSurface g' f', modelSurface g f))) =
      manifoldBoundary 3 M.carrier :=
    ((turnModel e e').surjective.range_comp M.param).trans M.range_param
  have ho := exists_preservesBoundaryOrientation M.isTopologicalManifold hm hr ⟨M.orientation⟩
  { carrier := M.carrier
    isTopologicalManifold := M.isTopologicalManifold
    compactSpace := M.compactSpace
    connectedSpace := M.connectedSpace
    orientation := ho.choose
    param := M.param.comp (turnModel e e' : C(modelSurface g' f', modelSurface g f))
    isEmbedding_param := hm
    range_param := hr
    preservesBoundaryOrientation := ho.choose_spec }

theorem turned_equivalent {M N : Cobordism g f} (h : M.Equivalent N) (e : g' = g) (e' : f' = f) :
    (turned M e e').Equivalent (turned N e e') := by
  obtain ⟨F, hF, -⟩ := h
  exact Cobordism.equivalent_of_homeomorph (M := turned M e e') (N := turned N e e') F
    fun p => hF (turnModel e e' p)

/-- Turning twice changes nothing. -/
theorem turned_turned_equivalent (M : Cobordism g f) (e : g' = g) (e' : f' = f) (d : g = g')
    (d' : f = f') : (turned (turned M e e') d d').Equivalent M :=
  Cobordism.equivalent_of_homeomorph (M := turned (turned M e e') d d') (N := M)
    (Homeomorph.refl _) fun _ => congrArg M.param (Subtype.ext (halfTurn_halfTurn _))

/-- Turning twice, the genera being renamed. -/
theorem cast_mk_turned_turned (M : Cobordism g f) (e : g' = g) (e' : f' = f) :
    cast (congrArg₂ CobordismClass e e')
      (Quot.mk _ (turned (turned M rfl rfl) e e') : CobordismClass g' f') = Quot.mk _ M := by
  subst e e'
  exact Quot.sound (turned_turned_equivalent M rfl rfl rfl rfl)

theorem turned_top (M : Cobordism g f) (e : g' = g) (e' : f' = f) {x : standardSurface g'}
    {y : standardSurface g} (h : (y : Space) = halfTurn x) :
    (turned M e e').top x = M.top y := by
  refine congrArg M.param (Subtype.ext (space_ext ?_ ?_ ?_)) <;>
    simp [turnModel, modelTop, halfTurn, vertical, h]

theorem turned_bottom (M : Cobordism g f) (e : g' = g) (e' : f' = f) {x : standardSurface f'}
    {y : standardSurface f} (h : (y : Space) = halfTurn x) :
    (turned M e e').bottom x = M.bottom y := by
  refine congrArg M.param (Subtype.ext (space_ext ?_ ?_ ?_)) <;>
    simp [turnModel, modelBottom, halfTurn, vertical, h]

theorem turned_side (M : Cobordism g f) (e : g' = g) (e' : f' = f) {x y : sideFaces}
    (h : (y : Space) = halfTurn x) : (turned M e e').side x = M.side y :=
  congrArg M.param (Subtype.ext h.symm)

/-- The half turn carries the left summand to the right one. -/
theorem neg_leftCoord (h g : ℕ) (x : ℝ) : -leftCoord h g x = rightCoord g h (-x) := by
  have hs : rightStretch g (((h : ℝ) + 1) / 2 * (-x + 1)) =
      g + h + 1 - leftStretch h (((h : ℝ) + 1) / 2 * (x + 1)) := by
    rw [rightStretch, leftStretch, ← max_sub_sub_left, ← max_add_add_left]
    congr 1 <;> ring
  rw [leftCoord, rightCoord, hs]
  field_simp
  ring

theorem neg_rightCoord (h g : ℕ) (x : ℝ) : -rightCoord h g x = leftCoord g h (-x) := by
  rw [← neg_neg (leftCoord g h (-x)), neg_leftCoord, neg_neg]

theorem neg_sideLeftCoord (h k g f : ℕ) (x z : ℝ) :
    -sideLeftCoord h k g f x z = sideRightCoord g f h k (-x) z := by
  rw [sideLeftCoord, sideRightCoord, ← neg_leftCoord, ← neg_leftCoord]
  ring

theorem neg_sideRightCoord (h k g f : ℕ) (x z : ℝ) :
    -sideRightCoord h k g f x z = sideLeftCoord g f h k (-x) z := by
  rw [sideLeftCoord, sideRightCoord, ← neg_rightCoord, ← neg_rightCoord]
  ring

/-- **Turning exchanges the factors of a sum along the side.** -/
theorem isTensor_turned {M : Cobordism g f} {N : Cobordism h k} {P : Cobordism (g + h) (f + k)}
    (hP : Cobordism.IsTensor M N P) :
    Cobordism.IsTensor (turned N rfl rfl) (turned M rfl rfl)
      (turned P (Nat.add_comm h g) (Nat.add_comm k f)) := by
  obtain ⟨i, j, hi, hj, hc, hm, t1, t2, b1, b2, s1, s2⟩ := hP
  let op : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun y =>
    ⟨-y, neg_le_neg y.2.2, (neg_le_neg y.2.1).trans_eq (neg_neg _)⟩
  have hr : ∀ y z, (leftFace (op y) z : Space) = halfTurn (rightFace y z) := fun y z => rfl
  have hl : ∀ y z, (rightFace (op y) z : Space) = halfTurn (leftFace y z) := fun y z =>
    space_ext (neg_neg _).symm rfl rfl
  have hop : ∀ y, op (op y) = y := fun y => Subtype.ext (neg_neg _)
  have hside : ∀ q : sideFaces, (turnSide q : Space) = halfTurn q := fun _ => rfl
  refine ⟨j, i, hj, hi, (union_comm _ _).trans hc, fun b a => (eq_comm.trans (hm a b)).trans ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun p q h0 h1 h2 => ?_,
    fun p q h0 h1 h2 => ?_⟩
  · constructor
    · rintro ⟨y, z, ea, eb⟩
      refine ⟨op y, z, eb.trans ?_, ea.trans ?_⟩
      · rw [turned_side N rfl rfl (hr (op y) z), hop]
      · rw [turned_side M rfl rfl (hl (op y) z), hop]
    · rintro ⟨y, z, eb, ea⟩
      exact ⟨op y, z, ea.trans (turned_side M rfl rfl (hl y z)),
        eb.trans (turned_side N rfl rfl (hr y z))⟩
  · rw [turned_top P _ _ (y := sumRight g h (turnSurface x)) ?_, t2]
    · exact congrArg j (turned_top N rfl rfl rfl).symm
    · exact space_ext (neg_leftCoord h g _).symm rfl rfl
  · rw [turned_top P _ _ (y := sumLeft g h (turnSurface x)) ?_, t1]
    · exact congrArg i (turned_top M rfl rfl rfl).symm
    · exact space_ext (neg_rightCoord h g _).symm rfl rfl
  · rw [turned_bottom P _ _ (y := sumRight f k (turnSurface x)) ?_, b2]
    · exact congrArg j (turned_bottom N rfl rfl rfl).symm
    · exact space_ext (neg_leftCoord k f _).symm rfl rfl
  · rw [turned_bottom P _ _ (y := sumLeft f k (turnSurface x)) ?_, b1]
    · exact congrArg i (turned_bottom M rfl rfl rfl).symm
    · exact space_ext (neg_rightCoord k f _).symm rfl rfl
  · rw [turned_side P _ _ (hside p), s2 (turnSide p) (turnSide q) ?_ (congrArg Neg.neg h1) h2]
    · exact congrArg j (turned_side N rfl rfl (hside q)).symm
    · exact (congrArg Neg.neg h0).trans (neg_sideLeftCoord h k g f _ _)
  · rw [turned_side P _ _ (hside p), s1 (turnSide p) (turnSide q) ?_ (congrArg Neg.neg h1) h2]
    · exact congrArg i (turned_side M rfl rfl (hside q)).symm
    · exact (congrArg Neg.neg h0).trans (neg_sideRightCoord h k g f _ _)

/-- The cube is symmetric under the half turn. -/
theorem turned_cubeCobordism_equivalent :
    (turned cubeCobordism rfl rfl).Equivalent cubeCobordism := by
  have h : ∀ q ∈ standardCube, halfTurn q ∈ standardCube := fun q hq =>
    ⟨(abs_neg _).trans_le hq.1, (abs_neg _).trans_le hq.2.1, hq.2.2⟩
  have hc : Continuous fun q : standardCube => halfTurn q :=
    continuous_halfTurn.comp continuous_subtype_val
  exact Cobordism.equivalent_of_homeomorph (M := turned cubeCobordism rfl rfl) (N := cubeCobordism)
    { toFun := fun q => ⟨halfTurn q.1, h _ q.2⟩
      invFun := fun q => ⟨halfTurn q.1, h _ q.2⟩
      left_inv := fun _ => Subtype.ext (halfTurn_halfTurn _)
      right_inv := fun _ => Subtype.ext (halfTurn_halfTurn _)
      continuous_toFun := hc.subtype_mk _
      continuous_invFun := hc.subtype_mk _ }
    fun _ => Subtype.ext (halfTurn_halfTurn _)

/-- **A cube on the left does not change the class**, the genera renamed. -/
theorem cube_tensor (c : CobordismClass g f) :
    cast (congrArg₂ CobordismClass (Nat.zero_add g) (Nat.zero_add f))
      (CobordismClass.tensor (Quot.mk _ cubeCobordism) c) = c := by
  induction c using Quot.ind with | mk M => ?_
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor cubeCobordism M
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isTensor (turned M rfl rfl) cubeCobordism
  have h : (turned P (Nat.add_comm g 0) (Nat.add_comm f 0)).Equivalent (turned M rfl rfl) :=
    ((isTensor_turned hP).equivalent hQ (.refl _) turned_cubeCobordism_equivalent).trans
      (Cobordism.equivalent_of_mk_eq hQ.mk_eq_of_cube_right)
  rw [CobordismClass.tensor_mk hP, ← cast_mk_turned_turned M (Nat.zero_add g) (Nat.zero_add f)]
  exact congrArg (cast _) (Quot.sound ((turned_turned_equivalent P _ _ _ _).symm.trans
    (turned_equivalent h (Nat.zero_add g) (Nat.zero_add f))))

/-- **The product over the disc is a unit on the left**, the genera renamed. -/
theorem identity_zero_tensor (c : CobordismClass g f) :
    cast (congrArg₂ CobordismClass (Nat.zero_add g) (Nat.zero_add f))
      (CobordismClass.tensor (Quot.mk _ (Cobordism.identity 0)) c) = c := by
  rw [Quot.sound identity_zero_equivalent_cube]
  exact cube_tensor c

/-- **The product over the disc is a unit on the right.** -/
theorem tensor_identity_zero (c : CobordismClass g f) :
    CobordismClass.tensor c (Quot.mk _ (Cobordism.identity 0)) = c := by
  rw [Quot.sound identity_zero_equivalent_cube]
  exact CobordismClass.tensor_cube c

end StatementNotions.RelativeCobordism

end
