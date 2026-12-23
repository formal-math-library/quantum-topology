import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Attach
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Attaching legs and link relations

Attaching legs to a new circle takes link relations to link relations, and the link relations of
the attached colour to zero: the edge of the chosen leg moves once around the new circle.
-/

namespace Canon.FiniteType.JacobiDiagram

variable {X : Skeleton} {C : Type*}

/-- The numbering of all legs but `a` which keeps their order. -/
def skipEquiv {n : ℕ} (a : Fin n) : Fin (n - 1) ≃ {j : Fin n // j ≠ a} where
  toFun c := ⟨⟨if (c : ℕ) < a then c else c + 1, by have := c.2; split_ifs <;> omega⟩, fun h => by
    have := Fin.ext_iff.1 h
    simp only at this
    split_ifs at this <;> omega⟩
  invFun j := ⟨if a < j.1 then j.1 - 1 else j.1, by
    have := j.1.2; have := a.2; have := Fin.val_ne_of_ne j.2
    split_ifs <;> omega⟩
  left_inv c := Fin.ext (by simp only [Fin.lt_def]; split_ifs <;> omega)
  right_inv j := Subtype.ext (Fin.ext (by
    have := Fin.val_ne_of_ne j.2
    simp only [Fin.lt_def]
    split_ifs <;> omega))

@[simp]
theorem val_skipEquiv {n : ℕ} (a : Fin n) (c : Fin (n - 1)) :
    ((skipEquiv a c).1 : ℕ) = if (c : ℕ) < a then (c : ℕ) else c + 1 := rfl

@[simp]
theorem val_skipEquiv_symm {n : ℕ} (a : Fin n) (j : {j : Fin n // j ≠ a}) :
    ((skipEquiv a).symm j : ℕ) = if a < j.1 then (j.1 : ℕ) - 1 else j.1 := rfl

/-- The colours of all legs but `a`. -/
def skipColour {n : ℕ} (colour : Fin n → C) (a : Fin n) (c : Fin (n - 1)) : C :=
  colour (skipEquiv a c).1

theorem graftEnd_legEnd (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a)
    (j : Fin D.numLegs) :
    D.graftEnd a b hab (.inl (legEnd j)) =
      if h : j = a then vertexEnd (Fin.last _) 0 else if j = b then vertexEnd (Fin.last _) 2
      else legEnd ((skipEquiv a).symm ⟨j, h⟩) := rfl

theorem graftEnd_pointEnd (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a)
    (q : Σ y, Fin (D.numPoints y)) :
    D.graftEnd a b hab (.inl (.inr (.inl q))) = .inr (.inl q) := rfl

theorem graftEnd_one (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a) :
    D.graftEnd a b hab (.inr 1) = legEnd ((skipEquiv a).symm ⟨b, hab⟩) := rfl

/-- A diagram with other colours of its legs. -/
def recolour {C' : Type*} (D : JacobiDiagram X C) (colour : Fin D.numLegs → C') :
    JacobiDiagram X C' :=
  { D with colour := colour }

theorem graft_recolour_update (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a) (y : C) :
    (D.recolour (Function.update D.colour a y)).graft a b hab = D.graft a b hab := by
  have h : (fun c => Function.update D.colour a y (skipEquiv a c).1) = skipColour D.colour a :=
    funext fun c => Function.update_of_ne (skipEquiv a c).2 _ _
  have hend : ∀ x, (D.recolour (Function.update D.colour a y)).graftEnd a b hab x =
      D.graftEnd a b hab x := by rintro ((⟨w, i⟩ | q | c) | i) <;> rfl
  refine ext_of_mate h (funext fun e => ?_)
  obtain ⟨x, rfl⟩ := ((D.recolour (Function.update D.colour a y)).graftEnd_bijective a b hab).2 e
  exact ((D.recolour (Function.update D.colour a y)).mate_graft a b hab x).trans
    ((hend _).trans ((D.mate_graft a b hab x).symm.trans (congrArg _ (hend x).symm)))

section Kept

variable {C' : Type*} (D : JacobiDiagram X C) (f : C → Option C') {a : Fin D.numLegs}

theorem mem_attachedLegs_skip (c : Fin (D.numLegs - 1)) :
    c ∈ attachedLegs f (skipColour D.colour a) ↔ (skipEquiv a c).1 ∈ attachedLegs f D.colour := by
  simp [attachedLegs, skipColour]

theorem mem_keptLegs_skip (c : Fin (D.numLegs - 1)) :
    c ∈ keptLegs f (skipColour D.colour a) ↔ (skipEquiv a c).1 ∈ keptLegs f D.colour := by
  simp only [keptLegs, Finset.mem_filter, Finset.mem_univ, true_and, skipColour]
  exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

theorem notMem_attachedLegs_iff {j : Fin D.numLegs} :
    j ∉ attachedLegs f D.colour ↔ j ∈ keptLegs f D.colour := by
  simp only [attachedLegs, keptLegs, Finset.mem_filter, Finset.mem_univ, true_and]
  cases f (D.colour j) <;> simp

/-- Attached legs other than a kept leg `a`, numbered among all legs or among all but `a`. -/
def attachedSkip (ha : a ∈ keptLegs f D.colour) :
    attachedLegs f (skipColour D.colour a) ≃ attachedLegs f D.colour where
  toFun c := ⟨(skipEquiv a c.1).1, (D.mem_attachedLegs_skip f c.1).1 c.2⟩
  invFun j := ⟨(skipEquiv a).symm ⟨j.1, fun h => (D.notMem_attachedLegs_iff f).2 ha (h ▸ j.2)⟩, by
    rw [mem_attachedLegs_skip, Equiv.apply_symm_apply]
    exact j.2⟩
  left_inv c := by simp
  right_inv j := by simp

@[simp]
theorem attachedSkip_symm_apply (ha : a ∈ keptLegs f D.colour) (j : attachedLegs f D.colour) :
    (((D.attachedSkip f ha).symm j : attachedLegs f (skipColour D.colour a)) : Fin _) =
      (skipEquiv a).symm
        ⟨j.1, fun h => (D.notMem_attachedLegs_iff f).2 ha (h ▸ j.2)⟩ := rfl

/-- Kept legs other than a kept leg `a`, numbered among all legs or among all but `a`. -/
def keptSkip (ha : a ∈ keptLegs f D.colour) :
    keptLegs f (skipColour D.colour a) ≃
      {j : keptLegs f D.colour // j ≠ ⟨a, ha⟩} where
  toFun c := ⟨⟨(skipEquiv a c.1).1, (D.mem_keptLegs_skip f c.1).1 c.2⟩,
    fun h => (skipEquiv a c.1).2 (congrArg Subtype.val h)⟩
  invFun j := ⟨(skipEquiv a).symm ⟨j.1.1, fun h => j.2 (Subtype.ext h)⟩, by
    rw [mem_keptLegs_skip, Equiv.apply_symm_apply]
    exact j.1.2⟩
  left_inv c := by simp
  right_inv j := by simp

/-- The place of a kept leg among the kept legs. -/
def keptIndex {j : Fin D.numLegs} (hj : j ∈ keptLegs f D.colour) :
    Fin (keptLegs f D.colour).card :=
  (Finset.orderIsoOfFin (keptLegs f D.colour) rfl).symm ⟨j, hj⟩

theorem keptIndex_ne {i j : Fin D.numLegs} (hi : i ∈ keptLegs f D.colour)
    (hj : j ∈ keptLegs f D.colour) (h : i ≠ j) : D.keptIndex f hi ≠ D.keptIndex f hj := fun e =>
  h (congrArg Subtype.val ((Finset.orderIsoOfFin _ rfl).symm.injective e))

/-- The numbering of kept legs after the kept leg `a` is gone. -/
def keptSkipIndex (ha : a ∈ keptLegs f D.colour) :
    Fin (keptLegs f (skipColour D.colour a)).card ≃ Fin ((keptLegs f D.colour).card - 1) :=
  (Finset.orderIsoOfFin (keptLegs f (skipColour D.colour a)) rfl).toEquiv.trans
    ((D.keptSkip f ha).trans
      ((((Finset.orderIsoOfFin (keptLegs f D.colour) rfl).toEquiv.symm).subtypeEquiv
        (q := fun i => i ≠ D.keptIndex f ha) (fun j => by simp [keptIndex])).trans
          (skipEquiv (D.keptIndex f ha)).symm))

theorem keptSkipIndex_apply (ha : a ∈ keptLegs f D.colour) {j : Fin D.numLegs} (hja : j ≠ a)
    (hj : j ∈ keptLegs f D.colour)
    (hc : (skipEquiv a).symm ⟨j, hja⟩ ∈ keptLegs f (skipColour D.colour a)) :
    D.keptSkipIndex f ha ((Finset.orderIsoOfFin (keptLegs f (skipColour D.colour a)) rfl).symm
        ⟨(skipEquiv a).symm ⟨j, hja⟩, hc⟩) =
      (skipEquiv (D.keptIndex f ha)).symm ⟨D.keptIndex f hj, D.keptIndex_ne f hj ha hja⟩ := by
  simp only [keptSkipIndex, Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.apply_symm_apply]
  refine congrArg _ (Subtype.ext ?_)
  simp [keptSkip, keptIndex, -val_skipEquiv]
  rfl

theorem colour_keptSkipIndex (ha : a ∈ keptLegs f D.colour)
    (i : Fin (keptLegs f (skipColour D.colour a)).card) :
    keptColour f D.colour (skipEquiv (D.keptIndex f ha) (D.keptSkipIndex f ha i)).1 =
      keptColour f (skipColour D.colour a) i := by
  simp [keptSkipIndex, keptColour, skipColour, keptSkip]

set_option backward.isDefEq.respectTransparency false in
/-- Attaching legs commutes with grafting one kept leg at another. -/
theorem attachLegs_graft (ha : a ∈ keptLegs f D.colour) {b : Fin D.numLegs}
    (hb : b ∈ keptLegs f D.colour) (hab : b ≠ a)
    (hcard : (attachedLegs f (skipColour D.colour a)).card = (attachedLegs f D.colour).card)
    (o : Fin (attachedLegs f (skipColour D.colour a)).card ≃
      attachedLegs f (skipColour D.colour a)) :
    Nonempty (((D.graft a b hab).attachLegs f o).Iso
      ((D.attachLegs f ((finCongr hcard.symm).trans (o.trans (D.attachedSkip f ha)))).graft
        (D.keptIndex f ha) (D.keptIndex f hb) (D.keptIndex_ne f hb ha hab))) := by
  refine ⟨Iso.ofParam (Equiv.refl (Fin (D.numVertices + 1))) ?_
    (D.keptSkipIndex f ha) (D.colour_keptSkipIndex f ha)
    (Sum.map D.mate Fin.rev)
    (Sum.map id (attachEnd (D.graft a b hab).numPoints f (skipColour D.colour a) o) ∘
      D.graftEnd a b hab) ?_
    (fun e => (D.attachLegs f
        ((finCongr hcard.symm).trans (o.trans (D.attachedSkip f ha)))).graftEnd
      (D.keptIndex f ha) (D.keptIndex f hb) (D.keptIndex_ne f hb ha hab)
      (Sum.map (Sum.map id (attachEnd D.numPoints f D.colour
        ((finCongr hcard.symm).trans (o.trans (D.attachedSkip f ha))))) id e))
    (fun e => ?_) (fun e => ?_) (fun e => ?_)⟩
  · exact congrArg (attachPoints D.numPoints) hcard
  · exact (Function.bijective_id.sumMap (attachEnd_bijective _ f _ o)).2.comp
      (D.graftEnd_bijective a b hab).2
  · exact ((D.graft a b hab).mate_attachLegs f o _).trans
      (congrArg (Sum.map id _) (D.mate_graft a b hab e))
  · refine ((D.attachLegs f ((finCongr hcard.symm).trans
        (o.trans (D.attachedSkip f ha)))).mate_graft _ _ _ _).trans (congrArg _ ?_)
    rcases e with x | i
    · exact congrArg Sum.inl (D.mate_attachLegs f ((finCongr hcard.symm).trans
          (o.trans (D.attachedSkip f ha))) x)
    · rfl
  · apply endVal_injective
    have K : ∀ i : Fin (keptLegs f D.colour).card, _ :=
      fun i => (D.attachLegs f ((finCongr hcard.symm).trans (o.trans (D.attachedSkip f ha))))
        |>.graftEnd_legEnd (D.keptIndex f ha) (D.keptIndex f hb) (D.keptIndex_ne f hb ha hab) i
    have P : ∀ q : Σ y, Fin (attachPoints D.numPoints (attachedLegs f D.colour).card y), _ :=
      fun q => (D.attachLegs f ((finCongr hcard.symm).trans (o.trans (D.attachedSkip f ha))))
        |>.graftEnd_pointEnd (D.keptIndex f ha) (D.keptIndex f hb) (D.keptIndex_ne f hb ha hab) q
    simp only [keptIndex] at K P
    rcases e with (⟨w, i⟩ | ⟨y, j⟩ | j) | i
    · simp [graftEnd, relabelEnd, endVal]
      rfl
    · simp [graftEnd, relabelEnd, endVal, attachEnd_point]
    · have hna := (D.notMem_attachedLegs_iff f).2 ha
      have hba : (Finset.orderIsoOfFin (keptLegs f D.colour) rfl).symm ⟨b, hb⟩ ≠
          (Finset.orderIsoOfFin _ rfl).symm ⟨a, ha⟩ := D.keptIndex_ne f hb ha hab
      rcases eq_or_ne j a with rfl | hja
      · simp [graftEnd_legEnd, K, relabelEnd, endVal, attachEnd, hna, keptIndex]
        rfl
      rcases eq_or_ne j b with rfl | hjb
      · simp [graftEnd_legEnd, K, relabelEnd, endVal, attachEnd,
          (D.notMem_attachedLegs_iff f).2 hb, hja, keptIndex, hba]
        rfl
      · by_cases hj : j ∈ attachedLegs f D.colour
        · simp [graftEnd_legEnd, relabelEnd, endVal, attachEnd, hj, hja, hjb,
            mem_attachedLegs_skip, -val_skipEquiv, -val_skipEquiv_symm]
          rfl
        · have hk := (D.notMem_attachedLegs_iff f).1 hj
          have h1 : (Finset.orderIsoOfFin (keptLegs f D.colour) rfl).symm ⟨j, hk⟩ ≠
            (Finset.orderIsoOfFin _ rfl).symm ⟨a, ha⟩ := D.keptIndex_ne f hk ha hja
          have h2 : (Finset.orderIsoOfFin (keptLegs f D.colour) rfl).symm ⟨j, hk⟩ ≠
            (Finset.orderIsoOfFin _ rfl).symm ⟨b, hb⟩ := D.keptIndex_ne f hk hb hjb
          simp [graftEnd_legEnd, K, relabelEnd, endVal, attachEnd, hj, hja, hjb, h1, h2,
            mem_attachedLegs_skip, keptIndex, -val_skipEquiv,
            -val_skipEquiv_symm]
          exact congrArg Fin.val (D.keptSkipIndex_apply f ha hja hk _)
    · fin_cases i
      · simp [graftEnd, relabelEnd, endVal]
        rfl
      · simp [graftEnd_one, relabelEnd, endVal, attachEnd, mem_attachedLegs_skip,
          (D.notMem_attachedLegs_iff f).2 hb, keptIndex,
          -val_skipEquiv, -val_skipEquiv_symm]
        exact congrArg Fin.val (D.keptSkipIndex_apply f ha hab hb _)

end Kept

section Attached

variable {C' : Type*} (D : JacobiDiagram X C) (f : C → Option C') {a : Fin D.numLegs}

/-- The attached legs: one of them, or one of the others numbered among all but that one. -/
def attachedOption (ha : a ∈ attachedLegs f D.colour) :
    Option (attachedLegs f (skipColour D.colour a)) ≃ attachedLegs f D.colour where
  toFun
    | none => ⟨a, ha⟩
    | some c => ⟨(skipEquiv a c.1).1, (D.mem_attachedLegs_skip f c.1).1 c.2⟩
  invFun j := if h : j.1 = a then none else some ⟨(skipEquiv a).symm ⟨j.1, h⟩, by
    rw [mem_attachedLegs_skip, Equiv.apply_symm_apply]
    exact j.2⟩
  left_inv
    | none => dif_pos rfl
    | some c => (dif_neg (skipEquiv a c.1).2).trans (by simp)
  right_inv j := by
    by_cases h : j.1 = a
    · simp only [dif_pos h]
      exact Subtype.ext h.symm
    · simp [dif_neg h]

theorem card_attachedLegs_skip (ha : a ∈ attachedLegs f D.colour) :
    (attachedLegs f D.colour).card = (attachedLegs f (skipColour D.colour a)).card + 1 := by
  simpa using (Fintype.card_congr (D.attachedOption f ha)).symm

/-- The order in which `a` comes at the place `q` and the other legs as in `o`. -/
def insertOrder (ha : a ∈ attachedLegs f D.colour)
    (o : Fin (attachedLegs f (skipColour D.colour a)).card ≃
      attachedLegs f (skipColour D.colour a))
    (q : Fin ((attachedLegs f (skipColour D.colour a)).card + 1)) :
    Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour :=
  (finCongr (D.card_attachedLegs_skip f ha)).trans
    ((finSuccEquiv' q).trans ((Equiv.optionCongr o).trans (D.attachedOption f ha)))

theorem val_insertOrder_symm (ha : a ∈ attachedLegs f D.colour)
    (o : Fin (attachedLegs f (skipColour D.colour a)).card ≃
      attachedLegs f (skipColour D.colour a))
    (q : Fin ((attachedLegs f (skipColour D.colour a)).card + 1))
    (j : attachedLegs f D.colour) :
    ((D.insertOrder f ha o q).symm j : ℕ) =
      if h : j.1 = a then (q : ℕ) else
        (q.succAbove (o.symm ⟨(skipEquiv a).symm ⟨j.1, h⟩, by
          rw [mem_attachedLegs_skip, Equiv.apply_symm_apply]
          exact j.2⟩) : ℕ) := by
  have he : ∀ x, o.optionCongr.symm x = x.map o.symm := fun _ => rfl
  by_cases h : j.1 = a <;> simp [insertOrder, attachedOption, h, he]

set_option backward.isDefEq.respectTransparency false in
/-- Exchanging two attached legs exchanges their points. -/
theorem attachLegs_swap (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour)
    (i j : Fin (attachedLegs f D.colour).card)
    (hi : (i : ℕ) < attachPoints D.numPoints (attachedLegs f D.colour).card (.inl (Fin.last _)))
    (hj : (j : ℕ) < attachPoints D.numPoints (attachedLegs f D.colour).card (.inl (Fin.last _))) :
    D.attachLegs f ((Equiv.swap i j).trans o) = (D.attachLegs f o).rewire
      (Equiv.swap (pointEnd (.inl (Fin.last _)) ⟨i, hi⟩)
          (pointEnd (.inl (Fin.last _)) ⟨j, hj⟩)) := by
  let o' := (Equiv.swap i j).trans o
  let g : Equiv.Perm (D.attachLegs f o).Ends :=
    Equiv.swap (pointEnd (.inl (Fin.last _)) ⟨i, hi⟩) (pointEnd (.inl (Fin.last _)) ⟨j, hj⟩)
  have key : ∀ x : D.Ends, Sum.map id (attachEnd D.numPoints f D.colour o') x =
      g (Sum.map id (attachEnd D.numPoints f D.colour o) x) := by
    rintro (⟨w, k⟩ | ⟨y, p⟩ | l)
    · exact (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)).symm
    · simp only [Sum.map_inr, attachEnd_point]
      refine (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm <;>
      · intro h
        have := congrArg endVal h
        rcases y with c | c <;>
          simp [endVal, attachComponent, (Fin.castSucc_lt_last _).ne] at this
    · by_cases hl : l ∈ attachedLegs f D.colour
      · apply endVal_injective
        simp only [Sum.map_inr, attachEnd, dif_pos hl, o', g, Equiv.symm_trans_apply,
            Equiv.symm_swap]
        rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
        split_ifs <;> simp_all [endVal, Fin.ext_iff]
      · simp only [Sum.map_inr, attachEnd, dif_neg hl]
        exact (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)).symm
  refine ext_of_mate rfl (funext fun e => ?_)
  obtain ⟨x, rfl⟩ := (Function.bijective_id.sumMap
    (attachEnd_bijective D.numPoints f D.colour o')).2 e
  refine (D.mate_attachLegs f o' x).trans ((key _).trans ?_)
  refine Eq.trans ?_ (congrArg ((D.attachLegs f o).rewire g).mate (key x)).symm
  exact (congrArg g (D.mate_attachLegs f o x).symm).trans
    (rewire_mate (D.attachLegs f o) g _).symm

set_option backward.isDefEq.respectTransparency false in
/-- A rotation of the order gives an isomorphic diagram. -/
def isoAttachRotate (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour) (r : ℕ) :
    (D.attachLegs f ((finRotate _ ^ r).trans o)).Iso (D.attachLegs f o) where
  vertexEquiv := Equiv.refl _
  rotation _ := 0
  numPoints_eq := rfl
  pointPerm
    | .inl c => finRotate _ ^ (if c = Fin.last _ then r else 0)
    | .inr _ => 1
  isRenumbering := ⟨fun c => ⟨_, rfl⟩, fun _ => rfl⟩
  legEquiv := Equiv.refl (Fin (keptLegs f D.colour).card)
  colour_comp _ := rfl
  mate_comm e := by
    let o' := (finRotate _ ^ r).trans o
    obtain ⟨x, rfl⟩ := (Function.bijective_id.sumMap
      (attachEnd_bijective D.numPoints f D.colour o')).2 e
    have key : ∀ x : D.Ends, relabelEnd (Equiv.refl (Fin D.numVertices)) (fun _ => 0) rfl
        (fun y => ((match y with
          | .inl c => finRotate _ ^ (if c = Fin.last _ then r else 0)
          | .inr _ => 1 : Equiv.Perm (Fin ((D.attachLegs f o').numPoints y))) : _ → _))
        (Equiv.refl (Fin (keptLegs f D.colour).card))
        (Sum.map id (attachEnd D.numPoints f D.colour o') x) =
        Sum.map id (attachEnd D.numPoints f D.colour o) x := by
      intro x
      apply endVal_injective
      rcases x with ⟨w, k⟩ | ⟨c | c, p⟩ | l
      · simp [relabelEnd, endVal]
      · simp [relabelEnd, endVal, attachEnd, (Fin.castSucc_lt_last c).ne]
      · simp [relabelEnd, endVal, attachEnd]
      · by_cases hl : l ∈ attachedLegs f D.colour
        · have hm : (D.attachLegs f o').numPoints (.inl (Fin.last _)) =
            (attachedLegs f D.colour).card := by
            show attachPoints D.numPoints (attachedLegs f D.colour).card (.inl (Fin.last _)) = _
            simp [attachPoints]
          have hval := val_finRotate_pow r ((finRotate _ ^ r).symm (o.symm ⟨l, hl⟩))
          rw [Equiv.apply_symm_apply] at hval
          simp [relabelEnd, endVal, attachEnd, hl, val_finRotate_pow, hm, o', hval]
        · simp [relabelEnd, endVal, attachEnd, hl]
    refine (congrArg _ (D.mate_attachLegs f o' x)).trans ((key _).trans ?_)
    exact (D.mate_attachLegs f o x).symm.trans (congrArg _ (key x).symm)

/-- The legs left after attaching do not see the attached leg `a` leave. -/
def keptSkipEquiv (ha : a ∈ attachedLegs f D.colour) :
    keptLegs f (skipColour D.colour a) ≃ keptLegs f D.colour where
  toFun c := ⟨(skipEquiv a c.1).1, (D.mem_keptLegs_skip f c.1).1 c.2⟩
  invFun j := ⟨(skipEquiv a).symm ⟨j.1, fun h => (D.notMem_attachedLegs_iff f).2 j.2 (h ▸ ha)⟩, by
    rw [mem_keptLegs_skip, Equiv.apply_symm_apply]
    exact j.2⟩
  left_inv c := by simp
  right_inv j := by simp

/-- The numbering of kept legs after the attached leg `a` is gone. -/
def keptSkipFin (ha : a ∈ attachedLegs f D.colour) :
    Fin (keptLegs f (skipColour D.colour a)).card ≃ Fin (keptLegs f D.colour).card :=
  (Finset.orderIsoOfFin (keptLegs f (skipColour D.colour a)) rfl).toEquiv.trans
    ((D.keptSkipEquiv f ha).trans (Finset.orderIsoOfFin (keptLegs f D.colour) rfl).toEquiv.symm)

theorem keptSkipFin_apply (ha : a ∈ attachedLegs f D.colour) {j : Fin D.numLegs} (hja : j ≠ a)
    (hj : j ∈ keptLegs f D.colour)
    (hc : (skipEquiv a).symm ⟨j, hja⟩ ∈ keptLegs f (skipColour D.colour a)) :
    D.keptSkipFin f ha ((Finset.orderIsoOfFin (keptLegs f (skipColour D.colour a)) rfl).symm
        ⟨(skipEquiv a).symm ⟨j, hja⟩, hc⟩) = D.keptIndex f hj := by
  simp [keptSkipFin, keptSkipEquiv, keptIndex, -val_skipEquiv]

theorem colour_keptSkipFin (ha : a ∈ attachedLegs f D.colour)
    (i : Fin (keptLegs f (skipColour D.colour a)).card) :
    keptColour f D.colour (D.keptSkipFin f ha i) =
      keptColour f (skipColour D.colour a) i := by
  simp [keptSkipFin, keptColour, skipColour, keptSkipEquiv]

set_option backward.isDefEq.respectTransparency false in
/-- Grafting an attached leg at another one is merging it with its successor on the new circle. -/
theorem attachLegs_graft_attached (ha : a ∈ attachedLegs f D.colour)
    (o : Fin (attachedLegs f (skipColour D.colour a)).card ≃
      attachedLegs f (skipColour D.colour a))
    (q : Fin (attachedLegs f (skipColour D.colour a)).card)
    (hq : (q : ℕ) + 1 < attachPoints D.numPoints (attachedLegs f D.colour).card
      (.inl (Fin.last _))) :
    Nonempty (((D.graft a (skipEquiv a (o q).1).1 (skipEquiv a (o q).1).2).attachLegs f o).Iso
      ((D.attachLegs f (D.insertOrder f ha o q.castSucc)).mergePoints (.inl (Fin.last _))
          q hq)) := by
  set b : Fin D.numLegs := (skipEquiv a (o q).1).1
  have hab : b ≠ a := (skipEquiv a (o q).1).2
  have hb : b ∈ attachedLegs f D.colour := (D.mem_attachedLegs_skip f _).1 (o q).2
  let o₀ := D.insertOrder f ha o q.castSucc
  refine ⟨Iso.ofParamRotate (Equiv.refl (Fin (D.numVertices + 1)))
    (fun w : Fin (D.numVertices + 1) => if w = Fin.last _ then 2 else 0) ?_ (D.keptSkipFin f ha)
    (D.colour_keptSkipFin f ha) (Sum.map D.mate Fin.rev)
    (Sum.map id (attachEnd D.numPoints f (skipColour D.colour a) o) ∘ D.graftEnd a b hab) ?_
    (fun e => (D.attachLegs f o₀).mergeEnd (.inl (Fin.last _)) q hq
      (Sum.map (Sum.map id (attachEnd D.numPoints f D.colour o₀)) id e))
    (fun e => ?_) (fun e => ?_) (fun e => ?_)⟩
  · funext y
    show attachPoints D.numPoints (attachedLegs f (skipColour D.colour a)).card y =
      if y = .inl (Fin.last _) then attachPoints D.numPoints (attachedLegs f D.colour).card y - 1
      else attachPoints D.numPoints (attachedLegs f D.colour).card y
    rcases y with y | i
    · refine Fin.lastCases ?_ (fun c => ?_) y
      · simp [attachPoints, D.card_attachedLegs_skip f ha]
      · simp [attachPoints, (Fin.castSucc_lt_last c).ne]
    · simp [attachPoints]
  · exact (Function.bijective_id.sumMap (attachEnd_bijective _ f _ o)).2.comp
      (D.graftEnd_bijective a b hab).2
  · exact ((D.graft a b hab).mate_attachLegs f o _).trans
      (congrArg (Sum.map id _) (D.mate_graft a b hab e))
  · refine ((D.attachLegs f o₀).mate_mergePoints _ _ _ _).trans (congrArg _ ?_)
    rcases e with x | i
    · exact congrArg Sum.inl (D.mate_attachLegs f o₀ x)
    · rfl
  · apply endVal_injective
    have hlast : ∀ y, (Sum.inl (Fin.last _) : X.addCircle.Component) ≠ attachComponent y := by
      rintro (c | i) <;> simp [attachComponent, (Fin.castSucc_lt_last _).ne']
    rcases e with (⟨w, i⟩ | ⟨y, j⟩ | j) | i
    · simp [graftEnd, mergeEnd, relabelEnd, endVal, (Fin.castSucc_lt_last w).ne]
      rfl
    · simp [graftEnd, mergeEnd, relabelEnd, endVal, attachEnd_point, Ne.symm (hlast y)]
    · rcases eq_or_ne j a with rfl | hja
      · simp [graftEnd_legEnd, mergeEnd, relabelEnd, endVal, attachEnd, ha, o₀,
          val_insertOrder_symm]
        rfl
      rcases eq_or_ne j b with rfl | hjb
      · have hs : (skipEquiv a).symm ⟨b, hab⟩ = (o q).1 := (skipEquiv a).symm_apply_apply _
        simp [graftEnd_legEnd, mergeEnd, relabelEnd, endVal, attachEnd, hb, hja, o₀,
          val_insertOrder_symm, hs, Fin.succAbove, -val_skipEquiv, -val_skipEquiv_symm]
        rfl
      by_cases hj : j ∈ attachedLegs f D.colour
      · have hc : (skipEquiv a).symm ⟨j, hja⟩ ∈ attachedLegs f (skipColour D.colour a) := by
          rw [mem_attachedLegs_skip, Equiv.apply_symm_apply]; exact hj
        have hne : (o.symm ⟨_, hc⟩ : ℕ) ≠ q := fun h => hjb <| by
          have := congrArg (fun c => ((skipEquiv a c.1).1 : Fin D.numLegs))
            ((Equiv.symm_apply_eq o).1 (Fin.ext h))
          simpa [b, -val_skipEquiv] using this
        rcases lt_or_gt_of_ne hne with h | h
        · simp [graftEnd_legEnd, mergeEnd, relabelEnd, endVal, attachEnd, hj, hja, hjb, o₀, hc,
            val_insertOrder_symm, Fin.succAbove, Fin.lt_def, h, h.ne,
            show ¬ ((o.symm ⟨_, hc⟩ : ℕ) = q + 1) by omega,
            show ¬ ((q : ℕ) + 1 < o.symm ⟨_, hc⟩) by omega,
            -val_skipEquiv, -val_skipEquiv_symm]
        · simp [graftEnd_legEnd, mergeEnd, relabelEnd, endVal, attachEnd, hj, hja, hjb, o₀, hc,
            val_insertOrder_symm, Fin.succAbove, Fin.lt_def, h, not_lt.2 h.le, h.ne',
            show ¬ ((o.symm ⟨_, hc⟩ : ℕ) + 1 = q) by omega,
            -val_skipEquiv, -val_skipEquiv_symm]
      · have hk := (D.notMem_attachedLegs_iff f).1 hj
        simp [graftEnd_legEnd, mergeEnd, relabelEnd, endVal, attachEnd, hj, hja, hjb, o₀,
          mem_attachedLegs_skip, -val_skipEquiv, -val_skipEquiv_symm]
        exact congrArg Fin.val (D.keptSkipFin_apply f ha hja hk _)
    · fin_cases i
      · simp [graftEnd, mergeEnd, relabelEnd, endVal]
        rfl
      · have hc : (skipEquiv a).symm ⟨b, hab⟩ = (o q).1 := (skipEquiv a).symm_apply_apply _
        simp [graftEnd_one, mergeEnd, relabelEnd, endVal, attachEnd, hc, -val_skipEquiv,
          -val_skipEquiv_symm]

end Attached

end Canon.FiniteType.JacobiDiagram
