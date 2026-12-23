import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.MapSkeleton

/-!
# Closing an interval and cutting a circle

Closing respects all relations; cutting respects them up to link relations, the place of the cut
being immaterial by the rotation invariance of classes on an interval.
-/

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type*}

namespace JacobiDiagram

/-- The vertices on every component moved `r` places on, cyclically. -/
def pointShift (D : JacobiDiagram X C) (r : ℕ) : Equiv.Perm D.Ends :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.sigmaCongrRight fun y => finRotate (D.numPoints y) ^ r) (Equiv.refl _))

/-- A power of a rotation has a power of it as inverse. -/
theorem exists_finRotate_pow_eq_inv {n : ℕ} (r : ℕ) :
    ∃ t : ℕ, finRotate n ^ t = (finRotate n ^ r)⁻¹ :=
  ⟨r * (orderOf (finRotate n) - 1), eq_inv_of_mul_eq_one_left <| by
    rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (orderOf_pos (finRotate n)), mul_comm, pow_mul, pow_orderOf_eq_one,
      one_pow]⟩

/-- The value of a family of permutations read at an equal index. -/
theorem val_perm_congr {ι : Type} {n : ι → ℕ} (π : ∀ x, Equiv.Perm (Fin (n x))) {x x' : ι}
    (h : x' = x) (p : Fin (n x)) :
    (π x' (Fin.cast (congrArg n h).symm p) : ℕ) = π x p := by
  subst h; rfl

/-- An isomorphism rotates the vertices on every component, by no step on an interval. -/
theorem exists_pointPerm_eq {D D' : JacobiDiagram X C} (i : D.Iso D') (x : X.Component) :
    ∃ r : ℕ, i.pointPerm x = finRotate _ ^ r := by
  rcases x with z | z
  exacts [i.isRenumbering.1 z, ⟨0, by rw [i.isRenumbering.2 z, pow_zero]⟩]

theorem pointShift_zero (D : JacobiDiagram X C) : D.pointShift 0 = 1 := by
  ext (w | ⟨y, p⟩ | j) <;> rfl

theorem pointShift_succ (D : JacobiDiagram X C) (r : ℕ) :
    D.pointShift (r + 1) = D.pointShift 1 * D.pointShift r := by
  ext (w | ⟨y, p⟩ | j) <;> simp [pointShift, pow_succ']

set_option backward.isDefEq.respectTransparency false in
/-- Moving all vertices one place on and then the first vertex of `c` to its last place moves the
vertices of the other components only. -/
theorem movePerm_mul_pointShift (D : JacobiDiagram X C) (c : X.Component) :
    D.movePerm c (D.numPoints c - 1) * D.pointShift 1 = Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.sigmaCongrRight fun y =>
        finRotate (D.numPoints y) ^ (if y = c then 0 else 1)) (Equiv.refl _)) := by
  refine Equiv.ext fun a => ?_
  rw [Equiv.Perm.mul_apply]
  rcases a with w | ⟨y, p⟩ | j
  · exact D.movePerm_inl c _ w
  · show D.movePerm c _ (pointEnd y ((finRotate (D.numPoints y) ^ 1) p)) =
      pointEnd y ((finRotate (D.numPoints y) ^ (if y = c then 0 else 1)) p)
    rcases eq_or_ne y c with rfl | hy
    · have hp := p.2
      rw [D.movePerm_pointEnd y _ (by omega)]
      refine congrArg (pointEnd y) (Fin.ext ?_)
      simp only [val_finRotate_pow, if_true, pow_zero, Equiv.Perm.one_apply]
      rcases eq_or_lt_of_le (show (p : ℕ) + 1 ≤ D.numPoints y from hp) with h | h
      · simp only [h, Nat.mod_self, if_true]
        omega
      · rw [Nat.mod_eq_of_lt h, if_neg (by omega), if_pos (by omega)]
        omega
    · rw [D.movePerm_pointEnd_of_ne c _ hy, if_neg hy]
  · exact D.movePerm_legEnd c _ j

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of diagrams on circles, with a rotation by `r` of all circles made part of the
pairing. -/
theorem Iso.rewire_pointShift {m : ℕ} {D D' : JacobiDiagram (Skeleton.circles m) C} (i : D.Iso D')
    (r : ℕ) : ∃ j : (D.rewire (D.pointShift r)).Iso D',
      ∀ y, j.pointPerm y = i.pointPerm y * (finRotate (D.numPoints y) ^ r)⁻¹ := by
  refine ⟨{ vertexEquiv := i.vertexEquiv
            rotation := i.rotation
            numPoints_eq := i.numPoints_eq
            pointPerm := fun y =>
              (i.pointPerm y * (finRotate (D.numPoints y) ^ r)⁻¹ :
                Equiv.Perm (Fin (D.numPoints y)))
            isRenumbering := ⟨fun z => ?_, fun z => z.elim0⟩
            legEquiv := i.legEquiv
            colour_comp := i.colour_comp
            mate_comm := fun a => ?_ }, fun _ => rfl⟩
  · obtain ⟨s, hs⟩ := i.isRenumbering.1 z
    obtain ⟨t, ht⟩ := exists_finRotate_pow_eq_inv (n := D.numPoints (.inl z)) r
    exact ⟨s + t, show i.pointPerm (.inl z) * (finRotate (D.numPoints (.inl z)) ^ r)⁻¹ =
      finRotate (D.numPoints (.inl z)) ^ (s + t) by rw [pow_add, ← hs, ← ht]⟩
  obtain ⟨b, rfl⟩ := (D.pointShift r).surjective a
  have key : ∀ b : D.Ends, relabelEnd i.vertexEquiv i.rotation i.numPoints_eq
      (fun y => (i.pointPerm y * (finRotate (D.numPoints y) ^ r)⁻¹ : Equiv.Perm _)) i.legEquiv
      (D.pointShift r b) =
      relabelEnd i.vertexEquiv i.rotation i.numPoints_eq (fun y => i.pointPerm y) i.legEquiv b := by
    intro b
    rcases b with w | ⟨y, p⟩ | j <;> simp [pointShift, relabelEnd]
  rw [rewire_mate]
  exact (key _).trans ((i.mate_comm b).trans (congrArg _ (key b).symm))

/-- Moving the vertices on every component commutes with changing the type of components. -/
theorem mapSkeleton_pointShift {Y : Skeleton} (D : JacobiDiagram X C)
    (e : X.Component ≃ Y.Component) (r : ℕ) :
    (D.rewire (D.pointShift r)).mapSkeleton e =
      (D.mapSkeleton e).rewire ((D.mapSkeleton e).pointShift r) := by
  refine D.mapSkeleton_rewire e _ _ fun a => ?_
  apply endVal_injective
  rcases a with w | ⟨x, p⟩ | b
  · rfl
  · show endVal (pointEnd (e x) (Fin.cast (D.mapSkeleton_numPoints e x).symm
        ((finRotate (D.numPoints x) ^ r) p)) : (D.mapSkeleton e).Ends) =
      endVal (pointEnd (e x) ((finRotate ((D.mapSkeleton e).numPoints (e x)) ^ r)
        (Fin.cast (D.mapSkeleton_numPoints e x).symm p)) : (D.mapSkeleton e).Ends)
    simp [val_finRotate_pow, D.mapSkeleton_numPoints e x]
  · rfl

end JacobiDiagram

namespace JacobiSpace

variable [DecidableEq C]

omit [DecidableEq C] in
/-- A renumbering that is allowed in an isomorphism does not change the class. -/
theorem cls_rewire_of_isRenumbering (D : JacobiDiagram X C)
    {π : ∀ y, Equiv.Perm (Fin (D.numPoints y))} (hπ : X.IsRenumbering π) :
    cls R (D.rewire (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.sigmaCongrRight π) (Equiv.refl _)))) = cls R D :=
  (cls_eq_of_iso (D := D)
    (D' := D.rewire (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.sigmaCongrRight π) (Equiv.refl _))))
    { vertexEquiv := Equiv.refl _
      rotation := fun _ => 0
      numPoints_eq := rfl
      pointPerm := π
      isRenumbering := hπ
      legEquiv := Equiv.refl _
      colour_comp := fun _ => rfl
      mate_comm := fun a => by
        have key : ∀ b : D.Ends, relabelEnd (Equiv.refl _) (fun _ => (0 : Fin 3)) rfl
            (fun y => π y) (Equiv.refl _) b = Equiv.sumCongr (Equiv.refl _)
              (Equiv.sumCongr (Equiv.sigmaCongrRight π) (Equiv.refl _)) b := by
          rintro (⟨w, i⟩ | ⟨x, q⟩ | j) <;> simp [relabelEnd]
        exact (key _).trans ((rewire_mate D _ a).symm.trans (congrArg _ (key a).symm)) }).symm

/-- When all components but `c` are circles, rotating the vertices changes nothing modulo link
relations. -/
theorem mkQ_cls_rewire_pointShift [Invertible (2 : R)] (c : X.Component)
    (hX : ∀ y, y ≠ c → y.isLeft) (D : JacobiDiagram X C) (r : ℕ) :
    (linkRelations R).mkQ (cls R (D.rewire (D.pointShift r))) =
      (linkRelations R).mkQ (cls R D) := by
  induction r with
  | zero => rw [pointShift_zero, rewire_one]
  | succ r ih =>
    refine Eq.trans ?_ ih
    let E := D.rewire (D.pointShift (r + 1))
    let F := D.rewire (D.pointShift r)
    have hE : E.rewire (E.movePerm c (E.numPoints c - 1)) =
        F.rewire (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.sigmaCongrRight fun y =>
          finRotate (F.numPoints y) ^ (if y = c then 0 else 1)) (Equiv.refl _))) := by
      refine (rewire_rewire D (D.pointShift (r + 1)) (E.movePerm c (E.numPoints c - 1))).trans
        (Eq.trans ?_ (rewire_rewire D (D.pointShift r) _).symm)
      let M : Equiv.Perm D.Ends := E.movePerm c (E.numPoints c - 1)
      exact congrArg D.rewire ((congrArg (M * ·) (D.pointShift_succ r)).trans
        ((mul_assoc M (D.pointShift 1) (D.pointShift r)).symm.trans
          (congrArg (· * D.pointShift r) (E.movePerm_mul_pointShift c))))
    have hF : cls R (E.rewire (E.movePerm c (E.numPoints c - 1))) = cls R F := by
      rw [hE]
      refine cls_rewire_of_isRenumbering F ⟨fun z => ⟨_, rfl⟩, fun z => ?_⟩
      have : (.inr z : X.Component) = c := by_contra fun h => by simpa using hX _ h
      simp [this]
    rw [← hF, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rcases Nat.eq_zero_or_pos (E.numPoints c) with h0 | hc
    · have h1 : E.rewire (E.movePerm c (E.numPoints c - 1)) = E := by
        rw [h0]; exact rewire_one
      rw [h1, sub_self]
      exact Submodule.zero_mem _
    · exact cls_sub_cls_movePerm_mem E c hc hX

omit [DecidableEq C] in
/-- Along a circle the vertices are only cyclically ordered: moving all of them on gives the same
class. -/
theorem cls_rewire_pointShift_circle (D : JacobiDiagram Skeleton.circle C) (r : ℕ) :
    cls R (D.rewire (D.pointShift r)) = cls R D :=
  cls_rewire_of_isRenumbering D ⟨fun _ => ⟨r, rfl⟩, fun c => c.elim0⟩

variable {k : ℕ}

/-- The class of the diagram with the interval closed. -/
noncomputable def closeClass (R : Type*) [CommRing R] (D : JacobiDiagram ⟨k, 1⟩ C) :
    StarredSpace R (Skeleton.circles (k + 1)) C :=
  cls R (D.mapSkeleton (closingComponents k))

/-- The class of the diagram with the last circle cut before its first vertex, modulo link
relations. -/
noncomputable def openClass (R : Type*) [CommRing R]
    (D : JacobiDiagram (Skeleton.circles (k + 1)) C) : MixedJacobiSpace R ⟨k, 1⟩ C :=
  (linkRelations R).mkQ (cls R (D.mapSkeleton (closingComponents k).symm))

omit [DecidableEq C] in
theorem linearCombination_closeClass (r : JacobiDiagram ⟨k, 1⟩ C →₀ R)
    (hr : r ∈ jacobiRelations R) : Finsupp.linearCombination R (closeClass R) r = 0 := by
  rcases hr with ((⟨D, D', ⟨i⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, a, w, b, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, closeClass]
  · obtain ⟨j, -⟩ := i.mapSkeleton (closingComponents k)
      (fun y => (i.pointPerm ((closingComponents k).symm y) :
        Equiv.Perm (Fin (D.numPoints ((closingComponents k).symm y)))))
      ⟨fun z => exists_pointPerm_eq i _, fun z => z.elim0⟩
      fun x p => val_perm_congr i.pointPerm ((closingComponents k).symm_apply_apply x) p
    rw [cls_eq_of_iso j, sub_self]
  · rw [D.mapSkeleton_flipVertex (closingComponents k) w]
    exact (congrArg (cls R (D.mapSkeleton (closingComponents k)) + ·)
        (cls_flipVertex (D.mapSkeleton (closingComponents k)) w)).trans
      (add_neg_cancel _)
  · rw [D.mapSkeleton_ihxCycle (closingComponents k),
      D.mapSkeleton_ihxCycle_sq (closingComponents k)]
    exact cls_ihx (D.mapSkeleton (closingComponents k)) huw
      ((D.mate_mapSkeleton (closingComponents k) (vertexEnd u a)).trans (congrArg _ h))
  · rw [cls_eq_of_iso (Classical.choice (T.mapSkeleton_mergePoints (closingComponents k) x p hp)),
      T.mapSkeleton_swapPoints (closingComponents k) x p hp, cls_stu]
    abel

theorem openClass_eq_of_iso [Invertible (2 : R)]
    {D D' : JacobiDiagram (Skeleton.circles (k + 1)) C}
    (i : D.Iso D') : openClass R D = openClass R D' := by
  obtain ⟨r, hr⟩ := i.isRenumbering.1 (Fin.last k)
  obtain ⟨j, hj⟩ := i.rewire_pointShift r
  let e := closingComponents k
  obtain ⟨l, -⟩ := j.mapSkeleton e.symm
    (fun y => (j.pointPerm (e y) : Equiv.Perm (Fin (D.numPoints (e y)))))
    ⟨fun z => j.isRenumbering.1 z.castSucc, fun z => by
      have h1 : ∀ y, y = .inl (Fin.last k) → j.pointPerm y = 1 := by
        rintro y rfl
        rw [hj, hr]
        exact mul_inv_cancel _
      exact h1 _ (closingComponents_inr k z)⟩
    fun x p => val_perm_congr j.pointPerm (e.apply_symm_apply x) p
  exact (mkQ_cls_rewire_pointShift (.inr 0)
      (by rintro (z | z) hz; exacts [rfl, absurd (congrArg Sum.inr (Subsingleton.elim z 0)) hz])
      (D.mapSkeleton e.symm) r).symm.trans
    (congrArg _ ((congrArg (cls R) (D.mapSkeleton_pointShift e.symm r)).symm.trans
      (cls_eq_of_iso l)))

theorem linearCombination_openClass [Invertible (2 : R)]
    (r : JacobiDiagram (Skeleton.circles (k + 1)) C →₀ R) (hr : r ∈ jacobiRelations R) :
    Finsupp.linearCombination R (openClass R) r = 0 := by
  rcases hr with ((⟨D, D', ⟨i⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, a, w, b, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  · rw [openClass_eq_of_iso i, sub_self]
  · simp only [openClass, D.mapSkeleton_flipVertex (closingComponents k).symm w, ← map_add]
    exact (congrArg _ ((congrArg (cls R (D.mapSkeleton (closingComponents k).symm) + ·)
      (cls_flipVertex (D.mapSkeleton (closingComponents k).symm) w)).trans
        (add_neg_cancel _))).trans
        (map_zero _)
  · simp only [openClass, D.mapSkeleton_ihxCycle (closingComponents k).symm,
      D.mapSkeleton_ihxCycle_sq (closingComponents k).symm, ← map_add]
    exact (congrArg _ (cls_ihx (D.mapSkeleton (closingComponents k).symm) huw
      ((D.mate_mapSkeleton (closingComponents k).symm (vertexEnd u a)).trans (congrArg _ h)))).trans
      (map_zero _)
  · simp only [openClass]
    rw [cls_eq_of_iso
        (Classical.choice (T.mapSkeleton_mergePoints (closingComponents k).symm x p hp)),
      T.mapSkeleton_swapPoints (closingComponents k).symm x p hp, cls_stu, map_sub]
    abel

end JacobiSpace

end Canon.FiniteType
