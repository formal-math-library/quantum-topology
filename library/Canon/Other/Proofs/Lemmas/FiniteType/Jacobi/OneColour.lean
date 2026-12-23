import Canon.Other.Proofs.FiniteType.Jacobi.Product
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Rotation

/-!
# Link relations between open diagrams of one colour

For legs of one colour the link relations follow from AS and IHX: the chosen leg is put on an
interval as its only vertex, and Kirchhoff's law says that the attachments at all other legs
cancel.

## Main definitions

* `Canon.FiniteType.JacobiSpace.pointFreePart`: the linear map that deletes the diagrams with a
  vertex on the skeleton.
-/

namespace Canon.FiniteType

open JacobiDiagram

variable {X : Skeleton} {C : Type*}

namespace JacobiDiagram

/-- Univalent ends without vertices on the skeleton, as legs. -/
def forgetEnd {ι : Type} {k : ι → ℕ} {L : ℕ} (h : ∀ x, k x = 0) :
    (Σ x, Fin (k x)) ⊕ Fin L → (Σ _ : (Skeleton.circles 0).Component, Fin 0) ⊕ Fin L :=
  Sum.elim (fun q => (Fin.cast (h q.1) q.2).elim0) Sum.inr

/-- Without vertices on the skeleton the univalent ends correspond to the legs. -/
theorem forgetEnd_bijective {ι : Type} {k : ι → ℕ} {L : ℕ} (h : ∀ x, k x = 0) :
    Function.Bijective (forgetEnd (L := L) h) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨x, p⟩ | j) (⟨x', p'⟩ | j') e
    · exact (Fin.cast (h x) p).elim0
    · exact (Fin.cast (h x) p).elim0
    · exact (Fin.cast (h x') p').elim0
    · exact congrArg Sum.inr (Sum.inr.inj e)
  · rintro (⟨x, p⟩ | j)
    · exact p.elim0
    · exact ⟨.inr j, rfl⟩

/-- A diagram without vertices on the skeleton as an open diagram. -/
def forgetSkeleton (D : JacobiDiagram X C) (h : ∀ x, D.numPoints x = 0) :
    JacobiDiagram (Skeleton.circles 0) C :=
  D.reboundary D.colour (forgetEnd h) (forgetEnd_bijective h)

/-- The edges of the diagram with the skeleton forgotten. -/
theorem mate_forgetSkeleton (D : JacobiDiagram X C) (h : ∀ x, D.numPoints x = 0) (a : D.Ends) :
    (D.forgetSkeleton h).mate (Sum.map id (forgetEnd h) a) =
      Sum.map id (forgetEnd h) (D.mate a) :=
  D.mate_reboundary D.colour (forgetEnd h) (forgetEnd_bijective h) a

/-- Forgetting the empty skeleton carries isomorphisms over. -/
def Iso.forgetSkeleton {D D' : JacobiDiagram X C} (e : D.Iso D') (h : ∀ x, D.numPoints x = 0)
    (h' : ∀ x, D'.numPoints x = 0) : (D.forgetSkeleton h).Iso (D'.forgetSkeleton h') where
  vertexEquiv := e.vertexEquiv
  rotation := e.rotation
  numPoints_eq := rfl
  pointPerm _ := 1
  isRenumbering := Skeleton.isRenumbering_one _
  legEquiv := e.legEquiv
  colour_comp := e.colour_comp
  mate_comm a := by
    obtain ⟨b, rfl⟩ := (Function.bijective_id.sumMap (forgetEnd_bijective h)).2 a
    have key : ∀ x : D.Ends, relabelEnd e.vertexEquiv e.rotation
        (rfl : (fun _ : (Skeleton.circles 0).Component => 0) = _)
        (fun _ => (1 : Equiv.Perm (Fin 0))) e.legEquiv (Sum.map id (forgetEnd h) x) =
          Sum.map id (forgetEnd h') (relabelEnd e.vertexEquiv e.rotation e.numPoints_eq
            (fun x => e.pointPerm x) e.legEquiv x) := by
      rintro (⟨w, i⟩ | ⟨y, p⟩ | j)
      · rfl
      · exact (Fin.cast (h y) p).elim0
      · rfl
    show relabelEnd e.vertexEquiv e.rotation
        (rfl : (fun _ : (Skeleton.circles 0).Component => 0) = _)
        (fun _ => (1 : Equiv.Perm (Fin 0))) e.legEquiv
        ((D.forgetSkeleton h).mate (Sum.map id (forgetEnd h) b)) =
      (D'.forgetSkeleton h').mate (relabelEnd e.vertexEquiv e.rotation
        (rfl : (fun _ : (Skeleton.circles 0).Component => 0) = _)
        (fun _ => (1 : Equiv.Perm (Fin 0))) e.legEquiv (Sum.map id (forgetEnd h) b))
    exact (congrArg _ (D.mate_forgetSkeleton h b)).trans ((key _).trans
      ((congrArg _ (e.mate_comm b)).trans
        ((D'.mate_forgetSkeleton h' _).symm.trans (congrArg _ (key b).symm))))

/-- The place of an end once the leg `a` has become the only vertex on an interval. -/
def pinEnd (E : JacobiDiagram (Skeleton.circles 0) C) (a : Fin E.numLegs) :
    (Σ x, Fin (E.numPoints x)) ⊕ Fin E.numLegs →
      (Σ _ : Skeleton.interval.Component, Fin 1) ⊕ Fin (E.numLegs - 1)
  | .inl ⟨x, _⟩ => x.elim Fin.elim0 Fin.elim0
  | .inr j => if h : j = a then .inl ⟨.inr 0, 0⟩ else
      .inr ⟨if a < j then j - 1 else j, by
        have := j.2; have := a.2; have := Fin.val_ne_of_ne h
        split_ifs <;> omega⟩

/-- Pinning one leg is a bijection of univalent ends. -/
theorem pinEnd_bijective (E : JacobiDiagram (Skeleton.circles 0) C) (a : Fin E.numLegs) :
    Function.Bijective (E.pinEnd a) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro (⟨x | x, p⟩ | j) (⟨x' | x', p'⟩ | j') e
    all_goals try exact x.elim0
    all_goals try exact x'.elim0
    simp only [pinEnd] at e
    split_ifs at e <;> grind
  · have := a.2
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    simp
    omega

/-- The diagram with the leg `a` turned into the only vertex on an interval. -/
def pinLeg (E : JacobiDiagram (Skeleton.circles 0) C) (a : Fin E.numLegs) :
    JacobiDiagram Skeleton.interval C :=
  E.reboundary (k := fun _ => 1)
    (fun c : Fin (E.numLegs - 1) => E.colour ⟨if (c : ℕ) < a then c else c + 1, by
      have := c.2; split_ifs <;> omega⟩)
    (E.pinEnd a) (E.pinEnd_bijective a)

set_option backward.isDefEq.respectTransparency false in
/-- Grafting at another leg is attaching the edge torn off the interval. -/
theorem nonempty_iso_graft_pinLeg (E : JacobiDiagram (Skeleton.circles 0) C) (a b : Fin E.numLegs)
    (hb : b ≠ a) (b' : Fin (E.pinLeg a).numLegs)
    (hb' : (b' : ℕ) = if a < b then (b : ℕ) - 1 else b)
    (hc : 0 < (E.pinLeg a).numPoints (.inr 0))
    (h : ∀ x, ((E.pinLeg a).pointGraft (.inr 0) hc (legEnd b')).numPoints x = 0) :
    Nonempty ((E.graft a b hb).Iso
      (((E.pinLeg a).pointGraft (.inr 0) hc (legEnd b')).forgetSkeleton h)) := by
  refine ⟨Iso.ofParam (Equiv.refl (Fin (E.numVertices + 1)))
    (funext fun x => x.elim Fin.elim0 Fin.elim0) (Equiv.refl (Fin (E.numLegs - 1))) (fun _ => rfl)
    (Sum.map E.mate Fin.rev) (E.graftEnd a b hb) (E.graftEnd_bijective a b hb).2
    (fun e => Sum.map id (forgetEnd h)
      ((E.pinLeg a).pointGraftEnd (.inr 0) hc (legEnd b')
      (Sum.map (Sum.map id (E.pinEnd a)) id e)))
    (E.mate_graft a b hb) (fun e => ?_) (fun e => ?_)⟩
  · refine (mate_forgetSkeleton _ h _).trans (congrArg _ ?_)
    refine ((E.pinLeg a).mate_pointGraft _ hc _ _).trans (congrArg _ ?_)
    rcases e with x | i
    · exact congrArg Sum.inl (E.mate_reboundary _ _ (E.pinEnd_bijective a) x)
    · rfl
  · have hlt : (Fin.mk (if a < b then (b : ℕ) - 1 else b) (hb' ▸ b'.2) : Fin
        (E.numLegs - 1)) = b' :=
      Fin.ext hb'.symm
    apply endVal_injective
    rcases e with (⟨w, k⟩ | ⟨x | x, p⟩ | j) | i
    · simp [graftEnd, pointGraftEnd, tornEnd, relabelEnd, endVal]
      rfl
    · exact x.elim0
    · exact x.elim0
    · rcases eq_or_ne j a with rfl | hj
      · simp [graftEnd, pointGraftEnd, tornEnd, pinEnd, relabelEnd, endVal]
        rfl
      rcases eq_or_ne j b with rfl | hjb
      · simp [graftEnd, pointGraftEnd, pinEnd, relabelEnd, endVal, hj, ← hlt]
        rfl
      · have hne : (if a < j then (j : ℕ) - 1 else j) ≠ b' := by
          rw [hb']
          have := Fin.val_ne_of_ne hj
          have := Fin.val_ne_of_ne hjb
          have := Fin.val_ne_of_ne hb
          simp only [Fin.lt_def]
          split_ifs <;> omega
        simp [graftEnd, pointGraftEnd, tornEnd, pinEnd, forgetEnd, relabelEnd, endVal, hj, hjb,
          hne, Fin.ext_iff]
        rfl
    · fin_cases i <;>
        simp [graftEnd, pointGraftEnd, tornEnd, forgetEnd, relabelEnd, endVal, ← hlt] <;> rfl

end JacobiDiagram

namespace JacobiSpace

variable (R : Type*) [CommRing R]

open Classical in
/-- The open diagram of a diagram without vertices on the skeleton, zero for the others. -/
noncomputable def forgetClass (D : JacobiDiagram X C) : OpenJacobiSpace R C :=
  if h : ∀ x, D.numPoints x = 0 then cls R (D.forgetSkeleton h) else 0

/-- Without vertices on the skeleton the class is that of the open diagram. -/
theorem forgetClass_of {D : JacobiDiagram X C} (h : ∀ x, D.numPoints x = 0) :
    forgetClass R D = cls R (D.forgetSkeleton h) :=
  dif_pos h

/-- With a vertex on the skeleton the class is zero. -/
theorem forgetClass_of_not {D : JacobiDiagram X C} {x : X.Component} (h : D.numPoints x ≠ 0) :
    forgetClass R D = 0 :=
  dif_neg fun h' => h (h' x)

set_option backward.isDefEq.respectTransparency false in
/-- The forgetting kills the relations. -/
theorem linearCombination_forgetClass (r : JacobiDiagram X C →₀ R) (hr : r ∈ jacobiRelations R) :
    Finsupp.linearCombination R (forgetClass R) r = 0 := by
  rcases hr with ((⟨D, D', ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, huw, he, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  · by_cases h : ∀ x, D.numPoints x = 0
    · have h' : ∀ x, D'.numPoints x = 0 := e.numPoints_eq ▸ h
      rw [forgetClass_of R h, forgetClass_of R h', cls_eq_of_iso (e.forgetSkeleton h h'), sub_self]
    · obtain ⟨x, hx⟩ := not_forall.1 h
      rw [forgetClass_of_not R hx, forgetClass_of_not R (D := D') (e.numPoints_eq ▸ hx), sub_self]
  · by_cases h : ∀ x, D.numPoints x = 0
    · have inj : Function.Injective (Sum.map id (forgetEnd h) : D.Ends → _) :=
        (Function.bijective_id.sumMap (forgetEnd_bijective h)).1
      have e₁ : (D.flipVertex w).forgetSkeleton h = (D.forgetSkeleton h).flipVertex w :=
        D.reboundary_rewire D.colour _ (forgetEnd_bijective h) _ _
          fun a => (inj.swap_apply (vertexEnd w 1) (vertexEnd w 2) a).symm
      rw [forgetClass_of R h, forgetClass_of R (D := D.flipVertex w) h, e₁, cls_flipVertex,
        add_neg_cancel]
    · obtain ⟨x, hx⟩ := not_forall.1 h
      rw [forgetClass_of_not R hx, forgetClass_of_not R (D := D.flipVertex w) hx, add_zero]
  · by_cases h : ∀ x, D.numPoints x = 0
    · have inj : Function.Injective (Sum.map id (forgetEnd h) : D.Ends → _) :=
        (Function.bijective_id.sumMap (forgetEnd_bijective h)).1
      let E := D.forgetSkeleton h
      have hg : ∀ a, Sum.map id (forgetEnd h) (D.ihxCycle u i w j a) =
          E.ihxCycle u i w j (Sum.map id (forgetEnd h) a) := fun a => by
        exact (inj.swap_apply (vertexEnd u (i + 1)) (vertexEnd u (i + 2)) _).symm.trans
          (congrArg (Equiv.swap _ _)
            (inj.swap_apply (vertexEnd u (i + 2)) (vertexEnd w (j + 1)) a).symm)
      have e₁ : (D.rewire (D.ihxCycle u i w j)).forgetSkeleton h =
          E.rewire (E.ihxCycle u i w j) :=
        D.reboundary_rewire D.colour _ (forgetEnd_bijective h) _ _ hg
      have e₂ : (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)).forgetSkeleton h =
          E.rewire (E.ihxCycle u i w j * E.ihxCycle u i w j) :=
        D.reboundary_rewire D.colour _ (forgetEnd_bijective h) _ _ fun a =>
          (hg _).trans (congrArg _ (hg a))
      rw [forgetClass_of R h, forgetClass_of R (D := D.rewire _) h,
        forgetClass_of R (D := D.rewire _) h, e₁, e₂]
      refine cls_ihx E huw ?_
      exact (D.mate_forgetSkeleton h (vertexEnd u i)).trans (congrArg (Sum.map id _) he)
    · obtain ⟨x, hx⟩ := not_forall.1 h
      rw [forgetClass_of_not R hx, forgetClass_of_not R (D := D.rewire _) hx,
        forgetClass_of_not R (D := D.rewire _) hx, add_zero, add_zero]
  · have hT : T.numPoints x ≠ 0 := by omega
    have hS : (T.mergePoints x p hp).numPoints x ≠ 0 := by
      show (if x = x then T.numPoints x - 1 else T.numPoints x) ≠ 0
      rw [if_pos rfl]
      omega
    rw [forgetClass_of_not R hS, forgetClass_of_not R hT,
      forgetClass_of_not R (D := T.swapPoints x p hp) hT, sub_zero, add_zero]

/-- The linear map that deletes the diagrams with a vertex on the skeleton. -/
noncomputable def pointFreePart : StarredSpace R X C →ₗ[R] OpenJacobiSpace R C :=
  JacobiModule.lift (fun D => forgetClass R D.1)
    (linearCombination_val_eq_zero (linearCombination_forgetClass R))

variable {R}

/-- The part without vertices on the skeleton, on the class of a diagram. -/
theorem pointFreePart_mk (D : JacobiDiagram X C) (hD : D.HasNoClosedComponent) :
    pointFreePart R (JacobiModule.mk D hD) = forgetClass R D :=
  JacobiModule.lift_mk _ _ D hD

/-- The part without vertices on the skeleton, on a class in the relations' quotient. -/
theorem pointFreePart_cls {D : JacobiDiagram X C} (hD : D.HasNoClosedComponent) :
    pointFreePart R (cls R D) = forgetClass R D := by
  rw [cls_of hD, pointFreePart_mk]

/-- The place of a leg once the leg `a` is taken away. -/
def skipLeg (E : JacobiDiagram (Skeleton.circles 0) C) (a : Fin E.numLegs)
    (b : {b : Fin E.numLegs // b ≠ a}) : Fin (E.pinLeg a).numLegs :=
  ⟨if a < b.1 then (b.1 : ℕ) - 1 else b.1, by
    show _ < E.numLegs - 1
    have := b.1.2; have := a.2; have := Fin.val_ne_of_ne b.2
    split_ifs <;> omega⟩

/-- The legs other than `a` are the legs of the diagram with `a` pinned. -/
theorem skipLeg_bijective (E : JacobiDiagram (Skeleton.circles 0) C) (a : Fin E.numLegs) :
    Function.Bijective (skipLeg E a) := by
  refine ⟨fun p q e => ?_, fun j => ?_⟩
  · have := Fin.val_ne_of_ne p.2; have := Fin.val_ne_of_ne q.2
    have e' := congrArg Fin.val e
    simp only [skipLeg, Fin.lt_def] at e'
    refine Subtype.ext (Fin.ext ?_)
    split_ifs at e' <;> omega
  · have hj : (j : ℕ) < E.numLegs - 1 := j.2
    refine ⟨⟨⟨if (j : ℕ) < a then j else j + 1, by split_ifs <;> omega⟩, fun e => ?_⟩, Fin.ext ?_⟩
    · have e' := congrArg Fin.val e
      simp only at e'
      split_ifs at e' <;> omega
    · simp only [skipLeg, Fin.lt_def]
      split_ifs <;> omega

/-- Attaching the torn edge of the pinned leg next to another leg is grafting at that leg. -/
theorem pointFreePart_graftClass_pinLeg {E : JacobiDiagram (Skeleton.circles 0) C}
    (hE : E.HasNoClosedComponent) (a : Fin E.numLegs) (hc : 0 < (E.pinLeg a).numPoints (.inr 0))
    (b : {b : Fin E.numLegs // b ≠ a}) :
    pointFreePart R (graftClass R (E.pinLeg a) (.inr 0) hc (legEnd (skipLeg E a b))) =
      (JacobiModule.mk (E.graft a b.1 b.2) ((E.hasNoClosedComponent_graft _ _ _).2 hE) :
        OpenJacobiSpace R C) := by
  let D := E.pinLeg a
  have h0 : ∀ z, (D.pointGraft (.inr 0) hc (legEnd (skipLeg E a b))).numPoints z = 0 := fun z => by
    show (if z = .inr 0 then 1 - 1 else 1) = 0
    rcases z with z | z
    · exact z.elim0
    · rw [if_pos (congrArg Sum.inr (Subsingleton.elim _ _))]
  have hD : D.HasNoClosedComponent := hE.reboundary _ _ (E.pinEnd_bijective a)
  have hP : (D.pointGraft (.inr 0) hc (legEnd (skipLeg E a b))).HasNoClosedComponent :=
    (Classical.choice
      (D.graft_release (.inr 0) hc (E.colour a) (skipLeg E a b))).hasNoClosedComponent_iff.2
        ((JacobiDiagram.hasNoClosedComponent_graft (D.release (.inr 0) hc (E.colour a)) _ _ _).2
          (hD.reboundary _ _ (D.releaseEnd_bijective (.inr 0) hc)))
  rw [graftClass_of_ne D (.inr 0) hc (by simp), cls_of hP]
  refine (JacobiModule.lift_mk _ _ _ hP).trans ?_
  rw [forgetClass_of R h0, ← cls_of]
  exact (cls_eq_of_iso (Classical.choice
    (E.nonempty_iso_graft_pinLeg a b.1 b.2 (skipLeg E a b) rfl hc h0))).symm

/-- The graftings of a leg of an open diagram at all the other legs add up to zero. -/
theorem sum_mk_graft_eq_zero [Invertible (2 : R)] {E : JacobiDiagram (Skeleton.circles 0) C}
    (hE : E.HasNoClosedComponent) (a : Fin E.numLegs) :
    ∑ b : {b : Fin E.numLegs // b ≠ a}, (JacobiModule.mk (E.graft a b.1 b.2)
      ((E.hasNoClosedComponent_graft _ _ _).2 hE) : OpenJacobiSpace R C) = 0 := by
  let D := E.pinLeg a
  have hc : 0 < D.numPoints (.inr 0) := Nat.one_pos
  have hX : ∀ z : Skeleton.interval.Component, z = .inr 0 := by
    rintro (z | z)
    · exact z.elim0
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  have h := cls_sub_cls_movePerm (R := R) D (.inr 0) hc fun z hz => absurd (hX z) hz
  have hone : D.rewire (D.movePerm (.inr 0) (D.numPoints (.inr 0) - 1)) = D :=
    rewire_eq_self fun _ => rfl
  rw [hone, sub_self, eq_comm, neg_eq_zero] at h
  have hv : ∑ b : Fin D.numLegs,
      pointFreePart R (graftClass R D (.inr 0) hc (legEnd b)) = 0 := by
    rw [← map_sum, h, map_zero]
  refine Eq.trans ?_ hv
  rw [← (skipLeg_bijective E a).sum_comp fun b =>
    pointFreePart R (graftClass R D (.inr 0) hc (legEnd b))]
  exact Finset.sum_congr rfl fun b _ => (pointFreePart_graftClass_pinLeg hE a hc b).symm

/-- For one colour of legs there are no link relations beyond AS and IHX. -/
theorem linkRelations_eq_bot_of_subsingleton [Invertible (2 : R)] [Subsingleton C]
    [DecidableEq C] : linkRelations R (X := Skeleton.circles 0) (C := C) = ⊥ := by
  rw [linkRelations, Submodule.span_eq_bot]
  rintro v ⟨E, a, y, hg, hE, rfl⟩
  let G : {b : Fin E.numLegs // b ≠ a ∧ E.colour b = y} ≃ {b : Fin E.numLegs // b ≠ a} :=
    Equiv.subtypeEquivRight fun _ => ⟨And.left, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  exact (Fintype.sum_equiv G _ _ fun b => rfl).trans (sum_mk_graft_eq_zero hE a)

end JacobiSpace

end Canon.FiniteType
