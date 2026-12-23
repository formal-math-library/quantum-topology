import Canon.Other.Proofs.FiniteType.Jacobi.ConnectedSum
import Canon.Other.Proofs.FiniteType.Jacobi.Symmetrization
import Canon.Other.Proofs.FiniteType.Wheeling.ColouredLegs
import Canon.Other.Proofs.Lemmas.FiniteType.Colour.Evaluation
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.ForgetSkeleton
import Canon.Other.Proofs.Lemmas.FiniteType.Strut.Series

/-!
# Evaluations that vanish

If symmetrisation after the wheeling map carries the disjoint union by one-colour diagrams to the
connected sum along the new circle, as the module form of the wheeling theorem says, then the
evaluation of a colour kills its product by an element of that colour all of whose diagrams have
legs.

## Main results

* `Canon.FiniteType.OpenJacobiSpace.evalColour_mapColour_mul_eq_zero`.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type*}

namespace JacobiDiagram

/-- Without legs and without a skeleton there are no internal vertices. -/
theorem numVertices_eq_zero_of_numLegs_eq_zero {D : JacobiDiagram (Skeleton.circles 0) C}
    (hD : D.HasNoClosedComponent) (h : D.numLegs = 0) : D.numVertices = 0 := by
  by_contra hv
  obtain ⟨b, -⟩ := hD ⟨0, Nat.pos_of_ne_zero hv⟩
  rcases b with ⟨x | x, p⟩ | j
  · exact x.elim0
  · exact x.elim0
  · exact (Fin.cast h j).elim0

/-- Attaching no legs and forgetting the skeleton is recolouring. -/
theorem forgetSkeleton_attachLegs {C' : Type*} (D : JacobiDiagram (Skeleton.circles 0) C)
    (f : C → Option C') (g : C → C') (hg : ∀ j, f (D.colour j) = some (g (D.colour j)))
    (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour)
    (h : ∀ x, (D.attachLegs f o).numPoints x = 0) :
    Nonempty ((D.mapColour g).Iso ((D.attachLegs f o).forgetSkeleton h)) := by
  have hk : ∀ j, j ∈ keptLegs f D.colour := fun j => by simp [keptLegs, hg]
  have ha : ∀ j, j ∉ attachedLegs f D.colour := fun j => by simp [attachedLegs, hg]
  let τ : Fin D.numLegs ≃ Fin (keptLegs f D.colour).card :=
    { toFun := fun j => (Finset.orderIsoOfFin (keptLegs f D.colour) rfl).symm ⟨j, hk j⟩
      invFun := fun i => (Finset.orderIsoOfFin (keptLegs f D.colour) rfl i).1
      left_inv := fun j => congrArg Subtype.val (OrderIso.apply_symm_apply _ ⟨j, hk j⟩)
      right_inv := fun i => OrderIso.symm_apply_apply _ i }
  refine ⟨Iso.ofParam (D := D.mapColour g) (D' := (D.attachLegs f o).forgetSkeleton h)
    (Equiv.refl (Fin D.numVertices)) (funext fun x => x.elim Fin.elim0 Fin.elim0) τ
    (fun j => ?_) D.mate id Function.surjective_id
    (fun a => Sum.map id (forgetEnd h) (Sum.map id (attachEnd D.numPoints f D.colour o) a))
    (fun _ => rfl)
    (fun a => (mate_forgetSkeleton _ h _).trans (congrArg _ (D.mate_attachLegs f o a)))
    fun a => ?_⟩
  · show keptColour f D.colour (τ j) = g (D.colour j)
    simp [keptColour, τ]
    exact Option.some_injective _ ((Option.some_get _).trans (hg j))
  · rcases a with w | ⟨x | x, p⟩ | j
    · exact congrArg Sum.inl (Prod.ext rfl (add_zero _))
    · exact x.elim0
    · exact x.elim0
    · refine congrArg Sum.inr ?_
      show _ = forgetEnd h (attachEnd D.numPoints f D.colour o (.inr j))
      simp [attachEnd, ha j, forgetEnd, τ]
      rfl

end JacobiDiagram

namespace JacobiSpace

/-- Reading a diagram with legs, closing the skeleton and forgetting it kills a stack on a diagram
with a vertex on the interval. -/
theorem pointFreePart_closeStrand_widen_mk_mul {D : JacobiDiagram Skeleton.interval Empty}
    (hD : D.HasNoClosedComponent) (hp : D.numPoints (.inr 0) ≠ 0)
    (v : StarredSpace R Skeleton.interval C) :
    pointFreePart R (closeStrand R
      (widen R (C := C) (JacobiModule.mk D hD) * v)) = 0 := by
  have hD' : (D.widen C).HasNoClosedComponent := hD
  rw [widen_mk, cls_of hD', mul_def]
  refine LinearMap.congr_fun (f := pointFreePart R ∘ₗ closeStrand R ∘ₗ
    stackProduct (JacobiModule.mk (D.widen C) hD')) (g := 0)
    (JacobiModule.linearMap_ext fun E hE => ?_) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, stackProduct_mk, closeStrand_mk,
    pointFreePart_cls, LinearMap.zero_apply]
  · refine forgetClass_of_not R (x := intervalToCircle (.inr 0)) ?_
    rw [mapSkeleton_numPoints]
    show E.numPoints (.inr 0) + D.numPoints (.inr 0) ≠ 0
    omega
  · exact (hD'.stack hE).reboundary _ _
      (mapSkeletonEnd_bijective ((D.widen C).stack E).numPoints intervalToCircle)

/-- On the circle of the connected sum, a factor with a vertex leaves no diagram free of the
circle. -/
theorem pointFreePart_closeStrand_widen_closingEquiv_symm [Invertible (2 : R)]
    {D : JacobiDiagram Skeleton.circle Empty} (hD : D.HasNoClosedComponent)
    (hp : D.numPoints (.inl 0) ≠ 0) (v : StarredSpace R Skeleton.interval C) :
    pointFreePart R (closeStrand R
      (widen R (C := C) ((closingEquiv R).symm (JacobiModule.mk D hD)) * v)) = 0 := by
  let E := D.mapSkeleton intervalToCircle.symm
  have hE : E.HasNoClosedComponent :=
    hD.reboundary _ _ (mapSkeletonEnd_bijective D.numPoints intervalToCircle.symm)
  have e : (closingEquiv R).symm (JacobiModule.mk D hD) = JacobiModule.mk E hE := by
    refine (LinearEquiv.symm_apply_eq _).2 ((closingEquiv_mk R E hE).trans ?_).symm
    rw [← cls_of hD]
    exact cls_eq_of_iso (Classical.choice (D.isoMapSkeletonSymm intervalToCircle.symm))
  rw [e]
  refine pointFreePart_closeStrand_widen_mk_mul hE ?_ v
  have : intervalToCircle (.inr 0) = .inl 0 := rfl
  rw [← this] at hp
  rw [← intervalToCircle.symm_apply_apply (.inr 0), mapSkeleton_numPoints]
  exact hp

variable [Algebra ℚ R]

/-- Symmetrising one of two colours and forgetting the circle is deleting the diagrams with legs
of that colour. -/
theorem pointFreePart_symmetrization (u : OpenJacobiSpace R (Fin 2)) :
    pointFreePart R (symmetrizeLegs R (X := Skeleton.circles 0) (finSuccEquiv 1) u) =
      OpenJacobiSpace.mapColour R (fun _ => (0 : Fin 1))
        (OpenJacobiSpace.killColour (0 : Fin 2) u) := by
  refine LinearMap.congr_fun
    (f := pointFreePart R ∘ₗ symmetrizeLegs R (X := Skeleton.circles 0) (finSuccEquiv 1))
    (g := OpenJacobiSpace.mapColour R (fun _ => (0 : Fin 1)) ∘ₗ
      OpenJacobiSpace.killColour (0 : Fin 2))
    (JacobiModule.linearMap_ext fun D hD => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, symmetrizeLegs_mk, attachMean, attachSum,
    map_smul, map_sum]
  have hA : ∀ o, (D.attachLegs (finSuccEquiv 1) o).HasNoClosedComponent := fun o =>
    hD.reboundary _ _ (attachEnd_bijective D.numPoints _ D.colour o)
  simp only [pointFreePart_cls (hA _)]
  by_cases h : ∀ j, D.colour j ≠ (0 : Fin 2)
  · have hf : ∀ j, finSuccEquiv 1 (D.colour j) = some (0 : Fin 1) := fun j => by
      obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero (h j)
      rw [hi, finSuccEquiv_succ, Subsingleton.elim i 0]
    have he : attachedLegs (finSuccEquiv 1) D.colour = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ => by simp [hf j]
    have hone : ∀ o, forgetClass R (D.attachLegs (finSuccEquiv 1) o) =
        cls R (D.mapColour fun _ => (0 : Fin 1)) := fun o => by
      have hx : ∀ x, (D.attachLegs (finSuccEquiv 1) o).numPoints x = 0 := fun x => by
        rcases x with x | x
        · induction x using Fin.lastCases with
          | last =>
            show attachPoints D.numPoints (attachedLegs (finSuccEquiv 1) D.colour).card
              (.inl (Fin.last _)) = 0
            rw [attachPoints, Sum.elim_inl, he]
            exact Fin.snoc_last _ _
          | cast x => exact x.elim0
        · exact x.elim0
      rw [forgetClass_of R hx]
      exact (cls_eq_of_iso (Classical.choice
        (D.forgetSkeleton_attachLegs (finSuccEquiv 1) (fun _ => 0) hf o hx))).symm
    rw [OpenJacobiSpace.killColour_mk_of_free hD h, OpenJacobiSpace.mapColour_mk,
      Finset.sum_congr rfl fun o _ => hone o, Finset.sum_const, Finset.card_univ,
      Fintype.card_equiv (Finset.equivFin _).symm, Fintype.card_fin, orderWeight, he,
      cls_of (show (D.mapColour fun _ => (0 : Fin 1)).HasNoClosedComponent from hD)]
    simp [← Nat.cast_smul_eq_nsmul R]
  · obtain ⟨j, hj⟩ := not_forall_not.1 h
    rw [OpenJacobiSpace.killColour_mk_of_leg hD hj, map_zero]
    refine (congrArg _ (Finset.sum_eq_zero fun o _ => ?_)).trans (smul_zero _)
    refine forgetClass_of_not R (D := D.attachLegs (finSuccEquiv 1) o)
      (x := .inl (Fin.last _)) ?_
    have hmem : j ∈ attachedLegs (finSuccEquiv 1) D.colour := by simp [attachedLegs, hj]
    show attachPoints D.numPoints (attachedLegs (finSuccEquiv 1) D.colour).card
      (.inl (Fin.last _)) ≠ 0
    rw [attachPoints, Sum.elim_inl, Fin.snoc_last]
    exact (Finset.card_pos.2 ⟨j, hmem⟩).ne'

end JacobiSpace

namespace OpenJacobiSpace

variable [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- Diagrams of positive degree have a leg. -/
theorem killColour_eq_zero_of_mem_degreePart {v : OpenJacobiSpace R Unit} {n : ℕ} (hn : n ≠ 0)
    (hv : v ∈ JacobiModule.degreePart R
      (fun D : JacobiDiagram (Skeleton.circles 0) Unit => D.HasNoClosedComponent) n) :
    killColour () v = 0 := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add, hu, hw, add_zero]
  | smul c u _ hu => rw [map_smul, hu, smul_zero]
  | mem u hu =>
    obtain ⟨D, hD, hd, rfl⟩ := hu
    rcases Nat.eq_zero_or_pos D.numLegs with h | h
    · refine absurd hd ?_
      rw [degree, numVertices_eq_zero_of_numLegs_eq_zero hD h, h,
        Finset.sum_eq_zero fun x _ => x.elim Fin.elim0 Fin.elim0]
      exact fun e => hn e.symm
    · exact killColour_mk_of_leg hD (j := ⟨0, h⟩) rfl

/-- In one colour, the wheeling map does not change the part without legs. -/
theorem killColour_wheelingMap (v : OpenJacobiSpace R Unit) :
    killColour () (wheelingMap R () v) = killColour () v := by
  have hL : ∀ w : OpenJacobiSpace R Unit, killColour () (wheelsLogOperator R () w) = 0 := by
    intro w
    obtain ⟨N, hN⟩ := exists_mem_legsBelow w
    rw [wheelsLogOperator_eq_sum hN, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [show modifiedBernoulli 0 = 0 by simp [modifiedBernoulli]]
    rw [map_smul]
    refine (congrArg _ ?_).trans (smul_zero _)
    refine LinearMap.congr_fun (f := killColour () ∘ₗ diagrammaticOperator R (wheel n) ())
      (g := 0) (JacobiModule.linearMap_ext fun D hD => ?_) w
    rw [LinearMap.comp_apply, diagrammaticOperator_mk, gluingSum, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h : IsGluingWithLegs (wheel n) D s.1
    · rw [gluingTerm_of h]
      rcases Nat.eq_zero_or_pos (glueLegs (wheel n) D s.1).numLegs with h0 | h0
      · have hv : n + D.numVertices = 0 := numVertices_eq_zero_of_numLegs_eq_zero h.2 h0
        omega
      · exact killColour_mk_of_leg h.2 (j := ⟨0, h0⟩) rfl
    · rw [gluingTerm_of_not h, map_zero]
  obtain ⟨N, hN⟩ := exists_mem_legsBelow v
  rw [wheelingMap_eq_sum (legsBelow_mono (Nat.le_succ N) hN), map_sum, Finset.sum_range_succ',
    Finset.sum_eq_zero fun j _ => by
      rw [map_smul, pow_succ', Module.End.mul_apply, hL, smul_zero]]
  simp

/-- For two colours: if symmetrisation after the wheeling map carries the disjoint union to the
connected sum, evaluating the first colour kills the product by a diagram with legs of it. -/
theorem evalColour_mapColour_mul_eq_zero_two [Invertible (2 : R)]
    (hmod : ∀ (b : OpenJacobiSpace R Unit) (u : OpenJacobiSpace R (Fin 2)),
      ∃ v, mixedSymmetrization R (finSuccEquiv 1)
        ((linkRelations R).mkQ (wheelingMap R 0 (mapColour R (fun _ => (0 : Fin 2)) b * u))) =
        connectedSumAction R (chi R (wheelingMap R () b)) v)
    {b : OpenJacobiSpace R Unit} (hb : killColour () b = 0) (u : OpenJacobiSpace R (Fin 2)) :
    evalColour (0 : Fin 2) (mapColour R (fun _ => (0 : Fin 2)) b * u) = 0 := by
  obtain ⟨v, hv⟩ := hmod b u
  obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ ((mixedClosingEquiv R).symm v)
  rw [LinearEquiv.eq_symm_apply] at hw
  set a := (closingEquiv R).symm (chi R (wheelingMap R () b)) with ha
  rw [← hw, show chi R (wheelingMap R () b) = closingEquiv R a from
    ((closingEquiv R).apply_symm_apply _).symm, connectedSumAction_mixedClosingEquiv] at hv
  have hzero : pointFreePart R (closeStrand R (widen R (C := Fin 1) a * w)) = 0 := by
    let Λ : OpenJacobiSpace R Unit →ₗ[R] OpenJacobiSpace R (Fin 1) :=
      pointFreePart R ∘ₗ closeStrand R ∘ₗ LinearMap.mulRight R w ∘ₗ widen R (C := Fin 1) ∘ₗ
        (closingEquiv R).symm.toLinearMap ∘ₗ chi R
    have hΛ : Λ = Λ ∘ₗ killColour () := JacobiModule.linearMap_ext fun D hD => by
      show Λ (JacobiModule.mk D hD) = Λ (killColour () (JacobiModule.mk D hD))
      rcases Nat.eq_zero_or_pos D.numLegs with h | h
      · rw [killColour_mk_of_free hD fun j => (Fin.cast h j).elim0]
      · rw [killColour_mk_of_leg hD (j := ⟨0, h⟩) rfl, map_zero]
        simp only [Λ, LinearMap.comp_apply, chi, symmetrizeLegs_mk, attachMean, attachSum,
          LinearEquiv.coe_coe, LinearMap.mulRight_apply, map_smul, map_sum]
        refine (congrArg _ (Finset.sum_eq_zero fun o _ => ?_)).trans (smul_zero _)
        have hA : (D.attachLegs (fun _ : Unit => (none : Option Empty)) o).HasNoClosedComponent :=
          hD.reboundary _ _ (attachEnd_bijective D.numPoints _ D.colour o)
        rw [cls_of hA]
        refine pointFreePart_closeStrand_widen_closingEquiv_symm hA ?_ w
        show attachPoints D.numPoints (attachedLegs (fun _ : Unit => (none : Option Empty))
          D.colour).card (.inl (Fin.last _)) ≠ 0
        rw [attachPoints, Sum.elim_inl, Fin.snoc_last]
        exact (Finset.card_pos.2 ⟨⟨0, h⟩, by simp [attachedLegs]⟩).ne'
    show Λ (wheelingMap R () b) = 0
    rw [hΛ, LinearMap.comp_apply, killColour_wheelingMap, hb, map_zero]
  have hmem := (Submodule.Quotient.eq _).1
    (show Submodule.Quotient.mk (p := linkRelations R)
      (symmetrizeLegs R (X := Skeleton.circles 0) (finSuccEquiv 1)
        (wheelingMap R 0 (mapColour R (fun _ => (0 : Fin 2)) b * u))) =
      Submodule.Quotient.mk (closeStrand R (widen R (C := Fin 1) a * w)) from hv)
  have h := pointFreePart_eq_zero_of_mem_linkRelations hmem
  rw [map_sub, hzero, sub_zero, pointFreePart_symmetrization] at h
  have h2 : ∀ z : OpenJacobiSpace R (Fin 2),
      mapColour R (fun _ => (1 : Fin 2)) (mapColour R (fun _ => (0 : Fin 1)) (killColour 0 z)) =
        killColour 0 z := fun z => by
    refine LinearMap.congr_fun (f := mapColour R (fun _ => (1 : Fin 2)) ∘ₗ
      mapColour R (fun _ => (0 : Fin 1)) ∘ₗ killColour 0) (g := killColour (0 : Fin 2))
      (JacobiModule.linearMap_ext fun D hD => ?_) z
    simp only [LinearMap.comp_apply]
    by_cases h : ∀ j, D.colour j ≠ (0 : Fin 2)
    · rw [killColour_mk_of_free hD h, mapColour_mk]
      refine (mapColour_mk R _ (D.mapColour fun _ => (0 : Fin 1)) hD).trans ?_
      exact JacobiModule.mk_eq_of_iso _ _ (Iso.ofParamRotate
        (D := (D.mapColour fun _ => (0 : Fin 1)).mapColour fun _ => (1 : Fin 2)) (D' := D)
        (Equiv.refl _) (fun _ => 0) rfl (Equiv.refl _) (fun j => (Fin.eq_one_of_ne_zero _ (h j)))
        D.mate id Function.surjective_id id (fun _ => rfl) (fun _ => rfl)
        (by rintro (⟨v, i⟩ | ⟨x, p⟩ | j)
            · exact congrArg Sum.inl (Prod.ext rfl (add_zero _))
            · exact x.elim Fin.elim0 Fin.elim0
            · rfl))
    · obtain ⟨j, hj⟩ := not_forall_not.1 h
      rw [killColour_mk_of_leg hD hj, map_zero, map_zero]
  rw [evalColour_apply, ← h2, h, map_zero]

section Transport

variable [DecidableEq C] {j : Fin 2 → C}

omit [Algebra ℚ R] [DecidableEq C] in
/-- Recolouring twice is recolouring by the composite. -/
theorem mapColour_mapColour {C' C'' : Type*} (g : C → C') (g' : C' → C'')
    (v : OpenJacobiSpace R C) :
    mapColour R g' (mapColour R g v) = mapColour R (g' ∘ g) v := by
  refine LinearMap.congr_fun (f := mapColour R g' ∘ₗ mapColour R g) (g := mapColour R (g' ∘ g))
    (JacobiModule.linearMap_ext fun D hD => ?_) v
  rw [LinearMap.comp_apply, mapColour_mk]
  exact (mapColour_mk R g' (D.mapColour g) hD).trans (mapColour_mk R (g' ∘ g) D hD).symm

omit [Algebra ℚ R] in
/-- Recolouring along an injection is undone by spreading along it. -/
theorem pullColour_mapColour {C' : Type*} [Fintype C'] {g : C' → C} (hg : Function.Injective g)
    (v : OpenJacobiSpace R C') : pullColour R g (mapColour R g v) = v := by
  refine LinearMap.congr_fun (f := pullColour R g ∘ₗ mapColour R g) (g := LinearMap.id)
    (JacobiModule.linearMap_ext fun D hD => ?_) v
  rw [LinearMap.comp_apply, mapColour_mk]
  refine (pullColour_mk g (D.mapColour g) hD).trans ?_
  rw [colouringSum, Fintype.sum_eq_single
    (⟨D.colour, fun _ => rfl⟩ : Colourings g (D.mapColour g))
    fun σ hσ => absurd (Subtype.ext (funext fun i => hg (σ.2 i))) hσ]
  exact JacobiSpace.cls_of hD

omit [Algebra ℚ R] in
/-- A combination of diagrams without the colour `d` is recoloured from the other two. -/
theorem mapColour_pullColour_killColour (hj : Function.Injective j) {d : C}
    (hd : ∀ c, c ≠ d → ∃ i, j i = c) (v : OpenJacobiSpace R C) :
    mapColour R j (pullColour R j (killColour d v)) = killColour d v := by
  refine LinearMap.congr_fun (f := mapColour R j ∘ₗ pullColour R j ∘ₗ killColour d)
    (g := killColour d) (JacobiModule.linearMap_ext fun D hD => ?_) v
  simp only [LinearMap.comp_apply]
  by_cases h : ∀ i, D.colour i ≠ d
  · choose τ hτ using fun i => hd _ (h i)
    rw [killColour_mk_of_free hD h, pullColour_mk, colouringSum, Fintype.sum_eq_single
      (⟨τ, hτ⟩ : Colourings j D)
      fun σ hσ => absurd (Subtype.ext (funext fun i => hj ((σ.2 i).trans (hτ i).symm))) hσ,
      JacobiSpace.cls_of (show (D.recolour τ).HasNoClosedComponent from hD), mapColour_mk]
    refine JacobiModule.mk_eq_of_iso _ _ (Iso.ofParamRotate
      (D := (D.recolour τ).mapColour j) (D' := D)
      (Equiv.refl _) (fun _ => 0) rfl (Equiv.refl _) (fun i => (hτ i).symm)
      D.mate id Function.surjective_id id (fun _ => rfl) (fun _ => rfl) ?_)
    rintro (⟨v, i⟩ | ⟨x, p⟩ | i)
    · exact congrArg Sum.inl (Prod.ext rfl (add_zero _))
    · exact x.elim Fin.elim0 Fin.elim0
    · rfl
  · obtain ⟨i, hi⟩ := not_forall_not.1 h
    rw [killColour_mk_of_leg hD hi, map_zero, map_zero]

/-- If symmetrisation after the wheeling map carries the disjoint union to the connected sum, then
evaluating a colour kills the product by a diagram with legs of that colour, provided that the
other factor has only one further colour. -/
theorem evalColour_mapColour_mul_eq_zero [Invertible (2 : R)]
    (hmod : ∀ (b : OpenJacobiSpace R Unit) (u : OpenJacobiSpace R (Fin 2)),
      ∃ v, mixedSymmetrization R (finSuccEquiv 1)
        ((linkRelations R).mkQ (wheelingMap R 0 (mapColour R (fun _ => (0 : Fin 2)) b * u))) =
        connectedSumAction R (chi R (wheelingMap R () b)) v)
    (hj : Function.Injective j) {d : C} (hd0 : j 0 ≠ d) (hd1 : j 1 ≠ d)
    (hd : ∀ c, c ≠ d → ∃ i, j i = c)
    {b : OpenJacobiSpace R Unit} (hb : killColour () b = 0)
    (u : StarredSpace R (Skeleton.strands 0) (Fin 2)) :
    evalColour (j 0) ((mapColour R (fun _ => j 0) b : StarredSpace R (Skeleton.strands 0) C) *
      (mapColour R j u : StarredSpace R (Skeleton.strands 0) C) : OpenJacobiSpace R C) = 0 := by
  let z : StarredSpace R (Skeleton.strands 0) (Fin 2) :=
    (mapColour R (fun _ => (0 : Fin 2)) b : StarredSpace R (Skeleton.strands 0) (Fin 2)) * u
  have hz : ((mapColour R (fun _ => j 0) b : StarredSpace R (Skeleton.strands 0) C) *
      (mapColour R j u : StarredSpace R (Skeleton.strands 0) C)) = mapColour R j z := by
    refine Eq.trans ?_ (mapColour_mul_strands j _ _).symm
    exact congrArg
      (fun a : StarredSpace R (Skeleton.strands 0) C =>
        a * (mapColour R j u : StarredSpace R (Skeleton.strands 0) C))
      (mapColour_mapColour _ j b).symm
  show evalColour (j 0) (_ : OpenJacobiSpace R C) = 0
  rw [hz]
  have hkill : ∀ w : OpenJacobiSpace R (Fin 2), killColour d (mapColour R j w) = mapColour R j w :=
    fun w => by
      refine LinearMap.congr_fun (f := killColour d ∘ₗ mapColour R j) (g := mapColour R j)
        (JacobiModule.linearMap_ext fun D hD => ?_) w
      rw [LinearMap.comp_apply, mapColour_mk]
      refine killColour_mk_of_free (D := D.mapColour j) hD fun i => ?_
      show j (D.colour i) ≠ d
      rcases (by omega : (D.colour i : Fin 2) = 0 ∨ D.colour i = 1) with e | e <;> rw [e] <;>
        assumption
  have hfree : killColour d (evalColour (j 0) (mapColour R j z)) =
      evalColour (j 0) (mapColour R j z) := by
    conv_rhs => rw [← hkill z]
    exact legScale_evalColour (Function.update_of_ne hd0 _ _) _
  have hpull : pullColour R j (evalColour (j 0) (mapColour R j z)) =
      evalColour (0 : Fin 2) (pullColour R j (mapColour R j z)) := by
    rw [evalColour_apply, evalColour_apply, wheelingMap_pullColour, killColour, killColour,
      ← legScale_pullColour]
    congr 2
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [Function.update_of_ne hi, Function.update_of_ne (hj.ne hi)]
  rw [← hfree, ← mapColour_pullColour_killColour hj hd, hfree, hpull, pullColour_mapColour hj,
    evalColour_mapColour_mul_eq_zero_two hmod hb u, map_zero]

end Transport

end OpenJacobiSpace

end Canon.FiniteType
