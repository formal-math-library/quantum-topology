import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.LegScaling

/-!
# Evaluating a colour after the wheeling map

The evaluation of a colour is the wheeling map of that colour followed by deleting the diagrams
that still have a leg of the colour. It commutes with factors free of the colour, with the
evaluation of the other colours, and after spreading a colour it is the wheeling map.

## Main definitions

* `Canon.FiniteType.OpenJacobiSpace.evalColour`: the evaluation.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

variable {R : Type*} [CommRing R] {C C' : Type*}

namespace JacobiDiagram

/-- Recolouring the legs commutes with the disjoint union of diagrams. -/
theorem recolour_stack (D D' : JacobiDiagram (Skeleton.strands 0) C') (σ : Fin D.numLegs → C)
    (σ' : Fin D'.numLegs → C) :
    (D.stack D').recolour (Fin.append σ σ') = (D.recolour σ).stack (D'.recolour σ') := by
  refine ext_of_mate rfl (funext fun a ↦ ?_)
  obtain ⟨x, rfl⟩ := (D.stackEnd_bijective D').2 a
  have hend : ∀ z, (D.recolour σ).stackEnd (D'.recolour σ') z = D.stackEnd D' z := by
    rintro ((⟨w, i⟩ | ⟨q, p⟩ | j) | (⟨w, i⟩ | ⟨q, p⟩ | j)) <;> rfl
  exact (D.mate_stack D' x).trans ((hend _).symm.trans
    (((D.recolour σ).mate_stack (D'.recolour σ') x).symm.trans (congrArg _ (hend x))))

end JacobiDiagram

namespace OpenJacobiSpace

section Pull

variable [Fintype C] [DecidableEq C'] (f : C → C')

/-- Spreading colours respects the disjoint union. -/
theorem pullColour_mul (a b : StarredSpace R (Skeleton.strands 0) C') :
    (pullColour R f (a * b) : StarredSpace R (Skeleton.strands 0) C) =
      (pullColour R f a : StarredSpace R (Skeleton.strands 0) C) * pullColour R f b := by
  let P : StarredSpace R (Skeleton.strands 0) C' →ₗ[R] StarredSpace R (Skeleton.strands 0) C :=
    pullColour R f
  refine LinearMap.congr_fun₂ (f := (LinearMap.mul R _).compr₂ P)
    (g := (LinearMap.mul R _).compl₁₂ P P)
    (JacobiModule.linearMap_ext fun D hD ↦ JacobiModule.linearMap_ext fun D' hD' ↦ ?_) a b
  have hl : ∀ (E : JacobiDiagram (Skeleton.strands 0) C') (hE : E.HasNoClosedComponent),
      P (JacobiModule.mk E hE) = ∑ σ : Colourings f E,
        (JacobiModule.mk (E.recolour σ.1) hE : StarredSpace R (Skeleton.strands 0) C) := fun E hE ↦
    (pullColour_mk f E hE).trans (Finset.sum_congr rfl fun σ _ ↦ JacobiSpace.cls_of _)
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    JacobiSpace.mk_mul_mk, hl, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let e : (Colourings f D × Colourings f D') ≃ Colourings f (D.stack D') :=
    { toFun := fun p ↦ ⟨Fin.append p.1.1 p.2.1, fun j ↦ by
        change Fin (D.numLegs + D'.numLegs) at j
        induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left]
          exact (p.1.2 j).trans (Fin.append_left D.colour D'.colour j).symm
        | right j =>
          rw [Fin.append_right]
          exact (p.2.2 j).trans (Fin.append_right D.colour D'.colour j).symm⟩
      invFun := fun σ ↦
        (⟨fun j ↦ σ.1 (j.castAdd _),
            fun j ↦ (σ.2 _).trans (Fin.append_left D.colour D'.colour j)⟩,
          ⟨fun j ↦ σ.1 (j.natAdd _),
            fun j ↦ (σ.2 _).trans (Fin.append_right D.colour D'.colour j)⟩)
      left_inv := fun p ↦ Prod.ext (Subtype.ext (funext (Fin.append_left p.1.1 p.2.1)))
        (Subtype.ext (funext (Fin.append_right p.1.1 p.2.1)))
      right_inv := fun σ ↦ Subtype.ext (Fin.append_castAdd_natAdd (f := σ.1)) }
  refine (Fintype.sum_equiv e _ _ fun p ↦ ?_).symm
  simp only [e, Equiv.coe_fn_mk, recolour_stack]
  exact JacobiSpace.mk_mul_mk _ _

/-- Spreading colours takes the empty diagram to itself. -/
theorem pullColour_one :
    (pullColour R f (1 : StarredSpace R (Skeleton.strands 0) C') :
      StarredSpace R (Skeleton.strands 0) C) = 1 := by
  refine (pullColour_mk f (bare 0 C') JacobiSpace.hasNoClosedComponent_bare).trans ?_
  rw [colouringSum, Fintype.sum_eq_single (⟨Fin.elim0, fun j ↦ j.elim0⟩ : Colourings f (bare 0 C'))
    fun σ hσ ↦ absurd (Subtype.ext (funext fun j ↦ j.elim0)) hσ]
  exact JacobiSpace.cls_of _

end Pull

variable [DecidableEq C] {y z : C}

/-- The linear map that deletes the diagrams with a leg of colour `y`. -/
def killColour (y : C) : OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C :=
  legScale (Function.update 1 y 0)

/-- A diagram without legs of the colour is kept. -/
theorem killColour_mk_of_free {D : JacobiDiagram (Skeleton.circles 0) C}
    (hD : D.HasNoClosedComponent) (h : ∀ j, D.colour j ≠ y) :
    killColour y (JacobiModule.mk D hD : OpenJacobiSpace R C) = JacobiModule.mk D hD := by
  rw [killColour, legScale_mk, show D.legWeight (Function.update (1 : C → R) y 0) = 1 from
    Finset.prod_eq_one fun j _ ↦ Function.update_of_ne (h j) _ _, one_smul]

/-- A diagram with a leg of the colour is deleted. -/
theorem killColour_mk_of_leg {D : JacobiDiagram (Skeleton.circles 0) C}
    (hD : D.HasNoClosedComponent) {j : Fin D.numLegs} (h : D.colour j = y) :
    killColour y (JacobiModule.mk D hD : OpenJacobiSpace R C) = 0 := by
  rw [killColour, legScale_mk, show D.legWeight (Function.update (1 : C → R) y 0) = 0 from
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h, Function.update_self]), zero_smul]

/-- Deleting the legs of a colour is idempotent. -/
theorem killColour_killColour (x : OpenJacobiSpace R C) :
    killColour y (killColour y x) = killColour y x := by
  rw [killColour, legScale_legScale]
  congr 2
  funext c
  rcases eq_or_ne c y with rfl | h
  · simp
  · simp [Function.update_of_ne h]

/-- Scaling legs commutes with deleting a colour. -/
theorem legScale_killColour (c : C → R) (x : OpenJacobiSpace R C) :
    legScale c (killColour y x) = killColour y (legScale c x) := by
  rw [killColour, legScale_legScale, legScale_legScale, mul_comm]

variable [Algebra ℚ R]

/-- The evaluation of the colour `y`: the wheeling map on `y`, then the diagrams that still have a
leg of that colour deleted. -/
def evalColour (y : C) : OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C :=
  killColour y ∘ₗ wheelingMap R y

/-- The evaluation of a colour, unfolded. -/
theorem evalColour_apply (x : OpenJacobiSpace R C) :
    evalColour y x = killColour y (wheelingMap R y x) := rfl

/-- The wheeling map on one colour commutes with deleting another. -/
theorem wheelingMap_killColour (h : y ≠ z) (x : OpenJacobiSpace R C) :
    wheelingMap R y (killColour z x) = killColour z (wheelingMap R y x) :=
  wheelingMap_legScale (Function.update_of_ne h _ _) x

/-- Scaling the legs of other colours commutes with the evaluation. -/
theorem legScale_evalColour {c : C → R} (hc : c y = 1) (x : OpenJacobiSpace R C) :
    legScale c (evalColour y x) = evalColour y (legScale c x) := by
  rw [evalColour_apply, evalColour_apply, legScale_killColour, wheelingMap_legScale hc]

/-- Evaluations of different colours commute. -/
theorem evalColour_comm (h : y ≠ z) (x : OpenJacobiSpace R C) :
    evalColour y (evalColour z x) = evalColour z (evalColour y x) := by
  simp only [evalColour_apply]
  rw [wheelingMap_killColour h, wheelingMap_comm h, wheelingMap_killColour h.symm]
  exact legScale_killColour _ _

/-- The evaluation of a colour commutes with factors free of that colour. -/
theorem evalColour_killColour_mul (a b : StarredSpace R (Skeleton.strands 0) C) :
    (evalColour y ((killColour y a : StarredSpace R (Skeleton.strands 0) C) * b) :
        StarredSpace R (Skeleton.strands 0) C) =
      (killColour y a : StarredSpace R (Skeleton.strands 0) C) * evalColour y b := by
  let K : StarredSpace R (Skeleton.strands 0) C →ₗ[R] StarredSpace R (Skeleton.strands 0) C :=
    killColour y
  let E : StarredSpace R (Skeleton.strands 0) C →ₗ[R] StarredSpace R (Skeleton.strands 0) C :=
    evalColour y
  refine LinearMap.congr_fun
    (f := E ∘ₗ (LinearMap.mulRight R b ∘ₗ K)) (g := LinearMap.mulRight R (E b) ∘ₗ K)
    (JacobiModule.linearMap_ext fun D hD ↦ ?_) a
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
  by_cases h : ∀ j, D.colour j ≠ y
  · have hK : K (JacobiModule.mk D hD) = JacobiModule.mk D hD := killColour_mk_of_free hD h
    rw [hK]
    exact ((congrArg (killColour y) (wheelingMap_mk_mul hD h b)).trans (legScale_mul _ _)).trans
      (congrArg
        (fun v : StarredSpace R (Skeleton.strands 0) C ↦ v * (killColour y (wheelingMap R y b) :))
        hK)
  · obtain ⟨j, hj⟩ := not_forall_not.1 h
    have hK : K (JacobiModule.mk D hD) = 0 := killColour_mk_of_leg hD hj
    rw [hK, zero_mul, zero_mul, map_zero]

section Spread

variable [Fintype C] (x : C)

omit [Algebra ℚ R] in
/-- Deleting a colour undoes spreading another colour onto it. -/
theorem killColour_pullColour (hxy : x ≠ y) (v : OpenJacobiSpace R C) :
    killColour y (pullColour R (Function.update id y x) v) = killColour y v := by
  refine LinearMap.congr_fun (f := killColour y ∘ₗ pullColour R (Function.update id y x))
    (g := killColour y) (JacobiModule.linearMap_ext fun D hD ↦ ?_) v
  rw [LinearMap.comp_apply, pullColour_mk, colouringSum, map_sum]
  have hne : ∀ c, Function.update (id : C → C) y x c ≠ y := fun c ↦ by
    rcases eq_or_ne c y with rfl | hc
    · rwa [Function.update_self]
    · rwa [Function.update_of_ne hc]
  by_cases h : ∀ j, D.colour j ≠ y
  · rw [Fintype.sum_eq_single
      (⟨D.colour, fun j ↦ Function.update_of_ne (h j) x id⟩ :
        Colourings (Function.update id y x) D) fun σ hσ ↦ ?_]
    · rw [JacobiSpace.cls_of (show (D.recolour D.colour).HasNoClosedComponent from hD)]
      rfl
    · rw [JacobiSpace.cls_of (show (D.recolour σ.1).HasNoClosedComponent from hD)]
      obtain ⟨j, hj⟩ : ∃ j, σ.1 j = y := by
        by_contra hne'
        push Not at hne'
        refine hσ (Subtype.ext (funext fun j ↦ ?_))
        exact (Function.update_of_ne (hne' j) x id).symm.trans (σ.2 j)
      exact killColour_mk_of_leg (D := D.recolour σ.1) hD hj
  · obtain ⟨j, hj⟩ := not_forall_not.1 h
    rw [killColour_mk_of_leg hD hj]
    exact Finset.sum_eq_zero fun σ _ ↦ absurd ((σ.2 j).trans hj) (hne _)

/-- Evaluating a colour after spreading another colour onto it gives the wheeling map of that
colour. -/
theorem evalColour_pullColour (hxy : x ≠ y) (v : OpenJacobiSpace R C) :
    evalColour y (pullColour R (Function.update id y x) v) =
      killColour y (wheelingMap R x v) := by
  rw [evalColour_apply, wheelingMap_pullColour, Function.update_self,
    killColour_pullColour x hxy]

end Spread

end OpenJacobiSpace

end Canon.FiniteType
