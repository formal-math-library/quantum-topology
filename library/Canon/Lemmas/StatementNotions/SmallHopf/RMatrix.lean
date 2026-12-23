/-
The R-matrix of the small quantum group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Evaluation
import Canon.Lemmas.StatementNotions.SmallHopf.PairRep

/-!
# The R-matrix of the small quantum group

The R-matrices of the objects of finite rank are natural and do not see the pull-backs along the
quantum Frobenius map, in both arguments.  So they are the values of one element of the square of
the small quantum group, and this element is a universal R-matrix.

## Main results

* `StatementNotions.SmallHopf.exists_forall_map_eq_rMatrix`: the element.
* `StatementNotions.SmallHopf.isUniversalRMatrix`: it is a universal R-matrix.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.SmallHopf

section Factors

variable (U : Type*) {V W : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W]
  [Module.Finite ℂ W]

/-- A tensor of endomorphisms behind a further factor. -/
theorem endTensor_rightFactor (x : Module.End ℂ V ⊗[ℂ] Module.End ℂ W) :
    endTensor ℂ (U ⊗[ℂ] V) W (rightFactor U x) = Slot.p23 ℂ U V W (endTensor ℂ V W x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine TensorProduct.ext_threefold fun _ _ _ ↦ ?_
    simp only [rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      homTensorHomEquiv_apply, homTensorHomMap_apply]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- A tensor of endomorphisms around a further factor. -/
theorem endTensor_comm_rightFactor (x : Module.End ℂ V ⊗[ℂ] Module.End ℂ W)
    (y : (V ⊗[ℂ] U) ⊗[ℂ] W) :
    endTensor ℂ V (U ⊗[ℂ] W) ((TensorProduct.comm ℂ _ _).symm
        (rightFactor U (TensorProduct.comm ℂ _ _ x))) (TensorProduct.assoc ℂ V U W y) =
      TensorProduct.assoc ℂ V U W (Slot.p13 ℂ V U W (endTensor ℂ V W x) y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul v u =>
        simp only [rightFactor, TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, TensorProduct.comm_symm_tmul, homTensorHomEquiv_apply,
          homTensorHomMap_apply]
        rfl
      | add v v' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
    | add y y' h h' => simp only [map_add, h, h']
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

end Factors

section Entries

variable {U V B B' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [Ring B]
  [Algebra ℂ B] [Ring B'] [Algebra ℂ B']

/-- Matrices are intertwined when they are so with entries in a larger algebra. -/
theorem endIntertwines_of_injective {F : U →ₗ[ℂ] V} {m : Module.End ℂ U ⊗[ℂ] B}
    {m' : Module.End ℂ V ⊗[ℂ] B} {φ : B →ₐ[ℂ] B'} (hφ : Function.Injective φ)
    (h : EndIntertwines F (Algebra.TensorProduct.map (AlgHom.id ℂ _) φ m)
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) φ m')) : EndIntertwines F m m' := by
  have h₁ (x) : afterMap B' F (Algebra.TensorProduct.map (AlgHom.id ℂ _) φ x) =
      φ.toLinearMap.lTensor _ (afterMap B F x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have h₂ (x) : beforeMap B' F (Algebra.TensorProduct.map (AlgHom.id ℂ _) φ x) =
      φ.toLinearMap.lTensor _ (beforeMap B F x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  refine Module.Flat.lTensor_preserves_injective_linearMap (M := U →ₗ[ℂ] V) φ.toLinearMap hφ ?_
  rw [← h₁, ← h₂]
  exact h

/-- Exchange of the factors and algebra maps. -/
theorem map_comm_apply {A A' : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']
    (φ : A →ₐ[ℂ] A') (ψ : B →ₐ[ℂ] B') (x : A ⊗[ℂ] B) :
    Algebra.TensorProduct.map ψ φ (TensorProduct.comm ℂ A B x) =
      TensorProduct.comm ℂ A' B' (Algebra.TensorProduct.map φ ψ x) :=
  TensorProduct.map_comm ψ.toLinearMap φ.toLinearMap x

/-- Matrices behind a further factor, with entries in another algebra. -/
theorem map_rightFactor (φ : B →ₐ[ℂ] B') (x : Module.End ℂ V ⊗[ℂ] B) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (rightFactor U x) =
      rightFactor U (Algebra.TensorProduct.map (AlgHom.id ℂ _) φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [rightFactor]
  | add a b ha hb => simp only [map_add, ha, hb]

end Entries

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

section Elements

open IsRMatrixFamily (element)

variable {R : RFamily G ℂ q} (hR : IsRMatrixFamily R)
include hR

/-- The element of an R-matrix is natural in the first argument. -/
theorem intertwines_element (W : FreeLusztigRep G ℂ q) {U U' : FreeLusztigRep G ℂ q} (f : U ⟶ U') :
    EndIntertwines f.hom.1 (element R U W) (element R U' W) := by
  let μ := homTensorHomEquiv ℂ U.obj.V W.obj.V U'.obj.V W.obj.V
  have h₁ (x) : μ (afterMap (Module.End ℂ W.obj.V) f.hom.1 x) =
      f.hom.1.rTensor W.obj.V ∘ₗ endTensor ℂ U.obj.V W.obj.V x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [μ, ← TensorProduct.map_comp, LinearMap.rTensor]
    | add a b ha hb => simp only [map_add, LinearMap.comp_add, ha, hb]
  have h₂ (x) : μ (beforeMap (Module.End ℂ W.obj.V) f.hom.1 x) =
      endTensor ℂ U'.obj.V W.obj.V x ∘ₗ f.hom.1.rTensor W.obj.V := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [μ, ← TensorProduct.map_comp, LinearMap.rTensor]
    | add a b ha hb => simp only [map_add, LinearMap.add_comp, ha, hb]
  refine μ.injective ?_
  rw [h₁, h₂]
  refine (congrArg (f.hom.1.rTensor W.obj.V ∘ₗ ·) (LinearEquiv.apply_symm_apply _ _)).trans
    ((hR.natural f (𝟙 W)).trans ?_)
  exact (congrArg (· ∘ₗ f.hom.1.rTensor W.obj.V) (LinearEquiv.apply_symm_apply _ _)).symm

/-- The element of an R-matrix is natural in the second argument. -/
theorem intertwines_comm_element (U : FreeLusztigRep G ℂ q) {W W' : FreeLusztigRep G ℂ q}
    (f : W ⟶ W') : EndIntertwines f.hom.1 (TensorProduct.comm ℂ _ _ (element R U W))
      (TensorProduct.comm ℂ _ _ (element R U W')) :=
  (TensorProduct.map_comm _ _ _).trans <| (congrArg _ (compRight_element hR U f)).trans
    (TensorProduct.map_comm _ _ _).symm

/-- The element of an R-matrix next to a transparent factor. -/
theorem element_tensorObj_left {F : FreeLusztigRep G ℂ q} (V : FreeLusztigRep G ℂ q)
    {W : FreeLusztigRep G ℂ q} (h : R F W = 1) :
    element R (F ⊗ V) W = rightFactor F.obj.V (element R V W) := by
  refine (endTensor ℂ _ _).injective ((LinearEquiv.apply_symm_apply _ _).trans ?_)
  refine Eq.trans ?_ (endTensor_rightFactor F.obj.V (element R V W)).symm
  rw [LinearEquiv.apply_symm_apply]
  refine LinearMap.ext fun x ↦ (hR.tensor_left F V W x).trans ?_
  rw [h, Units.val_one, map_one, Module.End.one_apply]
  rfl

/-- The element of an R-matrix next to a transparent factor of the second argument. -/
theorem comm_element_tensorObj_right {F V : FreeLusztigRep G ℂ q} (W : FreeLusztigRep G ℂ q)
    (h : R V F = 1) : TensorProduct.comm ℂ _ _ (element R V (F ⊗ W)) =
      rightFactor F.obj.V (TensorProduct.comm ℂ _ _ (element R V W)) := by
  let a := TensorProduct.assoc ℂ V.obj.V F.obj.V W.obj.V
  refine (TensorProduct.comm ℂ _ _).symm.injective ((LinearEquiv.symm_apply_apply _ _).trans <|
    (endTensor ℂ _ _).injective <| (LinearEquiv.apply_symm_apply _ _).trans <|
      LinearMap.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := a.surjective x
  refine Eq.trans ?_ (endTensor_comm_rightFactor F.obj.V (element R V W) y).symm
  rw [LinearEquiv.apply_symm_apply]
  refine a.symm.injective ((hR.tensor_right V F W y).trans ?_)
  rw [h, Units.val_one, map_one, Module.End.one_apply, LinearEquiv.symm_apply_apply]

end Elements

variable {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The R-matrix of the small quantum group.** -/
theorem exists_forall_map_eq_rMatrix (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) :
    ∃ R : SmallHopf G q ⊗[ℂ] SmallHopf G q, ∀ V W : FreeLusztigRep G ℂ q,
      Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W := by
  have hR : IsRMatrixFamily (rFamily D) := isRMatrixFamily_rFamily D
  have h₁ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] (W : FreeLusztigRep G ℂ q) :
      rFamily D (IsFrobeniusMap.pullFree hq.1 F) W = 1 := Units.ext
    (rMatrix_eq_one_left hq.1 hD (IsFrobeniusMap.smallInvariants_pullFree hq.1 F) W)
  have h₂ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] (W : FreeLusztigRep G ℂ q) :
      rFamily D W (IsFrobeniusMap.pullFree hq.1 F) = 1 := Units.ext
    (rMatrix_eq_one_right hq.1 hD (IsFrobeniusMap.smallInvariants_pullFree hq.1 F) W)
  choose r hr using fun W : FreeLusztigRep G ℂ q ↦
    exists_forall_map_rep_eq (fun V ↦ IsRMatrixFamily.element (rFamily D) V W)
      (fun f ↦ intertwines_element hR W f) fun F _ V ↦ element_tensorObj_left hR V (h₁ F W)
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  have hrP (W : FreeLusztigRep G ℂ q) : Algebra.TensorProduct.map (AlgHom.id ℂ _) (rep P)
      (TensorProduct.comm ℂ _ _ (r W)) =
        TensorProduct.comm ℂ _ _ (IsRMatrixFamily.element (rFamily D) P W) := by
    rw [map_comm_apply, hr]
  obtain ⟨m, hm⟩ := exists_forall_map_rep_eq (fun W ↦ TensorProduct.comm ℂ _ _ (r W))
    (fun {V W} f ↦ endIntertwines_of_injective hP <| by
      rw [hrP, hrP]
      exact intertwines_comm_element hR P f) fun F _ V ↦ by
      refine Module.Flat.lTensor_preserves_injective_linearMap (rep P).toLinearMap hP ?_
      refine (hrP _).trans ((comm_element_tensorObj_right hR V (h₂ F P)).trans ?_)
      rw [← hrP]
      exact (map_rightFactor _ _).symm
  refine ⟨TensorProduct.comm ℂ _ _ m, fun V W ↦ ?_⟩
  have h₃ : Algebra.TensorProduct.map (rep V) (rep W) (TensorProduct.comm ℂ _ _ m) =
      IsRMatrixFamily.element (rFamily D) V W := by
    have h₄ : Algebra.TensorProduct.map (rep W) (rep V) m =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) (rep V)
          (Algebra.TensorProduct.map (rep W) (AlgHom.id ℂ _) m) := by
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
    rw [map_comm_apply, h₄, hm, map_comm_apply, hr, TensorProduct.comm_comm]
  rw [h₃, endTensorEndAlgHom_eq, LinearEquiv.apply_symm_apply]
  rfl

/-- The R-matrix of the small quantum group is universal. -/
theorem isUniversalRMatrix {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) :
    Hopf.IsUniversalRMatrix ℂ R := by
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  have hF := isRMatrixFamily_rFamily D
  have h₁ : rep (P ⊗ P) = Hopf.tensorRep (rep P) (rep P) := rep_tensorObj P P
  refine isUniversalRMatrix_of_injective hP (T := rFamily D P P) (hR P P) (fun x y ↦ ?_)
    (fun y ↦ ?_) fun y ↦ ?_
  · obtain ⟨c, hc⟩ := hF.exists_iso P P
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h₂ := LinearMap.congr_fun (c.hom.hom.2.1 a) y
    rw [hc] at h₂
    rw [← h₁]
    exact h₂
  · rw [← h₁]
    exact (LinearMap.congr_fun (hR (P ⊗ P) P) y).trans (hF.tensor_left P P P y)
  · rw [← h₁]
    exact (congrArg _ (LinearMap.congr_fun (hR P (P ⊗ P)) _)).trans (hF.tensor_right P P P y)

end StatementNotions.SmallHopf

end
