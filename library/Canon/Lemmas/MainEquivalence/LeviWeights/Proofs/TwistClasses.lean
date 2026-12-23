import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.ContractionStack
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterRepresentations
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback

/-!
# Sheaves of representations along a central twist

A central one-parameter group `z` of an affine group `M` twists torsors of `M` by torsors of the
multiplicative group.  If `z` acts on a representation with the weight `w`, the pullback of its
sheaf along the twist is the product of the sheaf with that of the character `w`.

## Main definitions

* `SatakeTheory.MainEquivalence.mulCentral`: products with values of a central homomorphism.

## Main results

* `SatakeTheory.MainEquivalence.isInducedClassifyingMap_mulCentral`: the twist is induced by it.
* `SatakeTheory.MainEquivalence.pullbackClass_centralTwist`: sheaves of representations.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.ClassicalPrestack DerivedGeometry.ComoduleComplex WithConv
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {C K : Type u} [CommRing C] [HopfAlgebra k C] [CommRing K]
  [HopfAlgebra k K] {z : C →ₐc[k] K} (hz : ∀ (R : CommAlgCat.{u} k) (u : Points k K R)
    (m : Points k C R), Commute (pointsPrecomp z R u) m)

include hz in
/-- The values of a central homomorphism commute with all points, in the convolution product. -/
theorem commute_toConv_comp {R : Type u} [CommRing R] [Algebra k R] (u : K →ₐ[k] R)
    (g : C →ₐ[k] R) : Commute (toConv g) (toConv (u.comp (z : C →ₐ[k] K))) :=
  (congrArg Units.val (hz (CommAlgCat.of k R) (Points.ofAlgHom k K u) (Points.ofAlgHom k C g))).symm

include hz in
/-- On a product of groups the second projection commutes with the first one followed by a central
homomorphism. -/
theorem commute_includeRight_includeLeft :
    Commute
      (toConv ((Algebra.TensorProduct.includeLeft :
          K ⊗[k] C →ₐ[k] (K ⊗[k] C) ⊗[k] (K ⊗[k] C)).comp
        (FDComod.includeRightBialgHom k K C : C →ₐ[k] K ⊗[k] C)))
      (toConv ((Algebra.TensorProduct.includeRight :
          K ⊗[k] C →ₐ[k] (K ⊗[k] C) ⊗[k] (K ⊗[k] C)).comp
        (((FDComod.includeLeftBialgHom k K C).comp z : C →ₐc[k] K ⊗[k] C) :
          C →ₐ[k] K ⊗[k] C))) :=
  commute_toConv_comp hz ((Algebra.TensorProduct.includeRight :
      K ⊗[k] C →ₐ[k] (K ⊗[k] C) ⊗[k] (K ⊗[k] C)).comp
    (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] C)) _

/-- The product of an element with the value of a central homomorphism, on functions. -/
def mulCentral : C →ₐc[k] K ⊗[k] C :=
  mulOfCommute ((FDComod.includeLeftBialgHom k K C).comp z) (FDComod.includeRightBialgHom k K C)
    (commute_includeRight_includeLeft hz)

/-- Comultiply and restrict the first factor. -/
theorem mulCentral_apply (c : C) :
    mulCentral hz c = (z : C →ₗ[k] K).rTensor C (CoalgebraStruct.comul c) := by
  refine (AlgHom.convMul_apply _ _ _).trans ?_
  generalize CoalgebraStruct.comul (R := k) c = y
  induction y with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y =>
    exact (Algebra.TensorProduct.tmul_mul_tmul _ 1 1 y).trans (by rw [mul_one, one_mul]; rfl)

/-- The product on points. -/
theorem pointsPrecomp_mulCentral (R : CommAlgCat.{u} k) (p : Points k (K ⊗[k] C) R) :
    pointsPrecomp (mulCentral hz) R p =
      pointsPrecomp z R (pointsPrecomp (FDComod.includeLeftBialgHom k K C) R p) *
        pointsPrecomp (FDComod.includeRightBialgHom k K C) R p :=
  Units.ext (toConv_comp_mul p.1.ofConv
    (toConv (((FDComod.includeLeftBialgHom k K C).comp z : C →ₐc[k] K ⊗[k] C) : C →ₐ[k] K ⊗[k] C))
    (toConv (FDComod.includeRightBialgHom k K C : C →ₐ[k] K ⊗[k] C)))

/-- If a central homomorphism acts on a representation by a character, the coaction along the
product with its values is the coaction times the character. -/
theorem lTensor_mulCentral {V : FDComod.{u, u} k C} {g : K}
    (hV : ∀ v : V, (z : C →ₗ[k] K).lTensor V (V.coact v) = v ⊗ₜ[k] g) (v : V) :
    (mulCentral hz : C →ₗ[k] K ⊗[k] C).lTensor V (V.coact v) =
      (TensorProduct.mk k K C g).lTensor V (V.coact v) := by
  have e : (mulCentral hz : C →ₗ[k] K ⊗[k] C) =
      (z : C →ₗ[k] K).rTensor C ∘ₗ CoalgebraStruct.comul := LinearMap.ext (mulCentral_apply hz)
  have h (x : V ⊗[k] C) (c : C) : ((z : C →ₗ[k] K).rTensor C).lTensor V
      (TensorProduct.assoc k _ _ _ (x ⊗ₜ[k] c)) =
        TensorProduct.assoc k _ _ _ ((z : C →ₗ[k] K).lTensor V x ⊗ₜ[k] c) := by
    induction x with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul v b => rfl
  have h' (y : V ⊗[k] C) : ((z : C →ₗ[k] K).rTensor C).lTensor V
      (TensorProduct.assoc k _ _ _ (V.coact.rTensor C y)) =
        (TensorProduct.mk k K C g).lTensor V y := by
    induction y with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v c =>
      rw [LinearMap.rTensor_tmul, h, hV]
      rfl
  rw [e, LinearMap.lTensor_comp, LinearMap.comp_apply]
  exact (congrArg _ (V.coassoc_apply v).symm).trans (h' _)

end

variable {k : Type u} [Field k] {C : Type u} [CommRing C] [HopfAlgebra k C]
  {z : C →ₐc[k] AddMonoidAlgebra k ℤ} {BGm BM : Prestack k}
  {ηG : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BGm.obj}
  {ηM : classifyingPoints k C ⟶ BM.obj}

variable (k C) in
/-- The trivial torsors of the factors of a product with the multiplicative group. -/
def toTorsorPairs :
    (classifying (affineGroupFunctor k (AddMonoidAlgebra k ℤ ⊗[k] C))).toBasedCategory ⥤ᵇ
      (torsorPairs k C).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map {_ b} f := ⟨f.base,
    (pointsPrecomp (FDComod.includeLeftBialgHom k (AddMonoidAlgebra k ℤ) C) b.base f.elem,
      pointsPrecomp (FDComod.includeRightBialgHom k (AddMonoidAlgebra k ℤ) C) b.base f.elem), rfl⟩
  map_id _ := ActedFunctor.QuotientPoint.Hom.ext rfl (Prod.ext (map_one _) (map_one _))
  map_comp {_ _ c} _ g := ActedFunctor.QuotientPoint.Hom.ext rfl
    (Prod.ext (map_mul (pointsPrecomp _ c.base) g.elem _)
      (map_mul (pointsPrecomp _ c.base) g.elem _))
  w := rfl

/-- **The twist is induced by a homomorphism** from the product with the multiplicative group. -/
theorem isInducedClassifyingMap_mulCentral (hG : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηG)
    (hM : IsClassifyingStack k C ηM) {hz : IsCentralCocharacter z} {a : prod BGm BM ⟶ BM}
    (ha : IsExtension (pairPoints ηG ηM
        (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k C))
        (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k C)))
      ηM (centralTwistFunctor hz) a) :
    IsInducedClassifyingMap (mulCentral hz) (productClassifyingMap ηG ηM) ηM a := by
  have h : (toTorsorPairs k C).comp (centralTwistFunctor hz) = classifyingFunctor (mulCentral hz) :=
    basedFunctor_ext (CategoryTheory.Functor.hext (fun _ => rfl) fun _ b f => heq_of_eq
      (ActedFunctor.QuotientPoint.Hom.ext rfl (pointsPrecomp_mulCentral hz b.base f.elem).symm))
  have e : prod.lift (prod.fst BGm BM) (prod.snd BGm BM) = 𝟙 _ :=
    prod.hom_ext ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
      ((prod.lift_snd _ _).trans (Category.id_comp _).symm)
  have h₁ : (toTorsorPairs k C).comp
      (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k C)) =
        classifyingFunctor (FDComod.includeLeftBialgHom k (AddMonoidAlgebra k ℤ) C) := rfl
  have h₂ : (toTorsorPairs k C).comp
      (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k C)) =
        classifyingFunctor (FDComod.includeRightBialgHom k (AddMonoidAlgebra k ℤ) C) := rfl
  have h₃ : IsExtension (productClassifyingMap ηG ηM) (pairPoints ηG ηM
        (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k C))
        (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k C))) (toTorsorPairs k C)
      (prod.lift (prod.fst BGm BM) (prod.snd BGm BM)) := by
    refine IsExtension.lift ?_ ?_
    · rw [h₁]
      exact isInducedClassifyingMap_fst hG
    · rw [h₂]
      exact isInducedClassifyingMap_snd hM
  have h₄ := h₃.comp ha
  rw [h, e, Category.id_comp] at h₄
  exact h₄

/-- **Pullback along the twist**: the sheaf of a representation of weight `w` becomes its product
with the sheaf of the character `w`. -/
theorem pullbackClass_centralTwist [CharZero k]
    (hG : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηG) (hM : IsClassifyingStack k C ηM)
    {hz : IsCentralCocharacter z} {a : prod BGm BM ⟶ BM}
    (ha : IsExtension (pairPoints ηG ηM
        (withFactorFst (ActedFunctor.point _) (affineGroupFunctor k C))
        (withFactorSnd (ActedFunctor.point _) (affineGroupFunctor k C)))
      ηM (centralTwistFunctor hz) a) {V : FDComod.{u, u} k C} {w : ℤ}
    (hV : ∀ v : V, (z : C →ₗ[k] AddMonoidAlgebra k ℤ).lTensor V (V.coact v) =
      v ⊗ₜ[k] AddMonoidAlgebra.single w 1) {c : SheafClasses BM}
    (hc : IsRepresentationClass ηM (degreeZero V) c) {l : SheafClasses BGm}
    (hl : ∀ M : ComoduleComplex k (AddMonoidAlgebra k ℤ), M.IsWeightLine w →
      IsRepresentationClass ηG M l) :
    pullbackClass a c =
      pullbackClass (prod.fst BGm BM) l * pullbackClass (prod.snd BGm BM) c := by
  have hP := isClassifyingStack_productClassifyingMap hG hM
  obtain ⟨r, hr, -, hmul⟩ := exists_isRepresentationClass hP
  have hg := AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) w
  let M := (degreeZero V).restrict (FDComod.includeRightBialgHom k (AddMonoidAlgebra k ℤ) C)
  let N := (characterLine _ hg 0).restrict (FDComod.includeLeftBialgHom k (AddMonoidAlgebra k ℤ) C)
  have : Module.Finite k N.toComod.carrier := inferInstanceAs (Module.Finite k k)
  have : Module.Finite k M.toComod.carrier := inferInstanceAs (Module.Finite k V)
  have hN : (characterLine _ hg 0).IsWeightLine w := isWeightLine_characterComodule hg
  rw [IsRepresentationClass.unique hP
      (hc.pullbackClass (isInducedClassifyingMap_mulCentral hG hM ha)) (hr _),
    IsRepresentationClass.unique hP
      ((hl _ hN).pullbackClass (isInducedClassifyingMap_fst hG)) (hr _),
    IsRepresentationClass.unique hP (hc.pullbackClass (isInducedClassifyingMap_snd hM)) (hr _)]
  refine hmul _ _ _ (nonempty_tensorPoint_iso (M := N) (N := M)
    (T := (degreeZero V).restrict (mulCentral hz)) hN.deg_zero_eq_top rfl rfl
      (TensorProduct.lid k V) fun (x : k) (v : V) => ?_)
  let g : AddMonoidAlgebra k ℤ := AddMonoidAlgebra.single w 1
  have h (y : V ⊗[k] C) : TensorProduct.map (TensorProduct.lid k V).toLinearMap
      (LinearMap.mul' k (AddMonoidAlgebra k ℤ ⊗[k] C))
        (TensorProduct.tensorTensorTensorComm k _ _ _ _ ((x ⊗ₜ[k] (g ⊗ₜ[k] (1 : C))) ⊗ₜ[k]
          (FDComod.includeRightBialgHom k (AddMonoidAlgebra k ℤ) C :
            C →ₗ[k] AddMonoidAlgebra k ℤ ⊗[k] C).lTensor V y)) =
        x • (TensorProduct.mk k (AddMonoidAlgebra k ℤ) C g).lTensor V y := by
    induction y with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, smul_zero]
    | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, smul_add, hy, hy']
    | tmul v c =>
      refine (show _ = (x • v) ⊗ₜ[k] ((g ⊗ₜ[k] (1 : C)) * ((1 : AddMonoidAlgebra k ℤ) ⊗ₜ[k] c))
        from rfl).trans ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
  refine Eq.trans ?_ (h (V.coact v)).symm
  rw [← lTensor_mulCentral hz hV]
  exact (congrArg ((mulCentral hz : C →ₗ[k] AddMonoidAlgebra k ℤ ⊗[k] C).lTensor V)
    (map_smul V.coact x v)).trans (map_smul _ _ _)

end SatakeTheory.MainEquivalence

end
