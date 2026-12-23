import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CommutatorMaps
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CommutatorProducts
import Canon.Lemmas.MainEquivalence.Commutators.UnitCoefficients

/-!
# Commutators with tensor products

The exterior product of two sheaves with the same labels, joined along the identity, is their tensor
product.  So the commutator of a map with a tensor product is given by the Leibniz rule.

## Main definitions and results

* `SatakeTheory.MainEquivalence.relabelId`: pullbacks along the identity of labels.
* `SatakeTheory.MainEquivalence.IsCommutator.tensorObj`: the commutator with a tensor product.
* `SatakeTheory.MainEquivalence.atUnit`: maps with coefficients, after the unit at other labels.
* `SatakeTheory.MainEquivalence.IsCommutator.leibniz`: **the Leibniz rule** with coefficients.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k}

variable (hm X W n) in
/-- Tuples of sheaves do not change along the identity of labels. -/
theorem relabel_id :
    sheafTuples.relabel hm X W (id : Fin (n + 1) → Fin (n + 1)) = OperatorMap.id _ :=
  OperatorMap.ext' ((congrArg Cat.Hom.toFunctor (congrArg SSet.hoFunctor.map
    ((congrArg Prestack.pullback (spreadDiagonal_id (X := X) W)).trans (pullback_id _)))).trans
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)))

/-- The pullback along the identity of labels. -/
def relabelId : sheafRelabel (hm := hm) (X := X) (W := W) (id : Fin (n + 1) → Fin (n + 1)) ≅
    𝟭 (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :=
  colourFunctorCongr _ _ (relabel_id n hm X W) ≪≫
    colourFunctorId (isOperatorCategory_homotopyIndex _)

instance : NatTrans.IsMonoidal (relabelId (hm := hm) (X := X) (W := W) (n := n)).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((colourFunctorCongr (isOperatorCategory_homotopyIndex _)
    (isOperatorCategory_homotopyIndex _) (relabel_id n hm X W)).hom ≫
      (colourFunctorId (isOperatorCategory_homotopyIndex _)).hom))

theorem obj_sheafRelabel_id (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :
    (sheafRelabel id).obj A = A :=
  congrArg (fun S => (colourFunctor (isOperatorCategory_homotopyIndex _)
    (isOperatorCategory_homotopyIndex _) S).obj A) (relabel_id n hm X W)

theorem relabelId_hom_app (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :
    relabelId.hom.app A = eqToHom (obj_sheafRelabel_id A) :=
  (congrArg (· ≫ 𝟙 _) (colourFunctorCongr_app (isOperatorCategory_homotopyIndex _)
    (isOperatorCategory_homotopyIndex _) _ A)).trans (Category.comp_id _)

/-- Relabelling twice, the second time along the identity. -/
theorem relabelIso_relabelId (φ : Fin (r + 1) → Fin (n + 1))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
    (SheafOp.relabelIso (χ := id) (fun _ => rfl : ∀ i, id (φ i) = φ i) A).hom ≫
      relabelId.hom.app ((sheafRelabel φ).obj A) = 𝟙 _ := by
  rw [SheafOp.relabelIso_hom, relabelId_hom_app]
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

/-- Relabelling twice, the first time along the identity. -/
theorem relabelIso_map_relabelId (χ : Fin (r + 1) → Fin (n + 1))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
    (SheafOp.relabelIso (φ := id) (fun _ => rfl : ∀ i, χ (id i) = χ i) A).hom ≫
      (sheafRelabel χ).map (relabelId.hom.app A) = 𝟙 _ := by
  rw [SheafOp.relabelIso_hom, relabelId_hom_app, eqToHom_map]
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

/-- The pullback of an exterior product along the identity. -/
theorem relabelTensor_relabelId (φ : Fin (r + 1) → Fin (n + 1)) (ψ : Fin (s + 1) → Fin (n + 1))
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s)))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
    (relabelTensor (χ := id) (fun _ => rfl : ∀ i, id (φ i) = φ i)
      (fun _ => rfl : ∀ i, id (ψ i) = ψ i) V A).hom ≫ relabelId.hom.app _ = 𝟙 _ := by
  have h : μ (sheafRelabel id) _ _ ≫ relabelId.hom.app _ = _ :=
    NatTrans.IsMonoidal.tensor (τ := (relabelId (hm := hm) (X := X) (W := W) (n := n)).hom)
      ((sheafRelabel ψ).obj V) ((sheafRelabel φ).obj A)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ 𝟙 _) (tensorHom_comp_tensorHom
    (C := ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) _ _ _ _)).trans ?_)
  refine (Category.comp_id _).trans ?_
  exact (congrArg₂ (· ⊗ₘ ·) (relabelIso_relabelId ψ V) (relabelIso_relabelId φ A)).trans
    (id_tensorHom_id _ _)

/-- The pullback of a tensor product. -/
theorem relabelTensor_map_relabelId (χ : Fin (r + 1) → Fin (n + 1))
    (V A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
    (relabelTensor (φ := id) (ψ := id) (fun _ => rfl : ∀ i, χ (id i) = χ i)
      (fun _ => rfl : ∀ i, χ (id i) = χ i) V A).hom ≫
        (sheafRelabel χ).map (relabelId.hom.app V ⊗ₘ relabelId.hom.app A) =
          μ (sheafRelabel χ) V A := by
  have h := μ_natural (sheafRelabel χ) (relabelId.hom.app V) (relabelId.hom.app A)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ μ (sheafRelabel χ) V A) ?_).trans
    (Category.id_comp _))
  exact (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·)
    (relabelIso_map_relabelId χ V) (relabelIso_map_relabelId χ A)).trans (id_tensorHom_id _ _))

/-- Maps between exterior products do not change along the identity. -/
theorem relabelTensor_comp_map (φ : Fin (r + 1) → Fin (n + 1)) (ψ : Fin (s + 1) → Fin (n + 1))
    {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
    {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
    (v : (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A ⟶
      (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A') :
    (relabelTensor (χ := id) (fun _ => rfl : ∀ i, id (φ i) = φ i)
      (fun _ => rfl : ∀ i, id (ψ i) = ψ i) V A).hom ≫ (sheafRelabel id).map v ≫
        (relabelTensor (χ := id) (fun _ => rfl : ∀ i, id (φ i) = φ i)
          (fun _ => rfl : ∀ i, id (ψ i) = ψ i) V A').inv = v := by
  have e : (sheafRelabel id).map v ≫ relabelId.hom.app _ = relabelId.hom.app _ ≫ v :=
    relabelId.hom.naturality v
  rw [← Category.assoc, Iso.comp_inv_eq, ← cancel_mono (relabelId.hom.app _)]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v)
    (relabelTensor_relabelId φ ψ V A)).trans ((Category.id_comp v).trans ?_))
  exact (Category.comp_id v).symm.trans ((congrArg (v ≫ ·)
    (relabelTensor_relabelId φ ψ V A').symm).trans (Category.assoc _ _ _).symm)

variable {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ}
  {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {U V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
  {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
  {h : AreJointlySurjective φ ψ} [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]
  [∀ n, HasFiniteCoproducts (Q.Fiber (wholeObj.{u} n))]
  [Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
  [(colourImage R hΦ n).Additive]

/-- **The commutator with a tensor product.** -/
theorem IsCommutator.tensorObj (hP : HasTuples P) (hQ : HasTuples Q)
    {k₁ : AreJointlySurjective id ψ} {k₂ : AreJointlySurjective ψ id}
    (s₁ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₁ (Equiv.refl _)) (0 : Fin 2))
    (s₂ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₂ (Equiv.refl _)) (1 : Fin 2))
    {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
    {v : (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A ⟶
      (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A'}
    {w : (sheafRelabel ψ).obj U ⊗ (sheafRelabel φ).obj A ⟶
      (sheafRelabel ψ).obj U ⊗ (sheafRelabel φ).obj A'}
    (hv : IsCommutator hΦ V h κ v) (hw : IsCommutator hΦ U h κ w)
    {d : (sheafRelabel ψ).obj (U ⊗ V) ⊗ (sheafRelabel φ).obj A ⟶
      (sheafRelabel ψ).obj (U ⊗ V) ⊗ (sheafRelabel φ).obj A'}
    (hd : μ (sheafRelabel ψ) U V ▷ (sheafRelabel φ).obj A ≫ d =
      ((α_ _ _ _).hom ≫ (sheafRelabel ψ).obj U ◁ v ≫ (α_ _ _ _).inv +
        (exchangeLast _ _ _).hom ≫ w ▷ (sheafRelabel ψ).obj V ≫ (exchangeLast _ _ _).inv) ≫
          μ (sheafRelabel ψ) U V ▷ (sheafRelabel φ).obj A') :
    IsCommutator hΦ (U ⊗ V) h κ d := by
  let j : (sheafRelabel id).obj U ⊗ (sheafRelabel id).obj V ≅ U ⊗ V :=
    tensorIso (relabelId.app U) (relabelId.app V)
  have h₃ : AreJointlySurjective (id : Fin (s + 1) → _) id := fun i => .inl ⟨i, rfl⟩
  have h₀ := IsCommutator.tensor h₃ k₁ k₂ h (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hP hQ s₁ s₂ hv hw
    (d := (sheafRelabel ψ).map j.hom ▷ _ ≫ d ≫ (sheafRelabel ψ).map j.inv ▷ _) ?_
  · refine h₀.of_iso hP j ?_
    simp only [Category.assoc, ← comp_whiskerRight, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, id_whiskerRight, Category.comp_id]
  · have h₁ : (SheafTriple.firstIso (χ := id) (ω₂ := ψ) (fun _ => rfl : ∀ i, id (φ i) = φ i)
          (fun _ => rfl) ((sheafRelabel ψ).obj U) V A).hom ≫
        (sheafRelabel ψ).obj U ◁ (sheafRelabel id).map v ≫
          (SheafTriple.firstIso (χ := id) (ω₂ := ψ) (fun _ => rfl : ∀ i, id (φ i) = φ i)
            (fun _ => rfl) ((sheafRelabel ψ).obj U) V A').inv =
        (α_ _ _ _).hom ≫ (sheafRelabel ψ).obj U ◁ v ≫ (α_ _ _ _).inv := by
      refine Eq.trans ?_ (congrArg (fun t => (α_ _ _ _).hom ≫ (sheafRelabel ψ).obj U ◁ t ≫
        (α_ _ _ _).inv) (relabelTensor_comp_map φ ψ v))
      simp [SheafTriple.firstIso]
    have h₂ : (SheafTriple.outerIso (χ := id) (ω₃ := ψ) (fun _ => rfl : ∀ i, id (φ i) = φ i)
          (fun _ => rfl) U ((sheafRelabel ψ).obj V) A).hom ≫
        (sheafRelabel id).map w ▷ (sheafRelabel ψ).obj V ≫
          (SheafTriple.outerIso (χ := id) (ω₃ := ψ) (fun _ => rfl : ∀ i, id (φ i) = φ i)
            (fun _ => rfl) U ((sheafRelabel ψ).obj V) A').inv =
        (exchangeLast _ _ _).hom ≫ w ▷ (sheafRelabel ψ).obj V ≫ (exchangeLast _ _ _).inv := by
      refine Eq.trans ?_ (congrArg (fun t => (exchangeLast _ _ _).hom ≫
        t ▷ (sheafRelabel ψ).obj V ≫ (exchangeLast _ _ _).inv) (relabelTensor_comp_map φ ψ w))
      simp [SheafTriple.outerIso]
    have hT : (relabelTensor (φ := id) (ψ := id) (fun _ => rfl : ∀ i, ψ (id i) = ψ i)
        (fun _ => rfl : ∀ i, ψ (id i) = ψ i) U V).hom ≫ (sheafRelabel ψ).map j.hom =
          μ (sheafRelabel ψ) U V := relabelTensor_map_relabelId ψ U V
    refine Eq.trans ?_ (congrArg₂ (fun a b => (a + b) ≫ (relabelTensor (φ := id) (ψ := id)
      (fun _ => rfl : ∀ i, ψ (id i) = ψ i) (fun _ => rfl : ∀ i, ψ (id i) = ψ i) U V).hom ▷
        (sheafRelabel φ).obj A') h₁.symm h₂.symm)
    exact comp_conj_eq (i := whiskerRightIso ((sheafRelabel ψ).mapIso j) _)
      (i' := whiskerRightIso ((sheafRelabel ψ).mapIso j) _)
      ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ (sheafRelabel φ).obj A) hT))
      ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ (sheafRelabel φ).obj A') hT)) hd

open CategoryTheory.Functor.OplaxMonoidal

/-- A map with coefficients, after the unit at other labels. -/
abbrev atUnit (φ : Fin (r + 1) → Fin (n + 1))
    {M L : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} (x : M ⟶ M ⊗ L) :
    M ⊗ (sheafRelabel φ).obj (𝟙_ _) ⟶ M ⊗ L :=
  M ◁ η (sheafRelabel φ) ≫ (ρ_ M).hom ≫ x

/-- **The Leibniz rule for commutators** with coefficients. -/
theorem IsCommutator.leibniz (hP : HasTuples P) (hQ : HasTuples Q)
    {k₁ : AreJointlySurjective id ψ} {k₂ : AreJointlySurjective ψ id}
    (s₁ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₁ (Equiv.refl _)) (0 : Fin 2))
    (s₂ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₂ (Equiv.refl _)) (1 : Fin 2))
    {κ : (colourImage R hΦ r).obj (𝟙_ _) ⟶ (colourImage R hΦ r).obj A}
    {x : (sheafRelabel ψ).obj U ⟶ (sheafRelabel ψ).obj U ⊗ (sheafRelabel φ).obj A}
    {y : (sheafRelabel ψ).obj V ⟶ (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A}
    (hx : IsCommutator hΦ U h κ (atUnit φ x)) (hy : IsCommutator hΦ V h κ (atUnit φ y)) :
    IsCommutator hΦ (U ⊗ V) h κ (atUnit φ (δ (sheafRelabel ψ) U V ≫
      MainEquivalence.leibniz (𝟙 _) x (𝟙 _) y ≫ μ (sheafRelabel ψ) U V ▷ _)) := by
  refine IsCommutator.tensorObj hP hQ s₁ s₂ hy hx ?_
  refine Eq.trans ?_ (congrArg (· ≫ μ (sheafRelabel ψ) U V ▷ (sheafRelabel φ).obj A)
    (comp_leibniz (η (sheafRelabel φ)) x y))
  rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc, Functor.Monoidal.μ_δ_assoc,
    Category.assoc, Category.assoc]

end SatakeTheory.MainEquivalence
