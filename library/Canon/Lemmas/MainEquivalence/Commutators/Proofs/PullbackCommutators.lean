import Canon.Lemmas.MainEquivalence.Commutators.Proofs.UnitCommutators

/-!
# Commutators with pullbacks

The pullback of a sheaf along a map of labels is its exterior product with the unit for all labels.
So its commutator with a map that commutes with the units is the pullback of that of the sheaf.

## Main results

* `SatakeTheory.MainEquivalence.IsCommutator.pullback`: commutators with pullbacks.
* `SatakeTheory.MainEquivalence.IsCommutator.withCoefficients`: the case of maps with coefficients.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s t l m n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k}

variable (hm X W) in
/-- The pullback of the unit. -/
theorem relabelIso_unit {φ : Fin (r + 1) → Fin (m + 1)} {χ : Fin (m + 1) → Fin (n + 1)}
    {ω : Fin (r + 1) → Fin (n + 1)} (h : ∀ i, χ (φ i) = ω i) :
    (SheafOp.relabelIso h (𝟙_ (ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))))).hom ≫
      (sheafRelabel χ).map (η (sheafRelabel φ)) ≫ η (sheafRelabel χ) = η (sheafRelabel ω) := by
  have hτ : NatTrans.IsMonoidal
      (eqToHom (SheafOp.sheafRelabel_comp (hm := hm) (X := X) (W := W) h)) :=
    isMonoidal_pullbackColourMap_comp hm (SheafOp.spreadDiagonal_relabel X W h)
  refine comp_unit_eq (F := sheafRelabel φ) (G := sheafRelabel χ) (H := sheafRelabel ω)
    (Eq.trans (congrArg (_ ≫ ·) ?_) hτ.unit)
  rw [eqToHom_app, SheafOp.relabelIso, eqToIso.inv]

/-- The pullback of the exterior product with the unit. -/
theorem relabelTensor_unit {ψ : Fin (t + 1) → Fin (m + 1)} {χ : Fin (m + 1) → Fin (n + 1)}
    {ω : Fin (t + 1) → Fin (n + 1)} (h : ∀ i, χ (ψ i) = ω i)
    (U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))) :
    (relabelTensor (φ := id) (fun _ => rfl : ∀ i, χ (id i) = χ i) h U (𝟙_ _)).hom ≫
        (sheafRelabel χ).map ((sheafRelabel ψ).obj U ◁ relabelId.hom.app (𝟙_ _) ≫ (ρ_ _).hom) =
      (sheafRelabel ω).obj U ◁ η (sheafRelabel χ) ≫ (ρ_ _).hom ≫ (SheafOp.relabelIso h U).hom := by
  refine (Category.assoc _ _ _).trans ?_
  exact tensorHom_comp_unit (sheafRelabel χ) (i := relabelId.hom.app (𝟙_ _)) _
    (relabelIso_map_relabelId χ _)

/-- Pullbacks of maps with coefficients. -/
theorem map_atUnit {U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}
    {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
    {φ₂ : Fin (r + 1) → Fin (l + 1)} {ψ₂ : Fin (t + 1) → Fin (l + 1)}
    (x : (sheafRelabel ψ₂).obj U ⟶ (sheafRelabel ψ₂).obj U ⊗ (sheafRelabel φ₂).obj B)
    {χ₂ : Fin (l + 1) → Fin (n + 1)} {ω : Fin (r + 1) → Fin (n + 1)}
    {ω' : Fin (t + 1) → Fin (n + 1)} (e₂ : ∀ i, χ₂ (φ₂ i) = ω i) (e₂' : ∀ i, χ₂ (ψ₂ i) = ω' i) :
    (relabelTensor e₂ e₂' U (𝟙_ _)).hom ≫ (sheafRelabel χ₂).map (atUnit φ₂ x) ≫
        (relabelTensor e₂ e₂' U B).inv =
      atUnit ω ((SheafOp.relabelIso e₂' U).hom ≫
        MainEquivalence.withCoefficients (sheafRelabel χ₂) x (SheafOp.relabelIso e₂ B).inv ≫
          (SheafOp.relabelIso e₂' U).inv ▷ _) :=
  map_comp_unit_withCoefficients (sheafRelabel χ₂) x (SheafOp.relabelIso e₂' U)
    (SheafOp.relabelIso e₂ B) (relabelIso_unit hm X W e₂)

variable {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ}
  {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}
  [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]
  [∀ n, HasFiniteCoproducts (Q.Fiber (wholeObj.{u} n))]
  [∀ n, Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
  [∀ n, MonoidalPreadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
  [∀ {m n : ℕ} (χ : Fin (m + 1) → Fin (n + 1)),
    (sheafRelabel (hm := hm) (X := X) (W := W) χ).Additive]
  [∀ n, (colourImage R hΦ n).Additive]

/-- **Commutators with pullbacks** along maps of labels. -/
theorem IsCommutator.pullback (hP : HasTuples P) (hQ : HasTuples Q) (hs : HasAdditiveJoins Q)
    {φ₂ : Fin (r + 1) → Fin (l + 1)} {ψ₂ : Fin (t + 1) → Fin (l + 1)}
    {h₂ : AreJointlySurjective φ₂ ψ₂}
    {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'} {w}
    (hw : IsCommutator hΦ U h₂ κ w) {χ : Fin (m + 1) → Fin (n + 1)} {ω : Fin (r + 1) → Fin (n + 1)}
    {k : AreJointlySurjective ω χ} (h₁ : IsCommutator hΦ (𝟙_ _) k κ 0)
    (ψ : Fin (t + 1) → Fin (m + 1)) (χ₂ : Fin (l + 1) → Fin (n + 1)) (e₂ : ∀ i, χ₂ (φ₂ i) = ω i)
    (e₂' : ∀ i, χ₂ (ψ₂ i) = χ (ψ i))
    {d : (sheafRelabel χ).obj ((sheafRelabel ψ).obj U) ⊗ (sheafRelabel ω).obj A ⟶
      (sheafRelabel χ).obj ((sheafRelabel ψ).obj U) ⊗ (sheafRelabel ω).obj A'}
    (hd : (SheafOp.relabelIso (fun _ => rfl) U).hom ▷ _ ≫ d =
      ((relabelTensor e₂ e₂' U A).hom ≫ (sheafRelabel χ₂).map w ≫
        (relabelTensor e₂ e₂' U A').inv) ≫ (SheafOp.relabelIso (fun _ => rfl) U).hom ▷ _) :
    IsCommutator hΦ ((sheafRelabel ψ).obj U) k κ d := by
  have h₃ : AreJointlySurjective id ψ := fun i => .inl ⟨i, rfl⟩
  have k₁ : AreJointlySurjective id fun i => χ (ψ i) := fun i => .inl ⟨i, rfl⟩
  have k₂ : AreJointlySurjective χ χ₂ := fun j =>
    (k j).elim (fun ⟨i, hi⟩ => .inr ⟨φ₂ i, (e₂ i).trans hi⟩) .inl
  let j : (sheafRelabel ψ).obj U ⊗ (sheafRelabel id).obj (𝟙_ _) ≅ (sheafRelabel ψ).obj U :=
    whiskerLeftIso _ (relabelId.app (𝟙_ _)) ≪≫ ρ_ _
  have h₀ := IsCommutator.tensor h₃ k₁ k₂ k (fun _ => rfl) (fun _ => rfl) e₂ e₂' (fun _ => rfl)
    (fun _ => rfl) hP hQ (hs k₁ 0) (hs k₂ 1) h₁ hw
    (d := (sheafRelabel χ).map j.hom ▷ _ ≫ d ≫ (sheafRelabel χ).map j.inv ▷ _) ?_
  · refine h₀.of_iso hP j ?_
    simp only [Category.assoc, ← comp_whiskerRight, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, id_whiskerRight, Category.comp_id]
  · have h₅ := exchangeLast_comp_unit (η (sheafRelabel χ)) ((relabelTensor e₂ e₂' U A).hom ≫
      (sheafRelabel χ₂).map w ≫ (relabelTensor e₂ e₂' U A').inv)
    refine comp_conj_eq (i := whiskerRightIso ((sheafRelabel χ).mapIso j) _)
      (i' := whiskerRightIso ((sheafRelabel χ).mapIso j) _)
      ((comp_whiskerRight _ _ _).symm.trans
        (congrArg (· ▷ (sheafRelabel ω).obj A) (relabelTensor_unit (fun _ => rfl) U)))
      ((comp_whiskerRight _ _ _).symm.trans
        (congrArg (· ▷ (sheafRelabel ω).obj A') (relabelTensor_unit (fun _ => rfl) U))) ?_
    have h₆ (B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
        ((sheafRelabel fun i => χ (ψ i)).obj U ◁ η (sheafRelabel χ) ≫ (ρ_ _).hom ≫
          (SheafOp.relabelIso (χ := χ) (fun _ => rfl) U).hom) ▷ (sheafRelabel ω).obj B =
        ((sheafRelabel fun i => χ (ψ i)).obj U ◁ η (sheafRelabel χ) ≫ (ρ_ _).hom) ▷ _ ≫
          (SheafOp.relabelIso (χ := χ) (fun _ => rfl) U).hom ▷ _ := by
      rw [← comp_whiskerRight, Category.assoc]
    refine (congrArg (· ≫ d) (h₆ A)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      hd).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₅.symm).trans
        ((Category.assoc _ _ _).trans ?_)))))
    refine congrArg₂ (· ≫ ·) ?_ (h₆ A').symm
    simp [SheafTriple.outerIso]

/-- **Commutators of maps with coefficients** with pullbacks. -/
theorem IsCommutator.withCoefficients (hP : HasTuples P) (hQ : HasTuples Q)
    (hs : HasAdditiveJoins Q) {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
    {φ₂ : Fin (r + 1) → Fin (l + 1)} {ψ₂ : Fin (t + 1) → Fin (l + 1)}
    {h₂ : AreJointlySurjective φ₂ ψ₂}
    {κ : (colourImage R hΦ r).obj (𝟙_ _) ⟶ (colourImage R hΦ r).obj B}
    {x : (sheafRelabel ψ₂).obj U ⟶ (sheafRelabel ψ₂).obj U ⊗ (sheafRelabel φ₂).obj B}
    (hx : IsCommutator hΦ U h₂ κ (atUnit φ₂ x)) {χ : Fin (m + 1) → Fin (n + 1)}
    {ω : Fin (r + 1) → Fin (n + 1)} {k : AreJointlySurjective ω χ}
    (h₁ : IsCommutator hΦ (𝟙_ _) k κ 0) (ψ : Fin (t + 1) → Fin (m + 1))
    (χ₂ : Fin (l + 1) → Fin (n + 1)) (e₂ : ∀ i, χ₂ (φ₂ i) = ω i) (e₂' : ∀ i, χ₂ (ψ₂ i) = χ (ψ i))
    (p : (sheafRelabel χ).obj ((sheafRelabel ψ).obj U) =
      (sheafRelabel χ₂).obj ((sheafRelabel ψ₂).obj U))
    (q : (sheafRelabel χ₂).obj ((sheafRelabel φ₂).obj B) = (sheafRelabel ω).obj B) :
    IsCommutator hΦ ((sheafRelabel ψ).obj U) k κ (atUnit ω (eqToHom p ≫
      MainEquivalence.withCoefficients (sheafRelabel χ₂) x (eqToHom q) ≫
        eqToHom p.symm ▷ _)) := by
  refine hx.pullback hP hQ hs h₁ ψ χ₂ e₂ e₂'
    (((congrArg (· ≫ _) (map_atUnit x e₂ e₂')).trans ?_).symm)
  have hp : (SheafOp.relabelIso e₂' U).inv ≫
      (SheafOp.relabelIso (χ := χ) (φ := ψ) (fun _ => rfl) U).hom = eqToHom p.symm := by
    rw [SheafOp.relabelIso, SheafOp.relabelIso, eqToIso.inv, eqToIso.hom]
    exact eqToHom_trans _ _
  have hp' : (SheafOp.relabelIso (χ := χ) (φ := ψ) (fun _ => rfl) U).hom ≫ eqToHom p =
      (SheafOp.relabelIso e₂' U).hom := by
    rw [SheafOp.relabelIso, SheafOp.relabelIso, eqToIso.hom, eqToIso.hom]
    exact eqToHom_trans _ _
  have hq : (SheafOp.relabelIso e₂ B).inv = eqToHom q := by
    rw [SheafOp.relabelIso, eqToIso.inv]
  rw [← hp, ← hq, ← hp', ← whisker_exchange_assoc, rightUnitor_naturality_assoc]
  simp only [Category.assoc, comp_whiskerRight]

end SatakeTheory.MainEquivalence
