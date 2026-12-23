import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.GapSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.GluedMaps

/-!
# Maps from operators with zeros to functions on a curve

Let `x` be a rational point of a smooth projective curve, `W₀` its complement and `W₁` an affine
neighbourhood with a function `s` whose only zero is `x`, of order one. Maps of D-modules from the
operators on `W₀` with poles of order at most `n` at `x` to the functions correspond to the
functions on `W₀` whose Laurent series start in degree `n`.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_shift_poleModules`: there are no maps to the other
  shifts if `-n` is large.
* `SatakeTheory.CoarseFunctor.existsUnique_poleFunction_eq`: maps and functions.
* `SatakeTheory.CoarseFunctor.bijective_coeff_poleFunction`: the coefficients of the functions outside
  the gaps.
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Abelian ClassicalLanglands
open AlgebraicSet CurveField LaurentSeries
open DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W₀ W₁ : X.left.Opens}

/-- Functions act on the structure sheaf by multiplication. -/
theorem functionOperator_smul {W : X.left.Opens} (r : Γ(X.left, W))
    (a : (DModule.structureSheaf X).obj.val.obj (op W)) :
    functionOperator W r • a = r * (show Γ(X.left, W) from a) :=
  congrArg (· * (show Γ(X.left, W) from a)) (restrictSections_self X W r)

variable {s : Γ(X.left, W₁)} (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s)

include hs in
/-- The function is invertible on the overlap. -/
theorem isUnit_restrictSections :
    IsUnit (restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) s) := by
  have h : restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) s =
      restrictSections X hs (restrictSections X (X.left.basicOpen_le s) s) :=
    (restrictSections_restrictSections X _ _ s).symm
  rw [h]
  exact (RingedSpace.isUnit_res_basicOpen _ s).map (restrictSections X hs)

/-- The powers of a function on the overlap, as operators. -/
theorem polePower_eq (n : ℤ) : polePower hs n = functionOperator (W₀ ⊓ W₁)
    (((isUnit_restrictSections hs).unit ^ n : Γ(X.left, W₀ ⊓ W₁)ˣ) : Γ(X.left, W₀ ⊓ W₁)) := by
  have h : (isUnit_resOperators hs).unit = Units.map (functionOperator (W₀ ⊓ W₁)).toMonoidHom
      (isUnit_restrictSections hs).unit :=
    Units.ext (resOperators_functionOperator _ s)
  rw [polePower, h, ← map_zpow]
  rfl

/-- They act on functions by multiplication. -/
theorem polePower_smul (n : ℤ) (a : (DModule.structureSheaf X).obj.val.obj (op (W₀ ⊓ W₁))) :
    polePower hs n • a = (((isUnit_restrictSections hs).unit ^ n : Γ(X.left, W₀ ⊓ W₁)ˣ) :
      Γ(X.left, W₀ ⊓ W₁)) * (show Γ(X.left, W₀ ⊓ W₁) from a) :=
  (congrArg (· • a) (polePower_eq hs n)).trans (functionOperator_smul _ a)

end

-- instances as in the files on glued modules
attribute [local instance high] containsZero_isQuasicoherentDModule
  CategoryTheory.instHasWeakSheafifyOfHasSheafify

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
  [X.left.IsSeparated] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  (hW₀ : ∀ y, y ∈ W₀ ↔ y ≠ ratPointImage x) (hW : W₀ ⊔ W₁ = ⊤)
  [Nonempty W₀] [hne : Nonempty (W₀ ⊓ W₁ : X.left.Opens)] {s : Γ(X.left, W₁)}
  (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s)
  (hx : ratPointImage x ∈ W₁) (hst : X.left.presheaf.germ W₁ _ hx s = t)

include ht hW₀ hW hst in
/-- **Operators with zeros of high order have no maps to the other shifts of the functions** in the
derived category. -/
theorem subsingleton_hom_shift_poleModules [HasDerivedCategory.{w} (DModule X)]
    {J : Set ℤ} {M n : ℤ} (hJ : ∀ m ∈ J, -M ≤ m) (hn : n ≤ -M)
    (h : ∀ w : k⸨X⸩, ∃ a : Γ(X.left, W₀), ∀ m ∉ J,
      (ht.laurentExpansion (X.left.germToFunctionField W₀ a)).coeff m = w.coeff m)
    {i : ℤ} (hi : i ≠ 0) :
    Subsingleton ((DerivedCategory.singleFunctor _ 0).obj ((poleModules hs h₀ h₁).obj n) ⟶
      ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf X))⟦i⟧) := by
  have := HasExt.standard (DModule X)
  refine subsingleton_hom_shift_of_ext (fun m e => ?_) hi
  refine ext_glued_eq_zero h₀ h₁ (τ := polePower hs (-n)) hW ?_ (Units.isUnit _) (fun _ m => ?_) e
  · exact (Units.val_mul _ _).symm.trans (by rw [← zpow_add, neg_add_cancel]; rfl)
  · obtain ⟨a, b, hab⟩ := exists_zpow_mul_add_eq ht hx hst (isUnit_restrictSections hs).unit_spec
      hW₀ hJ (le_neg_of_le_neg hn) h m
    exact ⟨a, b, (congrArg (· + _) (polePower_smul hs (-n) _)).trans hab⟩

section Hom

variable {n : ℤ} {g₀ : ((poleModules hs h₀ h₁).obj n).obj.val.obj (op W₀)}
  {g₁ : ((poleModules hs h₀ h₁).obj n).obj.val.obj (op W₁)}
  (hg₀ : (gluedFst h₀ h₁ (polePower hs n)).hom.val.app (op W₀) g₀ = (1 : OperatorsOn (W₀ ⊓ W₀)))
  (hg₁ : (gluedSnd h₀ h₁ (polePower hs n)).hom.val.app (op W₁) g₁ = (1 : OperatorsOn (W₁ ⊓ W₁)))

/-- The function on the complement of the point that is the value on the generator. -/
def poleFunction (g₀ : ((poleModules hs h₀ h₁).obj n).obj.val.obj (op W₀))
    (l : (poleModules hs h₀ h₁).obj n ⟶ DModule.structureSheaf X) : Γ(X.left, W₀) :=
  l.hom.val.app (op W₀) g₀

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  [Nonempty W₀] hne in
include hg₀ hg₁ in
/-- On the overlap the function is `s ^ n` times the value on the generator near the point. -/
theorem restrictSections_poleFunction
    (l : (poleModules hs h₀ h₁).obj n ⟶ DModule.structureSheaf X) :
    restrictSections X inf_le_left (poleFunction h₀ h₁ hs g₀ l) =
      (((isUnit_restrictSections hs).unit ^ n : Γ(X.left, W₀ ⊓ W₁)ˣ) : Γ(X.left, W₀ ⊓ W₁)) *
        restrictSections X inf_le_right (show Γ(X.left, W₁) from l.hom.val.app (op W₁) g₁) :=
  (resHom_app_eq h₀ h₁ (σ := polePower hs n) (Units.isUnit _) hg₀ hg₁ l).trans
    (polePower_smul hs n _)

include ht hst hg₀ hg₁ in
/-- The function has no coefficients below `n`. -/
theorem coeff_poleFunction_eq_zero (l : (poleModules hs h₀ h₁).obj n ⟶ DModule.structureSheaf X)
    {m : ℤ} (hm : m < n) : (ht.laurentExpansion
      (X.left.germToFunctionField W₀ (poleFunction h₀ h₁ hs g₀ l))).coeff m = 0 := by
  have : Nonempty W₁ := hne.map fun y => ⟨y.1, y.2.2⟩
  rw [coeff_eq_coeff_sub ht hx hst (isUnit_restrictSections hs).unit_spec
    (restrictSections_poleFunction h₀ h₁ hs hg₀ hg₁ l), laurentExpansion_germToFunctionField ht hx]
  exact (PowerSeries.coeff_coe _ _).trans (if_pos (by lia))

include ht hW₀ hW hst hg₀ hg₁ in
/-- **Maps from operators with zeros to functions** are functions on the complement of the point. -/
theorem existsUnique_poleFunction_eq {a : Γ(X.left, W₀)}
    (ha : ∀ m < n, (ht.laurentExpansion (X.left.germToFunctionField W₀ a)).coeff m = 0) :
    ∃! l, poleFunction h₀ h₁ hs g₀ l = a := by
  have : Nonempty W₁ := hne.map fun y => ⟨y.1, y.2.2⟩
  obtain ⟨b, hb⟩ := exists_eq_zpow_mul ht hx hst (isUnit_restrictSections hs).unit_spec hW₀ ha
  have e : resHom (DModule.structureSheaf X).obj inf_le_left a =
      polePower hs n • resHom (DModule.structureSheaf X).obj inf_le_right b :=
    hb.trans (polePower_smul hs n _).symm
  obtain ⟨l, hl, h⟩ := existsUnique_glued_hom h₀ h₁ (Units.isUnit _) hg₀ hg₁ hW
    (M := DModule.structureSheaf X) (m₀ := a) (m₁ := b) e
  refine ⟨l, hl.1, fun l' hl' => h l' ⟨hl', ?_⟩⟩
  have h' := restrictSections_poleFunction h₀ h₁ hs hg₀ hg₁ l'
  rw [hl', hb] at h'
  have h'' := (Units.mul_right_inj _).1 h'
  exact X.left.germToFunctionField_injective W₁
    ((germToFunctionField_restrictSections (inf_le_right : W₀ ⊓ W₁ ≤ W₁) _).symm.trans
      ((congrArg _ h''.symm).trans (germToFunctionField_restrictSections _ _)))

include ht hW₀ hW hst hg₀ hg₁ in
/-- **Maps from operators with zeros to functions** have arbitrary coefficients outside the gaps. -/
theorem bijective_coeff_poleFunction {J : Set ℤ} {M : ℤ} (hJ : ∀ m ∈ J, -M ≤ m) (hn : n ≤ -M)
    (h : ∀ w : k⸨X⸩, ∃ a : Γ(X.left, W₀), ∀ m ∉ J,
      (ht.laurentExpansion (X.left.germToFunctionField W₀ a)).coeff m = w.coeff m)
    (h' : ∀ a : Γ(X.left, W₀), (∀ m ∉ J,
      (ht.laurentExpansion (X.left.germToFunctionField W₀ a)).coeff m = 0) → a = 0) :
    Function.Bijective fun (l : (poleModules hs h₀ h₁).obj n ⟶ DModule.structureSheaf X)
      (i : {i : ℤ // n ≤ i ∧ i ∉ J}) => (ht.laurentExpansion
        (X.left.germToFunctionField W₀ (poleFunction h₀ h₁ hs g₀ l))).coeff i := by
  have hmem {m : ℤ} (hm : m < n) : m ∉ J := fun h => by linarith [hJ _ h]
  refine ⟨fun l l' hl => ?_, fun v => ?_⟩
  · have e : poleFunction h₀ h₁ hs g₀ l = poleFunction h₀ h₁ hs g₀ l' := by
      refine sub_eq_zero.1 (h' _ fun m hm => ?_)
      rw [map_sub, map_sub, HahnSeries.coeff_sub, sub_eq_zero]
      rcases lt_or_ge m n with hmn | hmn
      · rw [coeff_poleFunction_eq_zero ht h₀ h₁ hs hx hst hg₀ hg₁ l hmn,
          coeff_poleFunction_eq_zero ht h₀ h₁ hs hx hst hg₀ hg₁ l' hmn]
      · exact congrFun hl ⟨m, hmn, hm⟩
    exact (existsUnique_poleFunction_eq ht h₀ h₁ hW₀ hW hs hx hst hg₀ hg₁ fun m hm =>
      coeff_poleFunction_eq_zero ht h₀ h₁ hs hx hst hg₀ hg₁ l' hm).unique e rfl
  · classical
    let f : ℤ → k := fun m => if hm : n ≤ m ∧ m ∉ J then v ⟨m, hm⟩ else 0
    have hf : BddBelow (Function.support f) := ⟨n, fun m hm => by
      by_contra h
      exact hm (dif_neg fun h' => h h'.1)⟩
    obtain ⟨a, ha⟩ := h (HahnSeries.ofSuppBddBelow f hf)
    obtain ⟨l, hl, -⟩ := existsUnique_poleFunction_eq ht h₀ h₁ hW₀ hW hs hx hst hg₀ hg₁ (a := a)
      fun m hm => (ha m (hmem hm)).trans (dif_neg fun h => hm.not_ge h.1)
    refine ⟨l, funext fun i => ?_⟩
    dsimp only
    rw [hl, ha _ i.2.2]
    exact dif_pos i.2

end Hom

end SatakeTheory.CoarseFunctor

end
