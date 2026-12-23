import Canon.Lemmas.MainEquivalence.CentralCharacters.KilledMaps
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.ClosedMembers

/-!
# Idempotents and the closed members of a family

Let an idempotent act on the maps from an object to the images of sheaves under an exact functor.
If these maps are finite on a family of points and the idempotent kills them at the closed members
of the family, then it kills them at the whole family.

## Main results

* `SatakeTheory.MainEquivalence.killedBy_of_maximalIdeals`: the modules over an algebra.
* `SatakeTheory.IsResolvedLift.pointImages_le_killedBy`: families of points.
-/

universe v u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat Pretriangulated
  CategoryTheory.Triangulated

noncomputable section

namespace SatakeTheory

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] SatakeTheory.MainEquivalence.moduleHom in
/-- **Closed points suffice** for an idempotent to kill all maps to the image of an algebra. -/
theorem MainEquivalence.killedBy_of_maximalIdeals {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    [IsNoetherianRing (zeroHomology R.1)] {C : Type*} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (F : StableHomotopy (isStableCategory_moduleCategory R) ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]
    [F.Additive] {Y : C} {p : Y ⟶ Y} [((killedBy p).inverseImage F).IsTriangulated]
    (hp : p ≫ p = p) (hR : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule R)⟦n⟧ ⟶ freeModule R, f = 0)
    (h₁ : ∀ i : ℤ, Module.Finite (zeroHomology R.1)
      ((homFunctor (zeroHomology R.1) F Y).obj ((freeModule R)⟦i⟧)))
    (h : ∀ m : Ideal (zeroHomology R.1), m.IsMaximal → ∀ V : ModuleCat.{u} (zeroHomology R.1),
      (∀ a ∈ m, ∀ v : V, a • v = 0) → killedBy p (F.obj ((heart R).obj V))) :
    killedBy p (F.obj (freeModule R)) := by
  -- an idempotent is zero if its complement is bijective
  let φ : homFunctor (zeroHomology R.1) F Y ⟶ homFunctor (zeroHomology R.1) F Y :=
    { app M := ModuleCat.ofHom
        { toFun g := (𝟙 Y - p) ≫ g
          map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
          map_smul' _ _ := (Category.assoc _ _ _).symm }
      naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => (Category.assoc _ _ _).symm) }
  have hF (X) (i : ℤ) : (∀ a : Y ⟶ F.obj (X⟦i⟧), p ≫ a = 0) ↔ ∀ a : Y ⟶ (F.obj X)⟦i⟧, p ≫ a = 0 :=
    ⟨fun h a => (cancel_mono ((F.commShiftIso i).inv.app X)).1
      ((Category.assoc _ _ _).trans ((h _).trans zero_comp.symm)),
    fun h a => (cancel_mono ((F.commShiftIso i).hom.app X)).1
      ((Category.assoc _ _ _).trans ((h _).trans zero_comp.symm))⟩
  intro i
  refine (hF _ i).1 fun a => (bijective_freeModule_of_maximalIdeals φ ((killedBy p).inverseImage F)
    (fun X hX i => ?_) hR h₁ h₁ h i).1 (a₁ := p ≫ a) (a₂ := 0) ?_
  · have h₂ {Z} (a : Y ⟶ Z) (ha : p ≫ a = 0) : (𝟙 Y - p) ≫ a = a := by
      rw [Preadditive.sub_comp, Category.id_comp, ha, sub_zero]
    have h₃ : ⇑(φ.app (X⟦i⟧)) = id := funext fun a => h₂ a ((hF X i).2 (hX i) a)
    exact h₃ ▸ Function.bijective_id
  · have h₂ : (𝟙 Y - p) ≫ p ≫ a = (𝟙 Y - p) ≫ 0 := by
      rw [← Category.assoc, Preadditive.sub_comp, Category.id_comp, hp, sub_self, zero_comp,
        comp_zero]
    exact h₂

variable {J : Type (u + 1)} [Category.{u} J] {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k}
  {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}
  (h : IsResolvedLift (nerveMap D) x s)
  {C : Type*} [Category.{u + 1} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C) [e.CommShift ℤ] [e.IsTriangulated] {c : J}
  {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj c))) ⥤
    StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value c ⊣ G) [G.CommShift ℤ]
  [G.IsTriangulated]

include h adj

/-- **Closed members suffice** for an idempotent to kill all maps to direct images. -/
theorem IsResolvedLift.pointImages_le_killedBy {Z : C} {p : Z ⟶ Z} (hp : p ≫ p = p)
    [((killedBy p).inverseImage e).IsLocalizing.{u}] [IsNoetherianRing (D.obj c)]
    [∀ I : Type u, PreservesColimitsOfShape (Discrete I) G]
    (hG : ∀ i : ℤ, IsFiniteFrom (G ⋙ e) (Z⟦i⟧) (freeModule _))
    (hc : ∀ m : Ideal (D.obj c), m.IsMaximal → ∃ (a : J) (φ : c ⟶ a),
      Function.Surjective (D.map φ).hom ∧ (∀ b, (D.map φ).hom b = 0 → b ∈ m) ∧
        pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm a)) ≤ (killedBy p).inverseImage e) :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm c)) ≤ (killedBy p).inverseImage e :=
  have : IsNoetherianRing (zeroHomology (resolvedObj k (D.obj c)).1) :=
    isNoetherianRing_of_ringEquiv _ (resolvedZeroHomologyEquiv (D.obj c)).symm
  have : ((killedBy p).inverseImage (G ⋙ e)).IsTriangulated :=
    inferInstanceAs (((killedBy p).inverseImage e).inverseImage G).IsTriangulated
  h.pointImages_le_of_closedMembers adj (killedBy_of_maximalIdeals (G ⋙ e) hp
    (fun _ hn => hom_shift_freeModule_eq_zero (D.obj c) hn)
    fun i => ((hG (-i)).shift (neg_add_cancel i)).finite_freeModule) hc

end SatakeTheory

end
