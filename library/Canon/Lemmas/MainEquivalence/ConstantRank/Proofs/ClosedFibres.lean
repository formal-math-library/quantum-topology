import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Canon.Lemmas.MainEquivalence.ConstantRank.ClosedPoints
import Canon.Lemmas.MainEquivalence.ConstantRank.Fibres
import Canon.Lemmas.MainEquivalence.FieldPoints.PowerTorsion
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.DerivedHeart

/-!
# Bijectivity at closed points of a family

Let `F` be an exact functor from the modules over an algebra and `e` an exact functor, and let the
maps from an object `O` and from its image be finite over the algebra.  If `e` is bijective on the
maps from `O` to the images of the closed points, then it is so on the maps to the image of the
algebra.

## Main results

* `SatakeTheory.MainEquivalence.bijective_freeModule_of_maximalIdeals`: maps of homological functors.
* `SatakeTheory.MainEquivalence.homBijectiveFrom_of_maximalIdeals`
-/

universe v u

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace SatakeTheory.MainEquivalence

section Homological

variable (A : Type*) [CommRing A] {B C : Type*} [Category* B] [Category.{v} C] [Preadditive B]
  [Preadditive C] [HasZeroObject B] [HasZeroObject C] [HasShift B ℤ] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated B] [Pretriangulated C] [Linear A B] (F : B ⥤ C) [F.CommShift ℤ]
  [F.IsTriangulated] [F.Additive]

/-- The maps from an object to the images under an exact functor are a homological functor. -/
instance isHomological_homFunctor (Y : C) : (homFunctor A F Y).IsHomological where
  exact T hT := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (F.map_distinguished T hT) x hx
    exact ⟨y, hy.symm⟩

end Homological

open DerivedGeometry CommDGAlgCat

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Closed points suffice** for a map between homological functors with finite values. -/
theorem bijective_freeModule_of_maximalIdeals [IsNoetherianRing (zeroHomology R.1)]
    {H₁ H₂ : StableHomotopy (isStableCategory_moduleCategory R) ⥤ ModuleCat.{v} (zeroHomology R.1)}
    [H₁.IsHomological] [H₂.IsHomological] [H₁.Additive] [H₂.Additive]
    [H₁.Linear (zeroHomology R.1)] [H₂.Linear (zeroHomology R.1)] (φ : H₁ ⟶ H₂)
    (P : ObjectProperty (StableHomotopy (isStableCategory_moduleCategory R))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms]
    (hP : ∀ X, P X → ∀ i : ℤ, Function.Bijective (φ.app (X⟦i⟧)))
    (hR : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule R)⟦n⟧ ⟶ freeModule R, f = 0)
    (h₁ : ∀ i : ℤ, Module.Finite (zeroHomology R.1) (H₁.obj ((freeModule R)⟦i⟧)))
    (h₂ : ∀ i : ℤ, Module.Finite (zeroHomology R.1) (H₂.obj ((freeModule R)⟦i⟧)))
    (h : ∀ m : Ideal (zeroHomology R.1), m.IsMaximal → ∀ V : ModuleCat.{u} (zeroHomology R.1),
      (∀ a ∈ m, ∀ v : V, a • v = 0) → P ((heart R).obj V)) (i : ℤ) :
    Function.Bijective (φ.app ((freeModule R)⟦i⟧)) := by
  let U := freeModule R
  let Q : ObjectProperty (StableHomotopy (isStableCategory_moduleCategory R)) := fun X =>
    ∃ a b : ℤ, (∀ i < a, ∀ f : U⟦i⟧ ⟶ X, f = 0) ∧ ∀ i, b ≤ i → ∀ f : U⟦i⟧ ⟶ X, f = 0
  refine bijective_of_maximalIdeals Q (fun {X Y Z} f g δ hT hX hY => ?_)
    ⟨0, 1, fun i hi => hR i hi.ne, fun i hi => hR i (by omega)⟩ h₁ h₂
    (fun m hm X hX hX' => hP X ?_) i
  · obtain ⟨a, b, ha, hb⟩ := hX
    obtain ⟨a', b', ha', hb'⟩ := hY
    have key (i : ℤ) (h₁ : ∀ x : U⟦i - 1⟧ ⟶ X, x = 0) (h₂ : ∀ y : U⟦i⟧ ⟶ Y, y = 0)
        (z : U⟦i⟧ ⟶ Z) : z = 0 := by
      obtain ⟨y, rfl⟩ := Triangle.coyoneda_exact₃ _ hT z
        (forall_hom_shift_eq_zero (sub_add_cancel i 1) h₁ _)
      exact (congrArg (· ≫ g) (h₂ y)).trans zero_comp
    exact ⟨min (a + 1) a', max (b + 1) b', fun i hi => key i (ha _ (by omega)) (ha' _ (by omega)),
      fun i hi => key i (hb _ (by omega)) (hb' _ (by omega))⟩
  · obtain ⟨a, b, ha, hb⟩ := hX
    obtain ⟨n, hn⟩ := hX'
    exact prop_of_pow_smul_eq_zero (U := U) (fun _ => isZero_of_forall_hom_eq_zero)
      (homShiftHeartEquiv R) homShiftHeartEquiv_comp_map
      (fun _ hn V f => hom_shift_heart_eq_zero hn V f) P (h m hm) (fun _ => essImage_heart)
      exists_truncation n (b - a).toNat a X ha (fun i hi => hb i (by omega)) (fun r hr i f => by
        rw [← Category.comp_id f, ← Linear.comp_smul, hn r hr, comp_zero])

variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C]
  [Pretriangulated D] (F : StableHomotopy (isStableCategory_moduleCategory R) ⥤ C) [F.CommShift ℤ]
  [F.IsTriangulated] [F.Additive] (e : C ⥤ D) [e.CommShift ℤ] [e.IsTriangulated] [e.Additive]
  {O : C}

/-- **Closed points suffice.** -/
theorem homBijectiveFrom_of_maximalIdeals [IsNoetherianRing (zeroHomology R.1)]
    (hR : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule R)⟦n⟧ ⟶ freeModule R, f = 0)
    (h₁ : ∀ i : ℤ, Module.Finite (zeroHomology R.1)
      ((homFunctor (zeroHomology R.1) F O).obj ((freeModule R)⟦i⟧)))
    (h₂ : ∀ i : ℤ, Module.Finite (zeroHomology R.1)
      ((homFunctor (zeroHomology R.1) (F ⋙ e) (e.obj O)).obj ((freeModule R)⟦i⟧)))
    (h : ∀ m : Ideal (zeroHomology R.1), m.IsMaximal → ∀ V : ModuleCat.{u} (zeroHomology R.1),
      (∀ a ∈ m, ∀ v : V, a • v = 0) → e.homBijectiveFrom O (F.obj ((heart R).obj V))) :
    e.homBijectiveFrom O (F.obj (freeModule R)) := by
  have hF (X) (i : ℤ) : Function.Bijective ((mapHom (zeroHomology R.1) F O e).app (X⟦i⟧)) ↔
      Function.Bijective (e.map : (O ⟶ (F.obj X)⟦i⟧) → _) :=
    ⟨e.map_bijective_of_iso (Iso.refl O) ((F.commShiftIso i).app X),
      e.map_bijective_of_iso (Iso.refl O) ((F.commShiftIso i).symm.app X)⟩
  exact fun i => (hF _ i).1 (bijective_freeModule_of_maximalIdeals (mapHom _ F O e)
    ((e.homBijectiveFrom O).inverseImage F) (fun X hX i => (hF X i).2 (hX i)) hR h₁ h₂ h i)

end SatakeTheory.MainEquivalence
