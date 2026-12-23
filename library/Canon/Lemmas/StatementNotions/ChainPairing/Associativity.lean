/-
Associativity of pairings of chain complexes, read on homogeneous elements.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Pairing

/-!
# Associativity of pairings

Four chain maps out of tensor products are associative, as for the composition of a category or
the action of an algebra on a module, exactly when they are on homogeneous elements.

## Main results

* `StatementNotions.ChainPairing.assoc_iff`: associativity, on elements.
* `StatementNotions.ChainPairing.unit_left_iff`, `StatementNotions.ChainPairing.unit_right_iff`: unit laws, on elements.
-/

open CategoryTheory Limits MonoidalCategory
open ChainFactorization FieldTheoryResults.BlobAction
open scoped TensorProduct

universe u

noncomputable section

namespace StatementNotions.ChainPairing

variable {R : Type u} [CommRing R] {X Y Z U V W : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The inclusion of a triple summand, paired on the left. -/
theorem ι_whiskerRight (f : X ⊗ Y ⟶ U) {p q r n : ℕ} (h : p + q + r = n) :
    HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
        (curriedTensor (ModuleCat R)) X Y Z (.down ℕ) (.down ℕ) p q r n h ≫ (f ▷ Z).f n =
      ((HomologicalComplex.ιTensorObj X Y p q (p + q) rfl ≫ f.f (p + q)) ▷ Z.X r) ≫
        HomologicalComplex.ιTensorObj U Z (p + q) r n h := by
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p q r (p + q) n rfl h,
    Category.assoc, MonoidalCategory.comp_whiskerRight, Category.assoc]
  congr 1
  refine (HomologicalComplex.ι_mapBifunctorMap f (𝟙 Z) (curriedTensor _) (.down ℕ)
    (p + q) r n h).trans ?_
  simp

/-- The inclusion of a triple summand, reassociated and paired on the right. -/
theorem ι_associator_whiskerLeft (g : Y ⊗ Z ⟶ V) {p q r n : ℕ}
    (h : (ComplexShape.down ℕ).r (.down ℕ) (.down ℕ) (.down ℕ) (.down ℕ) (p, q, r) = n)
    (h' : p + (q + r) = n) :
    HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
        (curriedTensor (ModuleCat R)) X Y Z (.down ℕ) (.down ℕ) p q r n h ≫
          (α_ X Y Z).hom.f n ≫ (X ◁ g).f n =
      (α_ (X.X p) (Y.X q) (Z.X r)).hom ≫
        (X.X p ◁ (HomologicalComplex.ιTensorObj Y Z q r (q + r) rfl ≫ g.f (q + r))) ≫
          HomologicalComplex.ιTensorObj X V p (q + r) n h' := by
  rw [associator_hom_f, HomologicalComplex.ι_mapBifunctorAssociatorX_hom_assoc]
  congr 1
  rw [HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ (ComplexShape.down ℕ) _ _ p q r (q + r) n
    rfl h', MonoidalCategory.whiskerLeft_comp]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  congr 1
  refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 X) g (curriedTensor _) (.down ℕ)
    p (q + r) n h').trans ?_
  simp

/-- Four pairings are associative exactly when they are on homogeneous elements. -/
theorem assoc_iff (f : X ⊗ Y ⟶ U) (f' : U ⊗ Z ⟶ W) (g : Y ⊗ Z ⟶ V) (g' : X ⊗ V ⟶ W) :
    f ▷ Z ≫ f' = (α_ X Y Z).hom ≫ X ◁ g ≫ g' ↔
      ∀ {p q r n : ℕ} (h : p + q + r = n) (h' : p + (q + r) = n) (x : X.X p) (y : Y.X q)
        (z : Z.X r),
        pairing f' h (pairing f (rfl : p + q = p + q) x y) z =
          pairing g' h' x (pairing g (rfl : q + r = q + r) y z) := by
  constructor
  · intro e p q r n h h' x y z
    have e' := congrArg (fun φ => HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (ModuleCat R))
      (curriedTensor (ModuleCat R)) X Y Z (.down ℕ) (.down ℕ) p q r n h ≫
        HomologicalComplex.Hom.f φ n) e
    simp only [HomologicalComplex.comp_f] at e'
    rw [← Category.assoc, ι_whiskerRight f h, ← Category.assoc ((α_ X Y Z).hom.f n),
      ← Category.assoc _ ((α_ X Y Z).hom.f n ≫ (X ◁ g).f n), ι_associator_whiskerLeft g h h'] at e'
    exact congr(ModuleCat.Hom.hom $e' ((x ⊗ₜ y) ⊗ₜ z))
  · intro H
    ext n : 1
    apply HomologicalComplex.mapBifunctor₁₂.hom_ext
    intro p q r h
    have hqr : p + (q + r) = n := (add_assoc p q r).symm.trans h
    simp only [HomologicalComplex.comp_f]
    conv_rhs => rw [← Category.assoc ((α_ X Y Z).hom.f n), ← Category.assoc]
    rw [← Category.assoc, ι_whiskerRight f h, ι_associator_whiskerLeft g h hqr]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply TensorProduct.ext
    ext x y z
    exact H h hqr x y z

/-- Pairing with a fixed element of degree zero on the left, on elements. -/
theorem unit_left_iff (e : X.X 0) (f : X ⊗ Y ⟶ Z) (g : Y ⟶ Z) :
    unitHom e ▷ Y ≫ f = (λ_ Y).hom ≫ g ↔
      ∀ {n : ℕ} (y : Y.X n), pairing f (zero_add n) e y = (g.f n).hom y := by
  have key : ∀ {n : ℕ} (y : Y.X n),
      (((λ_ Y).inv ≫ unitHom e ▷ Y ≫ f).f n).hom y = pairing f (zero_add n) e y := fun {n} y => by
    have h0 : (λ_ Y).inv.f n = (HomologicalComplex.leftUnitor' Y).inv n := rfl
    have h1 : HomologicalComplex.ιTensorObj
        (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (.down ℕ))
        Y 0 n n (zero_add n) ≫ (unitHom e ▷ Y).f n =
        ((unitHom e).f 0 ▷ Y.X n) ≫ HomologicalComplex.ιTensorObj X Y 0 n n (zero_add n) := by
      refine (HomologicalComplex.ι_mapBifunctorMap (unitHom e) (𝟙 Y) (curriedTensor _) (.down ℕ)
        0 n n (zero_add n)).trans ?_
      simp
    rw [HomologicalComplex.comp_f, h0, HomologicalComplex.leftUnitor'_inv,
      HomologicalComplex.comp_f]
    simp only [Category.assoc]
    rw [reassoc_of% h1, ← comp_whiskerRight_assoc]
    simp [pairing, unitHom]
    erw [LinearMap.toSpanSingleton_apply_one]
  rw [← Iso.inv_comp_eq]
  refine ⟨fun h n y => ?_, fun h => ?_⟩
  · rw [← key, h]
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    rw [key, h]

/-- Pairing with a fixed element of degree zero on the right, on elements. -/
theorem unit_right_iff (e : Y.X 0) (f : X ⊗ Y ⟶ Z) (g : X ⟶ Z) :
    X ◁ unitHom e ≫ f = (ρ_ X).hom ≫ g ↔
      ∀ {n : ℕ} (x : X.X n), pairing f (add_zero n) x e = (g.f n).hom x := by
  have key : ∀ {n : ℕ} (x : X.X n),
      (((ρ_ X).inv ≫ X ◁ unitHom e ≫ f).f n).hom x = pairing f (add_zero n) x e := fun {n} x => by
    have h0 : (ρ_ X).inv.f n = (HomologicalComplex.rightUnitor' X).inv n := rfl
    have h1 : HomologicalComplex.ιTensorObj X
        (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (.down ℕ))
        n 0 n (add_zero n) ≫ (X ◁ unitHom e).f n =
        (X.X n ◁ (unitHom e).f 0) ≫ HomologicalComplex.ιTensorObj X Y n 0 n (add_zero n) := by
      refine (HomologicalComplex.ι_mapBifunctorMap (𝟙 X) (unitHom e) (curriedTensor _) (.down ℕ)
        n 0 n (add_zero n)).trans ?_
      simp
    rw [HomologicalComplex.comp_f, h0, HomologicalComplex.rightUnitor'_inv,
      HomologicalComplex.comp_f]
    simp only [Category.assoc]
    rw [reassoc_of% h1, ← whiskerLeft_comp_assoc]
    simp [pairing, unitHom]
    erw [LinearMap.toSpanSingleton_apply_one]
  rw [← Iso.inv_comp_eq]
  refine ⟨fun h n x => ?_, fun h => ?_⟩
  · rw [← key, h]
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rw [key, h]

/-- The chain map of an element of degree zero, followed by a chain map. -/
theorem unitHom_comp (e : X.X 0) (f : X ⟶ Y) : unitHom e ≫ f = unitHom ((f.f 0).hom e) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  simp only [unitHom, HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f,
    Category.assoc]
  congr 1
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp

end StatementNotions.ChainPairing

end
