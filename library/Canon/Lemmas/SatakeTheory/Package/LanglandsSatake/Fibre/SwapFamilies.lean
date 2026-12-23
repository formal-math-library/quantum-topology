import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductFactorFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapSlices
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapWindowFull

/-!
# The exchange of the families of two pairs on the line

On the lattices of a level times the line the translation by the coordinate fixes the slice at the
origin read on graphs and exchanges those at `c` and `-c`.  So two families with fibres there have
sources of the classes of the slices with which every map of the fibres at `c` and `-c` gives one of
the fibres at the origin that exchanges the classes, once maps of their cuts at `c` lift.

## Main results

* `LanglandsSatake.exists_exchange_of_slices`: the exchange with its sources.
* `LanglandsSatake.bijective_gysinClass_lineSlice`: the Gysin maps at a point of the line.
* `LanglandsSatake.bijective_gysinClass_originSlice`: those at the origin read on graphs.
* `LanglandsSatake.exists_exchange_on_line`: the exchange on the line.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  LanglandsStatement Abelian

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

/-- A class with bijective Gysin maps in degree zero gives bijections on maps. -/
theorem bijective_comp_mk₀_of_gysinClass {A B : Type*} [Category A] [Abelian A] [HasExt.{u} A]
    [Category B] [Abelian B] [HasExt.{u} B] {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {O : B} {O₀ M : A} {d : ℕ} {g : Ext O (F.obj O₀) d}
    (h : Function.Bijective (gysinClass F g (N := M) (m := 0) (n := d) (add_zero d))) :
    Function.Bijective fun f : O₀ ⟶ M => g.comp (Ext.mk₀ (F.map f)) (add_zero d) := by
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    (h.comp (Ext.mk₀_bijective O₀ M))
  simp [gysinClass, Ext.mapExactFunctor_mk₀]

/-- Bijective Gysin maps are injective in every name of the degree. -/
theorem injective_comp_mapExactFunctor_of_gysinClass {A B : Type*} [Category A] [Abelian A]
    [HasExt.{u} A] [Category B] [Abelian B] [HasExt.{u} B] {F : A ⥤ B} [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {O : B} {O₀ M : A} {d m : ℕ}
    {g : Ext O (F.obj O₀) d}
    (h : Function.Bijective (gysinClass F g (N := M) (m := m) (rfl : d + m = d + m))) {n : ℕ}
    (hn : d + m = n) :
    Function.Injective fun z : Ext O₀ M m => g.comp (z.mapExactFunctor F) hn := by
  subst hn
  exact h.1

section Formal

variable {k : Type u} [Field k] [CharZero k]
  {Y₀ Y₁ Z : Over (Spec (CommRingCat.of k))} [Smooth Y₀.hom] [Smooth Y₁.hom] [Smooth Z.hom]
  (τ : Z ⟶ Z) [IsIso τ.left] (t₀ : Y₀ ⟶ Y₀) [IsIso t₀.left] (t₁ : Y₁ ⟶ Y₁) [IsIso t₁.left]
  [(modulePullback τ).Additive] [PreservesFiniteLimits (modulePullback τ)]
  [PreservesFiniteColimits (modulePullback τ)]
  [(modulePullback t₀).Additive] [PreservesFiniteLimits (modulePullback t₀)]
  [PreservesFiniteColimits (modulePullback t₀)]
  [(modulePullback t₁).Additive] [PreservesFiniteLimits (modulePullback t₁)]
  [PreservesFiniteColimits (modulePullback t₁)]
  (s₀ s₁ s₁' : Γ(Z.left, ⊤)) (hs₀ : τ.left.appTop s₀ = -s₀) (hs₁ : τ.left.appTop s₁' = -s₁)
  (p₀ : Z ⟶ Y₀) (p₁ : Z ⟶ Y₁)
  [(sliceImage p₀ s₀).Additive] [PreservesFiniteLimits (sliceImage p₀ s₀)]
  [PreservesFiniteColimits (sliceImage p₀ s₀)]
  [(sliceImage p₁ s₁).Additive] [PreservesFiniteLimits (sliceImage p₁ s₁)]
  [PreservesFiniteColimits (sliceImage p₁ s₁)]
  [(sliceImage p₁ s₁').Additive] [PreservesFiniteLimits (sliceImage p₁ s₁')]
  [PreservesFiniteColimits (sliceImage p₁ s₁')]
  {j₀ : SheafOfModules.{u} (differentialOperatorSheaf Y₀) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {j₁ j₁' : SheafOfModules.{u} (differentialOperatorSheaf Y₁) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z)}
  (hj₀ : j₀ = sliceImage p₀ s₀) (hj₁ : j₁ = sliceImage p₁ s₁) (hj₁' : j₁' = sliceImage p₁ s₁')
  [j₀.Additive] [PreservesFiniteLimits j₀] [PreservesFiniteColimits j₀]
  [j₁.Additive] [PreservesFiniteLimits j₁] [PreservesFiniteColimits j₁]
  [j₁'.Additive] [PreservesFiniteLimits j₁'] [PreservesFiniteColimits j₁']
  (hγ₀ : ∃ γ : ∀ M, IsHolonomicDModule M →
      ((modulePullback τ).obj (j₀.obj M) ≅ j₀.obj ((modulePullback t₀).obj M)),
    ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf Y₀)} (hM : IsHolonomicDModule M)
      (hN : IsHolonomicDModule N) (n : ℕ) (y : Ext M N n),
      ((y.mapExactFunctor j₀).mapExactFunctor (modulePullback τ)).comp
          (Ext.mk₀ (γ N hN).hom) (add_zero n) =
        (Ext.mk₀ (γ M hM).hom).comp ((y.mapExactFunctor (modulePullback t₀)).mapExactFunctor j₀)
          (zero_add n))
  (hγ₁ : ∃ γ : ∀ M, IsHolonomicDModule M →
      ((modulePullback τ).obj (j₁'.obj M) ≅ j₁.obj ((modulePullback t₁).obj M)),
    ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf Y₁)} (hM : IsHolonomicDModule M)
      (hN : IsHolonomicDModule N) (n : ℕ) (y : Ext M N n),
      ((y.mapExactFunctor j₁').mapExactFunctor (modulePullback τ)).comp
          (Ext.mk₀ (γ N hN).hom) (add_zero n) =
        (Ext.mk₀ (γ M hM).hom).comp ((y.mapExactFunctor (modulePullback t₁)).mapExactFunctor j₁)
          (zero_add n))
  (hfull : ∀ {M N}, IsHolonomicDModule M → IsHolonomicDModule N →
    Function.Surjective (j₀.map : (M ⟶ N) → _))
  (hO₀ : IsHolonomicDModule (structureModule Y₀)) (hO₁ : IsHolonomicDModule (structureModule Y₁))
  (hg₀ : ∀ M, IsHolonomicDModule M → ∀ m, Function.Bijective
    (gysinClass (sliceImage p₀ s₀) (sliceClass p₀ s₀) (N := M) (m := m) rfl))
  (hg₁ : ∀ M, IsHolonomicDModule M → ∀ m, Function.Bijective
    (gysinClass (sliceImage p₁ s₁) (sliceClass p₁ s₁) (N := M) (m := m) rfl))
  (hg₁' : ∀ M, IsHolonomicDModule M → ∀ m, Function.Bijective
    (gysinClass (sliceImage p₁ s₁') (sliceClass p₁ s₁') (N := M) (m := m) rfl))

include hj₀ hj₁ hj₁' hs₀ hs₁ hγ₀ hγ₁ hfull hO₀ hO₁ hg₀ hg₁ hg₁' in
/-- **The exchange with its sources**: the sources at the exchanged slices depend on the slices
only. -/
theorem exists_exchange_of_slices :
    ∃ (v₀ : structureModule Y₀ ≅ (modulePullback t₀).obj (structureModule Y₀))
      (v₁ : structureModule Y₁ ≅ (modulePullback t₁).obj (structureModule Y₁)),
    ∀ {L L' : SheafOfModules.{u} (differentialOperatorSheaf Z)}
      {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y₀)}
      {X₁ X₁' : SheafOfModules.{u} (differentialOperatorSheaf Y₁)},
      IsHolonomicDModule N → IsHolonomicDModule N' → IsHolonomicDModule X₁' →
      ∀ (a : (cutTarget s₀).obj L ≅ (sliceImage p₀ s₀).obj N)
        (a' : (cutTarget s₀).obj L' ≅ (sliceImage p₀ s₀).obj N')
        (b : (cutTarget s₁).obj L ≅ (sliceImage p₁ s₁).obj X₁)
        (b' : (cutTarget s₁').obj L' ≅ (sliceImage p₁ s₁').obj X₁'),
      Function.Surjective ((cutTarget s₁).map : (L ⟶ (modulePullback τ).obj L') → _) →
      ∀ w : X₁ ⟶ (modulePullback t₁).obj X₁', ∃ φ₀ : N ⟶ (modulePullback t₀).obj N',
        ∀ (n : ℕ) (x : Ext (structureModule Z) L n), ∃ x' : Ext (structureModule Z) L' n,
        (∀ (y : Ext (structureModule Y₀) N n) (y' : Ext (structureModule Y₀) N' n),
          x.comp ((cut s₀ L).comp (Ext.mk₀ a.hom) (add_zero 1)) rfl =
              (sliceClass p₀ s₀).comp (y.mapExactFunctor (sliceImage p₀ s₀)) (add_comm 1 n) →
            x'.comp ((cut s₀ L').comp (Ext.mk₀ a'.hom) (add_zero 1)) rfl =
                (sliceClass p₀ s₀).comp (y'.mapExactFunctor (sliceImage p₀ s₀)) (add_comm 1 n) →
              y.comp (Ext.mk₀ φ₀) (add_zero n) =
                (Ext.mk₀ v₀.hom).comp (y'.mapExactFunctor (modulePullback t₀)) (zero_add n)) ∧
        ∀ (y : Ext (structureModule Y₁) X₁ n) (y' : Ext (structureModule Y₁) X₁' n),
          x.comp ((cut s₁ L).comp (Ext.mk₀ b.hom) (add_zero 1)) rfl =
              (sliceClass p₁ s₁).comp (y.mapExactFunctor (sliceImage p₁ s₁)) (add_comm 1 n) →
            x'.comp ((cut s₁' L').comp (Ext.mk₀ b'.hom) (add_zero 1)) rfl =
                (sliceClass p₁ s₁').comp (y'.mapExactFunctor (sliceImage p₁ s₁')) (add_comm 1 n) →
              y.comp (Ext.mk₀ w) (add_zero n) =
                (Ext.mk₀ v₁.hom).comp (y'.mapExactFunctor (modulePullback t₁)) (zero_add n) :=
                    zeta% clean% by
  subst hj₀ hj₁ hj₁'
  obtain ⟨γ₀, hγ₀⟩ := hγ₀
  obtain ⟨γ₁, hγ₁⟩ := hγ₁
  obtain ⟨v₀, hv₀⟩ := exists_slice_source (sliceImage p₀ s₀) (sliceImage p₀ s₀) τ t₀
    γ₀ hγ₀ (sliceClass p₀ s₀) (sliceClass p₀ s₀)
    (fun M hM => bijective_comp_mk₀_of_gysinClass (hg₀ M hM 0))
    (fun M hM => bijective_comp_mk₀_of_gysinClass (hg₀ M hM 0)) hO₀
    (isHolonomicDModule_transferPullback t₀ hO₀)
  obtain ⟨v₁, hv₁⟩ := exists_slice_source (sliceImage p₁ s₁) (sliceImage p₁ s₁') τ t₁
    γ₁ hγ₁ (sliceClass p₁ s₁) (sliceClass p₁ s₁')
    (fun M hM => bijective_comp_mk₀_of_gysinClass (hg₁ M hM 0))
    (fun M hM => bijective_comp_mk₀_of_gysinClass (hg₁' M hM 0)) hO₁
    (isHolonomicDModule_transferPullback t₁ hO₁)
  refine ⟨v₀, v₁, fun {L L' N N' X₁ X₁'} hN hN' hX₁' a a' b b' hlift w => ?_⟩
  exact exists_exchange_at_slices τ t₀ t₁ s₀ s₀ s₁ s₁' hs₀ hs₁
    (sliceImage p₀ s₀) (sliceImage p₀ s₀) (sliceImage p₁ s₁) (sliceImage p₁ s₁') γ₀ hγ₀ γ₁ hγ₁
    hN' hX₁' hO₀ hO₁ a a'.hom (hfull hN (isHolonomicDModule_transferPullback t₀ hN')) b b' hlift
    (sliceClass p₀ s₀) (sliceClass p₀ s₀) (fun n => injective_comp_mapExactFunctor_of_gysinClass
      (hg₀ _ (isHolonomicDModule_transferPullback t₀ hN') n) _) v₀ hv₀
    (sliceClass p₁ s₁) (sliceClass p₁ s₁') (fun n => injective_comp_mapExactFunctor_of_gysinClass
      (hg₁ _ (isHolonomicDModule_transferPullback t₁ hX₁') n) _) v₁ hv₁ w

end Formal

section Line

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]]
  {Y : Over (Spec (CommRingCat.of k))} (V : SmoothVariety k) (hV : V.obj = Y) [Smooth Y.hom]
  [Smooth (Y ⨯ baseOver k k[X]).hom] (c : k)
  [(sliceImage (prod.fst : Y ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction Y (X - C c : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage (prod.fst : Y ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction Y (X - C c : k[X])))]
  [PreservesFiniteColimits (sliceImage (prod.fst : Y ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction Y (X - C c : k[X])))]

include hV in
/-- **The Gysin maps at a point of the line** are bijective on holonomic modules. -/
theorem bijective_gysinClass_lineSlice {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : IsHolonomicDModule M) (m : ℕ) : Function.Bijective (gysinClass
      (sliceImage (prod.fst : Y ⨯ baseOver k k[X] ⟶ _) (parameterFunction Y (X - C c : k[X])))
      (sliceClass (prod.fst : Y ⨯ baseOver k k[X] ⟶ _) (parameterFunction Y (X - C c : k[X])))
      (N := M) (m := m) rfl) := by
  subst hV
  obtain ⟨q, H⟩ := exists_isPullback_polynomialLine (k := k) V
  exact bijective_gysinClass_point_of_cut (T := V.obj ⨯ baseOver k k[X]) rfl (p' := prod.fst)
    HEq.rfl H (parameterFunction V.obj (X - C c : k[X])) hM
    (fun m => bijective_comp_cut_modulePullback_fst V c hM m) m

end Line

section Origin

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (W : SmoothVariety k)
  {V : SmoothVariety k} (r : W ⟶ V) [IsIso r] {Y Y₀ : Over (Spec (CommRingCat.of k))}
  (hW : W.obj = Y) (hV : V.obj = Y₀) {q : Y ⟶ Y₀} (hq : r.hom ≍ q) [Smooth Y.hom] [Smooth Y₀.hom]
  [Smooth (Y ⨯ baseOver k k[X]).hom]
  [(sliceImage ((prod.fst : Y ⨯ baseOver k k[X] ⟶ _) ≫ q)
    (parameterFunction Y (X : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage ((prod.fst : Y ⨯ baseOver k k[X] ⟶ _) ≫ q)
    (parameterFunction Y (X : k[X])))]
  [PreservesFiniteColimits (sliceImage ((prod.fst : Y ⨯ baseOver k k[X] ⟶ _) ≫ q)
    (parameterFunction Y (X : k[X])))]

include hW hV hq in
/-- The Gysin maps at the origin read along an isomorphism, with the spaces spelt as equal ones. -/
theorem bijective_gysinClass_fst_comp_of_eq
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y₀)} (hM : IsHolonomicDModule M) (m : ℕ) :
    Function.Bijective (gysinClass
      (sliceImage ((prod.fst : Y ⨯ baseOver k k[X] ⟶ _) ≫ q) (parameterFunction Y (X : k[X])))
      (sliceClass ((prod.fst : Y ⨯ baseOver k k[X] ⟶ _) ≫ q) (parameterFunction Y (X : k[X])))
      (N := M) (m := m) rfl) := by
  subst hW hV
  cases hq
  exact bijective_gysinClass_fst_comp W r hM m

end Origin

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (b : ℕ)
  [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]]
  [Smooth (ρ.latticeAmbient b k).hom] [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom]
  [Smooth (graphAmbient ρ 0 b).hom]
  [(sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [PreservesFiniteColimits (sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]

omit [Algebra.Smooth k k[X]] in
/-- **The Gysin maps at the origin read on graphs** are bijective on holonomic modules. -/
theorem bijective_gysinClass_originSlice
    {M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (hM : IsHolonomicDModule M) (m : ℕ) : Function.Bijective (gysinClass
      (sliceImage (prod.fst ≫ inverseLattice ρ b)
          (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))
      (sliceClass (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) (N := M) (m := m) rfl) := by
  have := isIso_inverseLattice ρ b
  exact bijective_gysinClass_fst_comp_of_eq (ambientVariety ρ b)
    (ObjectProperty.homMk (inverseLattice ρ b) : ambientVariety ρ b ⟶ graphVariety ρ 0 b)
    (Y := ρ.latticeAmbient b k) (Y₀ := graphAmbient ρ 0 b) rfl rfl (q := inverseLattice ρ b)
    HEq.rfl hM m

section Translation

omit [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]] [Smooth (ρ.latticeAmbient b k).hom]
  [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom] [Smooth (graphAmbient ρ 0 b).hom]
  [(sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [PreservesFiniteColimits (sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))] in
/-- The translation changes the sign of the functions vanishing at opposite points. -/
theorem appTop_lineProductTranslation (c : k) :
    (lineProductTranslation ρ b).left.appTop
        (parameterFunction (ρ.latticeAmbient b k) (X - C (-c) : k[X])) =
      -parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X]) := by
  rw [appTop_parameterFunction (lineInvolution k) _ (productTranslation_snd ρ b _ _)]
  rw [show lineInvolution k (X - C (-c) : k[X]) = -(X - C c) by simp [lineInvolution]; ring]
  simp only [parameterFunction, map_neg]

end Translation

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) (c : k)
  [(lineSliceImage ρ b 0).Additive] [PreservesFiniteLimits (lineSliceImage ρ b 0)]
  [PreservesFiniteColimits (lineSliceImage ρ b 0)]
  [(sliceImage prod.fst
      (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage prod.fst
      (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X])))]
  [PreservesFiniteColimits (sliceImage prod.fst
      (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X])))]
  [(sliceImage prod.fst
      (parameterFunction (ρ.latticeAmbient b k) (X - C (-c) : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage prod.fst
      (parameterFunction (ρ.latticeAmbient b k) (X - C (-c) : k[X])))]
  [PreservesFiniteColimits (sliceImage prod.fst
      (parameterFunction (ρ.latticeAmbient b k) (X - C (-c) : k[X])))]
  [IsIso (lineProductTranslation ρ b).left] [IsIso (latticeTranslation ρ b c).left]
  [(modulePullback (lineProductTranslation ρ b)).Additive]
  [PreservesFiniteLimits (modulePullback (lineProductTranslation ρ b))]
  [PreservesFiniteColimits (modulePullback (lineProductTranslation ρ b))]
  [(modulePullback (latticeTranslation ρ b c)).Additive]
  [PreservesFiniteLimits (modulePullback (latticeTranslation ρ b c))]
  [PreservesFiniteColimits (modulePullback (latticeTranslation ρ b c))]
  [(modulePullback (𝟙 (ρ.latticeAmbient b k))).Additive]
  [PreservesFiniteLimits (modulePullback (𝟙 (ρ.latticeAmbient b k)))]
  [PreservesFiniteColimits (modulePullback (𝟙 (ρ.latticeAmbient b k)))]
  [(modulePullback (𝟙 (graphAmbient ρ 0 b))).Additive]
  [PreservesFiniteLimits (modulePullback (𝟙 (graphAmbient ρ 0 b)))]
  [PreservesFiniteColimits (modulePullback (𝟙 (graphAmbient ρ 0 b)))]

include I in
/-- **The exchange on the line**: two families with fibres at the origin, read on graphs, and at `c`
and `-c`, between which maps of cuts at `c` lift. -/
theorem exists_exchange_on_line :
    ∃ (v₀ : structureModule (graphAmbient ρ 0 b) ≅
        (modulePullback (𝟙 (graphAmbient ρ 0 b))).obj (structureModule (graphAmbient ρ 0 b)))
      (v₁ : structureModule (ρ.latticeAmbient b k) ≅
        (modulePullback (latticeTranslation ρ b c)).obj (structureModule (ρ.latticeAmbient b k))),
    ∀ {L L' : SheafOfModules.{u}
        (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))}
      {N N' : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
      {X₁ X₁' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))},
      IsHolonomicDModule N → IsHolonomicDModule N' → IsHolonomicDModule X₁' →
      ∀ (a : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj L ≅
          (sliceImage (prod.fst ≫ inverseLattice ρ b)
              (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj N)
        (a' : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj L' ≅
          (sliceImage (prod.fst ≫ inverseLattice ρ b)
              (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj N')
        (θ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X]))).obj L ≅
          (sliceImage prod.fst
              (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X]))).obj X₁)
        (θ' : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C (-c) : k[X]))).obj L' ≅
          (sliceImage prod.fst
              (parameterFunction (ρ.latticeAmbient b k) (X - C (-c) : k[X]))).obj X₁'),
      Function.Surjective
        ((cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X]))).map :
          (L ⟶ (modulePullback (lineProductTranslation ρ b)).obj L') → _) →
      ∀ w : X₁ ⟶ (modulePullback (latticeTranslation ρ b c)).obj X₁',
        ∃ φ₀ : N ⟶ (modulePullback (𝟙 (graphAmbient ρ 0 b))).obj N',
        ∀ (n : ℕ) (x : Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n),
        ∃ x' : Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L' n,
        (∀ (y : Ext (structureModule (graphAmbient ρ 0 b)) N n)
            (y' : Ext (structureModule (graphAmbient ρ 0 b)) N' n),
          x.comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L).comp
              (Ext.mk₀ a.hom) (add_zero 1)) rfl =
              (sliceClass (prod.fst ≫ inverseLattice ρ b)
                (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).comp
                  (y.mapExactFunctor (sliceImage (prod.fst ≫ inverseLattice ρ b)
                      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))) (add_comm 1 n) →
            x'.comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L').comp
                (Ext.mk₀ a'.hom) (add_zero 1)) rfl =
                (sliceClass (prod.fst ≫ inverseLattice ρ b)
                  (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).comp
                    (y'.mapExactFunctor (sliceImage (prod.fst ≫ inverseLattice ρ b)
                        (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))))
                      (add_comm 1 n) →
              y.comp (Ext.mk₀ φ₀) (add_zero n) = (Ext.mk₀ v₀.hom).comp
                (y'.mapExactFunctor (modulePullback (𝟙 (graphAmbient ρ 0 b)))) (zero_add n)) ∧
        ∀ (y : Ext (structureModule (ρ.latticeAmbient b k)) X₁ n)
            (y' : Ext (structureModule (ρ.latticeAmbient b k)) X₁' n),
          x.comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X])) L).comp
              (Ext.mk₀ θ.hom) (add_zero 1)) rfl =
              (sliceClass prod.fst
                (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X]))).comp
                  (y.mapExactFunctor (sliceImage prod.fst
                      (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X])))) (add_comm 1 n) →
            x'.comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X - C (-c) : k[X])) L').comp
                (Ext.mk₀ θ'.hom) (add_zero 1)) rfl =
                (sliceClass prod.fst
                  (parameterFunction (ρ.latticeAmbient b k) (X - C (-c) : k[X]))).comp
                    (y'.mapExactFunctor (sliceImage prod.fst
                        (parameterFunction (ρ.latticeAmbient b k) (X - C (-c) : k[X]))))
                    (add_comm 1 n) →
              y.comp (Ext.mk₀ w) (add_zero n) = (Ext.mk₀ v₁.hom).comp
                (y'.mapExactFunctor (modulePullback (latticeTranslation ρ b c)))
                  (zero_add n) := by
  have : IsIso (inverseLattice ρ b).left := by
    have := isIso_graphLattice_zero ρ b
    exact inferInstanceAs (IsIso ((Over.forget _).map (inv (graphLattice ρ 0 b))))
  have : QuasiCompact (ρ.latticeAmbient b k).hom := (ambientVariety ρ b).property.2.2
  have : IsSeparated (ρ.latticeAmbient b k).hom := (ambientVariety ρ b).property.2.1
  have : QuasiCompact (graphAmbient ρ 0 b).hom := (graphVariety ρ 0 b).property.2.2
  have : IsSeparated (graphAmbient ρ 0 b).hom := (graphVariety ρ 0 b).property.2.1
  have hs₀ := appTop_lineProductTranslation ρ b 0
  have e₀ : (X - C (-0) : k[X]) = X := by simp
  have e₀' : (X - C 0 : k[X]) = X := by simp
  rw [e₀, e₀'] at hs₀
  have : IsIso (𝟙 (graphAmbient ρ 0 b) : _ ⟶ _).left :=
    inferInstanceAs (IsIso (𝟙 (graphAmbient ρ 0 b).left))
  have : (originSliceImage ρ b (inverseLattice ρ b)).Additive := ‹_›
  have : PreservesFiniteLimits (originSliceImage ρ b (inverseLattice ρ b)) := ‹_›
  have : PreservesFiniteColimits (originSliceImage ρ b (inverseLattice ρ b)) := ‹_›
  exact exists_exchange_of_slices (lineProductTranslation ρ b) (𝟙 (graphAmbient ρ 0 b))
    (latticeTranslation ρ b c) _ _ _ hs₀ (appTop_lineProductTranslation ρ b c)
    (prod.fst ≫ inverseLattice ρ b) prod.fst
    (j₀ := originSliceImage ρ b (inverseLattice ρ b)) (j₁ := lineSliceImage ρ b c)
    (j₁' := lineSliceImage ρ b (-c)) rfl rfl rfl
    (exists_window_slice_exchange ρ b I (inverseLattice ρ b))
    (exists_translation_slice_exchange ρ b I c)
    (fun hM hN => surjective_map_originSliceImage ρ b I (inverseLattice ρ b) hM hN)
    isHolonomicDModule_structureModule isHolonomicDModule_structureModule
    (fun _ hM m => bijective_gysinClass_originSlice ρ b hM m)
    (fun _ hM m => bijective_gysinClass_lineSlice (Y := ρ.latticeAmbient b k) (ambientVariety ρ b)
      rfl c hM m)
    (fun _ hM m => bijective_gysinClass_lineSlice (Y := ρ.latticeAmbient b k) (ambientVariety ρ b)
      rfl (-c) hM m)

end SatakePackage.LanglandsSatake

end
