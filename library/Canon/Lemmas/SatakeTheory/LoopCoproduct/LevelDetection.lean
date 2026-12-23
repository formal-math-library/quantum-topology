/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BottomClasses
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyPart
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LevelExtensions
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairDetection
import Canon.Lemmas.SatakeTheory.ModuleNotions.JetEquivariance
import Canon.Lemmas.SatakeTheory.PairData.JetChart

/-!
# A level of the affine Grassmannian detected by the Satake category

For each level `N` there are finitely many objects of the Satake category that detect it: in the
products of lattices with jets and lattices, a class on a higher level that annihilates the external
products of their classes restricts to zero on the level `N`.

## Main definitions

* `SatakeTheory.DetectsLevel`

## Main results

* `SatakeTheory.exists_detectsLevel`
-/

universe w₁ w₂ w₃ t d v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  TopologicalSpace DerivedCategory

noncomputable section

namespace SatakeTheory

section Abstract

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  [HasDerivedCategory.{d} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] {O₁ M : C₁} {O₂ N N' : C₂} {O : D}
  (φ : O ⟶ (B.obj O₁).obj O₂)

omit [HasDerivedCategory.{d} D] in
/-- The external product with a class after a map. -/
theorem comp_pairing_comp_mk₀ {p q n : ℕ} (h : p + q = n) (x : Ext.{w₁} O₁ M p)
    (y : Ext.{w₂} O₂ N q) (e : N ⟶ N') :
    (Ext.mk₀ φ).comp (ExtExternal.pairing (k := k) B h x (y.comp (Ext.mk₀ e) (add_zero q)))
        (zero_add n) =
      ((Ext.mk₀ φ).comp (ExtExternal.pairing (k := k) B h x y) (zero_add n)).comp
        (Ext.mk₀ ((B.obj M).map e)) (add_zero n) := by
  rw [ExtExternal.pairing_apply, ExtExternal.pairing_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega),
    Ext.comp_assoc _ _ _ h (add_zero q) (by omega)]

/-- A class that annihilates the external products with the classes of an object annihilates those
with the classes of an isomorphic one. -/
theorem isClassCup_pairing_of_iso {K : DerivedCategory D} {t : (singleFunctor D 0).obj O ⟶ K}
    {a : ℤ} {w : ShiftedHom ((singleFunctor D 0).obj O) K a} {p : ℕ} {x : Ext.{w₁} O₁ M p}
    (e : N ≅ N') (h : ∀ (q : ℕ) (y : Ext.{w₂} O₂ N' q), IsClassCup t w
      ((Ext.mk₀ φ).comp (ExtExternal.pairing (k := k) B rfl x y) (zero_add _)).hom 0 rfl) (q : ℕ)
    (y : Ext.{w₂} O₂ N q) : IsClassCup t w
      ((Ext.mk₀ φ).comp (ExtExternal.pairing (k := k) B rfl x y) (zero_add _)).hom 0 rfl := by
  have h₁ := (h q (y.comp (Ext.mk₀ e.hom) (add_zero q))).comp_mk₀_zero ((B.obj M).map e.inv)
  rwa [← comp_pairing_comp_mk₀, Ext.comp_assoc _ _ _ (add_zero q) (add_zero 0) (by omega),
    Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id] at h₁

end Abstract

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt smooth_prod
  SheafOfModules.isGrothendieckAbelian preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback HasDerivedCategory.standard
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient
  smooth_graphAmbient JetGroup.smooth_affineJetScheme smooth_fst_left

section Iso

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))}
  {t : (singleFunctor _ 0).obj (structureModule (X ⨯ Y)) ⟶ K} {a : ℤ}
  {w : ShiftedHom ((singleFunctor _ 0).obj (structureModule (X ⨯ Y))) K a}

/-- A class that annihilates the external products with the classes of a module annihilates those
with the classes of an isomorphic one. -/
theorem isClassCup_externalClass_of_iso {p : ℕ} {x : Ext.{u} (structureModule X) M p} (e : N ≅ N')
    (h : ∀ (q : ℕ) (y : Ext.{u} (structureModule Y) N' q),
      IsClassCup t w (externalClass rfl x y).hom 0 rfl) (q : ℕ)
    (y : Ext.{u} (structureModule Y) N q) : IsClassCup t w (externalClass rfl x y).hom 0 rfl :=
  isClassCup_pairing_of_iso (k := k) (externalProduct X Y) structureProductIso.hom e h q y

end Iso

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}

/-- The objects in `T` **detect the level** `N`, in the products of lattices with jets and lattices:
a class on the part of level `N'` that annihilates the external products of the classes of two
objects restricts to zero on the part of level `N`. -/
def DetectsLevel (T : List (ρ.SatakeCategory P)) (N N' M a : ℕ) : Prop :=
  ∀ (K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf
      ((ρ.latticeAmbient M k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a))))
    (t' : (singleFunctor _ 0).obj (structureModule ((ρ.latticeAmbient M k ⨯
      affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a)) ⟶ K')
    (t : (singleFunctor _ 0).obj (structureModule ((ρ.latticeAmbient M k ⨯
      affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a)) ⟶ K) (r : K' ⟶ K) (i : ℤ)
    (w : ShiftedHom _ K' i), IsConstantComplex (splitPart ρ N' M a) t' →
      IsConstantComplex (splitPart ρ N M a) t → t' ≫ r = t →
        (∀ A ∈ T, ∀ B ∈ T, ∀ (p q : ℕ)
          (x : Ext.{u} (structureModule (ρ.latticeAmbient M k)) (StableSystem.obj A.obj M) p)
          (y : Ext.{u} (structureModule (graphAmbient ρ 0 a)) (windowObj ρ P B 0 a) q),
            IsClassCup t' w (externalClass rfl (inverseImageClass (jetFst ρ M a) x) y).hom 0 rfl) →
          w ≫ r⟦i⟧' = 0

/-- Objects through which the extensions with supports in the level `N` factor detect this
level. -/
theorem detectsLevel_of_extensionsFactor {T : List (ρ.SatakeCategory P)} {N N' M a : ℕ}
    (hN : N ≤ N') (h : ∀ m, m = M ∨ m = a →
      (∀ A ∈ T, ρ.IsSatakeModule P m (StableSystem.obj A.obj m) ∧
        ∀ x ∉ closure (ρ.loopClosedPoint m '' {g | ρ.IsBounded N' g}),
          IsZero ((SheafOfModules.stalkAb _ x).obj (StableSystem.obj A.obj m))) ∧
      ExtensionsFactor (fun M => ∃ A ∈ T, StableSystem.obj A.obj m = M)
        (closure (ρ.loopClosedPoint m '' {g | ρ.IsBounded N g}))
        (closure (ρ.loopClosedPoint m '' {g | ρ.IsBounded N' g}))) : DetectsLevel T N N' M a := by
  have hle : ∀ m, levelLocus ρ N m ≤ levelLocus ρ N' m := fun m => closure_mono
    (Set.image_mono fun g hg => hg.mono hN)
  have := isIso_graphLattice_zero ρ a
  have : Smooth (graphLattice ρ 0 a).left := smooth_graphLattice ρ 0 a
  have hJ : QuasiCompact (affineJetScheme k H (2 * a)).hom :=
    inferInstanceAs (QuasiCompact (Spec.map _))
  have hJ' : IsSeparated (affineJetScheme k H (2 * a)).hom :=
    inferInstanceAs (IsSeparated (Spec.map _))
  have hP : ∀ m, m = M ∨ m = a → ∀ B, (∃ A ∈ T, StableSystem.obj A.obj m = B) →
      IsHolonomicDModule B ∧ ∀ x, x ∉ levelLocus ρ N' m → IsZero ((SheafOfModules.stalkAb
        (differentialOperatorSheaf (ρ.latticeAmbient m k)) x).obj B) := by
    rintro m hm _ ⟨A, hA, rfl⟩
    exact ⟨((h m hm).1 A hA).1.1, ((h m hm).1 A hA).2⟩
  have hE : ∀ m, m = M ∨ m = a → ExtensionsFactor (fun M => ∃ A ∈ T, StableSystem.obj A.obj m = M)
    (levelLocus ρ N m : Set _) (levelLocus ρ N' m) := fun m hm => (h m hm).2
  have hB : ∀ B ∈ T, Nonempty ((modulePullback (graphLattice ρ 0 a)).obj
      (StableSystem.obj B.obj a) ≅ windowObj ρ P B 0 a) := fun B hB => ⟨(bottomTheta ρ a).app
    ⟨_, supportedModules_of_isSatakeModule ρ ((h a (.inr rfl)).1 B hB).1⟩⟩
  intro K K' t' t r i w ht' ht hr hw
  refine eq_zero_of_externalClass (k := k) (X₁ := ρ.latticeAmbient M k)
    (X₂ := ρ.latticeAmbient a k) (J := affineJetScheme k H (2 * a)) (G := graphAmbient ρ 0 a)
      (graphLattice ρ 0 a) (hle M) (hle a) (hP M (.inl rfl)) (hP a (.inr rfl)) (hE M (.inl rfl))
        (hE a (.inr rfl)) ht' ht hr ?_
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB', rfl⟩ p q x y
  exact isClassCup_externalClass_of_iso (hB B hB').some (fun q y => hw A hA B hB' p q x y) q
    (inverseImageClass (graphLattice ρ 0 a) y)

/-- **Finitely many objects of the Satake category detect a level** of the affine Grassmannian. -/
theorem exists_detectsLevel [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    (hstep : ∀ θ μ : X →+ ℤ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant μ → ReachesSchubert ρ P μ → ReachesSchubert ρ P (θ + μ)) (N : ℕ) :
    ∃ (T : List (ρ.SatakeCategory P)) (N₀ : ℕ), ∀ N', N₀ ≤ N' → ∃ n₀, ∀ M a, n₀ ≤ M → n₀ ≤ a →
      DetectsLevel T N N' M a := by
  obtain ⟨T, N₀, hT⟩ := exists_extensionsFactor_level hG hstep N
  refine ⟨T, max N N₀, fun N' hN' => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hT N' ((le_max_right _ _).trans hN')
  exact ⟨n₀, fun M a hM ha => detectsLevel_of_extensionsFactor ((le_max_left _ _).trans hN')
    fun m hm => hn₀ m (hm.elim (hM.trans_eq ·.symm) (ha.trans_eq ·.symm))⟩

end SatakeTheory

end
