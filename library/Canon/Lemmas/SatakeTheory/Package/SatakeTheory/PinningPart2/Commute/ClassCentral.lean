import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FunctionsAction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowDeterminant
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.CupCommutation.FlatExtensions
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.CupCommutation.UnitExtensions

/-!
# Chern classes before classes of a module are classes after them

The two extensions of the Chern class of a line bundle stay exact under the tensor product over
the functions with a module `K`, so the class is the value at `O` of natural classes `t K` of
degree two: composition with it before classes `O ⟶ K` is composition with `t K` after them.

## Main results

* `SatakeTheory.exists_class_comp_eq_of_extensions`: the statement for a bifunctor with units.
* `SatakeTheory.exists_chernClass_comp_eq`: for the Chern class.
* `SatakeTheory.exists_gradedComp_pointDeterminantClass_eq`: for the classes of determinant lines.
-/

noncomputable section

universe w v u

open AlgebraicGeometry CategoryTheory Limits CategoryTheory.Abelian DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

section Abstract

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  (T : C ⥤ C ⥤ C) [∀ M, (T.obj M).Additive] [∀ M, (T.flip.obj M).Additive] {o N D E : C}
  (v : 𝟭 C ≅ T.flip.obj o) (l : 𝟭 C ≅ T.obj o)
  {i : N ⟶ D} {p : D ⟶ o} {w₁ : i ≫ p = 0} (h₁ : (ShortComplex.mk i p w₁).ShortExact)
  {j : o ⟶ E} {q : E ⟶ N} {w₂ : j ≫ q = 0} (h₂ : (ShortComplex.mk j q w₂).ShortExact)

/-- **The product of two extensions of a unit by a unit, before the classes out of the unit into
an object, is a class of that object after them.** -/
theorem exists_class_comp_eq_of_extensions (hvl : l.hom.app o = v.hom.app o)
    [PreservesFiniteLimits (T.flip.obj N)] [PreservesFiniteColimits (T.flip.obj N)]
    [PreservesFiniteLimits (T.flip.obj D)] [PreservesFiniteColimits (T.flip.obj D)]
    [PreservesFiniteLimits (T.flip.obj E)] [PreservesFiniteColimits (T.flip.obj E)]
    (hT₁ : ∀ M, ((ShortComplex.mk i p w₁).map (T.obj M)).ShortExact)
    (hT₂ : ∀ M, ((ShortComplex.mk j q w₂).map (T.obj M)).ShortExact) (K : C) :
    ∃ t : Ext.{w} K K 2, ∀ {n m : ℕ} (y : Ext.{w} o K n) (hm : n + 2 = m),
      (h₁.extClass.comp h₂.extClass rfl).comp y ((add_comm 2 n).trans hm) = y.comp t hm := by
  have : PreservesFiniteLimits (T.flip.obj o) := preservesFiniteLimits_of_natIso v
  have : PreservesFiniteColimits (T.flip.obj o) := preservesFiniteColimits_of_natIso v
  let A (M : C) : Ext.{w} ((T.flip.obj o).obj M) ((T.flip.obj N).obj M) 1 := (hT₁ M).extClass
  let B (M : C) : Ext.{w} ((T.flip.obj N).obj M) ((T.flip.obj o).obj M) 1 := (hT₂ M).extClass
  let τ (M : C) : Ext.{w} ((T.flip.obj o).obj M) ((T.flip.obj o).obj M) 2 :=
    (A M).comp (B M) rfl
  refine ⟨(Ext.mk₀ (v.hom.app K)).comp ((τ K).comp (Ext.mk₀ (v.inv.app K)) (add_zero 2))
    (zero_add 2), fun {n m} y hm => ?_⟩
  have hτ : (τ o).comp (y.mapExactFunctor (T.flip.obj o)) ((add_comm 2 n).trans hm) =
      (y.mapExactFunctor (T.flip.obj o)).comp (τ K) hm := by
    have e₁ : (y.mapExactFunctor (T.flip.obj o)).comp (A K) rfl =
        ((-1 : ℤ) ^ n) • (A o).comp (y.mapExactFunctor (T.flip.obj N)) (add_comm 1 n) :=
      extClass_comp_mapExactFunctor (f := T.flip.map i) (g := T.flip.map p)
        (z := fun M => ((ShortComplex.mk i p w₁).map (T.obj M)).zero) hT₁ y rfl
    have e₂ : (y.mapExactFunctor (T.flip.obj N)).comp (B K) rfl =
        ((-1 : ℤ) ^ n) • (B o).comp (y.mapExactFunctor (T.flip.obj o)) (add_comm 1 n) :=
      extClass_comp_mapExactFunctor (f := T.flip.map j) (g := T.flip.map q)
        (z := fun M => ((ShortComplex.mk j q w₂).map (T.obj M)).zero) hT₂ y rfl
    symm
    simp only [τ]
    rw [← Ext.comp_assoc (a₁₂ := n + 1) _ _ _ rfl rfl (by omega), e₁, ExtExternal.zsmul_comp,
      Ext.comp_assoc (a₂₃ := n + 1) _ _ _ (add_comm 1 n) rfl (by omega), e₂,
      ExtExternal.comp_zsmul, smul_smul, ← pow_add, (Even.add_self n).neg_one_pow, one_smul,
      ← Ext.comp_assoc (a₁₂ := 2) _ _ _ rfl (add_comm 1 n) (by omega)]
  have hy : y.comp (Ext.mk₀ (v.hom.app K)) (add_zero n) =
      (Ext.mk₀ (l.hom.app o)).comp (y.mapExactFunctor (T.flip.obj o)) (zero_add n) := by
    rw [hvl]
    exact (congrArg (fun z => Ext.comp z _ _) (mapExactFunctor_id y).symm).trans
      (ExtExternal.mapExactFunctor_naturality v.hom y)
  have hc : (h₁.extClass.comp h₂.extClass rfl).comp (Ext.mk₀ (l.hom.app o)) (add_zero 2) =
      (Ext.mk₀ (l.hom.app o)).comp (τ o) (zero_add 2) :=
    LanglandsSatake.comp_comp_mk₀
      (ShortComplex.ShortExact.extClass_naturality h₁ (hT₁ o)
        ((ShortComplex.mk i p w₁).mapNatTrans l.hom))
      (ShortComplex.ShortExact.extClass_naturality h₂ (hT₂ o)
        ((ShortComplex.mk j q w₂).mapNatTrans l.hom))
  have hmain : ((h₁.extClass.comp h₂.extClass rfl).comp y ((add_comm 2 n).trans hm)).comp
      (Ext.mk₀ (v.hom.app K)) (add_zero m) =
      (y.comp (Ext.mk₀ (v.hom.app K)) (add_zero n)).comp (τ K) hm := by
    rw [Ext.comp_assoc _ _ _ ((add_comm 2 n).trans hm) (add_zero n) (by omega), hy,
      ← Ext.comp_assoc _ _ _ (add_zero 2) (zero_add n) (by omega), hc,
      Ext.comp_assoc _ _ _ (zero_add 2) ((add_comm 2 n).trans hm) (by omega), hτ,
      ← Ext.comp_assoc _ _ _ (zero_add n) hm (by omega)]
  have h := congrArg (fun e => e.comp (Ext.mk₀ (v.inv.app K)) (add_zero m)) hmain
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app,
    Functor.id_obj, Ext.comp_mk₀_id] at h
  refine h.trans ?_
  exact Ext.comp_assoc_of_second_deg_zero _ _ _ _

end Abstract

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing
  SheafOfModules.hasExt

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- **The Chern class of a line bundle before the classes `O ⟶ K` is a class of `K` after
them.** -/
theorem exists_chernClass_comp_eq {L : X.left.Modules} (hL : HasFrames L)
    (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ∃ t : Ext K K 2, ∀ {n m : ℕ} (y : Ext (structureModule X) K n) (hm : n + 2 = m),
      (chernClass X L hL).comp y ((add_comm 2 n).trans hm) = y.comp t hm := by
  have hN : ∀ y : X.left, Module.Flat (X.left.presheaf.stalk y)
      (StalkModule X (augmentationIdeal X) y) := fun y =>
    have := projective_stalk_augmentationIdeal (X := X) y
    Module.Flat.of_projective
  have hD : ∀ y : X.left, Module.Flat (X.left.presheaf.stalk y)
      (StalkModule X (SheafOfModules.unit (differentialOperatorSheaf X)) y) := fun y =>
    have := free_stalk_unit (X := X) y
    inferInstance
  obtain ⟨_, _⟩ := exact_tensorFunctor_flip _ hN
  obtain ⟨_, _⟩ := exact_tensorFunctor_flip _ hD
  obtain ⟨_, _⟩ := exact_tensorFunctor_flip _ (flat_stalk_logExtension L hL)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  exact exists_class_comp_eq_of_extensions (tensorFunctor X) tensorFunctorUnit
    tensorFunctorLeftUnit (augmentationSequence_shortExact X) (logSequence_shortExact X L hL)
    tensorFunctorLeftUnit_app_structureModule
    (fun M => shortExact_map_tensorFunctor M (augmentationSequence_shortExact X)
      exists_augmentation_section)
    (fun M => shortExact_map_tensorFunctor M (logSequence_shortExact X L hL)
      (exists_log_section L hL)) K

variable {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

/-- **A determinant class before the classes of a module is a class of the module after them.** -/
theorem exists_gradedComp_pointDeterminantClass_eq (j : Fin ρ.count) (p : X ⟶ Z)
    (φ : X ⟶ ρ.latticeAmbient N k) (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ∃ t : Ext K K 2, ∀ y : ∀ n, Ext ((modulePullback p).obj (structureModule Z)) K n,
      gradedComp (pointDeterminantClass j p φ) y = gradedComp y (gradedSingle t) := by
  obtain ⟨t, ht⟩ := exists_chernClass_comp_eq (hasFrames_pulledDeterminantLine j φ) K
  refine ⟨t, fun y => funext fun m => ?_⟩
  obtain hm | hm := Nat.lt_or_ge m 2
  · rw [pointDeterminantClass, gradedSingle_gradedComp_eq_zero _ _ hm,
      gradedComp_gradedSingle_eq_zero _ _ hm]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [gradedComp_gradedSingle, pointDeterminantClass]
  have hr : ∀ (e : Ext ((modulePullback p).obj (structureModule Z))
      ((modulePullback p).obj (structureModule Z)) 2) (r : ℕ) (hr : 2 + n = r),
      gradedComp (gradedSingle e) y r = e.comp (y n) hr := fun e r hr => by
    subst hr; exact gradedSingle_gradedComp e y n
  rw [hr _ _ (add_comm 2 n)]
  have h := congrArg (fun z => (Ext.mk₀ (transferPullbackEvalIso p).hom).comp z (zero_add (n + 2)))
    (ht ((Ext.mk₀ (transferPullbackEvalIso p).inv).comp (y n) (zero_add n)) rfl)
  rw [Ext.comp_assoc _ _ _ (zero_add 2) (add_comm 2 n) (by omega)]
  refine Eq.trans ?_ (h.trans ?_)
  · rw [Ext.comp_assoc_of_second_deg_zero]
  · rw [Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega), Ext.mk₀_comp_mk₀_assoc,
      Iso.hom_inv_id, Ext.mk₀_id_comp]

end SatakePackage.SatakeTheory

end
