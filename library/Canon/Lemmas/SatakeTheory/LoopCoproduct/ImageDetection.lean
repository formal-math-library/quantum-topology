/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ClassFamilies
import Canon.Lemmas.LanglandsSatake.Fibre.LevelClasses
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ConstantComplex
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Existence
import Canon.Lemmas.SatakeTheory.LoopCoproduct.GysinClasses
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LevelDetection
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairSupports

/-!
# Detection on the image of a level

When objects of the Satake category detect a level in the product of lattices with jets and
lattices, a class on the image of that product under a closed immersion that annihilates the Gysin
classes of the external products of their classes restricts to zero on the image of the level.

## Main results

* `SatakeTheory.DetectsLevel.eq_zero_of_image`
* `SatakeTheory.DetectsLevel.eq_zero_of_cohomologyClasses`
-/

universe w t v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  TopologicalSpace DerivedCategory

noncomputable section

namespace SatakeTheory

section Abstract

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C]

/-- The composite of two classes, as families. -/
theorem gradedSingle_comp {A B D : C} {p q : ℕ} (x : Ext.{w} A B p) (y : Ext.{w} B D q) :
    gradedSingle (x.comp y rfl) = gradedComp (gradedSingle x) (gradedSingle y) := by
  funext n
  by_cases h : p + q = n
  · subst h
    rw [gradedComp_gradedSingle, gradedSingle_self, gradedSingle_self]
  · rw [gradedSingle, dif_neg h]
    rcases lt_or_ge n q with hn | hn
    · rw [gradedComp_gradedSingle_eq_zero _ _ hn]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [gradedComp_gradedSingle, gradedSingle, dif_neg (by omega), Ext.zero_comp]

variable {k : Type t} [Field k] [Linear k C] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D]
  [HasExt.{w} D] (B : C ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] {O₁ M : C} {O₂ N : C₂} {O : D}
  (φ : O ⟶ (B.obj O₁).obj O₂)

/-- The external product of two classes, as families. -/
theorem gradedSingle_comp_pairing {p q : ℕ} (x : Ext.{w} O₁ M p) (y : Ext.{w} O₂ N q) :
    gradedSingle ((Ext.mk₀ φ).comp (ExtExternal.pairing (k := k) B rfl x y) (zero_add _)) =
      gradedPre φ (productClasses k B O₁ M O₂ N (gradedSingle x) (gradedSingle y)) := by
  rw [← gradedPre_gradedSingle, ExtExternal.pairing_apply, gradedSingle_comp,
    ← gradedMap_gradedSingle, ← gradedMap_gradedSingle]
  rfl

end Abstract

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt smooth_prod
  SheafOfModules.isGrothendieckAbelian preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback HasDerivedCategory.standard
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient
  smooth_graphAmbient JetGroup.smooth_affineJetScheme smooth_fst_left

section Classes

variable {k : Type u} [Field k] [CharZero k] {X X' Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth X'.hom] [Smooth Y.hom] (f : X' ⟶ X) [Smooth f.left]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- The external product of an inverse image with a class, as families. -/
theorem gradedSingle_externalClass {p q : ℕ} (x : Ext.{u} (structureModule X) M p)
    (y : Ext.{u} (structureModule Y) N q) :
    gradedSingle (externalClass rfl (inverseImageClass f x) y) =
      gradedPre structureProductIso.hom (productClasses k (externalProduct X' Y)
        (structureModule X') ((modulePullback f).obj M) (structureModule Y) N (gradedPre
          (transferPullbackEvalIso f).inv (gradedMap (modulePullback f) (gradedSingle x)))
            (gradedSingle y)) := by
  have h : gradedSingle (inverseImageClass f x) =
      gradedPre (transferPullbackEvalIso f).inv (gradedMap (modulePullback f) (gradedSingle x)) :=
    ((congrArg _ (gradedMap_gradedSingle (modulePullback f) x)).trans
      (gradedPre_gradedSingle _ _)).symm
  exact (gradedSingle_comp_pairing (k := k) (externalProduct X' Y) structureProductIso.hom
    (inverseImageClass f x) y).trans (congrArg (fun z => gradedPre structureProductIso.hom
      (productClasses k (externalProduct X' Y) (structureModule X') _ (structureModule Y) N z
        (gradedSingle y))) h)

/-- A property of families that the external products with a surjective family of classes have holds
for the external products of single classes. -/
theorem of_surjective_classes {ι : Type w} {c : ι → ∀ n, Ext.{u} (structureModule X) M n}
    (hc : Function.Surjective c)
    {S : (∀ n, Ext.{u} (structureModule (X' ⨯ Y))
      (((externalProduct X' Y).obj ((modulePullback f).obj M)).obj N) n) → Prop}
    (hS : ∀ i (v : ∀ n, Ext.{u} (structureModule Y) N n),
      S (gradedPre structureProductIso.hom (productClasses k (externalProduct X' Y)
        (structureModule X') ((modulePullback f).obj M) (structureModule Y) N
          (gradedPre (transferPullbackEvalIso f).inv (gradedMap (modulePullback f) (c i))) v)))
    {p q : ℕ} (x : Ext.{u} (structureModule X) M p) (y : Ext.{u} (structureModule Y) N q) :
    S (gradedSingle (externalClass rfl (inverseImageClass f x) y)) :=
  (congrArg S (gradedSingle_externalClass f x y)).mpr ((hc.forall (p := fun z => S (gradedPre
    structureProductIso.hom (productClasses k (externalProduct X' Y) (structureModule X')
      ((modulePullback f).obj M) (structureModule Y) N (gradedPre (transferPullbackEvalIso f).inv
        (gradedMap (modulePullback f) z)) (gradedSingle y))))).2 (fun i => hS i (gradedSingle y))
          (gradedSingle x))

end Classes

section Image

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsSeparated X.hom]
  [IsSeparated Y.hom] {g : Y ⟶ X} [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] [IsClosedImmersion g.left]
  {Γ : ∀ c, Ext (structureModule X) ((pushforwardDModule g).obj (structureModule Y)) c}

/-- **Detection on the image of a closed immersion**: a class `y` on the image of `W` restricts to
zero on the image of `W'` when the classes whose Gysin classes it annihilates detect the restriction
from `W` to `W'`. -/
theorem eq_zero_of_annihilates_gysin
    (hΓ : ∀ M, Function.Bijective fun x : ∀ l, Ext (structureModule Y) M l =>
      gradedComp Γ (gradedMap (pushforwardDModule g) x)) {s : Finset ℕ} (hs : ∀ c ∉ s, Γ c = 0)
    {W W' : Closeds Y.left} {Z Z' : Closeds X.left} (hZ : ∀ y ∈ W, g.left y ∈ Z)
    (hZ' : (Z' : Set X.left) = g.left '' W') (hW : W' ≤ W)
    {K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {t : (singleFunctor _ 0).obj (structureModule X) ⟶ K}
    {t' : (singleFunctor _ 0).obj (structureModule X) ⟶ K'} (ht : IsConstantComplex Z t)
    (ht' : IsConstantComplex Z' t') {r : K ⟶ K'} (h : t ≫ r = t') {e : ℕ}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule X)) K (e : ℤ)}
    (hy : ∀ (K₀' K₀ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)))
      (t₀ : (singleFunctor _ 0).obj (structureModule Y) ⟶ K₀)
      (t₀' : (singleFunctor _ 0).obj (structureModule Y) ⟶ K₀') (r₀ : K₀ ⟶ K₀') (l : ℤ)
      (w : ShiftedHom _ K₀ l), IsConstantComplex W t₀ → IsConstantComplex W' t₀' → t₀ ≫ r₀ = t₀' →
        (∀ M, holonomicOn Y W ((singleFunctor _ 0).obj M) →
          ∀ (i : ℕ) (z : Ext (structureModule Y) M i),
            Annihilates t y (gradedComp Γ (gradedMap (pushforwardDModule g) (gradedSingle z))) →
              IsClassCup t₀ w z.hom 0 rfl) → w ≫ r₀⟦l⟧' = 0) :
    y ≫ r⟦(e : ℤ)⟧' = 0 := by
  refine (exists_isConstantComplex Y W).elim fun K₀ h₁ => h₁.elim fun t₀ ht₀ => ?_
  refine (exists_isConstantComplex Y W').elim fun K₀' h₁ => h₁.elim fun t₀' ht₀' => ?_
  refine (ht₀.2 K₀' (holonomicOn_mono hW _ ht₀'.1) t₀').exists.elim fun r₀ hr₀ => ?_
  refine (exists_classes_of_image hΓ hs hZ hZ' hW ht₀ ht₀' hr₀ ht ht' h y).elim fun w hw => ?_
  exact hw.2 fun l => hy _ _ t₀ t₀' r₀ l (w l) ht₀ ht₀' hr₀ fun M hM i z hz => hw.1 M hM i z hz l

end Image

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}

/-- **Classes on the image of a level**: when objects of the Satake category detect the level `L`,
a class on the image of the level `L'` under a closed immersion that annihilates the Gysin classes
of the external products of their classes restricts to zero on the image of the level `L`. -/
theorem DetectsLevel.eq_zero_of_image {L L' N a : ℕ} {T : List (ρ.SatakeCategory P)}
    (hT : DetectsLevel T L L' N a) (hlev : ∀ A ∈ T, HasSatakeLevel ρ P A L') (hL : L ≤ L')
    (hN : L' ≤ N) (ha : L' ≤ a) {S : Over (Spec (CommRingCat.of k))} [Smooth S.hom]
    [QuasiCompact S.hom] [IsSeparated S.hom]
    {g : (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a ⟶ S}
    [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
    [IsClosedImmersion g.left]
    {Γ : ∀ c, Ext (structureModule S) ((pushforwardDModule g).obj (structureModule
      ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a))) c}
    (hΓ : ∀ M, Function.Bijective fun x : ∀ l, Ext (structureModule
      ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a)) M l =>
        gradedComp Γ (gradedMap (pushforwardDModule g) x)) {s : Finset ℕ} (hs : ∀ c ∉ s, Γ c = 0)
    {Z Z' : Closeds S.left} (hZ : (Z : Set S.left) = g.left '' splitPart ρ L' N a)
    (hZ' : (Z' : Set S.left) = g.left '' splitPart ρ L N a)
    {K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf S))}
    {t : (singleFunctor _ 0).obj (structureModule S) ⟶ K}
    {t' : (singleFunctor _ 0).obj (structureModule S) ⟶ K'} (ht : IsConstantComplex Z t)
    (ht' : IsConstantComplex Z' t') {r : K ⟶ K'} (h : t ≫ r = t') {e : ℕ}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule S)) K (e : ℤ)}
    (hy : ∀ A ∈ T, ∀ B ∈ T, ∀ (p q : ℕ)
      (x : Ext.{u} (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N) p)
      (v : Ext.{u} (structureModule (graphAmbient ρ 0 a)) (windowObj ρ P B 0 a) q),
        Annihilates t y (gradedComp Γ (gradedMap (pushforwardDModule g) (gradedSingle
          (externalClass rfl (inverseImageClass (jetFst ρ N a) x) v))))) :
    y ≫ r⟦(e : ℤ)⟧' = 0 := by
  have := JetAlgebra.smooth k H (2 * a)
  have hY := (prodVariety (prodVariety (ambientVariety ρ N) (jetVariety k H a))
    (graphVariety ρ 0 a)).property
  have : QuasiCompact ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯
    graphAmbient ρ 0 a).hom := hY.2.2
  have : IsSeparated ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯
    graphAmbient ρ 0 a).hom := hY.2.1
  have hle : ∀ m, levelLocus ρ L m ≤ levelLocus ρ L' m := fun m =>
    closure_mono (Set.image_mono fun g hg => hg.mono hL)
  have hW : splitPart ρ L N a ≤ splitPart ρ L' N a := fun _ h => ⟨hle N h.1, hle a h.2⟩
  refine eq_zero_of_annihilates_gysin hΓ hs (fun y hy => (Set.ext_iff.1 hZ _).2 ⟨y, hy, rfl⟩) hZ' hW
    ht ht' h fun K₀' K₀ t₀ t₀' r₀ l w ht₀ ht₀' hr₀ hw => hT K₀' K₀ t₀ t₀' r₀ l w ht₀ ht₀' hr₀
      fun A hA B hB p q x v => hw _ ?_ _ _ ?_
  · exact holonomicOn_splitPart ρ (hlev A hA) (hlev B hB) hN ha
  · exact hy A hA B hB p q x v

/-- **Classes on the image of a level, by cohomology**: the classes of the objects enter as those of
their cohomology on the level `N`. -/
theorem DetectsLevel.eq_zero_of_cohomologyClasses [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H)
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
    {γ : ∀ n, Ext.{u} (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n)} (hγ : ∀ n, IsFundamentalClass (γ n)) {L L' N a : ℕ} {T : List (ρ.SatakeCategory P)}
    (hT : DetectsLevel T L L' N a) (hlev : ∀ A ∈ T, HasSatakeLevel ρ P A L') (hL : L ≤ L')
    (hN : L' ≤ N) (ha : L' ≤ a) {S : Over (Spec (CommRingCat.of k))} [Smooth S.hom]
    [QuasiCompact S.hom] [IsSeparated S.hom]
    {g : (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a ⟶ S}
    [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
    [IsClosedImmersion g.left]
    {Γ : ∀ c, Ext (structureModule S) ((pushforwardDModule g).obj (structureModule
      ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a))) c}
    (hΓ : ∀ M, Function.Bijective fun x : ∀ l, Ext (structureModule
      ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a)) M l =>
        gradedComp Γ (gradedMap (pushforwardDModule g) x)) {s : Finset ℕ} (hs : ∀ c ∉ s, Γ c = 0)
    {Z Z' : Closeds S.left} (hZ : (Z : Set S.left) = g.left '' splitPart ρ L' N a)
    (hZ' : (Z' : Set S.left) = g.left '' splitPart ρ L N a)
    {K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf S))}
    {t : (singleFunctor _ 0).obj (structureModule S) ⟶ K}
    {t' : (singleFunctor _ 0).obj (structureModule S) ⟶ K'} (ht : IsConstantComplex Z t)
    (ht' : IsConstantComplex Z' t') {r : K ⟶ K'} (h : t ≫ r = t') {e : ℕ}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule S)) K (e : ℤ)}
    (hy : ∀ A ∈ T, ∀ B ∈ T, ∀ (x : (ρ.cohomology P γ).obj A)
      (v : ∀ n, Ext.{u} (structureModule (graphAmbient ρ 0 a)) (windowObj ρ P B 0 a) n),
        Annihilates t y (gradedComp Γ (gradedMap (pushforwardDModule g)
          (gradedPre structureProductIso.hom (productClasses k
            (externalProduct (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a))
              (graphAmbient ρ 0 a))
            (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))
            ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))
            (structureModule (graphAmbient ρ 0 a)) (windowObj ρ P B 0 a)
              (gradedPre (transferPullbackEvalIso (jetFst ρ N a)).inv
                (gradedMap (modulePullback (jetFst ρ N a)) (cohomologyClasses ρ γ hγ A N x)))
                  v))))) :
    y ≫ r⟦(e : ℤ)⟧' = 0 :=
  have := JetAlgebra.smooth k H (2 * a)
  hT.eq_zero_of_image hlev hL hN ha hΓ hs hZ hZ' ht ht' h fun A hA B hB _ _ x v =>
    of_surjective_classes (jetFst ρ N a)
      (S := fun z => Annihilates t y (gradedComp Γ (gradedMap (pushforwardDModule g) z)))
      (bijective_cohomologyClasses ρ γ hγ hG A ((hlev A hA).1.trans hN)).2
      (hy A hA B hB) x v

end SatakeTheory

end
