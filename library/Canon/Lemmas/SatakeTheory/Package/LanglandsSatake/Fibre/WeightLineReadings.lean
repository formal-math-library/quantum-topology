import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepLifts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FundamentalFamily
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceRestrict
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightFamilyClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightOpenPartClasses

/-!
# Readings of a family on the line

A module on a product with the line is read at a point `c ≠ 0` through the slice there and, where
the parameter is invertible, as the direct image of an inverse image from the pairs. The reading at
`c` is bijective and is detected by the open part; and where the pairs have no classes of the degree
below, the classes of one degree on the open part come from the pairs.

## Main results

* `LanglandsSatake.exists_linearMap_gradedComp`
* `LanglandsSatake.exists_openPart_classes`
* `LanglandsSatake.exists_point_readings`
* `LanglandsSatake.smoothOfRelativeDimension_fst_line`
* `LanglandsSatake.bijective_gysinClass_sliceClass_point`
* `LanglandsSatake.bijective_gysinClass_sliceClass_point_pushforward`
* `LanglandsSatake.basicOpen_sup_basicOpen_eq_top`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra HasDerivedCategory.standard

section Abstract

variable {k : Type u} [Field k] {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt.{u} C]
  {D : Type*} [Category D] [Abelian D] [Linear k D] [HasExt.{u} D] (F : C ⥤ D) [F.Additive]
  [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {P M : C} {O : D}
  (γ : ∀ d, Ext O (F.obj P) d) {H : Type*} [AddCommGroup H] [Module k H]
  (π : H →ₗ[k] ∀ n, Ext P M n)

/-- Images of families under a functor, preceded by a family, depend linearly on them. -/
theorem exists_linearMap_gradedComp :
    ∃ g : H →ₗ[k] ∀ n, Ext O (F.obj M) n, ∀ h, g h = gradedComp γ (LanglandsSatake.gradedMap F
        (π h)) :=
  ⟨{ toFun := fun h => gradedComp γ (LanglandsSatake.gradedMap F (π h))
     map_add' := fun x y => by rw [map_add, gradedMap_add, gradedComp_add]
     map_smul' := fun r x => by
      rw [map_smul, gradedMap_smul, gradedComp_smul, RingHom.id_apply] }, fun _ => rfl⟩

end Abstract

section OpenPart

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.Smooth k k[X]]
  {Z Y : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
  [Smooth Y.hom] [QuasiCompact Y.hom] {R : Type u} [CommRing R] [Algebra k R] [Algebra k[X] R]
  [IsScalarTower k k[X] R] [IsLocalization.Away (X : k[X]) R] [Smooth (Z ⨯ baseOver k R).hom]
  [PreservesFiniteLimits (modulePullback (prod.fst : Z ⨯ baseOver k R ⟶ _))]
  [PreservesFiniteColimits (modulePullback (prod.fst : Z ⨯ baseOver k R ⟶ _))]
  (σ : Z ⨯ baseOver k R ⟶ Y) [IsClosedImmersion σ.left]
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]

set_option maxHeartbeats 400000 in
-- families of classes on the open part are compared with those of the pairs
/-- **The classes of one degree on the open part come from the pairs**, for sources isomorphic to
the structure modules. -/
theorem exists_openPart_classes (V : SmoothVariety k) (hV : V.obj = Z)
    {P N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hN : IsHolonomicDModule N) (v : structureModule Z ≅ P)
    {O : SheafOfModules.{u} (differentialOperatorSheaf Y)} (u : O ≅ structureModule Y) :
    ∃ γ : ∀ d, Ext O ((modulePullback prod.fst ⋙ pushforwardDModule σ).obj P) d, ∀ e : ℤ,
      degreeClasses (e - 1) P N = ⊥ → ∀ x ∈ degreeClasses (e - 1) O
        ((modulePullback (prod.fst : Z ⨯ baseOver k R ⟶ _) ⋙ pushforwardDModule σ).obj N),
      ∃ y, gradedComp γ (LanglandsSatake.gradedMap (modulePullback prod.fst ⋙ pushforwardDModule σ)
          y) = x := zeta% clean% by
  subst hV
  have : QuasiCompact V.obj.hom := V.property.2.2
  have hq : QuasiCompact (V.obj ⨯ baseOver k R).hom := by
    have h := isPullback_prod_left V.obj (baseOver k R)
    rw [← Over.w (prod.snd : V.obj ⨯ baseOver k R ⟶ _)]
    have : QuasiCompact (prod.snd : V.obj ⨯ baseOver k R ⟶ _).left :=
      MorphismProperty.of_isPullback (P := @QuasiCompact) h ‹QuasiCompact V.obj.hom›
    exact MorphismProperty.comp_mem _ _ _ this (inferInstanceAs (QuasiCompact (Spec.map _)))
  have : CompactSpace (V.obj ⨯ baseOver k R).left := (quasiCompact_iff_compactSpace _).1 hq
  obtain ⟨γ, hγ, hγd⟩ := exists_fundamentalFamily σ
  let G := modulePullback (prod.fst : V.obj ⨯ baseOver k R ⟶ _) ⋙ pushforwardDModule σ
  let γ' := gradedPost γ ((pushforwardDModule σ).map
    (transferPullbackEvalIso (prod.fst : V.obj ⨯ baseOver k R ⟶ _)).inv)
  refine ⟨gradedPre u.hom (gradedPost γ' (G.map v.hom)), fun e he x hx => ?_⟩
  have hbot : degreeClasses (e - 1) (structureModule V.obj) N = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    have hy' : gradedPre v.inv y ∈ degreeClasses (e - 1) P N := by
      rw [mem_degreeClasses_iff, degreeProjection_gradedPre, mem_degreeClasses_iff.1 hy]
    rw [he, Submodule.mem_bot] at hy'
    have := congrArg (gradedPre v.hom) hy'
    rw [gradedPre_gradedPre, v.hom_inv_id, gradedPre_id] at this
    exact this.trans (funext fun m => by simp [gradedPre])
  have hx' : gradedPre u.inv x ∈ degreeClasses (e - 1) (structureModule Y) (G.obj N) := by
    rw [mem_degreeClasses_iff, degreeProjection_gradedPre, mem_degreeClasses_iff.1 hx]
  obtain ⟨y, -, hy⟩ := exists_gradedComp_gradedMap_openPart_eq V σ γ
    (fun M => (hγ M).2) hγd hN hbot hx'
  refine ⟨gradedPre v.inv y, ?_⟩
  change gradedComp (gradedPre u.hom (gradedPost γ' (G.map v.hom)))
    (LanglandsSatake.gradedMap G (gradedPre v.inv y)) = x
  rw [gradedPre_gradedComp, gradedPost_gradedComp, ← gradedMap_gradedPre, gradedPre_gradedPre,
    v.hom_inv_id, gradedPre_id]
  exact (congrArg (gradedPre u.hom) hy).trans
    (by rw [gradedPre_gradedPre, u.hom_inv_id, gradedPre_id])

end OpenPart

section Reading

variable {k : Type u} [Field k] [CharZero k] {W T V : Over (Spec (CommRingCat.of k))}
  [Smooth W.hom] [Smooth T.hom] [Smooth V.hom] (j : V ⟶ T) [IsOpenImmersion j.left] (p : T ⟶ W)
  [SmoothOfRelativeDimension 1 p.left]
  (s : Γ(T.left, ⊤)) [(sliceImage p s).Additive] [(sliceImage p s).Linear k]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]

/-- **A family is read at a point of the open part**: the reading is bijective, the open part
detects it, and its restrictions lie where the classes of the occurring degrees of the open part
do. -/
theorem exists_point_readings {D : T.left.Opens}
    (hD : ∀ U, IsAffineOpen U → IsAffineOpen (D ⊓ U)) (hj : j.left.opensRange = D)
    {L : SheafOfModules.{u} (differentialOperatorSheaf T)}
    (hK : isQuasicoherentDModule T ((cutTarget s).obj L))
    [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf T)).app ((cutTarget s).obj L))]
    {N : SheafOfModules.{u} (differentialOperatorSheaf W)}
    (θ : (cutTarget s).obj L ≅ (sliceImage p s).obj N)
    (hγ : ∀ m, Function.Bijective
      (gysinClass (sliceImage p s) (sliceClass p s) (N := N) (m := m) rfl))
    (hcut : ∀ n, Function.Bijective fun x : Ext (structureModule T) L n =>
      x.comp (cut s L) rfl)
    {H ι : Type*} [AddCommGroup H] [Module k H] (P : ι → Submodule k H) (hP : ⨆ i, P i = ⊤)
    (d : ι → ℤ) (g : H →ₗ[k] ∀ n, Ext (structureModule W) N n) (hg : Function.Surjective g)
    (hgd : ∀ i, ∀ h ∈ P i, g h ∈ degreeClasses (d i) (structureModule W) N)
    {L' : SheafOfModules.{u} (differentialOperatorSheaf V)}
    (φ : (restrictDModules j).obj L ≅ L')
    (S : Submodule k (∀ n, Ext ((restrictDModules j).obj (structureModule T)) L' n))
    (hS : ∀ i, P i ≠ ⊥ → degreeClasses (d i - 1) _ L' ≤ S) :
    ∃ f : (∀ n, Ext (structureModule T) L n) →ₗ[k] ∀ n, Ext (structureModule W) N n,
      Function.Bijective f ∧
      (∀ ξ n, gysinClass (sliceImage p s) (sliceClass p s) (add_comm 1 n) (f ξ n) =
        (ξ n).comp ((cut s L).comp (Ext.mk₀ θ.hom) (add_zero 1)) rfl) ∧
      (Function.Injective fun (ξ : ∀ n, Ext (structureModule T) L n) n =>
        ((ξ n).mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ.hom) (add_zero n)) ∧
      ∀ ξ : ∀ n, Ext (structureModule T) L n,
        (fun n => ((ξ n).mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ.hom) (add_zero n))
          ∈ S := by
  have := linear_restrictDModules (k := k) j
  let F := sliceFactorFibre p s θ hγ
  have hf : Function.Bijective F.restrict := bijective_restrict_sliceFactorFibre p s θ hγ hcut
  have hread : ∀ ξ n, gysinClass (sliceImage p s) (sliceClass p s) (add_comm 1 n)
      (F.restrict ξ n) = (ξ n).comp ((cut s L).comp (Ext.mk₀ θ.hom) (add_zero 1)) rfl := by
    intro ξ n
    have key : ∀ m (h : 1 + n = m), gysinClass (sliceImage p s) (sliceClass p s) h
        (F.restrict ξ n) = (ξ n).comp ((cut s L).comp (Ext.mk₀ θ.hom) (add_zero 1))
          (by omega) := by
      rintro _ rfl
      exact gysinClass_fibreRestrict k (sliceImage p s) hγ _ ξ n
    exact key _ (add_comm 1 n)
  exact ⟨F.restrict, hf, hread,
    injective_restrict_comp_of_reading j hD hj hK (cut s L) (fun m => (hcut m).1) φ.hom,
    exists_restrict_eq_of_readings j p s (sliceClass p s)
      ((cut s L).comp (Ext.mk₀ θ.hom) (add_zero 1))
      (fun m => (bijective_comp_sliceFactorFibre_cls p s θ hγ m (hcut m)).1)
      P hP d g hg hgd F.restrict hf hread φ.hom S hS⟩

end Reading

section Line

variable {k : Type u} [Field k] {W₀ : Over (Spec (CommRingCat.of k))}

/-- A product with an affine scheme is quasi-compact when the factor is. -/
theorem quasiCompact_prod_baseOver [QuasiCompact W₀.hom] (R : Type u) [CommRing R] [Algebra k R] :
    QuasiCompact (W₀ ⨯ baseOver k R).hom := by
  have h := isPullback_prod_left W₀ (baseOver k R)
  rw [← Over.w (prod.snd : W₀ ⨯ baseOver k R ⟶ _)]
  have : QuasiCompact (prod.snd : W₀ ⨯ baseOver k R ⟶ _).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) h ‹QuasiCompact W₀.hom›
  exact MorphismProperty.comp_mem _ _ _ this (inferInstanceAs (QuasiCompact (Spec.map _)))

/-- The parts where two coordinates differing by a unit are invertible cover. -/
theorem basicOpen_sup_basicOpen_eq_top {c : k} (hc : c ≠ 0) :
    (W₀ ⨯ baseOver k k[X]).left.basicOpen (parameterFunction W₀ (X : k[X])) ⊔
      (W₀ ⨯ baseOver k k[X]).left.basicOpen (parameterFunction W₀ (X - C c : k[X])) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  by_contra h
  simp only [Opens.mem_sup, not_or, mem_basicOpen_parameterFunction] at h
  let P := ((prod.snd : W₀ ⨯ baseOver k k[X] ⟶ _).left z : PrimeSpectrum k[X]).asIdeal
  have h₁ : (X : k[X]) ∈ P := Classical.not_not.1 h.1
  have h₂ : (X - C c : k[X]) ∈ P := Classical.not_not.1 h.2
  have hC : (C c : k[X]) ∈ P := by simpa using P.sub_mem h₁ h₂
  exact ((prod.snd : W₀ ⨯ baseOver k k[X] ⟶ _).left z : PrimeSpectrum k[X]).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hC ((isUnit_iff_ne_zero.2 hc).map C))

/-- The open where the parameter is invertible is the image of the localised line. -/
theorem opensRange_parameterChange_eq_basicOpen {R : Type u} [CommRing R] [Algebra k R]
    [Algebra k[X] R] [IsScalarTower k k[X] R] [IsLocalization.Away (X : k[X]) R]
    [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R) W₀).left] :
    (parameterChange (IsScalarTower.toAlgHom k k[X] R) W₀).left.opensRange =
      (W₀ ⨯ baseOver k k[X]).left.basicOpen (parameterFunction W₀ (X : k[X])) :=
  (@opensRange_parameterChange_away _ _ k[X] R _ _ _ _ _ _ (X : k[X]) _ W₀
    ‹IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R) W₀).left›).trans (by
      ext y
      exact (mem_basicOpen_parameterFunction (r := (X : k[X])) (X := W₀) y).symm)

variable [CharZero k] [Algebra.Smooth k k[X]] [Smooth W₀.hom]
  [Smooth (W₀ ⨯ baseOver k k[X]).hom] (W : SmoothVariety k) (hW : W.obj = W₀)

include hW in
omit [CharZero k] [Smooth W₀.hom] [Smooth (W₀ ⨯ baseOver k k[X]).hom] in
/-- The projection of a product with the line has relative dimension one. -/
theorem smoothOfRelativeDimension_fst_line :
    SmoothOfRelativeDimension 1 (prod.fst : W₀ ⨯ baseOver k k[X] ⟶ _).left := by
  subst hW
  exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
    (isPullback_prodVariety W (parameterVariety k k[X])).flip (smoothOfRelativeDimension_line k)

variable [IsAlgClosed k] (c : k)
  [(sliceImage (prod.fst : W₀ ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction W₀ (X - C c : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage (prod.fst : W₀ ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction W₀ (X - C c : k[X])))]
  [PreservesFiniteColimits (sliceImage (prod.fst : W₀ ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction W₀ (X - C c : k[X])))]

include hW in
/-- **The Gysin maps of the slice at a point of the line are bijective.** -/
theorem bijective_gysinClass_sliceClass_point
    {M : SheafOfModules.{u} (differentialOperatorSheaf W₀)} (hM : IsHolonomicDModule M) (m : ℕ) :
    Function.Bijective (gysinClass
      (sliceImage (prod.fst : W₀ ⨯ baseOver k k[X] ⟶ _) (parameterFunction W₀ (X - C c : k[X])))
      (sliceClass (prod.fst : W₀ ⨯ baseOver k k[X] ⟶ _) (parameterFunction W₀ (X - C c : k[X])))
      (N := M) (m := m) rfl) := by
  subst hW
  let e : MvPolynomial (Fin 1) k ≃ₐ[k] k[X] :=
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).trans (Polynomial.algEquivAevalXAddC (-c))
  have he : e (MvPolynomial.X 0) = X - C c := by simp [e, sub_eq_add_neg]
  suffices ∀ t : k[X], e (MvPolynomial.X 0) = t →
      ∀ [(sliceImage (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) (parameterFunction W.obj t)).Additive]
        [PreservesFiniteLimits (sliceImage (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _)
          (parameterFunction W.obj t))]
        [PreservesFiniteColimits (sliceImage (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _)
          (parameterFunction W.obj t))],
        Function.Bijective (gysinClass
          (sliceImage (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) (parameterFunction W.obj t))
          (sliceClass (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _) (parameterFunction W.obj t))
          (N := M) (m := m) rfl) from this _ he
  intro t ht
  subst ht
  intros
  exact bijective_gysinClass_sliceClass_line e (Polynomial.aeval c)
    (by simp [e]) W hM m

include hW in
/-- The same at direct images along a closed immersion of a smooth variety. -/
theorem bijective_gysinClass_sliceClass_point_pushforward
    {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] (V : SmoothVariety k) (hV : V.obj = Z)
    (σ₀ : Z ⟶ W₀) [IsClosedImmersion σ₀.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hM : IsHolonomicDModule M) (m : ℕ) :
    Function.Bijective (gysinClass
      (sliceImage (prod.fst : W₀ ⨯ baseOver k k[X] ⟶ _) (parameterFunction W₀ (X - C c : k[X])))
      (sliceClass (prod.fst : W₀ ⨯ baseOver k k[X] ⟶ _) (parameterFunction W₀ (X - C c : k[X])))
      (N := (pushforwardDModule σ₀).obj M) (m := m) rfl) := by
  subst hW hV
  have : IsClosedImmersion (toSchemeHom (ObjectProperty.homMk σ₀ : V ⟶ W)) :=
    ‹IsClosedImmersion σ₀.left›
  exact bijective_gysinClass_sliceClass_point W rfl c
    (isHolonomicDModule_pushforward (ObjectProperty.homMk σ₀ : V ⟶ W) hM) m

end Line

end SatakePackage.LanglandsSatake

end
