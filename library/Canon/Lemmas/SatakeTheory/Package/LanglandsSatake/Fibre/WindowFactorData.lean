import Canon.Lemmas.LanglandsSatake.Fibre.FactorUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyRetraction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericSource
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairProductCuts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RetractionFibres
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceImageIso

/-!
# The slices of the family of an object on windows

Along the retractions of the translation the family of an object has slices at the origin and at a
point where the roots are apart: exact slice images with bijective Gysin maps and comparisons with
the cuts of the family. At the point apart following by the class of the slice is surjective, and
classes of the object give classes of the fibre there, linearly.

## Main results

* `LanglandsSatake.bijective_gysinClass_sliceRetraction`
* `LanglandsSatake.bijective_comp_cut_windowLift_apart`
* `LanglandsSatake.exists_windowFactorData`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison LanglandsStatement HopfAlgebra

open scoped Polynomial

open Polynomial (X C)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian

/-- The Gysin maps at a point of the line, with the cut given on an equal space. -/
private theorem bijective_gysinClass_point_of_heq {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k]
    {Z W : SmoothVariety k} {p : Z ⟶ W} {q : Z ⟶ affineLineVariety}
    (H : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint affineLineVariety))
      (toSchemeHom (toPoint W)))
    {T : Over (Spec (CommRingCat.of k))} (hT : Z.obj = T) [Smooth T.hom] {p' : T ⟶ W.obj}
    (hp : p.hom ≍ p') {s' : Γ(T.left, ⊤)}
    [(sliceImage p' s').Additive] [PreservesFiniteLimits (sliceImage p' s')]
    [PreservesFiniteColimits (sliceImage p' s')]
    {M : SheafOfModules.{u} (differentialOperatorSheaf W.obj)} (hM : IsHolonomicDModule M)
    (hcut : ∀ m, Function.Bijective fun x : Ext.{u} (structureModule T)
      ((modulePullback p').obj M) m => x.comp (cut s' _) rfl) (m : ℕ) :
    Function.Bijective
      (gysinClass (sliceImage p' s') (sliceClass p' s') (N := M) (m := m) rfl) := by
  subst hT
  cases hp
  exact bijective_gysinClass_point H _ hM hcut m

section Retraction

variable {k : Type u} [Field k] [CharZero k] [Algebra.Smooth k k[X]] (W : SmoothVariety k)
  {Y : Over (Spec (CommRingCat.of k))} (hY : W.obj = Y) [Smooth Y.hom]
  [Smooth (Y ⨯ baseOver k k[X]).hom] (e : Y ⨯ baseOver k k[X] ≅ Y ⨯ baseOver k k[X])
  (φ : k[X] →ₐ[k] k) (he : e.hom ≫ prod.snd = prod.snd) (r : k[X])

include hY he in
/-- **The slice image along a retraction is exact and linear.** -/
theorem exact_sliceImage_sliceRetraction :
    PreservesFiniteLimits (sliceImage (sliceRetraction e φ) (parameterFunction Y r)) ∧
      PreservesFiniteColimits (sliceImage (sliceRetraction e φ) (parameterFunction Y r)) ∧
      (sliceImage (sliceRetraction e φ) (parameterFunction Y r)).Additive ∧
      (sliceImage (sliceRetraction e φ) (parameterFunction Y r)).Linear k := by
  subst hY
  obtain ⟨E, h₁, h₂⟩ := exists_iso_sliceRetraction e φ he
  refine exact_sliceImage_iso W E h₁ (r := r) ?_
  rw [parameterFunction, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, ← Over.comp_left, h₂]
  rfl

variable [IsAlgClosed k]
  [(sliceImage (sliceRetraction e φ) (parameterFunction Y r)).Additive]
  [PreservesFiniteLimits (sliceImage (sliceRetraction e φ) (parameterFunction Y r))]
  [PreservesFiniteColimits (sliceImage (sliceRetraction e φ) (parameterFunction Y r))]
  {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsHolonomicDModule M)
  (hcut : ∀ m, Function.Bijective fun x : Ext.{u} (structureModule (Y ⨯ baseOver k k[X]))
    ((modulePullback (sliceRetraction e φ)).obj M) m =>
      x.comp (cut (parameterFunction Y r) _) rfl)

include hY he hM hcut in
/-- **The Gysin maps of a slice along a retraction are bijective.** -/
theorem bijective_gysinClass_sliceRetraction (m : ℕ) :
    Function.Bijective (gysinClass (sliceImage (sliceRetraction e φ) (parameterFunction Y r))
      (sliceClass (sliceRetraction e φ) (parameterFunction Y r)) (N := M) (m := m) rfl) := by
  subst hY
  obtain ⟨q, H⟩ := exists_isPullback_sliceRetraction_line e φ he
  exact bijective_gysinClass_point_of_heq H (T := W.obj ⨯ baseOver k k[X]) rfl
    (p' := sliceRetraction e φ) HEq.rfl hM hcut m

end Retraction

section Class

variable {k : Type u} [Field k] [CharZero k] {Z T : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth T.hom] (p : Z ⟶ T) (s : Γ(Z.left, ⊤)) [(sliceImage p s).Additive]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  [(sliceImage p s).Linear k] {K : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {M Y₀ : SheafOfModules.{u} (differentialOperatorSheaf T)}
  (θ : (cutTarget s).obj K ≅ (sliceImage p s).obj M)
  (hγ : ∀ m, Function.Bijective
    (gysinClass (sliceImage p s) (sliceClass p s) (N := M) (m := m) rfl))
  (e : structureModule T ≅ Y₀)

/-- Following by the class of a slice at an isomorphic source is surjective where following by
the cut is bijective. -/
theorem surjective_comp_ofUnitIso_sliceFactorFibre_cls (n : ℕ)
    (h : Function.Bijective fun x : Ext.{u} (structureModule Z) K n => x.comp (cut s K) rfl) :
    Function.Surjective fun x : Ext.{u} (structureModule Z) K n =>
      x.comp ((sliceFactorFibre p s θ hγ).ofUnitIso e).cls (add_comm n 1) := by
  have key : ∀ {q : ℕ} (hq : n + 1 = q), Function.Surjective
      fun x : Ext.{u} (structureModule Z) K n => x.comp (sliceFactorFibre p s θ hγ).cls hq :=
    fun hq => by
      subst hq
      exact (bijective_comp_sliceFactorFibre_cls p s θ hγ n h).surjective
  exact key (add_comm n 1)

end Class

section Windows

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_latticeAmbient_jets
  standardDModuleDerived

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
/-- The inverse image of a module along a map that is given in another way. -/
private theorem nonempty_shriekPullback_single_iso_of_heq {S T T' : Over (Spec (CommRingCat.of k))}
    [Smooth S.hom] [QuasiCompact S.hom] [Smooth T.hom] [Smooth T'.hom] {i : S ⟶ T} {i' : S ⟶ T'}
    {K : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf T')}
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf S))}
    (e : (shriekPullback i).obj ((singleFunctor _ 0).obj K) ≅ L) (hT : T = T') (hi : i ≍ i')
    (hK : K ≍ K') : Nonempty ((shriekPullback i').obj ((singleFunctor _ 0).obj K') ≅ L) := by
  subst hT
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hK
  exact ⟨e⟩

/-- The cut at a point of the line when the family is given on an equal space. -/
theorem bijective_comp_cut_of_fibre_of_eq {P : HolonomicPreservation.{u + 1} k}
    (I : HolonomicInputs P) (V : SmoothVariety k) {Y : Over (Spec (CommRingCat.of k))}
    (hY : V.obj = Y) [Smooth Y.hom] [Smooth (Y ⨯ baseOver k k[X]).hom]
    [Smooth (prodVariety V (parameterVariety k k[X])).obj.hom]
    [QuasiCompact V.obj.hom] [Smooth V.obj.hom] (c : k)
    {K : SheafOfModules.{u} (differentialOperatorSheaf (Y ⨯ baseOver k k[X]))}
    {D : Type*} [Category* D] {F F' : D ⥤ SheafOfModules.{u}
      (differentialOperatorSheaf (prodVariety V (parameterVariety k k[X])).obj)}
    {A : D} (hK' : F.obj A ≍ K)
    (hK : IsHolonomicDModule K) {θ : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
    (e : (shriekPullback (ObjectProperty.homMk (rationalSlice
        (Polynomial.aeval c : k[X] →ₐ[k] k) V.obj) :
          V ⟶ prodVariety V (parameterVariety k k[X])).hom).obj
        ((singleFunctor _ 0).obj (F.obj A)) ≅
      (singleFunctor _ (1 : ℤ)).obj θ)
    {hL : holonomicComplexes (prodVariety V (parameterVariety k k[X])).obj
      ((singleFunctor _ 0).obj (F'.obj A))}
    (hc : constantObjects I.operations (parameterVariety k k[X])
      ((I.operations.push (prodVarietySnd V (parameterVariety k k[X]))).obj ⟨_, hL⟩))
    (hF : F' = F) (m : ℕ) :
    Function.Bijective fun x : Ext.{u} (structureModule (Y ⨯ baseOver k k[X])) K m =>
      x.comp (cut (parameterFunction Y (X - C c : k[X])) K) rfl := by
  subst hY hF
  obtain rfl := eq_of_heq hK'
  exact bijective_comp_cut_of_fibre I V c rfl hK
    (nonempty_shriekPullback_single_iso_of_heq e (by rfl) (by rfl) (by rfl)).some hc m

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (ρ : MatrixRealisation k H) {N a : ℕ}
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
  {R' : Type u} [CommRing R'] [Algebra k R'] {s' : R'} {r q : R'[X]} (hs : IsUnit s')
  (hq : IsRootMultiplier N a s' r q) (φ : R' →ₐ[k] k)

include hG P hs hq in
/-- **The cut of the lift of an object at a point where the roots are apart.** -/
theorem bijective_comp_cut_windowLift_apart (t : k) (ht : φ s' = t)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N)) (m : ℕ) :
    Function.Bijective fun x : Ext.{u}
      (structureModule (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]))
      ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N)
        (Polynomial.natDegree_X_pow N) (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _)
          rfl (familyTorsor ρ a (N + a) N (X : k[X]))).obj A) m =>
      x.comp (cut (parameterFunction (graphAmbient ρ a (N + a)) (X - C t : k[X])) _) rfl := by
  obtain ⟨J⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have : Smooth (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.hom :=
    (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).property.1
  have : QuasiCompact (graphVariety ρ a (N + a)).obj.hom := (graphVariety ρ a (N + a)).property.2.2
  obtain ⟨θ, ⟨e⟩⟩ := exists_shriekPullback_graphVariety_apart_iso hG P ρ
    (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) hs hq φ t ht hA hoff
  obtain ⟨hL, hc⟩ := exists_constant_push_torsorLift hG ρ
    (fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some) a
    (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) J _ rfl hA hoff
  exact bijective_comp_cut_of_fibre_of_eq J (graphVariety ρ a (N + a))
    (Y := graphAmbient ρ a (N + a)) rfl t HEq.rfl
    (isHolonomicDModule_familyLift ρ _ _ _ _ _ _ rfl _ hA) e hc rfl m

variable [PreservesFiniteLimits (pushforwardDModule (rootSlice ρ hs hq φ))]
  [PreservesFiniteColimits (pushforwardDModule (rootSlice ρ hs hq φ))]
  [PreservesFiniteLimits (modulePullback (prod.fst :
    ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ ρ.latticeAmbient N k))]
  [PreservesFiniteColimits (modulePullback (prod.fst :
    ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ ρ.latticeAmbient N k))]

include hG in
set_option maxHeartbeats 800000 in
-- the slices of the windows are compared with those of varieties
/-- **The slices at the origin and at a point apart of the family of an object, with a source.**
The point `t` is arbitrary and the module, the comparisons and the source depend on `A`, the
window and `t` alone. -/
theorem exists_windowFactorData (A : ρ.SatakeCategory P) (hA : HasSatakeLevel ρ P A N) (t : k)
    (ht : φ s' = t) {Hc : Type u} [AddCommGroup Hc] [Module k Hc]
    (f : Hc →ₗ[k] ∀ n, Ext.{u} (structureModule (ρ.latticeAmbient N k))
      (StableSystem.obj A.obj N) n) :
    let p₀ := sliceRetraction (familyShiftIso ρ a (N + a) (X : k[X]) :
      graphAmbient ρ a (N + a) ⨯ baseOver k k[X] ≅ graphAmbient ρ a (N + a) ⨯ baseOver k k[X])
        (Polynomial.aeval (0 : k))
    let p₁ := sliceRetraction (familyShiftIso ρ a (N + a) (X : k[X]) :
      graphAmbient ρ a (N + a) ⨯ baseOver k k[X] ≅ graphAmbient ρ a (N + a) ⨯ baseOver k k[X])
        (Polynomial.aeval t)
    let s₀ := parameterFunction (graphAmbient ρ a (N + a)) (X : k[X])
    let s₁ := parameterFunction (graphAmbient ρ a (N + a)) (X - C t : k[X])
    let K : SheafOfModules.{u}
        (differentialOperatorSheaf (graphAmbient ρ a (N + a) ⨯ baseOver k k[X])) :=
      (familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N)
        (Polynomial.natDegree_X_pow N) (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _) rfl (familyTorsor ρ a (N + a) N (X : k[X]))).obj
          (StableSystem.obj A.obj N)
    let jetFst : ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ ρ.latticeAmbient N k :=
      prod.fst
    let M₁ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a (N + a))) :=
      (pushforwardDModule (rootSlice ρ hs hq φ)).obj
        ((modulePullback jetFst).obj (StableSystem.obj A.obj N))
    ∃ (_ : (sliceImage p₀ s₀).Additive) (_ : PreservesFiniteLimits (sliceImage p₀ s₀))
      (_ : PreservesFiniteColimits (sliceImage p₀ s₀)) (_ : (sliceImage p₀ s₀).Linear k)
      (_ : (sliceImage p₁ s₁).Additive) (_ : PreservesFiniteLimits (sliceImage p₁ s₁))
      (_ : PreservesFiniteColimits (sliceImage p₁ s₁)) (_ : (sliceImage p₁ s₁).Linear k)
      (_ : (cutTarget s₀).obj K ≅ (sliceImage p₀ s₀).obj (windowObj ρ P A a (N + a)))
      (_ : ∀ m, Function.Bijective (gysinClass (sliceImage p₀ s₀) (sliceClass p₀ s₀)
        (N := windowObj ρ P A a (N + a)) (m := m) rfl))
      (_ : (cutTarget s₁).obj K ≅ (sliceImage p₁ s₁).obj M₁)
      (_ : ∀ m, Function.Bijective (gysinClass (sliceImage p₁ s₁) (sliceClass p₁ s₁)
        (N := M₁) (m := m) rfl)),
      (∀ n, Function.Bijective fun x : Ext.{u}
          (structureModule (graphAmbient ρ a (N + a) ⨯ baseOver k k[X])) K n =>
        x.comp (cut s₁ K) rfl) ∧
      ∃ (G : ∀ c, Ext.{u} (structureModule (graphAmbient ρ a (N + a)))
          ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
            (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))) c)
        (source : Hc →ₗ[k] ∀ n, Ext.{u} (structureModule (graphAmbient ρ a (N + a))) M₁ n),
        (∀ x, source x = gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule
            (rootSlice ρ hs hq φ))
          (gradedPre (transferPullbackEvalIso jetFst).inv
            (LanglandsSatake.gradedMap (modulePullback jetFst) (f x))))) ∧
        (∀ M : SheafOfModules.{u}
            (differentialOperatorSheaf (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a))),
          Function.Bijective fun x : ∀ l, Ext.{u} (structureModule _) M l =>
            gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule (rootSlice ρ hs hq φ)) x)) ∧
        ∀ m : ℕ, gradedPost G ((pushforwardDModule (rootSlice ρ hs hq φ)).map
            (dimensionProjection _ m)) ∈
          degreeClasses (-(m : ℤ)) (structureModule (graphAmbient ρ a (N + a)))
            ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
              (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))) := by
  intro p₀ p₁ s₀ s₁ K jetFst M₁
  have he := familyShiftIso_snd ρ a (N + a) (X : k[X])
  have hM := (hA.2 N le_rfl).1
  have hoff := isZeroOn_loopFreeOpen ρ hM
  have h₀ := cutTarget_iso_sliceRetraction_origin hG P ρ
    (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _)
    (familyShiftIso ρ a (N + a) (X : k[X])) he A hA
  have h₁ := cutTarget_iso_sliceRetraction_apart hG P ρ
    (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _)
    (familyShiftIso ρ a (N + a) (X : k[X])) he hs hq φ t ht hM.1 hoff
  have e₀ := exact_sliceImage_sliceRetraction (graphVariety ρ a (N + a))
    (Y := graphAmbient ρ a (N + a)) rfl (familyShiftIso ρ a (N + a) (X : k[X]))
    (Polynomial.aeval (0 : k)) he (X : k[X])
  have e₁ := exact_sliceImage_sliceRetraction (graphVariety ρ a (N + a))
    (Y := graphAmbient ρ a (N + a)) rfl (familyShiftIso ρ a (N + a) (X : k[X]))
    (Polynomial.aeval t) he (X - C t : k[X])
  have := e₀.1
  have := e₀.2.1
  have := e₀.2.2.1
  have := e₁.1
  have := e₁.2.1
  have := e₁.2.2.1
  refine ⟨e₀.2.2.1, e₀.1, e₀.2.1, e₀.2.2.2, e₁.2.2.1, e₁.1, e₁.2.1, e₁.2.2.2, h₀.2.1.some,
    bijective_gysinClass_sliceRetraction (graphVariety ρ a (N + a))
      (Y := graphAmbient ρ a (N + a)) rfl _ _ he _ h₀.1 h₀.2.2,
    h₁.2.1.some,
    bijective_gysinClass_sliceRetraction (graphVariety ρ a (N + a))
      (Y := graphAmbient ρ a (N + a)) rfl _ _ he _ h₁.1 h₁.2.2,
    bijective_comp_cut_windowLift_apart hG P ρ hs hq φ t ht hM.1 hoff, ?_⟩
  have : (modulePullback jetFst).Linear k := linear_transferPullback jetFst
  have : QuasiCompact (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)).hom :=
    (prodVariety (ambientVariety ρ N) (jetVariety k H a)).property.2.2
  have : QuasiCompact (graphAmbient ρ a (N + a)).hom := (graphVariety ρ a (N + a)).property.2.2
  have : IsClosedImmersion (rootSlice ρ hs hq φ).left := isClosedImmersion_rootSlice ρ hs hq φ
  obtain ⟨G, hGbij, hGdeg, source, hsource⟩ :=
    exists_sourceClasses (rootSlice ρ hs hq φ) jetFst f
  exact ⟨G, source, hsource, hGbij, hGdeg⟩

end Windows

end SatakePackage.LanglandsSatake

end
