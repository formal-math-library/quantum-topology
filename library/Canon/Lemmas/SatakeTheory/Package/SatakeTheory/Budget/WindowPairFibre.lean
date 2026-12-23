import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothPairFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowObjectSlices
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowPairCuts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSliceData
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSliceExchanges

/-!
# Fibres of families of pairs on windows, proved on variable spaces

The products of the family of an object with the modules of a second space have a fibre at a slice
whose classes are cuts followed by isomorphisms. The argument is run for variable smooth spaces and
specialised to windows through equalities of spaces, so that no product of windows is unfolded.

## Main results

* `SatakeTheory.hasCutFibre_slice`: the fibre on variable spaces.
* `SatakeTheory.hasCutFibre_window`: at the slice of a point of the line.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.isGrothendieckAbelian smooth_graphAmbient
  smooth_graphAmbient_baseOver MatrixRealisation.smooth_latticeAmbient smooth_line

attribute [local instance 10000] hasSheafify_smooth wEqualsLocallyBijective_smooth

variable {k : Type u} [Field k] [CharZero k]

section Slice

variable {T W Y : SmoothSpace k} (p : T.toOver ⟶ W.toOver) (s : Γ(T.toOver.left, ⊤))
  [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)] [(sliceImage p s).Linear k]
  {K : T.Modules} {M O₀ : W.Modules}
  (θ : (cutTarget s).obj K ≅ (sliceImage p s).obj M)
  (hγ : ∀ m, Function.Bijective
    (gysinClass (sliceImage p s) (sliceClass p s) (N := M) (m := m) rfl))
  {N N' : Y.Modules} (e : structureModule W.toOver ≅ O₀)

section Exchanges

variable {Φ : PullbackSystem (SmoothSpace.Modules (k := k))} (E : ExternalSystem Φ)
  {g : ((E.tensor.obj T).obj Y).toOver ⟶ ((E.tensor.obj W).obj Y).toOver}
  {s' : Γ(((E.tensor.obj T).obj Y).toOver.left, ⊤)}
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
  [(modulePullback g ⋙ cutTarget s').Additive] [(modulePullback g ⋙ cutTarget s').Linear k]
  [PreservesFiniteLimits (modulePullback g ⋙ cutTarget s')]
  [PreservesFiniteColimits (modulePullback g ⋙ cutTarget s')]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
-- the categories of modules on the products of an abstract system are found by unfolding
/-- The fibre of a family of pairs at a slice in a system whose products exchange with the slice
maps and the cuts. The system is a variable, so that no product is unfolded. -/
private theorem hasCutFibre_of_exchanges
    (π : modulePullback p ⋙ E.ext T Y ≅
      E.ext W Y ⋙ (Functor.whiskeringRight _ _ _).obj (modulePullback g))
    (lam : cutTarget s ⋙ E.ext T Y ≅
      E.ext T Y ⋙ (Functor.whiskeringRight _ _ _).obj (cutTarget s'))
    (hlam : ∀ L, ((cut.{u} s L).mapExactFunctor ((E.ext T Y).flip.obj N)).comp
        (Ext.mk₀ ((lam.hom.app L).app N)) (add_zero 1) = cut s' (((E.ext T Y).obj L).obj N))
    (hp : ∀ m {F : ((E.tensor.obj T).obj Y).Modules}
      (f : F ⟶ (modulePullback g).obj
        (((E.ext W Y).obj (structureModule W.toOver)).obj N)) [IsIso f],
      Function.Bijective fun y : Ext.{u} (((E.ext W Y).obj (structureModule W.toOver)).obj N)
          (((E.ext W Y).obj M).obj N') m =>
        (Ext.mk₀ f).comp (y.mapExactFunctor (modulePullback g)) (zero_add m))
    (hcut : ∀ m, Function.Bijective fun x : Ext.{u}
      (((E.ext T Y).obj (structureModule T.toOver)).obj N)
      ((modulePullback g).obj (((E.ext W Y).obj M).obj N')) m => x.comp (cut s' _) rfl)
    (hK : ∀ m, Function.Bijective fun x : Ext.{u}
      (((E.ext T Y).obj (structureModule T.toOver)).obj N)
      (((E.ext T Y).obj K).obj N') m => x.comp (cut s' _) rfl) :
    PairingWindows.HasCutFibre (E := E) ((sliceFactorFibre p s θ hγ).ofUnitIso e) (Y := Y) (Q := N)
      (Q' := N') (G := modulePullback g) (G' := cutTarget s') (fun R => cut s' R) := by
  refine Exists.elim (exists_smoothPairFibre π lam θ hγ e (N := N) (N' := N') hlam
    (fun m => ?_) hcut hK) fun P h => ⟨P, h⟩
  exact @hp m _ _ (IsIso.comp_isIso' (Functor.map_isIso _ _) ((π.app _).app N).isIso_hom)

end Exchanges

variable
  [PreservesFiniteLimits (modulePullback (systemPairMap p Y))]
  [PreservesFiniteColimits (modulePullback (systemPairMap p Y))]
  [(modulePullback (systemPairMap p Y) ⋙ cutTarget (systemPairFunction s Y)).Additive]
  [(modulePullback (systemPairMap p Y) ⋙ cutTarget (systemPairFunction s Y)).Linear k]
  [PreservesFiniteLimits (modulePullback (systemPairMap p Y) ⋙ cutTarget (systemPairFunction s Y))]
  [PreservesFiniteColimits
      (modulePullback (systemPairMap p Y) ⋙ cutTarget (systemPairFunction s Y))]

/-- **The fibre of a family of pairs at a slice**, from the bijectivity of inverse image along the
product of the slice map and of following by the cut of the products. -/
theorem hasCutFibre_slice
    (hp : ∀ m {F : (((smoothExternalSystem k).tensor.obj T).obj Y).Modules}
      (f : F ⟶ (modulePullback (systemPairMap p Y)).obj
        ((((smoothExternalSystem k).ext W Y).obj (structureModule W.toOver)).obj N)) [IsIso f],
      Function.Bijective fun y : Ext.{u}
          ((((smoothExternalSystem k).ext W Y).obj (structureModule W.toOver)).obj N)
          ((((smoothExternalSystem k).ext W Y).obj M).obj N') m =>
        (Ext.mk₀ f).comp (y.mapExactFunctor (modulePullback (systemPairMap p Y))) (zero_add m))
    (hcut : ∀ m, Function.Bijective fun x : Ext.{u}
      ((((smoothExternalSystem k).ext T Y).obj (structureModule T.toOver)).obj N)
      ((modulePullback (systemPairMap p Y)).obj
        ((((smoothExternalSystem k).ext W Y).obj M).obj N')) m =>
      x.comp (cut (systemPairFunction s Y) _) rfl)
    (hK : ∀ m, Function.Bijective fun x : Ext.{u}
      ((((smoothExternalSystem k).ext T Y).obj (structureModule T.toOver)).obj N)
      ((((smoothExternalSystem k).ext T Y).obj K).obj N') m =>
      x.comp (cut (systemPairFunction s Y) _) rfl) :
    PairingWindows.HasCutFibre (E := smoothExternalSystem k)
      ((sliceFactorFibre p s θ hγ).ofUnitIso e) (Y := Y) (Q := N) (Q' := N')
      (G := modulePullback (systemPairMap p Y)) (G' := cutTarget (systemPairFunction s Y))
      (fun R => cut (systemPairFunction s Y) R) :=
  hasCutFibre_of_exchanges p s θ hγ e (smoothExternalSystem k) (systemBaseExchange p Y)
    (systemCutExchange s Y) (fun L => mapExactFunctor_cut_systemCutExchange s Y L N) hp hcut hK

end Slice

section Transport

/-- Following by a cut on a variety, read on a smooth space equal to it. -/
theorem bijective_comp_cut_transport {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {P : SmoothSpace k} (e : X = P.toOver)
    {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} {A' B' : P.Modules} {g : Γ(X.left, ⊤)}
    {g' : Γ(P.toOver.left, ⊤)} (hA : HEq A A') (hB : HEq B B') (hg : HEq g g') {m : ℕ}
    (h : Function.Bijective fun x : Ext.{u} A B m => x.comp (cut g B) rfl) :
    Function.Bijective fun x : Ext.{u} A' B' m => x.comp (cut g' B') rfl := by
  subst e; cases hA; cases hB; cases hg
  exact h

omit [CharZero k] in
/-- Inverse image of modules, read on smooth spaces equal to the varieties. -/
theorem heq_modulePullback_transport {Z U : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    [Smooth U.hom] {P Q : SmoothSpace k} (eZ : Z = P.toOver) (eU : U = Q.toOver) {q : Z ⟶ U}
    {g : P.toOver ⟶ Q.toOver} (hq : HEq q g) {L : SheafOfModules.{u} (differentialOperatorSheaf U)}
    {L' : Q.Modules} (hL : HEq L L') :
    HEq ((modulePullback q).obj L) ((modulePullback g).obj L') := by
  subst eZ eU; cases hq; cases hL
  exact HEq.rfl

/-- Exterior products, read in the system of smooth spaces. -/
theorem heq_externalProduct_ext {Z V : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    [Smooth V.hom] [Smooth (Z ⨯ V).hom] {S T : SmoothSpace k} (eZ : Z = S.toOver)
    (eV : V = T.toOver) {O : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf V)} {O' : S.Modules} {N' : T.Modules}
    (hO : HEq O O') (hN : HEq N N') :
    HEq (((externalProduct Z V).obj O).obj N)
      ((((smoothExternalSystem k).ext S T).obj O').obj N') := by
  subst eZ eV; cases hO; cases hN
  exact HEq.rfl

omit [CharZero k] in
/-- Inverse image on classes, read on smooth spaces equal to the varieties. -/
theorem bijective_comp_mapExactFunctor_transport {Z U : Over (Spec (CommRingCat.of k))}
    [Smooth Z.hom] [Smooth U.hom] {P Q : SmoothSpace k} (eZ : Z = P.toOver) (eU : U = Q.toOver)
    {q : Z ⟶ U} {g : P.toOver ⟶ Q.toOver} (hq : HEq q g)
    [PreservesFiniteLimits (modulePullback q)] [PreservesFiniteColimits (modulePullback q)]
    [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
    {A B : SheafOfModules.{u} (differentialOperatorSheaf U)} {A' B' : Q.Modules} (hA : HEq A A')
    (hB : HEq B B') {m : ℕ}
    (h : ∀ {O : SheafOfModules.{u} (differentialOperatorSheaf Z)}
      (r : O ⟶ (modulePullback q).obj A) [IsIso r],
      Function.Bijective fun y : Ext.{u} A B m =>
        (Ext.mk₀ r).comp (y.mapExactFunctor (modulePullback q)) (zero_add m))
    {F : P.Modules} (f : F ⟶ (modulePullback g).obj A') [IsIso f] :
    Function.Bijective fun y : Ext.{u} A' B' m =>
      (Ext.mk₀ f).comp (y.mapExactFunctor (modulePullback g)) (zero_add m) := by
  subst eZ eU; cases hq; cases hA; cases hB
  exact @h _ f ‹IsIso f›

end Transport

variable [IsAlgClosed k] [Algebra.Smooth k k[X]] {H : Type u}
  [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (a b : ℕ) (c : k) (r : k[X])
  [∀ {P Q : SmoothSpace k} (A : P.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).obj A)]
  [∀ {P Q : SmoothSpace k} (B : Q.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).flip.obj B)]

variable [(sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r)).Additive]
    [PreservesFiniteLimits (sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r))]
  [PreservesFiniteColimits (sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r))]
      [(sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r)).Linear k]
  [PreservesFiniteLimits (modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)))] [PreservesFiniteColimits (modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)))]
  [(modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)) ⋙ cutTarget (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a))).Additive] [(modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)) ⋙ cutTarget (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a))).Linear k]
  [PreservesFiniteLimits (modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0
      a)) ⋙ cutTarget (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a)))]
  [PreservesFiniteColimits (modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ
      0 a)) ⋙ cutTarget (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a)))]
  {K : (familyLine ρ a b).Modules} {M O₀ : (windowSpace ρ a b).Modules}
  (θ : (cutTarget (windowParameter ρ a b r)).obj K ≅
      (sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r)).obj M)
  (hγ : ∀ m, Function.Bijective
    (gysinClass (sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r))
        (sliceClass (windowRetraction ρ a b c) (windowParameter ρ a b r)) (N := M) (m := m) rfl))
  {N N' : (windowSpace ρ 0 a).Modules} (e : structureModule (windowSpace ρ a b).toOver ≅ O₀)

omit [∀ {P Q : SmoothSpace k} (A : P.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).obj A)]
  [∀ {P Q : SmoothSpace k} (B : Q.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).flip.obj B)] in
set_option maxHeartbeats 800000 in
-- the cuts are compared with those of varieties by unfolding the system of smooth spaces
/-- **The fibre of the family of pairs at a point of the line.** -/
theorem hasCutFibre_window (hr : r = X - C c)
    (hON : IsHolonomicDModule
        ((((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj
      (structureModule (windowSpace ρ a b).toOver)).obj N))
    (hMN : IsHolonomicDModule
        ((((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj M).obj N'))
    (u₀ : N ≅ structureModule (windowSpace ρ 0 a).toOver)
    (hK : ∀ m, Function.Bijective fun x : Ext.{u}
      ((((smoothExternalSystem k).ext (familyLine ρ a b) (windowSpace ρ 0 a)).obj
        (structureModule (familyLine ρ a b).toOver)).obj N)
      ((((smoothExternalSystem k).ext (familyLine ρ a b) (windowSpace ρ 0 a)).obj K).obj N') m =>
        x.comp (cut (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a)) _) rfl) :
    PairingWindows.HasCutFibre (E := smoothExternalSystem k)
      ((sliceFactorFibre (windowRetraction ρ a b c) (windowParameter ρ a b r) θ hγ).ofUnitIso e)
      (Y := windowSpace ρ 0 a) (Q := N) (Q' := N')
          (G := modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a)))
          (fun R => cut (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a)) R) := by
  have : Smooth ((graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
    ((familyLine ρ a b).prod (windowSpace ρ 0 a)).smooth
  have : Smooth (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a).hom :=
    ((windowSpace ρ a b).prod (windowSpace ρ 0 a)).smooth
  have : PreservesFiniteLimits (modulePullback (prod.map (sliceRetraction (familyShiftIso ρ a b
      (X : k[X]) : graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
        (Polynomial.aeval c)) (𝟙 (graphAmbient ρ 0 a)))) :=
    ‹PreservesFiniteLimits (modulePullback (systemPairMap (windowRetraction ρ a b c)
      (windowSpace ρ 0 a)))›
  have : PreservesFiniteColimits (modulePullback (prod.map (sliceRetraction (familyShiftIso ρ a b
      (X : k[X]) : graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
        (Polynomial.aeval c)) (𝟙 (graphAmbient ρ 0 a)))) :=
    ‹PreservesFiniteColimits (modulePullback (systemPairMap (windowRetraction ρ a b c)
      (windowSpace ρ 0 a)))›
  refine hasCutFibre_slice (windowRetraction ρ a b c) (windowParameter ρ a b r) θ hγ e
    (fun m {F} f => bijective_comp_mapExactFunctor_transport
      (Z := (graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
      (U := graphAmbient ρ a b ⨯ graphAmbient ρ 0 a)
      (P := ((smoothExternalSystem k).tensor.obj (familyLine ρ a b)).obj (windowSpace ρ 0 a))
      (Q := ((smoothExternalSystem k).tensor.obj (windowSpace ρ a b)).obj (windowSpace ρ 0 a))
      (q := prod.map (sliceRetraction (familyShiftIso ρ a b (X : k[X]) :
        graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
          (Polynomial.aeval c)) (𝟙 (graphAmbient ρ 0 a)))
      rfl rfl HEq.rfl HEq.rfl HEq.rfl
      (fun {O} g _ => bijective_comp_mapExactFunctor_pairRetraction ρ a b c hON hMN g m) f)
    (fun m => ?_) hK
  exact bijective_comp_cut_transport
      (X := (graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
    (P := ((smoothExternalSystem k).tensor.obj (familyLine ρ a b)).obj (windowSpace ρ 0 a)) rfl
    (heq_externalProduct_ext (S := familyLine ρ a b) (T := windowSpace ρ 0 a)
      (Z := graphAmbient ρ a b ⨯ baseOver k k[X]) (V := graphAmbient ρ 0 a) rfl rfl HEq.rfl HEq.rfl)
    (heq_modulePullback_transport
      (P := ((smoothExternalSystem k).tensor.obj (familyLine ρ a b)).obj (windowSpace ρ 0 a))
      (Q := ((smoothExternalSystem k).tensor.obj (windowSpace ρ a b)).obj (windowSpace ρ 0 a))
      (Z := (graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
      (U := graphAmbient ρ a b ⨯ graphAmbient ρ 0 a) rfl rfl HEq.rfl HEq.rfl)
    HEq.rfl (bijective_comp_cut_pairRetraction ρ a b c hMN u₀ hr m)

end SatakePackage.SatakeTheory

end
