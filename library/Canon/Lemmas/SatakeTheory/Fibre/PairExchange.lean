/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.WindowOriginExchange
import Canon.Lemmas.LanglandsSatake.Fibre.WindowPairFamily
import Canon.Lemmas.LanglandsSatake.Fibre.WindowPsi
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.PairData.Fibres

/-!
# The exchange at the origin in the family of a product on windows

A fibre of the family of pairs whose classes are cuts followed by isomorphisms gives a source
with bijective Gysin maps, and following by the cut and any isomorphism is injective there.  So
the exchange of the slices at the origin applies: it supplies the transformation of the family
of a product together with its relations at the first point, the exchange of the sources and
the class that the moved classes read at the origin.

## Main results

* `SatakeTheory.exists_gysin_of_hasCutFibre`
* `SatakeTheory.exists_exchange_smoothSpaces`
* `SatakeTheory.exists_pairFamilyExchange`
-/

noncomputable section

universe t w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsSatake

namespace SatakeTheory

section Generic

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] {k : Type t} [Field k] [∀ P, Linear k (M P)]

/-- A fibre of the family of pairs by cuts gives a source with bijective Gysin maps, and following
by the cut and an isomorphism into the slice of the products is injective. -/
theorem exists_gysin_of_hasCutFibre {T T' Y : V} {X X' : M T} {Z Z' : M T'}
    {P : FactorFibre.{t, w} k X X' Z Z'} {Q Q' : M Y}
    {G : M ((E.tensor.obj T').obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
    {G' : M ((E.tensor.obj T).obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
    [(G ⋙ G').Additive] [PreservesFiniteLimits (G ⋙ G')] [PreservesFiniteColimits (G ⋙ G')]
    {c : ∀ R, Ext.{w} R (G'.obj R) 1}
    (h : PairingWindows.HasCutFibre (Q := Q) (Q' := Q') (G := G) P c) :
    (∃ r : ((E.ext T Y).obj X).obj Q ⟶ G.obj (((E.ext T' Y).obj Z).obj Q), IsIso r ∧
      ∀ n, Function.Bijective (gysinClass (G ⋙ G') ((Ext.mk₀ r).comp (c _) (zero_add 1))
        (N := ((E.ext T' Y).obj Z').obj Q') (m := n) rfl)) ∧
    ∀ b₀ : G'.obj (((E.ext T Y).obj X').obj Q') ⟶ (G ⋙ G').obj (((E.ext T' Y).obj Z').obj Q'),
      IsIso b₀ → ∀ n, Function.Injective
        fun x : Ext.{w} (((E.ext T Y).obj X).obj Q) (((E.ext T Y).obj X').obj Q') n =>
          x.comp ((c _).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1) := by
  obtain ⟨P', hpush, hinj, ⟨r, hr, hγ⟩, b, hb, hcls⟩ := h
  have key : ∀ (F : M ((E.tensor.obj T').obj Y) ⥤ M ((E.tensor.obj T).obj Y))
      [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F], F = G ⋙ G' →
      ∀ (g : Ext.{w} (((E.ext T Y).obj X).obj Q) (F.obj (((E.ext T' Y).obj Z).obj Q)) 1)
        (g' : Ext.{w} (((E.ext T Y).obj X').obj Q') (F.obj (((E.ext T' Y).obj Z').obj Q')) 1),
        HEq g ((Ext.mk₀ r).comp (c _) (zero_add 1)) →
        HEq g' ((c _).comp (Ext.mk₀ b) (add_zero 1)) →
        (∀ n, Function.Bijective (gysinClass F g (N := ((E.ext T' Y).obj Z').obj Q') (m := n)
          rfl)) →
        (∀ n, Function.Injective
          fun x : Ext.{w} (((E.ext T Y).obj X).obj Q) (((E.ext T Y).obj X').obj Q') n =>
            x.comp g' (add_comm n 1)) →
        (∀ n, Function.Bijective (gysinClass (G ⋙ G') ((Ext.mk₀ r).comp (c _) (zero_add 1))
          (N := ((E.ext T' Y).obj Z').obj Q') (m := n) rfl)) ∧
        ∀ n, Function.Injective
          fun x : Ext.{w} (((E.ext T Y).obj X).obj Q) (((E.ext T Y).obj X').obj Q') n =>
            x.comp ((c _).comp (Ext.mk₀ b) (add_zero 1)) (add_comm n 1) := by
    intro F _ _ _ hF g g' hg hg' h₁ h₂
    subst hF
    obtain rfl := eq_of_heq hg
    obtain rfl := eq_of_heq hg'
    exact ⟨h₁, h₂⟩
  obtain ⟨h₁, h₂⟩ := key P'.push hpush _ _ hγ hcls P'.gysin_bijective hinj
  refine ⟨⟨r, hr, h₁⟩, fun b₀ hb₀ n x y hxy => h₂ n ?_⟩
  have e : (Ext.mk₀ b₀).comp (Ext.mk₀ (inv b₀ ≫ b)) (add_zero 0) = Ext.mk₀ b := by
    rw [Ext.mk₀_comp_mk₀, IsIso.hom_inv_id_assoc]
  have := congrArg (fun z => z.comp (Ext.mk₀ (inv b₀ ≫ b)) (add_zero _)) hxy
  simpa only [Ext.comp_assoc_of_third_deg_zero, e] using this

end Generic

section System

open AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  ClassicalLanglands.ProperComparison

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- The endomorphisms inducing the classes by codimension, read on smooth spaces equal to the
varieties. -/
theorem exists_gradedPre_map_transport {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] {P Q : SmoothSpace k} (hX : X = P.toOver) (hY : Y = Q.toOver) {f : X ⟶ Y}
    {g : P ⟶ Q} (hf : HEq f g.map) (δ : ℕ)
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {N' : Q.Modules} (hN : HEq N N')
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} {K' : P.Modules} (hK : HEq K K')
    {ψ : ∀ n, Ext.{u} ((modulePullback f).obj N) K n}
    {ψ' : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull g).obj N') K' n} (hψ : HEq ψ ψ')
    (h : ∀ φ ∈ codimensionClasses f δ N K,
      ∃ e : N ⟶ N, gradedPre ((modulePullback f).map e) ψ = φ) :
    ∀ φ ∈ codimensionClasses g.map δ N' K',
      ∃ e : N' ⟶ N', gradedPre (((smoothPullbackSystem k).pull g).map e) ψ' = φ := by
  subst hX hY
  cases hf; cases hN; cases hK
  obtain rfl := eq_of_heq hψ
  exact h

omit [IsAlgClosed k] [CharZero k] in
/-- The surjectivity of slice images on classes out of inverse images, read on smooth spaces equal
to the varieties. -/
theorem surjective_mapExactFunctor_transport {X' X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X'.hom] [Smooth X.hom] [Smooth Y.hom] {P' P Q : SmoothSpace k} (hX' : X' = P'.toOver)
    (hX : X = P.toOver) (hY : Y = Q.toOver) {g : X ⟶ Y} {g' : P.toOver ⟶ Q.toOver}
    (hg : HEq g g') {p : X' ⟶ X} {p' : P'.toOver ⟶ P.toOver} (hp : HEq p p')
    {s : Γ(X'.left, ⊤)} {s' : Γ(P'.toOver.left, ⊤)} (hs : HEq s s')
    [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
    [PreservesFiniteColimits (sliceImage p s)] [(sliceImage p' s').Additive]
    [PreservesFiniteLimits (sliceImage p' s')] [PreservesFiniteColimits (sliceImage p' s')]
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {N' : Q.Modules} (hN : HEq N N')
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} {K' : P.Modules} (hK : HEq K K')
    (h : ∀ n, Function.Surjective fun φ : Ext.{u} ((modulePullback g).obj N) K n =>
      φ.mapExactFunctor (sliceImage p s)) :
    ∀ n, Function.Surjective fun φ : Ext.{u} ((modulePullback g').obj N') K' n =>
      φ.mapExactFunctor (sliceImage p' s') := by
  subst hX' hX hY
  cases hg; cases hp; cases hs; cases hN; cases hK
  exact h

variable (S S₀ V V₀ : SmoothVariety k) {P' P T T₀ : SmoothSpace k}
  (hS : S.obj = P'.toOver)
  (hS₀ : S₀.obj = P.toOver)
  (hV : V.obj = T.toOver) (hV₀ : V₀.obj = T₀.toOver)
  (f : P' ⟶ T)
  (f₀ : P ⟶ T₀)
  (ι : P.toOver ⟶
    P'.toOver) [IsClosedImmersion ι.left]
  {p : T.toOver ⟶ T₀.toOver} {q : P'.toOver ⟶ P.toOver}
  (h : f.map ≫ p = q ≫ f₀.map)
  {s : Γ(T.toOver.left, ⊤)} {t : Γ(P'.toOver.left, ⊤)}
  (hs : f.map.left.appTop s = t)
  [(sliceImage p s).Additive] [(sliceImage p s).Linear k]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  [(sliceImage q t).Additive]
  [(sliceImage q t).Linear k]
  [PreservesFiniteLimits (sliceImage q t)]
  [PreservesFiniteColimits (sliceImage q t)]
  [(modulePullback q ⋙ cutTarget t).Additive]
  [PreservesFiniteLimits
    (modulePullback q ⋙ cutTarget t)]
  [PreservesFiniteColimits
    (modulePullback q ⋙ cutTarget t)]
  (hpush : ∀ M, IsHolonomicDModule M → Nonempty
    ((sliceImage q t).obj M ≅
      (pushforwardDModule ι).obj M))
  (δ : ℕ) (hparts : ∀ n, ι.left ⁻¹ᵁ codimensionLocus f.map δ n = codimensionLocus f₀.map δ n)
  {K₀ : P.Modules} (hK₀ : IsHolonomicDModule K₀)
  {N : T₀.Modules} {ψ : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull f₀).obj N) K₀ n}
  (hψ : ∀ φ ∈ codimensionClasses f₀.map δ N K₀,
    ∃ g : N ⟶ N, gradedPre (((smoothPullbackSystem k).pull f₀).map g) ψ = φ)
  (hsurj : ∀ n, Function.Surjective fun φ : Ext.{u} ((modulePullback f₀.map).obj N) K₀ n =>
    φ.mapExactFunctor (sliceImage q t))
  {L : T.Modules} [Mono ((localisationUnit s).app L)]
  (θ₁ : (cutTarget s).obj L ≅ (sliceImage p s).obj N)
  (hcut : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule _) L n =>
    x.comp (cut s L) rfl)
  {K : P'.Modules}
  {Ψ : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull f).obj L) K n}
  (hΨ : Ψ ∈ codimensionClasses f.map δ L K)
  (hmoved : Function.Injective fun x : ∀ n, Ext.{u} (structureModule _) L n =>
    gradedComp (gradedMap ((smoothPullbackSystem k).pull f) x) Ψ)
  {O₀ : T₀.Modules} (γ : Ext.{u} (structureModule T.toOver) ((sliceImage p s).obj O₀) 1)
  (a₁ : structureModule T.toOver ⟶ (modulePullback p).obj O₀) [IsIso a₁]
  (hγ₁ : γ = (Ext.mk₀ a₁).comp (cut s _) (zero_add 1))
  (hγ : ∀ n, Function.Bijective (gysinClass (sliceImage p s) γ (N := N) (m := n) rfl))
  [FiniteDimensional k (∀ n, Ext.{u} O₀ N n)]
  {O' : P'.Modules}
  {O₀' : P.Modules}
  (a' : O' ⟶ (modulePullback q).obj O₀') [IsIso a']
  (hγ' : ∀ n, Function.Bijective (gysinClass
    (modulePullback q ⋙ cutTarget t)
    ((Ext.mk₀ a').comp (cut _ _) (zero_add 1)) (N := K₀) (m := n) rfl))
  (v₀ : O₀' ⟶ ((smoothPullbackSystem k).pull f₀).obj O₀) [IsIso v₀]

set_option maxHeartbeats 1600000 in
set_option linter.unusedSectionVars false in
-- the linter does not finish on the proof term
include hS hS₀ hV hV₀ h hs hpush hparts hK₀ hψ hsurj hcut hΨ hmoved hγ₁ hγ hγ' v₀ in
omit [IsAlgClosed k] in
/-- **The exchange at the origin on smooth spaces.** -/
theorem exists_exchange_smoothSpaces :
    ∃ θ : sliceImage p s ⋙ (smoothPullbackSystem k).pull f ⟶
      (smoothPullbackSystem k).pull f₀ ⋙
        modulePullback q ⋙ cutTarget t,
      (∀ (r : O' ⟶ (modulePullback q).obj O₀')
        (v : O₀' ⟶ ((smoothPullbackSystem k).pull f₀).obj O₀), IsIso r → IsIso v →
        ∃ u : O' ⟶ ((smoothPullbackSystem k).pull f).obj (structureModule T.toOver), IsIso u ∧
          ((Ext.mk₀ r).comp (cut _ _) (zero_add 1)).comp
              (Ext.mk₀ ((modulePullback q ⋙
                cutTarget t).map v)) (add_zero 1) =
            (Ext.mk₀ u).comp ((γ.mapExactFunctor ((smoothPullbackSystem k).pull f)).comp
              (Ext.mk₀ (θ.app O₀)) (add_zero 1)) (zero_add 1)) ∧
      ∀ b₀ : (cutTarget t).obj K ⟶
          (modulePullback q ⋙ cutTarget t).obj K₀,
        (∀ n, Function.Injective fun x : Ext.{u} O' K n =>
          x.comp ((cut _ _).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1)) →
      ∃ cls : Ext.{u} L ((sliceImage p s).obj N) 1,
        (∃ φ : N ⟶ N, cls = ((cut s L).comp (Ext.mk₀ θ₁.hom) (add_zero 1)).comp
            (Ext.mk₀ ((sliceImage p s).map φ)) (add_zero 1)) ∧
        (∀ n, (Ψ n).comp ((cut _ _).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1) =
          ((cls.mapExactFunctor ((smoothPullbackSystem k).pull f)).comp
            (Ext.mk₀ (θ.app N)) (add_zero 1)).comp
            ((ψ n).mapExactFunctor
              (modulePullback q ⋙ cutTarget t)) rfl) ∧
        Function.Bijective (fibreRestrict k (sliceImage p s) hγ cls) := by
  subst hγ₁
  have : PreservesFiniteLimits (modulePullback f.map) :=
    SmoothSpace.preservesFiniteLimits_pullback f
  have : PreservesFiniteColimits (modulePullback f.map) :=
    SmoothSpace.preservesFiniteColimits_pullback f
  have : PreservesFiniteLimits (modulePullback f₀.map) :=
    SmoothSpace.preservesFiniteLimits_pullback f₀
  have : PreservesFiniteColimits (modulePullback f₀.map) :=
    SmoothSpace.preservesFiniteColimits_pullback f₀
  let v₁ : O₀' ⟶ (modulePullback f₀.map).obj O₀ := v₀
  have : IsIso v₁ := ‹IsIso v₀›
  have hγs : ∀ n, Function.Bijective (gysinClass
      (sliceImage q t)
      ((Ext.mk₀ a').comp (cut _ _) (zero_add 1)) (N := K₀) (m := n) rfl) := hγ'
  have key := exists_exchange_endomorphism_of_slices S S₀ V V₀ hS hS₀ hV hV₀ f.map f₀.map ι h hs
    hpush δ hparts hK₀ (N := N) (ψ := ψ) hψ hsurj θ₁ hcut (K := K) (Ψ := Ψ) hΨ hmoved a₁ hγ
    (O' := O') (O₀' := O₀') a' hγs v₁
  refine key.elim fun θ hθ => ⟨θ, ?_, ?_⟩
  · intro r v hr hv
    refine (hθ.1 r v hr hv).elim fun u hu => ⟨u, hu.1, ?_⟩
    exact hu.2
  · intro b₀ hb
    exact (hθ.2 b₀ hb).elim fun cls hc => ⟨cls, hc.2.1, hc.1, hc.2.2⟩

end System

section Windows

open AlgebraicGeometry MonoidalCategory DerivedGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra ClassicalLanglands.ProperComparison
open scoped Polynomial
open Polynomial (X)

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints SheafOfModules.hasExt
  SheafOfModules.isGrothendieckAbelian smooth_line smooth_graphAmbient
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_prod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [Algebra.Smooth k k[X]]
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {B : BorelTorus k H Λ} {ρ : MatrixRealisation k H} [MonoidalCategory (ρ.SatakeCategory B)]

omit [Algebra.Smooth k H] [Algebra.Smooth k k[X]] in
/-- The product of two objects on windows, in the system of smooth spaces. -/
theorem liftPair_heq (ρ : MatrixRealisation k H) (B : BorelTorus k H Λ)
    (A C : ρ.SatakeCategory B) (a b : ℕ) :
    HEq (liftPair ρ B A C 0 a b)
      ((((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj
        (windowObj ρ B A a b)).obj (windowObj ρ B C 0 a)) :=
  obj_obj_heq (modules_tensor_windowSpace ρ 0 a b) HEq.rfl (ext_windowSpace_heq ρ 0 a b).symm _ _

variable {ψ : ∀ (A C : ρ.SatakeCategory B) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ C).obj c))) (liftPair ρ B A C a b c) n}
  {psi : PairingWindows.PsiFamily (systemMult ρ) (windowObj ρ B)}
  {Nsys : AssociatorSystem (smoothExternalSystem k)} {U : PointProducts Nsys}
  {A C : ρ.SatakeCategory B} {a b : ℕ} (huniv : IsUniversalFromZero ψ A C a b)
  (hpsi : HEq (psi A C 0 a b) (ψ A C 0 a b))
  [(sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X]))).Additive]
  [(sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X]))).Linear k]
  [PreservesFiniteLimits (sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X])))]
  [PreservesFiniteColimits (sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X])))]
  [(modulePullback (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a)) ⋙
    cutTarget (systemPairFunction (windowParameter ρ a b (X : k[X]))
      (windowSpace ρ 0 a))).Additive]
  [PreservesFiniteLimits
    (modulePullback (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a)) ⋙
      cutTarget (systemPairFunction (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a)))]
  [PreservesFiniteColimits
    (modulePullback (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a)) ⋙
      cutTarget (systemPairFunction (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a)))]
  {K : (familyLine ρ a b).Modules}
  {P₀ : FactorFibre.{u, u} k (structureModule (familyLine ρ a b).toOver) K
    (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ a b))).obj U.O)
    (windowObj ρ B A a b)}
  (hfib : PairingWindows.HasCutFibre (E := smoothExternalSystem k) P₀
    (Y := windowSpace ρ 0 a)
    (Q := ((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 a))).obj U.O)
    (Q' := windowObj ρ B C 0 a)
    (G := modulePullback (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a)))
    (G' := cutTarget (systemPairFunction (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a)))
    (fun R => cut _ R))
  {L : (latticeLine (k := k) ρ b).Modules}
  [Mono ((localisationUnit (latticeParameter ρ b (X : k[X]))).app L)]
  (θ₁ : (cutTarget (latticeParameter ρ b (X : k[X]))).obj L ≅
    (sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X]))).obj
      (windowObj ρ B (A ⊗ C) 0 b))
  (hcut : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule _) L n =>
    x.comp (cut (latticeParameter ρ b (X : k[X])) L) rfl)
  {Ψ : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull (familyMultiplication ρ a b)).obj L)
    ((((smoothExternalSystem k).ext (familyLine ρ a b) (windowSpace ρ 0 a)).obj K).obj
      (windowObj ρ B C 0 a)) n}
  (hΨ : Ψ ∈ codimensionClasses (familyMult ρ a b (X : k[X])) (jetsDimension k H (2 * a)) L
    ((((smoothExternalSystem k).ext (familyLine ρ a b) (windowSpace ρ 0 a)).obj K).obj
      (windowObj ρ B C 0 a)))
  (hmoved : Function.Injective fun x : ∀ m, Ext.{u} (structureModule _) L m =>
    gradedComp (gradedMap ((smoothPullbackSystem k).pull (familyMultiplication ρ a b)) x) Ψ)
  (γ : Ext.{u} (structureModule (latticeLine (k := k) ρ b).toOver)
    ((sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X]))).obj
      (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 b))).obj U.O)) 1)
  (a₁ : structureModule (latticeLine (k := k) ρ b).toOver ⟶
    (modulePullback (latticeRetraction ρ b)).obj
      (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 b))).obj U.O)) [IsIso a₁]
  (hγ₁ : γ = (Ext.mk₀ a₁).comp (cut (latticeParameter ρ b (X : k[X])) _) (zero_add 1))
  (hγ : ∀ n, Function.Bijective (gysinClass
    (sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X]))) γ
      (N := windowObj ρ B (A ⊗ C) 0 b) (m := n) rfl))
  [FiniteDimensional k (∀ n, Ext.{u}
    (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 b))).obj U.O)
    (windowObj ρ B (A ⊗ C) 0 b) n)]
  (v₀ : (((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj
      (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ a b))).obj U.O)).obj
        (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 a))).obj U.O) ⟶
    ((smoothPullbackSystem k).pull (systemMult ρ 0 a b)).obj
      (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 b))).obj U.O)) [IsIso v₀]

set_option maxHeartbeats 1600000 in
-- the windows of the system are compared with those of varieties by unfolding
set_option linter.unusedSectionVars false in
-- as above
include huniv hpsi hfib hcut hΨ hmoved hγ₁ hγ v₀ in
/-- **The exchange at the origin in the family of a product on windows**: a transformation of the
slices along which the sources exchange and the moved classes read, at the origin, the pairing
followed by one class with bijective restriction. -/
theorem exists_pairFamilyExchange :
    ∃ θ : sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X])) ⋙
        (smoothPullbackSystem k).pull (familyMultiplication ρ a b) ⟶
      (smoothPullbackSystem k).pull (systemMult ρ 0 a b) ⋙
        modulePullback (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a)) ⋙
          cutTarget (systemPairFunction (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a)),
      (∀ (r : (((smoothExternalSystem k).ext (familyLine ρ a b) (windowSpace ρ 0 a)).obj
            (structureModule (familyLine ρ a b).toOver)).obj
              (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 a))).obj U.O) ⟶
          (modulePullback (systemPairMap (windowRetraction ρ a b (0 : k))
            (windowSpace ρ 0 a))).obj
            ((((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj
              (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ a b))).obj U.O)).obj
                (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 a))).obj U.O)))
        (v : (((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj
            (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ a b))).obj U.O)).obj
              (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 a))).obj U.O) ⟶
          ((smoothPullbackSystem k).pull (systemMult ρ 0 a b)).obj
            (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 b))).obj U.O)),
        IsIso r → IsIso v →
        ∃ u : (((smoothExternalSystem k).ext (familyLine ρ a b) (windowSpace ρ 0 a)).obj
            (structureModule (familyLine ρ a b).toOver)).obj
              (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 a))).obj U.O) ⟶
          ((smoothPullbackSystem k).pull (familyMultiplication ρ a b)).obj
            (structureModule (latticeLine (k := k) ρ b).toOver), IsIso u ∧
          ((Ext.mk₀ r).comp (cut _ _) (zero_add 1)).comp
              (Ext.mk₀ ((modulePullback (systemPairMap (windowRetraction ρ a b (0 : k))
                (windowSpace ρ 0 a)) ⋙ cutTarget (systemPairFunction
                  (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a))).map v)) (add_zero 1) =
            (Ext.mk₀ u).comp ((γ.mapExactFunctor
              ((smoothPullbackSystem k).pull (familyMultiplication ρ a b))).comp
                (Ext.mk₀ (θ.app _)) (add_zero 1)) (zero_add 1)) ∧
      ∀ r : (cutTarget (systemPairFunction (windowParameter ρ a b (X : k[X]))
            (windowSpace ρ 0 a))).obj
            ((((smoothExternalSystem k).ext (familyLine ρ a b) (windowSpace ρ 0 a)).obj K).obj
              (windowObj ρ B C 0 a)) ⟶
          (modulePullback (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a)) ⋙
            cutTarget (systemPairFunction (windowParameter ρ a b (X : k[X]))
              (windowSpace ρ 0 a))).obj
            ((((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj
              (windowObj ρ B A a b)).obj (windowObj ρ B C 0 a)),
        IsIso r → ∃ cls : Ext.{u} L ((sliceImage (latticeRetraction ρ b)
            (latticeParameter ρ b (X : k[X]))).obj (windowObj ρ B (A ⊗ C) 0 b)) 1,
          (∃ φ : windowObj ρ B (A ⊗ C) 0 b ⟶ windowObj ρ B (A ⊗ C) 0 b,
            cls = ((cut (latticeParameter ρ b (X : k[X])) L).comp
              (Ext.mk₀ θ₁.hom) (add_zero 1)).comp
              (Ext.mk₀ ((sliceImage (latticeRetraction ρ b)
                (latticeParameter ρ b (X : k[X]))).map φ)) (add_zero 1)) ∧
          (∀ n, (Ψ n).comp ((cut _ _).comp (Ext.mk₀ r) (add_zero 1)) (add_comm n 1) =
            ((cls.mapExactFunctor
              ((smoothPullbackSystem k).pull (familyMultiplication ρ a b))).comp
                (Ext.mk₀ (θ.app _)) (add_zero 1)).comp
              ((psi A C 0 a b n).mapExactFunctor
                (modulePullback (systemPairMap (windowRetraction ρ a b (0 : k))
                  (windowSpace ρ 0 a)) ⋙ cutTarget (systemPairFunction
                    (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a)))) rfl) ∧
          Function.Bijective (fibreRestrict k (sliceImage (latticeRetraction ρ b)
            (latticeParameter ρ b (X : k[X]))) hγ cls) := by
  have hh := exists_gysin_of_hasCutFibre (E := smoothExternalSystem k) (k := k)
    (G := modulePullback (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a)))
    (G' := cutTarget (systemPairFunction (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a)))
    hfib
  have : Smooth ((graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
    (((smoothExternalSystem k).tensor.obj (familyLine ρ a b)).obj (windowSpace ρ 0 a)).smooth
  have : Smooth (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a).hom :=
    (((smoothExternalSystem k).tensor.obj (windowSpace ρ a b)).obj (windowSpace ρ 0 a)).smooth
  have : Smooth ((graphAmbient ρ a b ⨯ graphAmbient ρ 0 a) ⨯ baseOver k k[X]).hom :=
    (prodVariety (prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a))
      (parameterVariety k k[X])).property.1
  have : Smooth (familyMult ρ a b (X : k[X])).left := smooth_familyMult ρ a b (X : k[X])
  have : Smooth (graphComp ρ 0 a b).left := smooth_graphComp ρ 0 a b
  have h0 : (Polynomial.aeval (0 : k)) (X : k[X]) = 0 := Polynomial.aeval_X (0 : k)
  have huniq : ∀ φ' : k[X] →ₐ[k] k, φ' X = 0 → φ' = Polynomial.aeval (0 : k) :=
    fun φ' h => Polynomial.algHom_ext (h.trans h0.symm)
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  refine (nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))).elim fun I => ?_
  have he := exact_sliceImage_pairSlice ρ a b (X : k[X])
    (Polynomial.aeval (0 : k)) (r := (X : k[X]))
  have := he.1
  have := he.2.1
  have := he.2.2.1
  have := he.2.2.2
  have : (sliceImage (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a))
      (systemPairFunction (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a))).Linear k :=
    he.2.2.2
  have : (sliceImage (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a))
      (systemPairFunction (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a))).Additive :=
    he.2.2.1
  have : PreservesFiniteLimits (sliceImage
      (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a))
      (systemPairFunction (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a))) :=
    he.1
  have : PreservesFiniteColimits (sliceImage
      (systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a))
      (systemPairFunction (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a))) :=
    he.2.1
  let ι : (((smoothExternalSystem k).tensor.obj (windowSpace ρ a b)).obj
      (windowSpace ρ 0 a)).toOver ⟶
        (((smoothExternalSystem k).tensor.obj (familyLine ρ a b)).obj (windowSpace ρ 0 a)).toOver :=
    pairSlice ρ a b (Polynomial.aeval (0 : k))
  have : IsClosedImmersion ι.left := isClosedImmersion_pairSlice ρ a b _
  have hw := (hasSatakeLevel_satakeLevel ρ B (A ⊗ C)).2 b
    (huniv.level_tensor.trans (Nat.sub_le b 0))
  have hA := (hasSatakeLevel_satakeLevel ρ B A).2 b (huniv.level_left.trans (Nat.sub_le b a))
  have hC := (hasSatakeLevel_satakeLevel ρ B C).2 a (huniv.level_right.trans (Nat.sub_le a 0))
  have hK₀ := isHolonomicDModule_systemExt (S := windowSpace ρ a b) (T := windowSpace ρ 0 a)
    (O := windowObj ρ B A a b) (Q := windowObj ρ B C 0 a)
    (isHolonomicDModule_graphLift ρ hA.1.1) (isHolonomicDModule_graphLift ρ hC.1.1)
  have hψ := exists_gradedPre_map_transport
    (P := ((smoothExternalSystem k).tensor.obj (windowSpace ρ a b)).obj (windowSpace ρ 0 a))
    (Q := windowSpace ρ 0 b) (g := systemMult ρ 0 a b) rfl rfl (f := graphComp ρ 0 a b) HEq.rfl
    (jetsDimension k H (2 * a)) (N := windowObj ρ B (A ⊗ C) 0 b)
    (N' := windowObj ρ B (A ⊗ C) 0 b) HEq.rfl
    (K := liftPair ρ B A C 0 a b)
    (K' := (((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj
      (windowObj ρ B A a b)).obj (windowObj ρ B C 0 a))
    (liftPair_heq ρ B A C a b) (ψ := ψ A C 0 a b) (ψ' := psi A C 0 a b) hpsi.symm
    (fun φ hφ => ((huniv.bijOn _ hw.1).2.2 hφ).imp' (fun g => (graphLift ρ 0 b).map g)
      fun g hg => hg.2)
  refine hh.1.elim fun a' h' => ?_
  have : IsIso a' := h'.1
  have key := exists_exchange_smoothSpaces (k := k)
    (prodVariety (prodVariety (graphVariety ρ a b) (parameterVariety k k[X])) (graphVariety ρ 0 a))
    (prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a))
    (prodVariety (ambientVariety ρ b) (parameterVariety k k[X])) (graphVariety ρ 0 b)
    (P' := ((smoothExternalSystem k).tensor.obj (familyLine ρ a b)).obj (windowSpace ρ 0 a))
    (P := ((smoothExternalSystem k).tensor.obj (windowSpace ρ a b)).obj (windowSpace ρ 0 a))
    (T := latticeLine ρ b) (T₀ := windowSpace ρ 0 b) rfl rfl rfl rfl
    (familyMultiplication ρ a b) (systemMult ρ 0 a b)
    ι
    (p := latticeRetraction ρ b)
    (q := systemPairMap (windowRetraction ρ a b (0 : k)) (windowSpace ρ 0 a))
    (s := latticeParameter ρ b (X : k[X]))
    (t := systemPairFunction (windowParameter ρ a b (X : k[X])) (windowSpace ρ 0 a))
    ((familyMult_inverseLattice ρ a b (X : k[X]) (Polynomial.aeval (0 : k))).trans
      (congrArg (_ ≫ ·) (windowMultAt_eq_graphComp ρ a b (X : k[X]) _ h0)))
    (familyMult_appTop_parameterFunction ρ a b (X : k[X]) (X : k[X]))
    (fun M hM => nonempty_sliceImage_pairSlice_iso_pushforward ρ a b (X : k[X])
      (Polynomial.aeval (0 : k)) I h0 huniq (smoothOfRelativeDimension_line k) hM)
    (jetsDimension k H (2 * a))
    (fun n => preimage_codimensionLocus_familyMult_graphComp ρ a b (X : k[X])
      (Polynomial.aeval (0 : k)) (smoothOfRelativeDimension_line k) h0 _ n)
    hK₀ (N := windowObj ρ B (A ⊗ C) 0 b) (ψ := psi A C 0 a b) hψ
    (surjective_mapExactFunctor_transport
      (P' := ((smoothExternalSystem k).tensor.obj (familyLine ρ a b)).obj (windowSpace ρ 0 a))
      (P := ((smoothExternalSystem k).tensor.obj (windowSpace ρ a b)).obj (windowSpace ρ 0 a))
      (Q := windowSpace ρ 0 b) rfl rfl rfl (g := graphComp ρ 0 a b)
      (g' := (systemMult ρ 0 a b).map) HEq.rfl
      (p := pairRetraction ρ a b (X : k[X]) (Polynomial.aeval (0 : k))) HEq.rfl
      (s := pairParameter ρ a b (X : k[X])) HEq.rfl
      (N := windowObj ρ B (A ⊗ C) 0 b) HEq.rfl
      (K' := (((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj
        (windowObj ρ B A a b)).obj (windowObj ρ B C 0 a)) HEq.rfl
      (surjective_mapExactFunctor_graphComp ρ (X : k[X]) (Polynomial.aeval (0 : k)) h0 huniq
        (smoothOfRelativeDimension_line k) (isHolonomicDModule_graphLift ρ hw.1.1) hK₀))
    θ₁ hcut (Ψ := Ψ) hΨ hmoved γ a₁ hγ₁ hγ a' h'.2 v₀
  exact key.elim fun θ hθ => ⟨θ, hθ.1, fun r hr => hθ.2 r fun n => hh.2 r hr n⟩

end Windows

end SatakeTheory

end
