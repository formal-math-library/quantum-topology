import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowOriginExchange
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSquares
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.SliceReading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.UnitClasses

/-!
# The exchange of the slices at the origin, out of the functions of a base

At the origin the multiplication of the family of a pair exchanges the slice of the lattices of a
level with that of the pair of windows.  The exchange is stated here with the functions read in any
modules isomorphic to them and with the slices as inverse images followed by cuts, as the readings
of pairs use it.  Spaces, maps and modules are given up to equality, so that no window is unfolded
where the exchange is used.

## Main definitions

* `SatakeTheory.unitPullbackIso`: the functions as an inverse image of a module.

## Main results

* `SatakeTheory.sliceUnitClass_eq_cut`
* `SatakeTheory.exists_pairOrigin`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian MonoidalCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation HopfAlgebra LanglandsSatake SatakePackage.LanglandsSatake

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian
  HasFiniteBiproducts.of_hasFiniteProducts

section Abstract

universe w v v' u'

variable {C : Type u'} [Category.{v'} C] {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
  {F : C ⥤ D} {G : D ⥤ D} {c : ∀ K, Ext.{w} K (G.obj K) 1}
  (hc : ∀ {K K' : D} (f : K ⟶ K'), (Ext.mk₀ f).comp (c K') (zero_add 1) =
    (c K).comp (Ext.mk₀ (G.map f)) (add_zero 1))

include hc in
/-- A natural class at the values of a functor, followed by an image of a map. -/
private theorem comp_map_eq {H : C ⥤ D} (hH : H = F ⋙ G) {O : D} {X Y : C} {a : O ⟶ F.obj X}
    (f : X ⟶ Y) {x : Ext.{w} O (H.obj X) 1} (hx : x ≍ (Ext.mk₀ a).comp (c (F.obj X)) (zero_add 1))
    {y : Ext.{w} O (H.obj Y) 1} {b : O ⟶ F.obj Y} (hb : b = a ≫ F.map f)
    (hy : y ≍ (Ext.mk₀ b).comp (c (F.obj Y)) (zero_add 1)) :
    x.comp (Ext.mk₀ (H.map f)) (add_zero 1) = y := by
  subst hH hb
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hc (F.map f),
    ← Ext.comp_assoc_of_third_deg_zero]
  rfl

end Abstract

section Unit

variable {k : Type u} [Field k] [CharZero k] {Z T : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth T.hom] (p : Z ⟶ T) (s : Γ(Z.left, ⊤))
  {O : SheafOfModules.{u} (differentialOperatorSheaf T)} (f : structureModule T ≅ O)

/-- The functions of a space as the inverse image of a module isomorphic to those of its image. -/
def unitPullbackIso : structureModule Z ≅ (modulePullback p).obj O :=
  (transferPullbackEvalIso p).symm ≪≫ (modulePullback p).mapIso f

/-- The class of a slice out of the functions is a cut after an isomorphism. -/
theorem sliceUnitClass_eq_cut : sliceUnitClass p s f =
    (Ext.mk₀ (unitPullbackIso p f).hom).comp (cut s ((modulePullback p).obj O)) (zero_add 1) :=
  comp_map_eq (F := modulePullback p) (G := cutTarget s) (c := cut s) (cut_naturality s) rfl
    (a := (transferPullbackEvalIso p).inv) f.hom HEq.rfl rfl HEq.rfl

end Unit

section Slices

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] (S S₀ T T₀ : SmoothVariety k)
  {S' S₀' T' T₀' : Over (Spec (CommRingCat.of k))} (hS : S.obj = S') (hS₀ : S₀.obj = S₀')
  (hT : T.obj = T') (hT₀ : T₀.obj = T₀')
  [Smooth S'.hom] [Smooth S₀'.hom] [Smooth T'.hom] [Smooth T₀'.hom]
  (f : S' ⟶ T') (f₀ : S₀' ⟶ T₀') (ι : S₀' ⟶ S') [Smooth f.left] [IsClosedImmersion ι.left]
  [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]
  [PreservesFiniteLimits (modulePullback f₀)] [PreservesFiniteColimits (modulePullback f₀)]
  -- the retractions
  {p : T' ⟶ T₀'} {p' : S' ⟶ S₀'} (h : f ≫ p = p' ≫ f₀)
  {s : Γ(T'.left, ⊤)} {s' : Γ(S'.left, ⊤)} (hs : f.left.appTop s = s')
  [(sliceImage p s).Additive] [(sliceImage p s).Linear k]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  [(modulePullback p' ⋙ cutTarget s').Additive] [(modulePullback p' ⋙ cutTarget s').Linear k]
  [PreservesFiniteLimits (modulePullback p' ⋙ cutTarget s')]
  [PreservesFiniteColimits (modulePullback p' ⋙ cutTarget s')]
  (hpush : ∀ M, IsHolonomicDModule M →
    Nonempty ((sliceImage p' s').obj M ≅ (pushforwardDModule ι).obj M))
  (δ : ℕ) (hparts : ∀ n, ι.left ⁻¹ᵁ codimensionLocus f δ n = codimensionLocus f₀ δ n)
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀')} (hK₀ : IsHolonomicDModule K₀)
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀')}
  {ψ : ∀ n, Ext.{u} ((modulePullback f₀).obj N) K₀ n}
  (hψ : ∀ φ ∈ codimensionClasses f₀ δ N K₀,
    ∃ g : N ⟶ N, gradedPre ((modulePullback f₀).map g) ψ = φ)
  (hsurj : ∀ [(sliceImage p' s').Additive] [PreservesFiniteLimits (sliceImage p' s')]
    [PreservesFiniteColimits (sliceImage p' s')] (n : ℕ), Function.Surjective
      fun φ : Ext.{u} ((modulePullback f₀).obj N) K₀ n => φ.mapExactFunctor (sliceImage p' s'))
  {L : SheafOfModules.{u} (differentialOperatorSheaf T')} [Mono ((localisationUnit s).app L)]
  (θ₁ : (cutTarget s).obj L ≅ (sliceImage p s).obj N)
  (hcut : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule T') L n =>
    x.comp (cut s L) rfl)
  {K : SheafOfModules.{u} (differentialOperatorSheaf S')}
  {Ψ : ∀ n, Ext.{u} ((modulePullback f).obj L) K n} (hΨ : Ψ ∈ codimensionClasses f δ L K)
  (hmoved : Function.Injective fun x : ∀ n, Ext.{u} (structureModule T') L n =>
    gradedComp (gradedMap (modulePullback f) x) Ψ)
  -- the functions, read in other modules
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀')} (e₀ : structureModule T₀' ≅ O₀)
  {γ₀ : Ext.{u} (structureModule T') ((sliceImage p s).obj O₀) 1} (hγ₀ : γ₀ = sliceUnitClass p s e₀)
  (hγ : ∀ n, Function.Bijective (gysinClass (sliceImage p s) γ₀ (N := N) (m := n) rfl))
  [FiniteDimensional k (∀ n, Ext.{u} O₀ N n)]
  {O' : SheafOfModules.{u} (differentialOperatorSheaf S')}
  {O₀' : SheafOfModules.{u} (differentialOperatorSheaf S₀')} (e₀' : structureModule S₀' ≅ O₀')

include hS hS₀ hT hT₀ h hs hpush hparts hK₀ hψ hsurj θ₁ hcut hΨ hmoved hγ₀ e₀' in
omit [IsAlgClosed k] in
/-- **The exchange of the slices and the endomorphism of the fibre**, with the functions read in
other modules and the second slice as an inverse image followed by a cut. -/
theorem exists_unitExchange_of_slices (a' : O' ⟶ (modulePullback p').obj O₀') (ha' : IsIso a')
    (hγ' : ∀ n, Function.Bijective (gysinClass (modulePullback p' ⋙ cutTarget s')
      ((Ext.mk₀ a').comp (cut s' _) (zero_add 1)) (N := K₀) (m := n) rfl)) :
    ∃ θ : sliceImage p s ⋙ modulePullback f ⟶ modulePullback f₀ ⋙ modulePullback p' ⋙ cutTarget s',
      (∀ (r : O' ⟶ (modulePullback p').obj O₀') (v : O₀' ⟶ (modulePullback f₀).obj O₀),
        IsIso r → IsIso v →
        ∃ u : O' ⟶ (modulePullback f).obj (structureModule T'), IsIso u ∧
          ((Ext.mk₀ r).comp (cut s' _) (zero_add 1)).comp
              (Ext.mk₀ ((modulePullback p' ⋙ cutTarget s').map v)) (add_zero 1) =
            (Ext.mk₀ u).comp ((γ₀.mapExactFunctor (modulePullback f)).comp
              (Ext.mk₀ (θ.app O₀)) (add_zero 1)) (zero_add 1)) ∧
      ∀ b₀ : (cutTarget s').obj K ⟶ (modulePullback p' ⋙ cutTarget s').obj K₀,
        (∀ n, Function.Injective fun x : Ext.{u} O' K n =>
          x.comp ((cut s' K).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1)) →
      ∃ cls : Ext.{u} L ((sliceImage p s).obj N) 1,
        (∀ n, (Ψ n).comp ((cut s' K).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1) =
          ((cls.mapExactFunctor (modulePullback f)).comp (Ext.mk₀ (θ.app N)) (add_zero 1)).comp
            ((ψ n).mapExactFunctor (modulePullback p' ⋙ cutTarget s')) rfl) ∧
        (∃ φ : N ⟶ N, cls = ((cut s L).comp (Ext.mk₀ θ₁.hom) (add_zero 1)).comp
            (Ext.mk₀ ((sliceImage p s).map φ)) (add_zero 1)) ∧
        Function.Bijective (fibreRestrict k (sliceImage p s) hγ cls) := by
  have : (sliceImage p' s').Additive := ‹(modulePullback p' ⋙ cutTarget s').Additive›
  have : (sliceImage p' s').Linear k := ‹(modulePullback p' ⋙ cutTarget s').Linear k›
  have : PreservesFiniteLimits (sliceImage p' s') :=
    ‹PreservesFiniteLimits (modulePullback p' ⋙ cutTarget s')›
  have : PreservesFiniteColimits (sliceImage p' s') :=
    ‹PreservesFiniteColimits (modulePullback p' ⋙ cutTarget s')›
  obtain rfl := hγ₀.trans (sliceUnitClass_eq_cut p s e₀)
  exact exists_exchange_endomorphism_of_slices S S₀ T T₀ hS hS₀ hT hT₀ f f₀ ι h hs hpush δ hparts
    hK₀ hψ hsurj θ₁ hcut hΨ hmoved (unitPullbackIso p e₀).hom hγ a' hγ'
    (e₀'.symm ≪≫ unitPullbackIso f₀ e₀).hom

end Slices

section Windows

attribute [local instance] zariskiTopologyPoints smooth_graphAmbient_baseOver
  smooth_latticeAmbient_baseOver smooth_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n))

section Finite

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

include hG hγ in
/-- The classes on a bottom window out of the functions have finite dimension. -/
theorem finiteDimensional_ext_windowObj (A : ρ.SatakeCategory P) {b : ℕ}
    (hA : satakeLevel ρ P A ≤ b)
    {O₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (e₀ : structureModule (graphAmbient ρ 0 b) ≅ O₀) :
    FiniteDimensional k (∀ n, Ext.{u} O₀ (windowObj ρ P A 0 b) n) := by
  have := finite_cohomology hG P ρ γ hγ A
  have h := (hasSatakeLevel_satakeLevel ρ P A).2 b hA
  exact Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_bottomClasses ρ (bottomTheta ρ)
    (e₀.symm ≪≫ unitPullbackIso (graphLattice ρ 0 b) (Iso.refl _)).hom γ hγ A
      ((hasSatakeLevel_satakeLevel ρ P A).1.trans hA) (supportedModules_of_isSatakeModule ρ h.1)))

end Finite

section Origin

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
  -- the parameters, with the origin the only point where `r` vanishes
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] {r : R} {φ₀ : R →ₐ[k] k}
  (h0 : φ₀ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ₀)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
  {a b : ℕ} {A B : ρ.SatakeCategory P} (huniv : IsUniversalFromZero ψ A B a b)
  [Smooth (familyMult ρ a b r).left]
  -- the spaces and their maps
  {S S₀ T T₀ : Over (Spec (CommRingCat.of k))} [Smooth S.hom] [Smooth S₀.hom] [Smooth T.hom]
  [Smooth T₀.hom]
  (hS : ((graphAmbient ρ a b ⨯ baseOver k R) ⨯ graphAmbient ρ 0 a) = S)
  (hS₀ : (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a) = S₀)
  (hT : (ρ.latticeAmbient b k ⨯ baseOver k R) = T) (hT₀ : graphAmbient ρ 0 b = T₀)
  {f : S ⟶ T} (hf : familyMult ρ a b r ≍ f) {f₀ : S₀ ⟶ T₀} (hf₀ : graphComp ρ 0 a b ≍ f₀)
  {p : T ⟶ T₀} (hp : (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫ inverseLattice ρ b ≍ p)
  {p' : S ⟶ S₀} (hp' : pairRetraction ρ a b r φ₀ ≍ p')
  {s : Γ(T.left, ⊤)} (hs : parameterFunction (ρ.latticeAmbient b k) r ≍ s)
  {s' : Γ(S.left, ⊤)} (hs' : pairParameter ρ a b r ≍ s')
  [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]
  [PreservesFiniteLimits (modulePullback f₀)] [PreservesFiniteColimits (modulePullback f₀)]
  [(sliceImage p s).Additive] [(sliceImage p s).Linear k]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  [(modulePullback p' ⋙ cutTarget s').Additive] [(modulePullback p' ⋙ cutTarget s').Linear k]
  [PreservesFiniteLimits (modulePullback p' ⋙ cutTarget s')]
  [PreservesFiniteColimits (modulePullback p' ⋙ cutTarget s')]
  -- the modules of the fibre at the origin
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀)} (hK₀ : liftPair ρ P A B 0 a b ≍ K₀)
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀)} (hN : windowObj ρ P (A ⊗ B) 0 b ≍ N)
  {ψ₀ : ∀ n, Ext.{u} ((modulePullback f₀).obj N) K₀ n} (hψ₀ : ψ A B 0 a b ≍ ψ₀)
  -- the module of the family
  {L : SheafOfModules.{u} (differentialOperatorSheaf T)} [Mono ((localisationUnit s).app L)]
  (θ₀ : (cutTarget s).obj L ≅ (sliceImage p s).obj N)
  (hcut : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule T) L n =>
    x.comp (cut s L) rfl)
  {K : SheafOfModules.{u} (differentialOperatorSheaf S)}
  {Ψ : ∀ n, Ext.{u} ((modulePullback f).obj L) K n}
  (hΨ : Ψ ∈ codimensionClasses f (jetsDimension k H (2 * a)) L K)
  (hmoved : Function.Injective fun x : ∀ n, Ext.{u} (structureModule T) L n =>
    gradedComp (gradedMap (modulePullback f) x) Ψ)
  -- the functions, read in other modules
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀)} (e₀ : structureModule T₀ ≅ O₀)
  {γ₀ : Ext.{u} (structureModule T) ((sliceImage p s).obj O₀) 1} (hγ₀ : γ₀ = sliceUnitClass p s e₀)
  (hg₀ : ∀ n, Function.Bijective (gysinClass (sliceImage p s) γ₀ (N := N) (m := n) rfl))
  {O' : SheafOfModules.{u} (differentialOperatorSheaf S)}
  {O₀' : SheafOfModules.{u} (differentialOperatorSheaf S₀)} (e₀' : structureModule S₀ ≅ O₀')

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
-- the windows are compared with products of varieties by unfolding
include h0 huniq hd hG hγ huniv hS hS₀ hT hT₀ hf hf₀ hp hp' hs hs' hK₀ hN hψ₀ θ₀ hcut hΨ hmoved hγ₀
  e₀' in
/-- **The exchange of the slices at the origin** for the readings of a pair. -/
theorem exists_pairOrigin (a' : O' ⟶ (modulePullback p').obj O₀') (ha' : IsIso a')
    (hγ' : ∀ n, Function.Bijective (gysinClass (modulePullback p' ⋙ cutTarget s')
      ((Ext.mk₀ a').comp (cut s' _) (zero_add 1)) (N := K₀) (m := n) rfl)) :
    ∃ θ : sliceImage p s ⋙ modulePullback f ⟶ modulePullback f₀ ⋙ modulePullback p' ⋙ cutTarget s',
      (∀ (q : O' ⟶ (modulePullback p').obj O₀') (v : O₀' ⟶ (modulePullback f₀).obj O₀),
        IsIso q → IsIso v →
        ∃ u : O' ⟶ (modulePullback f).obj (structureModule T), IsIso u ∧
          ((Ext.mk₀ q).comp (cut s' _) (zero_add 1)).comp
              (Ext.mk₀ ((modulePullback p' ⋙ cutTarget s').map v)) (add_zero 1) =
            (Ext.mk₀ u).comp ((γ₀.mapExactFunctor (modulePullback f)).comp
              (Ext.mk₀ (θ.app O₀)) (add_zero 1)) (zero_add 1)) ∧
      ∀ q : (cutTarget s').obj K ⟶ (modulePullback p' ⋙ cutTarget s').obj K₀,
        (∀ n, Function.Injective fun x : Ext.{u} O' K n =>
          x.comp ((cut s' K).comp (Ext.mk₀ q) (add_zero 1)) (add_comm n 1)) →
      ∃ cls : Ext.{u} L ((sliceImage p s).obj N) 1,
        (∀ n, (Ψ n).comp ((cut s' K).comp (Ext.mk₀ q) (add_zero 1)) (add_comm n 1) =
          ((cls.mapExactFunctor (modulePullback f)).comp (Ext.mk₀ (θ.app N)) (add_zero 1)).comp
            ((ψ₀ n).mapExactFunctor (modulePullback p' ⋙ cutTarget s')) rfl) ∧
        (∃ φ : N ⟶ N, cls = ((cut s L).comp (Ext.mk₀ θ₀.hom) (add_zero 1)).comp
            (Ext.mk₀ ((sliceImage p s).map φ)) (add_zero 1)) ∧
        Function.Bijective (fibreRestrict k (sliceImage p s) hg₀ cls) := by
  subst hS hS₀ hT hT₀
  cases hf
  cases hf₀
  cases hp
  cases hp'
  cases hs
  cases hs'
  cases hK₀
  cases hN
  cases hψ₀
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have I := (nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))).some
  have : Smooth (graphComp ρ 0 a b).left := smooth_graphComp ρ 0 a b
  have : Smooth ((graphAmbient ρ a b ⨯ graphAmbient ρ 0 a) ⨯ baseOver k R).hom :=
    (prodVariety (prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a))
      (parameterVariety k R)).property.1
  have := isClosedImmersion_pairSlice ρ a b φ₀
  have hw := (hasSatakeLevel_satakeLevel ρ P (A ⊗ B)).2 b
    (huniv.level_tensor.trans (Nat.sub_le b 0))
  have hA := (hasSatakeLevel_satakeLevel ρ P A).2 b (huniv.level_left.trans (Nat.sub_le b a))
  have hB := (hasSatakeLevel_satakeLevel ρ P B).2 a (huniv.level_right.trans (Nat.sub_le a 0))
  have hK₀ : IsHolonomicDModule (liftPair ρ P A B 0 a b) :=
    isHolonomicDModule_externalProduct ‹_› (isHolonomicDModule_graphLift ρ hA.1.1)
      (isHolonomicDModule_graphLift ρ hB.1.1)
  have hsq : familyMult ρ a b r ≫
      ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫ inverseLattice ρ b) =
      pairRetraction ρ a b r φ₀ ≫ graphComp ρ 0 a b :=
    (familyMult_inverseLattice ρ a b r φ₀).trans
      (congrArg (_ ≫ ·) (windowMultAt_eq_graphComp ρ a b r φ₀ h0))
  have := finiteDimensional_ext_windowObj ρ hγ hG (A ⊗ B)
    (huniv.level_tensor.trans (Nat.sub_le b 0)) e₀
  exact exists_unitExchange_of_slices
    (prodVariety (prodVariety (graphVariety ρ a b) (parameterVariety k R)) (graphVariety ρ 0 a))
    (prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a))
    (prodVariety (ambientVariety ρ b) (parameterVariety k R)) (graphVariety ρ 0 b)
    (S' := (graphAmbient ρ a b ⨯ baseOver k R) ⨯ graphAmbient ρ 0 a)
    (S₀' := graphAmbient ρ a b ⨯ graphAmbient ρ 0 a)
    (T' := ρ.latticeAmbient b k ⨯ baseOver k R) (T₀' := graphAmbient ρ 0 b)
    (N := windowObj ρ P (A ⊗ B) 0 b) rfl rfl rfl rfl (familyMult ρ a b r) (graphComp ρ 0 a b)
    (pairSlice ρ a b φ₀) hsq (familyMult_appTop_parameterFunction ρ a b r r)
    (fun M hM => nonempty_sliceImage_pairSlice_iso_pushforward ρ a b r φ₀ I h0 huniq hd hM)
    (jetsDimension k H (2 * a))
    (fun n => preimage_codimensionLocus_familyMult_graphComp ρ a b r φ₀ hd h0 _ n) hK₀
    (fun φ hφ => ((huniv.bijOn _ hw.1).2.2 hφ).imp' (fun g => (graphLift ρ 0 b).map g)
      fun g hg => hg.2)
    (fun n => surjective_mapExactFunctor_graphComp ρ r φ₀ h0 huniq hd
      (isHolonomicDModule_graphLift ρ hw.1.1) hK₀ n)
    θ₀ hcut hΨ hmoved e₀ hγ₀ hg₀ e₀' a' ha' hγ'

end Origin

end Windows

end SatakePackage.SatakeTheory

end
