import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FactorRestriction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairSliceFacts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductFactorFibre

/-!
# The exchange of the slices at the origin on windows

Let a map of families commute with retractions onto the fibres at a slice.  A family of classes by
codimension that moves injectively restricts through the cut of its source followed by one
endomorphism of the module of the fibre, and the exchange of the slice images carries the class of
the one source to that of the other.  On windows the multiplication of the family is such a map
over the composition of graphs, and the universality of the pairing gives the endomorphism.

## Main results

* `LanglandsSatake.exists_exchange_endomorphism_of_slices`
* `LanglandsSatake.surjective_mapExactFunctor_graphComp`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison CategoryTheory.Abelian

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  HasFiniteBiproducts.of_hasFiniteProducts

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
  [(sliceImage p' s').Additive] [(sliceImage p' s').Linear k]
  [PreservesFiniteLimits (sliceImage p' s')] [PreservesFiniteColimits (sliceImage p' s')]
  (hpush : ∀ M, IsHolonomicDModule M →
    Nonempty ((sliceImage p' s').obj M ≅ (pushforwardDModule ι).obj M))
  (δ : ℕ) (hparts : ∀ n, ι.left ⁻¹ᵁ codimensionLocus f δ n = codimensionLocus f₀ δ n)
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀')} (hK₀ : IsHolonomicDModule K₀)
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀')}
  {ψ : ∀ n, Ext.{u} ((modulePullback f₀).obj N) K₀ n}
  (hψ : ∀ φ ∈ codimensionClasses f₀ δ N K₀,
    ∃ g : N ⟶ N, gradedPre ((modulePullback f₀).map g) ψ = φ)
  (hsurj : ∀ n, Function.Surjective fun φ : Ext.{u} ((modulePullback f₀).obj N) K₀ n =>
    φ.mapExactFunctor (sliceImage p' s'))
  {L : SheafOfModules.{u} (differentialOperatorSheaf T')} [Mono ((localisationUnit s).app L)]
  (θ₁ : (cutTarget s).obj L ≅ (sliceImage p s).obj N)
  (hcut : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule T') L n =>
    x.comp (cut s L) rfl)
  {K : SheafOfModules.{u} (differentialOperatorSheaf S')}
  {Ψ : ∀ n, Ext.{u} ((modulePullback f).obj L) K n} (hΨ : Ψ ∈ codimensionClasses f δ L K)
  (hmoved : Function.Injective fun x : ∀ n, Ext.{u} (structureModule T') L n =>
    gradedComp (LanglandsSatake.gradedMap (modulePullback f) x) Ψ)
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀')}
  (a₁ : structureModule T' ⟶ (modulePullback p).obj O₀) [IsIso a₁]
  (hγ : ∀ n, Function.Bijective (gysinClass (sliceImage p s)
    ((Ext.mk₀ a₁).comp (cut s _) (zero_add 1)) (N := N) (m := n) rfl))
  [FiniteDimensional k (∀ n, Ext.{u} O₀ N n)]
  {O' : SheafOfModules.{u} (differentialOperatorSheaf S')}
  {O₀' : SheafOfModules.{u} (differentialOperatorSheaf S₀')}
  (a' : O' ⟶ (modulePullback p').obj O₀') [IsIso a']
  (hγ' : ∀ n, Function.Bijective (gysinClass (sliceImage p' s')
    ((Ext.mk₀ a').comp (cut s' _) (zero_add 1)) (N := K₀) (m := n) rfl))
  (v₀ : O₀' ⟶ (modulePullback f₀).obj O₀) [IsIso v₀]

set_option maxHeartbeats 1600000 in
-- the slice images are compared with composites by unfolding
include hS hS₀ hT hT₀ h hs hpush hparts hK₀ hψ hsurj θ₁ hcut hΨ hmoved hγ hγ' v₀ in
omit [IsAlgClosed k] in
/-- **The exchange of the slices and the endomorphism of the fibre**, with bijective
restriction. -/
theorem exists_exchange_endomorphism_of_slices :
    ∃ θ : sliceImage p s ⋙ modulePullback f ⟶ modulePullback f₀ ⋙ sliceImage p' s',
      (∀ (r : O' ⟶ (modulePullback p').obj O₀') (v : O₀' ⟶ (modulePullback f₀).obj O₀),
        IsIso r → IsIso v →
        ∃ u : O' ⟶ (modulePullback f).obj (structureModule T'), IsIso u ∧
          ((Ext.mk₀ r).comp (cut s' _) (zero_add 1)).comp
              (Ext.mk₀ ((sliceImage p' s').map v)) (add_zero 1) =
            (Ext.mk₀ u).comp ((((Ext.mk₀ a₁).comp (cut s _) (zero_add 1)).mapExactFunctor
              (modulePullback f)).comp (Ext.mk₀ (θ.app O₀)) (add_zero 1)) (zero_add 1)) ∧
      ∀ b₀ : (cutTarget s').obj K ⟶ (sliceImage p' s').obj K₀,
        (∀ n, Function.Injective fun x : Ext.{u} O' K n =>
          x.comp ((cut s' K).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1)) →
      ∃ cls : Ext.{u} L ((sliceImage p s).obj N) 1,
        (∀ n, (Ψ n).comp ((cut s' K).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1) =
          ((cls.mapExactFunctor (modulePullback f)).comp (Ext.mk₀ (θ.app N)) (add_zero 1)).comp
            ((ψ n).mapExactFunctor (sliceImage p' s')) rfl) ∧
        (∃ φ : N ⟶ N, cls = ((cut s L).comp (Ext.mk₀ θ₁.hom) (add_zero 1)).comp
            (Ext.mk₀ ((sliceImage p s).map φ)) (add_zero 1)) ∧
        Function.Bijective (fibreRestrict k (sliceImage p s) hγ cls) := zeta% reduceProj% clean% by
  subst hS hS₀ hT hT₀ hs
  obtain ⟨f, rfl⟩ : ∃ g : S ⟶ T, g.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  obtain ⟨f₀, rfl⟩ : ∃ g : S₀ ⟶ T₀, g.hom = f₀ := ⟨ObjectProperty.homMk f₀, rfl⟩
  obtain ⟨ι, rfl⟩ : ∃ g : S₀ ⟶ S, g.hom = ι := ⟨ObjectProperty.homMk ι, rfl⟩
  have : IsClosedImmersion (toSchemeHom ι) := ‹IsClosedImmersion ι.hom.left›
  have := isIso_cutTargetPullback f.hom s
  have := mono_localisationUnit_modulePullback (K := L) f.hom s
  let e := Iso.refl (sliceImage p s)
  let e' := Iso.refl (sliceImage p' (f.hom.left.appTop s))
  let θ := slicePushExchange h rfl e e'
  have ha : ((Ext.mk₀ a₁).comp (cut s _) (zero_add 1)).comp (Ext.mk₀ (e.hom.app O₀))
      (add_zero 1) = (Ext.mk₀ a₁).comp (cut s _) (zero_add 1) := Ext.comp_mk₀_id _
  have ha' : ((Ext.mk₀ a').comp (cut (f.hom.left.appTop s) _) (zero_add 1)).comp
      (Ext.mk₀ (e'.hom.app O₀')) (add_zero 1) =
        (Ext.mk₀ a').comp (cut (f.hom.left.appTop s) _) (zero_add 1) := Ext.comp_mk₀_id _
  refine ⟨θ.hom, fun r v _ _ => exists_iso_precomp_slicePushExchange h rfl e e' a₁ _ ha r _
    (Ext.comp_mk₀_id _) v, fun b₀ he => ?_⟩
  refine (exists_iso_precomp_slicePushExchange h rfl e e' a₁ _ ha a' _ ha' v₀).elim
    fun u hu' => ?_
  have := hu'.1
  have hc₁ : ∀ n m (hm : n + 1 = m), Function.Bijective
      fun x : Ext.{u} (structureModule T.obj) L n =>
      x.comp ((cut s L).comp (Ext.mk₀ θ₁.hom) (add_zero 1)) hm := by
    rintro n _ rfl
    exact bijective_comp_cut_comp_iso s θ₁ (hcut n)
  have he' : ∀ n, Function.Injective
      fun x : Ext.{u} ((modulePullback f.hom).obj (structureModule T.obj)) K n =>
        x.comp ((cut (f.hom.left.appTop s) K).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1) :=
    fun n x y hxy => by
      have hxy' : x.comp ((cut (f.hom.left.appTop s) K).comp (Ext.mk₀ b₀) (add_zero 1))
          (add_comm n 1) = y.comp _ (add_comm n 1) := hxy
      have := he n (a₁ := (Ext.mk₀ u).comp x (zero_add n)) (a₂ := (Ext.mk₀ u).comp y (zero_add n))
        (by simp only [Ext.comp_assoc _ _ _ (zero_add n) (add_comm n 1)
          (by omega : 0 + n + 1 = 1 + n), hxy'])
      simpa using congrArg (fun z => (Ext.mk₀ (inv u)).comp z (zero_add n)) this
  let θN : (modulePullback f.hom).obj ((sliceImage p s).obj N) ≅
      (sliceImage p' (f.hom.left.appTop s)).obj ((modulePullback f₀.hom).obj N) := θ.app N
  have h₁ := fun n => bijective_gysinClass_slicePushExchange h rfl e e' a₁ _ ha a' _ ha' v₀
    (N := K₀) (m := n) rfl (hγ' n)
  have h₂ := fun n => exists_factor_of_cut f.hom s (sliceImage p' (f.hom.left.appTop s))
    (N := (sliceImage p s).obj N) (A := (modulePullback f₀.hom).obj N) θ₁ θN (hsurj n) b₀ (Ψ n)
  have key := exists_fibreClass_of_factor f f₀ ι (sliceImage p s)
    (sliceImage p' (f.hom.left.appTop s)) θ hpush δ hparts hK₀ hψ hΨ
    ((cut (f.hom.left.appTop s) K).comp (Ext.mk₀ b₀) (add_zero 1))
    (c := (Ext.mk₀ a₁).comp (cut s _) (zero_add 1)) hγ h₁
    he' hmoved ((cut s L).comp (Ext.mk₀ θ₁.hom) (add_zero 1))
    (fun n => hc₁ n (1 + n) (add_comm n 1)) h₂
  exact key.elim fun φ h₁ => h₁.elim fun _ h₂ =>
    ⟨_, h₂.1, ⟨φ, rfl⟩, h₂.2.1⟩

end Slices

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_graphAmbient_baseOver
  smooth_latticeAmbient_baseOver MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient
  smooth_graphAmbient_prod

/-- Classes on pairs of windows out of inverse images along the composition surject onto those
of their slice images. -/
theorem surjective_mapExactFunctor_graphComp {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {R : Type u} [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] (r : R) (φ₀ : R →ₐ[k] k) (h0 : φ₀ r = 0)
    (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ₀)
    (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom) {a b : ℕ}
    [Smooth ((graphAmbient ρ a b ⨯ baseOver k R) ⨯ graphAmbient ρ 0 a).hom]
    [Smooth (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a).hom]
    [(sliceImage (pairRetraction ρ a b r φ₀) (pairParameter ρ a b r)).Additive]
    [PreservesFiniteLimits (sliceImage (pairRetraction ρ a b r φ₀) (pairParameter ρ a b r))]
    [PreservesFiniteColimits (sliceImage (pairRetraction ρ a b r φ₀) (pairParameter ρ a b r))]
    {W : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (hW : IsHolonomicDModule W)
    {K₀ : SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a))}
    (hK₀ : IsHolonomicDModule K₀) (n : ℕ) :
    Function.Surjective fun φ : Ext.{u} ((modulePullback (graphComp ρ 0 a b)).obj W) K₀ n =>
      φ.mapExactFunctor (sliceImage (pairRetraction ρ a b r φ₀) (pairParameter ρ a b r)) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have : Smooth ((graphAmbient ρ a b ⨯ graphAmbient ρ 0 a) ⨯ baseOver k R).hom :=
    (prodVariety (prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a))
      (parameterVariety k R)).property.1
  have : Smooth (graphComp ρ 0 a b).left := smooth_graphComp ρ 0 a b
  exact (bijective_mapExactFunctor_sliceImage_pairSlice ρ a b r φ₀ I h0 huniq hd
    (isHolonomicDModule_transferPullback (graphComp ρ 0 a b) hW) hK₀ n).2

end SatakePackage.LanglandsSatake

end
