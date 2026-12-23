import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutFactorClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceExchange

/-!
# Moved classes at the slice of a family

Let `f` be a map of families over the parameters with retractions `q` and `p` onto slices and `f₀`
its map of the slices.  A family of classes by codimension along `f` whose target has a slice as
cut restricts through one family `Φ` along `f₀`, by codimension: whatever map into the source the
moved classes are preceded by, at the slice they are the restricted classes moved by `Φ`, preceded
by a map of the sources.

## Main results

* `LanglandsSatake.mono_localisationUnit_modulePullback`: exact inverse images keep modules inside
  their localisations.
* `LanglandsSatake.exists_precomp_gysinClass`: maps into the sources descend to the fibre.
* `LanglandsSatake.exists_movedFactor_restrict`: the factor and the restriction of moved classes.
-/

universe w t v v₀ v' v₀' u u₀ u' u₀'

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison CategoryTheory.Abelian LanglandsStatement

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian

section Formal

variable (k : Type t) [Field k] {C₀ : Type u₀} [Category.{v₀} C₀] [Abelian C₀] [Linear k C₀]
  [HasExt.{w} C₀] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasExt.{w} C]
  {D₀ : Type u₀'} [Category.{v₀'} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (j : D₀ ⥤ D) [j.Additive] [j.Linear k] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  {O O' : D} {O₀ O₀' : D₀} {c : ℕ}

omit [Linear k D] [Linear k D₀] [j.Linear k] in
/-- **Maps into the sources descend** where the Gysin map is onto. -/
theorem exists_precomp_gysinClass (γ : Ext.{w} O (j.obj O₀) c) (γ' : Ext.{w} O' (j.obj O₀') c)
    (h : Function.Surjective (gysinClass j γ' (N := O₀) (m := 0) (add_zero c))) (u : O' ⟶ O) :
    ∃ v : O₀' ⟶ O₀,
      γ'.comp (Ext.mk₀ (j.map v)) (add_zero c) = (Ext.mk₀ u).comp γ (zero_add c) := by
  obtain ⟨y, hy⟩ := h ((Ext.mk₀ u).comp γ (zero_add c))
  refine ⟨Ext.homEquiv₀ y, ?_⟩
  rw [← Ext.mapExactFunctor_mk₀, Ext.mk₀_homEquiv₀_apply]
  exact hy

variable (i : C₀ ⥤ C) [i.Additive] [i.Linear k] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i] [EnoughInjectives C₀]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C₀ ⥤ D₀) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (θ : i ⋙ F ⟶ G ⋙ j) {P L : C} {P₀ N : C₀} {K : D} {K₀ : D₀}
  (γ : Ext.{w} P (i.obj P₀) c)
  (hγ : ∀ n, Function.Bijective (gysinClass i γ (N := N) (m := n) rfl))
  (hγ' : ∀ n, Function.Bijective (gysinClass j
    ((γ.mapExactFunctor F).comp (Ext.mk₀ (θ.app P₀)) (add_zero c)) (N := K₀) (m := n) rfl))
  (γ'' : Ext.{w} O' (j.obj O₀') c)
  (hγ'' : ∀ n, Function.Bijective (gysinClass j γ'' (N := K₀) (m := n) rfl))
  (u : O' ⟶ F.obj P) (v : O₀' ⟶ G.obj P₀)
  (huv : γ''.comp (Ext.mk₀ (j.map v)) (add_zero c) =
    (Ext.mk₀ u).comp ((γ.mapExactFunctor F).comp (Ext.mk₀ (θ.app P₀)) (add_zero c)) (zero_add c))
  (Ψ : ∀ n, Ext.{w} (F.obj L) K n) (ψ : ∀ n, Ext.{w} (G.obj N) K₀ n)
  (e : Ext.{w} K (j.obj K₀) c) (g : Ext.{w} L (i.obj N) c)
  (hg : ∀ n, (Ψ n).comp e (add_comm n c) =
    ((g.mapExactFunctor F).comp (Ext.mk₀ (θ.app N)) (add_zero c)).comp
      ((ψ n).mapExactFunctor j) rfl)

include k hγ hγ' hγ'' huv hg in
/-- **Classes of the fibre that read a moved class are moved classes of the fibre.** -/
theorem eq_gradedPre_moved_of_gysinClass (x : ∀ n, Ext.{w} P L n) (ζ : ∀ n, Ext.{w} P₀ N n)
    (hζ : ∀ n, gysinClass i γ rfl (ζ n) = (x n).comp g (add_comm n c))
    (z : ∀ n, Ext.{w} O₀' K₀ n)
    (hz : ∀ n, gysinClass j γ'' rfl (z n) =
      (gradedPre u (gradedComp (LanglandsSatake.gradedMap F x) Ψ) n).comp e (add_comm n c)) :
    z = gradedPre v (gradedComp (LanglandsSatake.gradedMap G ζ) ψ) := by
  have h₁ : fibreRestrict k i hγ g x = ζ :=
    funext fun n => (hγ n).1 ((gysinClass_fibreRestrict k i hγ g x n).trans (hζ n).symm)
  have h₂ : fibreRestrict k j hγ'' e (gradedPre u (gradedComp (LanglandsSatake.gradedMap F x)
      Ψ)) = z :=
    funext fun n => (hγ'' n).1 ((gysinClass_fibreRestrict k j hγ'' e _ n).trans (hz n).symm)
  rw [← h₂, fibreRestrict_gradedPre k j hγ' hγ'' u v huv e,
    fibreRestrict_gradedMap_comp k j i F G θ hγ hγ' rfl Ψ ψ e g hg, h₁]

end Formal

variable {k : Type u} [Field k] [CharZero k]

/-- **An exact inverse image keeps a module inside its localisation.** -/
theorem mono_localisationUnit_modulePullback {X Z : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Z.hom] (g : Z ⟶ X) [PreservesFiniteLimits (modulePullback g)]
    (s : Γ(X.left, ⊤)) {K : SheafOfModules.{u} (differentialOperatorSheaf X)}
    [Mono ((localisationUnit s).app K)] :
    Mono ((localisationUnit (g.left.appTop s)).app ((modulePullback g).obj K)) := by
  have h : (modulePullback g).map ((localisationUnit s).app K) ≫
      (localisationPullback g s).app K =
        (localisationUnit (g.left.appTop s)).app ((modulePullback g).obj K) := by
    change (modulePullback g).map (tensorFunctorUnitHom K ≫
      ((tensorFunctor X).obj K).map (localFunctionsUnit s)) ≫ _ = _
    refine (congrArg (· ≫ _) ((modulePullback g).map_comp _ _)).trans
        ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (tensorPullbackTrans_comp g (b₁ := transferPullbackEval g)
      (localFunctionsPullback_unit g s) K)).trans ?_
    rw [← Category.assoc, map_tensorFunctorUnitHom_comp]
    rfl
  have := isIso_localFunctionsPullback g s
  have : IsIso (localisationPullback g s) :=
    @isIso_tensorPullbackTrans _ _ _ _ g _ _ _ _ _ _ (isIso_localFunctionsPullback g s)
  rw [← h]
  infer_instance

variable [IsAlgClosed k] {S S₀ T T₀ : Over (Spec (CommRingCat.of k))} [Smooth S.hom]
  [Smooth S₀.hom] [Smooth T.hom] [Smooth T₀.hom]
  (hS : ∃ V : SmoothVariety k, V.obj = S) (hS₀ : ∃ V : SmoothVariety k, V.obj = S₀)
  (hT : ∃ V : SmoothVariety k, V.obj = T) (hT₀ : ∃ V : SmoothVariety k, V.obj = T₀)
  (f : S ⟶ T) (f₀ : S₀ ⟶ T₀) (σ : S₀ ⟶ S) [IsClosedImmersion σ.left] [Smooth f.left]
  {p : S ⟶ S₀} {q : T ⟶ T₀} (hsq : f ≫ q = p ≫ f₀)
  {s : Γ(T.left, ⊤)} {s' : Γ(S.left, ⊤)} (hs : f.left.appTop s = s')
  [(modulePullback f).Additive] [PreservesFiniteLimits (modulePullback f)]
  [PreservesFiniteColimits (modulePullback f)] [(modulePullback f₀).Additive]
  [PreservesFiniteLimits (modulePullback f₀)] [PreservesFiniteColimits (modulePullback f₀)]
  [(sliceImage q s).Additive] [(sliceImage q s).Linear k]
  [PreservesFiniteLimits (sliceImage q s)] [PreservesFiniteColimits (sliceImage q s)]
  [(sliceImage p s').Additive] [(sliceImage p s').Linear k]
  [PreservesFiniteLimits (sliceImage p s')] [PreservesFiniteColimits (sliceImage p s')]
  (hi' : ∀ M, IsHolonomicDModule M →
    Nonempty ((sliceImage p s').obj M ≅ (pushforwardDModule σ).obj M))
  (δ : ℕ) (hparts : ∀ n, σ.left ⁻¹ᵁ codimensionLocus f δ n = codimensionLocus f₀ δ n)
  -- the module of the family with its slice
  {L : SheafOfModules.{u} (differentialOperatorSheaf T)} [Mono ((localisationUnit s).app L)]
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀)}
  (θ : (cutTarget s).obj L ≅ (sliceImage q s).obj N)
  (hc : ∀ n, Function.Bijective
    (gysinClass (sliceImage q s) (sliceClass q s) (N := N) (m := n) rfl))
  -- the family of the source and its slice
  {K : SheafOfModules.{u} (differentialOperatorSheaf S)}
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀)} (hK₀ : IsHolonomicDModule K₀)
  {Ψ : ∀ n, Ext ((modulePullback f).obj L) K n} (hΨ : Ψ ∈ codimensionClasses f δ L K)
  (b : (cutTarget s').obj K ⟶ (sliceImage p s').obj K₀)
  (hj : ∀ n, Function.Surjective fun x : Ext ((modulePullback f₀).obj N) K₀ n =>
    x.mapExactFunctor (sliceImage p s'))
  {O : SheafOfModules.{u} (differentialOperatorSheaf S)}
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀)}
  (a : O ⟶ (modulePullback p).obj O₀) [IsIso a]
  (v₀ : O₀ ⟶ (modulePullback f₀).obj (structureModule T₀)) [IsIso v₀]
  (hO : ∀ n, Function.Bijective (gysinClass (sliceImage p s')
    ((Ext.mk₀ a).comp (cut s' ((modulePullback p).obj O₀)) (zero_add 1))
      (N := K₀) (m := n) rfl))
  (hO₁ : Function.Surjective (gysinClass (sliceImage p s')
    ((Ext.mk₀ a).comp (cut s' ((modulePullback p).obj O₀)) (zero_add 1))
      (N := (modulePullback f₀).obj (structureModule T₀)) (m := 0) (add_zero 1)))

set_option maxHeartbeats 800000 in
-- the varieties replace their underlying schemes
include hS hS₀ hT hT₀ hsq hs hi' hparts θ hc hK₀ hΨ b hj v₀ hO hO₁ in
omit [IsAlgClosed k] in
/-- **The restriction of moved classes at a slice**: one factor by codimension, and for every map
into the source a map of the sources of the slices. -/
theorem exists_movedFactor_restrict :
    ∃ Φ ∈ codimensionClasses f₀ δ N K₀, ∀ u : O ⟶ (modulePullback f).obj (structureModule T),
      ∃ v : O₀ ⟶ (modulePullback f₀).obj (structureModule T₀),
        ∀ (x : ∀ n, Ext (structureModule T) L n) (ζ : ∀ n, Ext (structureModule T₀) N n)
          (z : ∀ n, Ext O₀ K₀ n),
          (∀ n, gysinClass (sliceImage q s) (sliceClass q s) rfl (ζ n) =
            (x n).comp ((cut s L).comp (Ext.mk₀ θ.hom) (add_zero 1)) (add_comm n 1)) →
          (∀ n, gysinClass (sliceImage p s')
              ((Ext.mk₀ a).comp (cut s' ((modulePullback p).obj O₀)) (zero_add 1)) rfl (z n) =
            (gradedPre u (gradedComp (LanglandsSatake.gradedMap (modulePullback f) x) Ψ) n).comp
              ((cut s' K).comp (Ext.mk₀ b) (add_zero 1)) (add_comm n 1)) →
          z = gradedPre v (gradedComp (LanglandsSatake.gradedMap (modulePullback f₀) ζ) Φ) := by
  obtain ⟨S, rfl⟩ := hS
  obtain ⟨S₀, rfl⟩ := hS₀
  obtain ⟨T, rfl⟩ := hT
  obtain ⟨T₀, rfl⟩ := hT₀
  obtain ⟨f, rfl⟩ : ∃ f' : S ⟶ T, f'.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  obtain ⟨f₀, rfl⟩ : ∃ f' : S₀ ⟶ T₀, f'.hom = f₀ := ⟨ObjectProperty.homMk f₀, rfl⟩
  obtain ⟨σ, rfl⟩ : ∃ σ' : S₀ ⟶ S, σ'.hom = σ := ⟨ObjectProperty.homMk σ, rfl⟩
  have : IsClosedImmersion (toSchemeHom σ) := ‹IsClosedImmersion σ.hom.left›
  subst hs
  have := mono_localisationUnit_modulePullback f.hom s (K := L)
  have := isIso_cutTargetPullback f.hom s
  let E := sliceImageExchange hsq (rfl : f.hom.left.appTop s = _)
  have hfac' : ∀ n, ∃ Φ : Ext ((modulePullback f₀.hom).obj N) K₀ n,
      (Ψ n).comp ((cut (f.hom.left.appTop s) K).comp (Ext.mk₀ b) (add_zero 1)) (add_comm n 1) =
        ((((cut s L).comp (Ext.mk₀ θ.hom) (add_zero 1)).mapExactFunctor
          (modulePullback f.hom)).comp (Ext.mk₀ (E.app N).hom) (add_zero 1)).comp
            (Φ.mapExactFunctor (sliceImage p (f.hom.left.appTop s))) rfl := fun n => by
    exact exists_factor_of_cut (N := (sliceImage q s).obj N)
      (A := (modulePullback f₀.hom).obj N) (B := K₀) f.hom s
      (sliceImage p (f.hom.left.appTop s)) θ (E.app N) (hj n) b (Ψ n)
  obtain ⟨Φ, hΦ, hfac⟩ := exists_codimension_factor f f₀ σ (sliceImage q s)
    (sliceImage p (f.hom.left.appTop s)) E hi' δ hparts hK₀ hΨ
    ((cut (f.hom.left.appTop s) K).comp (Ext.mk₀ b) (add_zero 1))
    ((cut s L).comp (Ext.mk₀ θ.hom) (add_zero 1)) hfac'
  refine ⟨Φ, hΦ, fun u => ?_⟩
  let γ₀ : Ext ((modulePullback f.hom).obj (structureModule T.obj))
      ((sliceImage p (f.hom.left.appTop s)).obj
        ((modulePullback f₀.hom).obj (structureModule T₀.obj))) 1 :=
    ((sliceClass q s).mapExactFunctor (modulePullback f.hom)).comp
      (Ext.mk₀ (E.hom.app (structureModule T₀.obj))) (add_zero 1)
  let γ₁ : Ext O ((sliceImage p (f.hom.left.appTop s)).obj O₀) 1 :=
    (Ext.mk₀ a).comp (cut (f.hom.left.appTop s) ((modulePullback p).obj O₀)) (zero_add 1)
  obtain ⟨v, hv⟩ := exists_precomp_gysinClass
    (O₀ := (modulePullback f₀.hom).obj (structureModule T₀.obj)) (O₀' := O₀)
    (sliceImage p (f.hom.left.appTop s)) γ₀ γ₁ hO₁ u
  exact ⟨v, fun x ζ z hζ hz => eq_gradedPre_moved_of_gysinClass k
    (sliceImage p (f.hom.left.appTop s)) (sliceImage q s) (modulePullback f.hom)
    (modulePullback f₀.hom) E.hom (sliceClass q s) hc
    (fun n => bijective_gysinClass_sliceImageExchange hsq rfl a v₀ γ₁ rfl rfl (hO n))
    γ₁ hO u v hv Ψ Φ ((cut (f.hom.left.appTop s) K).comp (Ext.mk₀ b) (add_zero 1))
    ((cut s L).comp (Ext.mk₀ θ.hom) (add_zero 1)) hfac x ζ hζ z hz⟩

end SatakePackage.LanglandsSatake

end
