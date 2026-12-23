import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Canon.Lemmas.LanglandsSatake.Fibre.SwapExchange
import Canon.Lemmas.LanglandsSatake.Fibre.SwapSources
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutNeg
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalisationPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapUnits
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

/-!
# The exchange of two families over parameters read at two slices

Let an automorphism `τ` of the product with the parameters exchange the direct images from two
pairs of slices.  Then the sources of the classes of the slices are exchanged by isomorphisms, and
when every map between the cuts at the second slice is that of a map of the families `L ⟶ τ^* L'`,
every map of the fibres there gives a map of the fibres at the first slice with which it exchanges
the classes.

## Main results

* `LanglandsSatake.exists_cutTarget_translation`: cuts along a map that changes the sign.
* `LanglandsSatake.exists_slice_source`: the sources at exchanged slices.
* `LanglandsSatake.exists_exchange_at_slices`: the exchange.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands LanglandsStatement
  Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

/-- **Cuts along a map that changes the sign of the function**, through isomorphisms of the
targets. -/
theorem exists_cutTarget_translation {Z Z' : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    [Smooth Z'.hom] (g : Z' ⟶ Z) [(modulePullback g).Additive]
    [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
    (s : Γ(Z.left, ⊤)) (s' : Γ(Z'.left, ⊤)) (hs : g.left.appTop s = -s') :
    ∃ t : ∀ K, (cutTarget s').obj ((modulePullback g).obj K) ≅
        (modulePullback g).obj ((cutTarget s).obj K),
      ∀ K, (cut s' ((modulePullback g).obj K)).comp (Ext.mk₀ (t K).hom) (add_zero 1) =
        (cut s K).mapExactFunctor (modulePullback g) := by
  obtain ⟨κ, hκ⟩ := exists_cutTarget_iso_of_eq_neg.{u} hs
  have := isIso_cutTargetPullback g s
  refine ⟨fun K => (κ.app _).symm ≪≫ (asIso ((cutTargetPullback g s).app K)).symm, fun K => ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, asIso_inv, ← Ext.mk₀_comp_mk₀, ←
    hκ ((modulePullback g).obj K)]
  rw [← Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero (cut (g.left.appTop s) _),
    Ext.mk₀_comp_mk₀, κ.hom_inv_id_app, Ext.comp_mk₀_id]
  refine Eq.trans (congrArg (fun q => Ext.comp q _ _) (mapExactFunctor_cut g s K).symm) ?_
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]

section Slices

variable {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom]
  (j j' : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z))
  [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j']
  (τ : Z ⟶ Z) [IsIso τ.left] (t : X ⟶ X) [IsIso t.left]
  [(modulePullback τ).Additive] [PreservesFiniteLimits (modulePullback τ)]
  [PreservesFiniteColimits (modulePullback τ)]
  [(modulePullback t).Additive] [PreservesFiniteLimits (modulePullback t)]
  [PreservesFiniteColimits (modulePullback t)]
  (γ : ∀ M, IsHolonomicDModule M →
    ((modulePullback τ).obj (j'.obj M) ≅ j.obj ((modulePullback t).obj M)))
  (hγ : ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) (n : ℕ) (y : Ext M N n),
    ((y.mapExactFunctor j').mapExactFunctor (modulePullback τ)).comp
        (Ext.mk₀ (γ N hN).hom) (add_zero n) =
      (Ext.mk₀ (γ M hM).hom).comp ((y.mapExactFunctor (modulePullback t)).mapExactFunctor j)
        (zero_add n))
  {d : ℕ} (g : Ext (structureModule Z) (j.obj (structureModule X)) d)
  (g' : Ext (structureModule Z) (j'.obj (structureModule X)) d)
  (hg : ∀ M, IsHolonomicDModule M → Function.Bijective fun f : structureModule X ⟶ M =>
    g.comp (Ext.mk₀ (j.map f)) (add_zero d))
  (hg' : ∀ M, IsHolonomicDModule M → Function.Bijective fun f : structureModule X ⟶ M =>
    g'.comp (Ext.mk₀ (j'.map f)) (add_zero d))
  (hO : IsHolonomicDModule (structureModule X))
  (ht : IsHolonomicDModule ((modulePullback t).obj (structureModule X)))

include hγ hg hg' ht in
/-- **The sources at exchanged slices** are exchanged by an isomorphism that carries the class to
the moved one. -/
theorem exists_slice_source :
    ∃ v : structureModule X ≅ (modulePullback t).obj (structureModule X),
      ((Ext.mk₀ (transferPullbackEvalIso τ).inv).comp (g'.mapExactFunctor (modulePullback τ))
          (zero_add d)).comp (Ext.mk₀ (γ _ hO).hom) (add_zero d) =
        g.comp (Ext.mk₀ (j.map v.hom)) (add_zero d) := by
  have := isEquivalence_modulePullback_of_isIso t
  exact exists_iso_source (modulePullback τ) j j' (modulePullback t)
    (transferPullbackEvalIso τ).inv g' (γ _ hO).hom g (transferPullbackEvalIso t).symm
    (hg _ ht)
    (bijective_moved_class (modulePullback τ) j j' (modulePullback t)
      (transferPullbackEvalIso τ).inv g' (γ _ hO).hom (γ _ hO)
      (fun f => by
        have h := hγ hO hO 0 (Ext.mk₀ f)
        rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
          Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀] at h
        exact (Ext.mk₀_bijective _ _).1 h)
      (bijective_comp_mapExactFunctor_iso τ _ d) (hg' _ hO)
      ⟨(modulePullback t).map_injective, (modulePullback t).map_surjective⟩)

end Slices

section Exchange

variable {Y₀ Y₁ Z : Over (Spec (CommRingCat.of k))} [Smooth Y₀.hom] [Smooth Y₁.hom] [Smooth Z.hom]
  (τ : Z ⟶ Z) [IsIso τ.left] (t₀ : Y₀ ⟶ Y₀) (t₁ : Y₁ ⟶ Y₁)
  [(modulePullback τ).Additive] [PreservesFiniteLimits (modulePullback τ)]
  [PreservesFiniteColimits (modulePullback τ)]
  [(modulePullback t₀).Additive] [PreservesFiniteLimits (modulePullback t₀)]
  [PreservesFiniteColimits (modulePullback t₀)]
  [(modulePullback t₁).Additive] [PreservesFiniteLimits (modulePullback t₁)]
  [PreservesFiniteColimits (modulePullback t₁)]
  {L L' : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  -- the two slices and the slices exchanged with them
  (s₀ s₀' s₁ s₁' : Γ(Z.left, ⊤)) (hs₀ : τ.left.appTop s₀' = -s₀) (hs₁ : τ.left.appTop s₁' = -s₁)
  (j₀ j₀' : SheafOfModules.{u} (differentialOperatorSheaf Y₀) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z))
  (j₁ j₁' : SheafOfModules.{u} (differentialOperatorSheaf Y₁) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z))
  [j₀.Additive] [PreservesFiniteLimits j₀] [PreservesFiniteColimits j₀]
  [j₀'.Additive] [PreservesFiniteLimits j₀'] [PreservesFiniteColimits j₀']
  [j₁.Additive] [PreservesFiniteLimits j₁] [PreservesFiniteColimits j₁]
  [j₁'.Additive] [PreservesFiniteLimits j₁'] [PreservesFiniteColimits j₁']
  (γ₀ : ∀ M, IsHolonomicDModule M →
    ((modulePullback τ).obj (j₀'.obj M) ≅ j₀.obj ((modulePullback t₀).obj M)))
  (hγ₀ : ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf Y₀)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) (n : ℕ) (y : Ext M N n),
    ((y.mapExactFunctor j₀').mapExactFunctor (modulePullback τ)).comp
        (Ext.mk₀ (γ₀ N hN).hom) (add_zero n) =
      (Ext.mk₀ (γ₀ M hM).hom).comp ((y.mapExactFunctor (modulePullback t₀)).mapExactFunctor j₀)
        (zero_add n))
  (γ₁ : ∀ M, IsHolonomicDModule M →
    ((modulePullback τ).obj (j₁'.obj M) ≅ j₁.obj ((modulePullback t₁).obj M)))
  (hγ₁ : ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf Y₁)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) (n : ℕ) (y : Ext M N n),
    ((y.mapExactFunctor j₁').mapExactFunctor (modulePullback τ)).comp
        (Ext.mk₀ (γ₁ N hN).hom) (add_zero n) =
      (Ext.mk₀ (γ₁ M hM).hom).comp ((y.mapExactFunctor (modulePullback t₁)).mapExactFunctor j₁)
        (zero_add n))
  -- the fibres
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y₀)}
  {X₁ X₁' : SheafOfModules.{u} (differentialOperatorSheaf Y₁)}
  (hN' : IsHolonomicDModule N') (hX₁' : IsHolonomicDModule X₁')
  (hO₀ : IsHolonomicDModule (structureModule Y₀)) (hO₁ : IsHolonomicDModule (structureModule Y₁))
  (a : (cutTarget s₀).obj L ≅ j₀.obj N) (a' : (cutTarget s₀').obj L' ⟶ j₀'.obj N')
  (hfull : Function.Surjective (j₀.map : (N ⟶ (modulePullback t₀).obj N') → _))
  (b : (cutTarget s₁).obj L ≅ j₁.obj X₁) (b' : (cutTarget s₁').obj L' ≅ j₁'.obj X₁')
  (hlift : Function.Surjective
    ((cutTarget s₁).map : (L ⟶ (modulePullback τ).obj L') → _))
  -- the classes of the slices
  (g₀ : Ext (structureModule Z) (j₀.obj (structureModule Y₀)) 1)
  (g₀' : Ext (structureModule Z) (j₀'.obj (structureModule Y₀)) 1)
  (hinj₀ : ∀ n, Function.Injective fun z : Ext (structureModule Y₀)
    ((modulePullback t₀).obj N') n => g₀.comp (z.mapExactFunctor j₀) (add_comm 1 n))
  (v₀ : structureModule Y₀ ≅ (modulePullback t₀).obj (structureModule Y₀))
  (hv₀ : ((Ext.mk₀ (transferPullbackEvalIso τ).inv).comp
      (g₀'.mapExactFunctor (modulePullback τ)) (zero_add 1)).comp (Ext.mk₀ (γ₀ _ hO₀).hom)
        (add_zero 1) = g₀.comp (Ext.mk₀ (j₀.map v₀.hom)) (add_zero 1))
  (g₁ : Ext (structureModule Z) (j₁.obj (structureModule Y₁)) 1)
  (g₁' : Ext (structureModule Z) (j₁'.obj (structureModule Y₁)) 1)
  (hinj₁ : ∀ n, Function.Injective fun z : Ext (structureModule Y₁)
    ((modulePullback t₁).obj X₁') n => g₁.comp (z.mapExactFunctor j₁) (add_comm 1 n))
  (v₁ : structureModule Y₁ ≅ (modulePullback t₁).obj (structureModule Y₁))
  (hv₁ : ((Ext.mk₀ (transferPullbackEvalIso τ).inv).comp
      (g₁'.mapExactFunctor (modulePullback τ)) (zero_add 1)).comp (Ext.mk₀ (γ₁ _ hO₁).hom)
        (add_zero 1) = g₁.comp (Ext.mk₀ (j₁.map v₁.hom)) (add_zero 1))

include hs₀ hs₁ hγ₀ hγ₁ hN' hX₁' hfull hlift hinj₀ hv₀ hinj₁ hv₁ in
omit [Smooth Y₀.hom] [Smooth Y₁.hom] in
/-- **The exchange at the slices.** A map of the fibres at the second slice gives one of those at
the first, with which it exchanges the readings of classes of the two families. -/
theorem exists_exchange_at_slices (w : X₁ ⟶ (modulePullback t₁).obj X₁') :
    ∃ φ₀ : N ⟶ (modulePullback t₀).obj N', ∀ (n : ℕ) (x : Ext (structureModule Z) L n),
      ∃ x' : Ext (structureModule Z) L' n,
      (∀ (y : Ext (structureModule Y₀) N n) (y' : Ext (structureModule Y₀) N' n),
        x.comp ((cut s₀ L).comp (Ext.mk₀ a.hom) (add_zero 1)) rfl =
            g₀.comp (y.mapExactFunctor j₀) (add_comm 1 n) →
          x'.comp ((cut s₀' L').comp (Ext.mk₀ a') (add_zero 1)) rfl =
              g₀'.comp (y'.mapExactFunctor j₀') (add_comm 1 n) →
            y.comp (Ext.mk₀ φ₀) (add_zero n) =
              (Ext.mk₀ v₀.hom).comp (y'.mapExactFunctor (modulePullback t₀)) (zero_add n)) ∧
      ∀ (y : Ext (structureModule Y₁) X₁ n) (y' : Ext (structureModule Y₁) X₁' n),
        x.comp ((cut s₁ L).comp (Ext.mk₀ b.hom) (add_zero 1)) rfl =
            g₁.comp (y.mapExactFunctor j₁) (add_comm 1 n) →
          x'.comp ((cut s₁' L').comp (Ext.mk₀ b'.hom) (add_zero 1)) rfl =
              g₁'.comp (y'.mapExactFunctor j₁') (add_comm 1 n) →
            y.comp (Ext.mk₀ w) (add_zero n) =
              (Ext.mk₀ v₁.hom).comp (y'.mapExactFunctor (modulePullback t₁)) (zero_add n) := by
  obtain ⟨T₀, hT₀⟩ := exists_cutTarget_translation τ s₀' s₀ hs₀
  obtain ⟨T₁, hT₁⟩ := exists_cutTarget_translation τ s₁' s₁ hs₁
  exact exists_exchange_on_fibres (modulePullback τ) j₀ j₀' (modulePullback t₀) (cutTarget s₀)
    (cutTarget s₀') (cut s₀) (cut s₀')
    (fun f => cutClass_naturality (shortExact_localisationSequence s₀) (cutProjection s₀) f)
    (T₀ L').hom (hT₀ L') (γ₀ N' hN').hom a a' hfull
    j₁ j₁' (modulePullback t₁) (cutTarget s₁) (cutTarget s₁') (cut s₁) (cut s₁')
    (fun f => cutClass_naturality (shortExact_localisationSequence s₁) (cutProjection s₁) f)
    (T₁ L') (hT₁ L') (γ₁ X₁' hX₁') b b' hlift (transferPullbackEvalIso τ).inv
    (fun n => (bijective_comp_mapExactFunctor_iso τ L' n).2) v₀.hom (γ₀ _ hO₀).hom
    (fun n y' => hγ₀ hO₀ hN' n y') g₀ g₀' hv₀ hinj₀ v₁.hom (γ₁ _ hO₁).hom
    (fun n y' => hγ₁ hO₁ hX₁' n y') g₁ g₁' hv₁ hinj₁ w

end Exchange

end SatakePackage.LanglandsSatake

end
