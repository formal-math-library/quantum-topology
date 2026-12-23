import Canon.Lemmas.LanglandsSatake.Convolution.ClassTransport
import Canon.Lemmas.LanglandsSatake.Convolution.LiftAlongClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PushFactorSurjective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PushforwardClasses

/-!
# Classes at a generic fibre lift along a restriction to the slice

In the setting of a generic fibre `π γ = ι h`, let `κ : F₀ M ⟶ Y` be a class between modules which
are the pushforwards of `X₀ ≅ h^* M` and of `X₁`, injective on the endomorphisms of `M`.  When the
classes `X₀ ⟶ X₁` of its degree have at most the dimension of these endomorphisms, every class out
of `π^* ι_* M` into `Y` lifts along `κ`.

## Main results

* `LanglandsSatake.exists_comp_eq_of_slice`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory CategoryTheory.Abelian

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {S T S₀ T₀ : SmoothVariety k} (π : S ⟶ T) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T) (h : S₀ ⟶ T₀)
  (hcomm : γ ≫ π = h ≫ ι) [IsClosedImmersion (toSchemeHom γ)] [IsClosedImmersion (toSchemeHom ι)]
  [Smooth S.obj.hom] [Smooth T.obj.hom] [Smooth S₀.obj.hom] [Smooth T₀.obj.hom]
  {D d n m l : ℕ} [SmoothOfRelativeDimension D π.hom.left] [SmoothOfRelativeDimension d h.hom.left]
  (hn : n + d = D)
  [PreservesFiniteLimits (pushforwardDModule γ.hom)]
  [PreservesFiniteColimits (pushforwardDModule γ.hom)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf S.obj))).IsLeftAdjoint]
  [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf S₀.obj))).IsLeftAdjoint]
  [PreservesFiniteLimits (modulePullback π.hom)] [PreservesFiniteColimits (modulePullback π.hom)]
  [PreservesFiniteLimits (modulePullback h.hom)] [PreservesFiniteColimits (modulePullback h.hom)]
  [(pushforwardDModule γ.hom).Linear k]
  (F₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf S.obj)) [F₀.Additive] [F₀.Linear k]

include I hcomm hn in
/-- **Classes lift along the restriction to the slice.** -/
theorem exists_comp_eq_of_slice
    {M : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} (hM : IsHolonomicDModule M)
    [FiniteDimensional k (M ⟶ M)]
    {X₀ X₁ : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)} (hX₀ : IsHolonomicDModule X₀)
    (hX₁ : IsHolonomicDModule X₁) (a : (modulePullback h.hom).obj M ≅ X₀)
    {Y : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    (θ₀ : F₀.obj M ≅ (pushforwardDModule γ.hom).obj X₀)
    (θ₁ : Y ≅ (pushforwardDModule γ.hom).obj X₁) (κ : Ext (F₀.obj M) Y m)
    (hinj : Function.Injective fun z : M ⟶ M => (Ext.mk₀ (F₀.map z)).comp κ (zero_add m))
    [FiniteDimensional k (Ext X₀ X₁ m)]
    (hdim : Module.finrank k (Ext X₀ X₁ m) ≤ Module.finrank k (M ⟶ M)) (hl : n + m = l)
    (χ : Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj M)) Y l) :
    ∃ φ : Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj M)) (F₀.obj M) n,
      φ.comp κ hl = χ := by
  let Z := pushforwardDModule γ.hom
  have hh : IsHolonomicDModule ((modulePullback h.hom).obj M) := by
    have := T₀.property.1
    have := S₀.property.1
    have : Smooth h.hom.left := SmoothOfRelativeDimension.smooth d _
    exact isHolonomicDModule_transferPullback h.hom hM
  have hb := bijective_mapExactFunctor_pushforward I γ hX₀ hX₁ m
  -- the classes `F₀ M ⟶ Y` have the dimension of those of the slice
  let e : Ext X₀ X₁ m →ₗ[k] Ext (F₀.obj M) Y m :=
    (Ext.mk₀ θ₀.hom).precompOfLinear k _ (zero_add m) ∘ₗ
      (Ext.mk₀ θ₁.inv).postcompOfLinear k _ (add_zero m) ∘ₗ Z.mapExtLinearMap k X₀ X₁ m
  have he : Function.Bijective e := by
    refine ⟨fun x y hxy => hb.1 ?_, fun y => ?_⟩
    · have h' := congrArg (fun z => (Ext.mk₀ θ₀.inv).comp
        (z.comp (Ext.mk₀ θ₁.hom) (add_zero m)) (zero_add m)) hxy
      simpa [e, Z, Functor.mapExtLinearMap_apply, Ext.comp_assoc_of_second_deg_zero,
          ← Ext.comp_assoc_of_third_deg_zero] using h'
    · obtain ⟨x, hx⟩ := hb.2 ((Ext.mk₀ θ₀.inv).comp
        (y.comp (Ext.mk₀ θ₁.hom) (add_zero m)) (zero_add m))
      refine ⟨x, ?_⟩
      dsimp only at hx
      simp [e, Z, Functor.mapExtLinearMap_apply, hx, Ext.comp_assoc_of_second_deg_zero,
          ← Ext.comp_assoc_of_third_deg_zero]
  have hfin : FiniteDimensional k (Ext (F₀.obj M) Y m) :=
    (LinearEquiv.ofBijective e he).finiteDimensional
  have hle : Module.finrank k (Ext (F₀.obj M) Y m) ≤ Module.finrank k (M ⟶ M) :=
    (LinearEquiv.ofBijective e he).finrank_eq.symm.le.trans hdim
  obtain ⟨κ₀, hκ₀, hlift⟩ := exists_mapExactFunctor_eq_lift Z hb.2
    (bijective_mapExactFunctor_pushforward I γ hh hX₁ m).1
    (fun f => by
      obtain ⟨y, hy⟩ := (bijective_mapExactFunctor_pushforward I γ hh hX₀ 0).2 (Ext.mk₀ f)
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      exact ⟨g, (Ext.mk₀_bijective _ _).1 ((Ext.mapExactFunctor_mk₀ Z g).symm.trans hy)⟩)
    θ₀ θ₁ κ
    (exists_mk₀_comp_eq_of_finrank_le F₀ κ k hinj hle (Z.mapIso a ≪≫ θ₀.symm))
  obtain ⟨φ, hφ⟩ := exists_comp_mapExactFunctor_pushforward_eq I π γ ι h hcomm hn hM hX₀ hX₁ κ₀
    hlift hl (χ.comp (Ext.mk₀ θ₁.hom) (add_zero l))
  refine ⟨φ.comp (Ext.mk₀ θ₀.inv) (add_zero n), ?_⟩
  have h1 : (Ext.mk₀ θ₀.inv).comp κ (zero_add m) =
      (κ₀.mapExactFunctor Z).comp (Ext.mk₀ θ₁.inv) (add_zero m) := by
    have h' := congrArg (fun z => (Ext.mk₀ θ₀.inv).comp
      (z.comp (Ext.mk₀ θ₁.inv) (add_zero m)) (zero_add m)) hκ₀
    simpa [Ext.comp_assoc_of_third_deg_zero] using h'.symm
  rw [Ext.comp_assoc _ _ _ (add_zero n) (zero_add m) (by omega), h1,
    ← Ext.comp_assoc _ _ _ hl (add_zero m) (by omega), hφ]
  simp

end SatakePackage.LanglandsSatake

end
