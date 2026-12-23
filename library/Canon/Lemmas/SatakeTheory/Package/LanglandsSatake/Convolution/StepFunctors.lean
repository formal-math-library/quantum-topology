import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftDelta
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PushforwardIdentity

/-!
# Retraction classes moved along an isomorphism of functors

Natural classes out of a composite of exact functors that commute up to sign with those of short
exact sequences give such classes out of any isomorphic functor.  Inverse image along an
isomorphism of schemes is direct image along its inverse.

## Main results

* `LanglandsSatake.exists_classes_of_natIso`
* `LanglandsSatake.nonempty_pullback_iso_pushforward_inv`
-/

noncomputable section

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Transport

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
  {T : Type u₁} [Category.{v₁} T] [Abelian T] [HasExt.{w₁} T]
  {S : Type u₂} [Category.{v₂} S] [Abelian S] [HasExt.{w₂} S]
  (P : T ⥤ S) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (H : A ⥤ T) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (I : A ⥤ S) [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I] {d : ℕ}

/-- **Classes moved along an isomorphism of functors.** -/
theorem exists_classes_of_natIso {R : A ⥤ S} [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] (e : R ≅ H ⋙ P)
    (τ : ∀ M, Ext.{w₂} (P.obj (H.obj M)) (I.obj M) d)
    (hτ : ∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (P.map (H.map f))).comp (τ N) (zero_add d) =
      (τ M).comp (Ext.mk₀ (I.map f)) (add_zero d))
    (hτs : ∀ {X : ShortComplex A} (hX : X.ShortExact),
      ((hX.extClass.mapExactFunctor H).mapExactFunctor P).comp (τ X.X₁) (add_comm 1 d) =
        ((-1 : ℤ) ^ d) • (τ X.X₃).comp (hX.extClass.mapExactFunctor I) rfl) :
    ∃ σ : ∀ M, Ext.{w₂} (R.obj M) (I.obj M) d,
      (∀ M, σ M = (Ext.mk₀ (e.hom.app M)).comp (τ M) (zero_add d)) ∧
      (∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (σ N) (zero_add d) =
        (σ M).comp (Ext.mk₀ (I.map f)) (add_zero d)) ∧
      ∀ {X : ShortComplex A} (hX : X.ShortExact),
        (hX.extClass.mapExactFunctor R).comp (σ X.X₁) (add_comm 1 d) =
          ((-1 : ℤ) ^ d) • (σ X.X₃).comp (hX.extClass.mapExactFunctor I) rfl := by
  have := comp_preservesFiniteLimits H P
  have := comp_preservesFiniteColimits H P
  refine ⟨fun M => (Ext.mk₀ (e.hom.app M)).comp (τ M) (zero_add d), fun M => rfl,
    fun {M N} f => ?_, fun {X} hX => ?_⟩
  · dsimp only
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom.naturality, ← Ext.mk₀_comp_mk₀_assoc, Functor.comp_map, hτ,
      Ext.comp_assoc_of_third_deg_zero]
  · dsimp only
    rw [← Ext.comp_assoc_of_second_deg_zero, ExtExternal.mapExactFunctor_naturality e.hom,
      ExtAction.mapExactFunctor_comp_functor H P,
      Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 d) (by omega), hτs,
      ExtExternal.comp_zsmul, ← Ext.comp_assoc _ _ _ (zero_add d) rfl (by omega)]

omit [Abelian A] [HasExt.{w} A] [EnoughInjectives A] [H.Additive] [PreservesFiniteLimits H]
  [PreservesFiniteColimits H] [I.Additive] [PreservesFiniteLimits I]
  [PreservesFiniteColimits I] in
/-- Classes universal in every degree are universal on maps, also after an isomorphism of
functors. -/
theorem bijective_map_comp_of_natIso {R : A ⥤ T} (e : R ≅ H) (W : T) (M : A)
    (τ : Ext.{w₂} (P.obj (H.obj M)) (I.obj M) d)
    (hb : ∀ (O : T) (m l : ℕ) (hl : m + d = l), Function.Bijective
      fun y : Ext.{w₁} O (H.obj M) m => (y.mapExactFunctor P).comp τ hl) :
    Function.Bijective fun g : W ⟶ R.obj M => (Ext.mk₀ (P.map g)).comp
      ((Ext.mk₀ (P.map (e.hom.app M))).comp τ (zero_add d)) (zero_add d) := by
  refine Eq.mpr (congrArg Function.Bijective (funext fun g => ?_))
    ((hb W 0 d (zero_add d)).comp ((Ext.mk₀_bijective W (H.obj M)).comp
      ((e.app M).homToEquiv (Z := W)).bijective))
  simp [Iso.homToEquiv, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc]

omit [Abelian A] [HasExt.{w} A] [EnoughInjectives A] [H.Additive] [PreservesFiniteLimits H]
  [PreservesFiniteColimits H] [I.Additive] [PreservesFiniteLimits I]
  [PreservesFiniteColimits I] in
/-- The same on the maps between two values of a fully faithful functor. -/
theorem bijective_map_comp_of_fullyFaithful (hH : H.FullyFaithful) {R : A ⥤ S} (e : R ≅ H ⋙ P)
    (M N : A) (τ : Ext.{w₂} (P.obj (H.obj N)) (I.obj N) d)
    (hb : ∀ (O : T) (m l : ℕ) (hl : m + d = l), Function.Bijective
      fun y : Ext.{w₁} O (H.obj N) m => (y.mapExactFunctor P).comp τ hl) :
    Function.Bijective fun g : M ⟶ N => (Ext.mk₀ (R.map g)).comp
      ((Ext.mk₀ (e.hom.app N)).comp τ (zero_add d)) (zero_add d) := by
  have hpre : Function.Bijective fun x : Ext.{w₂} (P.obj (H.obj M)) (I.obj N) d =>
      (Ext.mk₀ (e.hom.app M)).comp x (zero_add d) := Function.bijective_iff_has_inverse.2
    ⟨fun x => (Ext.mk₀ (e.inv.app M)).comp x (zero_add d), fun x => by simp, fun x => by simp⟩
  refine Eq.mpr (congrArg Function.Bijective (funext fun g => ?_))
    (hpre.comp ((hb (H.obj M) 0 d (zero_add d)).comp
      ((Ext.mk₀_bijective (H.obj M) (H.obj N)).comp (hH.map_bijective M N))))
  simp only [Function.comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc]
  rw [e.hom.naturality, Functor.comp_map]

/-- **Retraction classes moved to an isomorphic functor on the left.** -/
theorem exists_pushClasses {R : A ⥤ T} [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] (e : R ≅ H)
    (h : ∃ τ : ∀ M, Ext.{w₂} (P.obj (H.obj M)) (I.obj M) d,
      (∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (P.map (H.map f))).comp (τ N) (zero_add d) =
        (τ M).comp (Ext.mk₀ (I.map f)) (add_zero d)) ∧
      (∀ {X : ShortComplex A} (hX : X.ShortExact),
        ((hX.extClass.mapExactFunctor H).mapExactFunctor P).comp (τ X.X₁) (add_comm 1 d) =
          ((-1 : ℤ) ^ d) • (τ X.X₃).comp (hX.extClass.mapExactFunctor I) rfl) ∧
      ∀ (O : T) (M : A) (m l : ℕ) (hl : m + d = l), Function.Bijective
        fun y : Ext.{w₁} O (H.obj M) m => (y.mapExactFunctor P).comp (τ M) hl) :
    ∃ τ : ∀ M, Ext.{w₂} (P.obj (R.obj M)) (I.obj M) d,
      (∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (P.map (R.map f))).comp (τ N) (zero_add d) =
        (τ M).comp (Ext.mk₀ (I.map f)) (add_zero d)) ∧
      (∀ {X : ShortComplex A} (hX : X.ShortExact),
        ((hX.extClass.mapExactFunctor R).mapExactFunctor P).comp (τ X.X₁) (add_comm 1 d) =
          ((-1 : ℤ) ^ d) • (τ X.X₃).comp (hX.extClass.mapExactFunctor I) rfl) ∧
      (∀ M W, Function.Bijective fun g : W ⟶ R.obj M =>
        (Ext.mk₀ (P.map g)).comp (τ M) (zero_add d)) ∧
      ∀ (O : T) (M : A) (m l : ℕ) (hl : m + d = l), Function.Bijective
        fun y : Ext.{w₁} O (R.obj M) m => (y.mapExactFunctor P).comp (τ M) hl := by
  have := comp_preservesFiniteLimits R P
  have := comp_preservesFiniteColimits R P
  obtain ⟨τ₀, hτ₀, hτ₀s, hτ₀b⟩ := h
  obtain ⟨τ, hτe, hτn, hτs⟩ := exists_classes_of_natIso P H I (Functor.isoWhiskerRight e P)
    τ₀ hτ₀ hτ₀s
  refine ⟨τ, hτn, fun {X} hX => ?_, fun M W => ?_, fun O M m l hl => ?_⟩
  · rw [← ExtAction.mapExactFunctor_comp_functor R P]
    exact hτs hX
  · rw [hτe]
    exact bijective_map_comp_of_natIso P H I e W M (τ₀ M) fun O m l hl => hτ₀b O M m l hl
  · have he : Function.Bijective fun y : Ext.{w₁} O (R.obj M) m =>
        y.comp (Ext.mk₀ (e.hom.app M)) (add_zero m) := Function.bijective_iff_has_inverse.2
      ⟨fun y => y.comp (Ext.mk₀ (e.inv.app M)) (add_zero m),
        fun y => by simp [Ext.comp_assoc_of_second_deg_zero],
        fun y => by simp [Ext.comp_assoc_of_second_deg_zero]⟩
    refine Eq.mpr (congrArg Function.Bijective (funext fun y => ?_))
      ((hτ₀b O M m l hl).comp he)
    simp only [Function.comp_apply, hτe, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

/-- **Retraction classes moved to a functor isomorphic to the composite.** -/
theorem exists_unitClasses {R : A ⥤ S} [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] (e : R ≅ H ⋙ P)
    (h : ∃ τ : ∀ M, Ext.{w₂} (P.obj (H.obj M)) (I.obj M) d,
      (∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (P.map (H.map f))).comp (τ N) (zero_add d) =
        (τ M).comp (Ext.mk₀ (I.map f)) (add_zero d)) ∧
      (∀ {X : ShortComplex A} (hX : X.ShortExact),
        ((hX.extClass.mapExactFunctor H).mapExactFunctor P).comp (τ X.X₁) (add_comm 1 d) =
          ((-1 : ℤ) ^ d) • (τ X.X₃).comp (hX.extClass.mapExactFunctor I) rfl) ∧
      ∀ (O : T) (M : A) (m l : ℕ) (hl : m + d = l), Function.Bijective
        fun y : Ext.{w₁} O (H.obj M) m => (y.mapExactFunctor P).comp (τ M) hl)
    (hff : H.FullyFaithful) :
    ∃ σ : ∀ M, Ext.{w₂} (R.obj M) (I.obj M) d,
      (∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (σ N) (zero_add d) =
        (σ M).comp (Ext.mk₀ (I.map f)) (add_zero d)) ∧
      (∀ {X : ShortComplex A} (hX : X.ShortExact),
        (hX.extClass.mapExactFunctor R).comp (σ X.X₁) (add_comm 1 d) =
          ((-1 : ℤ) ^ d) • (σ X.X₃).comp (hX.extClass.mapExactFunctor I) rfl) ∧
      ∀ M N, Function.Bijective fun g : M ⟶ N =>
        (Ext.mk₀ (R.map g)).comp (σ N) (zero_add d) := by
  obtain ⟨τ₀, hτ₀, hτ₀s, hτ₀b⟩ := h
  obtain ⟨σ, hσe, hσn, hσs⟩ := exists_classes_of_natIso P H I e τ₀ hτ₀ hτ₀s
  refine ⟨σ, hσn, hσs, fun M N => ?_⟩
  rw [hσe]
  exact bijective_map_comp_of_fullyFaithful P H I hff e M N (τ₀ N)
    fun O m l hl => hτ₀b O N m l hl

end Transport

section Iso

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]

/-- **Inverse image along an isomorphism is direct image along its inverse.** -/
theorem nonempty_pullback_iso_pushforward_inv (f : X ⟶ Y) [IsIso f] :
    Nonempty (modulePullback f ≅ pushforwardDModule (inv f)) := by
  have : IsIso f.left := inferInstanceAs (IsIso ((Over.forget _).map f))
  have : IsIso (inv f).left := inferInstanceAs (IsIso ((Over.forget _).map (inv f)))
  have : IsClosedImmersion f.left := inferInstance
  have : IsClosedImmersion (inv f).left := inferInstance
  have : IsOpenImmersion f.left := inferInstance
  have := isIso_unit_restrictDModulesAdjunction f (Scheme.Hom.opensRange_of_isIso _)
  let η : modulePullback f ⋙ pushforwardDModule f ≅ 𝟭 _ :=
    Functor.isoWhiskerRight (sheafTensorTransferIso f) _ ≪≫
      Functor.isoWhiskerLeft _ (pushforwardDModuleOpenIso f) ≪≫
        (asIso (restrictDModulesAdjunction f).unit).symm
  obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso f (inv f)
  obtain ⟨i⟩ := nonempty_pushforwardDModule_id_iso X
  exact ⟨(Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (i.symm ≪≫ eqToIso (by rw [IsIso.hom_inv_id]) ≪≫ c.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight η _ ≪≫ Functor.leftUnitor _⟩

end Iso

end SatakePackage.LanglandsSatake

end
