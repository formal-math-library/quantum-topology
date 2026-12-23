import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaApex

/-!
# Composition with a class, as shifted morphisms and with supports

Composition with a class `w ∈ Ext^p(A, N)` gives every class in `Ext^{p+q}(A, B)` exactly when
composition with the morphism of `w` gives every shifted morphism. For `N` supported on a closed
`Z` the restriction of `w` to `Z` may be replaced by the class on `A_Z` extending `w`.

## Main results

* `SatakeTheory.surjective_comp_iff_surjective_ext_comp`
* `SatakeTheory.exists_extension_surjective_comp_iff`
-/

noncomputable section

universe w w' v u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits LanglandsStatement

namespace SatakePackage.SatakeTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w'} C] [HasDerivedCategory.{w} C]

/-- **Composition with a class, read on shifted morphisms.** -/
theorem surjective_comp_iff_surjective_ext_comp {A N B : C} {p q r : ℕ} (h : p + q = r)
    {T : DerivedCategory C} (e : T ≅ ((DerivedCategory.singleFunctor C 0).obj N)⟦(p : ℤ)⟧)
    (x : (DerivedCategory.singleFunctor C 0).obj A ⟶ T) (w : Ext A N p) (hw : x ≫ e.hom = w.hom) :
    (Function.Surjective
        fun b : T ⟶ ((DerivedCategory.singleFunctor C 0).obj B)⟦(r : ℤ)⟧ => x ≫ b) ↔
      Function.Surjective fun b : Ext N B q => w.comp b h := by
  have hr : (q : ℤ) + p = r := by rw [← h]; push_cast; ring
  let θ : Ext N B q ≃ (T ⟶ ((DerivedCategory.singleFunctor C 0).obj B)⟦(r : ℤ)⟧) :=
    (Ext.homEquiv.trans (Functor.FullyFaithful.ofFullyFaithful
      (shiftFunctor (DerivedCategory C) (p : ℤ))).homEquiv).trans
        (Iso.homCongr e.symm ((shiftFunctorAdd' _ (q : ℤ) (p : ℤ) (r : ℤ) hr).symm.app _))
  have key : ∀ b, (w.comp b h).hom = x ≫ θ b := fun b => by
    rw [Ext.comp_hom, ← hw]
    simp [ShiftedHom.comp, θ, Ext.hom, Iso.homCongr]
  constructor
  · intro hs c
    obtain ⟨b, hb⟩ := hs c.hom
    exact ⟨θ.symm b, Ext.ext ((key _).trans (by rw [Equiv.apply_symm_apply]; exact hb))⟩
  · intro hs c
    obtain ⟨b, hb⟩ := hs (Ext.homEquiv.symm c)
    exact ⟨θ b, (key b).symm.trans ((congrArg Ext.hom hb).trans (Ext.homEquiv.apply_symm_apply c))⟩

end SatakePackage.SatakeTheory

namespace SatakePackage.SatakeTheory

open LanglandsStatement _root_.LanglandsStatement LanglandsStatement.Strata
  _root_.LanglandsStatement.Strata LanglandsSatake _root_.LanglandsSatake TopologicalSpace

attribute [local instance] SheafOfModules.hasExt

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {Z : Set X}
  (hZ : IsClosed Z) {A M : SheafOfModules.{u} R} {p : ℕ}

/-- **The restriction of a class of a supported module is its extension.** -/
theorem exists_extension_surjective_comp_iff
    (hM : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb R x).obj M)) (v : Ext A M p) :
    ∃ v' : Ext ((extendByZero hZ.isLocallyClosed).obj A) M p,
      (Ext.mk₀ (restrictToClosed A hZ)).comp v' (zero_add p) = v ∧
      ∀ (Y : SheafOfModules.{u} R) (q r : ℕ) (h : p + q = r),
        (Function.Surjective fun b : Ext ((extendByZero hZ.isLocallyClosed).obj M) Y q =>
            (restrictedClass hZ.isLocallyClosed v).comp b h) ↔
          Function.Surjective fun b : Ext M Y q => v'.comp b h := by
  have := SheafOfModules.isGrothendieckAbelian R
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ.isLocallyClosed
  have := isIso_restrictToClosed hZ hM
  let σ := inv (restrictToClosed M hZ)
  refine ⟨(restrictedClass hZ.isLocallyClosed v).comp (Ext.mk₀ σ) (add_zero p), ?_,
    fun Y q r h => ?_⟩
  · rw [← Ext.comp_assoc_of_third_deg_zero, ← comp_restrictToClosed_eq hZ v,
      Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]
  · have hσ : Function.Surjective
        fun b : Ext M Y q => (Ext.mk₀ σ).comp b (zero_add q) := fun b =>
      ⟨(Ext.mk₀ (restrictToClosed M hZ)).comp b (zero_add q), by simp [σ]⟩
    have key : ∀ b : Ext M Y q,
        ((restrictedClass hZ.isLocallyClosed v).comp (Ext.mk₀ σ) (add_zero p)).comp b h =
          (restrictedClass hZ.isLocallyClosed v).comp
            ((Ext.mk₀ σ).comp b (zero_add q)) h := fun b =>
      Ext.comp_assoc_of_second_deg_zero _ _ _ h
    constructor
    · intro hs c
      obtain ⟨b, hb⟩ := hs c
      obtain ⟨b', rfl⟩ := hσ b
      exact ⟨b', (key b').trans hb⟩
    · intro hs c
      obtain ⟨b, hb⟩ := hs c
      exact ⟨_, (key b).symm.trans hb⟩

end SatakePackage.SatakeTheory

end
