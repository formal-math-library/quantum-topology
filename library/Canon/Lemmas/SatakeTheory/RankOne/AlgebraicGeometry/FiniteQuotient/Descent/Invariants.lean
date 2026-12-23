import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Properties
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGeometry.FiniteQuotient.Descent.Linearisation

/-!
# The invariant module of a linearised module

For a morphism invariant under a finite group and a linearised module on its source, the invariant
sections of the direct image form a module on the target, quasi-coherent if the module is and the
morphism is quasi-compact and quasi-separated.

## Main results

* `AlgebraicGeometry.Scheme.Modules.invariants`, with its inclusion `invariantsι` into the direct
  image and `exists_invariantsι_app_eq`.
-/

universe u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} {G : Type*} [Group G] [Finite G] {σ : G →* Aut X} {q : X ⟶ Y}
  (hinv : ∀ g : G, (σ g).hom ≫ q = q) {M : X.Modules}
  (φ : ∀ g : G, (Modules.pullback (σ g).hom).obj M ≅ M)

/-- The action of a group element on the direct image of a linearised module. -/
def pushforwardTranslate (g : G) : (pushforward q).obj M ⟶ (pushforward q).obj M :=
  (pushforward q).map ((pullbackPushforwardAdjunction (σ g).hom).homEquiv M M (φ g).hom) ≫
    (pushforwardComp (σ g).hom q).hom.app M ≫ (pushforwardCongr (hinv g)).hom.app M

omit [Finite G] in
theorem pushforwardTranslate_app (g : G) (W : Y.Opens) (x : Γ(M, q ⁻¹ᵁ W)) :
    (pushforwardTranslate hinv φ g).app W x =
      translateSection σ φ g ((Scheme.isStableOpen_preimage σ hinv W) g) x := by
  have h₁ : q ⁻¹ᵁ W ≤ (σ g).hom ⁻¹ᵁ (q ⁻¹ᵁ W) := (Scheme.isStableOpen_preimage σ hinv W) g
  refine Eq.trans ?_ (res_translateSection σ φ g le_rfl h₁ x)
  simp only [pushforwardTranslate, Adjunction.homEquiv_unit, translateSection, pullbackSectionHom,
    AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply, res_self]
  rfl

/-- The differences between the actions of the group elements and the identity. -/
def pushforwardTranslateSub :
    (pushforward q).obj M ⟶ ∏ᶜ fun _ : Shrink.{u} G => (pushforward q).obj M :=
  Pi.lift fun i => pushforwardTranslate hinv φ ((equivShrink.{u} G).symm i) - 𝟙 _

/-- The invariant sections of the direct image of a linearised module. -/
def invariants : Y.Modules :=
  kernel (pushforwardTranslateSub hinv φ)

/-- The inclusion of the invariant sections into the direct image. -/
def invariantsι : invariants hinv φ ⟶ (pushforward q).obj M :=
  kernel.ι _

instance : Mono (invariantsι hinv φ) :=
  inferInstanceAs (Mono (kernel.ι _))

/-- The invariant module of a quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherent_invariants [QuasiCompact q] [QuasiSeparated q] [M.IsQuasicoherent] :
    (invariants hinv φ).IsQuasicoherent :=
  have : ((pushforward q).obj M).IsQuasicoherent := isQuasicoherent_pushforward_obj q
  have : Finite (Shrink.{u} G) := .of_equiv G (equivShrink.{u} G)
  have := isQuasicoherent_pi fun _ : Shrink.{u} G => (pushforward q).obj M
  isQuasicoherent_kernel _

theorem invariantsι_app_injective (W : Y.Opens) :
    Function.Injective ((invariantsι hinv φ).app W) :=
  app_injective_of_mono _ W

/-- Sections of the invariant module are fixed by the group. -/
theorem translateSection_invariantsι (g : G) (W : Y.Opens) (x : Γ(invariants hinv φ, W)) :
    translateSection σ φ g ((Scheme.isStableOpen_preimage σ hinv W) g)
        ((invariantsι hinv φ).app W x) = (invariantsι hinv φ).app W x := by
  have hπ : pushforwardTranslateSub hinv φ ≫
      Pi.π (fun _ : Shrink.{u} G => (pushforward q).obj M) (equivShrink.{u} G g) =
      pushforwardTranslate hinv φ g - 𝟙 _ := by
    simp [pushforwardTranslateSub]
  have h : invariantsι hinv φ ≫ pushforwardTranslate hinv φ g = invariantsι hinv φ := by
    have h₀ : invariantsι hinv φ ≫ (pushforwardTranslate hinv φ g - 𝟙 _) = 0 := by
      rw [← hπ, ← Category.assoc, invariantsι, kernel.condition, zero_comp]
    rwa [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h₀
  rw [← pushforwardTranslate_app hinv φ g W]
  exact ConcreteCategory.congr_hom (congrArg (fun t => Modules.Hom.app t W) h) x

/-- A section of the direct image fixed by the group comes from the invariant module. -/
theorem exists_invariantsι_app_eq (W : Y.Opens) (x : Γ(M, q ⁻¹ᵁ W))
    (hx : ∀ g : G, translateSection σ φ g ((Scheme.isStableOpen_preimage σ hinv W) g) x = x) :
    ∃ y, (invariantsι hinv φ).app W y = x := by
  let P := fun _ : Shrink.{u} G => (pushforward q).obj M
  have hx' : (pushforwardTranslateSub hinv φ).app W x = 0 := by
    refine Concrete.isLimit_ext _ (isLimitOfPreserves (openSectionsFunctor W) (limit.isLimit
      (Discrete.functor P))) _ _ fun ⟨i⟩ => ?_
    change (Pi.π P i).app W ((pushforwardTranslateSub hinv φ).app W x) = (Pi.π P i).app W 0
    have h : pushforwardTranslateSub hinv φ ≫ Pi.π P i =
        pushforwardTranslate hinv φ ((equivShrink.{u} G).symm i) - 𝟙 _ := Pi.lift_π _ _
    rw [map_zero]
    refine (ConcreteCategory.congr_hom (congrArg (fun t => Modules.Hom.app t W) h) x).trans ?_
    let x' : Γ((pushforward q).obj M, W) := x
    have ht : (pushforwardTranslate hinv φ ((equivShrink.{u} G).symm i)).app W x' = x' :=
      (pushforwardTranslate_app hinv φ _ W x).trans (hx _)
    exact (congrArg (· - x') ht).trans (sub_self x')
  let S := ShortComplex.mk _ _ (kernel.condition (pushforwardTranslateSub hinv φ))
  have : Mono S.f := inferInstanceAs (Mono (kernel.ι _))
  exact exists_app_eq_of_exact (S := S)
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) W x hx'

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
