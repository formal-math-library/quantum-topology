import Canon.Other.Proofs.Category.IndFusion
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Adjoint
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.IsoApp
import Canon.Other.Proofs.Lemmas.Category.LaxLinearRigid
import Canon.Other.Proofs.Lemmas.Category.Monad.Presentable
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.UniversalProperty

/-!
# Generators of module categories over multifusion categories

Over a cocomplete multifusion category, a left module category which is the ind-completion of a
finite semisimple category has a compact generator with a cocontinuous internal Hom, for which
every evaluation splits: it presents balanced Deligne–Kelly products with the category as modules
over the internal endomorphism algebra.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6; Douglas, Schommer-Pries, Snyder, *The balanced tensor product of
module categories*, Theorem 3.3.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u₁ u₂ u₃

namespace InternalEnd

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {g : N} {U : N ⥤ A} (adj : MonoidalLeftAction.actionRight A g ⊣ U)
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  [IsLocallyPresentable.{v} M]
  (hMr : ∀ a : A, IsCocontinuousLinear k (MonoidalRightAction.actionRight M a))
  (hMl : ∀ m, IsCocontinuousLinear k (MonoidalRightAction.actionLeft A m : A ⥤ M))
  (hU : IsCocontinuousLinear k U)
  [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]
  [∀ c n, IsIso (tau adj c n)]
  (hsplit : ∀ n, ∃ s : n ⟶ U.obj n ⊙ₗ g, s ≫ ev adj n = 𝟙 n)

attribute [local instance] algebraLinear

include hsplit in
/-- The algebras of the internal endomorphism monad are the balanced Deligne–Kelly product. -/
theorem isBalancedDeligneKellyProduct :
    (balancedPureTensor adj hMr hMl hU).IsBalancedDeligneKellyProduct := by
  have := (monad_isCocontinuousLinear adj M hMr).preservesColimits
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} M
  have : HasColimitsOfSize.{v, v} M := IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  refine ⟨isLocallyPresentable_algebra (monad adj M),
    pureTensorFunctor_isCocontinuousBilinear adj hMr hMl hU, fun L _ _ _ _ ↦ ?_⟩
  obtain ⟨c, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} L
  have : HasColimitsOfSize.{v, v} L := IsCardinalLocallyPresentable.toHasColimitsOfSize c
  have : HasColimitsOfSize.{0, 0} L := hasSmallestColimitsOfHasColimits L
  exact isEquivalence_cocontinuousPostcomp adj hMr hMl hU hsplit L

end InternalEnd

variable {k : Type w} [Field k]
  {A : Type u₁} [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsIndMultifusionCategory k A]
  {N : Type u₂} [Category.{v} N] [Abelian N] [Linear k N] [IsIndFiniteSemisimple k N]
  [MonoidalLeftAction A N]
  (hNr : ∀ n : N, IsCocontinuousLinear k (MonoidalLeftAction.actionRight A n))
  (hNl : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft N a))

omit [IsIndFiniteSemisimple k N] in
include hNl in
/-- Acting by a compact object of a cocomplete multifusion category preserves compact objects. -/
theorem isFinitelyPresentable_actionObj (c : A) [IsFinitelyPresentable.{v} c] (n : N)
    [IsFinitelyPresentable.{v} n] : IsFinitelyPresentable.{v} (c ⊙ₗ n) := by
  obtain ⟨⟨_⟩, -⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) c ‹_›
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have := (hNl (HasLeftDual.leftDual c)).preservesColimits
  have : (MonoidalLeftAction.actionLeft N (HasLeftDual.leftDual c)).IsCardinalAccessible
      Cardinal.aleph0.{v} := ⟨fun J _ _ ↦ inferInstance⟩
  exact (actionLeftAdjunction (M := N) (HasLeftDual.leftDual c)
    c).isCardinalPresentable_leftAdjoint_obj
    Cardinal.aleph0 n

include hNr hNl in
/-- Acting on a compact object has a right adjoint, the internal Hom, which is linear, cocontinuous
and compact-preserving and has invertible lineators. -/
theorem exists_internalHom (g : N) [IsFinitelyPresentable.{v} g] :
    ∃ (U : N ⥤ A) (adj : MonoidalLeftAction.actionRight A g ⊣ U),
      IsCompactPreserving U ∧ IsCocontinuousLinear k U ∧
        ∀ c n, IsIso (InternalEnd.tau adj c n) := by
  let F := MonoidalLeftAction.actionRight A g
  obtain ⟨_, _, _⟩ := hNr g
  have : F.IsLeftAdjoint := IsIndFiniteSemisimple.isLeftAdjoint k F
  let adj := Adjunction.ofIsLeftAdjoint F
  have := adj.right_adjoint_additive
  have hF : IsCompactPreserving F := fun c hc ↦
    isFinitelyPresentable_actionObj (k := k) hNl c g
  have hU : IsCocontinuousLinear k F.rightAdjoint := ⟨this, linear_of_rightAdjoint adj,
    IsIndFiniteSemisimple.preservesColimits_rightAdjoint k F hF adj⟩
  refine ⟨F.rightAdjoint, adj, IsIndFiniteSemisimple.isCompactPreserving_rightAdjoint k F hF adj,
    hU, fun c n ↦ ?_⟩
  let P := tensorRight (F.rightAdjoint.obj n)
  let Q := MonoidalLeftAction.actionRight A n ⋙ F.rightAdjoint
  let τ : P ⟶ Q :=
    { app := fun c ↦ InternalEnd.tau adj c n
      naturality := fun c c' f ↦ InternalEnd.tau_naturality_left adj f n }
  have : PreservesColimitsOfSize.{v, v} P :=
    IsIndMultifusionCategory.preservesColimits_tensorRight (k := k) _
  have := (hNr n).preservesColimits
  have := hU.preservesColimits
  refine IsIndFiniteSemisimple.isIso_app k τ (fun S hS ↦ ?_) c
  obtain ⟨-, ⟨_⟩⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) S
    (IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ hS)
  let _ : F.rightAdjoint.LaxLeftLinear A :=
    { μₗ := InternalEnd.tau adj
      μₗ_naturality_left := fun f n ↦ InternalEnd.tau_naturality_left adj f n
      μₗ_naturality_right := fun c _ _ f ↦ InternalEnd.tau_naturality_right adj c f
      μₗ_associativity := fun c c' n ↦ InternalEnd.tau_assoc adj c c' n
      μₗ_unitality := fun n ↦ (InternalEnd.tau_unit adj n).symm }
  exact isIso_μₗ F.rightAdjoint S n

include hNr hNl in
/-- A compact generator with its internal Hom functor: the latter is linear, cocontinuous and
compact-preserving, its lineator is invertible and every evaluation splits. -/
theorem exists_splitGenerator :
    ∃ (g : N) (U : N ⥤ A) (adj : MonoidalLeftAction.actionRight A g ⊣ U),
      (IsFinitelyPresentable.{v} g ∧ IsCompactPreserving U) ∧ IsCocontinuousLinear k U ∧
        (∀ c n, IsIso (InternalEnd.tau adj c n)) ∧ ∀ n, ∃ s : n ⟶ U.obj n ⊙ₗ g,
          s ≫ InternalEnd.ev adj n = 𝟙 n := by
  obtain ⟨m, r, hr, hrep⟩ := IsIndFiniteSemisimple.exists_finite_simple_family k (M := N)
  have := Abelian.hasFiniteBiproducts (C := N)
  let f : ULift.{v} (Fin m) → N := fun s ↦ r s.down
  let g := ⨁ f
  have hg : IsFinitelyPresentable.{v} g :=
    isFinitelyPresentable_of_cofan (biproduct.isColimit f) fun s ↦
      IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hr s.down)
  obtain ⟨U, adj, hcp, hU, htau⟩ := exists_internalHom hNr hNl g
  refine ⟨g, U, adj, ⟨hg, hcp⟩, hU, htau, fun n ↦ ?_⟩
  have hP := IsIndFiniteSemisimple.projective k n
  have : Epi (InternalEnd.ev adj n) := Preadditive.epi_of_cancel_zero _ fun {X} x hx ↦ by
    obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) n
    rw [← cancel_epi a.hom, comp_zero]
    refine Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_
    obtain ⟨s, ⟨e⟩⟩ := hrep _ (hS i)
    have h := congrArg (InternalEnd.transpose adj ((λₗ g).hom ≫ biproduct.π f ⟨s⟩ ≫
        e.hom ≫ c.inj i ≫
      a.hom) ⊵ₗ g ≫ ·) hx
    rw [InternalEnd.transpose_ev_assoc, comp_zero] at h
    rw [comp_zero, ← cancel_epi ((λₗ[A] g).hom ≫ biproduct.π f ⟨s⟩ ≫ e.hom)]
    simpa using h
  exact ⟨Projective.factorThru (𝟙 n) (InternalEnd.ev adj n), Projective.factorThru_comp _ _⟩

end Canon
