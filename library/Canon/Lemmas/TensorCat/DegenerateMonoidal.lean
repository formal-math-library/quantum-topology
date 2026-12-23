/-
Degenerate finite linear monoidal categories: the modules over the zero ring, and the
finite-dimensional representations of a monoid. An adjunction of right exact linear functors
whose left adjoint is not exact.
-/
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.MonoidRep
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Basic
import Canon.TensorCat.LinearFunctor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Two degenerate finite linear monoidal categories, and a functor that is not exact

Finite tensor categories are finite abelian linear monoidal categories that are rigid and
have a right exact bilinear tensor product. This file records two linear monoidal
categories at the edge of this notion.

* The finitely generated modules over the zero ring form a category all of whose objects
  are zero objects (`TensorCat.isZero_fgModuleCat_punit`). It is finite abelian over every
  field (`TensorCat.fgModuleCat_punit_isFiniteAbelian`) and rigid
  (`TensorCat.fgModuleCat_punit_nonempty_rigidCategory`), and every functor into it, or any
  functor all of whose values are zero objects, is right exact and linear
  (`TensorCat.isRightExactLinear_of_forall_isZero`,
  `TensorCat.isRightExactBilinear_of_forall_isZero`).
* For a field `K` and a monoid `G`, the tensor product of Mathlib's category `FDRep K G` of
  finite-dimensional representations is right exact and linear in each variable, with no
  rigidity assumed: the forgetful functor to vector spaces detects finite colimits
  (`TensorCat.isRightExactBilinear_curriedTensor_fdRep`). For the two-element monoid
  `{0, 1}` under multiplication, a representation is a vector space with an idempotent
  endomorphism, the action of `0`. Every such representation is a projective object, and
  there are two simple ones up to isomorphism: the line with `0` acting by the identity,
  and the line with `0` acting by zero. So `FDRep K (ZMod 2)` is a finite abelian linear
  category (`TensorCat.fdRep_zmod_two_isFiniteAbelian`) with a right exact bilinear tensor
  product. It is not rigid (`TensorCat.fdRep_zmod_two_not_rigid`), so it is not a finite
  tensor category: rigidity is not a consequence of the other axioms.

The file also records an adjunction between right exact linear functors of finite abelian
linear categories whose left adjoint is not left exact. Over the dual numbers `k[ε]`, extension
of scalars along the augmentation `k[ε] → k`, the functor `M ↦ M / ε M` to vector spaces
(`TensorCat.FiniteModules.extendAugmentation`), is left adjoint to restriction of scalars
(`restrictAugmentation`, `augmentationAdjunction`). Both functors are right exact and linear
(`isRightExactLinear_extendAugmentation`, `isRightExactLinear_restrictAugmentation`), and
extension of scalars takes multiplication by `ε` on `k[ε]` to zero without taking `k[ε]` to
zero, so it does not preserve finite limits
(`not_preservesFiniteLimits_extendAugmentation`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section ZeroValued

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A functor all of whose values are zero objects is right exact linear. -/
theorem isRightExactLinear_of_forall_isZero (F : M ⥤ P) (h : ∀ m, IsZero (F.obj m)) :
    IsRightExactLinear k F :=
  ⟨⟨fun {m _ _ _} => (h m).eq_of_src _ _⟩, ⟨fun {m _} _ _ => (h m).eq_of_src _ _⟩,
    ⟨fun _ _ _ => ⟨fun {_} => ⟨fun {c} _ => ⟨
      { desc := fun s => (h c.pt).to_ s.pt
        fac := fun _ _ => (h _).eq_of_src _ _
        uniq := fun _ _ _ => (h _).eq_of_src _ _ }⟩⟩⟩⟩⟩

/-- A functor of two variables all of whose values are zero objects is right exact and
linear in each variable. -/
theorem isRightExactBilinear_of_forall_isZero (F : M ⥤ N ⥤ P)
    (h : ∀ m n, IsZero ((F.obj m).obj n)) : IsRightExactBilinear k F :=
  ⟨fun m => isRightExactLinear_of_forall_isZero _ (h m),
    fun n => isRightExactLinear_of_forall_isZero _ fun m => h m n⟩

end ZeroValued

section ZeroRing

/-- Every finitely generated module over the zero ring is a zero object. -/
theorem isZero_fgModuleCat_punit (X : FGModuleCat.{w} PUnit.{w + 1}) : IsZero X := by
  rw [FiniteModules.isZero_iff_subsingleton]
  exact Module.subsingleton PUnit.{w + 1} X

/-- The finitely generated modules over the zero ring are a finite abelian linear category
over every field. -/
theorem fgModuleCat_punit_isFiniteAbelian (k : Type w) [Field k] :
    IsFiniteAbelian k (FGModuleCat.{w} PUnit.{w + 1}) :=
  FiniteModules.isFiniteAbelian k PUnit.{w + 1}

/-- The monoidal category of finitely generated modules over the zero ring is rigid: every
object is its own dual, with zero evaluation and coevaluation. -/
theorem fgModuleCat_punit_nonempty_rigidCategory :
    Nonempty (RigidCategory (FGModuleCat.{w} PUnit.{w + 1})) :=
  ⟨{ rightDual := fun X =>
      { rightDual := X
        exact :=
          { coevaluation' := 0
            evaluation' := 0
            coevaluation_evaluation' := (isZero_fgModuleCat_punit _).eq_of_src _ _
            evaluation_coevaluation' := (isZero_fgModuleCat_punit _).eq_of_src _ _ } }
     leftDual := fun X =>
      { leftDual := X
        exact :=
          { coevaluation' := 0
            evaluation' := 0
            coevaluation_evaluation' := (isZero_fgModuleCat_punit _).eq_of_src _ _
            evaluation_coevaluation' := (isZero_fgModuleCat_punit _).eq_of_src _ _ } } }⟩

end ZeroRing

section Bilinear

variable (K : Type u) [Field K] (G : Type v) [Monoid G]

/-- The tensor product of finite-dimensional representations of a monoid is right exact and
linear in each variable: the forgetful functor to vector spaces is monoidal and detects
finite colimits, and the tensor product of vector spaces is right exact. -/
theorem isRightExactBilinear_curriedTensor_fdRep :
    IsRightExactBilinear K (curriedTensor (FDRep K G)) := by
  have hV := isRightExactBilinear_curriedTensor_of_rigid K (FGModuleCat.{u} K)
    fgModuleCat_nonempty_rigidCategory
  refine ⟨fun X => ⟨inferInstanceAs (tensorLeft X).Additive,
      inferInstanceAs ((tensorLeft X).Linear K), ?_⟩,
    fun Y => ⟨inferInstanceAs (tensorRight Y).Additive,
      inferInstanceAs ((tensorRight Y).Linear K), ?_⟩⟩
  · refine PreservesFiniteColimits.mk fun J _ _ => ?_
    apply Action.preservesColimitsOfShape_of_preserves
    have h₁ : PreservesFiniteColimits (tensorLeft X.V) := (hV.1 X.V).2.2
    have h₂ : PreservesColimitsOfShape J (tensorLeft X.V) := h₁.preservesFiniteColimits J
    have e : Action.forget (FGModuleCat.{u} K) G ⋙ tensorLeft X.V ≅
        tensorLeft X ⋙ Action.forget (FGModuleCat.{u} K) G :=
      NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    exact preservesColimitsOfShape_of_natIso e
  · refine PreservesFiniteColimits.mk fun J _ _ => ?_
    apply Action.preservesColimitsOfShape_of_preserves
    have h₁ : PreservesFiniteColimits (tensorRight Y.V) := (hV.2 Y.V).2.2
    have h₂ : PreservesColimitsOfShape J (tensorRight Y.V) := h₁.preservesFiniteColimits J
    have e : Action.forget (FGModuleCat.{u} K) G ⋙ tensorRight Y.V ≅
        tensorRight Y ⋙ Action.forget (FGModuleCat.{u} K) G :=
      NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    exact preservesColimitsOfShape_of_natIso e

end Bilinear

section TwoElementMonoid

variable (K : Type u) [Field K]

/-- Every element of the multiplicative monoid `{0, 1}` is `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (g : ZMod 2) : g = 0 ∨ g = 1 := by
  revert g
  decide

/-- In a representation of the multiplicative monoid `{0, 1}` the element `0` acts by an
idempotent. -/
theorem fdRep_zmod_two_ρ_zero_idem (X : FDRep K (ZMod 2)) (x : X) :
    X.ρ 0 (X.ρ 0 x) = X.ρ 0 x := by
  have h : (0 : ZMod 2) * 0 = 0 := by decide
  rw [← Module.End.mul_apply, ← map_mul, h]

/-- A linear map between representations of the multiplicative monoid `{0, 1}` that
commutes with the action of `0` is a morphism of representations. -/
noncomputable def fdRepZModTwoHom {X Y : FDRep K (ZMod 2)} (l : X →ₗ[K] Y)
    (hl : ∀ x, l (X.ρ 0 x) = Y.ρ 0 (l x)) : X ⟶ Y where
  hom := ObjectProperty.homMk (ModuleCat.ofHom l)
  comm g := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    show l (X.ρ g x) = Y.ρ g (l x)
    rcases zmod_two_eq_zero_or_one g with rfl | rfl
    · exact hl x
    · simp

theorem fdRepZModTwoHom_apply {X Y : FDRep K (ZMod 2)} (l : X →ₗ[K] Y)
    (hl : ∀ x, l (X.ρ 0 x) = Y.ρ 0 (l x)) (x : X) :
    (fdRepZModTwoHom K l hl).hom.hom.hom x = l x :=
  rfl

/-- Every finite-dimensional representation of the multiplicative monoid `{0, 1}` is a
projective object: a linear lift of a morphism along a surjection is made equivariant by
cutting it with the idempotent by which `0` acts and with the complementary idempotent. -/
theorem fdRep_zmod_two_projective (P : FDRep K (ZMod 2)) : Projective P where
  factors {E X} f e _ := by
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective e.hom.hom.hom
      (LinearMap.range_eq_top.mpr (fdRep_hom_surjective_of_epi e))
    have hs' : ∀ x, e.hom.hom.hom (s x) = x := fun x => LinearMap.congr_fun hs x
    let φ : P →ₗ[K] E := s ∘ₗ f.hom.hom.hom
    let l : P →ₗ[K] E :=
      E.ρ 0 ∘ₗ φ ∘ₗ P.ρ 0 + (LinearMap.id - E.ρ 0) ∘ₗ φ ∘ₗ (LinearMap.id - P.ρ 0)
    have hl : ∀ x, l (P.ρ 0 x) = E.ρ 0 (l x) := fun x => by
      simp [l, fdRep_zmod_two_ρ_zero_idem]
    refine ⟨fdRepZModTwoHom K l hl, ?_⟩
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    show e.hom.hom.hom (l x) = f.hom.hom.hom x
    simp [l, φ, fdRep_hom_comm_apply, hs', fdRep_zmod_two_ρ_zero_idem]

/-- The category of finite-dimensional representations of the multiplicative monoid
`{0, 1}` has enough projectives. -/
theorem fdRep_zmod_two_enoughProjectives : EnoughProjectives (FDRep K (ZMod 2)) :=
  ⟨fun X => ⟨{ p := X, projective := fdRep_zmod_two_projective K X, f := 𝟙 X }⟩⟩

/-- The line on which `0` acts by zero is a simple representation. -/
theorem zeroActionLine_simple : Simple (zeroActionLine K) :=
  fdRep_simple_of_simple_forget _
    (fgModuleCat_simple_of_finrank_eq_one (V := (zeroActionLine K).V) (Module.finrank_self K))

/-- A simple representation of the multiplicative monoid `{0, 1}` is the trivial
representation on the line, or the line on which `0` acts by zero. -/
theorem fdRep_zmod_two_simple_iso (X : FDRep K (ZMod 2)) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FDRep K (ZMod 2))) ∨ Nonempty (X ≅ zeroActionLine K) := by
  by_cases h : ∃ x : X, X.ρ 0 x ≠ 0
  · obtain ⟨x, hx⟩ := h
    refine Or.inl (fdRep_simple_iso_unit X (X.ρ 0 x) hx fun g => ?_)
    rcases zmod_two_eq_zero_or_one g with rfl | rfl
    · exact fdRep_zmod_two_ρ_zero_idem K X x
    · simp
  · have h0 : ∀ x : X, X.ρ 0 x = 0 := fun x => by
      by_contra hx
      exact h ⟨x, hx⟩
    obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
      by_contra hall
      have hz : ∀ x : X, x = 0 := fun x => by
        by_contra hx
        exact hall ⟨x, hx⟩
      apply id_nonzero X
      apply Action.Hom.ext
      apply FGModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      exact (hz _).trans (hz _).symm
    have hline : ∀ a : zeroActionLine K, (zeroActionLine K).ρ 0 a = 0 := fun a =>
      congrArg (fun l : (zeroActionLine K).V ⟶ (zeroActionLine K).V => l.hom.hom a)
        (zeroActionLine_ρ_zero K)
    let t : zeroActionLine K ⟶ X :=
      fdRepZModTwoHom K (LinearMap.toSpanSingleton K X x) fun a =>
        (congrArg (LinearMap.toSpanSingleton K X x) (hline a)).trans
          ((map_zero (LinearMap.toSpanSingleton K X x)).trans (h0 _).symm)
    have ht : t ≠ 0 := by
      intro ht0
      apply hx
      have h1 : t.hom.hom.hom (1 : K) = x := by
        show LinearMap.toSpanSingleton K X x 1 = x
        simp
      rw [← h1, ht0]
      rfl
    have := zeroActionLine_simple K
    have := isIso_of_hom_simple ht
    exact Or.inr ⟨(asIso t).symm⟩

/-- The multiplicative monoid `{0, 1}` has two simple finite-dimensional representations
up to isomorphism. -/
theorem fdRep_zmod_two_finite_simples :
    ∃ (n : ℕ) (S : Fin n → FDRep K (ZMod 2)),
      (∀ i, Simple (S i)) ∧ ∀ X : FDRep K (ZMod 2), Simple X → ∃ i, Nonempty (X ≅ S i) := by
  refine ⟨2, ![𝟙_ (FDRep K (ZMod 2)), zeroActionLine K], fun i => ?_, fun X hX => ?_⟩
  · fin_cases i
    · exact fdRep_simple_unit K (ZMod 2)
    · exact zeroActionLine_simple K
  · rcases fdRep_zmod_two_simple_iso K X with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- The finite-dimensional representations of the multiplicative monoid `{0, 1}` form a
finite abelian linear category. -/
theorem fdRep_zmod_two_isFiniteAbelian : IsFiniteAbelian K (FDRep K (ZMod 2)) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom _ _ := inferInstance
  hasFiniteLength := fdRep_induction_simple_extension K _ .zero .step
  enoughProjectives := fdRep_zmod_two_enoughProjectives K
  finite_simples := fdRep_zmod_two_finite_simples K

end TwoElementMonoid

namespace FiniteModules

open DualNumber

open scoped TensorProduct ChangeOfRings

variable (k : Type u) [Field k]

/-- The augmentation of the dual numbers, `x + y ε ↦ x`. -/
noncomputable def augmentation : DualNumber k →+* k :=
  (TrivSqZeroExt.fstHom k k k : DualNumber k →+* k)

@[simp]
theorem augmentation_apply (a : DualNumber k) : augmentation k a = TrivSqZeroExt.fst a :=
  rfl

/-- A finite-dimensional vector space, as a module over the dual numbers through the
augmentation, is finitely generated. -/
theorem finite_restrictScalars_augmentation (V : ModuleCat.{u} k) [Module.Finite k V] :
    Module.Finite (DualNumber k) ((ModuleCat.restrictScalars (augmentation k)).obj V) := by
  let : Module (DualNumber k) V := Module.compHom V (augmentation k)
  have : IsScalarTower k (DualNumber k) V :=
    ⟨fun r a v => by
      change augmentation k (r • a) • v = r • (augmentation k a • v)
      rw [← smul_assoc]
      rfl⟩
  exact Module.Finite.of_restrictScalars_finite k (DualNumber k) V

/-- Extension of scalars along the augmentation of the dual numbers, `M ↦ M / ε M`, on
finitely generated modules. -/
noncomputable def extendAugmentation : FGModuleCat.{u} (DualNumber k) ⥤ FGModuleCat.{u} k :=
  (ModuleCat.isFG k).lift
    ((ModuleCat.isFG (DualNumber k)).ι ⋙ ModuleCat.extendScalars (augmentation k))
    (fun M => finite_extendScalars (augmentation k) M.obj)

/-- Restriction of scalars along the augmentation of the dual numbers: a vector space as a
module on which `ε` acts by zero. -/
noncomputable def restrictAugmentation : FGModuleCat.{u} k ⥤ FGModuleCat.{u} (DualNumber k) :=
  (ModuleCat.isFG (DualNumber k)).lift
    ((ModuleCat.isFG k).ι ⋙ ModuleCat.restrictScalars (augmentation k))
    (fun V => finite_restrictScalars_augmentation k V.obj)

/-- Extension of scalars along the augmentation is left adjoint to restriction of
scalars. -/
noncomputable def augmentationAdjunction : extendAugmentation k ⊣ restrictAugmentation k :=
  (ModuleCat.extendRestrictScalarsAdj (augmentation k)).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)

theorem extendAugmentation_map_tmul {M N : FGModuleCat.{u} (DualNumber k)} (f : M ⟶ N)
    (s : k) (m : M) :
    ((extendAugmentation k).map f).hom.hom (s ⊗ₜ[DualNumber k, augmentation k] m) =
      s ⊗ₜ[DualNumber k, augmentation k] f.hom.hom m :=
  rfl

/-- Two morphisms out of an extension of scalars along the augmentation are equal when they
agree on the elements `s ⊗ m`. -/
theorem extendAugmentation_hom_ext {M : FGModuleCat.{u} (DualNumber k)} {V : FGModuleCat.{u} k}
    {f g : (extendAugmentation k).obj M ⟶ V}
    (h : ∀ (s : k) (m : M), f.hom.hom (s ⊗ₜ[DualNumber k, augmentation k] m) =
      g.hom.hom (s ⊗ₜ[DualNumber k, augmentation k] m)) : f = g := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero f.hom.hom).trans (map_zero g.hom.hom).symm
  | tmul s m => exact h s m
  | add x y hx hy =>
    exact (map_add f.hom.hom x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add g.hom.hom x y).symm)

theorem restrictAugmentation_additive : (restrictAugmentation k).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

theorem extendAugmentation_additive : (extendAugmentation k).Additive :=
  have := restrictAugmentation_additive k
  (augmentationAdjunction k).left_adjoint_additive

theorem isRightExactLinear_extendAugmentation : IsRightExactLinear k (extendAugmentation k) := by
  have hadd := extendAugmentation_additive k
  have hc : PreservesColimitsOfSize.{0, 0} (extendAugmentation k) :=
    (augmentationAdjunction k).leftAdjoint_preservesColimits
  refine ⟨hadd, ⟨fun {M N} f r => ?_⟩, PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩
  refine extendAugmentation_hom_ext k fun s m => ?_
  have h1 : ((extendAugmentation k).map (r • f)).hom.hom (s ⊗ₜ[DualNumber k, augmentation k] m) =
      s ⊗ₜ[DualNumber k, augmentation k] (algebraMap k (DualNumber k) r • f.hom.hom m) := rfl
  have h2 : (r • (extendAugmentation k).map f).hom.hom (s ⊗ₜ[DualNumber k, augmentation k] m) =
      (r * s) ⊗ₜ[DualNumber k, augmentation k] (f.hom.hom m) := rfl
  have h3 : s ⊗ₜ[DualNumber k, augmentation k] (algebraMap k (DualNumber k) r • f.hom.hom m) =
      (r * s) ⊗ₜ[DualNumber k, augmentation k] (f.hom.hom m) := by
    let _ : Module (DualNumber k) k := Module.compHom k (augmentation k)
    exact (TensorProduct.smul_tmul (algebraMap k (DualNumber k) r) s (f.hom.hom m)).symm
  exact h1.trans (h3.trans h2.symm)

theorem isRightExactLinear_restrictAugmentation :
    IsRightExactLinear k (restrictAugmentation k) := by
  have hadd := restrictAugmentation_additive k
  have := isNoetherianRing_dualNumber k
  refine ⟨hadd, ⟨fun {M N} f r => ?_⟩, ?_⟩
  · rfl
  · apply preservesFiniteColimits_of_exact
    intro X Y Z r p hex hsurj
    exact ⟨hex, hsurj⟩

/-- In the dual numbers, an element killed by `ε` is a multiple of `ε`. -/
theorem dualNumber_ker_le_range :
    LinearMap.ker (LinearMap.toSpanSingleton (DualNumber k) (DualNumber k) ε) ≤
      LinearMap.range (LinearMap.toSpanSingleton (DualNumber k) (DualNumber k) ε) := by
  intro a ha
  have h1 : a * ε = 0 := by simpa [LinearMap.toSpanSingleton_apply] using ha
  have h2 : TrivSqZeroExt.fst a = 0 := by
    have := congrArg TrivSqZeroExt.snd h1
    simpa using this
  refine ⟨TrivSqZeroExt.inl (TrivSqZeroExt.snd a), ?_⟩
  ext <;> simp [LinearMap.toSpanSingleton_apply, h2]

/-- An additive functor on the finitely generated modules over the dual numbers that
preserves finite limits and finite colimits and takes multiplication by `ε` on `k[ε]` to
zero takes the module `k[ε]` to a zero object. Multiplication by `ε` is the composite of its
corestriction `p` to its range and of the inclusion `ι` of the range, and `p` is a cokernel
of `ι`. The functor kills `p`, because it preserves the monomorphism `ι`, and kills `ι`,
because it preserves the epimorphism `p`; as it preserves the cokernel, it kills `k[ε]`. -/
theorem isZero_obj_of_map_mulRight_eps {D : Type*} [Category D] [Preadditive D]
    (G : FGModuleCat.{u} (DualNumber k) ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (h0 : G.map (mulRight (ε : DualNumber k)) = 0) :
    IsZero (G.obj (FGModuleCat.of (DualNumber k) (DualNumber k))) := by
  have hN : IsNoetherianRing (DualNumber k) := isNoetherianRing_dualNumber k
  let f : DualNumber k →ₗ[DualNumber k] DualNumber k :=
    LinearMap.toSpanSingleton (DualNumber k) (DualNumber k) ε
  have hff : ∀ a : DualNumber k, f (f a) = 0 := fun a => by
    simp [f, LinearMap.toSpanSingleton_apply, mul_assoc]
  let K : FGModuleCat.{u} (DualNumber k) := FGModuleCat.of (DualNumber k) (LinearMap.range f)
  let p : FGModuleCat.of (DualNumber k) (DualNumber k) ⟶ K := FGModuleCat.ofHom f.rangeRestrict
  let ι : K ⟶ FGModuleCat.of (DualNumber k) (DualNumber k) :=
    FGModuleCat.ofHom (LinearMap.range f).subtype
  have hpι : p ≫ ι = mulRight (ε : DualNumber k) := rfl
  have hιp : ι ≫ p = 0 := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨a, ha⟩ := y.2
    apply Subtype.ext
    show f y.1 = 0
    rw [← ha]
    exact hff a
  have hsurj : Function.Surjective p.hom.hom := f.surjective_rangeRestrict
  have hker : LinearMap.ker p.hom.hom ≤ LinearMap.range ι.hom.hom := by
    intro a ha
    have ha' : f a = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 ha)
    obtain ⟨b, hb⟩ := dualNumber_ker_le_range k (LinearMap.mem_ker.2 ha')
    exact ⟨⟨a, b, hb⟩, rfl⟩
  obtain ⟨hc⟩ := nonempty_isColimit_of_surjective ι p hιp hsurj hker
  have hmono : Mono ι := mono_of_injective ι (Submodule.subtype_injective _)
  have hepi : Epi p := epi_of_surjective p hsurj
  have h1 : G.map p ≫ G.map ι = 0 := by rw [← G.map_comp, hpι, h0]
  have hGp : G.map p = 0 := (cancel_mono (G.map ι)).1 (h1.trans zero_comp.symm)
  have hGι : G.map ι = 0 := (cancel_epi (G.map p)).1 (h1.trans comp_zero.symm)
  have hc' := CokernelCofork.mapIsColimit _ hc G
  obtain ⟨d, hd⟩ : ∃ d : G.obj K ⟶ G.obj (FGModuleCat.of (DualNumber k) (DualNumber k)),
      G.map p ≫ d = 𝟙 _ := by
    obtain ⟨d, hd⟩ := CokernelCofork.IsColimit.desc' hc'
      (𝟙 (G.obj (FGModuleCat.of (DualNumber k) (DualNumber k)))) (by rw [hGι, zero_comp])
    exact ⟨d, hd⟩
  rw [hGp, zero_comp] at hd
  exact (IsZero.iff_id_eq_zero _).2 hd.symm

/-- In the extension of scalars along the augmentation, the elements `s ⊗ ε m` vanish. -/
theorem tmul_eps_smul {N : FGModuleCat.{u} (DualNumber k)} (s : k) (n : N) :
    s ⊗ₜ[DualNumber k, augmentation k] ((ε : DualNumber k) • n) = 0 := by
  let _ : Module (DualNumber k) k := Module.compHom k (augmentation k)
  have h : (ε : DualNumber k) • s = 0 := by
    change augmentation k ε * s = 0
    simp
  exact (TensorProduct.smul_tmul (ε : DualNumber k) s n).symm.trans
    (by rw [h, TensorProduct.zero_tmul])

/-- Extension of scalars along the augmentation takes multiplication by `ε` to zero. -/
theorem extendAugmentation_map_mulRight_eps :
    (extendAugmentation k).map (mulRight (ε : DualNumber k)) = 0 := by
  refine extendAugmentation_hom_ext k fun s m => ?_
  have h : (mulRight (ε : DualNumber k)).hom.hom m =
      (ε : DualNumber k) • (show (FGModuleCat.of (DualNumber k) (DualNumber k) : Type u) from m) :=
    mul_comm m ε
  exact (congrArg (fun x => s ⊗ₜ[DualNumber k, augmentation k] x) h).trans
    (tmul_eps_smul k (N := FGModuleCat.of (DualNumber k) (DualNumber k)) s m)

/-- Extension of scalars along the augmentation does not take the module `k[ε]` to zero. -/
theorem not_isZero_extendAugmentation_obj :
    ¬ IsZero ((extendAugmentation k).obj (FGModuleCat.of (DualNumber k) (DualNumber k))) := by
  intro hz
  rw [isZero_iff_subsingleton] at hz
  let _ : Module (DualNumber k) k := Module.compHom k (augmentation k)
  have h0 : (1 : k) ⊗ₜ[DualNumber k, augmentation k] (1 : DualNumber k) = 0 :=
    @Subsingleton.elim _ hz _ _
  have h1 := congrArg (TensorProduct.rid (DualNumber k) k) h0
  rw [TensorProduct.rid_tmul, map_zero] at h1
  have h2 : (1 : DualNumber k) • (1 : k) = 1 := by
    change augmentation k 1 * 1 = 1
    simp
  exact one_ne_zero (h2.symm.trans h1)

/-- Extension of scalars along the augmentation of the dual numbers is not left exact. -/
theorem not_preservesFiniteLimits_extendAugmentation :
    ¬ PreservesFiniteLimits (extendAugmentation k) := by
  intro h
  have := extendAugmentation_additive k
  have := (isRightExactLinear_extendAugmentation k).2.2
  exact not_isZero_extendAugmentation_obj k
    (isZero_obj_of_map_mulRight_eps k _ (extendAugmentation_map_mulRight_eps k))

/-- There is a right exact linear functor from the finitely generated modules over the dual
numbers to the finite-dimensional vector spaces that is not left exact: extension of scalars
along the augmentation. -/
theorem exists_isRightExactLinear_not_preservesFiniteLimits :
    ∃ G : FGModuleCat.{u} (DualNumber k) ⥤ FGModuleCat.{u} k,
      IsRightExactLinear k G ∧ ¬ PreservesFiniteLimits G :=
  ⟨extendAugmentation k, isRightExactLinear_extendAugmentation k,
    not_preservesFiniteLimits_extendAugmentation k⟩

end FiniteModules

end TensorCat
