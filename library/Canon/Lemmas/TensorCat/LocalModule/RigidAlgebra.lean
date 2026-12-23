/-
Local modules over a rigid algebra form a ribbon category.
-/
import Canon.Lemmas.Checks.RigidAlgebras
import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist
import Canon.Lemmas.TensorCat.RightModule.Duals
import Canon.TensorCat.RightModule.Inclusion
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Duals and ribbon structure of local modules over a rigid algebra

Let `A` be a rigid algebra of a category `C` with a ribbon structure `θ`, with `θ_A = 𝟙`.  The dual
over `A` of a local module is local, so the local modules form a category with duals, and the twist
that they inherit from `C` commutes with them (Kirillov and Ostrik, Theorems 1.15 and 1.17).

## Main definitions and results

* `Published5.LocalMod.rightModPairing`: the dual of a right module over `A`.
* `Published5.LocalMod.rightRigidCategory`: the duals of local modules.
* `Published5.LocalMod.isRibbon_twistIso`: the inherited twist is a ribbon structure, whichever
  duals of local modules are chosen.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj TensorCat TensorCat.LocalMod

namespace Published5.LocalMod

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
variable {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A]

/-- The counit of a rigid algebra. -/
noncomputable def counit (h : IsRigidAlgebra k θ A) : A ⟶ 𝟙_ C :=
  h.2.2.2.1.choose

/-- The duality of a rigid algebra with itself. -/
@[instance_reducible]
noncomputable def selfDual (h : IsRigidAlgebra k θ A) : ExactPairing A A :=
  h.2.2.2.1.choose_spec.choose

/-- The counit of a rigid algebra is a left inverse of its unit. -/
theorem one_counit (h : IsRigidAlgebra k θ A) : η[A] ≫ counit h = 𝟙 (𝟙_ C) :=
  h.2.2.2.1.choose_spec.choose_spec.1

/-- The evaluation of the duality of a rigid algebra with itself is the product followed by the
counit. -/
theorem selfDual_evaluation (h : IsRigidAlgebra k θ A) :
    @ExactPairing.evaluation C _ _ A A (selfDual h) = μ[A] ≫ counit h :=
  h.2.2.2.1.choose_spec.choose_spec.2

variable [MonoidalPreadditive C]

/-- The form of a rigid algebra is non-degenerate. -/
theorem eq_zero_of_comp_counit (h : IsRigidAlgebra k θ A) {X : C} {x : X ⟶ A}
    (hx : x ▷ A ≫ μ[A] ≫ counit h = 0) : x = 0 := by
  let _ := selfDual h
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := A) (X' := A) ?_
  rw [selfDual_evaluation h, hx, MonoidalPreadditive.zero_whiskerRight, zero_comp]

/-- The counit of a rigid algebra is the only left inverse of its unit. -/
theorem eq_counit [MonoidalLinear k C] (h : IsRigidAlgebra k θ A) {e : A ⟶ 𝟙_ C}
    (he : η[A] ≫ e = 𝟙 (𝟙_ C)) : e = counit h := by
  let _ := selfDual h
  have hη : η[A] ≠ 0 := by
    intro h0
    have h1 : 𝟙 (𝟙_ C) = 0 := by rw [← he, h0, zero_comp]
    have : Subsingleton (𝟙_ C ⟶ A) := ⟨fun x y => by
      rw [← Category.id_comp x, ← Category.id_comp y, h1, zero_comp, zero_comp]⟩
    exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans h.2.2.1)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' η[A] hη).1 h.2.2.1
    (η_ A A ≫ e ▷ A ≫ (λ_ A).hom)
  have h1 : e = c • counit h := by
    calc e = 𝟙 _ ⊗≫ (η_ A A ▷ A ⊗≫ A ◁ ε_ A A) ⊗≫ e := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ η_ A A ▷ A ⊗≫ (A ◁ ε_ A A ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = (λ_ A).inv ≫ (η_ A A ≫ e ▷ A ≫ (λ_ A).hom) ▷ A ≫ ε_ A A := by
          rw [whisker_exchange]; monoidal
      _ = c • counit h := by
          rw [← hc, selfDual_evaluation h, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
            one_mul_assoc, Linear.comp_smul, Iso.inv_hom_id_assoc]
  rw [h1, Linear.comp_smul, one_counit] at he
  rw [h1, ← Category.comp_id (counit h), ← Linear.comp_smul, he]

variable [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The twist that the local modules over a rigid algebra with trivial twist inherit is a ribbon
structure, for any duals of local modules. -/
theorem isRibbon_twistIso (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A)
    [RightRigidCategory (LocalMod A)] : IsRibbon (twistIso (A := A) h.1.1 hA) := by
  refine ⟨isTwist_twistIso h.1.1 hA, fun M => ?_⟩
  have key : ∀ (N : LocalMod A) (g : M ⟶ M) (g' : N ⟶ N) (t : N ⊗ M ⟶ 𝟙_ (LocalMod A)),
      g.1 = θ.hom.app M.X → g'.1 = θ.hom.app N.X → g' ▷ M ≫ t = N ◁ g ≫ t := by
    intro N g g' t hg hg'
    refine eq_of_comp_counit (eq_zero_of_comp_counit h) ?_
    rw [← cancel_epi (tensorπ N M), comp_val, comp_val]
    erw [Category.assoc, Category.assoc, tensorπ_whiskerRight_assoc, tensorπ_whiskerLeft_assoc,
      hg, hg']
    exact twist_whiskerRight_comp_of_isRibbon h.1 _
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := M) (X' := (Mᘁ : LocalMod A)) ?_
  exact (rightAdjointMate_comp_evaluation _).trans
    (key (Mᘁ : LocalMod A) ((twistIso h.1.1 hA).hom.app M)
      ((twistIso h.1.1 hA).hom.app (Mᘁ : LocalMod A)) (ε_ M (Mᘁ : LocalMod A)) rfl rfl).symm

variable [MonoidalLinear k C]

/-- The duality over a rigid algebra `A` with trivial twist of a right module and its dual. -/
@[instance_reducible]
noncomputable def rightModPairing (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A)
    (M : RightMod A) : ExactPairing M (RightMod.dual M (M.Xᘁ : C)) :=
  letI := selfDual h
  RightMod.exactPairingDual M (M.Xᘁ : C) (selfDual_evaluation h) h.2.2.2.2
    (Checks.RigidAlgebras.coevaluation_comp_mul h.2.2.1 (one_counit h) (selfDual_evaluation h) hA)

/-- The counit of `A` turns the evaluation over `A` into the evaluation of `C`. -/
theorem tensorπ_rightModPairing (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A)
    (M : RightMod A) :
    RightMod.tensorπ (RightMod.dual M (M.Xᘁ : C)) M ≫
        (rightModPairing h hA M).evaluation'.1 ≫ (counit h : A ⟶ 𝟙_ C) = ε_ M.X (M.Xᘁ : C) := by
  let _ := selfDual h
  refine ((Category.assoc _ _ _).symm.trans ?_).trans
    (RightMod.dualPairing_comp M (M.Xᘁ : C) (selfDual_evaluation h))
  exact congrArg (· ≫ counit h) (RightMod.tensorπ_pairingDesc _ _ _)

/-- The dual of a local module `M`: the dual in `C` of the underlying object, with the transposed
action. -/
noncomputable def dual (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A) (M : LocalMod A) :
    LocalMod A :=
  letI := rightModPairing h hA ((toRightMod A).obj M)
  ofRightMod (RightMod.dual ((toRightMod A).obj M) (((toRightMod A).obj M).Xᘁ : C))
    (RightMod.isLocal_of_exactPairing_right ((toRightMod A).obj M) _ M.act_local)

/-- **A local module over a rigid algebra `A` with trivial twist has a dual**: a duality of `M` and
its dual whose evaluation over `A` becomes the evaluation of `C` by any left inverse of the unit. -/
theorem exists_exactPairing (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A) (M : LocalMod A) :
    ∃ P : ExactPairing M (dual h hA M), ∀ e : A ⟶ 𝟙_ C, η[A] ≫ e = 𝟙 (𝟙_ C) →
      RightMod.tensorπ ((toRightMod A).obj (dual h hA M)) ((toRightMod A).obj M) ≫
        P.evaluation'.1 ≫ e = ε_ M.X (M.Xᘁ : C) := by
  let _ : ExactPairing ((toRightMod A).obj M) ((toRightMod A).obj (dual h hA M)) :=
    rightModPairing h hA ((toRightMod A).obj M)
  let P := ExactPairing.ofFullyFaithful (toRightMod A) M (dual h hA M)
  refine ⟨P, fun e he => ?_⟩
  rw [eq_counit h he]
  refine Eq.trans ?_ (tensorπ_rightModPairing h hA ((toRightMod A).obj M))
  have h1 : P.evaluation'.1 = (rightModPairing h hA ((toRightMod A).obj M)).evaluation'.1 := by
    refine (congrArg Subtype.val ((toRightMod A).map_preimage _)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact congrArg (fun t => RightMod.tensorπ ((toRightMod A).obj (dual h hA M)) _ ≫ t ≫ counit h) h1

/-- The duals of the local modules over a rigid algebra `A` with trivial twist: the dual of `M` is
the dual in `C` of the underlying object, with the transposed action, and the evaluation over `A`
becomes that of `C` by the left inverse of the unit of `A`. -/
@[instance_reducible]
noncomputable def rightRigidCategory (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A) :
    RightRigidCategory (LocalMod A) where
  rightDual M := { rightDual := dual h hA M, exact := (exists_exactPairing h hA M).choose }

end Published5.LocalMod
