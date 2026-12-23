import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Thirteen
import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The relations of the torus for the modular category of `ℤ/3`

The twist of the coend and its Fourier conjugate satisfy the braid relation, and the sixth power of
their product is the identity.

## Main results

* `StatementNotions.mk_homCongr_trans`: the classes of the actions of automorphisms.
* `StatementNotions.circulant_twist_circulant`, `StatementNotions.garside_thirteen`: the relations.
* `StatementNotions.actionThirteen_relations`: the relations for the action on the points.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace StatementNotions

open TensorCat TensorCat.VecG Lyubashenko.Graded

section Action

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C] {U X : C}

/-- The classes of the actions of automorphisms multiply in the opposite order. -/
theorem mk_homCongr_trans (a b : X ≅ X) :
    (QuotientGroup.mk (Linear.homCongr k (Iso.refl U) (a ≪≫ b)) :
      LinearEquiv.ProjGenLinGroup k (U ⟶ X)) =
        QuotientGroup.mk (Linear.homCongr k (Iso.refl U) b) *
          QuotientGroup.mk (Linear.homCongr k (Iso.refl U) a) := by
  rw [← QuotientGroup.mk_mul]
  congr 1
  ext f
  simp [Linear.homCongr]

/-- The relations of the torus for the classes of two automorphisms. -/
theorem torus_relations {a b : X ≅ X} (h : a ≪≫ b ≪≫ a = b ≪≫ a ≪≫ b)
    (h4 : (a ≪≫ b ≪≫ a) ≪≫ (a ≪≫ b ≪≫ a) ≪≫ (a ≪≫ b ≪≫ a) ≪≫ (a ≪≫ b ≪≫ a) = Iso.refl X) :
    let κ (z : X ≅ X) : LinearEquiv.ProjGenLinGroup k (U ⟶ X) :=
      QuotientGroup.mk (Linear.homCongr k (Iso.refl U) z)
    κ a * κ b * κ a = κ b * κ a * κ b ∧ (κ a * κ b) ^ 6 = 1 := by
  intro κ
  have hκ : ∀ x y, κ (x ≪≫ y) = κ y * κ x := mk_homCongr_trans
  have hd : κ (a ≪≫ b ≪≫ a) = κ a * κ b * κ a := by rw [hκ, hκ]
  have h1 : κ a * κ b * κ a = κ b * κ a * κ b := by rw [← hd, h, hκ, hκ]
  have h2 : κ (Iso.refl X) = 1 := by
    have := hκ (Iso.refl X) (Iso.refl X)
    rwa [Iso.refl_trans, eq_comm, mul_eq_left] at this
  have h3 : ∀ d, κ (d ≪≫ d ≪≫ d ≪≫ d) = (κ d * κ d) ^ 2 := fun d => by
    rw [hκ, hκ, hκ, pow_two, mul_assoc]
  refine ⟨h1, ?_⟩
  calc (κ a * κ b) ^ 6 = (κ a * κ b * κ a * (κ b * κ a * κ b)) ^ 2 := by
        rw [show 6 = 3 * 2 from rfl, pow_mul]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = κ ((a ≪≫ b ≪≫ a) ≪≫ (a ≪≫ b ≪≫ a) ≪≫ (a ≪≫ b ≪≫ a) ≪≫ (a ≪≫ b ≪≫ a)) := by
        rw [← h1, ← hd, h3]
    _ = 1 := by rw [h4, h2]

end Action

attribute [local instance] fact_prime_thirteen

/-- With one factor the twist of the second strand is the twist of the coend. -/
theorem tail_twist_unit :
    (coendTwistIso cyclicThirteen ⊗ᵢ (twist cyclicThirteen).app (𝟙_ _)) ≪≫
      rightMonodromyIso cyclicThirteen (𝟙_ _) = coendTwistIso cyclicThirteen ▷ᵢ 𝟙_ _ := by
  ext1
  apply hom_ext
  intro (p : Multiplicative (ZMod 3) × PUnit.{1}) (q : Multiplicative (ZMod 3) × PUnit.{1})
  let Y : VecG (ZMod 13) (toCocycle cyclicThirteen) := 𝟙_ _
  let t : Y ⟶ Y := (twist cyclicThirteen).hom.app Y
  change mat (((coendTwistIso cyclicThirteen).hom ⊗ₘ t) ≫
    (rightMonodromyIso cyclicThirteen Y).hom) p q =
      mat ((coendTwistIso cyclicThirteen).hom ▷ 𝟙_ _) p q
  rw [rightMonodromyIso, monoIso_hom, mat_comp_mono, mat_whiskerRight]
  revert p q
  decide

/-- The braid relation. -/
theorem circulant_twist_circulant :
    circulantThirteen ≪≫ coendTwistIso cyclicThirteen ≪≫ circulantThirteen =
      coendTwistIso cyclicThirteen ≪≫ circulantThirteen ≪≫ coendTwistIso cyclicThirteen := by
  ext1
  apply hom_ext
  intro (h : Multiplicative (ZMod 3)) (g : Multiplicative (ZMod 3))
  change (∑ x : Multiplicative (ZMod 3), (if h = x then (11 : ZMod 13) else 8) *
    ∑ y : Multiplicative (ZMod 3), (if x = y then (cyclicThirteen.1.2 x x : ZMod 13) else 0) *
      if y = g then 11 else 8) =
    ∑ x : Multiplicative (ZMod 3), (if h = x then (cyclicThirteen.1.2 h h : ZMod 13) else 0) *
      ∑ y : Multiplicative (ZMod 3), (if x = y then 11 else 8) *
        if y = g then (cyclicThirteen.1.2 y y : ZMod 13) else 0
  revert h g
  decide

/-- The entries of the half twist. -/
private theorem mat_garside_thirteen (h g : Multiplicative (ZMod 3)) :
    mat (circulantThirteen ≪≫ coendTwistIso cyclicThirteen ≪≫ circulantThirteen).hom h g =
      11 * 9 ^ (h.toAdd * g.toAdd).val := by
  change (∑ x : Multiplicative (ZMod 3), (if h = x then (11 : ZMod 13) else 8) *
    ∑ y : Multiplicative (ZMod 3), (if x = y then (cyclicThirteen.1.2 x x : ZMod 13) else 0) *
      if y = g then 11 else 8) = _
  revert h g
  decide

/-- The fourth power of the half twist is the identity. -/
theorem garside_thirteen :
    let d := circulantThirteen ≪≫ coendTwistIso cyclicThirteen ≪≫ circulantThirteen
    d ≪≫ d ≪≫ d ≪≫ d = Iso.refl thirteenCoend := by
  intro d
  have h2 : ∀ h g : Multiplicative (ZMod 3), mat (d.hom ≫ d.hom) h g =
      if h = g⁻¹ then (12 : ZMod 13) else 0 := fun h g => by
    rw [mat_comp_apply]
    refine (Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) (mat_garside_thirteen h x)
      (mat_garside_thirteen x g)).trans ?_
    revert h g
    decide
  ext1
  change d.hom ≫ d.hom ≫ d.hom ≫ d.hom = 𝟙 _
  rw [← Category.assoc]
  apply hom_ext
  intro (h : Multiplicative (ZMod 3)) (g : Multiplicative (ZMod 3))
  rw [mat_comp_apply, mat_id_apply]
  refine (Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) (h2 h x) (h2 x g)).trans ?_
  revert h g
  decide

/-- The class of the action of an automorphism of the coend on its points. -/
def actionThirteen (z : thirteenCoend ≅ thirteenCoend) : LinearEquiv.ProjGenLinGroup (ZMod 13)
    (𝟙_ (VecG (ZMod 13) (toCocycle cyclicThirteen)) ⟶ thirteenCoend ⊗ 𝟙_ _) :=
  QuotientGroup.mk (Linear.homCongr (ZMod 13) (Iso.refl _) (z ▷ᵢ 𝟙_ _))

/-- **The relations of the torus** for the action of the twist and its Fourier conjugate. -/
theorem actionThirteen_relations :
    let a := actionThirteen circulantThirteen
    let b := actionThirteen (coendTwistIso cyclicThirteen)
    a * b * a = b * a * b ∧ (a * b) ^ 6 = 1 := by
  have hw : ∀ x y : thirteenCoend ≅ thirteenCoend,
      (x ▷ᵢ 𝟙_ (VecG (ZMod 13) (toCocycle cyclicThirteen))) ≪≫ (y ▷ᵢ 𝟙_ _) = (x ≪≫ y) ▷ᵢ 𝟙_ _ :=
    fun x y => by ext; simp
  exact torus_relations (by simp only [hw, circulant_twist_circulant])
    (by simp only [hw, garside_thirteen]; ext; simp)

end StatementNotions

end
