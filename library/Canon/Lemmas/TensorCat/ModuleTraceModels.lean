import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The two signs as a pivotal category acting on itself

The pointed category of the group of signs, with the pivotal structure of the sign character, acts
on itself; the scalar `χ(m)⁻¹ f` of an endomorphism `f` of `m` is its left trace.  The signs act
likewise on two isomorphic copies of every sign.
-/

namespace TensorCat.ModuleTraceModels

open CategoryTheory MonoidalCategory MonoidalLeftAction PointedSkel

/-- The pointed category of the signs over `ℚ`. -/
abbrev Signs : Type := PointedSkel ℚ ℤˣ

/-- The sign as a rational unit. -/
def signChar : ℤˣ →* ℚˣ :=
  Units.map (Int.castRingHom ℚ).toMonoidHom

/-- The pivotal structure of the sign character. -/
instance signsPivotal : PivotalCategoryB Signs :=
  charPivotal signChar

/-- The odd object. -/
abbrev odd : Signs := ⟨-1⟩

/-- The linear form `f ↦ χ(m)⁻¹ f` on the endomorphisms of `m`. -/
def signedScalar (m : Signs) : (m ⟶ m) →ₗ[ℚ] ℚ where
  toFun f := ((signChar m.as)⁻¹ : ℚˣ) * f.1
  map_add' f g := by simp [mul_add]
  map_smul' r f := by simp; ring

/-- The linear form `f ↦ f` on the endomorphisms of `m`. -/
def plainScalar (m : Signs) : (m ⟶ m) →ₗ[ℚ] ℚ where
  toFun f := f.1
  map_add' f g := by simp
  map_smul' r f := by simp

theorem signedScalar_comm {m n : Signs} (f : m ⟶ n) (g : n ⟶ m) :
    signedScalar m (f ≫ g) = signedScalar n (g ≫ f) := by
  by_cases h : m.as = n.as
  · simp [signedScalar, h, mul_comm f.1]
  · simp [signedScalar, val_eq_zero f h]

theorem signedScalar_nondegenerate {m n : Signs} (f : m ⟶ n)
    (hf : ∀ g : n ⟶ m, signedScalar m (f ≫ g) = 0) : f = 0 := by
  by_cases h : m.as = n.as
  · have h1 := hf (ofScalar h.symm 1)
    simp [signedScalar] at h1
    exact h1
  · exact hom_ext (val_eq_zero f h)

theorem plainScalar_comm {m n : Signs} (f : m ⟶ n) (g : n ⟶ m) :
    plainScalar m (f ≫ g) = plainScalar n (g ≫ f) := by
  simp [plainScalar, mul_comm f.1]

theorem plainScalar_nondegenerate {m n : Signs} (f : m ⟶ n)
    (hf : ∀ g : n ⟶ m, plainScalar m (f ≫ g) = 0) : f = 0 := by
  by_cases h : m.as = n.as
  · have h1 := hf (ofScalar h.symm 1)
    simp [plainScalar] at h1
    exact h1
  · exact hom_ext (val_eq_zero f h)

/-- Two copies of every sign, with the scalars as maps between copies of the same sign. -/
abbrev Copies : Type := InducedCategory Signs (Prod.fst : Signs × Bool → Signs)

instance : Preadditive Copies := Preadditive.inducedCategory _

instance : Linear ℚ Copies := Linear.inducedCategory _

/-- The signs act on both copies alike. -/
instance copiesAction : MonoidalLeftAction Signs Copies where
  actionObj c X := (c ⊗ X.1, X.2)
  actionHomLeft f X := InducedCategory.homMk (f ▷ X.1)
  actionHomRight c _ _ g := InducedCategory.homMk (c ◁ g.hom)
  actionHom f g := InducedCategory.homMk (f ⊗ₘ g.hom)
  actionAssocIso c c' X := InducedCategory.isoMk (α_ c c' X.1)
  actionUnitIso X := InducedCategory.isoMk (λ_ X.1)
  actionHom_def f g := InducedCategory.hom_ext (tensorHom_def f g.hom)
  actionHomRight_id c X := InducedCategory.hom_ext (MonoidalCategory.whiskerLeft_id c X.1)
  id_actionHomLeft c X := InducedCategory.hom_ext (id_whiskerRight c X.1)
  actionHom_comp f₁ f₂ g₁ g₂ :=
    InducedCategory.hom_ext (tensorHom_comp_tensorHom f₁ g₁.hom f₂ g₂.hom).symm
  actionAssocIso_hom_naturality f g h :=
    InducedCategory.hom_ext (associator_naturality f g h.hom)
  actionUnitIso_hom_naturality f :=
    InducedCategory.hom_ext (leftUnitor_naturality f.hom).symm
  whiskerLeft_actionHomLeft c _ _ f X := InducedCategory.hom_ext (whisker_assoc c f X.1)
  whiskerRight_actionHomLeft c f X :=
    InducedCategory.hom_ext (whiskerRight_tensor f c X.1 ▸ by simp)
  associator_actionHom c₁ c₂ c₃ X := InducedCategory.hom_ext (pentagon c₁ c₂ c₃ X.1)
  leftUnitor_actionHom c X := InducedCategory.hom_ext (leftUnitor_whiskerRight c X.1)
  rightUnitor_actionHom c X := InducedCategory.hom_ext (triangle c X.1).symm

/-- A sign in one of the two copies. -/
abbrev copy (m : Signs) (b : Bool) : Copies := (m, b)

/-- The second copy of a sign is isomorphic to the first. -/
def copyIso (m : Signs) : copy m false ≅ copy m true :=
  InducedCategory.isoMk (Iso.refl m)

/-- The scalar of an endomorphism in the two copies, weighted by `1` and by `c`. -/
def weightedScalar (c : ℚ) (X : Copies) : (X ⟶ X) →ₗ[ℚ] ℚ where
  toFun f := (if X.2 then c else 1) * signedScalar X.1 f.hom
  map_add' f g := by
    change _ * signedScalar X.1 (f.hom + g.hom) = _
    rw [map_add, mul_add]
  map_smul' r f := by
    change _ * signedScalar X.1 (r • f.hom) = r • (_ * signedScalar X.1 f.hom)
    rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem weightedScalar_nondegenerate {c : ℚ} (hc : c ≠ 0) {m n : Copies} (f : m ⟶ n)
    (hf : ∀ g : n ⟶ m, weightedScalar c m (f ≫ g) = 0) : f = 0 := by
  refine InducedCategory.hom_ext (signedScalar_nondegenerate f.hom fun g => ?_)
  have h := hf (InducedCategory.homMk g)
  have hw : (if m.2 then c else 1) ≠ 0 := by split <;> simp [hc]
  exact (mul_eq_zero.1 h).resolve_left hw

end TensorCat.ModuleTraceModels
