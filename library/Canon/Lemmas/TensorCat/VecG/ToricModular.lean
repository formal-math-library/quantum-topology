import Canon.Lemmas.TensorCat.VecG.ToricPivotal
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SphericalDimNeZero
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Modular data of the twisted quantum double of a finite group and of the toric code

The category `TensorCat.VecG k ω` of `G`-graded vector spaces with associator twisted by a
3-cocycle `ω` is a spherical fusion category for its canonical pivotal structure
(`TensorCat.VecG.pivotalCategory`), of dimension the order of `G`
(`TensorCat.VecG.pivotalCategoryDim_eq_card`).  Müger's theorem on the Drinfeld centre of a
spherical fusion category therefore applies: over an algebraically closed field in which the
order of `G` is invertible, the centre, with the twist of the pivotal structure that it
inherits, is modular (`TensorCat.VecG.isModular_pivotalTwist_drinfeldCenter`), of dimension the
square of the order of `G`, with both Gauss sums equal to the order of `G`; over the complex
numbers its central charge is `1` (`TensorCat.VecG.centralCharge_pivotalTwist_drinfeldCenter`).

The traces of the centre are computed on underlying matrices
(`TensorCat.VecG.ribbonTrace_pivotalTwist_drinfeldCenter`).  For the group with two elements and
the trivial cocycle this gives the modular data of the toric code on its four simple objects:
twists `1, 1, 1, -1`, dimensions `1`, and S-matrix entries `(-1)^(s₁ t₂ + s₂ t₁)`
(`TensorCat.VecG.exists_toric_modular_data`).

No declaration of this file is a notion of a source.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

section Dimension

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- Every representative of a class of simple objects of `Vec_G^ω` has dimension `1`. -/
theorem scalarDim_simpleClass_out (a : SimpleClass (VecG k ω)) :
    PivotalCategoryB.scalarDim k a.out = 1 := by
  obtain ⟨g, rfl⟩ := (simpleClassEquiv k ω).surjective a
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k ω g
  rw [PivotalCategoryB.scalarDim_eq_of_iso k e, scalarDim_eq, Fintype.card_unique, Nat.cast_one]

/-- The dimension of the spherical fusion category `Vec_G^ω` of a finite group is the order of
the group. -/
theorem pivotalCategoryDim_eq_card [Finite G] :
    PivotalCategoryB.categoryDim k (fun a : SimpleClass (VecG k ω) => a.out) =
      (Nat.card G : k) := by
  have h : ∀ a : SimpleClass (VecG k ω), PivotalCategoryB.scalarDim k a.out ^ 2 = 1 := fun a => by
    rw [scalarDim_simpleClass_out, one_pow]
  have : Fintype (SimpleClass (VecG k ω)) := Fintype.ofFinite _
  rw [PivotalCategoryB.categoryDim, finsum_congr h, finsum_eq_sum_of_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card,
    Nat.card_congr (simpleClassEquiv k ω)]

/-- The dimension of `Vec_G^ω` is not zero when the order of the group is invertible. -/
theorem categoryDim_ne_zero [Finite G] (hG : (Nat.card G : k) ≠ 0) :
    PivotalCategoryB.categoryDim k (fun a : SimpleClass (VecG k ω) => a.out) ≠ 0 := by
  rw [pivotalCategoryDim_eq_card]
  exact hG

end Dimension

section Double

variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]
  (ω : mulCocycles₃ G kˣ)

/-- **The twisted quantum double of a finite group is modular.** Over an algebraically closed
field in which the order of the finite group `G` is invertible, the Drinfeld centre of
`Vec_G^ω`, with its braiding and the twist of the pivotal structure that it inherits from the
canonical pivotal structure of `Vec_G^ω`, is a modular category. -/
theorem isModular_pivotalTwist_drinfeldCenter (hG : (Nat.card G : k) ≠ 0) :
    IsModular k (pivotalTwist (DrinfeldCenter (VecG k ω)) pivotalIso pivotalIso_naturality) :=
  DrinfeldCenter.isModular_pivotalTwist k inferInstance (categoryDim_ne_zero k ω hG)

/-- The dimension of the Drinfeld centre of `Vec_G^ω` is the square of the order of `G`. -/
theorem categoryDim_drinfeldCenter (hG : (Nat.card G : k) ≠ 0) :
    PivotalCategoryB.categoryDim k
        (fun a : SimpleClass (DrinfeldCenter (VecG k ω)) => a.out) = (Nat.card G : k) ^ 2 := by
  rw [DrinfeldCenter.categoryDim_eq_sq k inferInstance (categoryDim_ne_zero k ω hG),
    pivotalCategoryDim_eq_card]

/-- The two Gauss sums of the Drinfeld centre of `Vec_G^ω` are the order of `G`. -/
theorem gaussSum_pivotalTwist_drinfeldCenter (hG : (Nat.card G : k) ≠ 0) (ε : ℤˣ) :
    gaussSum k (pivotalTwist (DrinfeldCenter (VecG k ω))
      pivotalIso pivotalIso_naturality) ε = (Nat.card G : k) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [DrinfeldCenter.gaussSum_pivotalTwist_one k inferInstance (categoryDim_ne_zero k ω hG),
      pivotalCategoryDim_eq_card]
  · rw [DrinfeldCenter.gaussSum_pivotalTwist_neg_one k inferInstance
      (categoryDim_ne_zero k ω hG), pivotalCategoryDim_eq_card]

/-- The dimension `∑ d(X)²` of the Drinfeld centre of `Vec_G^ω`, computed with the twist of its
pivotal structure, is the square of the order of `G`. -/
theorem premodularDim_pivotalTwist_drinfeldCenter (hG : (Nat.card G : k) ≠ 0) :
    premodularDim k (pivotalTwist (DrinfeldCenter (VecG k ω))
      pivotalIso pivotalIso_naturality) = (Nat.card G : k) ^ 2 := by
  rw [premodularDim, if_pos (isModular_pivotalTwist_drinfeldCenter k ω hG).1,
    premodularDimAux_pivotalTwist_eq_categoryDim, categoryDim_drinfeldCenter k ω hG]

end Double

section CentralCharge

variable {G : Type v} [Group G] [Finite G] (ω : mulCocycles₃ G ℂˣ)

/-- The multiplicative central charge of the Drinfeld centre of `Vec_G^ω` over the complex
numbers is `1`: its additive central charge vanishes. -/
theorem centralCharge_pivotalTwist_drinfeldCenter :
    centralCharge (RingHom.id ℂ) (pivotalTwist (DrinfeldCenter (VecG ℂ ω))
      pivotalIso pivotalIso_naturality) = 1 := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  have hre : (((Nat.card G : ℂ)) ^ 2).re = (Nat.card G : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [centralCharge, if_pos (isModular_pivotalTwist_drinfeldCenter ℂ ω hG).1]
  simp only [RingHom.id_apply]
  rw [gaussSum_pivotalTwist_drinfeldCenter ℂ ω hG,
    premodularDim_pivotalTwist_drinfeldCenter ℂ ω hG, hre,
    Real.sqrt_sq (Nat.cast_nonneg _), Complex.ofReal_natCast, div_self hG]

end CentralCharge

section Trace

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The right trace of an endomorphism of an object of the Drinfeld centre of `Vec_G^ω`, for
the pivotal structure that the centre inherits, is the trace of the matrix of the underlying
endomorphism of graded vector spaces. -/
theorem rightTrace_drinfeldCenter {X : DrinfeldCenter (VecG k ω)} (f : X ⟶ X) :
    PivotalCategoryB.rightTrace f =
      (mat ((DrinfeldCenter.forget (VecG k ω)).map f)).trace •
        𝟙 (𝟙_ (DrinfeldCenter (VecG k ω))) := by
  apply (DrinfeldCenter.forget (VecG k ω)).map_injective
  rw [DrinfeldCenter.forget_map_rightTrace, rightTrace_eq, DrinfeldCenter.forget_map_smul,
    CategoryTheory.Functor.map_id]
  rfl

/-- The trace of an endomorphism of an object of the Drinfeld centre of `Vec_G^ω` with respect
to the twist of the pivotal structure of the centre is the trace of the matrix of the
underlying endomorphism of graded vector spaces. -/
theorem ribbonTrace_pivotalTwist_drinfeldCenter {X : DrinfeldCenter (VecG k ω)} (f : X ⟶ X) :
    ribbonTrace (pivotalTwist (DrinfeldCenter (VecG k ω)) pivotalIso pivotalIso_naturality) f =
      (mat ((DrinfeldCenter.forget (VecG k ω)).map f)).trace •
        𝟙 (𝟙_ (DrinfeldCenter (VecG k ω))) := by
  rw [ribbonTrace, pivotalTwist_hom_app_comp_drinfeldMorphism]
  exact rightTrace_drinfeldCenter f

/-- An object of the Drinfeld centre of `Vec_G^ω` whose underlying graded vector space has one
basis vector has dimension `1` with respect to the twist of the pivotal structure of the
centre. -/
theorem ribbonDim_pivotalTwist_drinfeldCenter (X : DrinfeldCenter (VecG k ω))
    (hX : Fintype.card ((DrinfeldCenter.forget (VecG k ω)).obj X).ι = 1) :
    ribbonDim (pivotalTwist (DrinfeldCenter (VecG k ω)) pivotalIso pivotalIso_naturality) X =
      𝟙 (𝟙_ (DrinfeldCenter (VecG k ω))) := by
  rw [ribbonDim, ribbonTrace_pivotalTwist_drinfeldCenter, CategoryTheory.Functor.map_id,
    mat_id, Matrix.trace_one, hX, Nat.cast_one, one_smul]

/-- For two objects of the Drinfeld centre of `Vec_G^ω` whose underlying graded vector spaces
have one basis vector each and whose double braiding is a scalar `c`, the trace of the double
braiding with respect to the twist of the pivotal structure of the centre, their entry of the
S-matrix, is `c`. -/
theorem sPairing_pivotalTwist_drinfeldCenter (X Y : DrinfeldCenter (VecG k ω))
    (hX : Fintype.card ((DrinfeldCenter.forget (VecG k ω)).obj X).ι = 1)
    (hY : Fintype.card ((DrinfeldCenter.forget (VecG k ω)).obj Y).ι = 1) (c : k)
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y)) :
    sPairing (pivotalTwist (DrinfeldCenter (VecG k ω)) pivotalIso pivotalIso_naturality) X Y =
      c • 𝟙 (𝟙_ (DrinfeldCenter (VecG k ω))) := by
  have hXY : Fintype.card ((DrinfeldCenter.forget (VecG k ω)).obj (X ⊗ Y)).ι = 1 := by
    change Fintype.card (((DrinfeldCenter.forget (VecG k ω)).obj X).ι ×
      ((DrinfeldCenter.forget (VecG k ω)).obj Y).ι) = 1
    rw [Fintype.card_prod, hX, hY]
  rw [sPairing, h, ribbonTrace_pivotalTwist_drinfeldCenter, DrinfeldCenter.forget_map_smul,
    CategoryTheory.Functor.map_id, mat_smul, mat_id, Matrix.trace_smul, Matrix.trace_one, hXY,
    Nat.cast_one, smul_eq_mul, mul_one]

end Trace

section Toric

variable {k : Type u} [Field k]

/-- A point object of the category of vector spaces graded by the group with two elements has
one basis vector. -/
theorem card_pt_zmodTwoPointData (ω : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ) (a : Bool) :
    Fintype.card ((zmodTwoPointData k ω).pt a).ι = 1 := by
  cases a <;> rfl

/-- **The modular data of the toric code.** The Drinfeld centre of the category of vector
spaces graded by the group with two elements, with trivial associativity constraint, over a
field in which `2` is invertible, with the twist of the pivotal structure that it inherits
from the canonical pivotal structure of the graded vector spaces: there are four simple
objects, indexed by `ZMod 2 × ZMod 2`, such that every simple object is isomorphic to exactly
one of them; the tensor product of two of them is the one whose index is the sum; the object
of index `0` is the unit; the twists are `1, 1, 1, -1`; the double braiding of the objects of
indices `s` and `t` is the sign `(-1)^(s₁ t₂ + s₂ t₁)`; every one of them has dimension `1`;
and the entry of the S-matrix at `s`, `t` is `(-1)^(s₁ t₂ + s₂ t₁)`. -/
theorem exists_toric_modular_data (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ X : ZMod 2 × ZMod 2 →
        DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
      (∀ t, Simple (X t)) ∧
      (∀ Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
        Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      (∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t)) ∧
      Nonempty (X 0 ≅ 𝟙_ (DrinfeldCenter
        (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))) ∧
      (∀ t, (pivotalTwist (DrinfeldCenter
            (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
              pivotalIso pivotalIso_naturality).hom.app (X t) =
          ((-1 : k) ^ (t.1.val * t.2.val)) • 𝟙 (X t)) ∧
      (∀ s t, (β_ (X s) (X t)).hom ≫ (β_ (X t) (X s)).hom =
          ((-1 : k) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) • 𝟙 (X s ⊗ X t)) ∧
      (∀ t, ribbonDim (pivotalTwist (DrinfeldCenter
            (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
              pivotalIso pivotalIso_naturality) (X t) =
          𝟙 (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))))) ∧
      (∀ s t, sPairing (pivotalTwist (DrinfeldCenter
            (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
              pivotalIso pivotalIso_naturality) (X s) (X t) =
          ((-1 : k) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) •
            𝟙 (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))))) := by
  let _ : BraidedCategory (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)) :=
    braidedCategory (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)
  have hgg := braiding_single_single_one (k := k) zmodTwoGen
  obtain ⟨h₁, h₂, h₃, ⟨-, h₄⟩, -, -, h₇⟩ := (zmodTwoPointData k 1).toric_simples h2 hgg
  have hsq : ∀ s t : ZMod 2 × ZMod 2,
      (β_ ((zmodTwoPointData k 1).toricAnyon s) ((zmodTwoPointData k 1).toricAnyon t)).hom ≫
          (β_ ((zmodTwoPointData k 1).toricAnyon t) ((zmodTwoPointData k 1).toricAnyon s)).hom =
        ((-1 : k) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) •
          𝟙 ((zmodTwoPointData k 1).toricAnyon s ⊗ (zmodTwoPointData k 1).toricAnyon t) := by
    intro s t
    have hsign : (cond (decide (t.2 = 1)) ((zmodTwoPointData k 1).sgn (decide (s.1 = 1))) 1 *
        cond (decide (s.2 = 1)) ((zmodTwoPointData k 1).sgn (decide (t.1 = 1))) 1 : k) =
        (-1 : k) ^ (s.1.val * t.2.val + s.2.val * t.1.val) :=
      (congrArg₂ (· * ·) ((zmodTwoPointData k 1).toric_sign (s.1, t.2))
        ((zmodTwoPointData k 1).toric_sign (t.1, s.2))).trans
        ((pow_add (-1 : k) _ _).symm.trans (congrArg (fun n => (-1 : k) ^ (s.1.val * t.2.val + n))
          (Nat.mul_comm t.1.val s.2.val)))
    exact ((zmodTwoPointData k 1).braiding_anyon_sq hgg (decide (s.2 = 1)) (decide (s.1 = 1))
      (decide (t.2 = 1)) (decide (t.1 = 1))).trans (congrArg (fun c : k => c • 𝟙 _) hsign)
  have hcard : ∀ t : ZMod 2 × ZMod 2, Fintype.card ((DrinfeldCenter.forget
      (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))).obj
      ((zmodTwoPointData k 1).toricAnyon t)).ι = 1 := fun t =>
    card_pt_zmodTwoPointData 1 (decide (t.2 = 1))
  have hθ : pivotalTwist (DrinfeldCenter
      (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) pivotalIso pivotalIso_naturality =
      (zmodTwoPointData k 1).twist h2 :=
    (zmodTwoPointData k 1).pivotalTwist_eq_twist h2 hgg (pivotalTwist_hom_app_one _)
  exact ⟨(zmodTwoPointData k 1).toricAnyon, h₁, h₂, h₃, h₇,
    fun t => (congrArg (fun θ : 𝟭 _ ≅ 𝟭 _ => θ.hom.app _) hθ).trans (h₄ t), hsq,
    fun t => ribbonDim_pivotalTwist_drinfeldCenter _ (hcard t),
    fun s t => sPairing_pivotalTwist_drinfeldCenter _ _ (hcard s) (hcard t) _ (hsq s t)⟩

end Toric

end VecG

end TensorCat
