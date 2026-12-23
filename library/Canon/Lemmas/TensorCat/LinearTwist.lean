/-
A linear category with its scalars twisted by a ring endomorphism.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Twisting the scalars of a linear category

For a ring endomorphism `σ` of `k` and a category `C`, the category `TensorCat.LinearTwist σ C`
is a copy of `C`: same objects, morphisms, composition, sums and, when `C` has them, tensor
products and braiding. Only the action of scalars changes when `C` is `k`-linear: in the copy
the scalar `a` acts on morphisms as `σ a` acts in `C`. The identity functor, seen as a
functor `TensorCat.LinearTwist.toTwist σ C` from `C` to the copy, is a braided monoidal
equivalence of categories which is additive, but it is linear only if `σ a` and `a` act alike
on `C`. The same holds for the identity functor `TensorCat.LinearTwist.fromTwist σ C` from
the copy back to `C`.

Two cases are worked out over Mathlib alone, as material for examples and counter-models.

* For complex conjugation on complex vector spaces, the identity functor to the copy is
  not linear (`TensorCat.LinearTwist.not_linear_toTwist_conj`).
* If `σ` is not surjective, and some object of `C` with non-zero identity has only scalar
  endomorphisms, then no full and faithful additive functor from `C` to the copy is linear
  (`TensorCat.LinearTwist.surjective_of_fullyFaithful`). This applies to the vector spaces
  over the rational functions over `ZMod 2` and the Frobenius endomorphism, which is not
  surjective because the variable is not a square.
* In that case the endomorphisms of the unit object, a line for the usual scalars, contain
  two linearly independent elements for the twisted scalars
  (`TensorCat.LinearTwist.linearIndependent_id_smul_id`): the two spaces of endomorphisms
  are not linearly isomorphic, and the rank of the twisted one is larger.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A copy of the category `C`, whose linear structure over `k` is the one of `C` twisted by
the ring endomorphism `σ` of `k`. -/
def LinearTwist {k : Type w} [Semiring k] (_σ : k →+* k) (C : Type u) : Type u := C

namespace LinearTwist

section Structure

variable {k : Type w} [Semiring k] (σ : k →+* k) (C : Type u) [Category.{v} C]

instance category : Category.{v} (LinearTwist σ C) :=
  inferInstanceAs (Category.{v} C)

instance preadditive [Preadditive C] : Preadditive (LinearTwist σ C) :=
  inferInstanceAs (Preadditive C)

instance monoidalCategory [MonoidalCategory C] : MonoidalCategory (LinearTwist σ C) :=
  inferInstanceAs (MonoidalCategory C)

instance braidedCategory [MonoidalCategory C] [BraidedCategory C] :
    BraidedCategory (LinearTwist σ C) :=
  inferInstanceAs (BraidedCategory C)

/-- The module structure on the morphisms of a `k`-linear category `C` in which the scalar
`a` acts as `σ a`. -/
@[instance_reducible]
def homModule [Preadditive C] [Linear k C] (X Y : C) : Module k (X ⟶ Y) :=
  Module.compHom (X ⟶ Y) σ

/-- The twisted linear structure: the scalar `a` acts on the morphisms of the copy as `σ a`
acts on the morphisms of `C`. -/
instance linear [Preadditive C] [Linear k C] : Linear k (LinearTwist σ C) where
  homModule X Y := homModule σ C X Y
  smul_comp X Y Z r f g := Linear.smul_comp (C := C) X Y Z (σ r) f g
  comp_smul X Y Z f r g := Linear.comp_smul (C := C) X Y Z f (σ r) g

/-- The identity functor, from `C` to its copy with twisted scalars. -/
def toTwist : C ⥤ LinearTwist σ C := 𝟭 C

instance toTwist_faithful : (toTwist σ C).Faithful :=
  inferInstanceAs (𝟭 C).Faithful

instance toTwist_full : (toTwist σ C).Full :=
  inferInstanceAs (𝟭 C).Full

instance toTwist_isEquivalence : (toTwist σ C).IsEquivalence :=
  inferInstanceAs (𝟭 C).IsEquivalence

instance toTwist_additive [Preadditive C] : (toTwist σ C).Additive :=
  inferInstanceAs (𝟭 C).Additive

instance toTwist_monoidal [MonoidalCategory C] : (toTwist σ C).Monoidal :=
  inferInstanceAs (𝟭 C).Monoidal

instance toTwist_braided [MonoidalCategory C] [BraidedCategory C] : (toTwist σ C).Braided :=
  inferInstanceAs (𝟭 C).Braided

/-- The identity functor, from the copy of `C` with twisted scalars back to `C`. -/
def fromTwist : LinearTwist σ C ⥤ C := 𝟭 C

instance fromTwist_faithful : (fromTwist σ C).Faithful :=
  inferInstanceAs (𝟭 C).Faithful

instance fromTwist_full : (fromTwist σ C).Full :=
  inferInstanceAs (𝟭 C).Full

instance fromTwist_isEquivalence : (fromTwist σ C).IsEquivalence :=
  inferInstanceAs (𝟭 C).IsEquivalence

instance fromTwist_additive [Preadditive C] : (fromTwist σ C).Additive :=
  inferInstanceAs (𝟭 C).Additive

instance fromTwist_monoidal [MonoidalCategory C] : (fromTwist σ C).Monoidal :=
  inferInstanceAs (𝟭 C).Monoidal

instance fromTwist_braided [MonoidalCategory C] [BraidedCategory C] :
    (fromTwist σ C).Braided :=
  inferInstanceAs (𝟭 C).Braided

variable {C}

/-- In the copy, the scalar `a` acts on a morphism as `σ a` acts on it in `C`. -/
theorem toTwist_map_smul [Preadditive C] [Linear k C] (a : k) {X Y : C} (f : X ⟶ Y) :
    (toTwist σ C).map (σ a • f) = a • (toTwist σ C).map f :=
  rfl

end Structure

section Field

variable {k : Type w} [Field k] (σ : k →+* k) (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C]

/-- If the identity functor from `C` to its copy with scalars twisted by `σ` is linear, then
`σ a` and `a` act alike on every identity morphism of `C`. -/
theorem smul_id_eq_of_linear_toTwist [(toTwist σ C).Linear k] (a : k) (X : C) :
    σ a • 𝟙 X = a • 𝟙 X := by
  have h := (toTwist σ C).map_smul a (𝟙 X)
  exact h.symm

/-- If some full and faithful additive functor from `C` to its copy with scalars twisted by
`σ` is linear, and some object of `C` with non-zero identity has only scalar endomorphisms,
then `σ` is surjective. -/
theorem surjective_of_fullyFaithful (F : C ⥤ LinearTwist σ C) [F.Full] [F.Faithful]
    [F.Additive] [F.Linear k] (X : C) (hX : 𝟙 X ≠ 0)
    (hs : ∀ f : X ⟶ X, ∃ a : k, f = a • 𝟙 X) : Function.Surjective σ := by
  intro c
  let g : F.obj X ⟶ F.obj X := (toTwist σ C).map (c • 𝟙 (show C from F.obj X))
  obtain ⟨f, hf⟩ := F.map_surjective g
  obtain ⟨a, rfl⟩ := hs f
  have h1 : F.map (a • 𝟙 X) = (toTwist σ C).map (σ a • 𝟙 (show C from F.obj X)) := by
    rw [F.map_smul, F.map_id]
    rfl
  have h3 : 𝟙 (F.obj X) ≠ 0 := by
    intro h0
    apply hX
    apply F.map_injective
    rw [F.map_id, h0, F.map_zero]
  have h4 : σ a • 𝟙 (show C from F.obj X) = c • 𝟙 (show C from F.obj X) :=
    h1.symm.trans hf
  refine ⟨a, ?_⟩
  by_contra hne
  apply h3
  have h5 : (σ a - c) • 𝟙 (show C from F.obj X) = 0 := by
    rw [sub_smul, h4, sub_self]
  exact (smul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 hne)

variable {C}

/-- For the twisted scalars, the identity of an object `X` and its multiple by a scalar `c`
outside the image of `σ` are linearly independent, when the identity of `X` is not zero. -/
theorem linearIndependent_id_smul_id (X : C) (hX : 𝟙 X ≠ 0) (c : k) (hc : c ∉ Set.range σ) :
    LinearIndependent k ![(toTwist σ C).map (𝟙 X), (toTwist σ C).map (c • 𝟙 X)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 : (σ s + σ t * c) • 𝟙 X = 0 := by
    rw [add_smul, mul_smul]
    exact h
  have h2 : σ s + σ t * c = 0 := (smul_eq_zero.1 h1).resolve_right hX
  have ht : t = 0 := by
    by_contra ht
    apply hc
    refine ⟨-(s / t), ?_⟩
    have hσt : σ t ≠ 0 := (map_ne_zero σ).2 ht
    rw [map_neg, map_div₀]
    field_simp
    linear_combination -h2
  refine ⟨?_, ht⟩
  rw [ht, map_zero, zero_mul, add_zero] at h2
  exact (map_eq_zero σ).1 h2

/-- If the endomorphisms of an object `X` of `C` with non-zero identity are the scalar
multiples of the identity, and they are linearly isomorphic to themselves with scalars
twisted by `σ`, then `σ` is surjective. -/
theorem surjective_of_linearEquiv_end (X : C) (hX : 𝟙 X ≠ 0)
    (hs : ∀ f : X ⟶ X, ∃ a : k, f = a • 𝟙 X)
    (e : (X ⟶ X) ≃ₗ[k] ((toTwist σ C).obj X ⟶ (toTwist σ C).obj X)) :
    Function.Surjective σ := by
  intro c
  obtain ⟨c₀, hc₀⟩ := hs (show X ⟶ X from e (𝟙 X))
  have hc₀' : e (𝟙 X) = (toTwist σ C).map (c₀ • 𝟙 X) := hc₀
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul, Functor.map_zero] at hc₀'
    exact hX (e.injective (hc₀'.trans (map_zero e).symm))
  obtain ⟨a, ha⟩ := hs (e.symm ((toTwist σ C).map ((c * c₀) • 𝟙 X)))
  have h1 : e (a • 𝟙 X) = (toTwist σ C).map ((σ a * c₀) • 𝟙 X) := by
    rw [map_smul, hc₀', mul_smul]
    rfl
  rw [← ha, e.apply_symm_apply] at h1
  have h1' : (c * c₀) • 𝟙 X = (σ a * c₀) • 𝟙 X := h1
  have h2 : ((c - σ a) * c₀) • 𝟙 X = 0 := by
    rw [sub_mul, sub_smul, h1', sub_self]
  have h3 := (smul_eq_zero.1 h2).resolve_right hX
  exact ⟨a, (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hc₀0)).symm⟩

end Field

/-- The identity functor of complex vector spaces is not linear towards the copy with
scalars twisted by complex conjugation. -/
theorem not_linear_toTwist_conj :
    ¬ (toTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ)).Linear ℂ := by
  intro h
  have h1 := smul_id_eq_of_linear_toTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ) Complex.I
    (FGModuleCat.of ℂ ℂ)
  have h2 := congrArg (fun m => m.hom.hom (1 : ℂ)) h1
  have h3 : (starRingEnd ℂ) Complex.I • (1 : ℂ) = Complex.I • (1 : ℂ) := h2
  simp only [Complex.conj_I, smul_eq_mul, mul_one] at h3
  have h4 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h3
  simp at h4

/-- The variable is not a square in the field of rational functions over `ZMod 2`: it is
not a value of the Frobenius endomorphism of that field. -/
theorem X_notMem_range_frobenius :
    (RatFunc.X : RatFunc (ZMod 2)) ∉ Set.range (frobenius (RatFunc (ZMod 2)) 2) := by
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact RatFunc.X_ne_zero hx.symm
  have h1 := congrArg RatFunc.intDegree hx
  rw [frobenius_def, pow_two, RatFunc.intDegree_mul hx0 hx0, RatFunc.intDegree_X] at h1
  omega

/-- The Frobenius endomorphism of the field of rational functions over `ZMod 2` is not
surjective. -/
theorem frobenius_ratFunc_not_surjective :
    ¬ Function.Surjective (frobenius (RatFunc (ZMod 2)) 2) :=
  fun h => X_notMem_range_frobenius (h RatFunc.X)

/-- Every endomorphism of the unit object of a category of finite dimensional vector spaces
is a scalar multiple of the identity. -/
theorem end_unit_fgModuleCat_eq_smul_id (k : Type u) [Field k]
    (f : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) :
    ∃ a : k, f = a • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  refine ⟨f.hom.hom (1 : k), ?_⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h1 : f.hom.hom x = f.hom.hom (x • (1 : k)) := by
    rw [smul_eq_mul, mul_one]
  rw [h1, map_smul]
  show x • f.hom.hom (1 : k) = f.hom.hom (1 : k) • x
  rw [smul_eq_mul, smul_eq_mul, mul_comm]

/-- The identity of the unit object of finite dimensional vector spaces is not zero. -/
theorem id_unit_fgModuleCat_ne_zero (k : Type u) [Field k] :
    𝟙 (𝟙_ (FGModuleCat.{u} k)) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun m => m.hom.hom (1 : k)) h0
  exact one_ne_zero (α := k) h1

/-- No full and faithful additive functor from the vector spaces over the rational functions
over `ZMod 2` to their copy with scalars twisted by the Frobenius endomorphism is linear. -/
theorem not_linear_of_fullyFaithful_frobenius
    (F : FGModuleCat.{0} (RatFunc (ZMod 2)) ⥤
      LinearTwist (frobenius (RatFunc (ZMod 2)) 2) (FGModuleCat.{0} (RatFunc (ZMod 2))))
    [F.Full] [F.Faithful] [F.Additive] : ¬ F.Linear (RatFunc (ZMod 2)) :=
  fun _ => frobenius_ratFunc_not_surjective
    (surjective_of_fullyFaithful _ _ F _ (id_unit_fgModuleCat_ne_zero _)
      (end_unit_fgModuleCat_eq_smul_id _))

/-- The endomorphisms of the unit object of the vector spaces over the rational functions
over `ZMod 2` are not linearly isomorphic to the endomorphisms of the unit object of the
copy with scalars twisted by the Frobenius endomorphism. -/
theorem not_nonempty_linearEquiv_end_unit_frobenius :
    ¬ Nonempty
      ((𝟙_ (FGModuleCat.{0} (RatFunc (ZMod 2))) ⟶ 𝟙_ (FGModuleCat.{0} (RatFunc (ZMod 2))))
        ≃ₗ[RatFunc (ZMod 2)]
        (𝟙_ (LinearTwist (frobenius (RatFunc (ZMod 2)) 2)
            (FGModuleCat.{0} (RatFunc (ZMod 2)))) ⟶
          𝟙_ (LinearTwist (frobenius (RatFunc (ZMod 2)) 2)
            (FGModuleCat.{0} (RatFunc (ZMod 2)))))) :=
  fun ⟨e⟩ => frobenius_ratFunc_not_surjective
    (surjective_of_linearEquiv_end _ _ (id_unit_fgModuleCat_ne_zero _)
      (end_unit_fgModuleCat_eq_smul_id _) e)

/-- Over the rational functions over `ZMod 2`, the endomorphisms of the unit object of the
copy of the vector spaces with scalars twisted by the Frobenius endomorphism have a larger
rank than the endomorphisms of the unit object of the vector spaces, which form a line. -/
theorem not_rank_end_unit_le_frobenius :
    ¬ Module.rank (RatFunc (ZMod 2))
        (𝟙_ (LinearTwist (frobenius (RatFunc (ZMod 2)) 2)
            (FGModuleCat.{0} (RatFunc (ZMod 2)))) ⟶
          𝟙_ (LinearTwist (frobenius (RatFunc (ZMod 2)) 2)
            (FGModuleCat.{0} (RatFunc (ZMod 2))))) ≤
      Module.rank (RatFunc (ZMod 2))
        (𝟙_ (FGModuleCat.{0} (RatFunc (ZMod 2))) ⟶
          𝟙_ (FGModuleCat.{0} (RatFunc (ZMod 2)))) := by
  intro h
  have h1 : Module.rank (RatFunc (ZMod 2))
      (𝟙_ (FGModuleCat.{0} (RatFunc (ZMod 2))) ⟶
        𝟙_ (FGModuleCat.{0} (RatFunc (ZMod 2)))) ≤ 1 :=
    rank_le_one_iff.2 ⟨𝟙 _, fun v => by
      obtain ⟨a, ha⟩ := end_unit_fgModuleCat_eq_smul_id _ v
      exact ⟨a, ha.symm⟩⟩
  have h2 := (linearIndependent_id_smul_id (frobenius (RatFunc (ZMod 2)) 2)
    (𝟙_ (FGModuleCat.{0} (RatFunc (ZMod 2)))) (id_unit_fgModuleCat_ne_zero _) RatFunc.X
    X_notMem_range_frobenius).cardinal_le_rank
  rw [Cardinal.mk_fin] at h2
  have h3 := (h2.trans h).trans h1
  norm_num at h3

end LinearTwist

end TensorCat
