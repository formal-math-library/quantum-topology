/-
Coproducts of nonzero objects that are Noetherian objects are finite.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.Data.Fintype.EquivFin

/-!
# Noetherian coproducts

Let `c` be a colimit cofan over a family `S : ι → C` of objects of a category with zero
morphisms and kernels. The statements use Mathlib only.

* `TensorCat.cofanCut`: the endomorphism of `c.pt` that is zero on the summands indexed by a
  set `T` and the identity on the others; its kernel is the sum of the summands in `T`.
* `TensorCat.kernelSubobject_cofanCut_strictMono`: when no `S i` is a zero object, these
  kernels grow strictly with `T`.
* `TensorCat.finite_of_isColimit_cofan_of_isNoetherianObject`: hence `ι` is finite as soon as
  `c.pt` is a Noetherian object, for instance an object of finite length of an abelian
  category.
* `TensorCat.exists_bicone_simple_of_cofan_of_isNoetherianObject`: in a preadditive category
  with kernels, a Noetherian object that is a coproduct of a family of simple objects is
  isomorphic to the point of a bilimit bicone over a family of simple objects indexed by some
  `Fin n`: it is a direct sum of finitely many simple objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C]

section ZeroMorphisms

variable [HasZeroMorphisms C] {ι : Type w} {S : ι → C} {c : Cofan S}

open Classical in
/-- The endomorphism of a coproduct that is zero on the summands with index in `T` and the
identity on the other summands. -/
noncomputable def cofanCut (hc : IsColimit c) (T : Set ι) : c.pt ⟶ c.pt :=
  Cofan.IsColimit.desc hc fun i => if i ∈ T then 0 else c.inj i

/-- The cut endomorphism vanishes on the summands that are cut. -/
theorem cofan_inj_cofanCut_of_mem (hc : IsColimit c) {T : Set ι} {i : ι} (h : i ∈ T) :
    c.inj i ≫ cofanCut hc T = 0 := by
  simp [cofanCut, h]

/-- The cut endomorphism is the identity on the summands that are not cut. -/
theorem cofan_inj_cofanCut_of_notMem (hc : IsColimit c) {T : Set ι} {i : ι} (h : i ∉ T) :
    c.inj i ≫ cofanCut hc T = c.inj i := by
  simp [cofanCut, h]

/-- Cutting a set of summands and then a larger set is cutting the larger set. -/
theorem cofanCut_comp_of_subset (hc : IsColimit c) {T U : Set ι} (h : T ⊆ U) :
    cofanCut hc T ≫ cofanCut hc U = cofanCut hc U := by
  refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
  by_cases hi : i ∈ T
  · rw [← Category.assoc, cofan_inj_cofanCut_of_mem hc hi, zero_comp,
      cofan_inj_cofanCut_of_mem hc (h hi)]
  · rw [← Category.assoc, cofan_inj_cofanCut_of_notMem hc hi]

/-- The inclusion of a summand that is not a zero object into a coproduct is not zero: it has
a retraction. -/
theorem cofan_inj_ne_zero (hc : IsColimit c) {i : ι} (hS : ¬ IsZero (S i)) : c.inj i ≠ 0 := by
  classical
  intro h0
  have h1 : c.inj i ≫ (Cofan.IsColimit.desc hc fun j =>
      if h : j = i then eqToHom (congrArg S h) else 0) = 𝟙 (S i) := by simp
  rw [h0, zero_comp] at h1
  exact hS ((IsZero.iff_id_eq_zero _).2 h1.symm)

variable [HasKernels C]

/-- The kernel of the cut endomorphism grows with the set of summands that are cut. -/
theorem kernelSubobject_cofanCut_mono (hc : IsColimit c) {T U : Set ι} (h : T ⊆ U) :
    kernelSubobject (cofanCut hc T) ≤ kernelSubobject (cofanCut hc U) :=
  le_kernelSubobject _ _ (by
    rw [← cofanCut_comp_of_subset hc h, ← Category.assoc, kernelSubobject_arrow_comp, zero_comp])

/-- The kernel of the cut endomorphism grows strictly with the set of summands that are cut,
when no summand is a zero object. -/
theorem kernelSubobject_cofanCut_strictMono (hc : IsColimit c) (hS : ∀ i, ¬ IsZero (S i)) :
    StrictMono fun T : Set ι => kernelSubobject (cofanCut hc T) := by
  intro T U hTU
  refine lt_of_le_of_ne (kernelSubobject_cofanCut_mono hc hTU.le) fun heq => ?_
  obtain ⟨i, hiU, hiT⟩ := Set.exists_of_ssubset hTU
  have h1 : (kernelSubobject (cofanCut hc U)).Factors (c.inj i) :=
    (kernelSubobject_factors_iff _ _).2 (cofan_inj_cofanCut_of_mem hc hiU)
  have heq' : kernelSubobject (cofanCut hc T) = kernelSubobject (cofanCut hc U) := heq
  rw [← heq', kernelSubobject_factors_iff, cofan_inj_cofanCut_of_notMem hc hiT] at h1
  exact cofan_inj_ne_zero hc (hS i) h1

/-- A family of objects, none of them a zero object, that has a Noetherian coproduct is a
finite family: cutting more and more summands would give a strictly increasing sequence of
subobjects of the coproduct. -/
theorem finite_of_isColimit_cofan_of_isNoetherianObject (hc : IsColimit c)
    (hS : ∀ i, ¬ IsZero (S i)) [IsNoetherianObject c.pt] : Finite ι := by
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  let j : ℕ ↪ ι := Infinite.natEmbedding ι
  refine not_strictMono_of_isNoetherianObject
    (fun n : ℕ => kernelSubobject (cofanCut hc (j '' Set.Iio n))) fun n m hnm => ?_
  exact kernelSubobject_cofanCut_strictMono hc hS
    (j.injective.image_strictMono (Set.Iio_ssubset_Iio hnm))

end ZeroMorphisms

section Preadditive

variable [Preadditive C] [HasKernels C]

/-- A Noetherian coproduct of a family of objects with a property `P`, none of them a zero
object, is the point of a bilimit bicone over a family of objects with `P` indexed by some
`Fin n`. -/
theorem exists_bicone_of_isColimit_cofan_of_isNoetherianObject {ι : Type w} {S : ι → C}
    {c : Cofan S} (P : C → Prop) (hc : IsColimit c) (hP : ∀ i, P (S i))
    (hS : ∀ i, ¬ IsZero (S i)) [IsNoetherianObject c.pt] :
    ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, P (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (c.pt ≅ b.pt) := by
  have : Finite ι := finite_of_isColimit_cofan_of_isNoetherianObject hc hS
  cases nonempty_fintype ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let b : Bicone S := Bicone.ofColimitCocone hc
  have hb : b.IsBilimit := biconeIsBilimitOfColimitCoconeOfIsColimit hc
  exact ⟨Fintype.card ι, S ∘ e, b.whisker e, fun i => hP (e i),
    ⟨(b.whiskerIsBilimitIff e).symm hb⟩, ⟨Iso.refl _⟩⟩

/-- A Noetherian object that is a coproduct of a family of simple objects is a direct sum of
finitely many simple objects. -/
theorem exists_bicone_simple_of_cofan_of_isNoetherianObject {X : C} [IsNoetherianObject X]
    (h : ∃ (ι : Type v) (S : ι → C) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt)) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := h
  have : IsNoetherianObject c.pt := isNoetherianObject_of_mono e.inv
  obtain ⟨n, T, b, hT, hb, ⟨e'⟩⟩ := exists_bicone_of_isColimit_cofan_of_isNoetherianObject
    (fun Y => Simple Y) hc hS fun i => (hS i).not_isZero
  exact ⟨n, T, b, hT, hb, ⟨e ≪≫ e'⟩⟩

end Preadditive

end TensorCat
