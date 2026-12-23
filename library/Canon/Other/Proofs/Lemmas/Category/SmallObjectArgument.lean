import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# The small object argument in locally presentable categories

Every small family of morphisms of a locally presentable category permits the small object
argument: the sources are all presentable, hence `κ`-presentable for one regular cardinal `κ`.
-/

universe w v u

open CategoryTheory Limits

namespace Canon

variable {C : Type u} [Category.{v} C]

/-- A small family of morphisms of a locally presentable category permits the small object
argument. -/
theorem hasSmallObjectArgument_ofHoms [IsLocallyPresentable.{w} C] [LocallySmall.{w} C]
    {ι : Type w} {A B : ι → C} (f : ∀ i, A i ⟶ B i) :
    MorphismProperty.HasSmallObjectArgument.{w} (MorphismProperty.ofHoms f) := by
  obtain ⟨κ₀, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  choose κ hreg hA using fun i ↦ Functor.IsAccessible.exists_cardinal.{w}
    (F := coyoneda.obj (Opposite.op (A i)))
  obtain ⟨κ', hκ', hlt⟩ :=
    HasCardinalLT.exists_regular_cardinal_forall.{w} fun i ↦ (κ i).ord.ToType
  have : Fact κ'.IsRegular := ⟨hκ'⟩
  have : Nonempty κ'.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ'.ord.ToType
  refine ⟨κ', inferInstance, inferInstance, { preservesColimit := ?_ }⟩
  rintro _ _ _ _ _ ⟨i⟩ g hg
  have := hreg i
  have := hA i
  have hle : κ i ≤ κ' := by
    have := (hasCardinalLT_iff_cardinal_mk_lt _ _).1 (hlt i)
    rw [Cardinal.mk_toType, Cardinal.card_ord] at this
    exact this.le
  have := isCardinalPresentable_of_le (A i) hle
  have := preservesColimitsOfShape_of_isCardinalPresentable (A i) κ' κ'.ord.ToType
  infer_instance

end Canon
