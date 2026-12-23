/-
Functors from the monoidal preorder of unbounded monotone maps of the natural numbers to
vector spaces, with Day convolution: tensor categories in the presentable setting in which
every compact projective object has a dual on one side and some have no dual on the other.
-/
import Canon.Lemmas.PrTensor.DayDuals
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.Order.Monotone.Basic

/-!
# Duals on one side only

## The monoidal preorder of unbounded monotone maps

`PrTensorLemmas.UnboundedMonotone` is the type of monotone maps `ℕ → ℕ` that are unbounded.
It is a monoidal category: the tensor product is composition, the unit is the identity map,
and there is a map `f ⟶ g` exactly when `g n ≤ f n` for every `n`. Every `f` has a lower
adjoint `f.lowerAdjoint`, the map `n ↦ min {m | n ≤ f m}`, with maps
`f ⊗ f.lowerAdjoint ⟶ 𝟙` and `𝟙 ⟶ f.lowerAdjoint ⊗ f`; the successor map has no upper
adjoint, and no map `𝟙 ⟶ succ ⊗ b` exists for any `b`.

## Functors with Day convolution

`PrTensorLemmas.MonotoneDay k` is the category of functors from this monoidal preorder to
vector spaces over a field `k`, with Day convolution. It is locally presentable, its tensor
product is linear and cocontinuous in each variable, and the corepresentable functors form
a family of compact projective generators. Every compact projective object has a right
dual, since the corepresentable functor of `f.lowerAdjoint` is a right dual of the
corepresentable functor of `f`; the corepresentable functor of the successor map has no
left dual.

`PrTensorLemmas.MonotoneDayMop k` is the same for Mathlib's monoidal opposite of the
preorder, in which the tensor product is composition in the reverse order. There every
compact projective object has a left dual, and the corepresentable functor of the successor
map has no right dual.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory DayFunctor

/-! ### The monoidal preorder of unbounded monotone maps -/

/-- An unbounded monotone map from the natural numbers to themselves. -/
structure UnboundedMonotone where
  /-- The map. -/
  toFun : ℕ → ℕ
  monotone' : Monotone toFun
  unbounded' : ∀ n, ∃ m, n ≤ toFun m

namespace UnboundedMonotone

/-- Unbounded monotone maps are ordered against the pointwise order: `f ≤ g` when
`g n ≤ f n` for every `n`. -/
instance : Preorder UnboundedMonotone where
  le f g := ∀ n, g.toFun n ≤ f.toFun n
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh n := (hgh n).trans (hfg n)

/-- The composite of two unbounded monotone maps. -/
def comp (f g : UnboundedMonotone) : UnboundedMonotone :=
  ⟨f.toFun ∘ g.toFun, f.monotone'.comp g.monotone', fun n => by
    obtain ⟨m, hm⟩ := f.unbounded' n
    obtain ⟨l, hl⟩ := g.unbounded' m
    exact ⟨l, hm.trans (f.monotone' hl)⟩⟩

/-- The identity map. -/
def one : UnboundedMonotone := ⟨fun n => n, monotone_id, fun n => ⟨n, le_rfl⟩⟩

/-- The successor map. -/
def succ : UnboundedMonotone :=
  ⟨Nat.succ, fun _ _ h => Nat.succ_le_succ h, fun n => ⟨n, Nat.le_succ n⟩⟩

/-- The lower adjoint of an unbounded monotone map `f`: it sends `n` to the least `m` with
`n ≤ f m`. -/
def lowerAdjoint (f : UnboundedMonotone) : UnboundedMonotone where
  toFun n := Nat.find (f.unbounded' n)
  monotone' := fun a b hab =>
    Nat.find_min' (f.unbounded' a) (hab.trans (Nat.find_spec (f.unbounded' b)))
  unbounded' := fun n => ⟨f.toFun n + 1, by
    by_contra h
    have h1 : Nat.find (f.unbounded' (f.toFun n + 1)) ≤ n := Nat.le_of_lt (Nat.lt_of_not_le h)
    have h2 := Nat.find_spec (f.unbounded' (f.toFun n + 1))
    exact Nat.not_succ_le_self _ (h2.trans (f.monotone' h1))⟩

/-- The lower adjoint of `f` followed by `f` is above the identity. -/
theorem le_toFun_lowerAdjoint (f : UnboundedMonotone) (n : ℕ) :
    n ≤ f.toFun (f.lowerAdjoint.toFun n) :=
  Nat.find_spec (f.unbounded' n)

/-- The map `f` followed by its lower adjoint is below the identity. -/
theorem lowerAdjoint_toFun_le (f : UnboundedMonotone) (n : ℕ) :
    f.lowerAdjoint.toFun (f.toFun n) ≤ n :=
  Nat.find_min' (f.unbounded' (f.toFun n)) le_rfl

/-- Unbounded monotone maps form a monoidal category: the tensor product is composition, the
unit is the identity, and there is a map `f ⟶ g` exactly when `g n ≤ f n` for every `n`. -/
instance : MonoidalCategory UnboundedMonotone where
  tensorObj := comp
  whiskerLeft f {g h} φ := homOfLE (fun n => f.monotone' (leOfHom φ n))
  whiskerRight {f g} φ h := homOfLE (fun n => leOfHom φ (h.toFun n))
  tensorUnit := one
  associator f g h := Iso.refl _
  leftUnitor f := Iso.refl _
  rightUnitor f := Iso.refl _

/-- The map `f ⊗ f.lowerAdjoint ⟶ 𝟙`. -/
def counit (f : UnboundedMonotone) : f ⊗ f.lowerAdjoint ⟶ 𝟙_ UnboundedMonotone :=
  homOfLE (fun n => f.le_toFun_lowerAdjoint n)

/-- The map `𝟙 ⟶ f.lowerAdjoint ⊗ f`. -/
def unit (f : UnboundedMonotone) : 𝟙_ UnboundedMonotone ⟶ f.lowerAdjoint ⊗ f :=
  homOfLE (fun n => f.lowerAdjoint_toFun_le n)

/-- There is no map from the unit to a composite `succ ⊗ b`: its value at `0` is positive. -/
theorem isEmpty_tensorUnit_hom_succ_tensor (b : UnboundedMonotone) :
    IsEmpty (𝟙_ UnboundedMonotone ⟶ succ ⊗ b) :=
  ⟨fun φ => Nat.not_succ_le_zero _ (leOfHom φ 0)⟩

end UnboundedMonotone

/-! ### Functors on unbounded monotone maps, with Day convolution -/

section MonotoneDay

variable (k : Type u) [Field k]

attribute [local instance] preservesColimitsOfSize_tensorRight_moduleCat

/-- The category of functors from the monoidal preorder of unbounded monotone maps of the
natural numbers to vector spaces over `k`; its tensor product is Day convolution. -/
def MonotoneDay : Type (u + 1) := UnboundedMonotone ⊛⥤ ModuleCat.{u} k

/-- Maps of functors on unbounded monotone maps are natural transformations. -/
noncomputable instance : Category.{u} (MonotoneDay k) :=
  inferInstanceAs (Category.{u} (UnboundedMonotone ⊛⥤ ModuleCat.{u} k))

/-- The tensor product of functors on unbounded monotone maps is Day convolution. -/
noncomputable instance : MonoidalCategory (MonotoneDay k) :=
  inferInstanceAs (MonoidalCategory (UnboundedMonotone ⊛⥤ ModuleCat.{u} k))

/-- Maps of functors on unbounded monotone maps are added as natural transformations. -/
noncomputable instance : Preadditive (MonotoneDay k) := dayPreadditive k

/-- Maps of functors on unbounded monotone maps are rescaled as natural transformations. -/
noncomputable instance : Linear k (MonotoneDay k) := dayLinear k

/-- Day convolution of functors on unbounded monotone maps is additive in each variable. -/
instance : MonoidalPreadditive (MonotoneDay k) := day_monoidalPreadditive

/-- Day convolution of functors on unbounded monotone maps is linear in each variable. -/
instance : MonoidalLinear k (MonotoneDay k) := day_monoidalLinear

/-- The functors on unbounded monotone maps have enough compact projectives. -/
theorem hasEnoughCompactProjectives_monotoneDay :
    PrTensor.HasEnoughCompactProjectives k (MonotoneDay k) :=
  hasEnoughCompactProjectives_day k UnboundedMonotone

/-- The functors on unbounded monotone maps form a locally presentable category. -/
theorem isLocallyPresentable_monotoneDay : IsLocallyPresentable.{u} (MonotoneDay k) :=
  isLocallyPresentable_day k UnboundedMonotone

/-- Day convolution with a fixed functor on the left preserves small colimits. -/
theorem preservesColimits_tensorLeft_monotoneDay (X : MonotoneDay k) :
    PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
  preservesColimitsOfSize_tensorLeft_day X

/-- Day convolution with a fixed functor on the right preserves small colimits. -/
theorem preservesColimits_tensorRight_monotoneDay (X : MonotoneDay k) :
    PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  preservesColimitsOfSize_tensorRight_day X

/-- Every compact projective functor on unbounded monotone maps has a right dual: the
corepresentable functor of `f` has the corepresentable functor of the lower adjoint of `f`
as a right dual. -/
theorem nonempty_hasRightDual_of_isCompactProjective_monotoneDay (X : MonotoneDay k)
    (hX : PrTensor.IsCompactProjective k X) : Nonempty (HasRightDual X) :=
  nonempty_hasRightDual_of_isCompactProjective_day k
    (fun f => ⟨f.lowerAdjoint, ⟨f.counit⟩, ⟨f.unit⟩⟩) X hX

/-- The corepresentable functor of the successor map is a compact projective object without
left dual: the successor map has no upper adjoint. -/
theorem exists_isCompactProjective_isEmpty_hasLeftDual_monotoneDay :
    ∃ X : MonotoneDay k, PrTensor.IsCompactProjective k X ∧ IsEmpty (HasLeftDual X) :=
  ⟨dayCorep k UnboundedMonotone.succ, isCompactProjective_dayCorep k _,
    isEmpty_hasLeftDual_dayCorep _ UnboundedMonotone.isEmpty_tensorUnit_hom_succ_tensor⟩

end MonotoneDay

/-! ### The reverse tensor product -/

section MonotoneDayMop

variable (k : Type u) [Field k]

attribute [local instance] preservesColimitsOfSize_tensorRight_moduleCat

/-- The category of functors from the monoidal opposite of the preorder of unbounded
monotone maps of the natural numbers, in which the tensor product is composition in the
reverse order, to vector spaces over `k`; its tensor product is Day convolution. -/
def MonotoneDayMop : Type (u + 1) := UnboundedMonotoneᴹᵒᵖ ⊛⥤ ModuleCat.{u} k

/-- Maps of functors on the monoidal opposite are natural transformations. -/
noncomputable instance : Category.{u} (MonotoneDayMop k) :=
  inferInstanceAs (Category.{u} (UnboundedMonotoneᴹᵒᵖ ⊛⥤ ModuleCat.{u} k))

/-- The tensor product of functors on the monoidal opposite is Day convolution. -/
noncomputable instance : MonoidalCategory (MonotoneDayMop k) :=
  inferInstanceAs (MonoidalCategory (UnboundedMonotoneᴹᵒᵖ ⊛⥤ ModuleCat.{u} k))

/-- Maps of functors on the monoidal opposite are added as natural transformations. -/
noncomputable instance : Preadditive (MonotoneDayMop k) := dayPreadditive k

/-- Maps of functors on the monoidal opposite are rescaled as natural transformations. -/
noncomputable instance : Linear k (MonotoneDayMop k) := dayLinear k

/-- Day convolution of functors on the monoidal opposite is additive in each variable. -/
instance : MonoidalPreadditive (MonotoneDayMop k) := day_monoidalPreadditive

/-- Day convolution of functors on the monoidal opposite is linear in each variable. -/
instance : MonoidalLinear k (MonotoneDayMop k) := day_monoidalLinear

/-- The monoidal opposite of the preorder of unbounded monotone maps is a thin category. -/
theorem isThin_unboundedMonotone_mop : Quiver.IsThin UnboundedMonotoneᴹᵒᵖ :=
  fun _ _ => ⟨fun f g => congrArg Quiver.Hom.mop (Subsingleton.elim f.unmop g.unmop)⟩

/-- The functors on the monoidal opposite have enough compact projectives. -/
theorem hasEnoughCompactProjectives_monotoneDayMop :
    PrTensor.HasEnoughCompactProjectives k (MonotoneDayMop k) :=
  hasEnoughCompactProjectives_day k UnboundedMonotoneᴹᵒᵖ

/-- The functors on the monoidal opposite form a locally presentable category. -/
theorem isLocallyPresentable_monotoneDayMop : IsLocallyPresentable.{u} (MonotoneDayMop k) :=
  isLocallyPresentable_day k UnboundedMonotoneᴹᵒᵖ

/-- Day convolution with a fixed functor on the left preserves small colimits. -/
theorem preservesColimits_tensorLeft_monotoneDayMop (X : MonotoneDayMop k) :
    PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
  preservesColimitsOfSize_tensorLeft_day X

/-- Day convolution with a fixed functor on the right preserves small colimits. -/
theorem preservesColimits_tensorRight_monotoneDayMop (X : MonotoneDayMop k) :
    PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  preservesColimitsOfSize_tensorRight_day X

/-- Every compact projective functor on the monoidal opposite has a left dual: the
corepresentable functor of `f` has the corepresentable functor of the lower adjoint of `f`
as a left dual. -/
theorem nonempty_hasLeftDual_of_isCompactProjective_monotoneDayMop (X : MonotoneDayMop k)
    (hX : PrTensor.IsCompactProjective k X) : Nonempty (HasLeftDual X) :=
  have := isThin_unboundedMonotone_mop
  nonempty_hasLeftDual_of_isCompactProjective_day k
    (fun f => ⟨MonoidalOpposite.mop f.unmop.lowerAdjoint, ⟨f.unmop.counit.mop⟩,
      ⟨f.unmop.unit.mop⟩⟩) X hX

/-- On the monoidal opposite, the corepresentable functor of the successor map is a compact
projective object without right dual. -/
theorem exists_isCompactProjective_isEmpty_hasRightDual_monotoneDayMop :
    ∃ X : MonotoneDayMop k, PrTensor.IsCompactProjective k X ∧ IsEmpty (HasRightDual X) :=
  ⟨dayCorep k (MonoidalOpposite.mop UnboundedMonotone.succ), isCompactProjective_dayCorep k _,
    isEmpty_hasRightDual_dayCorep _ (fun b =>
      ⟨fun φ => (UnboundedMonotone.isEmpty_tensorUnit_hom_succ_tensor b.unmop).false φ.unmop⟩)⟩

end MonotoneDayMop

end PrTensorLemmas
