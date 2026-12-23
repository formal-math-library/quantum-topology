import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.LanglandsStatement.GysinMap
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique

/-!
# The components of the Gysin map

A component of the Gysin map vanishes where the component below it does. So below the degree of a
fundamental class there are no classes with values in an image.

## Main results

* `SatakeTheory.CupTransfer.gysinMap_apply_eq_zero`
* `SatakeTheory.CupTransfer.subsingleton_ext_of_lt`
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakeTheory.CupTransfer

/-- A map given under a condition vanishes where the given one does. -/
theorem dite_apply_eq_zero {K V W : Type*} [Semiring K] [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] {p : Prop} [Decidable p] {f : p → V →ₗ[K] W} {z : V}
    (h : ∀ hp, f hp z = 0) : (if hp : p then f hp else 0) z = 0 := by
  split_ifs with hp
  · exact h hp
  · rfl

/-- A component on which a surjective map vanishes has one element. -/
theorem subsingleton_of_surjective_pi {A ι : Type*} {T : ι → Type*} [∀ i, Zero (T i)]
    {f : A → ∀ i, T i} (hf : Function.Surjective f) {i : ι} (h : ∀ x, f x i = 0) :
    Subsingleton (T i) := by
  classical
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨x, hx⟩ := hf (Pi.single i z)
  rw [← h x, hx, Pi.single_eq_same]

/-- Classes in an integer degree are those in the natural number that it is. -/
theorem subsingleton_ext_of_intExt {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {A B : C} {p : ℤ} (h : Subsingleton (IntExt A B p)) {q : ℕ} (hq : (q : ℤ) = p) :
    Subsingleton (Ext A B q) := by
  subst hq
  let f (x : Ext A B q) : IntExt A B (q : ℤ) := fun m => (show q = m.1 by have := m.2; omega) ▸ x
  exact ⟨fun x y => congrFun (h.elim (f x) (f y)) ⟨q, rfl⟩⟩

attribute [local instance] SheafOfModules.hasExt
attribute [local instance 10000] sheafToPresheaf_isRightAdjoint

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {d : ℕ}

variable {g : X ⟶ Y} [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)]
  {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}

/-- A component of the Gysin map vanishes where the component below does. -/
theorem gysinPart_apply_eq_zero {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ}
    {p : ℕ} {z : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)}
    (hz : d ≤ p → z (p - d) = 0) : gysinPart γ e p M z = 0 :=
  dite_apply_eq_zero fun hp => (congrArg (gysinInDegree (gysinClassPart γ p (p - d))
    (((p - d : ℕ) : ℤ) + e) ((p : ℤ) + e) (by omega) M) (hz hp)).trans (map_zero _)

variable (g) in
/-- The Gysin map carries a vanishing component to a vanishing component. -/
theorem gysinMap_apply_eq_zero {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ}
    {n : ℕ} (z : (pointPushforward X e).obj M) (hz : z n = 0) :
    ((gysinMap γ e).app M).hom z (n + d) = 0 :=
  have key : ∀ m, m = n → z m = 0 := by rintro m rfl; exact hz
  gysinPart_apply_eq_zero (z := z) fun _ => key _ (Nat.add_sub_cancel n d)

/-- Below the degree of a fundamental class there are no classes with values in an image. -/
theorem subsingleton_ext_of_lt (hγ : IsFundamentalClass γ) (n : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {q : ℕ} (hq : q < d) :
    Subsingleton (Ext (structureModuleOfDim Y (n + d)) ((pushforwardDModule g).obj M) q) :=
  subsingleton_ext_of_intExt (subsingleton_of_surjective_pi (hγ ((q : ℤ) - (n + d : ℕ)) M).2
    fun x => gysinMap_apply_eq_zero g x (funext fun l => absurd l.2 (by omega))) (by omega)

end SatakeTheory.CupTransfer

end
