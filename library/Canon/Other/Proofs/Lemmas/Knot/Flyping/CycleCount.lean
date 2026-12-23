import Canon.Other.Proofs.Lemmas.Knot.Flyping.ClassCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Class counts with cycles and with images

Some new pairs lower the number of classes by their number less the dimension of their cycles. A
relation whose classes map onto classes of a coarser one has, beyond one class for each of those,
the dimension of the functions on it that are no pullbacks.

## Main results

* `Canon.Flyping.classCount_add_finrank_le`
* `Canon.Flyping.card_image_add_finrank_le`
-/

namespace Canon.Flyping

open Relation Module

variable {α β ι M N : Type*} [AddCommGroup M] [Module (ZMod 2) M]

/-- **Cycles.** Some new pairs lower the number of classes by at most their number less the
dimension of a space of cycles, functions on the pairs orthogonal to every difference. -/
theorem classCount_add_finrank_le [Finite α] [Fintype ι] (r : α → α → Prop) (a b : ι → α)
    (d : M →ₗ[ZMod 2] (ι → ZMod 2))
    (hd : ∀ g, ∀ f : α → ZMod 2, (∀ x y, r x y → f x = f y) →
      ∑ i, d g i * (f (a i) + f (b i)) = 0) :
    classCount r + finrank (ZMod 2) (LinearMap.range d) ≤
      classCount (fun x y => r x y ∨ ∃ i, a i = x ∧ b i = y) + Nat.card ι := by
  classical
  set r' := fun x y => r x y ∨ ∃ i, a i = x ∧ b i = y
  let Q := Quotient (EqvGen.setoid r)
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite (Quotient (EqvGen.setoid r'))
  let δ : (Q → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun f i => f (Quotient.mk _ (a i)) + f (Quotient.mk _ (b i))
      map_add' := fun f g => funext fun i => by simp only [Pi.add_apply]; abel
      map_smul' := fun c f => funext fun i => by simp [mul_add] }
  let P : (Quotient (EqvGen.setoid r') → ZMod 2) →ₗ[ZMod 2] (Q → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2)
      (Quotient.map' id fun _ _ (h : EqvGen r _ _) => h.mono fun _ _ => .inl)
  have hker : LinearMap.ker δ ≤ LinearMap.range P := by
    intro f hf
    have hinv : ∀ x y, EqvGen r' x y → f (Quotient.mk _ x) = f (Quotient.mk _ y) := fun x y h =>
      Setoid.eqvGen_le (s := Setoid.ker fun x => f (Quotient.mk _ x)) (by
        rintro x y (h | ⟨i, rfl, rfl⟩)
        · exact congrArg f (Quotient.sound (EqvGen.rel _ _ h))
        · exact CharTwo.add_eq_zero.1 (congrFun hf i)) h
    exact ⟨Quotient.lift (fun x => f (Quotient.mk _ x)) hinv,
      funext fun q => Quotient.inductionOn q fun x => rfl⟩
  -- the cycles kill the differences
  let Φ : (ι → ZMod 2) →ₗ[ZMod 2] Dual (ZMod 2) (LinearMap.range d) :=
    (LinearMap.range d).dualRestrict ∘ₗ (dotProductEquiv (ZMod 2) ι).toLinearMap
  have hle : LinearMap.range δ ≤ LinearMap.ker Φ := by
    rintro _ ⟨f, rfl⟩
    refine LinearMap.mem_ker.2 (LinearMap.ext fun u => ?_)
    obtain ⟨g, hg⟩ := u.2
    show ∑ i, δ f i * (u : ι → ZMod 2) i = 0
    rw [← hg]
    exact (Finset.sum_congr rfl fun i _ => by simp [δ, mul_comm]).trans
      (hd g (fun x => f (Quotient.mk _ x)) fun x y h =>
        congrArg f (Quotient.sound (EqvGen.rel _ _ h)))
  have hsurj : Function.Surjective Φ :=
    Subspace.dualRestrict_surjective.comp (dotProductEquiv (ZMod 2) ι).surjective
  have h₁ := LinearMap.finrank_range_add_finrank_ker δ
  have h₂ := (Submodule.finrank_mono hker).trans P.finrank_range_le
  have h₃ := Submodule.finrank_mono hle
  have h₄ := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Subspace.dual_finrank_eq] at h₄
  simp only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₁ h₂ h₄
  change Nat.card Q + _ ≤ Nat.card (Quotient (EqvGen.setoid r')) + Nat.card ι
  omega

/-- **Images.** When the relation `r` maps into the classes of `s`, there is a class of `r` for
each class of `s` that is met and further as many as the rank of `d`, if a function of `M` on the
classes of `r` is a pullback only when `d` sends it to zero. -/
theorem card_image_add_finrank_le [Finite α] [Finite β] [AddCommGroup N] [Module (ZMod 2) N]
    (r : α → α → Prop) (s : β → β → Prop) (φ : α → β)
    (hφ : ∀ x y, r x y → EqvGen s (φ x) (φ y))
    (w : M →ₗ[ZMod 2] (α → ZMod 2)) (hw : ∀ g x y, r x y → w g x = w g y)
    (d : M →ₗ[ZMod 2] N)
    (hd : ∀ g, ∀ f : β → ZMod 2, (∀ x y, s x y → f x = f y) → f ∘ φ = w g → d g = 0) :
    Nat.card {q : Quotient (EqvGen.setoid s) // ∃ x, q = Quotient.mk _ (φ x)} +
      finrank (ZMod 2) (LinearMap.range d) ≤ classCount r := by
  classical
  let Q := Quotient (EqvGen.setoid r)
  let H := {q : Quotient (EqvGen.setoid s) // ∃ x, q = Quotient.mk _ (φ x)}
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite H
  let p : Q → H := Quotient.lift (fun x => ⟨Quotient.mk _ (φ x), x, rfl⟩) fun x y h =>
    Subtype.ext (Setoid.eqvGen_le (s := Setoid.ker fun x => Quotient.mk (EqvGen.setoid s) (φ x))
      (fun x y h => Quotient.sound (hφ x y h)) h)
  let P : (H → ZMod 2) →ₗ[ZMod 2] (Q → ZMod 2) := LinearMap.funLeft (ZMod 2) (ZMod 2) p
  have hP : Function.Injective P := LinearMap.funLeft_injective_of_surjective _ _ _ fun ⟨_, x, e⟩ =>
    ⟨Quotient.mk _ x, Subtype.ext e.symm⟩
  let W : M →ₗ[ZMod 2] (Q → ZMod 2) :=
    { toFun := fun g => Quotient.lift (w g) fun x y h =>
        Setoid.eqvGen_le (s := Setoid.ker (w g)) (hw g) h
      map_add' := fun g g' => funext fun q => Quotient.inductionOn q fun x => by simp
      map_smul' := fun c g => funext fun q => Quotient.inductionOn q fun x => by simp }
  let V := (LinearMap.range P).mkQ ∘ₗ W
  have hV : LinearMap.ker V ≤ LinearMap.ker d := by
    intro g hg
    obtain ⟨f, hf⟩ : W g ∈ LinearMap.range P := (Submodule.Quotient.mk_eq_zero _).1 hg
    refine hd g (fun y => if h : ∃ x, Quotient.mk (EqvGen.setoid s) y = Quotient.mk _ (φ x)
      then f ⟨_, h⟩ else 0) (fun y z hyz => ?_) (funext fun x => ?_)
    · have e : Quotient.mk (EqvGen.setoid s) y = Quotient.mk _ z :=
        Quotient.sound (EqvGen.rel _ _ hyz)
      simp only [e]
    · simpa [P, p, W, LinearMap.funLeft, show ∃ x', Quotient.mk (EqvGen.setoid s) (φ x) =
        Quotient.mk _ (φ x') from ⟨x, rfl⟩] using congrFun hf (Quotient.mk _ x)
  have h₁ := LinearMap.finrank_range_of_inj hP
  have h₂ := (LinearMap.range P).finrank_quotient_add_finrank
  have := Module.Finite.equiv (LinearMap.quotKerEquivRange V).symm
  have h₃ : finrank (ZMod 2) (LinearMap.range d) ≤ finrank (ZMod 2) (LinearMap.range V) :=
    (LinearMap.quotKerEquivRange d).symm.finrank_eq.trans_le <| le_of_le_of_eq
      (LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hV))
      (LinearMap.quotKerEquivRange V).finrank_eq
  have h₄ := Submodule.finrank_le (LinearMap.range V)
  simp only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₁ h₂
  change Nat.card H + _ ≤ Nat.card Q
  omega

end Canon.Flyping
