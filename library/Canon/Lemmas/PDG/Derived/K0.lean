import Canon.Algebra.PDG.GrothendieckGroup
import Canon.Lemmas.PDG.Derived.Triangle
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.RingTheory.AdjoinRoot

/-!
# Maps out of the Grothendieck group of a p-DG algebra

Classes of isomorphic objects agree and exact triples give relations
(`PDG.GrothendieckGroup.of_eq_of_iso`, `PDG.GrothendieckGroup.of_eq_add`); an assignment that
respects both is a homomorphism (`PDG.GrothendieckGroup.exists_lift`). An automorphism of an
abelian group with `1 + q + ⋯ + q^(p-1) = 0` makes it a module over
`ℤ[X]/(1 + X + ⋯ + X^(p-1))` (`PDG.exists_module_of_sum_iterate_eq_zero`).
-/

noncomputable section

open CategoryTheory Polynomial

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

namespace GrothendieckGroup

/-- Isomorphic objects have one class. -/
theorem of_eq_of_iso {X Y : DerivedCategory A} (hX : IsCompact.{u} X) (hY : IsCompact.{u} Y)
    (e : X ≅ Y) : of X hX = of Y hY := by
  refine QuotientAddGroup.eq.2 ?_
  rw [neg_add_eq_sub]
  exact AddSubgroup.subset_closure (Or.inl ⟨⟨Y, hY⟩, ⟨X, hX⟩, ⟨e.symm⟩, rfl⟩)

/-- The middle term of an exact triple is the sum of the others. -/
theorem of_eq_add {X Y Z : DerivedCategory A} (hX : IsCompact.{u} X) (hY : IsCompact.{u} Y)
    (hZ : IsCompact.{u} Z) (h : ∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w') :
    of Y hY = of X hX + of Z hZ := by
  refine (QuotientAddGroup.eq.2 ?_).symm.trans (QuotientAddGroup.mk_add _ _ _)
  rw [neg_add_eq_sub]
  exact AddSubgroup.subset_closure (Or.inr ⟨⟨X, hX⟩, ⟨Y, hY⟩, ⟨Z, hZ⟩, h, rfl⟩)

/-- The classes generate. -/
theorem induction_on {motive : GrothendieckGroup A → Prop} (x : GrothendieckGroup A)
    (zero : motive 0) (of : ∀ X h, motive (of X h))
    (neg : ∀ X h, motive (GrothendieckGroup.of X h) → motive (-GrothendieckGroup.of X h))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    induction a using FreeAbelianGroup.induction_on with
    | zero => exact zero
    | of X => exact of X.1 X.2
    | neg X h => exact neg X.1 X.2 h
    | add a b ha hb => exact add _ _ ha hb

/-- Homomorphisms that agree on classes are equal. -/
theorem hom_ext {G : Type*} [AddCommGroup G] {φ ψ : GrothendieckGroup A →+ G}
    (h : ∀ X hX, φ (of X hX) = ψ (of X hX)) : φ = ψ := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using induction_on with
  | zero => simp
  | of X hX => exact h X hX
  | neg X hX hh => simp [hh]
  | add x y hx hy => simp [hx, hy]

/-- An assignment on compact objects that is invariant under isomorphism and additive on exact
triples is a homomorphism on the group. -/
theorem exists_lift {G : Type*} [AddCommGroup G]
    (f : ∀ X : DerivedCategory A, IsCompact.{u} X → G)
    (hiso : ∀ X Y hX hY, Nonempty (X ≅ Y) → f X hX = f Y hY)
    (htri : ∀ X Y Z hX hY hZ, (∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w') →
      f Y hY = f X hX + f Z hZ) :
    ∃ φ : GrothendieckGroup A →+ G, ∀ X hX, φ (of X hX) = f X hX := by
  let F := FreeAbelianGroup.lift fun X : {X : DerivedCategory A // IsCompact.{u} X} => f X.1 X.2
  have hle : relations A ≤ F.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ (⟨X, Y, hXY, rfl⟩ | ⟨X, Y, Z, h, rfl⟩)
    · simp [F, hiso X.1 Y.1 X.2 Y.2 hXY]
    · simp [F, htri X.1 Y.1 Z.1 X.2 Y.2 Z.2 h]
  exact ⟨QuotientAddGroup.lift _ F hle, fun X hX => FreeAbelianGroup.lift_apply_of _ _⟩

end GrothendieckGroup

/-- An automorphism `q` with `1 + q + ⋯ + q^(p-1) = 0` gives the action of the cyclotomic
quotient of `ℤ[X]` in which the root acts as `q`. -/
theorem exists_module_of_sum_iterate_eq_zero {G : Type*} [AddCommGroup G] (q : G ≃+ G) (n : ℕ)
    (h : ∀ x, ∑ i ∈ Finset.range n, q^[i] x = 0) :
    ∃ _ : Module (AdjoinRoot (∑ i ∈ Finset.range n, (X : ℤ[X]) ^ i)) G,
      ∀ x, AdjoinRoot.root (∑ i ∈ Finset.range n, (X : ℤ[X]) ^ i) • x = q x := by
  let e : AddMonoid.End G := q.toAddMonoidHom
  let φ : ℤ[X] →ₐ[ℤ] AddMonoid.End G := aeval e
  have hX : φ X = e := aeval_X e
  have hφ : φ (∑ i ∈ Finset.range n, (X : ℤ[X]) ^ i) = 0 := by
    refine AddMonoidHom.ext fun x => ?_
    simp only [map_sum, map_pow, hX]
    refine (AddMonoidHom.finsetSum_apply _ _ x).trans (Eq.trans ?_ (h x))
    refine Finset.sum_congr rfl fun i hi => ?_
    clear hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      exact congrArg q ih
  let ψ : AdjoinRoot (∑ i ∈ Finset.range n, (X : ℤ[X]) ^ i) →+* AddMonoid.End G :=
    Ideal.Quotient.lift _ φ.toRingHom fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
      simp [hφ]
  refine ⟨Module.compHom G ψ, fun x => ?_⟩
  change ψ (AdjoinRoot.root _) x = q x
  rw [show ψ (AdjoinRoot.root _) = φ X from Ideal.Quotient.lift_mk _ _ _, hX]
  rfl

end PDG
