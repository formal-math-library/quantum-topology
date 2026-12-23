import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.PointPushforwardExact

/-!
# Dimensions of a space that is the direct sum of its weights in one degree

A space identified with the direct sum of the values of the functors `F l` at one object, over the
cocharacters `l` with `l x = e`, is zero when these values are, has the dimension of the only one
that is not zero, and has dimension at least the number of those that are not zero. The cohomology
of a Satake module in one degree is such a sum, of its weight spaces.

## Main results

* `SatakeTheory.nonempty_weightSplitting`: the splitting of cohomology.
* `SatakeTheory.finrank_eq_of_splitting`, `SatakeTheory.card_le_finrank_of_splitting`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

open scoped DirectSum

namespace SatakePackage.SatakeTheory

section General

variable {k : Type u} [Field k] {C : Type*} [Category* C] {X : Type u} [AddCommGroup X]
  {F : (X →+ ℤ) → C ⥤ ModuleCat.{u} k} {A : C} {x : X} {e : ℤ} {M : ModuleCat.{u} k}
  (E : M ≃ₗ[k] ⨁ l : {l : X →+ ℤ // l x = e}, (F l.1).obj A)

include E

/-- A sum of zero spaces is zero. -/
theorem subsingleton_of_splitting (h : ∀ l : X →+ ℤ, l x = e → Subsingleton ((F l).obj A)) :
    Subsingleton M := by
  have : ∀ l : {l : X →+ ℤ // l x = e}, Subsingleton ((F l.1).obj A) := fun l => h l.1 l.2
  exact E.injective.subsingleton

/-- A direct sum with one term that is not zero has the dimension of that term. -/
theorem finrank_eq_of_splitting {i : X →+ ℤ} (hi : i x = e)
    (h : ∀ j : X →+ ℤ, j x = e → j ≠ i → Subsingleton ((F j).obj A)) :
    Module.finrank k M = Module.finrank k ((F i).obj A) := by
  classical
  refine (E.trans (LinearEquiv.ofBijective (DirectSum.component k _
    (fun l : {l : X →+ ℤ // l x = e} => (F l.1).obj A) ⟨i, hi⟩) ⟨fun a b hab =>
      DirectSum.ext_component k fun j => ?_, fun w => ⟨DirectSum.lof k _
        (fun l : {l : X →+ ℤ // l x = e} => (F l.1).obj A) ⟨i, hi⟩ w,
          DirectSum.component.lof_self _ _ _⟩⟩)).finrank_eq
  by_cases hj : j = ⟨i, hi⟩
  · exact hj ▸ hab
  · have := h j.1 j.2 fun h => hj (Subtype.ext h)
    exact Subsingleton.elim _ _

/-- A sum with almost all terms zero and the others finite is finite. -/
theorem finite_of_splitting (s : Finset (X →+ ℤ)) (hs : ∀ l ∉ s, Subsingleton ((F l).obj A))
    (h : ∀ l, Module.Finite k ((F l).obj A)) : Module.Finite k M := by
  classical
  have : ∀ l : {l : X →+ ℤ // l x = e}, Module.Finite k ((F l.1).obj A) := fun l => h l.1
  have := finite_directSum_of_finset (k := k)
    (fun l : {l : X →+ ℤ // l x = e} => ((F l.1).obj A : Type u)) (s.subtype _) fun l hl =>
      hs l.1 fun h => hl (Finset.mem_subtype.2 h)
  exact Module.Finite.equiv E.symm

/-- There are at most as many terms that are not zero as the dimension. -/
theorem card_le_finrank_of_splitting [Module.Finite k M] {q : (X →+ ℤ) → Prop}
    [Finite {l : X →+ ℤ // q l ∧ l x = e}]
    (hq : ∀ l, q l → 0 < Module.finrank k ((F l).obj A)) :
    Nat.card {l : X →+ ℤ // q l ∧ l x = e} ≤ Module.finrank k M := by
  classical
  have := Fintype.ofFinite {l : X →+ ℤ // q l ∧ l x = e}
  let W : {l : X →+ ℤ // l x = e} → Type u := fun l => (F l.1).obj A
  have : ∀ l : {l : X →+ ℤ // q l ∧ l x = e}, Module.Finite k ((F l.1).obj A) := fun l =>
    Module.finite_of_finrank_pos (hq l.1 l.2.1)
  have := Module.Finite.equiv E
  let j : {l : X →+ ℤ // q l ∧ l x = e} → {l : X →+ ℤ // l x = e} := fun l => ⟨l.1, l.2.2⟩
  let Φ : (∀ l, W (j l)) →ₗ[k] ⨁ l, W l :=
    ∑ l, (DirectSum.lof k _ W (j l)).comp (LinearMap.proj (φ := fun l => W (j l)) l)
  have hΦ : Function.Injective Φ := fun a c h => funext fun l => by
    have hc : ∀ a, DirectSum.component k _ W (j l) (Φ a) = a l := fun a => by
      rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single l]
      · exact DFinsupp.single_eq_same
      · exact fun i _ hi => DFinsupp.single_eq_of_ne fun h => hi (Subtype.ext (congrArg
          (fun x : {l : X →+ ℤ // l x = e} => x.1) h).symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [← hc a, h, hc c]
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [Module.finrank_pi_fintype] at hle
  rw [E.finrank_eq, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  exact le_trans (Finset.sum_le_sum fun l _ => hq l.1 l.2.1) hle

end General

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG in
/-- The cohomology of a Satake module in one degree is the sum of its weight spaces. -/
theorem nonempty_weightSplitting (hA : ρ.IsSatakeModule P N A) (e : ℤ) :
    Nonempty (((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
      ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A) :=
  (weightClauses hG ρ P N hA).2.2.nonempty.map fun f => f e

end SatakePackage.SatakeTheory

end
