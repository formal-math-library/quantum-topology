import Canon.Lemmas.MainEquivalence.CompactValues.Telescope

/-!
# Objects reached from a class

Let `H` be a functor and `P` an object of its target.  An object `X` is *reached* from a class `S`
if all maps from `P` to the value at `X` are sums of maps through values at objects of `S`.  If `P`
is compact and `H` is exact and keeps coproducts, then coproducts, retracts and telescopes of
reached objects are reached.

## Main definitions and results

* `SatakeTheory.MainEquivalence.reachedObjects S H P`: the objects reached from `S`.
* `SatakeTheory.MainEquivalence.reachedObjects_of_closure`,
  `SatakeTheory.MainEquivalence.reachedObjects_sigma`,
  `SatakeTheory.MainEquivalence.reachedObjects_telescope`: closure properties.
-/

universe w

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {T : Type*} [Category* T] {D : Type*} [Category* D] [Preadditive D]

/-- The maps from `P` to the value at `X` are sums of maps through the values at objects of `S`. -/
def reachedObjects (S : ObjectProperty T) (H : T ⥤ D) (P : D) : ObjectProperty T := fun X =>
  ∀ a : P ⟶ H.obj X, a ∈ AddSubgroup.closure {b | ∃ (N : T) (_ : S N) (a' : P ⟶ H.obj N)
    (g : N ⟶ X), b = a' ≫ H.map g}

variable {S : ObjectProperty T} {H : T ⥤ D} {P : D} {X : T}

/-- Objects of the class are reached. -/
theorem reachedObjects_of_prop (h : S X) : reachedObjects S H P X := fun a =>
  AddSubgroup.subset_closure ⟨X, h, a, 𝟙 X, by rw [H.map_id, Category.comp_id]⟩

/-- Objects are reached if their maps are sums of maps through reached objects. -/
theorem reachedObjects_of_closure
    (h : ∀ a : P ⟶ H.obj X, a ∈ AddSubgroup.closure {b | ∃ (N : T) (_ : reachedObjects S H P N)
      (a' : P ⟶ H.obj N) (g : N ⟶ X), b = a' ≫ H.map g}) : reachedObjects S H P X := by
  intro a
  refine (AddSubgroup.closure_le _).2 ?_ (h a)
  rintro _ ⟨N, hN, a', g, rfl⟩
  refine AddSubgroup.closure_induction (p := fun b _ => b ≫ H.map g ∈ AddSubgroup.closure _)
    ?_ ?_ ?_ ?_ (hN a')
  · rintro _ ⟨M, hM, b, f, rfl⟩
    exact AddSubgroup.subset_closure ⟨M, hM, b, f ≫ g, by rw [H.map_comp, Category.assoc]⟩
  · rw [zero_comp]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [Preadditive.add_comp]
    exact add_mem hx hy
  · intro x _ hx
    rw [Preadditive.neg_comp]
    exact neg_mem hx

instance : (reachedObjects S H P).IsStableUnderRetracts where
  of_retract r h := reachedObjects_of_closure fun a => AddSubgroup.subset_closure
    ⟨_, h, a ≫ H.map r.i, r.r, by rw [Category.assoc, ← H.map_comp, r.retract, H.map_id,
      Category.comp_id]⟩

/-- Coproducts of reached objects are reached from compact objects. -/
theorem reachedObjects_sigma [HasCoproducts.{w} D] (hP : factorsFiniteSums.{w} D P) {J : Type w}
    {Y : J → T} [HasCoproduct Y] [PreservesColimit (Discrete.functor Y) H]
    (h : ∀ j, reachedObjects S H P (Y j)) : reachedObjects S H P (∐ Y) := by
  refine reachedObjects_of_closure fun a => ?_
  let e := PreservesCoproduct.iso H Y
  obtain ⟨s, hs⟩ := hP _ (a ≫ e.hom)
  have he (j : J) : Sigma.ι (fun j => H.obj (Y j)) j ≫ e.inv = H.map (Sigma.ι Y j) := by
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  have ha := congrArg (· ≫ e.inv) hs
  simp only [sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
    e.hom_inv_id, Category.comp_id, he] at ha
  rw [← ha]
  refine sum_mem fun j _ => AddSubgroup.subset_closure ⟨Y j, h j, a ≫ e.hom ≫ sigmaProj _ j,
    Sigma.ι Y j, by simp only [Category.assoc]⟩

variable [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [HasCoproducts.{w} T] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  [H.CommShift ℤ] [H.IsTriangulated] [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) H]

/-- Telescopes of reached objects are reached from compact objects. -/
theorem reachedObjects_telescope (hP : factorsFiniteSums.{w} D P) {W : ℕ → T}
    {s : ∀ n, W n ⟶ W (n + 1)} {Z : T} {a : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ Z}
    {b : Z ⟶ (∐ fun n : ULift.{w} ℕ => W n.down)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (telescopeMap W s) a b ∈ distTriang T)
    (h : ∀ n, reachedObjects S H P (W n)) : reachedObjects S H P Z := by
  refine reachedObjects_of_closure fun x => ?_
  obtain ⟨n, g, hg⟩ := exists_comp_telescope_eq (map_telescope_distinguished H hT) (fun f => hP _ f)
    (fun f => (factorsFiniteSums.{w} D).le_shift (-1 : ℤ) _ hP _ f) x
  refine AddSubgroup.subset_closure ⟨W n, h n, g,
    Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a, hg.symm.trans ?_⟩
  rw [PreservesCoproduct.inv_hom, ← Category.assoc (Sigma.ι _ _), ι_comp_sigmaComparison,
    H.map_comp]

end SatakeTheory.MainEquivalence
