/-
The value of a surgery presentation, on any representatives of the simple objects.
-/
import Canon.Lemmas.ReshetikhinTuraev.ColouredTraceIso
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# Surgery values on any representatives of the simple objects

The value of a surgery presentation is a sum over the colourings of a link by simple objects, one
from each isomorphism class.  It does not depend on the choice of these objects.

## Main results

* `ReshetikhinTuraev.braidClosureValue_eq_of_complete`
* `ReshetikhinTuraev.IsInvariant.isSurgeryValue_iff_of_complete`
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {J : Type*} [Fintype J]
  (V : J → C) [HasBiproduct V] [∀ j, Simple (V j)] (hinj : ∀ i j, Nonempty (V i ≅ V j) → i = j)
  (hsurj : ∀ X : C, Simple X → ∃ j, Nonempty (X ≅ V j))

include hinj hsurj

/-- **`ReshetikhinTuraev.braidClosureValue` is independent of the representatives**: it is the
normalised sum over the colourings by the members of any finite family of simple objects with
exactly one member in each isomorphism class. -/
theorem braidClosureValue_eq_of_complete [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (θ : 𝟭 C ≅ 𝟭 C) (D : k) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue k θ D w = braidClosureValue.ofFamily k θ V D w := by
  let σ : J ≃ SimpleClass C := SimpleClass.equivOfComplete V hinj hsurj
  have e (j : J) : V j ≅ (σ j).out := (SimpleClass.nonempty_out_mk_iso (V j)).some.symm
  have hΔ : braidClosureValue.gaussSumInv k θ V =
      braidClosureValue.gaussSumInv k θ fun a : SimpleClass C => a.out :=
    Fintype.sum_equiv σ _ _ fun j => by
      rw [twistScalar_eq_of_iso k θ (e j), ribbonScalarDim_eq_of_iso k θ (e j)]
  have hsum : braidClosureValue.kirbySum k θ V w =
      braidClosureValue.kirbySum k θ (fun a : SimpleClass C => a.out) w :=
    Fintype.sum_equiv ((Equiv.refl _).arrowCongr σ) _ _ fun col => by
      rw [colouredTrace_congr_of_iso θ V _ w col _ fun c => e (col c)]
      exact congrArg (· * _) (Finset.prod_congr rfl fun c _ =>
        ribbonScalarDim_eq_of_iso k θ (e (col c)))
  rw [braidClosureValue, braidClosureValue.ofFamily, braidClosureValue.ofFamily, hΔ, hsum]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- **`ReshetikhinTuraev.IsInvariant.IsSurgeryValue` is independent of the representatives**: the
values of an oriented manifold are those of its surgery presentations on any finite family of simple
objects with exactly one member in each isomorphism class. -/
theorem IsInvariant.isSurgeryValue_iff_of_complete (θ : 𝟭 C ≅ 𝟭 C) (D : k) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (z : k) : IsSurgeryValue k θ D M o z ↔ ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosureSurgery w M o ∧ z = braidClosureValue.ofFamily k θ V D w := by
  constructor
  · rintro ⟨n, w, hw, _, _, rfl⟩
    exact ⟨n, w, hw, braidClosureValue_eq_of_complete k V hinj hsurj θ D w⟩
  · rintro ⟨n, w, hw, rfl⟩
    let σ : J ≃ SimpleClass C := SimpleClass.equivOfComplete V hinj hsurj
    have e : ∀ a : SimpleClass C, Nonempty (a.out ≅ V (σ.symm a)) :=
      σ.forall_congr_right.1 fun j => by
        rw [σ.symm_apply_apply]
        exact SimpleClass.nonempty_out_mk_iso (V j)
    have := Fintype.ofEquiv J σ
    have := hasProduct_of_equiv_of_iso V (fun a : SimpleClass C => a.out) σ.symm fun a => (e a).some
    have : HasBiproduct fun a : SimpleClass C => a.out := HasBiproduct.of_hasProduct _
    exact ⟨n, w, hw, inferInstance, inferInstance,
      (braidClosureValue_eq_of_complete k V hinj hsurj θ D w).symm⟩

end ReshetikhinTuraev
