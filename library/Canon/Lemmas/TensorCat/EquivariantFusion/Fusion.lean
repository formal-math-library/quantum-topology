/-
The equivariantization of a fusion category by a finite group is a fusion category.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.EquivariantFusion.Induced
import Canon.Lemmas.TensorCat.EquivariantFusion.Regular
import Canon.Lemmas.TensorCat.EquivariantFusion.Rigid
import Canon.Lemmas.TensorCat.EquivariantFusion.Split
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Basic

/-!
# The equivariantization of a fusion category

Let `T` be an action of a finite group `G` on a fusion category `C` over a field `k` in which
the order of `G` is invertible, by `k`-linear functors. The equivariantization `Equivariant T`
is a fusion category over `k`:

* it has finite biproducts and split idempotents, computed on the underlying objects
  (`TensorCat.Equivariant.hasFiniteBiproducts`, `TensorCat.Equivariant.isIdempotentComplete`);
* its spaces of morphisms are finite dimensional (`TensorCat.Equivariant.finite_hom`);
* every morphism is von Neumann regular, by averaging over the group
  (`TensorCat.Equivariant.exists_comp_comp_eq`);
* the induced objects of the simple objects of `C` map non-trivially to every non-zero
  equivariant object (`TensorCat.Equivariant.exists_generators`);
* it is rigid (`TensorCat.Equivariant.nonempty_rigidCategory`), its tensor product is bilinear
  and the endomorphisms of its unit object are the scalars.

These are the hypotheses of `SemisimpleAbelian.isFusion_of_regular`.

## Main results

* `TensorCat.Equivariant.isFusion_of_card_ne_zero`, `TensorCat.Equivariant.isFusion`.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace Equivariant

variable (k : Type w') [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] (T : GroupAction G C)
  [∀ g, (T.F g).Additive]

include k in
/-- Finitely many equivariant objects (the induced objects of the simple objects) map
non-trivially to every non-zero equivariant object for an action of a finite group on a fusion
category. -/
theorem exists_generators [Finite G] :
    ∃ (n : ℕ) (S : Fin n → Equivariant T),
      ∀ A : Equivariant T, 𝟙 A ≠ 0 → ∃ (j : Fin n) (f : S j ⟶ A), f ≠ 0 := by
  have := Fintype.ofFinite G
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨n, S, -, hS⟩ := IsMultifusion.finite_simples (k := k) (C := C)
  refine ⟨n, fun j => ind T (S j), fun A hA => ?_⟩
  obtain ⟨m, R, b, hR, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k A.obj
  have hX : 𝟙 A.obj ≠ 0 := fun h => hA (hom_ext h)
  -- the decomposition of the underlying object has at least one simple summand
  have hm : 0 < m := by
    by_contra h0
    obtain rfl : m = 0 := by omega
    refine hX ?_
    have h1 : 𝟙 b.pt = 0 := hb.isLimit.hom_ext fun ⟨i⟩ => i.elim0
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, h1, zero_comp, comp_zero]
  have := hR ⟨0, hm⟩
  obtain ⟨j, ⟨φ⟩⟩ := hS (R ⟨0, hm⟩) (hR ⟨0, hm⟩)
  -- a non-zero morphism from a simple object of the list to the underlying object
  have hg : φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv ≠ 0 := by
    intro h
    have h2 : φ.hom ≫ (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv) ≫ e.hom ≫ b.π ⟨0, hm⟩ = 𝟙 _ := by
      simp
    rw [h, zero_comp, comp_zero] at h2
    exact id_nonzero (R ⟨0, hm⟩) h2.symm
  exact ⟨j, indLift (φ.inv ≫ b.ι ⟨0, hm⟩ ≫ e.inv), indLift_ne_zero _ hg⟩

variable [∀ g, (T.F g).Linear k]

/-- The equivariantization of a fusion category over `k` by an action of a finite group whose
order is invertible in `k` is a fusion category over `k`. -/
theorem isFusion_of_card_ne_zero [Finite G] (hG : (Nat.card G : k) ≠ 0) :
    IsFusion k (Equivariant T) := by
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hic : IsIdempotentComplete C := by
    let := IsLocallyFinite.toAbelian k C
    infer_instance
  have : HasFiniteBiproducts (Equivariant T) := hasFiniteBiproducts
  have : IsIdempotentComplete (Equivariant T) := isIdempotentComplete
  have hfin : ∀ X Y : Equivariant T, Module.Finite k (X ⟶ Y) := fun X Y =>
    haveI : Module.Finite k (X.obj ⟶ Y.obj) := IsLocallyFinite.finite_hom _ _
    finite_hom k X Y
  obtain ⟨n, S, hS⟩ := exists_generators k T
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  exact SemisimpleAbelian.isFusion_of_regular k
    (fun f => exists_comp_comp_eq k hG
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f)
    hfin S hS (nonempty_rigidCategory (IsMultitensor.rigid k)) monoidalPreadditiveB
    (monoidalLinear k) (unit_end_bijective k IsFusion.unit_end)

/-- The equivariantization of a fusion category over a field of characteristic zero by an
action of a finite group is a fusion category. -/
theorem isFusion [CharZero k] [Finite G] : IsFusion k (Equivariant T) :=
  isFusion_of_card_ne_zero k T (Nat.cast_ne_zero.2 Nat.card_pos.ne')

end Equivariant

end TensorCat
