/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.CopyMap
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Products of spaces with an action of `G × B^ℓ × T_sc`

The product of two such spaces with the diagonal action, and a space seen on more copies of the
Borel subgroup.  The regular functions of a product are the tensor product of those of the
factors.

## Main definitions

* `MatrixFactorization.BorelSpace.prod`, `MatrixFactorization.BorelSpace.withCopies`: the spaces.
* `MatrixFactorization.prodRingEquiv`: the regular functions of a product as a tensor product.
-/

noncomputable section

open TensorProduct

namespace MatrixFactorization

section Ring

variable {Z Z' Y Y' : Type*} {R : Subalgebra ℂ (Z → ℂ)} {R' : Subalgebra ℂ (Y → ℂ)}

/-- Regular functions on a product pull back along regular maps of the factors. -/
theorem prodRing_comp_map {R₁ : Subalgebra ℂ (Z' → ℂ)} {R₁' : Subalgebra ℂ (Y' → ℂ)} (u : Z' → Z)
    (v : Y' → Y) (hu : ∀ a ∈ R, (fun z => a (u z)) ∈ R₁) (hv : ∀ b ∈ R', (fun y => b (v y)) ∈ R₁')
    {f : Z × Y → ℂ} (hf : f ∈ prodRing R R') :
    (fun p : Z' × Y' => f (u p.1, v p.2)) ∈ prodRing R₁ R₁' := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact fst_mem_prodRing (hu a ha)
    · exact snd_mem_prodRing (hv b hb)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

variable (R R')

/-- The product of two functions as a function on the product. -/
def prodRingHom : R ⊗[ℂ] R' →ₐ[ℂ] prodRing R R' :=
  Algebra.TensorProduct.lift
    { toFun := fun a => ⟨fun p => (a : Z → ℂ) p.1, fst_mem_prodRing a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
    { toFun := fun b => ⟨fun p => (b : Y → ℂ) p.2, snd_mem_prodRing b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
    fun _ _ => Commute.all _ _

variable {R R'}

@[simp] theorem coe_prodRingHom_tmul (a : R) (b : R') (p : Z × Y) :
    (prodRingHom R R' (a ⊗ₜ b) : Z × Y → ℂ) p = (a : Z → ℂ) p.1 * (b : Y → ℂ) p.2 :=
  rfl

set_option synthInstance.maxHeartbeats 100000 in
theorem prodRingHom_injective : Function.Injective (prodRingHom R R') := by
  classical
  intro x₁ x₂ h₁₂
  let : AddCommGroup (R ⊗[ℂ] R') := TensorProduct.addCommGroup
  rw [← sub_eq_zero]
  have hx : prodRingHom R R' (x₁ - x₂) = 0 := by rw [map_sub, h₁₂, sub_self]
  generalize x₁ - x₂ = x at hx ⊢
  let B := Module.Free.chooseBasis ℂ R
  obtain ⟨b, rfl⟩ := eq_repr_basis_left B x
  rw [Finsupp.sum, map_sum] at hx
  have h : ∀ y : Y, ∀ i ∈ b.support, (b i : Y → ℂ) y = 0 := by
    intro y
    refine linearIndependent_iff'.1 B.linearIndependent b.support (fun i => (b i : Y → ℂ) y)
      (Subtype.ext (funext fun z => ?_))
    have := congrFun (congrArg Subtype.val hx) (z, y)
    simpa [Finset.sum_apply, mul_comm] using this
  exact Finset.sum_eq_zero fun i hi => by
    simp only [show b i = 0 from Subtype.ext (funext fun y => h y i hi), tmul_zero]

theorem prodRingHom_surjective : Function.Surjective (prodRingHom R R') := by
  intro f
  obtain ⟨f, hf⟩ := f
  suffices ∃ x, (prodRingHom R R' x : Z × Y → ℂ) = f from
    let ⟨x, hx⟩ := this; ⟨x, Subtype.ext hx⟩
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨(⟨a, ha⟩ : R) ⊗ₜ 1, funext fun p => mul_one _⟩
    · exact ⟨(1 : R) ⊗ₜ ⟨b, hb⟩, funext fun p => one_mul _⟩
  | algebraMap c =>
    exact ⟨algebraMap ℂ _ c, congrArg Subtype.val ((prodRingHom R R').commutes c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, congrArg Subtype.val (map_add (prodRingHom R R') u v)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u * v, congrArg Subtype.val (map_mul (prodRingHom R R') u v)⟩

variable (R R') in
/-- The regular functions of a product are the tensor product of those of the factors. -/
def prodRingEquiv : R ⊗[ℂ] R' ≃ₐ[ℂ] prodRing R R' :=
  AlgEquiv.ofBijective (prodRingHom R R') ⟨prodRingHom_injective, prodRingHom_surjective⟩

/-- The regular functions of a product are finitely generated with those of the factors. -/
theorem fg_prodRing (hR : R.FG) (hR' : R'.FG) : (prodRing R R').FG := by
  obtain ⟨s, hs, rfl⟩ := Subalgebra.fg_def.1 hR
  obtain ⟨t, ht, rfl⟩ := Subalgebra.fg_def.1 hR'
  refine Subalgebra.fg_def.2 ⟨(fun a p => a p.1) '' s ∪ (fun b p => b p.2) '' t,
    (hs.image _).union (ht.image _), le_antisymm ?_ ?_⟩
  · exact Algebra.adjoin_mono (Set.union_subset_union (Set.image_mono Algebra.subset_adjoin)
      (Set.image_mono Algebra.subset_adjoin))
  · refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> simp only [SetLike.mem_coe] at *
    · induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    · induction hb using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

end Ring

namespace BorelSpace

variable {n ℓ ℓ' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The product of two spaces, with the diagonal action. -/
@[reducible] def prod (S T : BorelSpace G R₀ n ℓ) : BorelSpace G R₀ n ℓ where
  Point := S.Point × T.Point
  ring := prodRing S.ring T.ring
  variety := S.variety.prod T.variety
  regular_inv := S.regular_inv
  regular_smul a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact prodRing_comp_map (fun h => h) Prod.fst (fun _ h => h)
          (fun _ h => fst_mem_prodRing h) (S.regular_smul b hb)
      · exact prodRing_comp_map (fun h => h) Prod.snd (fun _ h => h)
          (fun _ h => snd_mem_prodRing h) (T.regular_smul b hb)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- A space with further copies, that act trivially. -/
@[reducible] def withCopies (S : BorelSpace G R₀ n ℓ) (e : Fin ℓ ↪o Fin ℓ') :
    BorelSpace G R₀ n ℓ' where
  Point := S.Point
  action := MulAction.compHom S.Point (restrictHom G n e)
  ring := S.ring
  regular_inv := S.regular_inv
  regular_smul a ha :=
    prodRing_comp_map (restrictHom G n e) id (fun _ h => mem_equivGroupRing_comp_restrictHom e h)
      (fun _ h => h) (S.regular_smul a ha)

variable (S T : BorelSpace G R₀ n ℓ)

/-- The first projection of a product. -/
def fstMap : CopyMap (S.prod T) S where
  toFun := Prod.fst
  copies := id
  groupPart := MonoidHom.fst _ _
  groupPart_regular a ha := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  regular _ := fst_mem_prodRing
  map_smul _ _ := rfl

/-- The second projection of a product. -/
def sndMap : CopyMap (S.prod T) T where
  toFun := Prod.snd
  copies := id
  groupPart := MonoidHom.fst _ _
  groupPart_regular a ha := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  regular _ := snd_mem_prodRing
  map_smul _ _ := rfl

end BorelSpace

end MatrixFactorization
