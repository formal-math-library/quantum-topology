/-
Automorphisms of a quasi-local algebra supported in a set of sites.
-/
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Automorphisms supported in a set of sites

An automorphism is supported in a set `Γ` of sites when it fixes the algebra of the other sites
and maps the algebra of `Γ` onto itself.  These automorphisms form a subgroup, increasing in
`Γ`; those of disjoint sets commute, and an automorphism preserving all regions normalises each.

## Main definitions

* `Quantum.Lattice.IsQuasiLocalAlgebra.regionPreserving`: the automorphisms that preserve every
  region.
* `Quantum.Lattice.IsQuasiLocalAlgebra.supportedAut`: the automorphisms supported in a set.
-/

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
include hι

/-- Two homomorphisms that agree on the algebras of a set and of its complement are equal. -/
theorem eq_of_eqOn_regionAlgebra {B : Type*} [CStarAlgebra B] {f g : A →⋆ₐ[ℂ] B} {Γ : Set V}
    (h : ∀ a ∈ hι.regionAlgebra Γ, f a = g a) (h' : ∀ a ∈ hι.regionAlgebra Γᶜ, f a = g a) :
    f = g := by
  have hC : IsClosed (StarAlgHom.equalizer f g : Set A) :=
    have hcont : ∀ φ : A →⋆ₐ[ℂ] B, Continuous φ := fun φ =>
      AddMonoidHomClass.continuous_of_bound φ 1 fun a => by
        simpa using NonUnitalStarAlgHom.norm_apply_le φ a
    isClosed_eq (hcont f) (hcont g)
  have htop := hι.eq_top_of_regionAlgebra_le hC h h'
  exact StarAlgHom.ext fun a => (htop ▸ StarSubalgebra.mem_top : a ∈ StarAlgHom.equalizer f g)

omit hι in
/-- The automorphisms of `A` mapping the algebra of every set of sites onto itself. -/
def regionPreserving (hι : IsQuasiLocalAlgebra d ι) : Subgroup (A ≃⋆ₐ[ℂ] A) where
  carrier := {f | ∀ (Γ : Set V), ∀ a ∈ hι.regionAlgebra Γ,
    f a ∈ hι.regionAlgebra Γ ∧ f.symm a ∈ hι.regionAlgebra Γ}
  one_mem' := fun _ _ ha => ⟨ha, ha⟩
  mul_mem' := fun hf hg Γ a ha =>
    ⟨(hf Γ _ (hg Γ a ha).1).1, (hg Γ _ (hf Γ a ha).2).2⟩
  inv_mem' := fun hf Γ a ha => ⟨(hf Γ a ha).2, (hf Γ a ha).1⟩

omit hι in
/-- The automorphisms of `A` supported in the set `Γ` of sites. -/
def supportedAut (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) : Subgroup (A ≃⋆ₐ[ℂ] A) where
  carrier := {f | (∀ a ∈ hι.regionAlgebra Γᶜ, f a = a) ∧
    ∀ a ∈ hι.regionAlgebra Γ, f a ∈ hι.regionAlgebra Γ ∧ f.symm a ∈ hι.regionAlgebra Γ}
  one_mem' := ⟨fun _ _ => rfl, fun _ ha => ⟨ha, ha⟩⟩
  mul_mem' := fun {f g} hf hg => ⟨fun a ha => by
      rw [StarAlgEquiv.mul_apply, hg.1 a ha, hf.1 a ha],
    fun a ha => ⟨(hf.2 _ (hg.2 a ha).1).1, (hg.2 _ (hf.2 a ha).2).2⟩⟩
  inv_mem' := fun {f} hf => ⟨fun a ha => by
      conv_lhs => rw [← hf.1 a ha]
      exact f.symm_apply_apply a,
    fun a ha => ⟨(hf.2 a ha).2, (hf.2 a ha).1⟩⟩

omit hι in
open scoped Classical in
/-- A subalgebra holding the parts of a finite volume inside and outside a set holds the volume. -/
theorem apply_mem_of_parts (hι : IsQuasiLocalAlgebra d ι) {C : StarSubalgebra ℂ A}
    (Γ : Set V) (X : Finset V) (h : ∀ Y ⊆ X, (Y : Set V) ⊆ Γ → ∀ a, ι Y a ∈ C)
    (h' : ∀ Y ⊆ X, (∀ y ∈ Y, y ∉ Γ) → ∀ a, ι Y a ∈ C) (a : VolumeOp d X) : ι X a ∈ C := by
  have hm : ({x ∈ X | x ∈ Γ} : Finset V) ⊆ X := Finset.filter_subset _ _
  have hn : ({x ∈ X | x ∉ Γ} : Finset V) ⊆ X := Finset.filter_subset _ _
  rw [eq_sum_opMatrix_smul_matrixUnit a, map_sum]
  refine sum_mem fun u _ => ?_
  rw [map_sum]
  refine sum_mem fun v _ => ?_
  have huv : matrixUnit X u v = productOp fun x : X => Matrix.single (u x) (v x) (1 : ℂ) := by
    refine opMatrix_injective ?_
    rw [opMatrix_matrixUnit]
    ext p q
    rw [opMatrix_productOp]
    simp only [Matrix.single, Matrix.of_apply, Fintype.prod_ite_zero, Finset.prod_const_one,
      funext_iff, forall_and]
  rw [map_smul, huv, productOp_eq_mul hm hn (Finset.disjoint_filter_filter_not _ _ _)
    (Finset.filter_union_filter_not_eq _ _), map_mul, hι.apply_includeOp, hι.apply_includeOp]
  exact SMulMemClass.smul_mem _ (mul_mem
    (h _ hm (fun y hy => (Finset.mem_filter.1 hy).2) _)
    (h' _ hn (fun y hy => (Finset.mem_filter.1 hy).2) _))

variable {Γ Γ' : Set V} {f g : A ≃⋆ₐ[ℂ] A}

/-- A supported automorphism fixes the elements of every disjoint set. -/
theorem apply_eq_self_of_disjoint (hf : f ∈ hι.supportedAut Γ) (h : Disjoint Γ Γ') {a : A}
    (ha : a ∈ hι.regionAlgebra Γ') : f a = a :=
  hf.1 a (hι.regionAlgebra_mono h.subset_compl_left ha)

/-- A supported automorphism preserves the algebra of every larger set. -/
theorem apply_mem_of_subset (hf : f ∈ hι.supportedAut Γ) (h : Γ ⊆ Γ') {a : A}
    (ha : a ∈ hι.regionAlgebra Γ') : f a ∈ hι.regionAlgebra Γ' := by
  refine hι.map_mem_regionAlgebra (f : A →⋆ₐ[ℂ] A) (fun X hX b => ?_) ha
  classical
  exact hι.apply_mem_of_parts (C := (hι.regionAlgebra Γ').comap (f : A →⋆ₐ[ℂ] A)) Γ X
    (fun Y hYX hY c => hι.regionAlgebra_mono h (hf.2 _ (hι.apply_mem_regionAlgebra hY c)).1)
    (fun Y hYX hY c => by
      show f (ι Y c) ∈ hι.regionAlgebra Γ'
      rw [hf.1 _ (hι.apply_mem_regionAlgebra (fun y hy => hY y hy) c)]
      exact hι.apply_mem_regionAlgebra ((Finset.coe_subset.2 hYX).trans hX) c) b

/-- Supported automorphisms increase with the set. -/
theorem supportedAut_mono (h : Γ ⊆ Γ') : hι.supportedAut Γ ≤ hι.supportedAut Γ' :=
  fun _ hf => ⟨fun a ha => hf.1 a (hι.regionAlgebra_mono (Set.compl_subset_compl.2 h) ha),
    fun _ ha => ⟨hι.apply_mem_of_subset hf h ha,
      hι.apply_mem_of_subset ((hι.supportedAut Γ).inv_mem hf) h ha⟩⟩

/-- Automorphisms supported in disjoint sets commute. -/
theorem commute_of_supportedAut (hf : f ∈ hι.supportedAut Γ) (hg : g ∈ hι.supportedAut Γ')
    (h : Disjoint Γ Γ') : Commute f g := by
  have key : ∀ a ∈ hι.regionAlgebra Γ, f (g a) = g (f a) := fun a ha => by
    rw [hι.apply_eq_self_of_disjoint hg h.symm ha,
      hι.apply_eq_self_of_disjoint hg h.symm (hf.2 a ha).1]
  refine StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.eq_of_eqOn_regionAlgebra
    (f := ((f * g : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)) (g := ((g * f : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)) key
    fun b hb => ?_) a
  show f (g b) = g (f b)
  rw [hf.1 b hb, hf.1 _ (hι.apply_mem_of_subset hg h.subset_compl_left hb)]

/-- An automorphism preserving every region normalises the automorphisms supported in a set. -/
theorem conj_mem_supportedAut (hg : g ∈ hι.regionPreserving) (hf : f ∈ hι.supportedAut Γ) :
    g * f * g⁻¹ ∈ hι.supportedAut Γ :=
  ⟨fun a ha => by
    show g (f (g.symm a)) = a
    rw [hf.1 _ (hg _ a ha).2, StarAlgEquiv.apply_symm_apply],
  fun a ha => ⟨(hg _ _ (hf.2 _ (hg _ a ha).2).1).1, (hg _ _ (hf.2 _ (hg _ a ha).2).2).1⟩⟩

/-- An automorphism preserving every region and fixing that of the complement is supported. -/
theorem mem_supportedAut_of_regionPreserving (hg : g ∈ hι.regionPreserving)
    (h : ∀ a ∈ hι.regionAlgebra Γᶜ, g a = a) : g ∈ hι.supportedAut Γ :=
  ⟨h, hg Γ⟩

end Quantum.Lattice.IsQuasiLocalAlgebra
