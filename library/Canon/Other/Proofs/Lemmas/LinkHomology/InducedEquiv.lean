import Canon.Other.Proofs.Lemmas.LinkHomology.Splitting
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Isomorphisms of homology induced on essential summands

Two complexes are split into three subcomplexes, two of them acyclic, and the remaining summands
are carried isomorphically into each other by a map that respects one degree. Then the map
induces an isomorphism of the homology in that degree.
-/

namespace Canon.LinkHomology

open LinearMap

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

/-- A differential with a degree projection and a splitting whose first summand is homogeneous
and whose other two are acyclic. -/
structure SplitInDegree (d : M →ₗ[R] M) (C C₀ : Submodule R M) (X₁ X₂ X₃ : Submodule R M)
    (π : M →ₗ[R] M) : Prop where
  isInternal : DirectSum.IsInternal ![X₁, X₂, X₃]
  map_le : X₁.map d ≤ X₁ ∧ X₂.map d ≤ X₂ ∧ X₃.map d ≤ X₃
  acyclic : IsAcyclicSubcomplex d X₂ ∧ IsAcyclicSubcomplex d X₃
  proj_mem : ∀ x, π x ∈ C
  proj_of_mem : ∀ x ∈ C, π x = x
  proj_stable : ∀ x ∈ X₁, π x ∈ X₁
  proj_d : ∀ x, ∃ y ∈ C₀, π (d x) = d y
  d_proj : ∀ x, d x = 0 → d (π x) = 0

namespace SplitInDegree

variable {d : M →ₗ[R] M} {C C₀ X₁ X₂ X₃ : Submodule R M} {π : M →ₗ[R] M}

theorem map_le_apply (h : SplitInDegree d C C₀ X₁ X₂ X₃ π) (k : Fin 3) :
    (![X₁, X₂, X₃] k).map d ≤ ![X₁, X₂, X₃] k := by
  match k with
  | 0 => exact h.map_le.1
  | 1 => exact h.map_le.2.1
  | 2 => exact h.map_le.2.2

/-- A cycle of the degree is homologous within the degree to a cycle of the first summand. -/
theorem exists_representative (h : SplitInDegree d C C₀ X₁ X₂ X₃ π) {z : M} (hz : z ∈ C)
    (hd : d z = 0) : ∃ v ∈ X₁ ⊓ (C ⊓ ker d), ∃ y ∈ C₀, z - v = d y := by
  obtain ⟨v, hv, hdv, y, hy⟩ := exists_cycle_add_boundary h.isInternal h.map_le_apply 0
    (fun k hk => by
      match k with
      | 0 => exact absurd rfl hk
      | 1 => exact h.acyclic.1
      | 2 => exact h.acyclic.2) hd
  obtain ⟨y₀, hy₀, he⟩ := h.proj_d y
  refine ⟨π v, ⟨h.proj_stable v hv, h.proj_mem v, mem_ker.2 (h.d_proj v hdv)⟩, y₀, hy₀, ?_⟩
  rw [← he]
  conv_lhs => rw [← h.proj_of_mem z hz, ← map_sub, hy, add_sub_cancel_left]

/-- A cycle of the first summand is a boundary from `C₀` only if it is one inside the summand. -/
theorem boundary_iff (h : SplitInDegree d C C₀ X₁ X₂ X₃ π) {v : M} (hv : v ∈ X₁ ⊓ C) :
    (∃ y ∈ C₀, d y = v) ↔ ∃ y ∈ X₁, d y = v := by
  constructor
  · rintro ⟨y, -, hy⟩
    exact exists_mem_of_eq_boundary (X := ![X₁, X₂, X₃]) h.isInternal h.map_le_apply 0 hv.1 hy
  · rintro ⟨y, -, hy⟩
    obtain ⟨y₀, hy₀, he⟩ := h.proj_d y
    exact ⟨y₀, hy₀, he.symm.trans (by rw [hy, h.proj_of_mem v hv.2])⟩

end SplitInDegree

/-- A map that carries the first summand isomorphically to the other one and respects the degree
induces an isomorphism of homology in that degree. -/
theorem exists_equiv_of_split {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'} {C C₀ X₁ X₂ X₃ : Submodule R M}
    {C' C₀' Y₁ Y₂ Y₃ : Submodule R M'} {π : M →ₗ[R] M} {π' : M' →ₗ[R] M'}
    (h : SplitInDegree d C C₀ X₁ X₂ X₃ π) (h' : SplitInDegree d' C' C₀' Y₁ Y₂ Y₃ π')
    (ρ : M →ₗ[R] M') (hinj : Set.InjOn ρ X₁) (hmap : X₁.map ρ = Y₁)
    (hρd : ∀ v ∈ X₁, ρ (d v) = d' (ρ v)) (hρπ : ∀ v ∈ X₁, π' (ρ v) = ρ (π v)) :
    ∃ e : (↥(C ⊓ ker d) ⧸ (C₀.map d).comap (C ⊓ ker d).subtype) ≃ₗ[R]
        (↥(C' ⊓ ker d') ⧸ (C₀'.map d').comap (C' ⊓ ker d').subtype),
      ∀ z : ↥(C ⊓ ker d), z.1 ∈ X₁ → ∃ z' : ↥(C' ⊓ ker d'), z'.1 = ρ z.1 ∧
        e (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  let S : Submodule R M := X₁ ⊓ (C ⊓ ker d)
  have hS : ∀ v ∈ S, ρ v ∈ Y₁ ⊓ (C' ⊓ ker d') := by
    rintro v ⟨hv, hvC, hvd⟩
    refine ⟨hmap ▸ Submodule.mem_map_of_mem hv, ?_, ?_⟩
    · rw [← h.proj_of_mem v hvC, ← hρπ v hv]
      exact h'.proj_mem _
    · rw [SetLike.mem_coe, mem_ker, ← hρd v hv, hvd, map_zero]
  let Ψ : S →ₗ[R] (↥(C ⊓ ker d) ⧸ (C₀.map d).comap (C ⊓ ker d).subtype) :=
    Submodule.mkQ _ ∘ₗ Submodule.inclusion inf_le_right
  let Φ : S →ₗ[R] (↥(C' ⊓ ker d') ⧸ (C₀'.map d').comap (C' ⊓ ker d').subtype) :=
    Submodule.mkQ _ ∘ₗ (ρ ∘ₗ S.subtype).codRestrict _ fun v => (hS v v.2).2
  have hΨ : Function.Surjective Ψ := by
    intro q
    induction q using Submodule.Quotient.induction_on with | _ z => ?_
    obtain ⟨v, hv, y, hy, he⟩ := h.exists_representative z.2.1 z.2.2
    refine ⟨⟨v, hv⟩, (Submodule.Quotient.eq _).2 ⟨-y, C₀.neg_mem hy, ?_⟩⟩
    show d (-y) = v - z.1
    rw [map_neg, ← he, neg_sub]
  have hΦ : Function.Surjective Φ := by
    intro q
    induction q using Submodule.Quotient.induction_on with | _ z => ?_
    obtain ⟨w, hw, y, hy, he⟩ := h'.exists_representative z.2.1 z.2.2
    obtain ⟨v, hv, rfl⟩ : w ∈ X₁.map ρ := hmap ▸ hw.1
    have hπv : π v = v := hinj (h.proj_stable v hv) hv
      (by rw [← hρπ v hv, h'.proj_of_mem _ hw.2.1])
    have hdv : d v = 0 := hinj (h.map_le.1 (Submodule.mem_map_of_mem hv)) X₁.zero_mem
      (by rw [hρd v hv, map_zero]; exact hw.2.2)
    refine ⟨⟨v, hv, hπv ▸ h.proj_mem v, hdv⟩,
      (Submodule.Quotient.eq _).2 ⟨-y, C₀'.neg_mem hy, ?_⟩⟩
    show d' (-y) = ρ v - z.1
    rw [map_neg, ← he, neg_sub]
  have hker : LinearMap.ker Ψ = LinearMap.ker Φ := by
    ext v
    have e1 : Ψ v = 0 ↔ ∃ y ∈ C₀, d y = v.1 := Submodule.Quotient.mk_eq_zero _
    have e2 : Φ v = 0 ↔ ∃ y ∈ C₀', d' y = ρ v.1 := Submodule.Quotient.mk_eq_zero _
    rw [mem_ker, mem_ker, e1, e2, h.boundary_iff ⟨v.2.1, v.2.2.1⟩,
      h'.boundary_iff ⟨(hS v v.2).1, (hS v v.2).2.1⟩]
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨ρ y, hmap ▸ Submodule.mem_map_of_mem hy, by rw [← hρd y hy, he]⟩
    · rintro ⟨w, hw, he⟩
      obtain ⟨y, hy, rfl⟩ : w ∈ X₁.map ρ := hmap ▸ hw
      exact ⟨y, hy, hinj (h.map_le.1 (Submodule.mem_map_of_mem hy)) v.2.1 (by rw [hρd y hy, he])⟩
  refine ⟨(quotKerEquivOfSurjective Ψ hΨ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    quotKerEquivOfSurjective Φ hΦ, fun z hz => ?_⟩
  have hzS : z.1 ∈ S := ⟨hz, z.2⟩
  refine ⟨⟨ρ z.1, (hS _ hzS).2⟩, rfl, ?_⟩
  have : (quotKerEquivOfSurjective Ψ hΨ).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.1, hzS⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [LinearEquiv.trans_apply, this]
  rfl

end Canon.LinkHomology
