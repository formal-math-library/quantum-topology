/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/Diffeomorph.lean
  Copyright (c) 2020 Nicolò Cavalleri. Authors: Nicolò Cavalleri, Yury Kudryashov
-/
/-
Disjoint unions of manifolds: diffeomorphisms complementing Mathlib's `Diffeomorph.sumComm`,
`Diffeomorph.sumAssoc` and `Diffeomorph.sumEmpty`.
-/
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphisms of disjoint unions

Mathlib provides the commutativity, associativity and right unit diffeomorphisms of the disjoint
union `M ⊕ M'` of two manifolds modelled on the same space.  This file adds the left unit
`Diffeomorph.emptySum`, the distributivity of a product over a disjoint union,
`Diffeomorph.prodSumDistrib : P × (M ⊕ M') ≃ₘ (P × M) ⊕ (P × M')`, and the disjoint union
`Diffeomorph.sumCongrModel` of two diffeomorphisms whose sources and targets have different
model spaces.
-/

open scoped Manifold Topology ContDiff

noncomputable section

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E' H')
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (M' : Type*) [TopologicalSpace M'] [ChartedSpace H M']
  (P : Type*) [TopologicalSpace P] [ChartedSpace H' P]
  (n : WithTop ℕ∞)

/-- The canonical diffeomorphism `∅ ⊕ M → M`, the left unit law of the disjoint union. -/
def emptySum [IsEmpty M'] : Diffeomorph I I (M' ⊕ M) M n :=
  (sumComm I M' n M).trans (sumEmpty I M n)

@[simp]
theorem emptySum_apply_inr [IsEmpty M'] (x : M) : emptySum I M M' n (Sum.inr x) = x := rfl

@[simp]
theorem emptySum_symm_apply [IsEmpty M'] (x : M) : (emptySum I M M' n).symm x = Sum.inr x := rfl

/-- The inverse of the distributivity map, `(P × M) ⊕ (P × M') → P × (M ⊕ M')`, is smooth. -/
theorem contMDiff_prodSumDistrib_symm :
    ContMDiff (J.prod I) (J.prod I) n ((Equiv.prodSumDistrib P M M').symm) := by
  have h : ((Equiv.prodSumDistrib P M M').symm : (P × M) ⊕ (P × M') → P × (M ⊕ M')) =
      Sum.elim (Prod.map id Sum.inl) (Prod.map id Sum.inr) := by
    ext x <;> rcases x with ⟨p, m⟩ | ⟨p, m⟩ <;> rfl
  rw [h]
  exact ContMDiff.sumElim (contMDiff_id.prodMap ContMDiff.inl) (contMDiff_id.prodMap ContMDiff.inr)

/-- The distributivity map `P × (M ⊕ M') → (P × M) ⊕ (P × M')` is smooth. -/
theorem contMDiff_prodSumDistrib :
    ContMDiff (J.prod I) (J.prod I) n (Equiv.prodSumDistrib P M M') := by
  rintro ⟨p, m | m⟩
  · -- near `(p, inl m)` the map is `inl ∘ (id × retraction onto M)`
    let g : M ⊕ M' → M := Sum.elim id (fun _ ↦ m)
    have hg : ContMDiff I I n g := contMDiff_id.sumElim contMDiff_const
    have hF : ContMDiff (J.prod I) (J.prod I) n
        (fun x : P × (M ⊕ M') ↦ (Sum.inl (x.1, g x.2) : (P × M) ⊕ (P × M'))) :=
      ContMDiff.inl.comp (contMDiff_fst.prodMk (hg.comp contMDiff_snd))
    refine (hF (p, Sum.inl m)).congr_of_eventuallyEq ?_
    have hU : (Set.univ ×ˢ Set.range (Sum.inl : M → M ⊕ M')) ∈ 𝓝 (p, (Sum.inl m : M ⊕ M')) :=
      (isOpen_univ.prod isOpen_range_inl).mem_nhds ⟨Set.mem_univ _, m, rfl⟩
    filter_upwards [hU] with x hx
    obtain ⟨q, y⟩ := x
    obtain ⟨y', rfl⟩ := hx.2
    rfl
  · let g : M ⊕ M' → M' := Sum.elim (fun _ ↦ m) id
    have hg : ContMDiff I I n g := contMDiff_const.sumElim contMDiff_id
    have hF : ContMDiff (J.prod I) (J.prod I) n
        (fun x : P × (M ⊕ M') ↦ (Sum.inr (x.1, g x.2) : (P × M) ⊕ (P × M'))) :=
      ContMDiff.inr.comp (contMDiff_fst.prodMk (hg.comp contMDiff_snd))
    refine (hF (p, Sum.inr m)).congr_of_eventuallyEq ?_
    have hU : (Set.univ ×ˢ Set.range (Sum.inr : M' → M ⊕ M')) ∈ 𝓝 (p, (Sum.inr m : M ⊕ M')) :=
      (isOpen_univ.prod isOpen_range_inr).mem_nhds ⟨Set.mem_univ _, m, rfl⟩
    filter_upwards [hU] with x hx
    obtain ⟨q, y⟩ := x
    obtain ⟨y', rfl⟩ := hx.2
    rfl

/-- The canonical diffeomorphism `P × (M ⊕ M') → (P × M) ⊕ (P × M')`: a product distributes
over a disjoint union. -/
def prodSumDistrib :
    Diffeomorph (J.prod I) (J.prod I) (P × (M ⊕ M')) ((P × M) ⊕ (P × M')) n where
  toEquiv := Equiv.prodSumDistrib P M M'
  contMDiff_toFun := contMDiff_prodSumDistrib I J M M' P n
  contMDiff_invFun := contMDiff_prodSumDistrib_symm I J M M' P n

@[simp]
theorem prodSumDistrib_apply_inl (p : P) (m : M) :
    prodSumDistrib I J M M' P n (p, Sum.inl m) = Sum.inl (p, m) := rfl

@[simp]
theorem prodSumDistrib_apply_inr (p : P) (m : M') :
    prodSumDistrib I J M M' P n (p, Sum.inr m) = Sum.inr (p, m) := rfl

@[simp]
theorem prodSumDistrib_symm_apply_inl (p : P) (m : M) :
    (prodSumDistrib I J M M' P n).symm (Sum.inl (p, m)) = (p, Sum.inl m) := rfl

@[simp]
theorem prodSumDistrib_symm_apply_inr (p : P) (m : M') :
    (prodSumDistrib I J M M' P n).symm (Sum.inr (p, m)) = (p, Sum.inr m) := rfl

end Diffeomorph

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  {n : WithTop ℕ∞}

/-- The disjoint union of two diffeomorphisms between manifolds whose sources and targets are
modelled on possibly different spaces.  Mathlib's `Diffeomorph.sumCongr` asks for one model space
on both sides. -/
def sumCongrModel (φ : Diffeomorph I J M N n) (ψ : Diffeomorph I J M' N' n) :
    Diffeomorph I J (M ⊕ M') (N ⊕ N') n where
  toEquiv := Equiv.sumCongr φ.toEquiv ψ.toEquiv
  contMDiff_toFun := ContMDiff.sumMap φ.contMDiff_toFun ψ.contMDiff_toFun
  contMDiff_invFun := ContMDiff.sumMap φ.contMDiff_invFun ψ.contMDiff_invFun

@[simp]
theorem sumCongrModel_apply_inl (φ : Diffeomorph I J M N n) (ψ : Diffeomorph I J M' N' n)
    (x : M) : sumCongrModel φ ψ (Sum.inl x) = Sum.inl (φ x) := rfl

@[simp]
theorem sumCongrModel_apply_inr (φ : Diffeomorph I J M N n) (ψ : Diffeomorph I J M' N' n)
    (x : M') : sumCongrModel φ ψ (Sum.inr x) = Sum.inr (ψ x) := rfl

end Diffeomorph
