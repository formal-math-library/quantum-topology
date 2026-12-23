/-
Algebra of the actions of mapping classes on the operator space of a coloured surface.
-/
import Canon.Lemmas.QuantumRep.Induced

/-!
# Induced automorphisms of the operator space: identity, products, inverses

A linear automorphism `T` of the operator space of a coloured marked surface is *induced by* a
mapping class `φ` when, for every representative `f` of `φ`, it sends the class of every framed
link to the class of its image under `f × id`.  By
`QuantumRep.existsUnique_linearEquiv_operatorSpace` a mapping class all of whose representatives
preserve the colours of the marked points induces exactly one automorphism.  This file shows
that induced automorphisms multiply as mapping classes do: the trivial class induces the
identity, a product induces the composite and an inverse induces the inverse.

## Main definitions

* `QuantumRep.PreservesColours d φ`: every representative of `φ` preserves the colours `d` of
  the marked points.
* `QuantumRep.IsInducedBy φ T`: the automorphism `T` of the operator space is induced by `φ`.

## Main results

* `QuantumRep.IsInducedBy.eq`: a mapping class induces at most one automorphism.
* `QuantumRep.exists_isInducedBy`: a mapping class preserving the colours induces one.
* `QuantumRep.isInducedBy_one`, `QuantumRep.IsInducedBy.mul`, `QuantumRep.IsInducedBy.inv`.
* `QuantumRep.PreservesColours.mul`, `QuantumRep.PreservesColours.inv`,
  `QuantumRep.preservesColours_of_forall_eq`, `QuantumRep.preservesColours_empty`.
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S}

/-! ### Mapping classes that preserve the colours -/

/-- Every representative of the mapping class `φ` preserves the colours `d` of the marked
points. -/
def PreservesColours (d : S → ℕ) (φ : Surface.Mod o P) : Prop :=
  ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
    ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p

omit [FiniteDimensional ℝ E] in
/-- A member of `Surface.diffeoGroup o P` maps marked points to marked points. -/
theorem apply_mem_of_mem_diffeoGroup (f : Surface.diffeoGroup o P) {p : S} (hp : p ∈ P) :
    (f : S ≃ₜ S) p ∈ P := by
  have hP : (f : S ≃ₜ S) '' P = P := f.2.2
  exact hP.subset (mem_image_of_mem _ hp)

omit [FiniteDimensional ℝ E] in
/-- When all marked points have the same colour, every mapping class preserves the colours. -/
theorem preservesColours_of_forall_eq {d : S → ℕ} (h : ∀ p ∈ P, ∀ q ∈ P, d p = d q)
    (φ : Surface.Mod o P) : PreservesColours d φ :=
  fun f _ p hp => h _ (apply_mem_of_mem_diffeoGroup f hp) p hp

omit [FiniteDimensional ℝ E] in
/-- Without marked points, every mapping class preserves the colours. -/
theorem preservesColours_empty (d : S → ℕ) (φ : Surface.Mod o (∅ : Set S)) :
    PreservesColours d φ :=
  preservesColours_of_forall_eq (fun _ hp => absurd hp (notMem_empty _)) φ

omit [FiniteDimensional ℝ E] in
/-- The product of two mapping classes that preserve the colours preserves the colours. -/
theorem PreservesColours.mul {d : S → ℕ} {φ ψ : Surface.Mod o P} (hφ : PreservesColours d φ)
    (hψ : PreservesColours d ψ) : PreservesColours d (φ * ψ) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ψ
  intro k hk p hp
  have h1 : (QuotientGroup.mk (k * g⁻¹) : Surface.Mod o P) = φ := by
    rw [QuotientGroup.mk_mul, hk, QuotientGroup.mk_inv, mul_inv_cancel_right]
  have h2 := hφ (k * g⁻¹) h1 _ (apply_mem_of_mem_diffeoGroup g hp)
  have h3 : ((k * g⁻¹ : Surface.diffeoGroup o P) : S ≃ₜ S) ((g : S ≃ₜ S) p) = (k : S ≃ₜ S) p :=
    congrArg (k : S ≃ₜ S) ((g : S ≃ₜ S).symm_apply_apply p)
  rw [h3] at h2
  exact h2.trans (hψ g rfl p hp)

omit [FiniteDimensional ℝ E] in
/-- The inverse of a mapping class that preserves the colours preserves the colours. -/
theorem PreservesColours.inv {d : S → ℕ} {φ : Surface.Mod o P} (hφ : PreservesColours d φ) :
    PreservesColours d φ⁻¹ := by
  intro k hk p hp
  have h1 : (QuotientGroup.mk k⁻¹ : Surface.Mod o P) = φ := by
    rw [QuotientGroup.mk_inv, hk, inv_inv]
  have h2 := hφ k⁻¹ h1 _ (apply_mem_of_mem_diffeoGroup k hp)
  have h3 : ((k⁻¹ : Surface.diffeoGroup o P) : S ≃ₜ S) ((k : S ≃ₜ S) p) = p :=
    (k : S ≃ₜ S).symm_apply_apply p
  rw [h3] at h2
  exact h2.symm

/-! ### Induced automorphisms -/

variable {A : ℂˣ} {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}

/-- The linear automorphism `T` of the operator space is induced by the mapping class `φ`: for
every representative `f` of `φ`, it sends the class of every framed link to the class of its
image under `f × id`. -/
def IsInducedBy (φ : Surface.Mod o P)
    (T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d) : Prop :=
  ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
    ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
      T (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L'

/-- A mapping class induces at most one automorphism of the operator space. -/
theorem IsInducedBy.eq [T2Space S] {φ : Surface.Mod o P}
    {T T' : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d} (hT : IsInducedBy φ T)
    (hT' : IsInducedBy φ T') : T = T' := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine linearEquiv_operatorSpace_ext fun L => ?_
  obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
  rw [hT f rfl L L' hL', hT' f rfl L L' hL']

/-- A mapping class all of whose representatives preserve the colours of the marked points
induces an automorphism of the operator space. -/
theorem exists_isInducedBy [T2Space S] {φ : Surface.Mod o P} (hφ : PreservesColours d φ) :
    ∃ T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d, IsInducedBy φ T :=
  (existsUnique_linearEquiv_operatorSpace o P A c d φ hφ).exists

/-- If the trivial mapping class induces an automorphism, this is the identity. -/
theorem IsInducedBy.eq_one [T2Space S] {T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d}
    (hT : IsInducedBy (1 : Surface.Mod o P) T) : T = 1 := by
  refine linearEquiv_operatorSpace_ext fun L => ?_
  refine hT 1 rfl L L ?_
  change shadow L = Prod.map id id '' shadow L
  rw [Prod.map_id, image_id]

/-- When every diffeomorphism isotopic to the identity preserves the colours, the trivial
mapping class induces the identity of the operator space: a framed link and its image under
`f × id`, for `f` isotopic to the identity, have the same class. -/
theorem isInducedBy_one [T2Space S] (h : PreservesColours d (1 : Surface.Mod o P)) :
    IsInducedBy (1 : Surface.Mod o P)
      (1 : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d) := by
  obtain ⟨T, hT⟩ := exists_isInducedBy (A := A) (c := c) h
  rw [← hT.eq_one]
  exact hT

/-- The product of two mapping classes induces the composite of the automorphisms that they
induce. -/
theorem IsInducedBy.mul [T2Space S] {φ ψ : Surface.Mod o P}
    {T T' : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d} (hT : IsInducedBy φ T)
    (hT' : IsInducedBy ψ T') : IsInducedBy (φ * ψ) (T * T') := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ψ
  intro k hk L L'' hL''
  have h1 : (QuotientGroup.mk (k * g⁻¹) : Surface.Mod o P) = φ := by
    rw [QuotientGroup.mk_mul, hk, QuotientGroup.mk_inv, mul_inv_cancel_right]
  obtain ⟨L₁, hL₁⟩ := exists_shadow_eq_image g.2 L
  change T (T' (OperatorSpace.mk o P A c d L)) = _
  rw [hT' g rfl L L₁ hL₁]
  refine hT (k * g⁻¹) h1 L₁ L'' ?_
  rw [hL'', hL₁, ← image_comp]
  refine image_congr fun q _ => ?_
  exact Prod.ext (congrArg (k : S ≃ₜ S) ((g : S ≃ₜ S).symm_apply_apply q.1).symm) rfl

/-- The inverse of a mapping class induces the inverse of the automorphism that it induces. -/
theorem IsInducedBy.inv {φ : Surface.Mod o P}
    {T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d} (hT : IsInducedBy φ T) :
    IsInducedBy φ⁻¹ T⁻¹ := by
  intro k hk L L' hL'
  have h1 : (QuotientGroup.mk k⁻¹ : Surface.Mod o P) = φ := by
    rw [QuotientGroup.mk_inv, hk, inv_inv]
  have h2 : T (OperatorSpace.mk o P A c d L') = OperatorSpace.mk o P A c d L := by
    refine hT k⁻¹ h1 L' L ?_
    rw [hL', ← image_comp]
    refine ((image_congr fun q _ => ?_).trans (image_id _)).symm
    exact Prod.ext ((k : S ≃ₜ S).symm_apply_apply q.1) rfl
  rw [← h2]
  exact T.symm_apply_apply _

end QuantumRep
