/-
Two functors with the properties of the Teichmüller TQFT agree on admissible triangulations.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Uniqueness
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Link
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Operations
import Canon.StatementNotions.TeichmullerFunctor

/-!
# Uniqueness of the functor of the Teichmüller TQFT

The value on one tetrahedron determines those on tetrahedra without gluings, by induction on their
number, since products of functions of the coordinates are dense.  Every triangulation is glued
from its tetrahedra.

## Main results

* `StatementNotions.IsTeichmullerFunctor.unique`
-/

noncomputable section

open Filter MeasureTheory QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation Topology
open scoped Real SchwartzMap

namespace StatementNotions

variable {b : ℂ} {Q : ℝ}
  {G G' : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}
  (hG : IsTeichmullerFunctor b G) (hG' : IsTeichmullerFunctor b G')
include hG hG'

/-- A functor is determined on a disjoint union by its values on the summands. -/
theorem IsTeichmullerFunctor.disjointUnion_eq {X Y : OrderedTriangulation}
    (hX : IsAdmissibleTriangulation X) (hY : IsAdmissibleTriangulation Y) {α : X.Shape}
    {β : Y.Shape} {ℓ ℓ' : ℝ} (hα : G X α ℓ = G' X α ℓ) (hβ : G Y β ℓ' = G' Y β ℓ') :
    G (X.disjointUnion Y) (α.disjointUnion β) (ℓ + ℓ') =
      G' (X.disjointUnion Y) (α.disjointUnion β) (ℓ + ℓ') := by
  refine sub_eq_zero.1 (SchwartzMap.eq_zero_of_forall_prod _ fun g hg hgc χ hχ => ?_)
  obtain ⟨φ, ψ, hφψ⟩ := exists_prodTest X Y g hg hgc
  have hp : ∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
      ψ (fun s => z (boundaryFaceSum X Y (.inr s))) := fun z => by rw [hχ, hφψ]
  rw [sub_apply, hG.apply_disjointUnion X Y α β ℓ ℓ' hX hY φ ψ χ hp,
    hG'.apply_disjointUnion X Y α β ℓ ℓ' hX hY φ ψ χ hp, hα, hβ, sub_self]

/-- A functor is determined on tetrahedra without gluings. -/
theorem IsTeichmullerFunctor.eq_of_forall_boundary (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (n : ℕ) :
    ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), (∀ s, X.partner s = s) →
      Fintype.card X.Tet = n → G X α ℓ = G' X α ℓ := by
  refine forall_of_forall_boundary (fun X α ℓ hn => ?_) (fun X α ℓ hc hX => ?_)
    (fun X Y α β ℓ e B hX hY h hv => ?_) (fun X Y α β ℓ ℓ' hX hY => hG.disjointUnion_eq hG'
      (isAdmissibleTriangulation_iff_isAdmissible.2 hX)
      (isAdmissibleTriangulation_iff_isAdmissible.2 hY)) n
  · -- the empty triangulation next to one tetrahedron
    have hX : ∀ s, X.partner s = s := fun s => isEmptyElim s.1
    let T := unglued Unit fun _ => 1
    let τ : T.Shape := ⟨fun _ _ => π / 3, fun _ _ => by positivity,
      fun _ => by rw [Fin.sum_univ_three]; ring⟩
    have hT : ∀ s, T.partner s = s := fun _ => rfl
    have hTR := partner_disjointUnion_of_forall_boundary hX hT
    have h1 : Fintype.card (X.disjointUnion T).Tet = 1 := by
      show Fintype.card (X.Tet ⊕ Unit) = 1
      simp
    obtain ⟨ψ, hψ⟩ := τ.exists_partitionFunction_ne_zero hT hQ hb
    ext φ
    obtain ⟨χ, hχ⟩ := exists_unionTest X T φ ψ
    have h := (hG.apply_tetrahedron _ (α.disjointUnion τ) (ℓ + 0) h1 hTR χ).trans
      (hG'.apply_tetrahedron _ (α.disjointUnion τ) (ℓ + 0) h1 hTR χ).symm
    have hadm := isAdmissibleTriangulation_of_forall_boundary hX
    have hadmT := isAdmissibleTriangulation_of_forall_boundary hT
    rw [hG.apply_disjointUnion X T α τ ℓ 0 hadm hadmT φ ψ χ hχ,
      hG'.apply_disjointUnion X T α τ ℓ 0 hadm hadmT φ ψ χ hχ,
      hG.apply_tetrahedron T τ 0 rfl hT, hG'.apply_tetrahedron T τ 0 rfl hT] at h
    exact mul_right_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) hψ) h
  · ext φ
    rw [hG.apply_tetrahedron X α ℓ hc hX, hG'.apply_tetrahedron X α ℓ hc hX]
  · ext φ
    let ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearEquiv.funCongrLeft ℝ ℝ B).toContinuousLinearEquiv φ
    have hψ : ∀ y, ψ y = φ fun s => y (B s) := fun y => rfl
    rw [← isAdmissibleTriangulation_iff_isAdmissible] at hX hY
    rw [← hG.apply_of_isIsomorphism X Y α β ℓ e B hX hY h φ ψ hψ,
      ← hG'.apply_of_isIsomorphism X Y α β ℓ e B hX hY h φ ψ hψ, hv]

/-- **Uniqueness of the functor** on admissible triangulations. -/
theorem IsTeichmullerFunctor.unique (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {X : OrderedTriangulation} (hX : IsAdmissibleTriangulation X) (α : X.Shape) (ℓ : ℝ) :
    G X α ℓ = G' X α ℓ := by
  let X₀ := unglued X.Tet fun t => X.sign t
  let α₀ : X₀.Shape := ungluedShape α X.Tet id
  have h : α₀.IsGluing α (Equiv.refl X.Tet) := ⟨fun t => ⟨rfl, rfl⟩, fun s hs => absurd rfl hs⟩
  have hX₀ := isAdmissibleTriangulation_of_forall_boundary (X := X₀) fun _ => rfl
  ext φ
  choose ψ hψ using h.exists_gluingTest φ
  refine tendsto_nhds_unique (hG.tendsto_of_isGluing X₀ X α₀ α ℓ _ h hX₀ hX φ ψ hψ) ?_
  rw [hG.eq_of_forall_boundary hG' hQ hb _ X₀ α₀ ℓ (fun _ => rfl) rfl]
  exact hG'.tendsto_of_isGluing X₀ X α₀ α ℓ _ h hX₀ hX φ ψ hψ

end StatementNotions

end
