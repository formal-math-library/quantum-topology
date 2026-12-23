/-
Twisted cochains on two pieces with a collapsible overlap.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.GaugePull

/-!
# Splitting along a collared interface

Let `X` be covered by closed pieces `A` and `B` and let a deformation fixed on `A` push a
neighbourhood `U` of `A` onto `A` keeping `B` in itself, as a collar of the common part does.  Then
a cocycle of `A` that vanishes on the common part extends by zero over `B`, and when the coboundary
of a cocycle of the common part, so extended, is exact, the cocycle is the sum of one that extends
over `A` and one that extends over `B`.

## Main definitions

* `TopologicalFour.InfiniteRank.Collapse A B`: the deformation.

## Main results

* `TopologicalFour.InfiniteRank.Collapse.exists_extension`: extension by zero.
* `TopologicalFour.InfiniteRank.Collapse.exists_split`: the splitting.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing
open TopManifold TopManifold.IsEquivariantL2Signature SingularSimplex SingularSubdivision

noncomputable section

namespace TopologicalFour.InfiniteRank

variable {X : Type} [TopologicalSpace X]

/-- A deformation of `X`, fixed on `A`, that pushes a neighbourhood of `A` onto `A` and keeps `B`
in itself, the interiors of the neighbourhood and of `B` covering `X`. -/
structure Collapse (A B : Set X) where
  /-- The neighbourhood of `A`. -/
  U : Set X
  /-- It contains `A`. -/
  subset : A ⊆ U
  /-- Its interior and that of `B` cover. -/
  cover : interior U ∪ interior B = Set.univ
  /-- The deformation. -/
  H : C(ℝ × X, X)
  /-- It starts at the identity. -/
  zero : ∀ x, H (0, x) = x
  /-- It is fixed on `A`. -/
  fixed : ∀ x ∈ A, ∀ t, H (t, x) = x
  /-- Its end pushes the neighbourhood onto `A`. -/
  mapsU : ∀ x ∈ U, H (1, x) ∈ A
  /-- Its end keeps `B` in itself. -/
  mapsB : ∀ x ∈ B, H (1, x) ∈ B

namespace Collapse

variable {A B : Set X} (c : Collapse A B)

/-- The cover by the neighbourhood and `B`. -/
theorem iUnion_interior : ⋃ V ∈ ({c.U, B} : Set (Set X)), interior V = Set.univ := by
  simpa using c.cover

variable {Γ : Type} [Group Γ] {a : singularCochain X Γ 1} {n : ℕ}

/-- A simplex in `A` is small. -/
theorem isSmall_of_forall_mem {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (hσ : ∀ s, toMap σ s ∈ A) : IsSmall {c.U, B} (toMap σ) :=
  ⟨c.U, Set.mem_insert _ _, Set.range_subset_iff.2 fun s => c.subset (hσ s)⟩

/-- A simplex in `B` is small. -/
theorem isSmall_of_forall_mem_right {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (hσ : ∀ s, toMap σ s ∈ B) : IsSmall {c.U, B} (toMap σ) :=
  ⟨B, Set.mem_insert_of_mem _ rfl, Set.range_subset_iff.2 hσ⟩

include c in
/-- **Extension by zero.** A cochain that is a cocycle on the simplices of `A` and vanishes on
those of `A ∩ B` agrees on those of `A` with a cocycle that vanishes on those of `B`. -/
theorem exists_extension (ha : IsGroupCocycle a)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n)
    (hφ : equivariantCoboundary a φ ∈ vanishingCochains A (n + 1))
    (h0 : φ ∈ vanishingCochains (A ∩ B) n) :
    ∃ ψ : singularCochain X (MonoidAlgebra ℂ Γ) n, equivariantCoboundary a ψ = 0 ∧
      ψ - φ ∈ vanishingCochains A n ∧ ψ ∈ vanishingCochains B n := by
  classical
  let Φ : singularCochain X (MonoidAlgebra ℂ Γ) n := fun σ =>
    if ∀ s, toMap σ s ∈ B then 0 else gaugePull a c.H φ σ
  have hρA : ∀ {m : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌}, (∀ s, toMap σ s ∈ c.U) →
      ∀ s, toMap ((TopCat.toSSet.map (TopCat.ofHom (deformationEnd c.H))).app (op ⦋m⦌) σ) s ∈ A :=
    fun hσ s => c.mapsU _ (hσ s)
  have hΦU : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌, (∀ s, toMap σ s ∈ c.U) →
      Φ σ = gaugePull a c.H φ σ := fun σ hσ => by
    simp only [Φ]
    split_ifs with h
    · rw [gaugePull, pullCochain,
        mem_relativeCochains_iff_forall.1 h0 _ fun s => ⟨hρA hσ s, c.mapsB _ (h s)⟩, mul_zero]
    · rfl
  obtain ⟨ψ, hψ, hψΦ⟩ := exists_cocycle_eq_on_small c.iUnion_interior ha Φ fun σ hσ => by
    obtain ⟨V, hV, hσ⟩ := hσ
    rw [Set.range_subset_iff] at hσ
    rcases hV with rfl | hV
    · have h : equivariantCoboundary a Φ σ = equivariantCoboundary a (gaugePull a c.H φ) σ := by
        simp only [equivariantCoboundary]
        have := fun i : Fin (n + 2) => hΦU ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)
          (forall_toMap_map_mem _ hσ)
        simp only [this]
      rw [h, equivariantCoboundary_gaugePull ha c.zero, gaugePull, pullCochain,
        mem_relativeCochains_iff_forall.1 hφ _ (hρA hσ), mul_zero]
    · obtain rfl : V = B := hV
      have := fun i : Fin (n + 2) => show Φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = 0 from
        if_pos (forall_toMap_map_mem _ hσ)
      simp [equivariantCoboundary, this]
  refine ⟨ψ, hψ, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
    mem_relativeCochains_iff_forall.2 fun σ hσ => ?_⟩
  · rw [Pi.sub_apply, hψΦ σ (c.isSmall_of_forall_mem hσ), hΦU σ fun s => c.subset (hσ s),
      gaugePull_of_fixed ha c.fixed φ hσ, sub_self]
  · rw [hψΦ σ (c.isSmall_of_forall_mem_right hσ)]
    exact if_pos hσ

include c in
/-- The coboundary of a cocycle of the common part, extended by zero over `B`. -/
theorem exists_coboundary_extension (ha : IsGroupCocycle a)
    (ε : singularCochain X (MonoidAlgebra ℂ Γ) n)
    (hε : equivariantCoboundary a ε ∈ vanishingCochains (A ∩ B) (n + 1)) :
    ∃ θ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1), equivariantCoboundary a θ = 0 ∧
      θ - equivariantCoboundary a ε ∈ vanishingCochains A (n + 1) ∧
      θ ∈ vanishingCochains B (n + 1) :=
  c.exists_extension ha _ (by
    rw [twistedCoboundary_twistedCoboundary ha]
    exact (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) A (n + 1 + 1)).zero_mem) hε

/-- **The splitting.** If the coboundary of `ε`, extended by zero over `B`, is the coboundary of
`F`, then `ε` is `ε - F`, a cocycle on `A`, plus `F`, a cocycle on `B`. -/
theorem exists_split {ε : singularCochain X (MonoidAlgebra ℂ Γ) n}
    {θ : singularCochain X (MonoidAlgebra ℂ Γ) (n + 1)}
    (hA : θ - equivariantCoboundary a ε ∈ vanishingCochains A (n + 1))
    (hB : θ ∈ vanishingCochains B (n + 1)) {F : singularCochain X (MonoidAlgebra ℂ Γ) n}
    (hF : equivariantCoboundary a F = θ) :
    ∃ u u' : singularCochain X (MonoidAlgebra ℂ Γ) n, u + u' = ε ∧
      equivariantCoboundary a u ∈ vanishingCochains A (n + 1) ∧
      equivariantCoboundary a u' ∈ vanishingCochains B (n + 1) := by
  refine ⟨ε - F, F, sub_add_cancel _ _, ?_, hF ▸ hB⟩
  rw [← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply, hF,
    ← neg_sub]
  exact (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) A (n + 1)).neg_mem hA

end Collapse

end TopologicalFour.InfiniteRank

end
