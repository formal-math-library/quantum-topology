import Canon.Lemmas.LanglandsStatement.Satake.AmbientCharts
import Canon.Lemmas.LanglandsStatement.Satake.BoundedPoints
import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedGrassmannian

/-!
# A part of the affine Grassmannian that is not the whole ambient variety

For the trivial group with its representation of dimension one the affine Grassmannian is a
point, while the ambient variety of level one has a component for each dimension of a subspace of
a plane. So the part of level one is a single closed point and not the whole ambient variety.

## Main results

* `SatakeTheory.grassmannianPart_subset_singleton`: a group with one loop has a one-point part.
* `SatakeTheory.exists_grassmannianPart_ne_univ`.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- When the group has a single loop its part of each level lies in one point. -/
theorem grassmannianPart_subset_singleton [IsAlgClosed k] [Subsingleton (LoopGroup k H k)] (n : ℕ) :
    grassmannianPart ρ n ⊆ {ρ.loopClosedPoint n 1} := by
  refine closure_minimal (fun x hx => ?_) (ρ.isClosed_loopClosedPoint 1)
  obtain ⟨g, -, rfl⟩ := hx
  exact congrArg (ρ.loopClosedPoint n) (Subsingleton.elim g 1)

/-- A representation of positive dimension gives the ambient variety of a positive level at least
two points. -/
theorem nontrivial_latticeAmbient {n : ℕ} (hn : 0 < n) {j : Fin ρ.count} (hj : 0 < ρ.size j) :
    Nontrivial (ρ.latticeAmbient n k).left := by
  let d₀ : ρ.AmbientDim n := fun _ => 0
  let d₁ : ρ.AmbientDim n := fun _ => Fin.last _
  let J₀ : ∀ i, Fin (d₀ i) → ρ.Slots i n := fun _ a => a.elim0
  let J₁ : ∀ i, Fin (d₁ i) → ρ.Slots i n := fun i => (Fintype.equivFin (ρ.Slots i n)).symm
  have hJ₀ : ∀ i, Function.Injective (J₀ i) := fun _ a => a.elim0
  have hJ₁ : ∀ i, Function.Injective (J₁ i) := fun i => Equiv.injective _
  let x := ρ.standardChart n k hJ₀ (MvPolynomial.pointToPoint (k := k) (K := k) 0)
  let y := ρ.standardChart n k hJ₁ (MvPolynomial.pointToPoint (k := k) (K := k) 0)
  refine ⟨x, y, fun h => ?_⟩
  have hx := (ρ.mem_range_standardChart n k hJ₀ x).1 ⟨_, rfl⟩ j
  have hy := (ρ.mem_range_standardChart n k hJ₁ x).1 ⟨_, h.symm⟩ j
  obtain ⟨d, z, hz⟩ := exists_latticeFactorι k (ρ.Slots j n) (ρ.ambientFactor n k j x)
  rw [← hz] at hx hy
  have e₀ := eq_of_latticeFactorι_mem_range k (hJ₀ j) hx
  have e₁ := eq_of_latticeFactorι_mem_range k (hJ₁ j) hy
  have e : (0 : ℕ) = Fintype.card (ρ.Slots j n) := congrArg Fin.val (e₀.symm.trans e₁)
  have : Nonempty (ρ.Slots j n) := ⟨⟨(⟨0, hj⟩, ⟨0, by omega⟩)⟩⟩
  exact Fintype.card_ne_zero e.symm

variable (k) in
/-- **Some part of the affine Grassmannian is not the whole ambient variety.** -/
theorem exists_grassmannianPart_ne_univ [IsAlgClosed k] :
    ∃ (ρ : MatrixRealisation k k) (n : ℕ), grassmannianPart ρ n ≠ Set.univ := by
  let ρ : MatrixRealisation k k :=
    ⟨1, fun _ => 1, fun _ _ _ => 1,
      fun _ => ⟨fun _ _ => by simp,
        fun i j => by simp [Subsingleton.elim i j]⟩,
      Subsingleton.elim _ _⟩
  have : Subsingleton (LoopGroup k k k) :=
    ⟨fun g g' => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩
  have := nontrivial_latticeAmbient ρ (n := 1) one_pos (j := (0 : Fin 1)) one_pos
  refine ⟨ρ, 1, fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (ρ.loopClosedPoint 1 1)
  exact hx (Set.mem_singleton_iff.1
    (grassmannianPart_subset_singleton ρ 1 (h.symm ▸ Set.mem_univ x)))

end SatakeTheory

end
