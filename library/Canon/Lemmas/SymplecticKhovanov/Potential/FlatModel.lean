/-
Moser's maps carry the symplectic geometry of a potential to the flat one.
-/
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Flat
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Model

/-!
# Flat models

Moser's theorem gives diffeomorphisms of the members of a family that carry the flat form to that of
a potential.  Through such a diffeomorphism the symplectic geometry of a member with the form of the
potential corresponds to the flat one.

## Main definition and results

* `KahlerPotential.IsFlatModel Φ Y g g'`: the diffeomorphism `g` with its inverse `g'`.
* `KahlerPotential.IsFlatModel.isHamiltonianFlow`, `isHamiltonianFlow_flat`: isotopies.
* `KahlerPotential.IsFlatModel.isExactSymplectomorphism_iff`,
  `KahlerPotential.IsFlatModel.areHamiltonianIsotopicMaps_iff`,
  `KahlerPotential.IsFlatModel.areHamiltonianIsotopic_iff`,
  `KahlerPotential.IsFlatModel.isCompactExactLagrangian_iff`: **the notions correspond.**
* `SeidelSmith.IsMoserFamily.isFlatModel`: **Moser's maps are flat models.**
-/

open EmbeddedKahler Set SeidelSmith SeidelSmith.Transport
open scoped ContDiff

namespace KahlerPotential

/-- The diffeomorphism `g`, with the inverse `g'`, of the vector space maps the subset `Y` onto
itself and carries the flat form on `Y` to that of the potential `Φ`, with its primitive up to a
differential. -/
abbrev IsFlatModel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Φ : E → ℝ)
    (Y : Set E) (g g' : E → E) : Prop :=
  IsModel Φ (fun y => ‖y‖ ^ 2 / 4) Y g g'

namespace IsFlatModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ} {Y L L' : Set E}
  {f f' g g' : E → E} {H : ℝ → E → ℝ} {Θ : ℝ → E → E} (h : IsFlatModel Φ Y g g')
include h

/-- Hamiltonian isotopies for the potential become flat ones. -/
theorem isHamiltonianFlow_flat (hΘ : KahlerPotential.IsHamiltonianFlow Φ Y H Θ) :
    EmbeddedKahler.IsHamiltonianFlow Y (fun s y => H s (g y)) fun s y => g' (Θ s (g y)) :=
  KahlerPotential.isHamiltonianFlow_flat.1
    (IsModel.isHamiltonianFlow h isKahlerPotential_flat.contDiff hΘ)

variable (hΦ : ContDiff ℝ ∞ Φ)
include hΦ

/-- Flat Hamiltonian isotopies become isotopies for the potential. -/
theorem isHamiltonianFlow (hΘ : EmbeddedKahler.IsHamiltonianFlow Y H Θ) :
    KahlerPotential.IsHamiltonianFlow Φ Y (fun s y => H s (g' y)) fun s y => g (Θ s (g' y)) :=
  IsModel.isHamiltonianFlow (IsModel.symm h) hΦ (KahlerPotential.isHamiltonianFlow_flat.2 hΘ)

/-- **Exact symplectomorphisms** for the potential are the conjugates of flat ones. -/
theorem isExactSymplectomorphism_iff : KahlerPotential.IsExactSymplectomorphism Φ Y f ↔
    EmbeddedKahler.IsExactSymplectomorphism Y fun y => g' (f (g y)) :=
  (IsModel.isExactSymplectomorphism_iff h hΦ isKahlerPotential_flat.contDiff).trans
    isExactSymplectomorphism_flat

/-- **Isotopic maps** for the potential are the conjugates of maps that differ by a flat isotopy. -/
theorem areHamiltonianIsotopicMaps_iff : KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f f' ↔
    EmbeddedKahler.IsExactSymplectomorphism Y (fun y => g' (f (g y))) ∧
      ∃ (H : ℝ → E → ℝ) (Θ : ℝ → E → E), EmbeddedKahler.IsExactHamiltonianIsotopy Y H Θ ∧
        ∀ y ∈ Y, Θ 1 (g' (f (g y))) = g' (f' (g y)) :=
  (IsModel.areHamiltonianIsotopicMaps_iff h hΦ isKahlerPotential_flat.contDiff).trans
    areHamiltonianIsotopicMaps_flat

/-- **Isotopic subsets** for the potential are the images of flat ones. -/
theorem areHamiltonianIsotopic_iff : KahlerPotential.AreHamiltonianIsotopic Φ Y L L' ↔
    EmbeddedKahler.AreHamiltonianIsotopic Y (g' '' L) (g' '' L') :=
  (IsModel.areHamiltonianIsotopic_iff h hΦ isKahlerPotential_flat.contDiff).trans
    areHamiltonianIsotopic_flat

/-- **Compact exact Lagrangians** for the potential are the images of flat ones. -/
theorem isCompactExactLagrangian_iff : KahlerPotential.IsCompactExactLagrangian Φ Y L ↔
    EmbeddedKahler.IsCompactExactLagrangian Y (g' '' L) :=
  (IsModel.isCompactExactLagrangian_iff h hΦ isKahlerPotential_flat.contDiff).trans
    isCompactExactLagrangian_flat

end IsFlatModel

end KahlerPotential

/-- **Moser's maps are flat models** of the members of a family. -/
theorem SeidelSmith.IsMoserFamily.isFlatModel {E : Type} {B W P : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [NormedAddCommGroup P]
    [NormedSpace ℝ P] {G : B × E → W} {O : Set B} {b : P → B} {S : Set P} {Φ : P → E → ℝ}
    {g g' : P → E → E} (hg : IsMoserFamily G b S 1 Φ g g') (hG : IsTameFamily G O) {p : P}
    (hp : p ∈ S) (hb : b p ∈ O) :
    KahlerPotential.IsFlatModel (Φ p) (level G (b p)) (g p) (g' p) := by
  obtain ⟨κ, hκ, he⟩ := hg.exact
  refine ⟨hg.contDiff.comp (contDiff_prodMk_right p),
    hg.contDiff_inverse.comp (contDiff_prodMk_right p), hg.left_inverse p, hg.right_inverse p,
    hg.mapsTo p hp, hg.mapsTo_inverse p hp, κ p, hκ.comp (contDiff_prodMk_right p),
    fun y hy v hv => ?_⟩
  rw [KahlerPotential.liouvilleForm_flat]
  exact (he p hp y hy v ((hG.mem_tangent_iff hb hy v).1 hv)).trans (by rw [one_mul])
