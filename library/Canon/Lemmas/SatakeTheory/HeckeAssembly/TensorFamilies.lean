import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TransportFamilies

/-!
# Tuples and tensor products of functors

In a symmetric monoidal infinity-category any finite family of functors into the underlying
infinity-category has a tuple and a pointwise tensor product.

## Main results

* `SatakeTheory.exists_isTupleOf`
* `SatakeTheory.exists_isPointwiseTensorOf`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {E K : SSet.{u}} (q : E ⟶ NFin.{u}) [hq : IsSymmetricMonoidal q] {n : ℕ}
  (a : Fin n → (K ⟶ (underlying q : SSet.{u})))

/-- Finitely many functors have a family of objects over the pointed set with one point for each,
with coCartesian projections to them. -/
theorem exists_tupleTransports : ∃ (x : K ⟶ (fibre q (NFin.pt n) : SSet.{u}))
    (r : Fin n → (K ⊗ Δ[1] ⟶ E)), ∀ i, IsTransport q (NFin.rho n i) x (a i) (r i) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨F, hF, hX, hY, G, -, h₂⟩ := hq.segal n
  have key : ∀ i, ∃ r, IsTransport q (NFin.rho n i) (Pi.lift a ≫ G) (a i) r := fun i => by
    obtain ⟨h, hh, h₀, h₁⟩ := hF i
    have e : AreNaturallyEquivalent ((Pi.lift a ≫ G) ≫ F i) (a i) := by
      have e' := (h₂.comp_left (Pi.lift a)).comp_right (Pi.π _ i)
      simpa using e'
    refine IsTransport.exists_of_target hq.isCoCartesianFibration.1
      (h := (Pi.lift a ≫ G) ▷ Δ[1] ≫ h) ⟨⟨?_, fun k => ?_⟩, ?_, ?_⟩ e
    · rw [Category.assoc, hh.1, whiskerRight_snd_assoc]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hh.2 _
    · rw [ι₀_comp_assoc, h₀]
    · simp only [ι₁_comp_assoc, h₁, Category.assoc]
  choose r hr using key
  exact ⟨_, r, hr⟩

/-- **Tuples of functors exist.** -/
theorem exists_isTupleOf : ∃ x r, IsTupleOf q a x r := by
  obtain ⟨x, r, h⟩ := exists_tupleTransports q a
  exact ⟨x ≫ (fibre q (NFin.pt n)).ι, r, by rw [Category.assoc, fibre_ι_comp, comp_const],
    fun i => (h i).2.1, fun i => (h i).2.2, fun i => (h i).1⟩

/-- **Pointwise tensor products of functors exist.** -/
theorem exists_isPointwiseTensorOf : ∃ x r b t, IsPointwiseTensorOf q a x r b t := by
  obtain ⟨x, r, h⟩ := exists_tupleTransports q a
  obtain ⟨b, t, ht⟩ := exists_isTransport hq.isCoCartesianFibration (NFin.fold n) x
  exact ⟨x ≫ (fibre q (NFin.pt n)).ι, r, b, t,
    ⟨by rw [Category.assoc, fibre_ι_comp, comp_const],
      fun i => (h i).2.1, fun i => (h i).2.2, fun i => (h i).1⟩,
    ⟨ht.2.1, ht.2.2, ht.1.1⟩, ht.1⟩

end SatakeTheory
