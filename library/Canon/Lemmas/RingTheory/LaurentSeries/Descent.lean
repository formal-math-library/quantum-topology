/-
Descent of Laurent series along finite flat covering families.
-/
import Canon.Lemmas.RingTheory.Flat.FiniteFamilyDescent
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Laurent series along a finite flat covering family

For finitely many flat algebras over `R` whose spectra cover that of `R`, a Laurent series over
`R`, or a unit of them, is the same as a compatible family of such over the members.

## Main results

* `LaurentSeries.eq_of_forall_mapCoeff_eq`: a series is determined by its images.
* `LaurentSeries.exists_mapCoeff_eq`: compatible series descend.
* `LaurentSeries.exists_units_mapCoeff_eq`: compatible units descend.
-/

noncomputable section

open TensorProduct

namespace LaurentSeries

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra R (S i)] [∀ i, Module.Flat R (S i)]
  (hsurj : ∀ p : PrimeSpectrum R, ∃ i q, PrimeSpectrum.comap (algebraMap R (S i)) q = p)

include hsurj

/-- A series is determined by its images in a finite flat covering family. -/
theorem eq_of_forall_mapCoeff_eq {f g : LaurentSeries R}
    (h : ∀ i, mapCoeffAlgHom (Algebra.ofId R (S i)) f = mapCoeffAlgHom (Algebra.ofId R (S i)) g) :
    f = g :=
  HahnSeries.ext <| funext fun n => Algebra.TensorProduct.eq_of_forall_algebraMap_eq hsurj
    fun i => congrArg (fun x : LaurentSeries (S i) => x.coeff n) (h i)

/-- Series over a finite flat covering family that agree on the overlaps descend. -/
theorem exists_mapCoeff_eq (f : ∀ i, LaurentSeries (S i))
    (hf : ∀ i j, mapCoeffAlgHom (Algebra.TensorProduct.includeLeft : S i →ₐ[R] S i ⊗[R] S j) (f i) =
      mapCoeffAlgHom (Algebra.TensorProduct.includeRight : S j →ₐ[R] S i ⊗[R] S j) (f j)) :
    ∃ g : LaurentSeries R, ∀ i, mapCoeffAlgHom (Algebra.ofId R (S i)) g = f i := by
  classical
  cases nonempty_fintype ι
  choose c hc using fun n : ℤ =>
    Algebra.TensorProduct.exists_algebraMap_eq_of_forall_tmul_eq hsurj (fun i => (f i).coeff n)
      fun i j => congrArg (fun x : LaurentSeries _ => x.coeff n) (hf i j)
  obtain ⟨N, hN⟩ := Finite.bddBelow_range fun i => (f i).order
  refine ⟨HahnSeries.ofSuppBddBelow c ⟨N, fun n hn => not_lt.1 fun h => hn ?_⟩,
    fun i => HahnSeries.ext (funext fun n => hc n i)⟩
  refine Algebra.TensorProduct.eq_of_forall_algebraMap_eq hsurj fun i => ?_
  rw [hc, map_zero]
  exact HahnSeries.coeff_eq_zero_of_lt_order (h.trans_le (hN ⟨i, rfl⟩))

/-- Units over a finite flat covering family that agree on the overlaps descend. -/
theorem exists_units_mapCoeff_eq (f : ∀ i, (LaurentSeries (S i))ˣ)
    (hf : ∀ i j, Units.map ((mapCoeffAlgHom
        (Algebra.TensorProduct.includeLeft : S i →ₐ[R] S i ⊗[R] S j) :
          LaurentSeries (S i) →* LaurentSeries (S i ⊗[R] S j))) (f i) =
      Units.map ((mapCoeffAlgHom
        (Algebra.TensorProduct.includeRight : S j →ₐ[R] S i ⊗[R] S j) :
          LaurentSeries (S j) →* LaurentSeries (S i ⊗[R] S j))) (f j)) :
    ∃ g : (LaurentSeries R)ˣ, ∀ i,
      Units.map (mapCoeffAlgHom (Algebra.ofId R (S i)) : _ →* _) g = f i := by
  obtain ⟨g, hg⟩ := exists_mapCoeff_eq hsurj (fun i => (f i : LaurentSeries (S i)))
    fun i j => congrArg Units.val (hf i j)
  obtain ⟨g', hg'⟩ := exists_mapCoeff_eq hsurj
    (fun i => ((f i)⁻¹ : (LaurentSeries (S i))ˣ).val) fun i j => by
      have h := congrArg (fun x : (LaurentSeries (S i ⊗[R] S j))ˣ => Units.val x⁻¹) (hf i j)
      simpa only [← map_inv, Units.coe_map, MonoidHom.coe_coe] using h
  have h1 : g * g' = 1 := eq_of_forall_mapCoeff_eq hsurj fun i => by
    rw [map_mul, map_one, hg, hg', Units.mul_inv]
  exact ⟨⟨g, g', h1, (mul_comm g' g).trans h1⟩, fun i => Units.ext (hg i)⟩

end LaurentSeries
