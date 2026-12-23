/-
Base change of the axioms of a universal R-matrix of the h-adic quantum group.
-/
import Canon.Lemmas.Hadic.SemilinearCoproduct
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChangeTensor
import Canon.Lemmas.QuantumGroup.UhCartanFactor

/-!
# Base change of the universal R-matrix of `U_h(𝔤)`

Let `f : k₀ → k` be a homomorphism of commutative `ℚ`-algebras, `a` a unit of `k` and `σ` the
homomorphism of scalars `X ↦ a X` over `f`.  The semilinear homomorphism `Θ` from the `h`-adic
quantum group over `k₀` at the parameter `t₀` to the one over `k` at the parameter
`t = a σ(t₀)` carries universal R-matrices to universal R-matrices.  In particular, if the
element `R̃ R̊` along a word is a universal R-matrix over the rational numbers, it is one over
every commutative `ℚ`-algebra.

## Main results

* `QuantumGroup.UhB.isUniversalRMatrix_map_of_semilinear`: the image of a universal R-matrix
  under the completed tensor square of `Θ` is a universal R-matrix.
* `QuantumGroup.UhB.isUniversalRMatrix_of_semilinear`: if the product of the root part and of
  the Cartan part along a word is a universal R-matrix over `k₀` at the parameter `t₀`, it is
  one over `k` at the parameter `t`.
* `QuantumGroup.UhB.isUniversalRMatrix_of_rat`: from the rational numbers at the parameter `-1`
  to a commutative `ℚ`-algebra `k` at the parameter `-c`, for a unit `c` of `k`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} {k₀ k : Type*} [CommRing k₀] [CommRing k] [Algebra ℚ k₀] [Algebra ℚ k]

/-- The completed tensor square `Θ₂` of a semilinear homomorphism `Θ` between the `h`-adic
quantum groups over `k₀` and over `k` that preserves the generators carries every universal
R-matrix to a universal R-matrix: the hexagon identities over `k` are the images of those over
`k₀`, and the intertwining of the coproduct with its opposite holds on the generators, hence
everywhere. -/
theorem isUniversalRMatrix_map_of_semilinear (f : k₀ →+* k) {a : k} (ha : IsUnit a)
    (C : CartanDatum I) (t₀ : k₀⟦X⟧) {t : k⟦X⟧} (ht : PowerSeries.C a * scalarHom f a t₀ = t)
    (Θ : UhB k₀ C t₀ →+* UhB k C t)
    (hΘ : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Θ (r • u) = scalarHom f a r • Θ u)
    (hE : ∀ i, Θ (E k₀ C t₀ i) = E k C t i) (hF : ∀ i, Θ (F k₀ C t₀ i) = F k C t i)
    (hH : ∀ i, Θ (H k₀ C t₀ i) = H k C t i)
    (Θ₂ : Hadic.completedTensor k₀ (UhB k₀ C t₀) (UhB k₀ C t₀) →+*
      Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (h₂ : ∀ (r : k₀⟦X⟧) (x : Hadic.completedTensor k₀ (UhB k₀ C t₀) (UhB k₀ C t₀)),
      Θ₂ (r • x) = scalarHom f a r • Θ₂ x)
    (hT : ∀ u v : UhB k₀ C t₀, Θ₂ (Hadic.tmul k₀ u v) = Hadic.tmul k (Θ u) (Θ v))
    {R₀ : Hadic.completedTensor k₀ (UhB k₀ C t₀) (UhB k₀ C t₀)}
    (h₀ : Hadic.IsUniversalRMatrix k₀ (comul k₀ C t₀) R₀) :
    Hadic.IsUniversalRMatrix k (comul k C t) (Θ₂ R₀) := by
  have hΔ := map_comul_of_semilinear f ha C t₀ ht Θ hΘ hE hF hH Θ₂ h₂ hT
  have hσ : scalarHom f a (X : k₀⟦X⟧) = PowerSeries.C a * X := scalarHom_X f a
  have hgen : ∀ e : UhB k₀ C t₀, Θ₂ R₀ * comul k C t (Θ e) =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (Θ e)) * Θ₂ R₀ := fun e =>
    Hadic.map_mul_comul_of_semilinear (scalarHom f a) hσ Θ Θ₂ h₂ hT (comul k₀ C t₀)
      (comul k C t) hΔ (h₀.mul_comul e)
  refine h₀.map_of_semilinear (scalarHom f a) hσ Θ hΘ Θ₂ h₂ hT hΔ
    (mul_comul_of_generators k t (fun i => ?_) (fun i => ?_) fun i => ?_)
  · exact hE i ▸ hgen (E k₀ C t₀ i)
  · exact hF i ▸ hgen (F k₀ C t₀ i)
  · exact hH i ▸ hgen (H k₀ C t₀ i)

/-- **Base change of the universal R-matrix.**  If the product `R̃ R̊` of the root part along a
word `w` and of the Cartan part is a universal R-matrix of the `h`-adic quantum group over `k₀`
at the parameter `t₀`, then it is one over `k` at the parameter `t = a σ(t₀)`. -/
theorem isUniversalRMatrix_of_semilinear [Fintype I] [DecidableEq I] (f : k₀ →+* k) {a : k}
    (ha : IsUnit a) (C : CartanDatum I) (t₀ : k₀⟦X⟧) {t : k⟦X⟧}
    (ht : PowerSeries.C a * scalarHom f a t₀ = t) (w : List I)
    (h₀ : Hadic.IsUniversalRMatrix k₀ (comul k₀ C t₀)
      (rMatrix.quasi k₀ C t₀ w * rMatrix.cartan k₀ C t₀ (-t₀))) :
    Hadic.IsUniversalRMatrix k (comul k C t)
      (rMatrix.quasi k C t w * rMatrix.cartan k C t (-t)) := by
  refine Exists.elim (exists_ringHom_semilinear_of_eq f ha C t₀ ht) fun Θ hΘ' => ?_
  have hΘ := hΘ'.1
  have hE := hΘ'.2.1
  have hF := hΘ'.2.2.1
  have hH := hΘ'.2.2.2
  refine Exists.elim (Hadic.exists_ringHom_completedTensor_of_semilinear (scalarHom f a)
    (ha.map PowerSeries.C).unit (scalarHom_X f a) Θ hΘ Θ hΘ) fun Θ₂ hΘ₂ => ?_
  have h₂ := hΘ₂.1
  have hT := hΘ₂.2
  have hR : Θ₂ (rMatrix.quasi k₀ C t₀ w * rMatrix.cartan k₀ C t₀ (-t₀)) =
      rMatrix.quasi k C t w * rMatrix.cartan k C t (-t) := by
    rw [map_mul, map_rMatrix_quasi_of_semilinear f ha C t₀ ht Θ hΘ hE hF hH Θ₂ h₂ hT,
      map_rMatrix_cartan_of_semilinear f C t₀ Θ hH Θ₂ h₂ hT, map_neg, mul_neg, ht]
  exact hR ▸ isUniversalRMatrix_map_of_semilinear f ha C t₀ ht Θ hΘ hE hF hH Θ₂ h₂ hT h₀

/-- If the product `R̃ R̊` along a word `w` is a universal R-matrix of the `h`-adic quantum group
over the rational numbers at the parameter `-1`, then it is a universal R-matrix of the
`h`-adic quantum group over every commutative `ℚ`-algebra `k` at the parameter `-c`, for every
unit `c` of `k`. -/
theorem isUniversalRMatrix_of_rat [Fintype I] [DecidableEq I] (k : Type*) [CommRing k]
    [Algebra ℚ k] (C : CartanDatum I) {c : k} (hc : IsUnit c) (w : List I)
    (h₀ : Hadic.IsUniversalRMatrix ℚ (comul ℚ C (-1))
      (rMatrix.quasi ℚ C (-1) w * rMatrix.cartan ℚ C (-1) 1)) :
    Hadic.IsUniversalRMatrix k (comul k C (PowerSeries.C (-c)))
      (rMatrix.quasi k C (PowerSeries.C (-c)) w *
        rMatrix.cartan k C (PowerSeries.C (-c)) (-PowerSeries.C (-c))) := by
  have e : rMatrix.cartan ℚ C (-1) (-(-1)) = rMatrix.cartan ℚ C (-1) 1 :=
    congrArg (rMatrix.cartan ℚ C (-1)) (neg_neg 1)
  exact isUniversalRMatrix_of_semilinear (algebraMap ℚ k) hc C (-1)
    (by rw [map_neg, map_one, mul_neg, mul_one, map_neg]) w (by rw [e]; exact h₀)

end UhB

end QuantumGroup
