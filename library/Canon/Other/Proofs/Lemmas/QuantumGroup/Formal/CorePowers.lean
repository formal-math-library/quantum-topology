import Canon.Other.Proofs.Lemmas.Algebra.Adic.DoubleSum
import Canon.Other.Proofs.Lemmas.Algebra.Adic.Sum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The tensor powers of the core subalgebra from its copies in the legs

For all standard data the completed tensor powers of the core subalgebra are closed under sums
with coefficients tending to zero, contain the products over the legs of elements of the core
subalgebra, and are closed under products once the core subalgebra is.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.mem_coreTensorPower_of_hasAdicSum`: sums.
* `Canon.FormalQuantumGroup.IsStandardData.prod_rootPlace_mem`: products over the legs.
* `Canon.FormalQuantumGroup.IsStandardData.mul_mem_coreTensorPower`: products.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

/-- The embedding of a single leg at the place `i`. -/
abbrev singleLeg {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, Function.injective_of_subsingleton _⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {m n : ℕ}

namespace IsStandardData

/-- A sum of elements of a power of the core subalgebra with coefficients tending to zero lies
in it. -/
theorem mem_coreTensorPower_of_hasAdicSum {ι : Type*} {c : ι → PowerSeries k}
    {g : ι → RootPower D.a d n} {x : RootPower D.a d n}
    (hc : IsAdicNull (X : PowerSeries k) c) (hg : ∀ i, g i ∈ coreTensorPower D d w h n)
    (hx : HasAdicSum (X : PowerSeries k) (fun i ↦ c i • g i) x) :
    x ∈ coreTensorPower D d w h n := by
  choose e he hsum using hg
  exact ⟨combinedCoefficient hc e, isAdicNull_combinedCoefficient hc he,
    hasAdicSum_combinedCoefficient hc hsum hx⟩

/-- A linear map that takes the rescaled monomials into a power of the core subalgebra takes the
power that they span there. -/
theorem map_mem_coreTensorPower (L : RootPower D.a d m →ₗ[PowerSeries k] RootPower D.a d n)
    (hL : ∀ J, L (coreTensorBasis D d w h J) ∈ coreTensorPower D d w h n)
    {x : RootPower D.a d m} (hx : x ∈ coreTensorPower D d w h m) :
    L x ∈ coreTensorPower D d w h n := by
  obtain ⟨c, hc, hsum⟩ := hx
  refine h.mem_coreTensorPower_of_hasAdicSum hc hL ?_
  simpa only [map_smul] using hsum.map L

/-- Each rescaled monomial lies in the power that it spans. -/
theorem coreTensorBasis_mem_coreTensorPower (J : Fin n → PBWIndex w) :
    coreTensorBasis D d w h J ∈ coreTensorPower D d w h n := by
  classical
  refine ⟨Pi.single J 1, isAdicNull_single _ _, ?_⟩
  convert hasAdicSum_single (t := (X : PowerSeries k)) J (coreTensorBasis D d w h J) using 1
  funext K
  rcases eq_or_ne K J with rfl | hK
  · simp
  · simp [hK]

/-- The product over the legs, as a multilinear map. -/
private def legProduct :
    MultilinearMap (PowerSeries k) (fun _ : Fin n ↦ RootPower D.a d 1) (RootPower D.a d n) :=
  (MultilinearMap.mkPiAlgebraFin (PowerSeries k) n (RootPower D.a d n)).compLinearMap
    fun i ↦ (rootPlace D.a d (singleLeg i)).toLinearMap

/-- A rescaled monomial is the product over the legs of rescaled monomials of the core
subalgebra. -/
theorem coreTensorBasis_eq_prod (J : Fin n → PBWIndex w) :
    coreTensorBasis D d w h J = (List.ofFn fun i ↦
      rootPlace D.a d (singleLeg i) (coreTensorBasis D d w h fun _ : Fin 1 ↦ J i)).prod := by
  have := (legProduct (D := D) (d := d) (n := n)).map_smul_univ
    (fun i ↦ (X : PowerSeries k) ^ (J i).degree)
    fun i ↦ rootLeg D.a d 0 (pbwMonomial D d w (J i).1 (J i).2.1 (J i).2.2)
  simpa [legProduct, coreTensorBasis, rootPlace_rootLeg, Finset.prod_pow_eq_pow_sum]
    using this.symm

/-- Products over the legs of elements of the core subalgebra lie in its tensor power. -/
theorem prod_rootPlace_mem {g : Fin n → RootPower D.a d 1}
    (hg : ∀ i, g i ∈ coreTensorPower D d w h 1) :
    (List.ofFn fun i ↦ rootPlace D.a d (singleLeg i) (g i)).prod ∈
      coreTensorPower D d w h n := by
  classical
  suffices ∀ (s : Finset (Fin n)) (g : Fin n → RootPower D.a d 1),
      (∀ i ∈ s, g i ∈ coreTensorPower D d w h 1) →
      (∀ i ∉ s, ∃ J : PBWIndex w, g i = coreTensorBasis D d w h fun _ : Fin 1 ↦ J) →
      legProduct g ∈ coreTensorPower D d w h n by
    simpa [legProduct] using this Finset.univ g (fun i _ ↦ hg i) fun i hi ↦
      absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g _ hg
    choose J hJ using fun i ↦ hg i (Finset.notMem_empty i)
    have := h.coreTensorBasis_mem_coreTensorPower J
    rw [h.coreTensorBasis_eq_prod] at this
    simpa [legProduct, hJ] using this
  | insert i s hi ih =>
    intro g hs hb
    rw [← Function.update_eq_self i g]
    refine h.map_mem_coreTensorPower ((legProduct (D := D) (d := d)).toLinearMap g i)
      (fun K ↦ ih _ (fun j hj ↦ ?_) fun j hj ↦ ?_) (hs i (Finset.mem_insert_self i s))
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact hs j (Finset.mem_insert_of_mem hj)
    · rcases eq_or_ne j i with rfl | hne
      · exact ⟨K 0, by rw [Function.update_self]; exact congrArg _ (funext fun l ↦
          congrArg K (Subsingleton.elim l 0))⟩
      · rw [Function.update_of_ne hne]
        exact hb j (by simp [hne, hj])

/-- If the core subalgebra is closed under products, so are its tensor powers. -/
theorem mul_mem_coreTensorPower
    (h1 : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
      x * y ∈ coreTensorPower D d w h 1)
    {x y : RootPower D.a d n} (hx : x ∈ coreTensorPower D d w h n)
    (hy : y ∈ coreTensorPower D d w h n) : x * y ∈ coreTensorPower D d w h n := by
  refine h.map_mem_coreTensorPower (LinearMap.mulRight (PowerSeries k) y) (fun J ↦ ?_) hx
  refine h.map_mem_coreTensorPower (LinearMap.mulLeft (PowerSeries k) (coreTensorBasis D d w h J))
    (fun J' ↦ ?_) hy
  rw [LinearMap.mulLeft_apply, h.coreTensorBasis_eq_prod, h.coreTensorBasis_eq_prod,
    ← FiniteType.EnvelopingPower.prod_ofFn_mul _ _ fun i j hij ↦ commute_rootPlace hij _ _]
  simp only [← map_mul]
  exact h.prod_rootPlace_mem fun i ↦ h1 _ (h.coreTensorBasis_mem_coreTensorPower _) _
    (h.coreTensorBasis_mem_coreTensorPower _)

end IsStandardData

end Canon.FormalQuantumGroup

end
