/-
The family of flagged points is closed.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BorelDecomposition
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Points of the closure of the family of flagged points

Lemmas only.  A conjugate of a point of a Borel subgroup and the line of the conjugating point take
a value at each map of the ring of their coordinates to an algebraically closed field, and the value
is such a pair again.  A valuation ring over the map and the decomposition of Iwasawa give the pair
over a larger ring of coordinates, to which the map extends.

## Main results

* `exists_algHom_of_comap_eq_ker`: maps to algebraically closed fields extend.
* `exists_valuationSubring_isUnit_iff`: maps to fields extend to valuation rings.
* `StatementNotions.GenusOne.exists_isFlagged_of_algHom`
-/

noncomputable section

open HopfAlgebra Module TensorProduct
open Multiplicative (ofAdd)

universe u

/-- An extension of finite type of a field has a map to each algebraically closed extension. -/
theorem nonempty_algHom_of_finiteType {F L E : Type*} [Field F] [Field L] [Field E] [Algebra F L]
    [Algebra.FiniteType F L] [Algebra F E] [IsAlgClosed E] : Nonempty (L →ₐ[F] E) := by
  have := finite_of_finite_type_of_isJacobsonRing F L
  have : Algebra.IsAlgebraic F L := .of_finite F L
  exact ⟨IsAlgClosed.lift⟩

/-- A map to an algebraically closed field **extends** to an algebra of finite type that has a prime
ideal over the kernel. -/
theorem exists_algHom_of_comap_eq_ker {A C E : Type*} [CommRing A] [CommRing C] [Algebra A C]
    [Algebra.FiniteType A C] [Field E] [IsAlgClosed E] [Algebra A E] {P : Ideal C} [P.IsPrime]
    (hP : P.comap (algebraMap A C) = RingHom.ker (algebraMap A E)) : Nonempty (C →ₐ[A] E) := by
  let q : Ideal A := RingHom.ker (algebraMap A E)
  have hq : q.IsPrime := RingHom.ker_isPrime _
  have : Nontrivial (q.ResidueField ⊗[A] C) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap ⟨q, hq⟩).2
      ⟨⟨P, inferInstance⟩, PrimeSpectrum.ext hP⟩
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (q.ResidueField ⊗[A] C)
  have hu : q.primeCompl ≤ (IsUnit.submonoid E).comap (algebraMap A E) := fun a ha =>
    isUnit_iff_ne_zero.2 ha
  let := (Ideal.ResidueField.lift q (algebraMap A E) le_rfl hu).toAlgebra
  have : IsScalarTower A q.ResidueField E := .of_algebraMap_eq fun a =>
    (Ideal.ResidueField.lift_algebraMap _ _ le_rfl hu a).symm
  let := Ideal.Quotient.field M
  obtain ⟨ψ⟩ := nonempty_algHom_of_finiteType (F := q.ResidueField)
    (L := (q.ResidueField ⊗[A] C) ⧸ M) (E := E)
  exact ⟨(ψ.restrictScalars A).comp
    ((Ideal.Quotient.mkₐ A M).comp Algebra.TensorProduct.includeRight)⟩

/-- A map of a subring of a field to a field **extends to a valuation ring**: the elements of the
subring that are units there are those with a value other than 0. -/
theorem exists_valuationSubring_isUnit_iff {A K E : Type*} [CommRing A] [Field K] [Field E]
    {j : A →+* K} (hj : Function.Injective j) (φ : A →+* E) :
    ∃ O : ValuationSubring K, ∃ h : ∀ a, j a ∈ O, ∀ a, IsUnit (⟨j a, h a⟩ : O) ↔ φ a ≠ 0 := by
  have hq : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hu (s : (RingHom.ker φ).primeCompl) : IsUnit (j s) := isUnit_iff_ne_zero.2 fun h =>
    s.2 (by rw [(map_eq_zero_iff j hj).1 h]; exact zero_mem _)
  obtain ⟨O, h, hO⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (S := Localization.AtPrime (RingHom.ker φ)) hu)
  have h1 (a : A) : j a ∈ O := by simpa using h (algebraMap _ _ a)
  refine ⟨O, h1, fun a => ?_⟩
  have h2 := isUnit_map_iff (RingHom.codRestrict _ O.toSubring h)
    (algebraMap A (Localization.AtPrime (RingHom.ker φ)) a)
  rw [IsLocalization.AtPrime.isUnit_to_map_iff _ (RingHom.ker φ)] at h2
  refine Iff.trans ?_ h2
  exact iff_of_eq (congrArg _ (Subtype.ext (IsLocalization.lift_eq hu a).symm))

namespace StatementNotions.GenusOne

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι X Y}
  [D.P.IsReduced] (hD : Function.Surjective D.torus) {n : ℕ} (V : WeightRep D.torus n)
  (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) (b : D.P.Base)
  {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {i₀ : Fin n} {J : Set (Fin n)}
  (hJ : ∀ i ∉ J, ∀ j ∈ J, V.c i j = 0) (h₀ : i₀ ∈ J)
  (hi₀ : ∀ i ∈ J, i ≠ i₀ → V.exps r i < V.exps r i₀)

include hD hV hr hJ h₀ hi₀

/-- A point of the closure of the family of flagged points is flagged, and the functions of the
closure that are eigenvalues of the general point are its eigenvalues. -/
theorem exists_isFlagged_of_algHom {K : Type u} [Field K] [Algebra k K]
    {g y : HopfAlgebra.Points k H K} (hy : y ∈ D.borel b K) {A : Subalgebra k K}
    (hA : ∀ f : H, (g * y * g⁻¹).toAlgHom f ∈ A) {i : Fin n} (hi : V.mat g i i₀ ≠ 0)
    (hv : ∀ j, V.mat g j i₀ / V.mat g i i₀ ∈ A) {E : Type u} [Field E] [IsAlgClosed E]
    [Algebra k E] (φ : A →ₐ[k] E) :
    ∃ (x' g' : HopfAlgebra.Points k H E) (t' : Multiplicative X →* E),
      (∀ f, x'.toAlgHom f = φ ⟨_, hA f⟩) ∧ V.IsFlagged r (g'⁻¹ * x' * g') t' ∧
      V.mat g' i i₀ ≠ 0 ∧ (∀ j, V.mat g' j i₀ = φ ⟨_, hv j⟩ * V.mat g' i i₀) ∧
      ∀ t : Multiplicative X →* K, V.IsFlagged r y t → ∀ l (h : t (ofAdd (V.χ l)) ∈ A),
        t' (ofAdd (V.χ l)) = φ ⟨_, h⟩ := by
  obtain ⟨O, hO, hO'⟩ := exists_valuationSubring_isUnit_iff (j := A.val.toRingHom)
    Subtype.val_injective φ.toRingHom
  obtain ⟨p, hp, hG⟩ := D.exists_mul_mem_valuationSubring b O (fun a => hO (algebraMap k A a)) g
  obtain ⟨s, hs⟩ := WeightRep.exists_isFlagged (V := V) hr hp
  -- the highest line
  have hcol (j : Fin n) : V.mat (g * p) j i₀ = V.mat g j i₀ * V.mat p i₀ i₀ := by
    rw [V.mat_mul, Matrix.mul_apply, Finset.sum_eq_single i₀ (fun l _ hl => ?_) (by simp)]
    by_cases h : l ∈ J
    · rw [hs.1 l i₀ hl (hi₀ l h hl).le, mul_zero]
    · rw [V.mat_apply p, hJ l h i₀ h₀, map_zero, mul_zero]
  -- the algebra of the values
  let C : Subalgebra A K := Algebra.adjoin A
    (Set.range fun l : Fin n × Fin n => (g * p).toAlgHom (V.c l.1 l.2))
  have hCk (B : Subalgebra k H) (hB : Set.range (fun l : Fin n × Fin n => V.c l.1 l.2) ⊆ B)
      (f : H) : f ∈ B := (hV ▸ Algebra.adjoin_le hB : ⊤ ≤ B) trivial
  have hGC (f : H) : (g * p).toAlgHom f ∈ C := by
    refine hCk ((C.restrictScalars k).comap (g * p).toAlgHom) ?_ f
    rintro _ ⟨l, rfl⟩
    exact Algebra.subset_adjoin ⟨l, rfl⟩
  have hxC (f : H) : (g * y * g⁻¹).toAlgHom f ∈ C := C.algebraMap_mem ⟨_, hA f⟩
  let G : HopfAlgebra.Points k H C :=
    .ofAlgHom k H ((g * p).toAlgHom.codRestrict (C.restrictScalars k) hGC)
  let x : HopfAlgebra.Points k H C :=
    .ofAlgHom k H ((g * y * g⁻¹).toAlgHom.codRestrict (C.restrictScalars k) hxC)
  let j : C →ₐ[k] K := C.val.restrictScalars k
  have hjG : pointsMap k H j G = g * p := Points.toAlgHom_injective <| AlgHom.ext fun f =>
    congrArg j (DFunLike.congr_fun (Points.toAlgHom_ofAlgHom _) f)
  have hjx : pointsMap k H j x = g * y * g⁻¹ := Points.toAlgHom_injective <| AlgHom.ext fun f =>
    congrArg j (DFunLike.congr_fun (Points.toAlgHom_ofAlgHom _) f)
  have hmat (q : HopfAlgebra.Points k H C) (l m : Fin n) :
      V.mat (pointsMap k H j q) l m = V.mat q l m := rfl
  have hY : pointsMap k H j (G⁻¹ * x * G) = p⁻¹ * y * p := by
    rw [map_mul, map_mul, map_inv, hjG, hjx]
    group
  obtain ⟨t, ht⟩ := WeightRep.exists_isFlagged (V := V) hr
    (mul_mem (mul_mem (inv_mem hp) hy) hp)
  rw [← hY] at ht
  have htC (z : Multiplicative X) : t z ∈ C := by
    obtain ⟨f, hf⟩ := hD (AddMonoidAlgebra.of k X z)
    have h1 : AddMonoidAlgebra.lift k K X t (D.torus f) ∈ C := by
      refine hCk ((C.restrictScalars k).comap ((AddMonoidAlgebra.lift k K X t).comp
        (D.torus : H →ₐ[k] AddMonoidAlgebra k X))) ?_ f
      rintro _ ⟨l, rfl⟩
      change AddMonoidAlgebra.lift k K X t (D.torus (V.c l.1 l.2)) ∈ C
      rw [V.torus_c]
      split_ifs
      · rw [AddMonoidAlgebra.lift_single, one_smul, ← ht.2]
        exact (V.mat (G⁻¹ * x * G) l.1 l.1).2
      · rw [map_zero]
        exact zero_mem C
    rw [hf] at h1
    simpa using h1
  -- the map of the values
  have hP : ∃ P : Ideal C, P.IsPrime ∧ P.comap (algebraMap A C) = RingHom.ker φ.toRingHom := by
    let S : Subalgebra A K := { O.toSubring with algebraMap_mem' := hO }
    have hCS : C ≤ S := Algebra.adjoin_le (by
      rintro _ ⟨l, rfl⟩
      exact hG _)
    let f : C →+* O := (Subalgebra.inclusion hCS).toRingHom
    refine ⟨(IsLocalRing.maximalIdeal O).comap f, inferInstance, Ideal.ext fun a => ?_⟩
    exact (IsLocalRing.mem_maximalIdeal _).trans (not_iff_comm.1 (hO' a).symm)
  obtain ⟨P, hP, hPA⟩ := hP
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k A E := .of_algebraMap_eq fun a => (φ.commutes a).symm
  have : Algebra.FiniteType A C := .adjoin_of_finite (Set.finite_range _)
  obtain ⟨ψ⟩ := exists_algHom_of_comap_eq_ker (E := E) hPA
  let w : C →ₐ[k] E := ψ.restrictScalars k
  have hcol' (j : Fin n) : V.mat G j i₀ = algebraMap A C ⟨_, hv j⟩ * V.mat G i i₀ := by
    refine Subtype.ext ?_
    change ((V.mat G j i₀ : C) : K) = V.mat g j i₀ / V.mat g i i₀ * (V.mat G i i₀ : C)
    rw [← hmat, ← hmat, hjG, hcol, hcol, ← mul_assoc, div_mul_cancel₀ _ hi]
  have hcolE (j : Fin n) : V.mat (pointsMap k H w G) j i₀ =
      φ ⟨_, hv j⟩ * V.mat (pointsMap k H w G) i i₀ := by
    refine (congrArg ψ (hcol' j)).trans ?_
    rw [map_mul, ψ.commutes]
    rfl
  refine ⟨pointsMap k H w x, pointsMap k H w G, (w : C →* E).comp (t.codRestrict C.toSubmonoid htC),
    fun f => ψ.commutes ⟨_, hA f⟩, ?_, fun h => ?_, hcolE, fun t₁ h₁ l h => ?_⟩
  · rw [← map_inv, ← map_mul, ← map_mul]
    refine ⟨fun l m hlm hr => ?_, fun l => ?_⟩
    · exact (congrArg w (Subtype.ext (ht.1 l m hlm hr))).trans (map_zero w)
    · exact congrArg w (Subtype.ext (ht.2 l))
  · have h1 := congrFun₂ (V.mat_inv_mul (pointsMap k H w G)) i₀ i₀
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ => by rw [hcolE, h, mul_zero, mul_zero],
      Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  · refine Eq.trans (congrArg ψ (Subtype.ext ?_)) (ψ.commutes ⟨_, h⟩)
    change t (ofAdd (V.χ l)) = t₁ (ofAdd (V.χ l))
    obtain ⟨s', hs'⟩ := WeightRep.exists_isFlagged (V := V) hr (inv_mem hp)
    have h2 := (hs'.mul hs).2 l
    rw [inv_mul_cancel, V.mat_one, Matrix.one_apply_eq, MonoidHom.mul_apply] at h2
    rw [← ht.2, hY, ((hs'.mul h₁).mul hs).2, MonoidHom.mul_apply, MonoidHom.mul_apply,
      mul_right_comm, ← h2, one_mul]

end StatementNotions.GenusOne

end
