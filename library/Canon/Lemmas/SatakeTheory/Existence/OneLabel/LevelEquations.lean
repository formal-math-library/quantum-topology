import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Windows

/-!
# The equations of the level of a loop

A loop moved by a change of the coordinate and by arcs has level `N` exactly when the terms of
degree below `-N` of the given loop and its inverse go to zero.  These are finitely many equations.

## Main results

* `SatakeTheory.OneLabel.hasLevel_mul_loops_mul_iff`
* `SatakeTheory.OneLabel.finite_levelEquations`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

theorem exists_mem_orderGE {R : Type u} [CommRing R] {n : ℕ} (v : Fin n → R⸨X⸩) (m : ℤ) :
    ∃ L : ℕ, v ∈ orderGE R n (m - L) := by
  refine ⟨(∑ a, |m - (v a).order|).toNat, fun a i hi => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  have h := Finset.single_le_sum (f := fun a => |m - (v a).order|) (fun a _ => abs_nonneg _)
    (Finset.mem_univ a)
  have h' := le_abs_self (m - (v a).order)
  have := Int.self_le_toNat (∑ a, |m - (v a).order|)
  omega

/-- A map of Laurent vectors with invertible matrices raises orders exactly when the map of the
coefficients does. -/
theorem IsFiltered.map_mem_iff {R S : Type u} [CommRing R] [CommRing S] {n : ℕ} {f : R →+* S}
    {φ : (Fin n → R⸨X⸩) → (Fin n → S⸨X⸩)} (hφ : IsFiltered f 0 φ)
    (hu : ∀ L m, IsUnit (bandMatrix L m m φ).det) {m : ℤ} {v : Fin n → R⸨X⸩} :
    φ v ∈ orderGE S n m ↔ ∀ a, ∀ i < m, f ((v a).coeff i) = 0 := by
  obtain ⟨L, hL⟩ := exists_mem_orderGE v m
  have h := hφ.band_apply (L := L) (m' := m - L) (add_zero _).symm hL
  have hφv := hφ.map_mem hL
  rw [add_zero] at hφv
  have key {T : Type u} [CommRing T] (w : Fin n → T⸨X⸩) (g : T →+* S)
      (hw : w ∈ orderGE T n (m - L)) :
      g ∘ band L (m - L) w = 0 ↔ ∀ a, ∀ i < m, g ((w a).coeff i) = 0 := by
    refine ⟨fun e a i hi => ?_, fun e => funext fun p => e _ _ (by have := p.down.2.2; omega)⟩
    by_cases hm : i < m - L
    · rw [hw a i hm, map_zero]
    · have e' := congrFun e ⟨a, ⟨(i - (m - L)).toNat, by omega⟩⟩
      change g ((w a).coeff (((i - (m - L)).toNat : ℕ) + (m - L))) = 0 at e'
      rwa [show (((i - (m - L)).toNat : ℕ) : ℤ) + (m - L) = i by omega] at e'
  rw [← key v f hL]
  refine (key (φ v) (RingHom.id S) hφv).symm.trans ?_
  change band L (m - L) (φ v) = 0 ↔ _
  rw [h]
  refine ⟨fun e => Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hu L _))
    (e.trans (Matrix.zero_vecMul _).symm), fun e => ?_⟩
  rw [e, Matrix.zero_vecMul]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {R S : CommAlgCat.{u} k} (c : DiscChange R S) (a a' : ArcGroup k H S)
  (g : LoopGroup k H R)

theorem hasPoleOrder_mul_arc_iff (x : LoopGroup k H S) :
    HasPoleOrder ρ N (x * ArcGroup.toLoopGroup k H S a) ↔ HasPoleOrder ρ N x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.mul_loops_mul (DiscChange.id S) 1 a⁻¹
  · simpa using h.mul_loops_mul (DiscChange.id S) 1 a

/-- The terms of low degree of a moved loop vanish when those of the given loop go to zero. -/
theorem hasPoleOrder_mul_loops_iff :
    HasPoleOrder ρ N (ArcGroup.toLoopGroup k H S a * c.loops H g) ↔
      ∀ j p q, ∀ i < -(N : ℤ), c.base.hom ((ρ.matrix g j p q).coeff i) = 0 := by
  refine forall_congr' fun j => ?_
  have h (q : Fin (ρ.size j)) : (ρ.matrix (ArcGroup.toLoopGroup k H S a * c.loops H g) j).col q ∈
      orderGE S _ (-N) ↔ ∀ p, ∀ i < -(N : ℤ), c.base.hom ((ρ.matrix g j p q).coeff i) = 0 := by
    have e : (fun i => c.laurent ((Pi.single q 1 : _ → (R : Type u)⸨X⸩) i)) =
        Pi.single q 1 := funext fun i => by
      rw [Pi.single_apply, Pi.single_apply, apply_ite c.laurent, map_one, map_zero]
    have h := (isFiltered_discMap ρ c a j).map_mem_iff (isUnit_det_bandMatrix_discMap ρ c a j)
      (m := -N) (v := ρ.matrix g j *ᵥ Pi.single q 1)
    rwa [discMap_loops, e, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  exact ⟨fun H p q => (h q).1 (fun p => H p q) p, fun H p q => (h q).2 (fun p => H p q) p⟩

/-- **The level of a moved loop.** -/
theorem hasLevel_mul_loops_mul_iff :
    HasLevel ρ N (ArcGroup.toLoopGroup k H S a * c.loops H g * ArcGroup.toLoopGroup k H S a') ↔
      (∀ j p q, ∀ i < -(N : ℤ), c.base.hom ((ρ.matrix g j p q).coeff i) = 0) ∧
        ∀ j p q, ∀ i < -(N : ℤ), c.base.hom ((ρ.matrix g⁻¹ j p q).coeff i) = 0 := by
  refine and_congr ?_ ?_
  · rw [hasPoleOrder_mul_arc_iff, hasPoleOrder_mul_loops_iff]
  · rw [← hasPoleOrder_mul_loops_iff c a'⁻¹, ← hasPoleOrder_mul_arc_iff a⁻¹ (_ * c.loops H g⁻¹)]
    simp only [mul_inv_rev, map_inv, mul_assoc]

/-- The terms of low degree of a loop and its inverse are finitely many. -/
theorem finite_levelEquations (N : ℕ) : {r : R | ∃ j p q, ∃ i < -(N : ℤ),
    r = (ρ.matrix g j p q).coeff i ∨ r = (ρ.matrix g⁻¹ j p q).coeff i}.Finite := by
  have key (x : (R : Type u)⸨X⸩) : {r : R | ∃ i < -(N : ℤ), r = x.coeff i}.Finite := by
    classical
    refine (((Finset.Ico x.order (-(N : ℤ))).image x.coeff).finite_toSet.insert 0).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    by_cases h : i < x.order
    · exact Or.inl (HahnSeries.coeff_eq_zero_of_lt_order h)
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _
        (Finset.mem_Ico.2 ⟨not_lt.1 h, hi⟩)))
  refine (Set.finite_iUnion fun j => Set.finite_iUnion fun p => Set.finite_iUnion fun q =>
    (key (ρ.matrix g j p q)).union (key (ρ.matrix g⁻¹ j p q))).subset ?_
  rintro r ⟨j, p, q, i, hi, h⟩
  exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨q,
    h.imp (fun h => ⟨i, hi, h⟩) fun h => ⟨i, hi, h⟩⟩⟩⟩

end SatakeTheory.OneLabel

end
