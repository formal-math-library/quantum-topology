import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PoleCharts

/-!
# A uniformiser on a neighbourhood of a point of a curve

A closed point of a smooth projective curve has an affine complement and an affine neighbourhood
with a function whose only zero is the point, of order one. On the complement there is a function
without zeros on the neighbourhood.

## Main results

* `SatakeTheory.CoarseFunctor.exists_poleCharts`
-/

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicSet DerivedGeometry CurveField
open ClassicalLanglands ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **A uniformiser at a place and a function with this pole only** that vanishes at the other zeros
and poles of the uniformiser. -/
theorem exists_uniformizer_pole {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [IsCurveField k K] (P : Place k K) :
    ∃ s t : K, s ≠ 0 ∧ ord P s = 1 ∧ t ∉ P.ring ∧
      ∀ Q ≠ P, t ∈ Q.ring ∧ (t⁻¹ ∈ Q.ring → ord Q s = 0) := by
  classical
  obtain ⟨s, hs0, hs⟩ := exists_ord_eq_one P
  have hfin := finite_setOf_ord_ne_zero (k := k) s
  obtain ⟨t, htP, ht, htv⟩ := exists_forall_value_eq (P := P) (s := hfin.toFinset.erase P)
    (Finset.notMem_erase _ _) fun _ => 0
  have ht0 : t ≠ 0 := fun h => htP (h ▸ zero_mem _)
  refine ⟨s, t, hs0, hs, htP, fun Q hQ => ⟨ht Q hQ, fun h => by_contra fun h0 => ?_⟩⟩
  have h1 := htv Q (Finset.mem_erase.2 ⟨hQ, hfin.mem_toFinset.2 h0⟩)
  have h2 := (mem_ring_iff Q (inv_ne_zero ht0)).1 h
  rw [map_zero, sub_zero] at h1
  rw [ord_inv] at h2
  omega

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]

/-- **A uniformiser at a closed point of a curve without other zeros** on an affine neighbourhood
`W₁`, and a function on the complement `W₀` of the point that a power of it makes invertible. -/
theorem exists_poleCharts (x : closedPoints X.left) :
    ∃ (W₀ W₁ : X.left.Opens) (s : Γ(X.left, W₁)) (t : Γ(X.left, W₀)) (m : ℕ) (v : Γ(X.left, W₁))
      (hx : x.1 ∈ W₁), IsAffineOpen W₀ ∧ IsAffineOpen W₁ ∧ (W₀ : Set X.left) = {x.1}ᶜ ∧
        W₀ ⊔ W₁ = ⊤ ∧ (W₀ ⊓ W₁ : X.left.Opens) ≠ ⊥ ∧ X.left.basicOpen s = W₀ ⊓ W₁ ∧
        Ideal.span {X.left.presheaf.germ W₁ x.1 hx s} =
          IsLocalRing.maximalIdeal (X.left.presheaf.stalk x.1) ∧
        m ≠ 0 ∧ IsUnit v ∧ restrictSections X inf_le_left t *
          restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) =
            restrictSections X inf_le_right v := by
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  obtain ⟨s, t, hs0, hs, htx, ht⟩ := exists_uniformizer_pole (toPlace X.hom x)
  have ht0 : t ≠ 0 := fun h => htx (h ▸ zero_mem _)
  obtain ⟨C, hC₀, hC₁⟩ := exists_twoChartCover_regular_iff X.hom
    (IsAffineSet.transcendental_of_notMem htx)
  have hpos := ord_neg_of_notMem _ htx
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hpos.le)
  have := C.nonempty_inf
  have : Nonempty C.U₀ := C.nonempty_inf.map fun y => ⟨y.1, y.2.1⟩
  have : Nonempty C.U₁ := C.nonempty_inf.map fun y => ⟨y.1, y.2.2⟩
  have hgen (U : X.left.Opens) [h : Nonempty U] : genericPoint X.left ∈ U :=
    ((genericPoint_spec X.left).mem_open_set_iff U.2).2 (by simpa using h.elim fun w => ⟨w.1, w.2⟩)
  have hsec (U : X.left.Opens) [Nonempty U] (z : X.left.functionField)
      (h : ∀ p : closedPoints X.left, p.1 ∈ U → 0 ≤ ord (toPlace X.hom p) z) :
      ∃ a : Γ(X.left, U), X.left.germToFunctionField U a = z :=
    exists_germToFunctionField_eq z fun p hp => by
      rcases eq_genericPoint_or_isClosed X.hom p with h' | hcl
      · exact mem_range_algebraMap_stalk_genericPoint h' z
      · exact (mem_toPlace_ring_iff X.hom ⟨p, hcl⟩ z).1 (mem_ring_of_ord_nonneg _ (h ⟨p, hcl⟩ hp))
  -- the orders of the functions on the neighbourhood
  have hx₀ : x.1 ∉ C.U₀ := fun h => htx ((hC₀ x).1 h)
  have hx₁ : x.1 ∈ C.U₁ := (hC₁ x).2 (mem_ring_of_ord_nonneg _ (by rw [ord_inv]; omega))
  have hord (p : closedPoints X.left) (hpx : p ≠ x) (hp : p.1 ∈ C.U₁) :
      ord (toPlace X.hom p) t = 0 ∧ ord (toPlace X.hom p) s = 0 := by
    obtain ⟨h₁, h₂⟩ := ht _ fun e => hpx (toPlace_injective X.hom e)
    have h₃ := (mem_ring_iff _ (inv_ne_zero ht0)).1 ((hC₁ p).1 hp)
    rw [ord_inv] at h₃
    exact ⟨by linarith [(mem_ring_iff _ ht0).1 h₁], h₂ ((hC₁ p).1 hp)⟩
  have hunit (p : closedPoints X.left) (hp : p.1 ∈ C.U₁) :
      ord (toPlace X.hom p) (t * s ^ m) = 0 := by
    rw [ord_mul _ ht0 (pow_ne_zero _ hs0), ord_pow]
    rcases eq_or_ne p x with rfl | hpx
    · rw [hs]
      omega
    · simp [hord p hpx hp]
  obtain ⟨a, ha⟩ := hsec C.U₁ s fun p hp => by
    rcases eq_or_ne p x with rfl | hpx
    · omega
    · exact (hord p hpx hp).2.ge
  obtain ⟨b, hb⟩ := hsec C.U₀ t fun p hp => (mem_ring_iff _ ht0).1 ((hC₀ p).1 hp)
  obtain ⟨v, hv⟩ := hsec C.U₁ (t * s ^ m) fun p hp => (hunit p hp).ge
  obtain ⟨w, hw⟩ := hsec C.U₁ (t * s ^ m)⁻¹ fun p hp => by rw [ord_inv, hunit p hp, neg_zero]
  refine ⟨C.U₀, C.U₁, a, b, m, v, hx₁, C.isAffineOpen₀, C.isAffineOpen₁, ?_, C.sup_eq_top, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · ext p
    rcases eq_genericPoint_or_isClosed X.hom p with rfl | hcl
    · exact iff_of_true (hgen _) fun h => hx₀ (h ▸ hgen C.U₀)
    · refine ⟨fun h e => hx₀ (e ▸ h), fun h => (hC₀ ⟨p, hcl⟩).2 (ht _ fun e => h ?_).1⟩
      exact congrArg Subtype.val (toPlace_injective X.hom e)
  · exact fun h => C.nonempty_inf.elim fun y => h.le y.2
  · ext p
    rcases eq_genericPoint_or_isClosed X.hom p with rfl | hcl
    · refine iff_of_true ?_ ⟨hgen C.U₀, hgen C.U₁⟩
      exact (Scheme.mem_basicOpen X.left a _ (hgen C.U₁)).2 (isUnit_iff_ne_zero.2 (ha ▸ hs0))
    · by_cases hp : p ∈ C.U₁
      · refine (mem_basicOpen_iff_ord X.hom a ⟨p, hcl⟩ hp).trans ?_
        rw [ha]
        rcases eq_or_ne (⟨p, hcl⟩ : closedPoints X.left) x with rfl | hpx
        · exact iff_of_false (fun h => by omega) fun h => hx₀ h.1
        · exact iff_of_true ⟨hs0, (hord _ hpx hp).2⟩
            ⟨(hC₀ ⟨p, hcl⟩).2 (ht _ fun e => hpx (toPlace_injective X.hom e)).1, hp⟩
      · exact iff_of_false (fun h => hp (X.left.basicOpen_le a h)) fun h => hp h.2
  · have := isDiscreteValuationRing_stalk X.hom x.2
    have hz : algebraMap _ X.left.functionField (X.left.presheaf.germ C.U₁ x.1 hx₁ a) = s :=
      (TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf hx₁
        (genericPoint_specializes x.1) a).trans ha
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 fun h => ?_) fun z hzm => ?_
    · have := (mem_basicOpen_iff_ord X.hom a x hx₁).1 ((Scheme.mem_basicOpen X.left a _ hx₁).2 h)
      rw [ha] at this
      omega
    · have hinj := IsFractionRing.injective (X.left.presheaf.stalk x.1) X.left.functionField
      rcases eq_or_ne z 0 with rfl | hz0
      · exact zero_mem _
      have hf0 := (map_ne_zero_iff _ hinj).2 hz0
      have h₁ := (mem_ring_iff (toPlace X.hom x) hf0).1 ⟨z, rfl⟩
      have h₂ : ord (toPlace X.hom x) (algebraMap _ X.left.functionField z) ≠ 0 := fun h => by
        obtain ⟨w, hw⟩ := (mem_toPlace_ring_iff X.hom x _).1 (mem_ring_of_ord_nonneg _
          (f := (algebraMap _ X.left.functionField z)⁻¹) (by rw [ord_inv, h, neg_zero]))
        exact hzm (.of_mul_eq_one w (hinj (by rw [map_mul, hw, map_one, mul_inv_cancel₀ hf0])))
      obtain ⟨w, hw⟩ := (mem_toPlace_ring_iff X.hom x _).1 (mem_ring_of_ord_nonneg _
        (f := algebraMap _ X.left.functionField z * s⁻¹) (by
          rw [ord_mul _ hf0 (inv_ne_zero hs0), ord_inv, hs]
          omega))
      exact Ideal.mem_span_singleton'.2 ⟨w, hinj (by
        rw [map_mul, hw, hz, inv_mul_cancel_right₀ hs0])⟩
  · omega
  · refine .of_mul_eq_one w (X.left.germToFunctionField_injective C.U₁ ?_)
    rw [map_mul, hv, hw, map_one, mul_inv_cancel₀ (mul_ne_zero ht0 (pow_ne_zero _ hs0))]
  · have h₀ (c) : X.left.germToFunctionField (C.U₀ ⊓ C.U₁) (restrictSections X inf_le_left c) =
        X.left.germToFunctionField C.U₀ c :=
      X.left.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ c
    have h₁ (c) : X.left.germToFunctionField (C.U₀ ⊓ C.U₁) (restrictSections X inf_le_right c) =
        X.left.germToFunctionField C.U₁ c :=
      X.left.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ c
    refine X.left.germToFunctionField_injective (C.U₀ ⊓ C.U₁) ?_
    rw [map_mul, h₀, h₁, h₁, map_pow, ha, hb, hv]

end SatakeTheory.CoarseFunctor

end
