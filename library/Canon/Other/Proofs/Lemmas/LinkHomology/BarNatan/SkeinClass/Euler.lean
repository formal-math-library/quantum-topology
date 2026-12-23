import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SkeinClass.Bijective
import Canon.Other.Proofs.LinkHomology.BarNatan.GradedBracket

/-!
# The Euler characteristic of the graded bracket

In the trace group a circle is worth `q + q⁻¹`, so the class of a smoothing is that of its arcs
times a power of it, and the Euler characteristic of the graded bracket is the state sum of the
Jones polynomial.
-/

namespace Canon.BarNatan

open CategoryTheory LaurentPolynomial UnorientedVirtualTangleDiagram

variable {b : ℕ} {k : Type*} [CommRing k]

/-- The class of an object: a power of `q + q⁻¹`, one factor for each circle, times its arcs. -/
theorem universalTrace_id_eq_skeinClass (X : GradedDottedCob k b) :
    TraceGroup.universalTrace X (𝟙 X) =
      skeinClass k b (Finsupp.single X.toDottedCob.smoothing.matching.reflect
        ((T 1 + T (-1)) ^ Fintype.card X.toDottedCob.smoothing.Circle * T X.shift)) := by
  refine eq_of_pairing_eq fun R => ?_
  rw [← one_smul k (𝟙 X), pairing_smul_id, card_boundaryCurve, map_one, one_mul,
    pairing_skeinClass, Finsupp.sum_single_index (zero_mul _), PlanarMatching.reflect_reflect,
    loopPolynomial, pow_add, sub_eq_add_neg, T_add]
  ring

/-- A state of a planar code resolves to one matching, that of its smoothing. -/
theorem isResolutionMatching_iff {D : UnorientedVirtualTangleDiagram b} (hD : D.IsPlanar)
    (B : Finset (Fin D.numCrossings)) (P : PlanarMatching b 0) :
    IsResolutionMatching (n := b) (m := 0) D B P ↔ P = (stateMatching hD B).reflect := by
  have hend : ∀ i, D.StateJoins B i (D.stateOtherEnd B i) := D.stateJoins_stateOtherEnd B
  constructor
  · intro hP
    refine PlanarMatching.ext (funext ?_)
    rintro (i | i)
    · rcases hp : P.partner (.inl i) with j | j
      · have h := hP (.inl i)
        rw [hp] at h
        have hj : D.StateJoins B i j := h
        rw [← (D.stateOtherEnd_eq_iff B).2 hj]
        rfl
      · exact j.elim0
    · exact i.elim0
  · rintro rfl (i | i)
    · exact hend i
    · exact i.elim0

end Canon.BarNatan

namespace Canon.VirtualTangleDiagram

open CategoryTheory LaurentPolynomial BarNatan UnorientedVirtualTangleDiagram

variable {b : ℕ} {k : Type*} [CommRing k]

/-- The universal Euler characteristic of the graded bracket is the Jones polynomial in the skein
module. -/
theorem eulerCharacteristic_gradedBracket (D : VirtualTangleDiagram b) (hD : D.IsPlanar) :
    TraceGroup.eulerCharacteristic (D.gradedBracket k hD) = skeinClass k b (skeinJones k D) := by
  classical
  let s : ℤ[T;T⁻¹] := (-1) ^ D.numNegative * T (2 * (D.numNegative : ℤ) - (D.numPositive : ℤ))
  let w : Finset (Fin D.numCrossings) → ℤ[T;T⁻¹] := fun B =>
    (-1) ^ B.card * T (-(B.card : ℤ)) * (T 1 + T (-1)) ^ D.stateCircles B
  let φ : ℤ[T;T⁻¹] →+ k[T;T⁻¹] :=
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom k)).toAddMonoidHom.comp
      (invert (R := ℤ)).toRingEquiv.toRingHom.toAddMonoidHom
  let Ψ : (PlanarMatching b 0 →₀ ℤ[T;T⁻¹]) →+ TraceGroup (GradedDottedCob k b) :=
    Finsupp.liftAddHom fun P => ((skeinClass k b).comp (Finsupp.singleAddHom P)).comp φ
  have hnb : (show PlanarMatching b 0 →₀ ℤ[T;T⁻¹] from
      D.normalizedBracket (n := b) (m := 0)) =
        ∑ B, Finsupp.single (stateMatching hD B).reflect (s * w B) := by
    show s • (show PlanarMatching b 0 →₀ ℤ[T;T⁻¹] from
      khovanovBracket (n := b) (m := 0) D.toUnorientedVirtualTangleDiagram) = _
    rw [khovanovBracket]
    refine Finset.smul_sum.trans (Finset.sum_congr rfl fun B _ => ?_)
    rw [Finset.sum_eq_single (stateMatching hD B).reflect
      (fun P _ hP => if_neg fun h => hP ((isResolutionMatching_iff hD B P).1 h))
      (fun h => absurd (Finset.mem_univ _) h), if_pos ((isResolutionMatching_iff hD B _).2 rfl)]
    show s • (w B • Finsupp.single (stateMatching hD B).reflect (1 : ℤ[T;T⁻¹])) = _
    rw [smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hJ : skeinClass k b (skeinJones k D) = ∑ B, Ψ (Finsupp.single (stateMatching hD B).reflect
      (s * w B)) := by
    rw [← map_sum, ← hnb]
    exact map_finsuppSum (skeinClass k b) _ _
  rw [hJ, TraceGroup.eulerCharacteristic]
  have hlayer : ∀ r : ℤ, ∑ i, TraceGroup.universalTrace (((D.gradedBracket k hD).X r).X i) (𝟙 _) =
      ∑ B : D.Layer r, TraceGroup.universalTrace
        (⟨⟨stateSmoothing hD B.1⟩, r + D.numPositive - D.numNegative⟩ : GradedDottedCob
            k b) (𝟙 _) :=
    fun r => rfl
  simp only [hlayer, Finset.smul_sum]
  let deg : Finset (Fin D.numCrossings) → ℤ := fun B => (B.card : ℤ) - D.numNegative
  let g : ℤ → Finset (Fin D.numCrossings) → TraceGroup (GradedDottedCob k b) := fun r B =>
    (-1 : ℤˣ) ^ r • TraceGroup.universalTrace
      (⟨⟨stateSmoothing hD B⟩, r + D.numPositive - D.numNegative⟩ : GradedDottedCob k b) (𝟙 _)
  have hsub : ∀ r, ∑ B : D.Layer r, g r B.1 = ∑ B with deg B = r, g r B := fun r =>
    (Finset.sum_subtype (p := fun B => deg B = r) _ (fun B => by simp) _).symm
  show (∑ᶠ r : ℤ, ∑ B : D.Layer r, g r B.1) = _
  rw [finsum_congr hsub, finsum_eq_sum_of_support_subset _
    (s := Finset.univ.image deg) fun r hr => ?_]
  swap
  · simp only [Function.mem_support, Finset.coe_image, Set.mem_image] at hr ⊢
    obtain ⟨B, hB, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    exact ⟨B, Finset.mem_coe.2 (Finset.mem_univ B), (Finset.mem_filter.1 hB).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := deg)
    fun B _ => Finset.mem_image_of_mem deg (Finset.mem_univ B)]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun B hB => ?_
  obtain rfl : deg B = r := (Finset.mem_filter.1 hB).2
  have hsign : ((((-1 : ℤˣ) ^ deg B : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) =
      (-1) ^ D.numNegative * (-1) ^ B.card := by
    rw [show ((-1 : ℤˣ) ^ deg B) = (-1) ^ D.numNegative * (-1) ^ B.card by
      rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Int.units_inv_eq_self, mul_comm]]
    push_cast
    ring
  have hcirc : Fintype.card (stateSmoothing hD B).Circle = D.stateCircles B := by
    show Fintype.card ({S // S ∈ D.circleSet B} ⊕ Fin D.numFreeCircles) = _
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    rfl
  have hφ : φ (s * w B) = (((((-1 : ℤˣ) ^ deg B : ℤˣ) : ℤ)) : k[T;T⁻¹]) *
      ((T 1 + T (-1)) ^ D.stateCircles B * T (deg B + D.numPositive - D.numNegative)) := by
    have h : s * w B = ((((-1 : ℤˣ) ^ deg B : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) *
        ((T 1 + T (-1)) ^ D.stateCircles B * T (-(deg B + D.numPositive - D.numNegative))) := by
      rw [hsign, show -(deg B + D.numPositive - D.numNegative) =
        2 * (D.numNegative : ℤ) - D.numPositive + -(B.card : ℤ) by simp only [deg]; omega, T_add]
      simp only [s, w]
      ring
    show AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom k) (invert (s * w B)) = _
    rw [h]
    have hT : ∀ m : ℤ, AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom k) (T m) = T m := fun m => by
      simp [T, -single_eq_C_mul_T]
    simp only [map_mul, map_pow, map_add, map_intCast, invert_T, neg_neg, hT]
    rw [add_comm (T (-1) : k[T;T⁻¹])]
  show g (deg B) B = _
  rw [show Ψ (Finsupp.single (stateMatching hD B).reflect (s * w B)) =
      skeinClass k b (Finsupp.single (stateMatching hD B).reflect (φ (s * w B))) from
    Finsupp.liftAddHom_apply_single _ _ _]
  simp only [g, universalTrace_id_eq_skeinClass, hcirc, hφ]
  rw [← zsmul_eq_mul, Units.smul_def, ← map_zsmul, Finsupp.smul_single]
  rfl

end Canon.VirtualTangleDiagram

namespace Canon.BarNatan

open CategoryTheory

/-- The skein module is the trace group of the graded category, and there the Euler
characteristic of the graded bracket is the Jones polynomial. -/
theorem skeinClass_bijective_and_eulerCharacteristic (k : Type*) [CommRing k] (b : ℕ) :
    Function.Bijective (skeinClass k b) ∧
      ∀ (D : VirtualTangleDiagram b) (hD : D.IsPlanar),
        TraceGroup.eulerCharacteristic (D.gradedBracket k hD) = skeinClass k b (skeinJones k D) :=
  ⟨skeinClass_bijective, fun D hD => D.eulerCharacteristic_gradedBracket hD⟩

end Canon.BarNatan
