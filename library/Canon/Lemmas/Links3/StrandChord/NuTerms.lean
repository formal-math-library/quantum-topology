/-
The first terms of the element `ν` for the Knizhnik–Zamolodchikov associator.
-/
import Canon.Lemmas.Links3.StrandChord.LieWeight
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Lemmas.StrandChord.ZigzagUnit

/-!
# The first terms of `ν`

* `Published3.component_zigzag_kzAssociator`: the first terms of the zigzag of the
  Knizhnik–Zamolodchikov associator.
* `Published3.component_inverse_zigzag_kzAssociator`: the first terms of its inverse `ν`.
* `Published3.strandLieWeight_crossed`: the weight of two crossed chords on a strand.
-/

namespace Published3

open StrandChord StrandChord.Diagram CompletedChordAlgebra
open scoped TensorProduct

/-- The zigzag of the Knizhnik–Zamolodchikov associator has no term of degree one, and its term of
degree two is a multiple of the difference of two crossed chords and two separate chords. -/
theorem component_zigzag_kzAssociator :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) 1 (zigzag ℂ kzAssociator) = 0 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) 2 (zigzag ℂ kzAssociator) =
        (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) -
          ChordAlgebra.of ℂ (Fin 1) (chord 0 0) ^ 2) := by
  have h : kzAssociator = KZAssociator.kzPhi
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) := by
    unfold kzAssociator evalChords
    exact KZAssociator.map_lift_phi
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
      (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) _
  have e1 : (chord (0 : Fin 3) 1 * chord 1 2).glue ![((0 : Fin 1), 2), (0, 1), (0, 0)]
      ![false, true, false] = ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))} := by decide +kernel
  have e2 : (chord (1 : Fin 3) 2 * chord 0 1).glue ![((0 : Fin 1), 2), (0, 1), (0, 0)]
      ![false, true, false] = chord 0 0 ^ 2 := by
    rw [pow_two]
    decide +kernel
  have e3 : (chord (0 : Fin 3) 1 * chord 1 2).glueSign ![false, true, false] = 1 := by
    decide +kernel
  have e4 : (chord (1 : Fin 3) 2 * chord 0 1).glueSign ![false, true, false] = 1 := by
    decide +kernel
  constructor
  · rw [zigzag, component_glue, h, KZAssociator.component_one_kzPhi, map_zero]
  · rw [zigzag, component_glue, h, ChordAlgebra.chordPart, ChordAlgebra.chordPart,
      component_two_kzPhi_smul, neg_pi_sq_div_six_mul_inv_sq, map_smul, map_sub, ← map_mul,
      ← map_mul, ChordAlgebra.glue_of ℂ (by decide), ChordAlgebra.glue_of ℂ (by decide), e1, e2, e3,
      e4, one_smul, one_smul, map_pow]

/-- The element `ν` of the Knizhnik–Zamolodchikov associator has no term of degree one, and its term
of degree two is a multiple of the difference of two separate chords and two crossed chords. -/
theorem component_inverse_zigzag_kzAssociator :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) 1
        (Ring.inverse (zigzag ℂ kzAssociator)) = 0 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) 2
        (Ring.inverse (zigzag ℂ kzAssociator)) =
      (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 1) (chord 0 0) ^ 2 -
        ChordAlgebra.of ℂ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) := by
  have h := kzAssociator_isAssociator
  obtain ⟨h1, h2⟩ := component_zigzag_kzAssociator
  have hm := Ring.mul_inverse_cancel _ (isUnit_zigzag h)
  have m1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) 1) hm
  have m2 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) 2) hm
  rw [GradedCompletion.component_mul, GradedCompletion.component_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at m1 m2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, component_zero_zigzag h, h1, one_mul,
    zero_mul, zero_add, add_zero, Nat.sub_zero, one_ne_zero, OfNat.ofNat_ne_zero, if_false] at m1 m2
  refine ⟨m1, ?_⟩
  rw [h2, Nat.sub_self, component_zero_inverse_zigzag h, mul_one] at m2
  rw [eq_neg_of_add_eq_zero_left m2, ← smul_neg, neg_sub]

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L} {hB : B.lieInvariant L}
  {b : Module.Basis κ K L} {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0}

/-- The weights of one chord and of two crossed chords on one strand, in the enveloping algebra. -/
theorem strandLieWeight_crossed :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1)
        (strandLieWeight B hB b hb (Fin 1) (ChordAlgebra.of K (Fin 1) (chord 0 0) ^ 2 -
          ChordAlgebra.of K (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}))) =
      (∑ k, UniversalEnvelopingAlgebra.ι K (b k) * UniversalEnvelopingAlgebra.ι K (b k)) ^ 2 -
        ∑ k, ∑ j, UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b k) *
          UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b k) := by
  have hs (a : UniversalEnvelopingAlgebra K L) : PiTensorProduct.subsingletonEquiv (0 : Fin 1)
      (PiTensorProduct.singleAlgHom (R := K) (A := fun _ => UniversalEnvelopingAlgebra K L) 0 a) =
        a :=
    (PiTensorProduct.subsingletonEquiv_apply_tprod _ _).trans
      (by rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same])
  have hv : Raw.IsValid ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))) := by
    decide
  have hn : ∀ p ∈ Raw.points ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))),
      p.2 < 4 := by decide
  have hv' : Raw.IsValid (insert s((0, 1), (0, 3)) ∅ : Finset (Sym2 (Fin 1 × ℕ))) := by decide
  have hc : strandLieWeight B hB b hb (Fin 1)
      (ChordAlgebra.of K (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) =
        ∑ k, ∑ j, PiTensorProduct.singleAlgHom (0 : Fin 1) (UniversalEnvelopingAlgebra.ι K (b j) *
          UniversalEnvelopingAlgebra.ι K (b k) * UniversalEnvelopingAlgebra.ι K (b j) *
            UniversalEnvelopingAlgebra.ι K (b k)) := by
    rw [strandLieWeight_of, strandLieWeight.value_eq_stateSum,
      strandLieWeight.stateSum_ofRaw _ hv (n := fun _ => 4) hn,
      strandLieWeight.stateSum_insert _ hv (by decide)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← insert_empty_eq, strandLieWeight.stateSum_insert _ hv' (Finset.notMem_empty _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [strandLieWeight.stateSum_empty, strandLieWeight.word, PiTensorProduct.singleAlgHom_apply]
    refine congrArg _ (funext fun x => ?_)
    obtain rfl := Subsingleton.elim x 0
    simp [strandLieWeight.put, List.range_succ, mul_assoc]
  rw [map_sub, map_pow, hc, strandLieWeight_chord]
  simp only [← map_mul, ← map_sum]
  rw [← map_pow, map_sub, hs, hs]

end Published3
