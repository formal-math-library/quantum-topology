import Canon.Other.Proofs.FiniteType.Associator.Series
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Hexagon
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.PhiPentagon
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Series
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Truncation

/-!
# The series of Knizhnik and Zamolodchikov is a Drinfeld series

The relations of the associator are checked in the operator algebras of the series modulo degree
`n`, where the series becomes the ratio of the normalised solutions of the KZ equation.
-/

noncomputable section

namespace Canon.FiniteType

open GradedCompletion NilpotentODE HorizontalChordAlgebra
open scoped Real

/-- One over `2πi`. -/
def kzScale : ℂ := (2 * π * Complex.I)⁻¹

section Truncated

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {A : Type*} [Ring A]
  [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {n : ℕ} {π' : gradedCompletion 𝒜 →ₐ[ℂ] 𝔸}

/-- The image of the series without constant term under a truncation. -/
def truncatedSpace (π' : gradedCompletion 𝒜 →ₐ[ℂ] 𝔸) :
    Submodule ℂ 𝔸 :=
  (degreeGE 1 : Submodule ℂ (gradedCompletion 𝒜)).map π'.toLinearMap

omit [CompleteSpace 𝔸] in
theorem mem_truncatedSpace {x : gradedCompletion 𝒜} (hx : component 0 x = 0) :
    π' x ∈ truncatedSpace π' :=
  ⟨x, mem_degreeGE_one.2 hx, rfl⟩

variable (hπ : ∀ z, z ∈ degreeGE n → π' z = 0)
include hπ

omit [CompleteSpace 𝔸] in
theorem isNilpotentSpace_truncatedSpace : IsNilpotentSpace (truncatedSpace π') n := by
  refine ⟨?_, map_degreeGE_one_pow_eq_bot hπ⟩
  rw [truncatedSpace, ← Submodule.map_mul]
  refine Submodule.map_mono (Submodule.mul_le.2 fun x hx y hy => ?_)
  exact fun j hj => mul_mem_degreeGE hx hy j (hj.trans one_lt_two)

theorem map_subst_kzSeries (v : Fin 2 → gradedCompletion 𝒜) (hv : ∀ i, component 0 (v i) = 0) :
    π' (FreeSeries.subst v hv kzSeries) = phi (kzScale • π' (v 0)) (kzScale • π' (v 1)) := by
  rw [map_subst_eq_sum hπ, KZ.phi_eq_sum (isNilpotentSpace_truncatedSpace hπ)
    (Submodule.smul_mem _ _ (mem_truncatedSpace (hv 0)))
    (Submodule.smul_mem _ _ (mem_truncatedSpace (hv 1)))]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f _ => ?_
  have hpow : ∀ (k : ℕ) (a : Fin k → _),
      (List.ofFn fun i => kzScale • (a i : 𝔸)).prod = kzScale ^ k • (List.ofFn a).prod := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a
      rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, smul_mul_smul_comm,
        pow_succ']
  have hf : (fun i => ![kzScale • π' (v 0), kzScale • π' (v 1)] (f i)) =
      fun i => kzScale • π' (v (f i)) := funext fun i => by
    generalize f i = j; fin_cases j <;> rfl
  rw [kzSeries, FreeSeries.coeff_ofCoeff, hf, hpow k fun i => π' (v (f i)), smul_smul,
    List.length_ofFn, kzScale, inv_pow, div_eq_mul_inv]

omit hπ [CompleteSpace 𝔸] in
theorem map_expHalf {k : ℕ} {π'' : gradedCompletion (degree ℂ k) →ₐ[ℂ] 𝔸}
    (h'' : ∀ z, z ∈ degreeGE n → π'' z = 0) (t : gradedCompletion (degree ℂ k))
    (ht : component 0 t = 0) :
    π'' (expHalf t ht) = NormedSpace.exp ((1 / 2 : ℂ) • π'' t) := by
  rw [expHalf, map_exp h'', map_smul]
  simp

end Truncated

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

omit [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
theorem eq_of_forall_truncation {m : ℕ} {x y : gradedCompletion (degree ℂ m)}
    (h : ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (n : ℕ)
      (π' : gradedCompletion (degree ℂ m) →ₐ[ℂ] 𝔸),
      (∀ z, z ∈ degreeGE n → π' z = 0) → π' x = π' y) : x = y := by
  refine GradedCompletion.ext fun k => ?_
  obtain ⟨N, π', hπ'⟩ := exists_truncation (degree ℂ m) (k + 1)
  refine (hπ' x y).1 (h (k + 1) π' fun z hz => ?_) k k.lt_succ_self
  rw [← map_zero π', hπ']
  exact fun j hj => by rw [hz j hj, map_zero]

theorem strandMapSeries_chordSeries {m n : ℕ} (f : Fin n → Option (Fin m)) {i j : Fin m}
    (h : i ≠ j) :
    strandMapSeries f (chordSeries (R := ℂ) i j) =
      ∑ a with f a = some i, ∑ b with f b = some j, chordSeries a b := by
  refine GradedCompletion.ext fun k => ?_
  simp only [strandMapSeries, component_map, chordSeries, component_of, map_sum]
  split_ifs <;> simp [blockChord, h]

theorem strandMapSeries_mem_degreeGE {m n k : ℕ} (f : Fin n → Option (Fin m))
    {z : gradedCompletion (degree ℂ m)} (hz : z ∈ degreeGE k) :
    strandMapSeries f z ∈ degreeGE k := fun j hj => by
  rw [strandMapSeries, component_map, hz j hj, map_zero]

theorem component_zero_chordSeries {m : ℕ} (i j : Fin m) :
    component 0 (chordSeries (R := ℂ) i j) = 0 := by simp [chordSeries]

theorem map_strandMapSeries_onThreeStrands {m n : ℕ}
    {π' : gradedCompletion (degree ℂ m) →ₐ[ℂ] 𝔸}
    (hπ : ∀ z, z ∈ degreeGE n → π' z = 0) (f : Fin m → Option (Fin 3)) :
    π' (strandMapSeries f (onThreeStrands kzSeries)) =
      phi (kzScale • π' (strandMapSeries f (chordSeries 0 1)))
        (kzScale • π' (strandMapSeries f (chordSeries 1 2))) :=
  map_subst_kzSeries (π' := π'.comp (strandMapSeries f))
    (fun _ hz => hπ _ (strandMapSeries_mem_degreeGE f hz)) _ _

/-- The scaled images of the chords under a truncation. -/
def truncatedChord {m : ℕ}
    (π' : gradedCompletion (degree ℂ m) →ₐ[ℂ] 𝔸) (i j : Fin m) : 𝔸 :=
  kzScale • π' (chordSeries i j)

omit [CompleteSpace 𝔸] in
theorem isInfinitesimalBraidFamily_truncatedChord {m : ℕ}
    (π' : gradedCompletion (degree ℂ m) →ₐ[ℂ] 𝔸) :
    IsInfinitesimalBraidFamily (truncatedChord π') where
  symm i j := by
    simp only [truncatedChord]
    congr 2
    refine GradedCompletion.ext fun k => ?_
    simp [chordSeries, component_of, chord_comm i j]
  diag i := by
    have : chordSeries (R := ℂ) i i = 0 :=
      GradedCompletion.ext fun k => by simp [chordSeries, component_of]
    simp only [truncatedChord, this, map_zero, smul_zero]
  disjoint {i j k l} _ _ hik hil hjk hjl := by
    refine ((Commute.map ?_ π').smul_left _).smul_right _
    refine GradedCompletion.ext fun d => ?_
    simp only [component_mul, chordSeries, component_of]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp [(commute_chord (R := ℂ) hik hil hjk hjl).eq]
  fourTerm {i j k} _ hik hjk := by
    simp only [truncatedChord, ← smul_add, ← map_add]
    refine ((Commute.map ?_ π').smul_left _).smul_right _
    refine GradedCompletion.ext fun d => ?_
    simp only [component_mul, map_add, chordSeries, component_of]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp [(commute_chord_add (R := ℂ) hik hjk).eq]

omit [CompleteSpace 𝔸] in
/-- The strand map of a truncated chord is the sum over its lifts. -/
theorem map_strandMapSeries_chordSeries {m : ℕ}
    (π' : gradedCompletion (degree ℂ m) →ₐ[ℂ] 𝔸)
    (f : Fin m → Option (Fin 3)) {i j : Fin 3} (h : i ≠ j) :
    kzScale • π' (strandMapSeries f (chordSeries i j)) =
      ∑ a with f a = some i, ∑ b with f b = some j, truncatedChord π' a b := by
  simp only [strandMapSeries_chordSeries f h, map_sum, Finset.smul_sum, truncatedChord]

theorem map_onThreeStrands {n : ℕ}
    {π' : gradedCompletion (degree ℂ 3) →ₐ[ℂ] 𝔸}
    (hπ : ∀ z, z ∈ degreeGE n → π' z = 0) :
    π' (onThreeStrands kzSeries) = phi (truncatedChord π' 0 1) (truncatedChord π' 1 2) :=
  map_subst_kzSeries hπ _ _

theorem map_skew {n : ℕ}
    {π' : gradedCompletion (degree ℂ 3) →ₐ[ℂ] 𝔸}
    (hπ : ∀ z, z ∈ degreeGE n → π' z = 0) :
    π' (strandMapSeries ![some 2, some 1, some 0] (onThreeStrands kzSeries)) =
      phi (truncatedChord π' 1 2) (truncatedChord π' 0 1) := by
  rw [map_strandMapSeries_onThreeStrands hπ,
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide)]
  have hs := (isInfinitesimalBraidFamily_truncatedChord π').symm
  simp [Finset.sum_filter, Fin.sum_univ_three, hs (2 : Fin 3) 1, hs (1 : Fin 3) 0]

theorem pentagon_kzSeries :
    pentagonLeft (onThreeStrands kzSeries) = pentagonRight (onThreeStrands kzSeries) := by
  refine eq_of_forall_truncation fun {𝔸} _ _ _ n π' hπ => ?_
  have hT := isInfinitesimalBraidFamily_truncatedChord π'
  simp only [pentagonLeft, pentagonRight, map_mul,
    map_strandMapSeries_onThreeStrands hπ]
  rw [map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide)]
  simpa [Finset.sum_filter, Fin.sum_univ_four] using
    (phi_pentagon (isNilpotentSpace_truncatedSpace hπ) hT fun i j =>
      Submodule.smul_mem _ _ (mem_truncatedSpace (component_zero_chordSeries i j))).symm

theorem hexagon_kzSeries :
    hexagonLeft (onThreeStrands kzSeries) = hexagonRight (onThreeStrands kzSeries) := by
  refine eq_of_forall_truncation fun {𝔸} _ _ _ n π' hπ => ?_
  have hT := isInfinitesimalBraidFamily_truncatedChord π'
  have h := isNilpotentSpace_truncatedSpace hπ
  have hmem : ∀ i j, truncatedChord π' i j ∈ truncatedSpace π' := fun i j =>
    Submodule.smul_mem _ _ (mem_truncatedSpace (component_zero_chordSeries i j))
  set a := truncatedChord π' 0 1 with ha
  set b := truncatedChord π' 1 2 with hb
  set c := truncatedChord π' 0 2 with hc
  have hexp : ∀ i j : Fin 3, π' (expHalf (chordSeries i j) (component_zero_chordSeries i j)) =
      NormedSpace.exp ((π * Complex.I) • truncatedChord π' i j) := fun i j => by
    rw [map_expHalf hπ, truncatedChord, smul_smul, kzScale]
    congr 2
    field_simp
  have hexp2 : π' (expHalf (chordSeries 0 1 + chordSeries 0 2) (by simp [chordSeries])) =
      NormedSpace.exp ((π * Complex.I) • (a + c)) := by
    rw [map_expHalf hπ, map_add, ha, hc, truncatedChord, truncatedChord, ← smul_add (kzScale),
      smul_smul, kzScale]
    congr 2
    field_simp
  simp only [hexagonLeft, hexagonRight, map_mul, hexp, hexp2,
    map_strandMapSeries_onThreeStrands hπ, map_onThreeStrands hπ]
  rw [map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide),
    map_strandMapSeries_chordSeries π' _ (by decide)]
  simp [Finset.sum_filter, Fin.sum_univ_three, hT.symm (1 : Fin 3) 0, hT.symm (2 : Fin 3) 0,
    ← ha, ← hb, ← hc]
  -- `a + b + c` is central
  have hSa : Commute (a + b + c) a := by
    have h1 := hT.fourTerm (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    simpa [add_assoc, add_comm b c] using ((Commute.refl a).add_right h1).symm
  have hSb : Commute (a + b + c) b := by
    have h1 := hT.fourTerm (i := (1 : Fin 3)) (j := 2) (k := 0) (by decide) (by decide) (by decide)
    rw [hT.symm (1 : Fin 3) 0, hT.symm (2 : Fin 3) 0] at h1
    simpa [add_comm a b, add_assoc] using ((Commute.refl b).add_right h1).symm
  simpa [smul_add] using phi_hexagon_of_commute h (hmem _ _) (hmem _ _) (hmem _ _) hSa hSb

theorem isDrinfeldSeries_kzSeries : IsDrinfeldSeries kzSeries := by
  refine ⟨isGroupLike_kzSeries, ?_, ?_, pentagon_kzSeries,
    hexagon_kzSeries⟩ <;>
  · refine eq_of_forall_truncation fun {𝔸} _ _ _ n π' hπ => ?_
    rw [map_mul, map_one, map_skew hπ, map_onThreeStrands hπ]
    refine phi_swap_mul_phi (isNilpotentSpace_truncatedSpace hπ) ?_ ?_ <;>
      exact Submodule.smul_mem _ _ (mem_truncatedSpace (component_zero_chordSeries _ _))

end Canon.FiniteType
