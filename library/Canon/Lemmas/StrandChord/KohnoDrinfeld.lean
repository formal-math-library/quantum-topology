/-
The elements of the completed algebra of horizontal chord diagrams that define the
Kohno–Drinfeld representation of the braid groups.
-/
import Canon.Lemmas.Braid.LiftMonoid
import Canon.Lemmas.StrandChord.Horizontal
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.ChordSumBelow
import Canon.Lemmas.StrandChord.KZLowDegree
import Canon.StrandChord.KZAssociator
import Mathlib.Algebra.SkewMonoidAlgebra.Basic

/-!
# The Knizhnik–Zamolodchikov associator at horizontal chords

The Knizhnik–Zamolodchikov associator `Φ(A, B)` is evaluated at two combinations `A`, `B` of
chords between different strands, in the completed algebra of horizontal chord diagrams.  For
the generator `σ i` of the braid group on `n` strands, `Φ_i` is the value at the sum of the
chords from the strands before `i` to the strand `i` and the chord between the strands `i` and
`i + 1`.  In the completed algebra of all chord diagrams, `Φ_i` is the associator with its first
strand replaced by the strands before `i`, and `Φ_i⁻¹ exp(Ω_{i,i+1} / 2) s_i(Φ_i)` is the first
component of the image of `σ i` under the braid group representation of the associator.  Hence
the pairs of these elements with the transpositions `s_i` satisfy the relations of the braid
group in the crossed product of the completed algebra of horizontal chord diagrams with the
symmetric group.

## Main definitions

* `StrandChord.KohnoDrinfeld.phi a b`: the value `Φ(a, b)`.
* `StrandChord.KohnoDrinfeld.phiAt n i`: the element `Φ_i`.

## Main results

* `StrandChord.KohnoDrinfeld.toCompleted_phiAt`: `Φ_i` is a cabling of the associator.
* `StrandChord.KohnoDrinfeld.toCompleted_conj_eq`: the first component of the image of `σ i`.
* `StrandChord.KohnoDrinfeld.isUnit_single`, `single_comm`, `single_braid`: the relations of
  the braid group in the crossed product.
-/

namespace StrandChord

open CompletedChordAlgebra Braid BraidGroup SemidirectProduct

/-- The Knizhnik–Zamolodchikov associator is the ratio of the two normalised solutions at the
chords `u₁₂ / (2 π i)` and `u₂₃ / (2 π i)`. -/
theorem kzAssociator_eq_kzPhi_chordPart :
    kzAssociator =
      KZAssociator.kzPhi
        (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
        (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) := by
  unfold kzAssociator evalChords
  exact KZAssociator.map_lift_phi
    (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (0 : Fin 3) 1)
    (ChordAlgebra.chordPart ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ 1 2) _

/-- The Knizhnik–Zamolodchikov associator is an associator. -/
theorem kzAssociator_isAssociator : IsAssociator ℂ kzAssociator :=
  kzAssociator_eq_kzPhi_chordPart ▸ isAssociator_kzPhi_chordPart_of (by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [Complex.I_ne_zero])

namespace ChordAlgebra

/-- On finitely many strands the parts of the algebra of horizontal chord diagrams over the
complex numbers are finite-dimensional. -/
instance finiteDimensional_horizontalPart (ι : Type*) [DecidableEq ι] [Finite ι] (d : ℕ) :
    FiniteDimensional ℂ (horizontalPart ℂ ι d) :=
  Submodule.finiteDimensional_of_le (horizontalPart_le_degreePart ℂ ι d)

end ChordAlgebra

namespace KohnoDrinfeld

/-- The strand `i` among `n` strands, for the index `i` of an Artin generator: the left one of
the two strands that `σ i` crosses. -/
def left (n : ℕ) (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

/-- The strand `i + 1` among `n` strands, for the index `i` of an Artin generator: the right
one of the two strands that `σ i` crosses. -/
def right (n : ℕ) (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

/-- The two strands that a generator crosses are different. -/
theorem left_ne_right (n : ℕ) (i : Fin (n - 1)) : left n i ≠ right n i := by
  intro h
  have := congrArg Fin.val h
  simp only [left, right] at this
  omega

/-- The transposition of the two strands that a generator crosses. -/
theorem adjSwap_eq (n : ℕ) (i : Fin (n - 1)) :
    adjSwap n i = Equiv.swap (left n i) (right n i) := rfl

/-- The chord `Ω_{i,i+1}` between the two strands that the generator `σ i` crosses, as an
element of degree one of the algebra of horizontal chord diagrams on `n` strands. -/
noncomputable def chord (n : ℕ) (i : Fin (n - 1)) : ChordAlgebra.horizontalPart ℂ (Fin n) 1 :=
  ⟨ChordAlgebra.of ℂ (Fin n) (Diagram.chord (left n i) (right n i)),
    ChordAlgebra.of_chord_mem_horizontalPart ℂ (left_ne_right n i)⟩

/-- The sum of the chords from the strands before a strand to this strand is horizontal of
degree one. -/
theorem chordSum_mem_horizontalPart {n : ℕ} (j : Fin n) :
    ChordAlgebra.chordSum ℂ j ∈ ChordAlgebra.horizontalPart ℂ (Fin n) 1 :=
  Submodule.sum_mem _ fun _ ha =>
    ChordAlgebra.of_chord_mem_horizontalPart ℂ (ne_of_lt (Finset.mem_filter.mp ha).2)

/-- The sum `Ω_{1…i-1,i}` of the chords from the strands before the strand `i` to the strand
`i`, as an element of degree one of the algebra of horizontal chord diagrams on `n` strands. -/
noncomputable def fan (n : ℕ) (i : Fin (n - 1)) : ChordAlgebra.horizontalPart ℂ (Fin n) 1 :=
  ⟨ChordAlgebra.chordSum ℂ (left n i), chordSum_mem_horizontalPart (left n i)⟩

section Associator

variable {ι : Type*} [DecidableEq ι]

/-- The value `Φ(a, b)` of the Knizhnik–Zamolodchikov associator at two elements `a`, `b` of
degree one of the algebra of horizontal chord diagrams: the series `KZ.phi` in two noncommuting
variables with `a / (2 π i)` and `b / (2 π i)` put for the variables, an element of the
completed algebra of horizontal chord diagrams. -/
noncomputable def phi (a b : ChordAlgebra.horizontalPart ℂ ι 1) :
    CompletedHorizontalAlgebra ℂ ι :=
  GradedCompletion.map
    (FreeAlgebra.lift ℂ ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (a : ChordAlgebra ℂ ι),
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (b : ChordAlgebra ℂ ι)])
    (FreeAlgebra.lift_mem_of_mem_gradedPart fun x => by
      fin_cases x
      · exact Submodule.smul_mem _ _ a.2
      · exact Submodule.smul_mem _ _ b.2)
    KZ.phi

/-- The element `Φ_i = Φ(Ω_{1…i-1,i}, Ω_{i,i+1})` of the completed algebra of horizontal chord
diagrams on `n` strands, for the index `i` of an Artin generator: the Knizhnik–Zamolodchikov
associator at the sum of the chords from the strands before `i` to the strand `i` and the chord
between the strands `i` and `i + 1`. -/
noncomputable def phiAt (n : ℕ) (i : Fin (n - 1)) : CompletedHorizontalAlgebra ℂ (Fin n) :=
  phi (fan n i) (chord n i)

/-- The value of the associator is the ratio of the two normalised solutions at the scaled
elements. -/
theorem phi_eq_kzPhi (a b : ChordAlgebra.horizontalPart ℂ ι 1) :
    phi a b =
      KZAssociator.kzPhi ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • a)
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • b) :=
  KZAssociator.map_lift_phi ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • a)
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • b) _

/-- The value of the associator begins with `1`. -/
theorem component_zero_phi (a b : ChordAlgebra.horizontalPart ℂ ι 1) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ ι) 0 (phi a b) = 1 := by
  rw [phi_eq_kzPhi, KZAssociator.component_zero_kzPhi]

/-- The strands before the strand `i` lie over the first strand of the associator. -/
theorem filter_cab_zero (n : ℕ) (i : Fin (n - 1)) :
    Finset.univ.filter (fun a : Fin n => BraidRep.cab n i.val a = some 0) =
      Finset.univ.filter (· < left n i) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold BraidRep.cab left
  rw [Fin.lt_def]
  split_ifs <;> simp_all

/-- The strand `i` is the only one over the second strand of the associator. -/
theorem filter_cab_one (n : ℕ) (i : Fin (n - 1)) :
    Finset.univ.filter (fun a : Fin n => BraidRep.cab n i.val a = some 1) = {left n i} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  unfold BraidRep.cab left
  rw [Fin.ext_iff]
  split_ifs <;> simp_all
  omega

/-- The strand `i + 1` is the only one over the third strand of the associator. -/
theorem filter_cab_two (n : ℕ) (i : Fin (n - 1)) :
    Finset.univ.filter (fun a : Fin n => BraidRep.cab n i.val a = some 2) = {right n i} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  unfold BraidRep.cab right
  rw [Fin.ext_iff]
  split_ifs <;> simp_all
  omega

/-- The strand `i` is the only one over the first strand of the pair. -/
theorem filter_pair_zero (n : ℕ) (i : Fin (n - 1)) :
    Finset.univ.filter (fun a : Fin n => BraidRep.pair n i.val a = some 0) = {left n i} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  unfold BraidRep.pair left
  rw [Fin.ext_iff]
  split_ifs <;> simp_all

/-- The strand `i + 1` is the only one over the second strand of the pair. -/
theorem filter_pair_one (n : ℕ) (i : Fin (n - 1)) :
    Finset.univ.filter (fun a : Fin n => BraidRep.pair n i.val a = some 1) = {right n i} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  unfold BraidRep.pair right
  rw [Fin.ext_iff]
  split_ifs <;> simp_all

/-- In the completed algebra of all chord diagrams, `Φ_i` is the Knizhnik–Zamolodchikov
associator with its first strand replaced by the strands before `i` and its other two strands
placed on the strands `i` and `i + 1`. -/
theorem toCompleted_phiAt (n : ℕ) (i : Fin (n - 1)) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (phiAt n i) =
      pull ℂ (BraidRep.cab n i.val) kzAssociator := by
  refine GradedCompletion.ext fun d => ?_
  unfold phiAt phi kzAssociator evalChords CompletedChordAlgebra.pull
  rw [CompletedHorizontalAlgebra.component_toCompleted, GradedCompletion.component_map,
    GradedCompletion.component_map, GradedCompletion.component_map]
  have key : (ChordAlgebra.pull ℂ (BraidRep.cab n i.val)).comp
      (FreeAlgebra.lift ℂ ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1),
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)]) =
      FreeAlgebra.lift ℂ ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ((fan n i : ChordAlgebra.horizontalPart ℂ (Fin n) 1) : ChordAlgebra ℂ (Fin n)),
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ((chord n i : ChordAlgebra.horizontalPart ℂ (Fin n) 1) : ChordAlgebra ℂ (Fin n))] := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
    fin_cases x
    · show ChordAlgebra.pull ℂ _ ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) = _ • ChordAlgebra.chordSum ℂ (left n i)
      rw [map_smul, ChordAlgebra.pull_of_chord ℂ _ (by decide), filter_cab_zero, filter_cab_one]
      unfold ChordAlgebra.chordSum
      congr 1
      exact Finset.sum_congr rfl fun a _ => Finset.sum_singleton _ _
    · show ChordAlgebra.pull ℂ _ ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)) =
          _ • ChordAlgebra.of ℂ (Fin n) (Diagram.chord (left n i) (right n i))
      rw [map_smul, ChordAlgebra.pull_of_chord ℂ _ (by decide), filter_cab_one, filter_cab_two,
        Finset.sum_singleton, Finset.sum_singleton]
  exact (DFunLike.congr_fun key _).symm

/-- The image of half the chord between the strands `i` and `i + 1` under the inclusion. -/
theorem toCompleted_half_chord (n : ℕ) (i : Fin (n - 1)) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n)
        ((2 : ℂ)⁻¹ • GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
          (chord n i)) =
      halfChord ℂ (left n i) (right n i) := by
  refine GradedCompletion.ext fun d => ?_
  rw [CompletedHorizontalAlgebra.component_toCompleted, map_smul,
    GradedCompletion.component_ofHomogeneous, component_halfChord]
  have h2 : algebraMap ℚ ℂ 2⁻¹ = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  rw [h2]
  split_ifs
  · rfl
  · rw [smul_zero]

/-- The first component of the image of the generator `σ i` under the braid group
representation of the Knizhnik–Zamolodchikov associator is `Φ_i⁻¹ exp(Ω_{i,i+1} / 2) s_i(Φ_i)`,
an element of the completed algebra of horizontal chord diagrams. -/
theorem toCompleted_conj_eq (n : ℕ) (i : Fin (n - 1)) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n)
        (Ring.inverse (phiAt n i) *
          GradedCompletion.exp ((2 : ℂ)⁻¹ •
            GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
              (chord n i)) *
          (adjSwap n i • phiAt n i)) =
      (BraidRep.gen kzAssociator_isAssociator.unit (rMatrix ℂ (0 : Fin 2) 1) n i).left.val := by
  have hR : pullU ℂ (BraidRep.pair n i.val) (rMatrix ℂ (0 : Fin 2) 1) =
      rMatrix ℂ (left n i) (right n i) :=
    pullU_rMatrix_of_filter ℂ _ (by decide) (filter_pair_zero n i) (filter_pair_one n i)
  have hL : (BraidRep.gen kzAssociator_isAssociator.unit (rMatrix ℂ (0 : Fin 2) 1) n i).left =
      (pullU ℂ (BraidRep.cab n i.val) kzAssociator_isAssociator.unit)⁻¹ *
        rMatrix ℂ (left n i) (right n i) *
        permAut ℂ (Fin n) (adjSwap n i)
          (pullU ℂ (BraidRep.cab n i.val) kzAssociator_isAssociator.unit) := by
    unfold BraidRep.gen
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
      map_one, one_mul, mul_one, inv_one, MulAut.one_apply, hR]
  have h0 : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0
      (phiAt n i) = 1 := component_zero_phi _ _
  rw [hL, Units.val_mul, Units.val_mul, map_mul, map_mul]
  congr 1
  · congr 1
    · unfold CompletedHorizontalAlgebra.toCompleted
      rw [KZAssociator.map_inverse _ _ h0]
      show Ring.inverse (CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (phiAt n i)) = _
      rw [toCompleted_phiAt]
      exact Ring.inverse_unit (pullU ℂ (BraidRep.cab n i.val) kzAssociator_isAssociator.unit)
    · unfold CompletedHorizontalAlgebra.toCompleted
      rw [GradedCompletion.map_exp]
      show GradedCompletion.exp (CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) _) = _
      rw [toCompleted_half_chord]
      rfl
  · rw [CompletedHorizontalAlgebra.toCompleted_smul, toCompleted_phiAt]
    rfl

end Associator

section Relations

variable {n : ℕ}

/-- An element `s` of the crossed product lies over an element `x` of the semidirect product of
the units with the permutations: it is the pair of a horizontal element that the inclusion
sends to the first component of `x`, and the permutation of `x`. -/
def LiesOver (x : (CompletedChordAlgebra ℂ (Fin n))ˣ ⋊[permAut ℂ (Fin n)] Equiv.Perm (Fin n))
    (s : SkewMonoidAlgebra (CompletedHorizontalAlgebra ℂ (Fin n)) (Equiv.Perm (Fin n))) : Prop :=
  ∃ a : CompletedHorizontalAlgebra ℂ (Fin n),
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) a = x.left.val ∧
      s = SkewMonoidAlgebra.single x.right a

/-- Products lie over products. -/
theorem LiesOver.mul
    {x y : (CompletedChordAlgebra ℂ (Fin n))ˣ ⋊[permAut ℂ (Fin n)] Equiv.Perm (Fin n)}
    {s t : SkewMonoidAlgebra (CompletedHorizontalAlgebra ℂ (Fin n)) (Equiv.Perm (Fin n))}
    (hs : LiesOver x s) (ht : LiesOver y t) : LiesOver (x * y) (s * t) := by
  obtain ⟨a, ha, rfl⟩ := hs
  obtain ⟨b, hb, rfl⟩ := ht
  refine ⟨a * x.right • b, ?_, ?_⟩
  · rw [map_mul, CompletedHorizontalAlgebra.toCompleted_smul, ha, hb,
      SemidirectProduct.mul_left, Units.val_mul]
    rfl
  · rw [SkewMonoidAlgebra.single_mul_single, SemidirectProduct.mul_right]

/-- At most one element of the crossed product lies over an element of the semidirect
product. -/
theorem LiesOver.unique
    {x : (CompletedChordAlgebra ℂ (Fin n))ˣ ⋊[permAut ℂ (Fin n)] Equiv.Perm (Fin n)}
    {s t : SkewMonoidAlgebra (CompletedHorizontalAlgebra ℂ (Fin n)) (Equiv.Perm (Fin n))}
    (hs : LiesOver x s) (ht : LiesOver x t) : s = t := by
  obtain ⟨a, ha, rfl⟩ := hs
  obtain ⟨b, hb, rfl⟩ := ht
  rw [CompletedHorizontalAlgebra.toCompleted_injective ℂ (Fin n) (ha.trans hb.symm)]

/-- The permutation of the image of a generator is the transposition of the two strands. -/
theorem right_gen (Φ : (CompletedChordAlgebra ℂ (Fin 3))ˣ) (r : (CompletedChordAlgebra ℂ (Fin 2))ˣ)
    (i : Fin (n - 1)) : (BraidRep.gen Φ r n i).right = adjSwap n i := by
  unfold BraidRep.gen
  simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
    SemidirectProduct.right_inr, SemidirectProduct.inv_right, inv_one, one_mul, mul_one]

variable {g : Fin (n - 1) → CompletedHorizontalAlgebra ℂ (Fin n)}

/-- The pair of `g i` and the transposition lies over the image of the generator. -/
theorem liesOver_single
    (hg : ∀ i, CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (g i) =
      (BraidRep.gen kzAssociator_isAssociator.unit (rMatrix ℂ (0 : Fin 2) 1) n i).left.val)
    (i : Fin (n - 1)) :
    LiesOver (BraidRep.gen kzAssociator_isAssociator.unit (rMatrix ℂ (0 : Fin 2) 1) n i)
      (SkewMonoidAlgebra.single (adjSwap n i) (g i)) :=
  ⟨g i, hg i, by rw [right_gen]⟩

/-- Far commutation in the crossed product. -/
theorem single_comm
    (hg : ∀ i, CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (g i) =
      (BraidRep.gen kzAssociator_isAssociator.unit (rMatrix ℂ (0 : Fin 2) 1) n i).left.val)
    (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    SkewMonoidAlgebra.single (adjSwap n i) (g i) * SkewMonoidAlgebra.single (adjSwap n j) (g j) =
      SkewMonoidAlgebra.single (adjSwap n j) (g j) *
        SkewMonoidAlgebra.single (adjSwap n i) (g i) := by
  have h1 := (liesOver_single hg i).mul (liesOver_single hg j)
  have h2 := (liesOver_single hg j).mul (liesOver_single hg i)
  rw [BraidRep.gen_comm n i j hij] at h1
  exact h1.unique h2

/-- The braid relation in the crossed product. -/
theorem single_braid
    (hg : ∀ i, CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (g i) =
      (BraidRep.gen kzAssociator_isAssociator.unit (rMatrix ℂ (0 : Fin 2) 1) n i).left.val)
    (i j : Fin (n - 1)) (hij : i.val + 1 = j.val) :
    SkewMonoidAlgebra.single (adjSwap n i) (g i) * SkewMonoidAlgebra.single (adjSwap n j) (g j) *
        SkewMonoidAlgebra.single (adjSwap n i) (g i) =
      SkewMonoidAlgebra.single (adjSwap n j) (g j) *
        SkewMonoidAlgebra.single (adjSwap n i) (g i) *
        SkewMonoidAlgebra.single (adjSwap n j) (g j) := by
  have h1 := ((liesOver_single hg i).mul (liesOver_single hg j)).mul (liesOver_single hg i)
  have h2 := ((liesOver_single hg j).mul (liesOver_single hg i)).mul (liesOver_single hg j)
  rw [BraidRep.gen_braid n kzAssociator_isAssociator.isBraidingPair i j hij] at h1
  exact h1.unique h2

/-- A pair of an invertible element and a permutation is invertible in the crossed product. -/
theorem isUnit_single_of_isUnit {a : CompletedHorizontalAlgebra ℂ (Fin n)} (ha : IsUnit a)
    (τ : Equiv.Perm (Fin n)) :
    IsUnit (SkewMonoidAlgebra.single τ a :
      SkewMonoidAlgebra (CompletedHorizontalAlgebra ℂ (Fin n)) (Equiv.Perm (Fin n))) := by
  have e : (SkewMonoidAlgebra.single τ a :
      SkewMonoidAlgebra (CompletedHorizontalAlgebra ℂ (Fin n)) (Equiv.Perm (Fin n))) =
      SkewMonoidAlgebra.single 1 a * SkewMonoidAlgebra.single τ 1 := by
    rw [SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, mul_one]
  rw [e]
  refine IsUnit.mul (ha.map SkewMonoidAlgebra.singleOneRingHom) ?_
  refine ⟨⟨SkewMonoidAlgebra.single τ 1, SkewMonoidAlgebra.single τ⁻¹ 1, ?_, ?_⟩, rfl⟩
  · rw [SkewMonoidAlgebra.single_mul_single, mul_inv_cancel, smul_one, mul_one]
    rfl
  · rw [SkewMonoidAlgebra.single_mul_single, inv_mul_cancel, smul_one, mul_one]
    rfl

/-- The pairs of the elements `g i` with the transpositions are invertible in the crossed
product. -/
theorem isUnit_single
    (hg : ∀ i, CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (g i) =
      (BraidRep.gen kzAssociator_isAssociator.unit (rMatrix ℂ (0 : Fin 2) 1) n i).left.val)
    (i : Fin (n - 1)) : IsUnit (SkewMonoidAlgebra.single (adjSwap n i) (g i)) := by
  refine isUnit_single_of_isUnit (GradedCompletion.isUnit_of_component_zero_eq_one _ ?_) _
  have h0 : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0
      (phiAt n i) = 1 := component_zero_phi _ _
  rw [← CompletedHorizontalAlgebra.component_toCompleted, hg i, ← toCompleted_conj_eq,
    CompletedHorizontalAlgebra.component_toCompleted, GradedCompletion.component_zero_mul,
    GradedCompletion.component_zero_mul, KZAssociator.component_zero_inverse h0,
    GradedCompletion.component_zero_exp, one_mul, one_mul,
    CompletedHorizontalAlgebra.smul_def, CompletedHorizontalAlgebra.permute,
    GradedCompletion.component_map, h0, map_one]

end Relations

section LowDegree

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- The inverse of a series `1 + (terms of degree at least two)` has no term of degree one. -/
theorem component_one_inverse {S : GradedCompletion 𝒜}
    (h0 : GradedCompletion.component 𝒜 0 S = 1) (h1 : GradedCompletion.component 𝒜 1 S = 0) :
    GradedCompletion.component 𝒜 1 (Ring.inverse S) = 0 := by
  have h := congr(GradedCompletion.component 𝒜 1 $(KZAssociator.inverse_mul h0))
  rw [KZAssociator.component_one_mul_of_one (KZAssociator.component_zero_inverse h0) h0, h1,
    add_zero, GradedCompletion.component_one, if_neg (by decide)] at h
  exact h

/-- The term of degree two of the inverse of a series `1 + (terms of degree at least two)` is
minus the term of degree two of the series. -/
theorem component_two_inverse {S : GradedCompletion 𝒜}
    (h0 : GradedCompletion.component 𝒜 0 S = 1) (h1 : GradedCompletion.component 𝒜 1 S = 0) :
    GradedCompletion.component 𝒜 2 (Ring.inverse S) = -GradedCompletion.component 𝒜 2 S := by
  have h := congr(GradedCompletion.component 𝒜 2 $(KZAssociator.inverse_mul h0))
  rw [KZAssociator.component_two_mul_of_one (KZAssociator.component_zero_inverse h0) h0, h1,
    mul_zero, add_zero, GradedCompletion.component_one, if_neg (by decide)] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The term of degree one of a product `X * exp(c b) * Y`, for series `X`, `Y` that begin with
`1` and an element `b` of degree one. -/
theorem component_one_mul_exp_mul {X Y : GradedCompletion 𝒜} (c : ℂ) (b : 𝒜 1)
    (hX : GradedCompletion.component 𝒜 0 X = 1) (hY : GradedCompletion.component 𝒜 0 Y = 1) :
    GradedCompletion.component 𝒜 1
        (X * GradedCompletion.exp (c • GradedCompletion.ofHomogeneous 𝒜 1 b) * Y) =
      GradedCompletion.component 𝒜 1 X + c • (b : A) + GradedCompletion.component 𝒜 1 Y := by
  have hXE : GradedCompletion.component 𝒜 0
      (X * GradedCompletion.exp (c • GradedCompletion.ofHomogeneous 𝒜 1 b)) = 1 := by
    rw [GradedCompletion.component_zero_mul, hX, GradedCompletion.component_zero_exp, mul_one]
  rw [KZAssociator.component_one_mul_of_one hXE hY,
    KZAssociator.component_one_mul_of_one hX (GradedCompletion.component_zero_exp _),
    GradedCompletion.component_one_exp, map_smul,
    GradedCompletion.component_ofHomogeneous_self]

/-- The term of degree two of a product `X * exp(c b) * Y`, for series `X`, `Y` of the form
`1 + (terms of degree at least two)` and an element `b` of degree one. -/
theorem component_two_mul_exp_mul {X Y : GradedCompletion 𝒜} (c : ℂ) (b : 𝒜 1)
    (hX0 : GradedCompletion.component 𝒜 0 X = 1) (hX1 : GradedCompletion.component 𝒜 1 X = 0)
    (hY0 : GradedCompletion.component 𝒜 0 Y = 1) (hY1 : GradedCompletion.component 𝒜 1 Y = 0) :
    GradedCompletion.component 𝒜 2
        (X * GradedCompletion.exp (c • GradedCompletion.ofHomogeneous 𝒜 1 b) * Y) =
      GradedCompletion.component 𝒜 2 X + (c ^ 2 / 2) • ((b : A) * b) +
        GradedCompletion.component 𝒜 2 Y := by
  have he : GradedCompletion.component 𝒜 0 (c • GradedCompletion.ofHomogeneous 𝒜 1 b) = 0 := by
    rw [map_smul, GradedCompletion.component_ofHomogeneous, if_neg (by decide), smul_zero]
  have h2 : algebraMap ℚ ℂ 2⁻¹ = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  rw [KZAssociator.component_two_mul_mul hX0 hX1 (GradedCompletion.component_zero_exp _) hY0 hY1,
    GradedCompletion.component_two_exp he, map_smul, map_smul,
    GradedCompletion.component_ofHomogeneous, if_neg (by decide), smul_zero, zero_add,
    GradedCompletion.component_ofHomogeneous_self, smul_mul_smul_comm, smul_smul, h2]
  congr 3
  ring

end LowDegree

section Values

variable {ι : Type*} [DecidableEq ι] [Finite ι]

/-- The value of the associator has no term of degree one. -/
theorem component_one_phi (a b : ChordAlgebra.horizontalPart ℂ ι 1) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ ι) 1 (phi a b) = 0 := by
  rw [phi_eq_kzPhi, KZAssociator.component_one_kzPhi]

/-- The term of degree two of `Φ(a, b)` is `(a b - b a) / 24`. -/
theorem component_two_phi (a b : ChordAlgebra.horizontalPart ℂ ι 1) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ ι) 2 (phi a b) =
      (24 : ℂ)⁻¹ • ((a : ChordAlgebra ℂ ι) * b - b * a) := by
  rw [phi_eq_kzPhi, KZAssociator.component_two_kzPhi]
  show -((Real.pi ^ 2 / 6 : ℝ) : ℂ) •
      (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (a : ChordAlgebra ℂ ι)) *
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (b : ChordAlgebra ℂ ι)) -
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (b : ChordAlgebra ℂ ι)) *
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (a : ChordAlgebra ℂ ι))) = _
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul, ← pow_two,
    neg_pi_sq_div_six_mul_inv_sq]

/-- The associator at two commuting elements is `1`. -/
theorem phi_of_commute (a b : ChordAlgebra.horizontalPart ℂ ι 1)
    (h : (a : ChordAlgebra ℂ ι) * b = b * a) : phi a b = 1 := by
  rw [phi_eq_kzPhi]
  refine KZAssociator.kzPhi_of_commute _ _ ?_
  show ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (a : ChordAlgebra ℂ ι)) *
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (b : ChordAlgebra ℂ ι)) =
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (b : ChordAlgebra ℂ ι)) *
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (a : ChordAlgebra ℂ ι))
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h]

/-- For the first generator the element `Φ_i` is `1`: no strand lies before the first one. -/
theorem phiAt_of_val_eq_zero {n : ℕ} (i : Fin (n - 1)) (hi : i.val = 0) :
    phiAt n i = 1 := by
  refine phi_of_commute _ _ ?_
  have h0 : ((fan n i : ChordAlgebra.horizontalPart ℂ (Fin n) 1) : ChordAlgebra ℂ (Fin n)) =
      0 := by
    show ChordAlgebra.chordSum ℂ (left n i) = 0
    unfold ChordAlgebra.chordSum
    have he : Finset.univ.filter (· < left n i) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun a _ h => ?_
      have := Fin.lt_def.mp h
      simp only [left] at this
      omega
    rw [he, Finset.sum_empty]
  rw [h0, zero_mul, mul_zero]

/-- On three strands, the sum of the chords from the strands before the second strand to the
second strand is the chord between the first two strands. -/
theorem coe_fan_three :
    ((fan 3 1 : ChordAlgebra.horizontalPart ℂ (Fin 3) 1) : ChordAlgebra ℂ (Fin 3)) =
      ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) := by
  show ChordAlgebra.chordSum ℂ (1 : Fin 3) = _
  unfold ChordAlgebra.chordSum
  rw [show Finset.univ.filter (· < (1 : Fin 3)) = {0} from by decide, Finset.sum_singleton]

/-- On three strands the term of degree two of `Φ_i`, for the second generator, is
`(u₁₂ u₂₃ - u₂₃ u₁₂) / 24`. -/
theorem component_two_phiAt_three :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 2 (phiAt 3 1) =
      (24 : ℂ)⁻¹ • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) := by
  unfold phiAt
  rw [component_two_phi, coe_fan_three]
  rfl

/-- On three strands the transposition of the last two strands changes the sign of the
commutator of the chords `u₁₂` and `u₂₃`: the four-term relation. -/
theorem pull_adjSwap_commutator_three :
    ChordAlgebra.pull ℂ (fun a => some ((adjSwap 3 1).symm a))
        (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) =
      -(ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) := by
  have e0 : adjSwap 3 1 (0 : Fin 3) = 0 := by decide
  have e1 : adjSwap 3 1 (1 : Fin 3) = 2 := by decide
  have e2 : adjSwap 3 1 (2 : Fin 3) = 1 := by decide
  rw [map_sub, map_mul, map_mul, ChordAlgebra.pull_symm_of_chord ℂ _ (by decide),
    ChordAlgebra.pull_symm_of_chord ℂ _ (by decide), e0, e1, e2,
    Diagram.chord_comm (by decide : (2 : Fin 3) ≠ 1)]
  exact ChordAlgebra.of_chord_commutator_add ℂ

end Values

end KohnoDrinfeld

end StrandChord
