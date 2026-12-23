import Canon.LinkPoly.JonesExactEvaluation
import Canon.Complexity.Encoding.Sanity
import Canon.Diagram.Code.Sanity
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.RecordCodeBounds
import Canon.Lemmas.Diagram.RecordCodeIso
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.LinkPoly.JonesInvariance
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Tactic

/-!
# Tests for the problem of evaluating the Jones polynomial exactly

* Instances and answers: on the word of an oriented diagram the problem has a pair exactly when
  the diagram has a component, and then its one output is the word of the Jones state sum at `s`,
  whichever diagram with that word is taken; the problem is the graph of a function on the words
  of such diagrams; the empty word, the word of the empty diagram, a word that announces a
  crossing without its record and the word of a diagram without its directions are no instances.
* The answer determines the number: the integers read from the output word are the numerators
  and denominators of the coordinates of `V(s)`; for a number field inside `ℂ` they give the
  complex number `V(s)`.
* The answer is an invariant of the oriented link: diagrams joined by oriented Reidemeister
  moves have the same output.
* Computed answers: the unknot; the Hopf link with crossings of either sign at
  `t ^ (1 / 2) = 2` in `ℚ`; the Hopf link at `t = -1` in `ℚ(i)` for each of the two square
  roots `i` and `-i` of `t`; the left-handed trefoil at `t = -1`.
-/

namespace LinkPoly

namespace JonesExactEvaluationSanity

open Diagram Computability Complexity LaurentPolynomial

variable {K : Type*} [CommRing K] [Algebra ℚ K] {d : ℕ}

/-- The Gaussian number `i` as a unit of the Gaussian rationals `ℚ(i)`, the quadratic algebra
over `ℚ` with `i ^ 2 = -1`; its inverse is `-i`. -/
def gaussI : (QuadraticAlgebra ℚ (-1) 0)ˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide +kernel, by decide +kernel⟩

/-! ### Instances and answers -/

/-- On the word of an oriented diagram `D` the problem has the pair with output `v` exactly when
`D` has a component and `v` is the word of the Jones state sum of `D` at `s`.  The word does not
hold the place from which the ends at a crossing are numbered, nor the directions of the
components without crossings: the diagrams with the word of `D` are relabellings of `D` up to
these directions, and have the same number of components and the same state sum. -/
theorem recordCode_mem_iff (b : Module.Basis (Fin d) ℚ K) (s : Kˣ) (D : PD) (o : D.Orientation)
    (v : List Γ') :
    (D.recordCode o, v) ∈ jonesExactEvaluation b s ↔
      0 < D.numComponentsB ∧ v = coordinateCode b (jonesAt s D o) := by
  constructor
  · rintro ⟨⟨⟨D', o'⟩, h⟩, hx⟩
    simp only [Prod.mk.injEq] at hx
    obtain ⟨h1, h2⟩ := hx
    have hiso := PD.IsoCarrying.of_recordCode_eq h1
    have hn : D'.numComponentsB = D.numComponentsB := hiso.iso.numComponents_eq
    have hj : jonesAt s D' o' = jonesAt s D o :=
      jonesAt_eq_of_isoCarrying (X := ⟨D', o'⟩) (Y := ⟨D, o⟩) s hiso
    exact ⟨hn ▸ h, by rw [← h2, eval₂_jones_eq_jonesAt, hj]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨⟨D, o⟩, h⟩, by simp only [eval₂_jones_eq_jonesAt]⟩

/-- The problem is the graph of a function: an input word has at most one output. -/
theorem eq_of_mem_of_mem (b : Module.Basis (Fin d) ℚ K) (s : Kˣ) {w v v' : List Γ'}
    (h : (w, v) ∈ jonesExactEvaluation b s) (h' : (w, v') ∈ jonesExactEvaluation b s) :
    v = v' := by
  obtain ⟨⟨⟨D, o⟩, hD⟩, hx⟩ := h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  rw [recordCode_mem_iff] at h'
  rw [h'.2, eval₂_jones_eq_jonesAt]

/-- The instances are the words of the oriented diagrams with at least one component, whatever
the field, the basis and the point. -/
theorem exists_mem_iff (b : Module.Basis (Fin d) ℚ K) (s : Kˣ) (w : List Γ') :
    (∃ v, (w, v) ∈ jonesExactEvaluation b s) ↔
      ∃ (D : PD) (o : D.Orientation), 0 < D.numComponentsB ∧ D.recordCode o = w := by
  constructor
  · rintro ⟨v, ⟨⟨D, o⟩, hD⟩, hx⟩
    exact ⟨D, o, hD, congrArg Prod.fst hx⟩
  · rintro ⟨D, o, hD, rfl⟩
    exact ⟨_, (recordCode_mem_iff b s D o _).2 ⟨hD, rfl⟩⟩

/-- The empty word is no instance. -/
theorem nil_notMem (b : Module.Basis (Fin d) ℚ K) (s : Kˣ) (v : List Γ') :
    ([], v) ∉ jonesExactEvaluation b s := by
  rintro ⟨⟨⟨D, o⟩, hD⟩, hx⟩
  exact PD.recordCode_ne_empty D o (congrArg Prod.fst hx)

/-- The word `1,`, which announces one crossing and holds no record, is no instance. Here over
`ℚ` with the basis `1`, at any point. -/
theorem one_notMem (s : ℚˣ) (v : List Γ') :
    (natListCode [1], v) ∉ jonesExactEvaluation (Module.Basis.singleton (Fin 1) ℚ) s := by
  rintro ⟨⟨⟨D, o⟩, hD⟩, hx⟩
  exact PD.recordCode_ne_natListCode_one D o (congrArg Prod.fst hx)

/-- The word of the empty diagram, `0,`, is no instance: a diagram without components is
excluded. Here over `ℚ` with the basis `1`, at any point. -/
theorem unlink_zero_notMem (s : ℚˣ) (o : (Example.unlink 0).Orientation) (v : List Γ') :
    ((Example.unlink 0).recordCode o, v) ∉
      jonesExactEvaluation (Module.Basis.singleton (Fin 1) ℚ) s := by
  rw [recordCode_mem_iff]
  rintro ⟨h, -⟩
  revert h
  decide

/-- The word `Diagram.PD.code` of the Hopf diagram without its directions is no instance: it is
not the word of a planar-diagram code, since its second numeral `7` is no edge label of a diagram
with two crossings. Here over `ℚ` with the basis `1`, at any point. -/
theorem hopf_code_notMem (s : ℚˣ) (v : List Γ') :
    (Example.hopf.code, v) ∉ jonesExactEvaluation (Module.Basis.singleton (Fin 1) ℚ) s := by
  rintro ⟨⟨⟨D, o⟩, hD⟩, hx⟩
  have h1 : D.recordCode o = Example.hopf.code := congrArg Prod.fst hx
  have h2 := natListCode_injective h1
  rw [PD.codeList_hopf] at h2
  obtain ⟨hn, h3⟩ := List.cons.inj h2
  have hn' : 0 < D.numCrossings := by omega
  have h4 : ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
      List.replicate D.loops 0)[0]? = some 7 := by rw [h3]; rfl
  have h5 : 7 ∈ D.recordList o ⟨0, hn'⟩ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    have h6 : (List.finRange D.numCrossings).flatMap (D.recordList o) =
        D.recordList o ⟨0, hn'⟩ ++
          ((List.finRange D.numCrossings).tail).flatMap (D.recordList o) := by
      have h7 : List.finRange D.numCrossings =
          ⟨0, hn'⟩ :: (List.finRange D.numCrossings).tail := by
        apply List.ext_getElem
        · simp [hm]
        · intro i hi1 hi2
          cases i with
          | zero => simp [List.getElem_finRange]
          | succ i => simp
      conv_lhs => rw [h7]
      rw [List.flatMap_cons]
    rw [h6, List.append_assoc] at h4
    have h8 : (D.recordList o ⟨0, hn'⟩)[0]? = some 7 := by
      rw [← h4]
      simp [PD.recordList]
    exact List.mem_of_getElem? h8
  have h9 := PD.le_two_mul_of_mem_recordList D o ⟨0, hn'⟩ h5
  omega

/-! ### The answer determines the number -/

/-- The number `V(s)` is recovered from the output word: the integers read at the places `2 i`
and `2 i + 1` are the numerator and the denominator of its `i`-th coordinate. -/
theorem sum_readInts_smul_eq (b : Module.Basis (Fin d) ℚ K) (s : Kˣ) {D : PD}
    {o : D.Orientation} {v : List Γ'} (h : (D.recordCode o, v) ∈ jonesExactEvaluation b s) :
    ∑ i : Fin d, (((readInts v).getD (2 * (i : ℕ)) 0 : ℚ) /
      ((readInts v).getD (2 * (i : ℕ) + 1) 0 : ℚ)) • b i =
        eval₂ (Int.castRingHom K) s (jones D o) := by
  rw [recordCode_mem_iff] at h
  rw [h.2, sum_readInts_coordinateCode_smul, eval₂_jones_eq_jonesAt]

/-- A number field inside the complex numbers, as in the source: the rational numbers read from
the output word are the coordinates, in the basis, of the complex number obtained from the Jones
polynomial by substituting `s` for `t ^ (1 / 2)`. -/
theorem sum_readInts_smul_eq_complex (F : IntermediateField ℚ ℂ)
    (b : Module.Basis (Fin d) ℚ F) (s : Fˣ) {D : PD} {o : D.Orientation} {v : List Γ'}
    (h : (D.recordCode o, v) ∈ jonesExactEvaluation b s) :
    ∑ i : Fin d, (((readInts v).getD (2 * (i : ℕ)) 0 : ℚ) /
      ((readInts v).getD (2 * (i : ℕ) + 1) 0 : ℚ)) • ((b i : F) : ℂ) =
      eval₂ (Int.castRingHom ℂ) (Units.map (algebraMap F ℂ : F →* ℂ) s) (jones D o) := by
  have h1 := congrArg (algebraMap F ℂ) (sum_readInts_smul_eq b s h)
  rw [eval₂_jones_eq_jonesAt, map_jonesAt, ← eval₂_jones_eq_jonesAt] at h1
  rw [← h1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  rfl

/-! ### An invariant of the link -/

/-- The answer does not depend on the diagram of the oriented link: two diagrams with a
component that are joined by oriented Reidemeister moves have the same output. -/
theorem mem_of_orientedReidemeisterEquivalent (b : Module.Basis (Fin d) ℚ K) (s : Kˣ)
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
    {X Y : Σ D : PD, D.Orientation} (hXY : PD.OrientedReidemeisterEquivalent S X Y)
    (hY : 0 < Y.1.numComponentsB)
    {v : List Γ'} (h : (X.1.recordCode X.2, v) ∈ jonesExactEvaluation b s) :
    (Y.1.recordCode Y.2, v) ∈ jonesExactEvaluation b s := by
  rw [recordCode_mem_iff] at h ⊢
  refine ⟨hY, ?_⟩
  rw [h.2, ← eval₂_jones_eq_jonesAt, ← eval₂_jones_eq_jonesAt,
    jones_eq_of_orientedReidemeisterEquivalent hXY]

/-! ### Computed answers -/

/-- The unknot, drawn as one loop with either direction: `V = 1` at every point. Over `ℚ` with
the basis `1` the output is `01,01,`, the fraction `1 / 1`. -/
theorem mem_unknot_iff (s : ℚˣ) (dir : Fin 1 → Bool) (v : List Γ') :
    ((Example.unlink 1).recordCode (Example.unlinkOrientation 1 dir), v) ∈
        jonesExactEvaluation (Module.Basis.singleton (Fin 1) ℚ) s ↔
      v = [Γ'.bit false, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  rw [recordCode_mem_iff, ← eval₂_jones_eq_jonesAt,
    eval₂_jones_of_loops_eq_one _ _ _ rfl rfl, coordinateCode_singleton]
  refine ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

/-- The Hopf link with positive crossings, `V = -t ^ (1 / 2) - t ^ (5 / 2)`, at
`t ^ (1 / 2) = 2` in `ℚ`: the value is `-34`, written `1100010,01,`. -/
theorem mem_hopf_two_iff (v : List Γ') :
    (Example.hopf.recordCode Example.hopfOrientation, v) ∈
        jonesExactEvaluation (Module.Basis.singleton (Fin 1) ℚ) (Units.mk0 2 two_ne_zero) ↔
      v = [Γ'.bit true, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit true,
        Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  have hv := (eval₂_jones_hopf_rat (Units.mk0 2 two_ne_zero) (D := Example.hopf)
    (o := Example.hopfOrientation) rfl).1 rfl
  rw [recordCode_mem_iff, ← eval₂_jones_eq_jonesAt, hv, coordinateCode_singleton]
  refine ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

/-- The Hopf link with negative crossings, `V = -t ^ (-5 / 2) - t ^ (-1 / 2)`, at
`t ^ (1 / 2) = 2` in `ℚ`: the value is `-17 / 32`, written `110001,0100000,`, the numerator and
then the denominator. Reversing one component changes the answer. -/
theorem mem_hopfNeg_two_iff (v : List Γ') :
    (Example.hopf.recordCode Example.hopfOrientationNeg, v) ∈
        jonesExactEvaluation (Module.Basis.singleton (Fin 1) ℚ) (Units.mk0 2 two_ne_zero) ↔
      v = [Γ'.bit true, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit true,
        Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.bit false,
        Γ'.bit false, Γ'.bit false, Γ'.comma] := by
  have hv := eval₂_jones_hopfNeg_rat (Units.mk0 2 two_ne_zero) rfl (D := Example.hopf)
    (o := Example.hopfOrientationNeg) rfl
  rw [recordCode_mem_iff, ← eval₂_jones_eq_jonesAt, hv, coordinateCode_singleton]
  have h : binaryInt (-17 / 32 : ℚ).num ++ Γ'.comma ::
      (binaryInt ((-17 / 32 : ℚ).den : ℤ) ++ [Γ'.comma]) =
      [Γ'.bit true, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit true,
        Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.bit false,
        Γ'.bit false, Γ'.bit false, Γ'.comma] := by decide +kernel
  rw [h]
  refine ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

/-- The Hopf link with positive crossings at `t = -1`, in `ℚ(i)` with the basis `1, i` and the
square root `i` of `t`: the value is `-2 i`, written `00,01,110,01,`. -/
theorem mem_hopf_gaussI_iff (v : List Γ') :
    (Example.hopf.recordCode Example.hopfOrientation, v) ∈
        jonesExactEvaluation (QuadraticAlgebra.basis (-1 : ℚ) 0) gaussI ↔
      v = [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma,
        Γ'.bit true, Γ'.bit true, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true,
        Γ'.comma] := by
  have hv := (eval₂_jones_hopf_gaussian gaussI (D := Example.hopf)
    (o := Example.hopfOrientation) rfl).1 rfl
  rw [recordCode_mem_iff, ← eval₂_jones_eq_jonesAt, hv, coordinateCode_gaussian]
  refine ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

/-- The same link at the same point `t = -1` with the other square root `-i` of `t`: the value
is `2 i`, written `00,01,010,01,`. The problem depends on the chosen square root. -/
theorem mem_hopf_inv_gaussI_iff (v : List Γ') :
    (Example.hopf.recordCode Example.hopfOrientation, v) ∈
        jonesExactEvaluation (QuadraticAlgebra.basis (-1 : ℚ) 0) gaussI⁻¹ ↔
      v = [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma,
        Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true,
        Γ'.comma] := by
  have hv := (eval₂_jones_hopf_gaussian gaussI⁻¹ (D := Example.hopf)
    (o := Example.hopfOrientation) rfl).2 rfl
  rw [recordCode_mem_iff, ← eval₂_jones_eq_jonesAt, hv, coordinateCode_gaussian]
  refine ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

/-- The left-handed trefoil, `V = -t ^ (-4) + t ^ (-3) + t ^ (-1)`, at `t = -1` in `ℚ(i)`: the
value is `-3`, written `111,01,00,01,`. -/
theorem mem_trefoilLeft_gaussI_iff (v : List Γ') :
    (Example.trefoilLeft.recordCode Example.trefoilLeftOrientation, v) ∈
        jonesExactEvaluation (QuadraticAlgebra.basis (-1 : ℚ) 0) gaussI ↔
      v = [Γ'.bit true, Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.bit true,
        Γ'.comma, Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true,
        Γ'.comma] := by
  have hv := eval₂_jones_trefoilLeft_gaussian gaussI rfl (D := Example.trefoilLeft)
    (o := Example.trefoilLeftOrientation) rfl
  rw [recordCode_mem_iff, ← eval₂_jones_eq_jonesAt, hv, coordinateCode_gaussian]
  refine ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

end JonesExactEvaluationSanity

end LinkPoly
