import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Quantum.Wire.Lookup
import Canon.Lemmas.Quantum.Wire.OneHotCount

/-!
# The counter and the lookup are written in polynomial time

The assignments of the one-hot counter (`Quantum.Wire.countAssign`) and of the lookup of a table
(`Quantum.Wire.lookupAssign`) are list programs. This file shows that they are computed in
polynomial time from their parameters, in the typed layer `Complexity.PolyTime`: wires are
numbers in binary, the numbers of wires counted, of bits, of rows and of columns are given in
unary.

* `Quantum.Wire.polyTime_countAssign`: the assignments of the counter.
* `Quantum.Wire.polyTime_lookupAssign`: the assignments of the lookup of a table that is a
  polynomial-time function of the parameter and of the row and the column in unary.
-/

namespace Quantum.Wire

open Complexity

/-- The assignments of the one-hot counter are a polynomial-time function of their parameters:
the number `T` of wires counted, given in unary, the first wire counted, the stride and the
first wire of the counter. -/
theorem polyTime_countAssign {γ : Type} [PCode γ] {T hbase stride base : γ → ℕ}
    (hT : PolyTime fun y => List.replicate (T y) ()) (hh : PolyTime hbase)
    (hs : PolyTime stride) (hb : PolyTime base) :
    PolyTime fun y => countAssign (T y) (hbase y) (stride y) (base y) := by
  have hTn : PolyTime T := PolyTime.of_unary hT
  obtain ⟨B, hB, hBe⟩ : ∃ B : γ → List Unit, PolyTime B ∧ ∀ y, T y = (B y).length :=
    ⟨fun y => List.replicate (T y) (), hT, fun y => by simp⟩
  have hR0 : ∀ y, List.range (T y) = List.range (B y).length := fun y => by rw [← hBe]
  simp only [countAssign, countRow, countWire, hR0]
  fun_prop

/-- The assignments of a lookup are a polynomial-time function of their parameters: the number
`W` of bits, the numbers `A` of rows and `C` of columns, given in unary, the first wires of the
selectors and of the output, and the table, given as a polynomial-time function of the
parameter and of the row and the column in unary. -/
theorem polyTime_lookupAssign {γ : Type} [PCode γ] {W A C sa sc out : γ → ℕ}
    {tab : γ → ℕ → ℕ → List Bool} (hW : PolyTime fun y => List.replicate (W y) ())
    (hA : PolyTime fun y => List.replicate (A y) ())
    (hC : PolyTime fun y => List.replicate (C y) ()) (hsa : PolyTime sa) (hsc : PolyTime sc)
    (hout : PolyTime out)
    (htab : PolyTime fun p : γ × List Unit × List Unit => tab p.1 p.2.1.length p.2.2.length) :
    PolyTime fun y => lookupAssign (W y) (A y) (C y) (tab y) (sa y) (sc y) (out y) := by
  obtain ⟨BW, hBW, hBWe⟩ : ∃ B : γ → List Unit, PolyTime B ∧ ∀ y, W y = (B y).length :=
    ⟨fun y => List.replicate (W y) (), hW, fun y => by simp⟩
  obtain ⟨BA, hBA, hBAe⟩ : ∃ B : γ → List Unit, PolyTime B ∧ ∀ y, A y = (B y).length :=
    ⟨fun y => List.replicate (A y) (), hA, fun y => by simp⟩
  obtain ⟨BC, hBC, hBCe⟩ : ∃ B : γ → List Unit, PolyTime B ∧ ∀ y, C y = (B y).length :=
    ⟨fun y => List.replicate (C y) (), hC, fun y => by simp⟩
  -- the bit `j` of the entry `(a, c)`, with the three numbers cut off at their bounds
  obtain ⟨g, hg, hge⟩ : ∃ g : γ × ℕ × ℕ × ℕ → Bool, PolyTime g ∧
      ∀ y a c j, a < A y → c < C y → j < W y → g (y, a, c, j) = (tab y a c).getD j false := by
    refine ⟨fun q => (tab q.1 (List.replicate (min q.2.1 (A q.1)) ()).length
      (List.replicate (min q.2.2.1 (C q.1)) ()).length).getD (min q.2.2.2 (W q.1)) false,
      ?_, ?_⟩
    · have h1 : PolyTime fun q : γ × ℕ × ℕ × ℕ => List.replicate (min q.2.1 (A q.1)) () :=
        PolyTime.unaryMin (n := fun q : γ × ℕ × ℕ × ℕ => q.2.1) (by fun_prop)
          (hA.comp PolyTime.fst')
      have h2 : PolyTime fun q : γ × ℕ × ℕ × ℕ => List.replicate (min q.2.2.1 (C q.1)) () :=
        PolyTime.unaryMin (n := fun q : γ × ℕ × ℕ × ℕ => q.2.2.1) (by fun_prop)
          (hC.comp PolyTime.fst')
      have h3 : PolyTime fun q : γ × ℕ × ℕ × ℕ => List.replicate (min q.2.2.2 (W q.1)) () :=
        PolyTime.unaryMin (n := fun q : γ × ℕ × ℕ × ℕ => q.2.2.2) (by fun_prop)
          (hW.comp PolyTime.fst')
      have h4 : PolyTime fun q : γ × ℕ × ℕ × ℕ =>
          tab q.1 (List.replicate (min q.2.1 (A q.1)) ()).length
            (List.replicate (min q.2.2.1 (C q.1)) ()).length :=
        htab.comp (PolyTime.fst'.prodMk (h1.prodMk h2))
      exact PolyTime.listGetD h4 h3 (polyTime_const false)
    · intro y a c j ha hc hj
      simp only [List.length_replicate, min_eq_left ha.le, min_eq_left hc.le, min_eq_left hj.le]
  have hR : ∀ y, lookupAssign (W y) (A y) (C y) (tab y) (sa y) (sc y) (out y) =
      (List.range (BW y).length).map fun j => (out y + j,
        (List.range (BA y).length).flatMap fun a => (List.range (BC y).length).flatMap fun c =>
          bif g (y, a, c, j) then [[sa y + a, sc y + c]] else []) := by
    intro y
    rw [← hBWe, ← hBAe, ← hBCe]
    refine List.map_congr_left fun j hj => ?_
    refine congrArg (Prod.mk _) (List.flatMap_congr fun a ha => List.flatMap_congr fun c hc => ?_)
    rw [hge y a c j (List.mem_range.1 ha) (List.mem_range.1 hc) (List.mem_range.1 hj),
      Bool.cond_eq_ite]
  simp only [hR]
  fun_prop

end Quantum.Wire
