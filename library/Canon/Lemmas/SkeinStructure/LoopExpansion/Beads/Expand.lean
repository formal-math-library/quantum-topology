/-
Expansion of diagrams whose edges are marked by power series.
-/
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Diagram
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fintype.Pi

/-!
# The series of a diagram with marked edges

A diagram `D` with a power series `f h` for every half-edge `h` stands for the sum, over the
numbers `n h`, of the product of the coefficients of `x ^ n h` in `f h` times the diagram with
`n h` legs of the colour `x` attached at each half-edge.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.withColour κ`: the kinds of the sites with one colour more.
* `SkeinStructure.LoopExpansion.Beads.expand k κ D f`: the terms of the series in every degree.

## Main results

* `SkeinStructure.LoopExpansion.Beads.expand_mem_degreePart`: they are homogeneous.
* `SkeinStructure.LoopExpansion.Beads.expand_one`: marks `1` give back the diagram.
-/

noncomputable section

open Jacobi

namespace SkeinStructure.LoopExpansion.Beads

variable {S : Type}

/-- The kinds of the sites with one more colour, without link relations. -/
def withColour (κ : S → SiteKind) : Option S → SiteKind
  | none => SiteKind.asterisk
  | some s => κ s

/-- The new colour is no site of `S`. -/
theorem isPartialInv_some : Function.IsPartialInv (Option.some : S → Option S) id :=
  fun _ _ => eq_comm

/-- The sites of strands beside the colour of the beads. -/
instance fact_withColour_interval :
    Fact (∀ s, withColour (fun _ : S => SiteKind.interval) s = SiteKind.interval ∨
      withColour (fun _ : S => SiteKind.interval) s = SiteKind.asterisk) :=
  ⟨fun s => by cases s <;> simp [withColour]⟩

/-- The sites of free colours beside the colour of the beads. -/
instance fact_withColour_asterisk :
    Fact (∀ s, withColour (fun _ : S => SiteKind.asterisk) s = SiteKind.interval ∨
      withColour (fun _ : S => SiteKind.asterisk) s = SiteKind.asterisk) :=
  ⟨fun s => by cases s <;> simp [withColour]⟩

variable (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- The class of the diagram with `n h` legs attached at each half-edge. -/
def term (D : TangleDiagram S) (n : HalfEdge D.V D.L → ℕ) :
    TangleSpace k (withColour κ) :=
  TangleSpace.of k _ (attach D n)

/-- The numbers of legs that give the degree `d`. -/
def degreeSet (D : TangleDiagram S) (d : ℕ) : Finset (HalfEdge D.V D.L → ℕ) :=
  {n ∈ Fintype.piFinset fun _ : HalfEdge D.V D.L => Finset.range (d + 1) |
    D.degree + ∑ h, n h = d}

/-- Membership in the numbers of legs that give the degree `d`. -/
theorem mem_degreeSet {D : TangleDiagram S} {d : ℕ} {n : HalfEdge D.V D.L → ℕ} :
    n ∈ degreeSet D d ↔ D.degree + ∑ h, n h = d := by
  simp only [degreeSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      and_iff_right_iff_imp]
  intro hd h
  have := Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ h)
  omega

/-- The series that the marked diagram stands for, degree by degree. -/
def expand (D : TangleDiagram S) (f : HalfEdge D.V D.L → PowerSeries k) (d : ℕ) :
    TangleSpace k (withColour κ) :=
  ∑ n ∈ degreeSet D d, (∏ h, PowerSeries.coeff (n h) (f h)) • term k κ D n

/-- The term of degree `d` lies in that degree. -/
theorem expand_mem_degreePart (D : TangleDiagram S) (f : HalfEdge D.V D.L → PowerSeries k)
    (d : ℕ) : expand k κ D f d ∈ TangleSpace.degreePart k (withColour κ) d :=
  Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, (degree_attach D n).trans (mem_degreeSet.1 hn), rfl⟩)

/-- There is no term below the degree of the diagram. -/
theorem expand_eq_zero_of_lt (D : TangleDiagram S) (f : HalfEdge D.V D.L → PowerSeries k)
    {d : ℕ} (hd : d < D.degree) : expand k κ D f d = 0 :=
  Finset.sum_eq_zero fun n hn => absurd (mem_degreeSet.1 hn) (by omega)

/-- With all marks `1` only the diagram without new legs is left. -/
theorem expand_one (D : TangleDiagram S) (d : ℕ) :
    expand k κ D (fun _ => 1) d = if D.degree = d then term k κ D 0 else 0 := by
  classical
  have key : ∀ n : HalfEdge D.V D.L → ℕ, n ≠ 0 →
      ∏ h, PowerSeries.coeff (R := k) (n h) (1 : PowerSeries k) = 0 := fun n hn => by
    obtain ⟨h, hh⟩ := Function.ne_iff.1 hn
    exact Finset.prod_eq_zero (Finset.mem_univ h) (by rw [PowerSeries.coeff_one]; exact if_neg hh)
  rw [expand]
  by_cases hd : D.degree = d
  · rw [if_pos hd, Finset.sum_eq_single (0 : HalfEdge D.V D.L → ℕ)
      (fun n _ hn => by rw [key n hn, zero_smul])
      (fun h => absurd (mem_degreeSet.2 (by simpa using hd)) h)]
    simp
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [key n fun h => hd (by simpa [h] using mem_degreeSet.1 hn), zero_smul]

/-- The series is multilinear: a sum in one mark. -/
theorem expand_update_add (D : TangleDiagram S) (f : HalfEdge D.V D.L → PowerSeries k)
    (h : HalfEdge D.V D.L) (a b : PowerSeries k) (d : ℕ) :
    expand k κ D (Function.update f h (a + b)) d =
      expand k κ D (Function.update f h a) d + expand k κ D (Function.update f h b) d := by
  classical
  simp only [expand, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← add_smul]
  refine congrArg (· • term k κ D n) ?_
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ h), Function.update_self, map_add,
    add_mul]
  have e : ∀ c : PowerSeries k, ∏ x ∈ Finset.univ.erase h,
      PowerSeries.coeff (n x) (Function.update f h c x) =
        ∏ x ∈ Finset.univ.erase h, PowerSeries.coeff (n x) (f x) := fun c =>
    Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [e, e, e]

/-- The series is multilinear: a scalar in one mark. -/
theorem expand_update_smul (D : TangleDiagram S) (f : HalfEdge D.V D.L → PowerSeries k)
    (h : HalfEdge D.V D.L) (c : k) (a : PowerSeries k) (d : ℕ) :
    expand k κ D (Function.update f h (c • a)) d =
      c • expand k κ D (Function.update f h a) d := by
  classical
  simp only [expand, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine congrArg (· • term k κ D n) ?_
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ h), Function.update_self, map_smul,
    smul_eq_mul, mul_assoc]
  refine congrArg (fun y => c * (PowerSeries.coeff (n h) a * y))
    (Finset.prod_congr rfl fun x hx => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hx),
    Function.update_of_ne (Finset.ne_of_mem_erase hx)]

end SkeinStructure.LoopExpansion.Beads

end
