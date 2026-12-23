import Canon.Lemmas.RingTheory.GradedCompletionExpDiff
import Canon.Lemmas.WFoam.Structure.NormalForm
import Canon.Lemmas.WFoam.Weight.Detect

/-!
# Uniqueness of the normal form of a group-like series

The trees and the wheels of `e^b e^{u(D, α)}` are determined by this series, so the derivation
attached to the value of a vertex is well defined (Bar-Natan–Dancso II, Sections 3.5 and 4.5).

## Main results

* `WFoamB.StrandWords.exp_wheelSum_mul_exp_upper_inj`: `e^b e^{u(D, α)}` determines `u(D, α)` and
  the wheels of `b`.
* `WFoamB.StrandWords.eq_of_exp_wheelSum_mul_exp_upper_eq`: it determines `D`, `α` and the cyclic
  words of `b` in the degrees `≥ 2`.
-/

open GradedCompletion (component degreeGE exp)
open FreeAlgebra (gradedPart)

namespace WFoamB

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem upper_mem_degreeGE_one (D : KV.tder K n) (α : Fin n → K) :
    ArrowAlgebra.upper D α ∈ degreeGE (ArrowAlgebra.degreePart K n) 1 := by
  rw [← treeSeries_eq_upper]
  exact treeSeries_mem_degreeGE_one (upper_series_mem_lie D α)

/-- A series `e^b e^{u(D, α)}` determines its trees and its wheels. -/
theorem exp_wheelSum_mul_exp_upper_inj {D D' : KV.tder K n} {α α' : Fin n → K}
    {b b' : KV.tr K (Fin n)}
    (h : exp (ArrowAlgebra.wheelsOfTr b) * exp (ArrowAlgebra.upper D α) =
      exp (ArrowAlgebra.wheelsOfTr b') * exp (ArrowAlgebra.upper D' α')) :
    ArrowAlgebra.upper D α = ArrowAlgebra.upper D' α' ∧
      ArrowAlgebra.wheelsOfTr b = ArrowAlgebra.wheelsOfTr b' := by
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
  obtain ⟨f', rfl⟩ := KV.tr.mk_surjective b'
  suffices hall : ∀ d,
      component (ArrowAlgebra.degreePart K n) d (ArrowAlgebra.upper D α) =
          component (ArrowAlgebra.degreePart K n) d (ArrowAlgebra.upper D' α') ∧
        component (ArrowAlgebra.degreePart K n) d (ArrowAlgebra.wheelsOfTr (KV.tr.mk f)) =
          component (ArrowAlgebra.degreePart K n) d (ArrowAlgebra.wheelsOfTr (KV.tr.mk f')) from
    ⟨GradedCompletion.ext fun d => (hall d).1, GradedCompletion.ext fun d => (hall d).2⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  have hT := upper_mem_degreeGE_one D α
  have hT' := upper_mem_degreeGE_one D' α'
  have hW := wheelSum_mem_degreeGE_one (n := n) (KV.tr.mk f)
  have hW' := wheelSum_mem_degreeGE_one (n := n) (KV.tr.mk f')
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨(GradedCompletion.mem_degreeGE.1 hT 0 Nat.one_pos).trans
      (GradedCompletion.mem_degreeGE.1 hT' 0 Nat.one_pos).symm,
      (GradedCompletion.mem_degreeGE.1 hW 0 Nat.one_pos).trans
      (GradedCompletion.mem_degreeGE.1 hW' 0 Nat.one_pos).symm⟩
  have eT : ArrowAlgebra.upper D α - ArrowAlgebra.upper D' α' ∈
      degreeGE (ArrowAlgebra.degreePart K n) d :=
    GradedCompletion.mem_degreeGE.2 fun e he => by rw [map_sub, (ih e he).1, sub_self]
  have eW : ArrowAlgebra.wheelsOfTr (KV.tr.mk f) - ArrowAlgebra.wheelsOfTr (KV.tr.mk f') ∈
      degreeGE (ArrowAlgebra.degreePart K n) d :=
    GradedCompletion.mem_degreeGE.2 fun e he => by rw [map_sub, (ih e he).2, sub_self]
  have hlin : component (ArrowAlgebra.degreePart K n) d (ArrowAlgebra.wheelsOfTr (KV.tr.mk f)) -
        component (ArrowAlgebra.degreePart K n) d (ArrowAlgebra.wheelsOfTr (KV.tr.mk f')) +
      (component (ArrowAlgebra.degreePart K n) d (ArrowAlgebra.upper D α) -
        component (ArrowAlgebra.degreePart K n) d (ArrowAlgebra.upper D' α')) = 0 := by
    have hc := congrArg (component (ArrowAlgebra.degreePart K n) d) h
    rw [GradedCompletion.component_mul, GradedCompletion.component_mul, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at hc
    rw [← GradedCompletion.component_exp_sub_component_exp hW hW' eW,
      ← GradedCompletion.component_exp_sub_component_exp hT hT' eT]
    refine Eq.trans ?_ hc
    rw [Finset.sum_eq_add (d, 0) (0, d) (by simp [hd.ne'])]
    · simp only [GradedCompletion.component_zero_exp, mul_one, one_mul]
    · rintro ⟨p, q⟩ hpq ⟨h1, h2⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      have hp : p < d := by
        by_contra hp
        exact h1 (Prod.ext (show p = d by omega) (show q = 0 by omega))
      have hq : q < d := by
        by_contra hq
        exact h2 (Prod.ext (show p = 0 by omega) (show q = d by omega))
      have e1 := GradedCompletion.mem_degreeGE.1
        (GradedCompletion.exp_sub_exp_mem_degreeGE hW hW' eW) p hp
      have e2 := GradedCompletion.mem_degreeGE.1
        (GradedCompletion.exp_sub_exp_mem_degreeGE hT hT' eT) q hq
      rw [map_sub, sub_eq_zero] at e1 e2
      rw [e1, e2, sub_self]
    · exact fun h' => absurd (by simp) h'
    · exact fun h' => absurd (by simp) h'
  simp only [component_upper, component_wheelSum] at hlin ⊢
  have h0 : ∀ x : KV.Ass K (Fin n), (FreeAlgebra.basisFreeMonoid K (Fin n)).repr
      (component (gradedPart K (Fin n)) d x) 1 = 0 := fun x =>
    FreeAlgebra.repr_eq_zero_of_mem_gradedPart (KV.Ass.component_mem _ x) (by simpa using hd.ne)
  have ha := ArrowAlgebra.eq_zero_of_sum_treeMap_add_wheelMap_eq_zero (K := K)
    (a := fun j => component (gradedPart K (Fin n)) d
        ((D : Fin n → KV.Ass K (Fin n)) j + α j • KV.Ass.gen j) -
      component (gradedPart K (Fin n)) d
        ((D' : Fin n → KV.Ass K (Fin n)) j + α' j • KV.Ass.gen j))
    (f := component (gradedPart K (Fin n)) d f - component (gradedPart K (Fin n)) d f')
    (fun j => by rw [map_sub, Finsupp.sub_apply, h0, h0, sub_zero])
    (by rw [map_sub, Finsupp.sub_apply, h0, h0, sub_zero])
    (by simp only [map_sub, Finset.sum_sub_distrib]; rw [add_comm]; exact hlin)
  have hu := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
    fun j _ => congrArg (treeMap K j) (sub_eq_zero.1 (ha j))
  refine ⟨hu, ?_⟩
  rw [hu, sub_self, add_zero] at hlin
  exact sub_eq_zero.1 hlin

/-- A series `e^b e^{u(D, α)}` determines `D`, `α` and the cyclic words of `b` in the degrees
`≥ 2`. -/
theorem eq_of_exp_wheelSum_mul_exp_upper_eq {D D' : KV.tder K n} {α α' : Fin n → K}
    {f f' : KV.Ass K (Fin n)}
    (h : exp (ArrowAlgebra.wheelsOfTr (KV.tr.mk f)) * exp (ArrowAlgebra.upper D α) =
      exp (ArrowAlgebra.wheelsOfTr (KV.tr.mk f')) * exp (ArrowAlgebra.upper D' α')) :
    D = D' ∧ α = α' ∧ ∀ w : List (Fin n), 2 ≤ w.length →
      ∑ r ∈ Finset.range w.length, KV.Ass.coeff (w.rotate r) f =
        ∑ r ∈ Finset.range w.length, KV.Ass.coeff (w.rotate r) f' := by
  obtain ⟨hu, hw⟩ := exp_wheelSum_mul_exp_upper_inj h
  exact ArrowAlgebra.eq_of_upper_add_wheelSum_eq (by rw [hu, hw])

end StrandWords

end WFoamB
