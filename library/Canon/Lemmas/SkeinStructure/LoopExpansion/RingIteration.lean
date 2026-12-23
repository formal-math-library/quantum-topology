import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CircleClass
import Canon.Lemmas.SkeinStructure.LoopExpansion.PairedValue
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.StrandChord.GlueLinear
import Canon.Lemmas.StrandChord.GlueSupport
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The rings paired one after the other

The value on circles of a product on edges, in which some factors belong to rings, is paired at
all the rings.  If pairing with `n` struts at the ring `i` replaces its factor by a series `T i n`
of degree `n`, whatever the other factors, then pairing at all rings with weights replaces every
factor by the weighted sum of these series.

## Main definitions

* `SkeinStructure.LoopExpansion.edgesValue u comp o X`: the series on circles of a formal sum on
  edges, the edges of `u` turned.
* `SkeinStructure.LoopExpansion.IsRingFactor u comp o i Y T`: the hypothesis at one ring.
* `SkeinStructure.LoopExpansion.factorsProd L Z`: a product in which the ring `i` puts `Z i`.

## Main statements

* `SkeinStructure.LoopExpansion.circlesPairing_edgesValue`: the rings paired.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi StrandChord GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {ι : Type} [DecidableEq ι] {c m : ℕ}


/-- The term of degree `d` of the series on circles of a formal sum on edges, the edges of `u`
turned. -/
def edgesValue (u : ι → Bool) (comp : ι → Fin c) (o : Fin c → List ι) (d : ℕ) :
    CompletedChordAlgebra k ι →ₗ[k] TangleSpace k (allCircles (Fin c)) :=
  circleClass k c ∘ₗ ChordAlgebra.closures k comp o ∘ₗ
    component (ChordAlgebra.degreePart k ι) d ∘ₗ
    CompletedChordAlgebra.glue k (fun a => (a, 0)) u

omit [CharZero k] in
/-- Formal sums with the same terms up to degree `d` have the same value in degree `d`. -/
theorem edgesValue_congr (u : ι → Bool) (comp : ι → Fin c) (o : Fin c → List ι) {d : ℕ}
    {X X' : CompletedChordAlgebra k ι}
    (h : component (ChordAlgebra.degreePart k ι) d X =
        component (ChordAlgebra.degreePart k ι) d X') :
    edgesValue u comp o d X = edgesValue u comp o d X' := by
  simp only [edgesValue, LinearMap.comp_apply, CompletedChordAlgebra.component_glue, h]

variable (u : ι → Bool) (comp : ι → Fin (m + 1)) (o : Fin (m + 1) → List ι)

/-- The pairing with `n` struts at the ring `i` replaces the factor `Y`, between factors without
ends at the ring, by `T n`. -/
def IsRingFactor (i : Fin m) (Y : CompletedChordAlgebra k ι)
    (T : ℕ → CompletedChordAlgebra k ι) : Prop :=
  ∀ (A B : CompletedChordAlgebra k ι),
    CompletedChordAlgebra.SupportedOn k {s | comp s ≠ i.succ} A →
      CompletedChordAlgebra.SupportedOn k {s | comp s ≠ i.succ} B →
        ∀ n d, ringStep k i.succ n (edgesValue u comp o (d + n) (A * Y * B)) =
          edgesValue u comp o d (A * T n * B)

/-- The product of a list of factors in which the ring `i` puts `Z i`. -/
def factorsProd (L : List (CompletedChordAlgebra k ι ⊕ Fin m))
    (Z : Fin m → CompletedChordAlgebra k ι) : CompletedChordAlgebra k ι :=
  (L.map (Sum.elim id Z)).prod

variable {L : List (CompletedChordAlgebra k ι ⊕ Fin m)}
  (hL : ∀ i : Fin m, ∃ L₁ L₂, L = L₁ ++ Sum.inr i :: L₂ ∧
    Sum.inr i ∉ L₁ ∧ Sum.inr i ∉ L₂)

omit [CharZero k] in
/-- A part of the list without the ring `i` does not see its factor. -/
theorem factorsProd_update {L' : List (CompletedChordAlgebra k ι ⊕ Fin m)} {i : Fin m}
    (hi : Sum.inr i ∉ L') (Z : Fin m → CompletedChordAlgebra k ι)
    (y : CompletedChordAlgebra k ι) :
    factorsProd L' (Function.update Z i y) = factorsProd L' Z := by
  refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
  rcases x with a | j
  · rfl
  · have hj : j ≠ i := fun e => hi (e ▸ hx)
    exact Function.update_of_ne hj y Z

omit [CharZero k] in
include hL in
/-- The product as a triple product about the ring `i`. -/
theorem exists_factorsProd_eq (i : Fin m) (Z : Fin m → CompletedChordAlgebra k ι) :
    ∃ L₁ L₂, L = L₁ ++ Sum.inr i :: L₂ ∧ (Sum.inr i ∉ L₁ ∧ Sum.inr i ∉ L₂) ∧ ∀ y,
      factorsProd L (Function.update Z i y) = factorsProd L₁ Z * y * factorsProd L₂ Z := by
  obtain ⟨L₁, L₂, e, h₁, h₂⟩ := hL i
  refine ⟨L₁, L₂, e, ⟨h₁, h₂⟩, fun y => ?_⟩
  rw [← factorsProd_update h₁ Z y, ← factorsProd_update h₂ Z y, e]
  simp [factorsProd, mul_assoc]

omit [CharZero k] in
/-- The product of factors without ends at a ring has none. -/
theorem supportedOn_factorsProd [Fintype ι] {S : Set ι} {L' :
    List (CompletedChordAlgebra k ι ⊕ Fin m)}
    {Z : Fin m → CompletedChordAlgebra k ι}
    (hA : ∀ a, Sum.inl a ∈ L' → CompletedChordAlgebra.SupportedOn k S a)
    (hZ : ∀ i, Sum.inr i ∈ L' → CompletedChordAlgebra.SupportedOn k S (Z i)) :
    CompletedChordAlgebra.SupportedOn k S (factorsProd L' Z) := by
  induction L' with
  | nil =>
    simpa [factorsProd] using (CompletedChordAlgebra.supportedOn_pull (R := k)
      (fun _ : ι => (none : Option (Fin 1))) 1).mono fun s hs => absurd rfl hs
  | cons x L' ih =>
    have hx : factorsProd (x :: L') Z = Sum.elim id Z x * factorsProd L' Z := by
      simp [factorsProd]
    rw [hx]
    refine CompletedChordAlgebra.SupportedOn.mul ?_
      (ih (fun a ha => hA a (List.mem_cons_of_mem _ ha))
        fun i hi => hZ i (List.mem_cons_of_mem _ hi))
    rcases x with a | j
    exacts [hA a List.mem_cons_self, hZ j List.mem_cons_self]

omit [CharZero k] in
/-- Formal sums with the same terms up to degree `d` have products with this property. -/
theorem component_factorsProd_congr (L' : List (CompletedChordAlgebra k ι ⊕ Fin m))
    {Z Z' : Fin m → CompletedChordAlgebra k ι} {d : ℕ}
    (h : ∀ i, ∀ e ≤ d, component (ChordAlgebra.degreePart k ι) e (Z i) =
      component (ChordAlgebra.degreePart k ι) e (Z' i)) :
    ∀ e ≤ d, component (ChordAlgebra.degreePart k ι) e (factorsProd L' Z) =
      component (ChordAlgebra.degreePart k ι) e (factorsProd L' Z') := by
  induction L' with
  | nil => exact fun _ _ => rfl
  | cons x L' ih =>
    intro e he
    simp only [factorsProd, List.map_cons, List.prod_cons, component_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    refine congrArg₂ (· * ·) ?_ (ih p.2 (by omega))
    rcases x with a | j
    exacts [rfl, h j p.1 (by omega)]

variable {Y : Fin m → CompletedChordAlgebra k ι} {T : Fin m → ℕ → CompletedChordAlgebra k ι}
  (hA : ∀ a, Sum.inl a ∈ L → ∀ i : Fin m,
    CompletedChordAlgebra.SupportedOn k {s | comp s ≠ i.succ} a)
  (hY : ∀ i j : Fin m, i ≠ j →
    CompletedChordAlgebra.SupportedOn k {s | comp s ≠ i.succ} (Y j))
  (hT : ∀ i j : Fin m, i ≠ j → ∀ n,
    CompletedChordAlgebra.SupportedOn k {s | comp s ≠ i.succ} (T j n))
  (hring : ∀ i, IsRingFactor u comp o i (Y i) (T i))

variable [Fintype ι]

include hL hA hY hT hring in
/-- The rings of a list paired with given numbers of struts. -/
theorem ringSteps_edgesValue (n : Fin m → ℕ) :
    ∀ (l : List (Fin m)), l.Nodup → ∀ D : ℕ,
      ringSteps k (Fin.cases 0 n) (l.map Fin.succ)
          (edgesValue u comp o (D + (l.map n).sum) (factorsProd L Y)) =
        edgesValue u comp o D
          (factorsProd L fun i => if i ∈ l then T i (n i) else Y i) := by
  intro l
  induction l with
  | nil =>
    intro _ D
    simp [ringSteps]
  | cons i l ih =>
    intro hl D
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, ringSteps, LinearMap.comp_apply, List.map_cons, List.sum_cons,
      ← add_assoc, ih hl, Fin.cases_succ]
    set Z : Fin m → CompletedChordAlgebra k ι := fun j => if j ∈ l then T j (n j) else Y j with hZ
    obtain ⟨L₁, L₂, e, hi', hP⟩ := exists_factorsProd_eq hL i Z
    have hnot : ∀ L', (∃ A B, L = A ++ L' ++ B) → ∀ a, Sum.inl a ∈ L' →
        CompletedChordAlgebra.SupportedOn k {s | comp s ≠ i.succ} a := fun L' hsub a ha => by
      obtain ⟨A, B, h⟩ := hsub
      exact hA a (by simp [h, ha]) i
    have hZs : ∀ L' : List (CompletedChordAlgebra k ι ⊕ Fin m), Sum.inr i ∉ L' → ∀ j,
        Sum.inr j ∈ L' →
        CompletedChordAlgebra.SupportedOn k {s | comp s ≠ i.succ} (Z j) := fun L' hL' j hj => by
      have hne : i ≠ j := fun h => hL' (h ▸ hj)
      simp only [hZ]
      split_ifs
      exacts [hT i j hne _, hY i j hne]
    have key : ∀ y, (fun j => if j ∈ i :: l then T j (n j) else Y j) =
        Function.update Z i (T i (n i)) ∧ (y = Y i → Z = Function.update Z i y) := fun y => by
      refine ⟨funext fun j => ?_, fun hy => ?_⟩
      · by_cases hj : j = i
        · subst hj; simp
        · simp [hZ, hj]
      · rw [hy, show Y i = Z i by simp [hZ, hi], Function.update_eq_self]
    rw [(key (Y i)).1]
    conv_lhs => rw [(key (Y i)).2 rfl]
    rw [hP, hP]
    exact hring i _ _
      (supportedOn_factorsProd (hnot L₁ ⟨[], Sum.inr i :: L₂, by simp [e]⟩) (hZs L₁ hi'.1))
      (supportedOn_factorsProd (hnot L₂ ⟨L₁ ++ [Sum.inr i], [], by simp [e]⟩) (hZs L₂ hi'.2))
      (n i) D

omit [CharZero k] [Fintype ι] in
include hL in
/-- The value of the product as a multilinear map of the factors of the rings. -/
theorem exists_multilinear_factorsProd (d : ℕ) :
    ∃ F : MultilinearMap k (fun _ : Fin m => CompletedChordAlgebra k ι)
        (TangleSpace k (allCircles (Fin (m + 1)))),
      ∀ Z, F Z = edgesValue u comp o d (factorsProd L Z) := by
  refine ⟨MultilinearMap.mk' (fun Z => edgesValue u comp o d (factorsProd L Z))
    (fun Z i x y => ?_) (fun Z i a x => ?_), fun Z => rfl⟩
  · obtain ⟨L₁, L₂, -, -, hP⟩ := exists_factorsProd_eq hL i Z
    rw [hP, hP, hP, mul_add, add_mul, map_add]
  · obtain ⟨L₁, L₂, -, -, hP⟩ := exists_factorsProd_eq hL i Z
    rw [hP, hP, mul_smul_comm, smul_mul_assoc, map_smul]

include hL hA hY hT hring in
/-- **The rings paired.** With weights the factor of every ring becomes the weighted sum of its
series. -/
theorem circlesPairing_edgesValue (a : Fin m → k) {E : Fin m → CompletedChordAlgebra k ι}
    (hTdeg : ∀ i n e, e ≠ n → component (ChordAlgebra.degreePart k ι) e (T i n) = 0)
    (hE : ∀ i e, component (ChordAlgebra.degreePart k ι) e (E i) =
      (a i ^ e / e.factorial) • component (ChordAlgebra.degreePart k ι) e (T i e))
    {N d : ℕ} (hN : d ≤ N) :
    circlesPairing a N d (fun e => edgesValue u comp o e (factorsProd L Y)) =
      TangleSpace.restrictSites k (allCircles (Fin 1)) (allCircles (Fin (m + 1)))
        (e := fun _ : Fin 1 => (0 : Fin (m + 1))) (fun a b _ => Subsingleton.elim a b)
        (fun _ => rfl) (edgesValue u comp o d (factorsProd L E)) := by
  obtain ⟨F, hF⟩ := exists_multilinear_factorsProd u comp o hL d
  set Z : Fin m → CompletedChordAlgebra k ι := fun i =>
    ∑ n ∈ Finset.range (N + 1), (a i ^ n / n.factorial) • T i n with hZdef
  have hZ : edgesValue u comp o d (factorsProd L E) = F Z := by
    rw [hF]
    refine edgesValue_congr u comp o (component_factorsProd_congr L (fun i e he => ?_) d le_rfl)
    simp only [hZdef, map_sum, map_smul]
    rw [hE, Finset.sum_eq_single e (fun n _ hn => by rw [hTdeg i n e hn.symm, smul_zero])
      fun h => absurd (Finset.mem_range.2 (by omega)) h]
  rw [circlesPairing_apply, hZ, hZdef, F.map_sum_finset, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [F.map_smul_univ (fun i => a i ^ n i / (n i).factorial) fun i => T i (n i), map_smul,
    hF, ringsPairing, LinearMap.comp_apply, Fin.sum_univ_def]
  refine congrArg _ (congrArg _ ?_)
  rw [ringSteps_edgesValue u comp o hL hA hY hT hring n _ (List.nodup_finRange m) d]
  simp

end SkeinStructure.LoopExpansion

end
