/-
Bounds on the vertex number by the power of `ħ`.
-/
import Canon.FieldTheoryResults.BVBFV.VertexSum
import Canon.FieldTheory.BVBFV.ResidualPushforward
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# Setting the vertex variable to one

If on every list the number of vertices is bounded by twice the power of `ħ` plus the weight of
the list, the vertex variable may be set to one.  Products, exponentials, substitutions that keep
the weights and Gaussian averages keep bounds of this kind.

## Main definitions

* `QuantisationTheory.BVBFV.HasOrderBound`: the bound for one series.
* `QuantisationTheory.BVBFV.HasWeightBound`: the bound for a functional.

## Main results

* `QuantisationTheory.BVBFV.exists_isValueAtOne`: the value at one.
* `QuantisationTheory.BVBFV.HasWeightBound.of_isSeriesExpectation`: Gaussian averages.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical
open BVBFV FieldTheoryResults.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The number of vertices of a series is at most twice the power of `ħ` plus `C`. -/
def HasOrderBound (C : ℤ) (x : StateRing) : Prop :=
  ∀ (K : ℕ) (e : ℤ), (PowerSeries.coeff K x).coeff e ≠ 0 → (K : ℤ) ≤ 2 * e + C

theorem hasOrderBound_zero (C : ℤ) : HasOrderBound C 0 := fun K e h => by simp at h

theorem HasOrderBound.mono {C C' : ℤ} {x : StateRing} (hx : HasOrderBound C x) (h : C ≤ C') :
    HasOrderBound C' x :=
  fun K e he => (hx K e he).trans (by omega)

theorem HasOrderBound.add {C : ℤ} {x y : StateRing} (hx : HasOrderBound C x)
    (hy : HasOrderBound C y) : HasOrderBound C (x + y) := fun K e he => by
  by_contra h
  simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
  rw [not_imp_comm.1 (hx K e) h, not_imp_comm.1 (hy K e) h, add_zero] at he
  exact he rfl

theorem HasOrderBound.listSum {C : ℤ} {L : List StateRing} (h : ∀ x ∈ L, HasOrderBound C x) :
    HasOrderBound C L.sum := by
  induction L with
  | nil => exact hasOrderBound_zero C
  | cons a L ih =>
    rw [List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem HasOrderBound.sum {α : Type*} {C : ℤ} {s : Finset α} {f : α → StateRing}
    (h : ∀ a ∈ s, HasOrderBound C (f a)) : HasOrderBound C (∑ a ∈ s, f a) :=
  Finset.sum_induction f _ (fun _ _ => HasOrderBound.add) (hasOrderBound_zero C) h

theorem HasOrderBound.mul {C C' : ℤ} {x y : StateRing} (hx : HasOrderBound C x)
    (hy : HasOrderBound C' y) : HasOrderBound (C + C') (x * y) := fun K e he => by
  rw [PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at he
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hne))
  have h1 := hx p.1 a (Finsupp.mem_support_iff.1 ha)
  have h2 := hy p.2 b (Finsupp.mem_support_iff.1 hb)
  have hK := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  omega

/-- A monomial in `ħ` without vertices. -/
theorem hasOrderBound_constantCoefficient (c : ℂ) (k : ℤ) :
    HasOrderBound (-2 * k) (constantCoefficient c k) := fun K e he => by
  rw [constantCoefficient, PowerSeries.coeff_C] at he
  split at he
  · next hK =>
    rw [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at he
    split at he
    · omega
    · exact absurd rfl he
  · exact absurd (by simp) he

theorem constantCoefficient_one_zero : constantCoefficient 1 0 = 1 := by
  simp [constantCoefficient, hbarMonomial]

theorem hasOrderBound_algebraMap (r : ℝ) : HasOrderBound 0 (algebraMap ℝ StateRing r) := by
  have h : algebraMap ℝ StateRing r = constantCoefficient (r : ℂ) 0 := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ StateRing, PowerSeries.algebraMap_apply,
      constantCoefficient, hbarMonomial, LaurentPolynomial.T_zero, mul_one]
    rfl
  rw [h]
  simpa using hasOrderBound_constantCoefficient (r : ℂ) 0

theorem HasOrderBound.smul {C : ℤ} {x : StateRing} (r : ℝ) (hx : HasOrderBound C x) :
    HasOrderBound C (r • x) := by
  rw [Algebra.smul_def, ← zero_add C]
  exact (hasOrderBound_algebraMap r).mul hx

theorem hasOrderBound_koszulSign (a b : ℤ) : HasOrderBound 0 (koszulSign StateRing a b) := by
  have h : koszulSign StateRing a b = algebraMap ℝ StateRing (koszulSign ℝ a b) := by
    rw [koszulSign, koszulSign, map_intCast]
  rw [h]
  exact hasOrderBound_algebraMap _

/-- The vertex number is bounded by twice the power of `ħ` plus the weight of the list and a
constant. -/
def HasWeightBound {G : GradedSpace} (w : G.Point → ℕ) (c : ℤ)
    (f : List G.Point → StateRing) : Prop :=
  ∀ l, HasOrderBound (((l.map w).sum : ℕ) + c) (f l)

/-- **The value at one exists.** -/
theorem exists_isValueAtOne {G : GradedSpace} {w : G.Point → ℕ} {c : ℤ}
    {f : List G.Point → StateRing} (hf : HasWeightBound w c f) : ∃ f', IsValueAtOne f f' := by
  have hfin : ∀ l e, {K : ℕ | (PowerSeries.coeff K (f l)).coeff e ≠ 0}.Finite := fun l e =>
    (Set.finite_Iic (2 * e + (((l.map w).sum : ℕ) + c)).toNat).subset fun K hK => by
      have := hf l K e hK
      exact Set.mem_Iic.2 (by omega)
  refine ⟨fun l => HahnSeries.ofSuppBddBelow
    (fun e => ∑ᶠ K : ℕ, (PowerSeries.coeff K (f l)).coeff e)
    ⟨-|((l.map w).sum : ℕ) + c|, fun e he => ?_⟩, fun l e => ⟨hfin l e, rfl⟩⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (PowerSeries.coeff K (f l)).coeff e ≠ 0 := by
    by_contra! h
    exact he (finsum_eq_zero_of_forall_eq_zero h)
  have := hf l K e hK
  have := le_abs_self (((l.map w).sum : ℕ) + c : ℤ)
  have := abs_nonneg (((l.map w).sum : ℕ) + c : ℤ)
  omega

variable {G : GradedSpace.{0}} {w : G.Point → ℕ}

/-- The weights of the two parts of a division add up. -/
theorem sum_weight_of_mem_splits : ∀ {l : List G.Point}
    {s : List G.Point × List G.Point × StateRing}, s ∈ splits StateRing l →
      (s.1.map w).sum + (s.2.1.map w).sum = (l.map w).sum ∧ HasOrderBound 0 s.2.2
  | [], s, hs => by
    obtain rfl := List.mem_singleton.1 hs
    exact ⟨rfl, by simpa using hasOrderBound_algebraMap 1⟩
  | x :: l, s, hs => by
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨h1, h2⟩ := sum_weight_of_mem_splits ht
    rcases List.mem_pair.1 hs with rfl | rfl
    · exact ⟨by simp only [List.map_cons, List.sum_cons]; omega, h2⟩
    · exact ⟨by simp only [List.map_cons, List.sum_cons]; omega,
        by simpa using (hasOrderBound_koszulSign _ _).mul h2⟩

theorem HasWeightBound.mul {c c' : ℤ} {f g : List G.Point → StateRing}
    (hf : HasWeightBound w c f) (hg : HasWeightBound w c' g) :
    HasWeightBound w (c + c') (mul f g) := fun l => by
  refine HasOrderBound.listSum fun x hx => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2⟩ := sum_weight_of_mem_splits (w := w) hs
  exact (h2.mul ((hf s.1).mul (hg s.2.1))).mono (by omega)

theorem hasWeightBound_one : HasWeightBound w 0 (one : List G.Point → StateRing) := fun l => by
  rw [one]
  split
  · exact (by simpa using hasOrderBound_algebraMap 1 : HasOrderBound 0 (1 : StateRing)).mono
      (by omega)
  · exact hasOrderBound_zero _

theorem HasWeightBound.exp {f : List G.Point → StateRing} (hf : HasWeightBound w 0 f) :
    HasWeightBound w 0 (exp f) := fun l => by
  have h₀ : HasWeightBound w 0 fun k => if k.length = 0 then 0 else f k := fun k => by
    dsimp only
    split
    exacts [hasOrderBound_zero _, hf k]
  have hp : ∀ m, HasWeightBound w 0 (pow (fun k => if k.length = 0 then 0 else f k) m) := by
    intro m
    induction m with
    | zero => exact hasWeightBound_one
    | succ m ih => rw [← add_zero (0 : ℤ)]; exact h₀.mul ih
  exact HasOrderBound.sum fun m _ => (hp m l).smul _

theorem HasWeightBound.comap {G' : GradedSpace.{0}} {w' : G'.Point → ℕ} {c : ℤ}
    (L : GradedMap G' G 0) (hL : ∀ x, ∀ y ∈ L.apply x, w y ≤ w' x)
    {f : List G.Point → StateRing} (hf : HasWeightBound w c f) :
    HasWeightBound w' c (comap L f) := by
  have hch : ∀ (l : List G'.Point), ∀ k ∈ L.choices l, (k.map w).sum ≤ (l.map w').sum := by
    intro l
    induction l with
    | nil => simp [GradedMap.choices]
    | cons x l ih =>
      intro k hk
      obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
      have := hL x y hy
      have := ih k' hk'
      simp only [List.map_cons, List.sum_cons]
      omega
  intro l
  refine HasOrderBound.listSum fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  have := hch l k hk
  exact (hf k).mono (by omega)

/-- A term of a Gaussian average keeps the bound: each contraction costs the weight of two lines
and gains a power of `ħ`. -/
theorem HasWeightBound.contraction_term {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
    {w : (G.prod (lineSpace de)).Point → ℕ} {c : ℤ}
    {g : List (G.prod (lineSpace de)).Point → StateRing}
    (hw : ∀ r, w ⟨Sum.inr r, (1 : ℝ)⟩ ≤ 1) (hg : HasWeightBound w c g) (z : ℂ) (j : ℕ) :
    HasWeightBound (fun x => w ⟨Sum.inl x.1, x.2⟩) c fun l =>
      constantCoefficient z j *
        (seriesContraction de q G)^[j] g (l.map fun x => ⟨Sum.inl x.1, x.2⟩) := by
  have hj : HasWeightBound w (c + 2 * j) ((seriesContraction de q G)^[j] g) := by
    induction j with
    | zero => simpa using hg
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      intro l
      refine HasOrderBound.sum fun r _ => HasOrderBound.sum fun s _ => HasOrderBound.smul _
        ((ih _).mono ?_)
      have := hw r
      have := hw s
      simp only [List.map_cons, List.sum_cons]
      push_cast
      omega
  intro l
  have h := hj (l.map fun x => ⟨Sum.inl x.1, x.2⟩)
  rw [List.map_map] at h
  exact ((hasOrderBound_constantCoefficient _ j).mul h).mono (by
    show _ ≤ _
    simp only [Function.comp_def]
    omega)

/-- **Gaussian averages keep the bound**. -/
theorem HasWeightBound.of_isSeriesExpectation {m : ℕ} {de : Fin m → ℤ}
    {q : Matrix (Fin m) (Fin m) ℝ} {w : (G.prod (lineSpace de)).Point → ℕ} {c : ℤ}
    {g : List (G.prod (lineSpace de)).Point → StateRing} {Ψ₀ : List G.Point → StateRing}
    (hw : ∀ r, w ⟨Sum.inr r, (1 : ℝ)⟩ ≤ 1) (hg : HasWeightBound w c g)
    (h : IsSeriesExpectation de q G g Ψ₀) :
    HasWeightBound (fun x => w ⟨Sum.inl x.1, x.2⟩) c Ψ₀ := by
  intro l K e he
  obtain ⟨-, hK⟩ := h l K
  rw [hK] at he
  by_contra hlt
  refine he (finsum_induction (fun p : LaurentPolynomial ℂ => p.coeff e = 0) (by simp)
    (fun a b ha hb => by simp [ha, hb]) fun j => ?_)
  by_contra hne
  refine hlt (HasWeightBound.contraction_term (q := q) hw hg
    ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j l K e ?_)
  rwa [constantCoefficient, PowerSeries.coeff_C_mul]

end QuantisationTheory.BVBFV
