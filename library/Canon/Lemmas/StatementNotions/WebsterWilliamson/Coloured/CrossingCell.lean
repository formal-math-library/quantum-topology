import Canon.Lemmas.Soergel.Singular.CableModel
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MatrixStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordWeb
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearStack

/-!
# The open cells of coloured crossings

At the level zero, the strands of a letter merge in one vertex. Its matrix has a square block below
the diagonal, whose size is the colour of the second strand. The matrix lies in the open cell if
this block is invertible.

## Main definitions

* `WebsterWilliamson.colouredWeb μ w`: the web of a closed coloured braid.
* `WebsterWilliamson.letterCorner μ w t`: the square block of a letter.
* `WebsterWilliamson.letterCell μ w t k`: the open cell of a letter.
-/

noncomputable section

namespace WebsterWilliamson

open Soergel Braid.BraidGroup

variable {N n : ℕ}

/-- The index lies in the interval of a strand. -/
def InStrand (ν : Fin n → ℕ) (s : Fin n) (p : ℕ) : Prop :=
  ∑ r ∈ Finset.Iio s, ν r ≤ p ∧ p < ∑ r ∈ Finset.Iic s, ν r

variable {ν : Fin n → ℕ} {s : Fin n}

theorem intervals_eq_of_inStrand {p q : Fin N} (hp : InStrand ν s p) (hq : InStrand ν s q) :
    intervals (colourStarts ν) p = intervals (colourStarts ν) q := by
  rw [intervals_eq_iff]
  rintro _ ⟨t, rfl⟩
  obtain h | h := le_or_gt t s
  · have := Finset.sum_le_sum_of_subset (f := ν) (Finset.Iio_subset_Iio h)
    exact iff_of_true (this.trans hp.1) (this.trans hq.1)
  · have : Finset.Iic s ⊆ Finset.Iio t := fun r hr ↦
      Finset.mem_Iio.2 ((Finset.mem_Iic.1 hr).trans_lt h)
    have := Finset.sum_le_sum_of_subset (f := ν) this
    exact iff_of_false (hp.2.trans_le this).not_ge (hq.2.trans_le this).not_ge

theorem InStrand.of_intervals_eq {K : Set ℕ} (hK : colourStarts ν ⊆ K) (hN : ∑ r, ν r = N)
    {p q : Fin N} (hp : InStrand ν s p) (h : intervals K p = intervals K q) : InStrand ν s q := by
  rw [intervals_eq_iff] at h
  refine ⟨(h _ (hK ⟨s, rfl⟩)).1 hp.1, lt_of_not_ge fun hq ↦ ?_⟩
  obtain hs | hs := (Nat.succ_le_of_lt s.2).eq_or_lt
  · refine hq.not_gt (q.2.trans_eq (hN.symm.trans (Finset.sum_congr ?_ fun _ _ ↦ rfl)))
    exact (Finset.eq_univ_of_forall fun r ↦ Finset.mem_Iic.2 (Fin.le_def.2 (by omega))).symm
  · have e : Finset.Iic s = Finset.Iio (⟨s + 1, hs⟩ : Fin n) := by
      ext r
      rw [Finset.mem_Iic, Finset.mem_Iio]
      exact Nat.lt_succ_iff.symm
    exact hp.2.not_ge (by
      rw [e] at hq ⊢
      exact (h _ (hK ⟨_, rfl⟩)).2 hq)

/-- The indices of a strand. -/
def strand (ν : Fin n → ℕ) (s : Fin n) {m : ℕ} (hm : ν s = m) (hN : ∑ r, ν r = N) :
    Fin m ↪ Fin N where
  toFun i := ⟨∑ r ∈ Finset.Iio s, ν r + i, by
    have := Finset.sum_le_sum_of_subset (f := ν) (Finset.subset_univ (Finset.Iic s))
    rw [sum_Iic] at this
    omega⟩
  inj' i j h := Fin.ext (Nat.add_left_cancel congr(($h : ℕ)))

theorem inStrand_iff {m : ℕ} (hm : ν s = m) (hN : ∑ r, ν r = N) (p : Fin N) :
    InStrand ν s p ↔ p ∈ Set.range (strand ν s hm hN) := by
  rw [InStrand, sum_Iic, hm]
  refine ⟨fun h ↦ ⟨⟨p - ∑ r ∈ Finset.Iio s, ν r, by omega⟩, Fin.ext (Nat.add_sub_cancel' h.1)⟩, ?_⟩
  rintro ⟨i, rfl⟩
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.2 _⟩

/-- The square block below the diagonal of the matrix of a letter at the level zero. -/
def closedWeb.corner {m : ℕ} {ν : Fin (m + 1) → Fin n → ℕ} {a b : Fin (m + 1)} (hab : b + 1 = a)
    {μ : Fin n → ℕ} {j : Fin (n - 1)} (h₀ : ν b = μ) (h₁ : ν a = levelColours μ j 0)
    (h₂ : ν (a + 1) = μ ∘ adjSwap n j) (hN : ∑ r, μ r = N) :
    (closedWeb (N := N) fun a ↦ colourStarts (ν a)).Corner (μ (hi n j)) where
  vertex := a
  row := strand μ (hi n j) rfl hN
  col := strand (μ ∘ adjSwap n j) (lo n j) (Singular.colour_swap_lo μ j)
    ((Equiv.sum_comp (adjSwap n j) μ).trans hN)
  exists_row i q h := by
    refine (inStrand_iff rfl hN q).1 (.of_intervals_eq ?_ hN ((inStrand_iff rfl hN _).2 ⟨i, rfl⟩) h)
    exact fun c hc ↦ ⟨b, .inr hab, (congrArg colourStarts h₀).symm.subset hc⟩
  exists_col i q h := by
    have hN' := (Equiv.sum_comp (adjSwap n j) μ).trans hN
    have hm := Singular.colour_swap_lo μ j
    refine (inStrand_iff hm hN' q).1
      (.of_intervals_eq ?_ hN' ((inStrand_iff hm hN' _).2 ⟨i, rfl⟩) h)
    exact fun c hc ↦ ⟨a + 1, .inl rfl, (congrArg colourStarts h₂).symm.subset hc⟩
  vertex_eq i i' := by
    have h : ∑ r ∈ Finset.Iio (lo n j), levelColours μ j 0 r = ∑ r ∈ Finset.Iio (lo n j), μ r :=
      sum_Iio_lo j fun _ ↦ levelColours_of_ne μ j 0
    have h' : ∑ r ∈ Finset.Iio (lo n j), (μ ∘ adjSwap n j) r = ∑ r ∈ Finset.Iio (lo n j), μ r :=
      sum_Iio_lo j fun _ hr hr' ↦ congrArg μ (Singular.adjSwap_apply_of_ne j hr hr')
    have key (p : Fin N) (hp : ∑ r ∈ Finset.Iio (lo n j), μ r ≤ p)
        (hp' : p < ∑ r ∈ Finset.Iio (lo n j), μ r + (μ (lo n j) + μ (hi n j))) :
        InStrand (levelColours μ j 0) (hi n j) p := by
      rw [InStrand, sum_Iic, sum_Iio_hi, h, levelColours_lo, levelColours_hi]
      omega
    change intervals (colourStarts (ν a)) _ = intervals (colourStarts (ν a)) _
    rw [h₁]
    refine intervals_eq_of_inStrand (key _ ?_ ?_) (key _ ?_ ?_)
    all_goals simp only [strand, Function.Embedding.coeFn_mk, sum_Iio_hi, h']; omega

section Word

variable (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin w.length)

/-- The web of a closed coloured braid. The strands of every letter merge in a vertex. -/
def colouredWeb : Web (∑ r, μ r) := closedWeb fun a ↦ colourStarts (wordColours μ w 0 a)

instance : Fintype (colouredWeb μ w).Vertex := inferInstanceAs (Fintype (Fin _))

instance : Fintype (colouredWeb μ w).Edge := inferInstanceAs (Fintype (Fin _))

/-- The colour of the second strand of a letter. -/
abbrev letterSize : ℕ := Singular.endColours (w.take t) μ (hi n w[t].1)

/-- The square block below the diagonal of the matrix of a letter. -/
def letterCorner : (colouredWeb μ w).Corner (letterSize μ w t) :=
  closedWeb.corner (letterStart_add_one t) (wordColours_letterStart μ w 0 t.castSucc)
    (wordColours_letterMiddle μ w 0 t) ((congrArg _ (letterMiddle_add_one t)).trans
      ((wordColours_letterStart μ w 0 t.succ).trans (endColours_take_succ μ t)))
    (Singular.sum_endColours μ rfl _)

/-- The open cell of a letter: the square block below the diagonal is invertible. -/
def letterCell (k : Type) [CommRing k] : QuotientStack.OpenPart ((colouredWeb μ w).stack k) :=
  ((matrixStack.determinant _ k).pullback ((letterCorner μ w t).map k)).openPart

end Word

end WebsterWilliamson
