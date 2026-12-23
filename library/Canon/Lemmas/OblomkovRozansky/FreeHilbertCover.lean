import Canon.Lemmas.OblomkovRozansky.FreeHilbertProjection
import Mathlib.Data.Set.Finite.Range
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The principal open cover of the free flag Hilbert scheme

A chart tuple of words of size `n + 1` is built from one of size `n` by putting in front a word
`a :: w j`, with `w j` one of its words; of size `1` it is the empty word.  There are finitely
many of them, and a triple of upper-triangular matrices and a vector is cyclic exactly if their
minor products generate the unit ideal (`isCyclic_iff_span_cornerMinors_eq_top`).  So the finitely
many principal opens of chart tuples cover the cyclic locus, and the opens of size `n + 1` over
one of size `n` are those of the homogeneous coordinates of the fibre
(`cornerMinors_extend`).
-/

open Matrix

namespace OblomkovRozansky

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The chart tuples of words, by recursion on the size. -/
def chartWords (ι : Type*) : ∀ n, Set (Fin (n + 1) → List ι)
  | 0 => {fun _ => []}
  | n + 1 => Set.range fun p : (ι × Fin (n + 1)) × chartWords ι n =>
      Fin.cons (p.1.1 :: p.2.1 p.1.2) p.2.1

/-- Putting a new word in front of a chart tuple gives a chart tuple. -/
theorem cons_mem_chartWords {n : ℕ} {w : Fin (n + 1) → List ι} (hw : w ∈ chartWords ι n)
    (a : ι) (j : Fin (n + 1)) : Fin.cons (a :: w j) w ∈ chartWords ι (n + 1) :=
  ⟨((a, j), ⟨w, hw⟩), rfl⟩

/-- There are finitely many chart tuples. -/
theorem finite_chartWords (ι : Type*) [Finite ι] : ∀ n, (chartWords ι n).Finite
  | 0 => Set.finite_singleton _
  | n + 1 => by
    have : Finite (chartWords ι n) := finite_chartWords ι n
    exact Set.finite_range _

/-- A chart tuple is suffix-closed. -/
theorem isSuffixClosed_of_mem_chartWords :
    ∀ {n : ℕ} {w : Fin (n + 1) → List ι}, w ∈ chartWords ι n → IsSuffixClosed w
  | 0, w, hw => by
    obtain rfl : w = fun _ => [] := hw
    exact ⟨⟨0, rfl⟩, fun i a l h => by simp at h⟩
  | n + 1, w, hw => by
    obtain ⟨⟨⟨a, j⟩, w', hw'⟩, rfl⟩ := hw
    have h := isSuffixClosed_of_mem_chartWords hw'
    obtain ⟨j₀, hj₀⟩ := h.nil
    refine ⟨⟨j₀.succ, by simpa using hj₀⟩, fun i b l hi => ?_⟩
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, List.cons.injEq] at hi
      exact ⟨j.succ, by simpa using hi.2⟩
    | succ i =>
      obtain ⟨k, hk⟩ := h.tail i b l (by simpa using hi)
      exact ⟨k.succ, by simpa using hk⟩

/-- The minor product is the determinant times the minor product without the first row and
column. -/
theorem cornerMinors_succ {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    cornerMinors M = M.det * cornerMinors (M.submatrix Fin.succ Fin.succ) := by
  rw [cornerMinors, Fin.prod_univ_succ, cornerMinors]
  congr 1
  · exact det_submatrix_equiv_self
      (Equiv.subtypeUnivEquiv fun r : Fin (n + 1) => Fin.zero_le r) M
  · refine Finset.prod_congr rfl fun i _ => ?_
    let e : {r : Fin n // i ≤ r} ≃ {r : Fin (n + 1) // i.succ ≤ r} :=
      Equiv.ofBijective (fun r => ⟨r.1.succ, Fin.succ_le_succ_iff.mpr r.2⟩)
        ⟨fun r s h => Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h)), fun r => by
          obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr
            (ne_of_gt ((Fin.succ_pos i).trans_le r.2))
          exact ⟨⟨k, Fin.succ_le_succ_iff.mp (hk.symm ▸ r.2)⟩, Subtype.ext hk⟩⟩
    rw [cornerMinor, ← det_submatrix_equiv_self e]
    rfl

variable {n : ℕ}

/-- The minor product of a tuple with one more word. -/
theorem cornerMinors_wordMatrix_cons {Z : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    {v : Fin (n + 1) → R} (hZ : ∀ a i, Z a (Fin.succ i) 0 = 0) (l : List ι)
    (w : Fin n → List ι) :
    cornerMinors (wordMatrix Z v (Fin.cons l w)) =
      (wordMatrix Z v (Fin.cons l w)).det *
        cornerMinors (wordMatrix (dropFirst Z) (v ∘ Fin.succ) w) := by
  rw [cornerMinors_succ]
  congr 2
  ext r i
  simp [wordMatrix_apply, ← wordVec_comp_succ hZ]

/-- Over the open of `w`, the open of an extended tuple is that of its homogeneous coordinate. -/
theorem cornerMinors_extend {Z : ι → Matrix (Fin n) (Fin n) R} {v : Fin n → R} (z : ι → R)
    {w : Fin n → List ι} (hw : IsUnit (cornerMinors (wordMatrix Z v w))) (f : FirstRow R ι n)
    (p : FreeWord w) :
    cornerMinors (wordMatrix (extendFamily Z z f) (extendVec v f)
        (Fin.cons (p.1.1 :: w p.1.2) w)) =
      (wordMatrix Z v w).det * cornerMinors (wordMatrix Z v w) *
        (coordMap Z v z w f).2 p := by
  rw [cornerMinors_wordMatrix_cons (extendFamily_succ_zero Z z f),
    det_wordMatrix_extend (isUnit_det_of_cornerMinors hw), dropFirst_extendFamily,
    extendVec_comp_succ]
  ring

/-- Over a field, some chart minor product of a cyclic triple is nonzero. -/
theorem IsCyclic.exists_mem_chartWords {k : Type*} [Field k] :
    ∀ {n : ℕ} {Z : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) k} {v : Fin (n + 1) → k},
      IsCyclic Z v → (∀ a, (Z a).BlockTriangular id) →
      ∃ w ∈ chartWords ι n, cornerMinors (wordMatrix Z v w) ≠ 0
  | 0, Z, v, h, _ => by
    refine ⟨_, Set.mem_singleton _, ?_⟩
    have hv : v 0 ≠ 0 := by
      intro h0
      have hv' : v = 0 := funext fun i => by rw [Fin.fin_one_eq_zero i, h0, Pi.zero_apply]
      have hbot := h ⊥ (by simp [hv']) fun a x hx => by simp_all
      have h1 : (Pi.single 0 1 : Fin (0 + 1) → k) ∈ (⊥ : Submodule k (Fin (0 + 1) → k)) :=
        hbot ▸ Submodule.mem_top
      simpa using congrFun ((Submodule.mem_bot k).mp h1) 0
    rwa [cornerMinors_succ, cornerMinors, Fin.prod_univ_zero, mul_one, det_fin_one]
  | n + 1, Z, v, h, hZ => by
    have hZ' : ∀ a i, Z a (Fin.succ i) 0 = 0 := fun a i => hZ a (Fin.succ_pos i)
    obtain ⟨w, hw, hne⟩ := (h.dropFirst hZ').exists_mem_chartWords
      fun a r s hrs => hZ a (Fin.succ_lt_succ_iff.mpr hrs)
    have hdet := isUnit_det_of_cornerMinors (Ne.isUnit hne)
    have hspan := (isCyclic_iff_span_det_eq_top hZ' hdet
      (isSuffixClosed_of_mem_chartWords hw).nil).mp h
    by_contra hcon
    push Not at hcon
    refine bot_ne_top (α := Ideal k) (le_antisymm bot_le ?_)
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨⟨a, j⟩, rfl⟩
    have := hcon _ (cons_mem_chartWords hw a j)
    rw [cornerMinors_wordMatrix_cons hZ', mul_eq_zero] at this
    exact this.resolve_right hne

/-- **The cover.**  A triple of upper-triangular matrices and a vector is cyclic exactly if its
chart minor products generate the unit ideal. -/
theorem isCyclic_iff_span_cornerMinors_eq_top {Z : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    {v : Fin (n + 1) → R} (hZ : ∀ a, (Z a).BlockTriangular id) :
    IsCyclic Z v ↔ Ideal.span
      ((fun w => cornerMinors (wordMatrix Z v w)) '' chartWords ι n) = ⊤ := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hcon
    let := Ideal.Quotient.field m
    obtain ⟨w, hw, hne⟩ := (h.map (Ideal.Quotient.mk m)).exists_mem_chartWords
      fun a r s hrs => by simp [hZ a hrs]
    refine hne ?_
    rw [cornerMinors_wordMatrix_map, Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span ⟨w, hw, rfl⟩)
  · intro h W hv hW
    refine eq_top_iff.mpr fun x _ => ?_
    suffices hle : Ideal.span ((fun w => cornerMinors (wordMatrix Z v w)) '' chartWords ι n) ≤
        W.comap (LinearMap.toSpanSingleton R _ x) by
      simpa using hle (h ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span _)
    rw [Ideal.span_le]
    rintro _ ⟨w, -, rfl⟩
    show cornerMinors (wordMatrix Z v w) • x ∈ W
    have hx : (wordMatrix Z v w).det • x =
        ∑ i, ((wordMatrix Z v w).adjugate *ᵥ x) i • wordVec Z v (w i) := by
      conv_lhs => rw [← one_mulVec x, ← smul_mulVec, ← mul_adjugate, ← mulVec_mulVec]
      funext r
      simp [mulVec, dotProduct, wordMatrix_apply, mul_comm]
    rw [cornerMinors_succ, mul_comm, mul_smul, hx]
    exact W.smul_mem _ (sum_mem fun i _ => W.smul_mem _ (wordVec_mem hv hW _))

end OblomkovRozansky
