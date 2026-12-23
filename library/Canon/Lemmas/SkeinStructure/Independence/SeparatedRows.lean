/-
Operators that add boxes, on diagrams with separated rows.
-/
import Canon.Lemmas.Young.Covers
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Operators on diagrams with separated rows

Let `e μ` be a family of vectors indexed by Young diagrams and `tallSpan e L` the span of those with
more than `L` rows.  An operator is a row operator of step `m` if it preserves this span and, on a
diagram with `L` rows more than `m` apart, is modulo the span a sum over the rows of the lengthening
of that row by `m`, with a coefficient that depends on the length of that row only.  The commutator
of two row operators is one.

## Main results

* `SkeinStructure.IsRowOp.commutator`: the commutator.
* `SkeinStructure.isRowOp_cover`: the sum over the added boxes.
* `SkeinStructure.isRowOp_content`: the sum of the powers of the contents.
-/

noncomputable section

namespace SkeinStructure

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {L : ℕ}

/-- Each row is more than `g` longer than the rows below it. -/
def Gap (g : ℕ) (lam : Fin L → ℕ) : Prop :=
  ∀ i j, i < j → lam j + g < lam i

/-- The gaps shrink by what is added. -/
theorem Gap.add {g h : ℕ} {lam μ : Fin L → ℕ} (hl : Gap (g + h) lam) (hμ : ∀ i, μ i ≤ h) :
    Gap g (lam + μ) := fun i j hij => by
  have := hl i j hij
  have := hμ j
  simp only [Pi.add_apply]
  omega

/-- A smaller gap suffices. -/
theorem Gap.mono {g h : ℕ} {lam : Fin L → ℕ} (hl : Gap g lam) (hle : h ≤ g) : Gap h lam :=
  fun i j hij => by have := hl i j hij; omega

/-- Separated rows are those of a partition. -/
theorem Gap.antitone {g : ℕ} {lam : Fin L → ℕ} (hl : Gap g lam) : Antitone lam := fun i j hij => by
  rcases hij.eq_or_lt with rfl | h
  · rfl
  · have := hl i j h; omega

/-- The cells `(i, c)` with `c < lam i`. -/
def rowCells (lam : Fin L → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ.sigma fun i => Finset.range (lam i)).image fun p => ((p.1 : ℕ), p.2)

/-- Membership in the cells of a list of rows. -/
theorem mem_rowCells {lam : Fin L → ℕ} {a : ℕ × ℕ} :
    a ∈ rowCells lam ↔ ∃ i : Fin L, (i : ℕ) = a.1 ∧ a.2 < lam i := by
  simp only [rowCells, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨i, c⟩, hc, rfl⟩; exact ⟨i, rfl, hc⟩
  · rintro ⟨i, hi, hc⟩; exact ⟨⟨i, a.2⟩, hc, by rw [hi]⟩

/-- A sum over the cells of a list of rows. -/
theorem sum_rowCells {M : Type*} [AddCommMonoid M] (lam : Fin L → ℕ) (f : ℕ × ℕ → M) :
    ∑ a ∈ rowCells lam, f a = ∑ i : Fin L, ∑ c ∈ Finset.range (lam i), f ((i : ℕ), c) := by
  rw [rowCells, Finset.sum_image, Finset.sum_sigma]
  rintro ⟨i, c⟩ _ ⟨i', c'⟩ _ h
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
  obtain rfl := Fin.ext h1
  obtain rfl : c = c' := h2
  rfl

/-- The diagram with the row lengths `lam`, for antitone `lam`. -/
def rowsDiagram (lam : Fin L → ℕ) : YoungDiagram :=
  if h : Antitone lam then YoungDiagram.ofRowLens (List.ofFn lam) (List.sortedGE_ofFn_iff.2 h)
  else ⊥

/-- The cells of the diagram of antitone rows. -/
theorem cells_rowsDiagram {lam : Fin L → ℕ} (h : Antitone lam) :
    (rowsDiagram lam).cells = rowCells lam := by
  ext a
  rw [rowsDiagram, dif_pos h, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, mem_rowCells]
  constructor
  · rintro ⟨hi, hc⟩
    exact ⟨⟨a.1, by simpa using hi⟩, rfl, by simpa using hc⟩
  · rintro ⟨i, hi, hc⟩
    refine ⟨by simp [← hi], ?_⟩
    simpa [← hi] using hc

/-- Antitone lists of rows are determined by their diagrams. -/
theorem rowsDiagram_injOn {lam μ : Fin L → ℕ} (hl : Antitone lam) (hm : Antitone μ)
    (h : rowsDiagram lam = rowsDiagram μ) : lam = μ := by
  have hc : rowCells lam = rowCells μ := by
    rw [← cells_rowsDiagram hl, ← cells_rowsDiagram hm, h]
  funext i
  have key : ∀ c, c < lam i ↔ c < μ i := fun c => by
    have := Finset.ext_iff.1 hc ((i : ℕ), c)
    simpa [mem_rowCells, Fin.val_inj] using this
  have h1 := key (lam i)
  have h2 := key (μ i)
  omega

/-- The span of the vectors of the diagrams with more than `L` rows. -/
def tallSpan (e : YoungDiagram → V) (L : ℕ) : Submodule K V :=
  Submodule.span K (e '' {μ | (L, 0) ∈ μ})

/-- A diagram with at most `L` rows is not tall. -/
theorem not_mem_rowsDiagram {lam : Fin L → ℕ} (h : Antitone lam) (c : ℕ) :
    (L, c) ∉ rowsDiagram lam := by
  rw [← YoungDiagram.mem_cells, cells_rowsDiagram h, mem_rowCells]
  rintro ⟨i, hi, -⟩
  exact absurd hi i.2.ne

/-- The coordinate of a diagram with at most `L` rows kills the tall ones. -/
theorem exists_coordinate {e : YoungDiagram → V} (he : LinearIndependent K e) {lam : Fin L → ℕ}
    (hl : Antitone lam) :
    ∃ φ : V →ₗ[K] K, (∀ w ∈ tallSpan (K := K) e L, φ w = 0) ∧
      ∀ μ, Antitone μ → φ (e (rowsDiagram μ)) = if μ = lam then 1 else 0 := by
  classical
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Finsupp.lapply (rowsDiagram lam)).comp he.repr)
  have he' : ∀ ν, φ (e ν) = if ν = rowsDiagram lam then 1 else 0 := fun ν => by
    have h := DFunLike.congr_fun hφ ⟨e ν, Submodule.subset_span (Set.mem_range_self ν)⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he.repr_eq_single ν _ rfl,
      Finsupp.lapply_apply, Finsupp.single_apply] at h
    exact h
  refine ⟨φ, fun w hw => ?_, fun μ hμ => ?_⟩
  · induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨ν, hν, rfl⟩ := hw
      rw [he', if_neg]
      rintro rfl
      exact not_mem_rowsDiagram hl 0 hν
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul c _ _ h1 => rw [map_smul, h1, smul_zero]
  · rw [he']
    refine if_congr ⟨fun h => rowsDiagram_injOn hμ hl h, ?_⟩ rfl rfl
    rintro rfl; rfl

variable (e : YoungDiagram → V)

/-- `A` is a row operator of step `m` with the coefficients `a i (lam i)`. -/
structure IsRowOp (A : Module.End K V) (m : ℕ) (a : Fin L → ℕ → K) : Prop where
  /-- The tall diagrams are preserved. -/
  map_tall : ∀ w ∈ tallSpan (K := K) e L, A w ∈ tallSpan (K := K) e L
  /-- The value on separated rows. -/
  apply_rows : ∀ lam : Fin L → ℕ, Gap m lam →
    A (e (rowsDiagram lam)) -
      ∑ i, a i (lam i) • e (rowsDiagram (lam + Pi.single i m)) ∈ tallSpan (K := K) e L

variable {e}

/-- A multiple of a row operator. -/
theorem IsRowOp.smul {A : Module.End K V} {m : ℕ} {a : Fin L → ℕ → K} (h : IsRowOp e A m a)
    (c : K) {b : Fin L → ℕ → K} (hb : ∀ i l, b i l = c * a i l) : IsRowOp e (c • A) m b where
  map_tall w hw := Submodule.smul_mem _ c (h.map_tall w hw)
  apply_rows lam hl := by
    simpa [hb, smul_sub, Finset.smul_sum, smul_smul] using
      Submodule.smul_mem _ c (h.apply_rows lam hl)

/-- The product of two row operators on separated rows. -/
theorem IsRowOp.mul_apply {A B : Module.End K V} {m l : ℕ} {a b : Fin L → ℕ → K}
    (hA : IsRowOp e A m a) (hB : IsRowOp e B l b) {lam : Fin L → ℕ} (hl : Gap (m + l) lam) :
    A (B (e (rowsDiagram lam))) -
      ∑ i, ∑ k, (b i (lam i) * a k ((lam + Pi.single i l : Fin L → ℕ) k)) •
        e (rowsDiagram (lam + Pi.single i l + Pi.single k m)) ∈ tallSpan (K := K) e L := by
  have h1 := hA.map_tall _ (hB.apply_rows lam (hl.mono (by omega)))
  have h2 : ∀ i, b i (lam i) • (A (e (rowsDiagram (lam + Pi.single i l))) -
      ∑ k, a k ((lam + Pi.single i l : Fin L → ℕ) k) •
        e (rowsDiagram (lam + Pi.single i l + Pi.single k m))) ∈ tallSpan (K := K) e L :=
    fun i => Submodule.smul_mem _ _ (hA.apply_rows _ (hl.add fun k => by
      rcases eq_or_ne k i with rfl | h <;> simp [*]))
  convert add_mem h1 (sum_mem fun i (_ : i ∈ Finset.univ) => h2 i) using 1
  simp only [map_sub, map_sum, map_smul, smul_sub, Finset.smul_sum, smul_smul,
    Finset.sum_sub_distrib]
  abel

/-- The commutator of two row operators acts on one row at a time. -/
theorem IsRowOp.commutator {A B : Module.End K V} {m l : ℕ} {a b c : Fin L → ℕ → K}
    (hA : IsRowOp e A m a) (hB : IsRowOp e B l b)
    (hc : ∀ i n, c i n = b i n * a i (n + l) - a i n * b i (n + m)) :
    IsRowOp e (A * B - B * A) (m + l) c where
  map_tall w hw := sub_mem (hA.map_tall _ (hB.map_tall _ hw)) (hB.map_tall _ (hA.map_tall _ hw))
  apply_rows lam hl := by
    classical
    have h := sub_mem (hA.mul_apply hB hl) (hB.mul_apply hA (hl.mono (add_comm l m).le))
    let F : Fin L → Fin L → V := fun i k =>
      (b i (lam i) * a k ((lam + Pi.single i l : Fin L → ℕ) k)) •
        e (rowsDiagram (lam + Pi.single i l + Pi.single k m))
    let G : Fin L → Fin L → V := fun i k =>
      (a i (lam i) * b k ((lam + Pi.single i m : Fin L → ℕ) k)) •
        e (rowsDiagram (lam + Pi.single i m + Pi.single k l))
    have hFG : ∀ i k, F i k - G k i =
        if i = k then c i (lam i) • e (rowsDiagram (lam + Pi.single i (m + l))) else 0 := by
      intro i k
      rcases eq_or_ne i k with rfl | hne
      · simp only [F, G, if_true, Pi.add_apply, Pi.single_eq_same, add_assoc, ← Pi.single_add,
          add_comm l m, ← sub_smul, hc]
      · simp only [F, G, if_neg hne, Pi.add_apply, Pi.single_eq_of_ne hne,
          Pi.single_eq_of_ne hne.symm, add_zero, mul_comm (b i (lam i)),
          add_right_comm lam (Pi.single i l), sub_self]
    have hsum : ∑ i, ∑ k, F i k - ∑ i, ∑ k, G i k =
        ∑ i, c i (lam i) • e (rowsDiagram (lam + Pi.single i (m + l))) := by
      rw [Finset.sum_comm (f := G), ← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib, hFG, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← hsum]
    convert h using 1
    simp only [F, G, LinearMap.sub_apply, Module.End.mul_apply]
    abel

/-- The sum over the diagrams with one box more is a row operator of step one. -/
theorem isRowOp_cover (A : Module.End K V)
    (hA : ∀ μ : YoungDiagram, A (e μ) = ∑ ν ∈ μ.upperCovers, e ν) :
    IsRowOp e A 1 (fun (_ : Fin L) _ => 1) where
  map_tall w hw := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨μ, hμ, rfl⟩ := hw
      rw [hA]
      exact sum_mem fun ν hν =>
        Submodule.subset_span ⟨ν, (YoungDiagram.mem_upperCovers.1 hν).1 hμ, rfl⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
  apply_rows lam hl := by
    classical
    let T := (rowsDiagram lam).upperCovers
    have hT : ∀ ν, ν ∈ T ↔ rowsDiagram lam ≤ ν ∧
        ν.cells.card = (rowsDiagram lam).cells.card + 1 := fun ν => YoungDiagram.mem_upperCovers
    have hsum : A (e (rowsDiagram lam)) = ∑ ν ∈ T, e ν := hA _
    have ha := hl.antitone
    have hcard : ∀ μ : Fin L → ℕ, (rowCells μ).card = ∑ i, μ i := fun μ => by
      rw [Finset.card_eq_sum_ones, sum_rowCells]; simp
    have ha' : ∀ i, Antitone (lam + Pi.single i 1) := fun i =>
      (Gap.add (g := 0) (h := 1) hl fun k => by
        rcases eq_or_ne k i with rfl | h <;> simp [*]).antitone
    have himg : ∀ i, rowsDiagram lam ≤ rowsDiagram (lam + Pi.single i 1) ∧
        (rowsDiagram (lam + Pi.single i 1)).cells.card = (rowsDiagram lam).cells.card + 1 := by
      intro i
      refine ⟨fun a ha1 => ?_, ?_⟩
      · change a ∈ (rowsDiagram lam).cells at ha1
        show a ∈ (rowsDiagram (lam + Pi.single i 1)).cells
        rw [cells_rowsDiagram ha, mem_rowCells] at ha1
        rw [cells_rowsDiagram (ha' i), mem_rowCells]
        obtain ⟨k, hk1, hk2⟩ := ha1
        exact ⟨k, hk1, by simp only [Pi.add_apply]; omega⟩
      · rw [cells_rowsDiagram (ha' i), cells_rowsDiagram ha, hcard, hcard]
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
          if_true]
    have hout : ∀ ν ∈ T, (L, 0) ∉ ν → ∃ i, rowsDiagram (lam + Pi.single i 1) = ν := by
      intro ν hν hLν
      obtain ⟨hle, hc⟩ := (hT ν).1 hν
      have hsub : (rowsDiagram lam).cells ⊆ ν.cells := fun a h => hle h
      obtain ⟨a, ha1⟩ := Finset.card_eq_one.1 (show (ν.cells \ (rowsDiagram lam).cells).card = 1 by
        rw [Finset.card_sdiff_of_subset hsub, hc]; omega)
      have haν : a ∈ ν.cells ∧ a ∉ (rowsDiagram lam).cells :=
        Finset.mem_sdiff.1 (ha1 ▸ Finset.mem_singleton_self a)
      have haL : a.1 < L := by
        by_contra hcon
        exact hLν (ν.isLowerSet (show (L, 0) ≤ a from ⟨not_lt.1 hcon, Nat.zero_le _⟩) haν.1)
      refine ⟨⟨a.1, haL⟩, ?_⟩
      have hge : lam ⟨a.1, haL⟩ ≤ a.2 := by
        by_contra hcon
        exact haν.2 (by
          rw [cells_rowsDiagram ha, mem_rowCells]
          exact ⟨⟨a.1, haL⟩, rfl, by omega⟩)
      have heq : a = (a.1, lam ⟨a.1, haL⟩) := by
        have hmem : (a.1, lam ⟨a.1, haL⟩) ∈ ν.cells \ (rowsDiagram lam).cells := by
          refine Finset.mem_sdiff.2 ⟨ν.isLowerSet (show (a.1, lam ⟨a.1, haL⟩) ≤ a from
            ⟨le_rfl, hge⟩) haν.1, ?_⟩
          rw [cells_rowsDiagram ha, mem_rowCells]
          rintro ⟨k, hk, hlt⟩
          obtain rfl : k = ⟨a.1, haL⟩ := Fin.ext hk
          exact lt_irrefl _ hlt
        exact (Finset.mem_singleton.1 (ha1 ▸ hmem)).symm
      refine YoungDiagram.ext (Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_)
      · rw [cells_rowsDiagram (ha' _), mem_rowCells] at hb
        obtain ⟨k, hk1, hk2⟩ := hb
        simp only [Pi.add_apply] at hk2
        by_cases hlt : b.2 < lam k
        · exact hsub (by rw [cells_rowsDiagram ha, mem_rowCells]; exact ⟨k, hk1, hlt⟩)
        · rcases eq_or_ne k ⟨a.1, haL⟩ with rfl | hne
          · rw [Pi.single_eq_same] at hk2
            have h1 : a.2 = lam ⟨a.1, haL⟩ := congrArg Prod.snd heq
            rw [show b = a from Prod.ext hk1.symm (by omega)]
            exact haν.1
          · rw [Pi.single_eq_of_ne hne] at hk2; omega
      · rw [hc, (himg _).2]
    have hsplit : ∀ i, rowsDiagram (lam + Pi.single i 1) ∈ T.filter fun ν => (L, 0) ∉ ν := fun i =>
      Finset.mem_filter.2 ⟨(hT _).2 (himg i), not_mem_rowsDiagram (ha' i) 0⟩
    have hinj : ∀ i k : Fin L, rowsDiagram (lam + Pi.single i 1) =
        rowsDiagram (lam + Pi.single k 1) → i = k := fun i k h => by
      have := congrFun (add_left_cancel (rowsDiagram_injOn (ha' i) (ha' k) h)) i
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at this
    have key : ∑ i, e (rowsDiagram (lam + Pi.single i 1)) =
        ∑ ν ∈ T.filter fun ν => (L, 0) ∉ ν, e ν :=
      Finset.sum_bij (fun i _ => rowsDiagram (lam + Pi.single i 1)) (fun i _ => hsplit i)
        (fun i _ k _ h => hinj i k h)
        (fun ν hν => by
          obtain ⟨i, hi⟩ := hout ν (Finset.mem_filter.1 hν).1 (Finset.mem_filter.1 hν).2
          exact ⟨i, Finset.mem_univ _, hi⟩)
        fun i _ => rfl
    simp only [one_smul]
    rw [hsum, key, ← Finset.sum_filter_add_sum_filter_not T (fun ν => (L, 0) ∉ ν),
      add_sub_cancel_left]
    exact sum_mem fun ν hν =>
      Submodule.subset_span ⟨ν, not_not.1 (Finset.mem_filter.1 hν).2, rfl⟩

/-- An operator diagonal with the sum of the powers of the contents, less its constant, is a row
operator of step zero. -/
theorem isRowOp_content (A : Module.End K V) (q : Kˣ) (α β : K)
    (hA : ∀ μ : YoungDiagram, A (e μ) =
      (α + β * ∑ a ∈ μ.cells, ((q ^ ((a.2 : ℤ) - a.1) : Kˣ) : K)) • e μ) :
    IsRowOp e (A - α • 1) 0
      (fun (i : Fin L) n => β * ∑ c ∈ Finset.range n, ((q ^ ((c : ℤ) - i) : Kˣ) : K)) where
  map_tall w hw := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨μ, hμ, rfl⟩ := hw
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hA, ← sub_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, hμ, rfl⟩)
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul c _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1
  apply_rows lam hl := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hA, ← sub_smul,
      Pi.single_zero, add_zero, ← Finset.sum_smul, cells_rowsDiagram hl.antitone, sum_rowCells,
      add_sub_cancel_left, ← Finset.mul_sum, sub_self, zero_mem]

end SkeinStructure
