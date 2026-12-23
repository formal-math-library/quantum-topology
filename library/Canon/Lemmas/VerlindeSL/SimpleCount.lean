/-
The simple objects of the Verlinde category of `SL_n`.
-/
import Canon.Lemmas.VerlindeSL.Fusion
import Canon.Lemmas.Young.AlcoveResidues

/-!
# The simple objects of the Verlinde category

For `n ≥ 2` and `q ^ 2` of order `l > n` the simple objects of `Ver q n` correspond, up to
isomorphism, to the dominant weights `(a_1, …, a_{n-1})` with `a_1 + ⋯ + a_{n-1} ≤ l - n`, those
with `(λ + ρ, α_max) < l` (`VerlindeSL.Ver.exists_simples_weights`). The alcove diagrams with
`n * (l - n) + r` cells, `r < n`, match these weights by the differences of successive rows, and
the object of every alcove diagram is that of a diagram of one of these `n` levels.
-/

open CategoryTheory MonoidalCategory

namespace KazhdanWenzl.Alc

variable {n l : ℕ}

/-- The differences of successive row lengths of an alcove diagram. -/
def rowDiff {m : ℕ} (μ : Alc n l m) (i : Fin (n - 1)) : ℕ :=
  μ.1.1.rowLen i - μ.1.1.rowLen (i + 1)

/-- The differences of successive rows add up to at most `l - n`. -/
theorem sum_rowDiff_le {m : ℕ} (μ : Alc n l m) : ∑ i, μ.rowDiff i ≤ l - n := by
  have h : ∀ k, (∑ i ∈ Finset.range k, (μ.1.1.rowLen i - μ.1.1.rowLen (i + 1))) +
      μ.1.1.rowLen k = μ.1.1.rowLen 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have := μ.1.1.rowLen_anti k (k + 1) (Nat.le_succ k)
      omega
  have h1 := h (n - 1)
  have h2 := μ.2
  rw [show (∑ i, μ.rowDiff i) = ∑ i ∈ Finset.range (n - 1),
    (μ.1.1.rowLen i - μ.1.1.rowLen (i + 1)) from Fin.sum_univ_eq_sum_range
      (fun i => μ.1.1.rowLen i - μ.1.1.rowLen (i + 1)) (n - 1)]
  omega

/-- Alcove diagrams with the same differences of rows, and numbers of cells less than `n` apart,
have the same number of cells and the same rows. -/
theorem rowLen_eq_of_rowDiff_eq (hn : 1 ≤ n) {m m' : ℕ} (μ : Alc n l m) (μ' : Alc n l m')
    (h : μ.rowDiff = μ'.rowDiff) (h1 : m < m' + n) (h2 : m' < m + n) :
    m = m' ∧ μ.1.1 = μ'.1.1 := by
  set d : ℤ := (μ.1.1.rowLen 0 : ℤ) - μ'.1.1.rowLen 0
  have hd : ∀ i, i < n → (μ.1.1.rowLen i : ℤ) = μ'.1.1.rowLen i + d := by
    intro i hi
    induction i with
    | zero => simp [d]
    | succ i ih =>
      have hi' := ih (by omega)
      have e : μ.1.1.rowLen i - μ.1.1.rowLen (i + 1) = μ'.1.1.rowLen i - μ'.1.1.rowLen (i + 1) :=
        congrFun h ⟨i, by omega⟩
      have := μ.1.1.rowLen_anti i (i + 1) (Nat.le_succ i)
      have := μ'.1.1.rowLen_anti i (i + 1) (Nat.le_succ i)
      omega
  have hsum : (m : ℤ) = m' + n * d := by
    have e := YoungDiagram.sum_rowLen μ.1.2.2
    have e' := YoungDiagram.sum_rowLen μ'.1.2.2
    rw [μ.1.2.1] at e
    rw [μ'.1.2.1] at e'
    rw [← e, ← e', Nat.cast_sum, Nat.cast_sum,
      Finset.sum_congr rfl fun i hi => hd i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hd0 : d = 0 := by
    rcases lt_trichotomy d 0 with hneg | hz | hpos
    · have : (n : ℤ) * d ≤ -(n : ℤ) := by nlinarith
      omega
    · exact hz
    · have : (n : ℤ) ≤ (n : ℤ) * d := by nlinarith
      omega
  refine ⟨by rw [hd0] at hsum; omega, SetLike.ext fun x => ?_⟩
  by_cases hx : x.1 < n
  · have := hd x.1 hx
    rw [YoungDiagram.mem_iff_lt_rowLen (μ := μ.1.1) (i := x.1) (j := x.2),
      YoungDiagram.mem_iff_lt_rowLen (μ := μ'.1.1) (i := x.1) (j := x.2)]
    omega
  · exact ⟨fun h => absurd (μ.fst_lt h) hx, fun h => absurd (μ'.fst_lt h) hx⟩

/-- Every weight of level at most `l - n` is the differences of the rows of an alcove diagram
with `n * (l - n) + r` cells for some `r < n`. -/
theorem exists_rowDiff_eq (hn : 1 ≤ n) (a : Fin (n - 1) → ℕ) (ha : ∑ i, a i ≤ l - n) :
    ∃ (r : Fin n) (μ : Alc n l (n * (l - n) + r)), μ.rowDiff = a := by
  classical
  -- the rows without their common part
  let t : ℕ → ℕ := fun i => ∑ j with i ≤ (j : Fin (n - 1)).val, a j
  have ht : ∀ i, t i ≤ l - n := fun i =>
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ha
  have hmono : ∀ i j, i ≤ j → t j ≤ t i := fun i j hij =>
    Finset.sum_le_sum_of_subset fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
  have hsucc : ∀ i : Fin (n - 1), t i = t (i + 1) + a i := by
    intro i
    have hset : Finset.univ.filter (fun j : Fin (n - 1) => (i : ℕ) ≤ j) =
        insert i (Finset.univ.filter fun j : Fin (n - 1) => (i : ℕ) + 1 ≤ j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    simp only [t]
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hlast : t (n - 1) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact absurd x.isLt (by omega)
  set W := ∑ i ∈ Finset.range n, t i
  have hW : W ≤ n * (l - n) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => ht i
  set c := (l - n) - W / n
  have hc : n * c + W = n * (l - n) + W % n := by
    have h1 := Nat.div_add_mod W n
    have h2 : W / n ≤ l - n := Nat.div_le_of_le_mul hW
    have h3 : n * (W / n) ≤ n * (l - n) := Nat.mul_le_mul_left n h2
    rw [show n * c = n * (l - n) - n * (W / n) from Nat.mul_sub n (l - n) (W / n)]
    omega
  let μ : YoungDiagram :=
    { cells := (Finset.range n ×ˢ Finset.range (c + t 0)).filter fun x => x.2 < c + t x.1
      isLowerSet := by
        intro x y hyx hx
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
          at hx ⊢
        obtain ⟨h1, h2⟩ := Prod.le_def.1 hyx
        have := hmono y.1 x.1 h1
        omega }
  have hmem : ∀ i j, (i, j) ∈ μ ↔ i < n ∧ j < c + t i := by
    intro i j
    have := hmono 0 i (Nat.zero_le i)
    rw [← YoungDiagram.mem_cells]
    simp only [μ, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hrow : ∀ i, i < n → μ.rowLen i = c + t i := fun i hi => by
    refine eq_of_forall_lt_iff fun j => ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, hmem]
    exact and_iff_right hi
  have hcol : μ.colLen 0 ≤ n :=
    YDn.colLen_zero_le n fun h => absurd ((hmem n 0).1 h).1 (lt_irrefl n)
  have hcard : μ.card = n * (l - n) + W % n := by
    rw [← YoungDiagram.sum_rowLen hcol,
      Finset.sum_congr rfl fun i hi => hrow i (Finset.mem_range.1 hi),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact hc
  refine ⟨⟨W % n, Nat.mod_lt W (by omega)⟩, ⟨⟨μ, hcard, hcol⟩, ?_⟩, funext fun i => ?_⟩
  · rw [hrow 0 (by omega), hrow (n - 1) (by omega), hlast]
    have := ht 0
    omega
  · have hi := i.isLt
    change μ.rowLen i - μ.rowLen (i + 1) = a i
    rw [hrow i (by omega), hrow (i + 1) (by omega), hsucc i]
    omega

end KazhdanWenzl.Alc

namespace VerlindeSL

open KazhdanWenzl

/-- For `q ^ 2` of order `l > n ≥ 2` the simple objects of the Verlinde category are
parametrised, up to isomorphism and without repetition, by the dominant weights of level at most
`l - n`. -/
theorem Ver.exists_simples_weights {q : ℂˣ} {n l : ℕ} (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l)
    (hnl : n < l) :
    ∃ S : {a : Fin (n - 1) → ℕ // ∑ i, a i ≤ l - n} → (Ver q n).1,
      (∀ a, Simple (S a)) ∧ (∀ a b, Nonempty (S a ≅ S b) → a = b) ∧
      ∀ X : (Ver q n).1, Simple X → ∃ a, Nonempty (X ≅ S a) := by
  classical
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
  have := TensorCat.IsLocallyFinite.hasKernels ℂ (Ver q n).1
  obtain ⟨P, hP, -⟩ := Ver.exists_alcovePieri q n hn hl hnl
  set B := n * (l - n)
  -- every object is that of a diagram with `B + r` cells, `r < n`
  have hup : ∀ (t m : ℕ) (μ : Alc n l m), m + n * t < B + n → B ≤ m + n * t →
      ∃ (r : Fin n) (ν : Alc n l (B + r)), Nonempty (P.T m μ ≅ P.T (B + r) ν) := by
    intro t
    induction t with
    | zero =>
      intro m μ h1 h2
      obtain ⟨r, rfl⟩ : ∃ r, m = B + r := ⟨m - B, by omega⟩
      exact ⟨⟨r, by omega⟩, μ, ⟨Iso.refl _⟩⟩
    | succ t ih =>
      intro m μ h1 h2
      rw [Nat.mul_succ] at h1 h2
      obtain ⟨ν, ⟨a⟩⟩ := Ver.exists_iso_add hn hl hnl hP m μ
      obtain ⟨r, κ, ⟨b⟩⟩ := ih (n + m) ν (by omega) (by omega)
      exact ⟨r, κ, ⟨a ≪≫ b⟩⟩
  have hall : ∀ (m : ℕ) (μ : Alc n l m),
      ∃ (r : Fin n) (ν : Alc n l (B + r)), Nonempty (P.T m μ ≅ P.T (B + r) ν) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro μ
      by_cases hm : m < B + n
      · have h1 := Nat.div_add_mod (B + n - 1 - m) n
        have h2 := Nat.mod_lt (B + n - 1 - m) (by omega : n > 0)
        exact hup ((B + n - 1 - m) / n) m μ (by omega) (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
        have hnB : n ≤ B := Nat.le_mul_of_pos_right n (by omega)
        obtain ⟨κ, ⟨a⟩⟩ := Ver.exists_iso_sub hn hl hnl hP (by omega : B < n + k) μ
        obtain ⟨r, ν, ⟨b⟩⟩ := ih k (by omega) κ
        exact ⟨r, ν, ⟨a ≪≫ b⟩⟩
  choose r μ hμ using fun a : {a : Fin (n - 1) → ℕ // ∑ i, a i ≤ l - n} =>
    Alc.exists_rowDiff_eq (n := n) (l := l) (by omega) a.1 a.2
  have hiso : ∀ (m m' : ℕ) (x : Alc n l m) (y : Alc n l m'), m = m' → x.1.1 = y.1.1 →
      Nonempty (P.T m x ≅ P.T m' y) := by
    rintro m _ x y rfl h
    exact ⟨eqToIso (congrArg _ (Alc.ext h))⟩
  have hdiff : ∀ (m m' : ℕ) (x : Alc n l m) (y : Alc n l m'), m = m' →
      (P.T m x ≅ P.T m' y) → x.rowDiff = y.rowDiff := by
    rintro m _ x y rfl e
    by_contra h
    exact P.ne_zero m x (by
      rw [← e.hom_inv_id, P.hom_eq_zero (fun hxy => h (congrArg Alc.rowDiff hxy)) e.hom,
        Limits.zero_comp])
  refine ⟨fun a => P.T _ (μ a), fun a => P.simple_T _ _, fun a b ⟨e⟩ => ?_, fun X hX => ?_⟩
  · have hne : e.hom ≠ 0 :=
      fun h => P.ne_zero _ (μ a) (by rw [← e.hom_inv_id, h, Limits.zero_comp])
    have h := Nat.ModEq.add_left_cancel' B (hP.level _ _ (μ a) (μ b) e.hom hne)
    rw [Nat.ModEq, Nat.mod_eq_of_lt (r a).isLt, Nat.mod_eq_of_lt (r b).isLt] at h
    exact Subtype.ext ((hμ a).symm.trans ((hdiff _ _ _ _ (by rw [h]) e).trans (hμ b)))
  · obtain ⟨m, ν, ⟨e⟩⟩ := hP.exhaust X hX
    obtain ⟨s, κ, ⟨b⟩⟩ := hall m ν
    obtain ⟨hm, hκ⟩ := Alc.rowLen_eq_of_rowDiff_eq (by omega : 1 ≤ n) κ
      (μ ⟨κ.rowDiff, κ.sum_rowDiff_le⟩) (hμ ⟨κ.rowDiff, κ.sum_rowDiff_le⟩).symm
      (by omega) (by omega)
    obtain ⟨c⟩ := hiso _ _ κ (μ ⟨κ.rowDiff, κ.sum_rowDiff_le⟩) hm hκ
    exact ⟨⟨κ.rowDiff, κ.sum_rowDiff_le⟩, ⟨e ≪≫ b ≪≫ c⟩⟩

end VerlindeSL
