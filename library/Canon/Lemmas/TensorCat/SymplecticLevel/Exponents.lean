/-
The exponents of the diagrams in a square box and the Pieri identity for their sine
determinants.
-/
import Canon.KazhdanWenzl.BoxRule
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Corners
import Canon.Lemmas.TensorCat.SymplecticLevel.SineSign
import Canon.Lemmas.Young.AlcoveResidues

/-!
# Exponents of the diagrams in a square box

To a diagram with at most `N` rows and at most `N` columns belongs the strictly increasing
vector `b ↦ μ.rowLen (N - 1 - b) + b + 1` with values from `1` to `2 N`.

* `TensorCat.SymplecticLevel.expo`: this vector;
* `TensorCat.SymplecticLevel.weight`: its sine determinant over that of the empty diagram;
* `TensorCat.SymplecticLevel.sum_weight_adjacent`: the weights of the diagrams one box away sum
  to a multiple of the weight;
* `TensorCat.SymplecticLevel.sum_weight_sq`: the squares of the weights sum to twice
  `evenPartDim N`.
-/

namespace TensorCat.SymplecticLevel

open Real Finset TubaWenzl

variable {N : ℕ}

/-- The exponent vector of a diagram. -/
def expo (N : ℕ) (μ : YoungDiagram) (b : Fin N) : ℕ := μ.rowLen (b.rev : Fin N) + b + 1

/-- The exponent vectors are strictly increasing. -/
theorem expo_strictMono (μ : YoungDiagram) : StrictMono (expo N μ) := fun a b h => by
  have h' : ((b.rev : Fin N) : ℕ) ≤ (a.rev : Fin N) := (Fin.rev_le_rev.2 h.le)
  have := μ.rowLen_anti _ _ h'
  have : (a : ℕ) < b := h
  simp only [expo]
  omega

/-- The exponents of a diagram in the box lie between `1` and `2 N`. -/
theorem expo_mem {μ : YoungDiagram} (hμ : μ ∈ symplecticLabels N N) (b : Fin N) :
    1 ≤ expo N μ b ∧ expo N μ b ≤ 2 * N := by
  have := μ.rowLen_anti 0 (b.rev : Fin N) (Nat.zero_le _)
  have := hμ.2
  have := b.isLt
  simp only [expo]
  omega

/-- A diagram in the box has no cells in the rows from `N` on. -/
theorem rowLen_eq_zero {μ : YoungDiagram} (hμ : μ ∈ symplecticLabels N N) {i : ℕ} (hi : N ≤ i) :
    μ.rowLen i = 0 := by
  by_contra h
  have := YoungDiagram.mem_iff_lt_colLen.1
    (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  have := hμ.1
  omega

/-- A diagram in the box is determined by its exponents. -/
theorem expo_injOn : Set.InjOn (expo N) (symplecticLabels N N) := by
  intro μ hμ ν hν h
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  have hrow : μ.rowLen i = ν.rowLen i := by
    rcases lt_or_ge i N with hi | hi
    · have := congrFun h (⟨i, hi⟩ : Fin N).rev
      simp only [expo, Fin.rev_rev] at this
      omega
    · rw [rowLen_eq_zero hμ hi, rowLen_eq_zero hν hi]
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, hrow]

/-- Every strictly increasing vector between `1` and `2 N` is the exponent vector of a diagram
in the box. -/
theorem exists_expo_eq {f : Fin N → ℕ} (hf : StrictMono f)
    (hmem : ∀ b, 1 ≤ f b ∧ f b ≤ 2 * N) : ∃ μ ∈ symplecticLabels N N, expo N μ = f := by
  have hgap : ∀ a b : Fin N, a ≤ b → f a + ((b : ℕ) - a) ≤ f b := by
    intro a b hab
    obtain ⟨b, hb⟩ := b
    induction b with
    | zero =>
      have : (a : ℕ) = 0 := Nat.le_zero.1 hab
      have : a = ⟨0, hb⟩ := Fin.ext this
      subst this
      simp
    | succ n ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hn : a ≤ ⟨n, by omega⟩ := Nat.lt_succ_iff.1 hlt
        have h1 := ih (by omega) hn
        have h2 : f ⟨n, by omega⟩ < f ⟨n + 1, hb⟩ := hf (Nat.lt_succ_self n)
        have : (a : ℕ) ≤ n := hn
        simp only at h1 ⊢
        omega
  let r : ℕ → ℕ := fun i => if h : i < N then f (⟨i, h⟩ : Fin N).rev - ((⟨i, h⟩ : Fin N).rev + 1)
    else 0
  let s : Finset (ℕ × ℕ) := (range N ×ˢ range (2 * N)).filter fun c => c.2 < r c.1
  have hanti : ∀ i i', i ≤ i' → r i' ≤ r i := by
    intro i i' hii
    simp only [r]
    split_ifs with h h'
    · have := hgap (⟨i', h⟩ : Fin N).rev (⟨i, h'⟩ : Fin N).rev (Fin.rev_le_rev.2 hii)
      have : (((⟨i', h⟩ : Fin N).rev : Fin N) : ℕ) ≤ ((⟨i, h'⟩ : Fin N).rev : Fin N) :=
        Fin.rev_le_rev.2 hii
      omega
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  have hbound : ∀ i, r i ≤ N := by
    intro i
    simp only [r]
    split_ifs with h
    · have hN : 0 < N := by omega
      have hle : (⟨i, h⟩ : Fin N).rev ≤ ⟨N - 1, by omega⟩ := by
        change ((⟨i, h⟩ : Fin N).rev : ℕ) ≤ N - 1
        have := (⟨i, h⟩ : Fin N).rev.isLt
        omega
      have := hgap _ _ hle
      have := (hmem ⟨N - 1, by omega⟩).2
      have : (((⟨i, h⟩ : Fin N).rev : Fin N) : ℕ) < N := (⟨i, h⟩ : Fin N).rev.isLt
      simp only at *
      omega
    · exact Nat.zero_le _
  have hs : ∀ i j, (i, j) ∈ s ↔ i < N ∧ j < r i := by
    intro i j
    have := hbound i
    simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  let μ : YoungDiagram := ⟨s, fun c d hdc hc => by
    obtain ⟨i, j⟩ := c
    obtain ⟨i', j'⟩ := d
    rw [Finset.mem_coe, hs] at hc ⊢
    obtain ⟨hi, hj⟩ := Prod.mk_le_mk.1 hdc
    have := hanti i' i hi
    omega⟩
  have hrow : ∀ i, i < N → μ.rowLen i = r i := by
    intro i hi
    refine le_antisymm ?_ ?_
    · by_contra hlt
      exact lt_irrefl _ ((hs i (r i)).1 (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 hlt))).2
    · by_contra hlt
      exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.1
        (((hs i (μ.rowLen i)).2 ⟨hi, not_le.1 hlt⟩ : (i, μ.rowLen i) ∈ μ)))
  refine ⟨μ, ⟨?_, ?_⟩, ?_⟩
  · by_contra hlt
    have := ((hs N 0).1 (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hlt))).1
    omega
  · by_contra hlt
    have := ((hs 0 N).1 (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 hlt))).2
    have := hbound 0
    omega
  · funext b
    have hb := hgap ⟨0, by have := b.isLt; omega⟩ b (Nat.zero_le _)
    have h0 := (hmem ⟨0, by have := b.isLt; omega⟩).1
    simp only at hb
    have hr : r (b.rev : Fin N) = f b - (b + 1) := by
      simp only [r, (b.rev).isLt, dite_true, Fin.eta, Fin.rev_rev]
    simp only [expo, hrow _ (b.rev).isLt, hr]
    omega

/-- A diagram contained in another one has smaller exponents. -/
theorem expo_mono {μ ν : YoungDiagram} (h : μ ≤ ν) : expo N μ ≤ expo N ν := fun b => by
  simp only [expo]
  exact Nat.add_le_add_right (Nat.add_le_add_right (TubaWenzl.rowLen_mono h _) _) _

/-- The exponents order the diagrams in the box by inclusion. -/
theorem le_of_expo_le {μ ν : YoungDiagram} (hμ : μ ∈ symplecticLabels N N)
    (h : expo N μ ≤ expo N ν) : μ ≤ ν := by
  rintro ⟨i, j⟩ hc
  rw [YoungDiagram.mem_iff_lt_rowLen] at hc
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases lt_or_ge i N with hi | hi
  · have := h (⟨i, hi⟩ : Fin N).rev
    simp only [expo, Fin.rev_rev] at this
    omega
  · rw [rowLen_eq_zero hμ hi] at hc
    omega

/-- The sum of the exponents is the number of boxes plus a constant. -/
theorem sum_expo {μ : YoungDiagram} (hμ : μ ∈ symplecticLabels N N) :
    ∑ b, expo N μ b = μ.card + ∑ b : Fin N, ((b : ℕ) + 1) := by
  simp only [expo, add_assoc]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← YoungDiagram.sum_rowLen hμ.1, ← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin N => μ.rowLen i)

/-- The diagrams one box away are those with one exponent changed by one. -/
theorem adjacent_iff {μ ν : YoungDiagram} (hμ : μ ∈ symplecticLabels N N)
    (hν : ν ∈ symplecticLabels N N) :
    Adjacent μ ν ↔ ∃ (b : Fin N) (s : Bool),
      expo N ν = Function.update (expo N μ) b
        (if s then expo N μ b + 1 else expo N μ b - 1) := by
  have hstep : ∀ f g : Fin N → ℕ, f ≤ g → ∑ b, g b = ∑ b, f b + 1 →
      ∃ b, g = Function.update f b (f b + 1) := by
    intro f g hle hsum
    have hd : ∑ b, (g b - f b) = 1 := by
      have : ∑ b, g b = ∑ b, (g b - f b) + ∑ b, f b := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => (Nat.sub_add_cancel (hle b)).symm
      omega
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hd.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hd
    refine ⟨b, funext fun a => ?_⟩
    rcases eq_or_ne a b with rfl | hab
    · rw [Function.update_self]
      have := hle a
      omega
    · rw [Function.update_of_ne hab]
      have hsingle : g a - f a ≤ ∑ x ∈ univ.erase b, (g x - f x) :=
        Finset.single_le_sum (f := fun x => g x - f x) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩)
      have hfa : f a ≤ g a := hle a
      have hfb : f b ≤ g b := hle b
      omega
  constructor
  · rintro (⟨hle, hc⟩ | ⟨hle, hc⟩)
    · obtain ⟨b, hb⟩ := hstep _ _ (expo_mono hle) (by rw [sum_expo hμ, sum_expo hν, hc]; omega)
      exact ⟨b, true, by simpa using hb⟩
    · obtain ⟨b, hb⟩ := hstep _ _ (expo_mono hle) (by rw [sum_expo hμ, sum_expo hν, hc]; omega)
      refine ⟨b, false, ?_⟩
      simp [hb, Function.update_idem]
  · rintro ⟨b, s, h⟩
    have hμb := (expo_mem hμ b).1
    have hsum := sum_expo hν
    rw [h, Finset.sum_update_of_mem (Finset.mem_univ b), Finset.sdiff_singleton_eq_erase] at hsum
    have hsum' := sum_expo hμ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hsum'
    cases s
    · refine Or.inr ⟨le_of_expo_le hν fun a => ?_, by simp at hsum; omega⟩
      rw [h]
      rcases eq_or_ne a b with rfl | hab
      · simp
      · simp [hab]
    · refine Or.inl ⟨le_of_expo_le hμ fun a => ?_, by simp at hsum; omega⟩
      rw [h]
      rcases eq_or_ne a b with rfl | hab
      · simp
      · simp [hab]

/-- The weight of a diagram: its sine determinant over that of the empty diagram. -/
noncomputable def weight (N : ℕ) (μ : YoungDiagram) : ℝ :=
  sineDet (levelAngle N 1) (fun b => (expo N μ b : ℝ)) /
    sineDet (levelAngle N 1) (fun b => ((b : ℕ) : ℝ) + 1)

/-- The weight of the empty diagram is `1`. -/
theorem weight_bot (N : ℕ) : weight N ⊥ = 1 := by
  rw [weight, show (fun b : Fin N => (expo N ⊥ b : ℝ)) = fun b : Fin N => ((b : ℕ) : ℝ) + 1 from
    funext fun b => by
      have : (⊥ : YoungDiagram).rowLen (b.rev : Fin N) = 0 := by
        by_contra h
        exact YoungDiagram.notMem_bot _
          (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
      simp only [expo, this, Nat.zero_add, Nat.cast_add, Nat.cast_one],
    div_self (sineDet_succ_ne_zero N)]

/-- The weights of the diagrams in the box are positive. -/
theorem weight_pos {μ : YoungDiagram} (hμ : μ ∈ symplecticLabels N N) : 0 < weight N μ := by
  have hs : StrictMono fun b : Fin N => ((b : ℕ) : ℝ) + 1 := fun a b hab => by simpa using hab
  have hm : ∀ b : Fin N, ((b : ℕ) : ℝ) + 1 ∈ Set.Ioo (0 : ℝ) (2 * N + 1) := fun b => by
    have : ((b : ℕ) : ℝ) < N := by exact_mod_cast b.isLt
    constructor <;> linarith [(Nat.cast_nonneg (b : ℕ) : (0 : ℝ) ≤ (b : ℕ))]
  have hs' : StrictMono fun b => (expo N μ b : ℝ) :=
    Nat.strictMono_cast.comp (expo_strictMono μ)
  have hm' : ∀ b, (expo N μ b : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * N + 1) := fun b => by
    obtain ⟨h1, h2⟩ := expo_mem hμ b
    constructor
    · exact_mod_cast h1
    · exact_mod_cast Nat.lt_succ_of_le h2
  have h := sineDet_mul_pos hs' hm' hs hm
  rw [weight]
  set x := sineDet (levelAngle N 1) fun b => (expo N μ b : ℝ)
  set y := sineDet (levelAngle N 1) fun b : Fin N => ((b : ℕ) : ℝ) + 1
  have hy : y ≠ 0 := by rintro hy; simp [hy] at h
  rw [show x / y = x * y / y ^ 2 by field_simp]
  positivity

/-- The eigenvalue of the one-box diagram. -/
noncomputable def boxValue (N : ℕ) : ℝ := ∑ a : Fin N, 2 * cos (levelAngle N 1 a)

/-- A changed exponent vector with non-zero determinant is again increasing and in range. -/
theorem update_expo_mem {μ : YoungDiagram} (hμ : μ ∈ symplecticLabels N N) (b : Fin N) (t : Bool)
    (h : sineDet (levelAngle N 1) (fun a => ((Function.update (expo N μ) b
      (if t then expo N μ b + 1 else expo N μ b - 1) a : ℕ) : ℝ)) ≠ 0) :
    StrictMono (Function.update (expo N μ) b
        (if t then expo N μ b + 1 else expo N μ b - 1)) ∧
      ∀ a, 1 ≤ Function.update (expo N μ) b
          (if t then expo N μ b + 1 else expo N μ b - 1) a ∧
        Function.update (expo N μ) b
          (if t then expo N μ b + 1 else expo N μ b - 1) a ≤ 2 * N := by
  set g := Function.update (expo N μ) b (if t then expo N μ b + 1 else expo N μ b - 1) with hg
  have hinj : Function.Injective g := fun i j hij => by
    by_contra hne
    exact h (sineDet_eq_zero_of_eq hne (by simp [hij]))
  have hnear : ∀ a, g a ≤ expo N μ a + 1 ∧ expo N μ a ≤ g a + 1 := fun a => by
    rcases eq_or_ne a b with rfl | hab
    · rw [hg, Function.update_self]
      cases t <;> simp <;> omega
    · rw [hg, Function.update_of_ne hab]
      omega
  refine ⟨fun a a' haa => ?_, fun a => ?_⟩
  · have h1 := expo_strictMono μ haa
    refine lt_of_le_of_ne ?_ (hinj.ne haa.ne)
    rcases eq_or_ne a b with rfl | hab
    · rw [hg, Function.update_self, Function.update_of_ne haa.ne']
      cases t <;> simp <;> omega
    · rw [hg, Function.update_of_ne hab]
      have := (hnear a').2
      rw [← hg]
      omega
  · obtain ⟨h1, h2⟩ := expo_mem hμ a
    obtain ⟨h3, h4⟩ := hnear a
    have h0 : g a ≠ 0 := fun h0 => h (sineDet_eq_zero_of_sin_eq_zero (i := a) fun x => by
      rw [h0]
      simp)
    have h5 : g a ≠ 2 * N + 1 := fun h5 => h (sineDet_eq_zero_of_sin_eq_zero (i := a) fun x => by
      rw [h5]
      rw [show levelAngle N 1 x * ((2 * N + 1 : ℕ) : ℝ) = ((x : ℕ) + 1 : ℕ) * π by
        simp only [levelAngle]
        push_cast
        field_simp]
      exact sin_nat_mul_pi _)
    omega

open scoped Classical in
/-- **Pieri identity.** The weights of the diagrams one box away from `μ` sum to `boxValue N`
times the weight of `μ`. -/
theorem sum_weight_adjacent {μ : YoungDiagram} (hμ : μ ∈ symplecticLabels N N)
    {s : Finset YoungDiagram} (hs : ∀ ν, ν ∈ s ↔ ν ∈ symplecticLabels N N ∧ Adjacent μ ν) :
    ∑ ν ∈ s, weight N ν = boxValue N * weight N μ := by
  simp only [weight, ← Finset.sum_div, mul_div_assoc']
  congr 1
  rw [boxValue, ← sum_sineDet_shift]
  rw [show ∑ b, (sineDet (levelAngle N 1)
        (Function.update (fun b => (expo N μ b : ℝ)) b ((expo N μ b : ℝ) + 1)) +
      sineDet (levelAngle N 1)
        (Function.update (fun b => (expo N μ b : ℝ)) b ((expo N μ b : ℝ) - 1))) =
      ∑ p : Fin N × Bool, sineDet (levelAngle N 1) (fun a => ((Function.update (expo N μ) p.1
        (if p.2 then expo N μ p.1 + 1 else expo N μ p.1 - 1) a : ℕ) : ℝ)) by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_bool]
    have hb := (expo_mem hμ b).1
    congr 2 <;> (funext a; rcases eq_or_ne a b with rfl | hab)
    · simp
    · simp [hab]
    · simp [Nat.cast_sub hb]
    · simp [hab]]
  symm
  refine Finset.sum_bij_ne_zero
    (fun p _ hp => Classical.choose (exists_expo_eq (N := N)
      (f := Function.update (expo N μ) p.1 (if p.2 then expo N μ p.1 + 1 else expo N μ p.1 - 1))
      (update_expo_mem hμ p.1 p.2 hp).1 (update_expo_mem hμ p.1 p.2 hp).2))
    ?_ ?_ ?_ ?_
  · intro p _ hp
    obtain ⟨h1, h2⟩ := Classical.choose_spec (exists_expo_eq (N := N)
      (f := Function.update (expo N μ) p.1 (if p.2 then expo N μ p.1 + 1 else expo N μ p.1 - 1))
      (update_expo_mem hμ p.1 p.2 hp).1 (update_expo_mem hμ p.1 p.2 hp).2)
    exact (hs _).2 ⟨h1, (adjacent_iff hμ h1).2 ⟨p.1, p.2, h2⟩⟩
  · intro p _ hp p' _ hp' h
    have h1 := (Classical.choose_spec (exists_expo_eq (N := N)
      (f := Function.update (expo N μ) p.1 (if p.2 then expo N μ p.1 + 1 else expo N μ p.1 - 1))
      (update_expo_mem hμ p.1 p.2 hp).1 (update_expo_mem hμ p.1 p.2 hp).2)).2
    have h2 := (Classical.choose_spec (exists_expo_eq (N := N)
      (f := Function.update (expo N μ) p'.1
        (if p'.2 then expo N μ p'.1 + 1 else expo N μ p'.1 - 1))
      (update_expo_mem hμ p'.1 p'.2 hp').1 (update_expo_mem hμ p'.1 p'.2 hp').2)).2
    have h3 := h1.symm.trans ((congrArg (expo N) h).trans h2)
    have hb := congrFun h3 p.1
    have hb' := congrFun h3 p'.1
    have e := (expo_mem hμ p.1).1
    rcases eq_or_ne p.1 p'.1 with he | he
    · refine Prod.ext he ?_
      rw [← he, Function.update_self, Function.update_self] at hb
      revert hb
      cases p.2 <;> cases p'.2 <;> simp <;> omega
    · rw [Function.update_self, Function.update_of_ne he] at hb
      revert hb
      cases p.2 <;> simp <;> omega
  · intro ν hν _
    obtain ⟨hν1, hν2⟩ := (hs ν).1 hν
    obtain ⟨b, t, hbt⟩ := (adjacent_iff hμ hν1).1 hν2
    have hne : sineDet (levelAngle N 1) (fun a => ((Function.update (expo N μ) b
        (if t then expo N μ b + 1 else expo N μ b - 1) a : ℕ) : ℝ)) ≠ 0 := by
      rw [← hbt]
      intro h0
      have := weight_pos hν1
      rw [weight, h0, zero_div] at this
      exact lt_irrefl _ this
    refine ⟨(b, t), Finset.mem_univ _, hne, ?_⟩
    obtain ⟨h1, h2⟩ := Classical.choose_spec (exists_expo_eq (N := N)
      (f := Function.update (expo N μ) b (if t then expo N μ b + 1 else expo N μ b - 1))
      (update_expo_mem hμ b t hne).1 (update_expo_mem hμ b t hne).2)
    exact expo_injOn h1 hν1 (h2.trans hbt.symm)
  · intro p _ hp
    rw [(Classical.choose_spec (exists_expo_eq (N := N)
      (f := Function.update (expo N μ) p.1 (if p.2 then expo N μ p.1 + 1 else expo N μ p.1 - 1))
      (update_expo_mem hμ p.1 p.2 hp).1 (update_expo_mem hμ p.1 p.2 hp).2)).2]

/-- The weights squared of all diagrams in the box sum to
`((2 N + 1) / 2) ^ N` over the square of the determinant of the empty diagram. -/
theorem sum_weight_sq {s : Finset YoungDiagram} (hs : ∀ ν, ν ∈ s ↔ ν ∈ symplecticLabels N N) :
    ∑ ν ∈ s, weight N ν ^ 2 = ((2 * (N : ℝ) + 1) / 2) ^ N /
      sineDet (levelAngle N 1) (fun b => ((b : ℕ) : ℝ) + 1) ^ 2 := by
  simp only [weight]
  rw [Finset.sum_congr rfl fun ν _ => div_pow _ _ 2, ← Finset.sum_div]
  congr 1
  rw [← sum_sineDet_sq]
  let Φ : ∀ ν ∈ s, Fin N ↪o Fin (2 * N) := fun ν hν => OrderEmbedding.ofStrictMono
    (fun b => ⟨expo N ν b - 1, by have := expo_mem ((hs ν).1 hν) b; omega⟩)
    (fun a b hab => by
      have := expo_strictMono ν hab
      have := expo_mem ((hs ν).1 hν) a
      show expo N ν a - 1 < expo N ν b - 1
      omega)
  refine Finset.sum_bij Φ (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ν hν ν' hν' h
    refine expo_injOn ((hs ν).1 hν) ((hs ν').1 hν') (funext fun b => ?_)
    have : expo N ν b - 1 = expo N ν' b - 1 := congrArg Fin.val (DFunLike.congr_fun h b)
    have := expo_mem ((hs ν).1 hν) b
    have := expo_mem ((hs ν').1 hν') b
    omega
  · intro e _
    obtain ⟨μ, hμ, hf⟩ := exists_expo_eq (N := N) (f := fun b => (e b : ℕ) + 1)
      (fun a b hab => by simpa using e.strictMono hab)
      (fun b => ⟨Nat.le_add_left 1 _, (e b).isLt⟩)
    refine ⟨μ, (hs μ).2 hμ, ?_⟩
    ext b
    simp [Φ, hf]
  · intro ν hν
    congr 2
    funext b
    have := (expo_mem ((hs ν).1 hν) b).1
    change (expo N ν b : ℝ) = ((expo N ν b - 1 : ℕ) : ℝ) + 1
    rw [Nat.cast_sub this]
    simp

end TensorCat.SymplecticLevel
