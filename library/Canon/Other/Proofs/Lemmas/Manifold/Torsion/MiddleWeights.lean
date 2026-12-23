import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleMonomial

/-!
# Crossings from additive weights on the middle faces

An additive weight on the pairs of faces that meet the core and do not lie in it, read on the first
faces off the core of the flags, is a crossing that changes along a step by the weight of its two
faces. Finitely many of these have one integer combination whose sums round given chains are
non-zero once for every chain one of them is.

## Main definitions

* `Canon.EndingFlag.restFirst`

## Main results

* `Canon.EndingFlag.exists_crossing_of_weight`
* `Canon.EndingFlag.exists_crossing_windingSum_ne_zero`
-/

noncomputable section

open Finset

namespace Canon

/-- Rows with non-zero diagonal have one integer combination of their columns without zeros. -/
theorem exists_sum_mul_ne_zero {κ : Type*} [Fintype κ] (a : κ → κ → ℤ) (h : ∀ l, a l l ≠ 0) :
    ∃ c : κ → ℤ, ∀ l, ∑ q, c q * a l q ≠ 0 := by
  classical
  suffices key : ∀ S : Finset κ, ∃ c : κ → ℤ, ∀ l ∈ S, ∑ q, c q * a l q ≠ 0 by
    obtain ⟨c, hc⟩ := key univ
    exact ⟨c, fun l => hc l (mem_univ l)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert l S _ ih =>
    obtain ⟨c, hc⟩ := ih
    by_cases hl : ∑ q, c q * a l q ≠ 0
    · exact ⟨c, Finset.forall_mem_insert _ _ _ |>.2 ⟨hl, hc⟩⟩
    rw [not_ne_iff] at hl
    obtain ⟨x, hx, hxS⟩ : ∃ x : ℤ, 0 < x ∧ ∀ m ∈ S, |∑ q, c q * a m q| < x :=
      ⟨1 + ∑ m ∈ S, |∑ q, c q * a m q|,
        add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun m _ => abs_nonneg _), fun m hm => by
        have := single_le_sum (f := fun m => |∑ q, c q * a m q|) (fun m _ => abs_nonneg _) hm
        linarith⟩
    have hsum : ∀ m, ∑ q, (c q + if q = l then x else 0) * a m q =
        ∑ q, c q * a m q + x * a m l := fun m => by
      simp [add_mul, sum_add_distrib, ite_mul]
    refine ⟨fun q => c q + if q = l then x else 0, Finset.forall_mem_insert _ _ _ |>.2
      ⟨?_, fun m hm => ?_⟩⟩
    · rw [hsum, hl, zero_add]
      exact mul_ne_zero hx.ne' (h l)
    · rw [hsum]
      intro e
      by_cases ha : a m l = 0
      · exact hc m hm (by simpa [ha] using e)
      · have h1 : x ≤ |x * a m l| := by
          rw [abs_mul, abs_of_pos hx]
          exact le_mul_of_one_le_right hx.le (Int.one_le_abs ha)
        rw [show x * a m l = -∑ q, c q * a m q by linarith, abs_neg] at h1
        linarith [hxS m hm]

namespace EndingFlag

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι] {face : ι → Finset V}
  {C C₀ : Finset V} {A : Type*} [AddCommGroup A]

open Classical in
/-- The first face of a flag off the core. -/
def restFirst (s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) : ι :=
  s.seq rfl ((univ.filter fun l => ¬face (s.seq rfl l) ⊆ C).min'
    ⟨Fin.last _, mem_filter.2 ⟨mem_univ _, by rw [s.seq_last]; exact s.mem_last⟩⟩)

omit [Fintype ι] in
theorem restFirst_spec (s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) :
    (¬face (restFirst s) ⊆ C ∧ ∃ l, s.seq rfl l = restFirst s) ∧
    ∀ l, ¬face (s.seq rfl l) ⊆ C → face (restFirst s) ⊆ face (s.seq rfl l) := by
  classical
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  unfold restFirst
  refine ⟨⟨(mem_filter.1 (min'_mem (univ.filter fun l => ¬face (s.seq rfl l) ⊆ C) _)).2, _, rfl⟩,
    fun l hl => ?_⟩
  exact (eq_or_lt_of_le (f := s.seq rfl) (isFlagFor_iff_liftFun.1 (s.isFlagFor_seq rfl))
    (min'_le (univ.filter fun l => ¬face (s.seq rfl l) ⊆ C) l
      (mem_filter.2 ⟨mem_univ l, hl⟩))).elim (fun e => (congrArg face e).subset)
      fun e => e.subset

omit [DecidableEq V] [Fintype ι] in
theorem first_subset_seq (s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3))
    {k : ℕ} (hs : s.deg = k) (l : Fin (k + 1)) :
    face s.first ⊆ face (s.seq hs l) := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  rcases eq_or_lt_of_le (f := s.seq hs) (isFlagFor_iff_liftFun.1 (s.isFlagFor_seq hs))
    (Fin.zero_le l) with e | e <;> rw [s.seq_zero] at e
  exacts [(congrArg face e).subset, e.subset]

omit [Fintype ι] in
open Classical in
/-- An additive weight on the faces that meet the core and do not lie in it gives a crossing that
changes along a step by the weight of its faces. -/
theorem exists_crossing_of_weight (hinj : Function.Injective face) (hne : ∀ s, (face s).Nonempty)
    (hC₀ : C₀ ⊆ C) (ω : ι → ι → A)
    (hω : ∀ x y z, ¬face x ⊆ C → (face x ∩ C).Nonempty → face x ⊆ face y → face y ⊆ face z →
      ω x z = ω x y + ω y z) :
    ∃ ψ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → A,
          IsCrossing C₀ ψ ∧ IsStepValue C₀ ψ ω := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hmeet : ∀ {s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)}, face
      s.first ⊆ C → (face (restFirst s) ∩ C).Nonempty := fun {s} hs =>
    (hne s.first).mono (subset_inter (by
      obtain ⟨⟨-, l, hl⟩, -⟩ := restFirst_spec s
      exact hl ▸ first_subset_seq s rfl l) hs)
  have hzero : ∀ {x}, ¬face x ⊆ C → (face x ∩ C).Nonempty → ω x x = 0 := fun hx hx' => by
    simpa using hω _ _ _ hx hx' subset_rfl subset_rfl
  have hmono : ∀ {r s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)},
      incidence r s ≠ 0 →
      face (restFirst s) ⊆ face (restFirst r) := fun {r s} h => by
    obtain ⟨⟨hr, l, hl⟩, -⟩ := restFirst_spec r
    obtain ⟨l', -, e⟩ := mem_image.1 (mem_image_seq_of_incidence h
      (mem_image_of_mem (r.seq rfl) (mem_univ l)))
    exact hl ▸ e ▸ (restFirst_spec s).2 l' (e.symm ▸ hl.symm ▸ hr)
  refine ⟨fun r s => ω (restFirst s) (restFirst r), ⟨fun r t t' s hr h₁ h₂ h₃ h₄ => ?_,
    fun r s hr h hrest => ?_⟩, ?_⟩
  · have hs : face s.first ⊆ C := ((first_subset_of_incidence h₂).trans
      (first_subset_of_incidence h₁)).trans (hr.trans hC₀)
    have h₀ := (restFirst_spec s).1.1
    rw [add_comm, ← hω _ _ _ h₀ (hmeet hs) (hmono h₂) (hmono h₁),
      hω _ _ _ h₀ (hmeet hs) (hmono h₄) (hmono h₃), add_comm]
  · have key : ∀ {r s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)},
      restFaces r = restFaces s →
        face (restFirst s) ⊆ face (restFirst r) := fun {r s} hrest => by
      obtain ⟨⟨hr₀, l, hl⟩, -⟩ := restFirst_spec r
      obtain ⟨⟨l', hl'⟩, hl''⟩ := (mem_restFaces (s := s) rfl).1
        (hrest ▸ (mem_restFaces (s := r) rfl).2 ⟨⟨l, hl⟩, hr₀⟩)
      exact hl' ▸ (restFirst_spec s).2 l' (hl'.symm ▸ hl'')
    show ω (restFirst s) (restFirst r) = 0
    rw [hinj ((key hrest).antisymm (key hrest.symm))]
    exact hzero (restFirst_spec r).1.1 (hmeet (hr.trans hC₀))
  intro s r r' hs hsC hb hrs hr's hrl hr'f hr'l
  have hseq : ∀ {f : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)} {n : ℕ}
      (hn : f.deg = n) {g : ι}, ¬face g ⊆ C →
      (∃ l, f.seq hn l = g) → (∀ l, ¬face (f.seq hn l) ⊆ C → face g ⊆ face (f.seq hn l)) →
      restFirst f = g := fun {f n} hn {g} hg hl hmin => by
    subst hn
    obtain ⟨l, rfl⟩ := hl
    obtain ⟨⟨h₁, l', hl'⟩, h₂⟩ := restFirst_spec f
    exact hinj ((h₂ l hg).antisymm (hl' ▸ hmin l' (hl'.symm ▸ h₁)))
  have hbt : face (s.seq hs 1) ⊂ face s.last := by
    have := isFlagFor_iff_liftFun.1 (s.isFlagFor_seq hs) 1 (Fin.last 2) (by decide)
    rwa [s.seq_last] at this
  have hsb : restFirst s = s.seq hs 1 := hseq hs hb ⟨1, rfl⟩ fun l hl => by
    fin_cases l
    · exact absurd (show face (s.seq hs 0) ⊆ C by rw [s.seq_zero]; exact hsC.trans hC₀) hl
    · exact subset_rfl
    · show _ ⊆ face (s.seq hs (Fin.last 2))
      rw [s.seq_last]
      exact hbt.subset
  have hr : r.deg = 1 := by have := deg_of_incidence hrs; omega
  have hr' : r'.deg = 1 := by have := deg_of_incidence hr's; omega
  have hrf : face r.first ⊆ C := by
    obtain ⟨j, hj⟩ := exists_of_incidence hr hs hrs
    have h₀ := congrFun hj 0
    have h₁ := congrFun hj (Fin.last 1)
    rw [r.seq_zero] at h₀
    rw [r.seq_last, hrl] at h₁
    fin_cases j
    · exact absurd h₁ fun e => hbt.ne (by rw [← s.seq_last hs]; exact congrArg face e)
    · exact h₀ ▸ (show face (s.seq hs 0) ⊆ C by rw [s.seq_zero]; exact hsC.trans hC₀)
    · exact h₀ ▸ (show face (s.seq hs 0) ⊆ C by rw [s.seq_zero]; exact hsC.trans hC₀)
  have hrb : restFirst r = s.seq hs 1 := hseq hr hb ⟨Fin.last 1, (r.seq_last hr).trans hrl⟩
    fun l hl => by
      fin_cases l
      · exact absurd (show face (r.seq hr 0) ⊆ C by rw [r.seq_zero]; exact hrf) hl
      · exact ((r.seq_last hr).trans hrl) ▸ subset_rfl
  have hr'b : restFirst r' = s.last := hseq hr' s.mem_last
    ⟨Fin.last 1, (r'.seq_last hr').trans hr'l⟩ fun l hl => by
      fin_cases l
      · exact absurd (show face (r'.seq hr' 0) ⊆ C by
          rw [r'.seq_zero, hr'f]; exact hsC.trans hC₀) hl
      · exact ((r'.seq_last hr').trans hr'l) ▸ subset_rfl
  show ω (restFirst s) (restFirst r') - ω (restFirst s) (restFirst r) = ω (s.seq hs 1) s.last
  rw [hsb, hrb, hr'b, hzero hb (hsb ▸ hmeet (hsC.trans hC₀)), sub_zero]

omit [Fintype ι] in
open Classical in
/-- Weights detecting each of finitely many chains give one crossing detecting all of them. -/
theorem exists_crossing_windingSum_ne_zero (hinj : Function.Injective face)
    (hne : ∀ s, (face s).Nonempty) (hC₀ : C₀ ⊆ C) {κ : Type*} [Fintype κ] (k : κ → ℕ)
    (b t : κ → ℕ → ι)
    (hdet : ∀ l, ∃ ω : ι → ι → ℤ, (∀ x y z, ¬face x ⊆ C → (face x ∩ C).Nonempty →
        face x ⊆ face y → face y ⊆ face z → ω x z = ω x y + ω y z) ∧
      windingSum ω (k l) (b l) (t l) ≠ 0) :
    ∃ (ψ : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → ℤ) (g₀ : ι → ι → ℤ),
          IsCrossing C₀ ψ ∧ IsStepValue C₀ ψ g₀ ∧
      ∀ l, windingSum g₀ (k l) (b l) (t l) ≠ 0 := by
  choose ω hω hωne using hdet
  obtain ⟨c, hc⟩ := exists_sum_mul_ne_zero
    (fun l q => windingSum (ω q) (k l) (b l) (t l)) hωne
  obtain ⟨ψ, hψ, hψg⟩ := exists_crossing_of_weight (C₀ := C₀) hinj hne hC₀
    (fun x y => ∑ q, c q * ω q x y) fun x y z h₁ h₂ h₃ h₄ => by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun q _ => by rw [hω q x y z h₁ h₂ h₃ h₄]; ring
  refine ⟨ψ, _, hψ, hψg, fun l => ?_⟩
  convert hc l using 1
  simp only [windingSum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_sub_distrib]; simp only [mul_sub]

end EndingFlag

end Canon
