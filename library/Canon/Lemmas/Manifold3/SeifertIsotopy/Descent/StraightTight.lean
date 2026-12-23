/-
The word of a circle that crosses the two parts beside a middle level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CircleCuts
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Junction
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.MergedWord

/-!
# The word of a circle beside a middle level

Let a circle have two levels in a part `q` of multiplicity two, both going on with one level of
the other part `r`, where no piece has winding zero. Its pieces of winding zero in `q` lie then
between equal windings, so the word of its windings has tight syllables, among them those of a
run of pieces that wind once in `q`.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.exists_cut`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.exists_tight_word`
-/

open Set Function Filter Topology
open FreeGroup (of syllableProd IsTight)
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- Two pieces from one time end at one time. -/
theorem IsPiece.right_eq {e : ℝ → M} {i i' : Fin 3} {a b b' : ℝ} (h : F.IsPiece e i a b)
    (h' : F.IsPiece e i' a b') : b = b' := by
  rcases lt_trichotomy b b' with g | g | g
  exacts [absurd h.end_mem (h'.notMem b ⟨h.lt, g⟩), g, absurd h'.end_mem (h.notMem b' ⟨h'.lt, g⟩)]

namespace IsTautCircle

variable [T2Space M] (hT : F.IsTautCircle γ)
include hT

omit [T2Space M] in
/-- **The pieces in turn**, from a piece of the part `q` on over one period. -/
theorem exists_cut (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3} (hq : q ≠ 0)
    (hr : r ≠ 0) (hqr : q ≠ r) {t₀ t₁ : ℝ} (h₀ : F.IsPiece (fun t => (γ t : M)) q t₀ t₁) :
    ∃ (N : ℕ) (ν : ℕ → ℝ), 0 < N ∧ StrictMono ν ∧ ν 0 = t₀ ∧ ν (2 * N) = t₀ + 1 ∧
      (∀ p, F.IsPiece (fun t => (γ t : M)) (if Even p then q else r) (ν p) (ν (p + 1))) ∧
      ∀ p, ν (p + 1) ≤ ν p + 1 := by
  have hγ := hT.isCrossingCircle
  set e : ℝ → M := fun t => (γ (t + t₀) : M) with he
  have hper : Periodic e 1 := fun t => by
    simp only [he, show t + 1 + t₀ = t + t₀ + 1 by ring, hγ.periodic (t + t₀)]
  have hft : {t ∈ Ico (0 : ℝ) 1 | e t ∈ D'}.Finite := by
    refine Finite.of_finite_image (f := fun t => γ (t + t₀)) (hfin.subset ?_)
      (fun s hs t ht h => add_right_cancel (b := t₀) (hγ.eq_of_abs_lt h
        (abs_lt.2 ⟨by linarith [hs.1.2, ht.1.1], by linarith [hs.1.1, ht.1.2]⟩)))
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨mem_range_self _, ht.2⟩
  have h0D : e 0 ∈ D' := by simpa [he] using h₀.start_mem
  obtain ⟨n, ν, hn, hν, hνn, hν0, hνI, -, hνD, hνoff⟩ := exists_cut_times hper hft ⟨0, h0D⟩
  -- the first cut is the start
  have hzero : ν 0 = 0 := by
    refine ((eq_or_lt_of_le hν0.1).resolve_right fun hpos => ?_).symm
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hlast := hνn 0
    rw [zero_add] at hlast
    exact hνoff n' 1 ⟨(hνI n' n'.lt_succ_self).2, by rw [hlast]; linarith⟩
      (by simpa [hper.eq] using h0D)
  have hν1 : ν n = 1 := by simpa [hzero] using hνn 0
  set μ : ℕ → ℝ := fun p => ν p + t₀ with hμ
  have hμD : ∀ p, (γ (μ p) : M) ∈ D' := hνD
  have hμoff : ∀ p, ∀ t ∈ Ioo (μ p) (μ (p + 1)), (γ t : M) ∉ D' := fun p t ht => by
    have := hνoff p (t - t₀) ⟨by simp only [hμ] at ht; linarith [ht.1],
      by simp only [hμ] at ht; linarith [ht.2]⟩
    simpa [he] using this
  have hcont : Continuous fun t => (γ t : M) := continuous_subtype_val.comp γ.continuous
  -- each piece is in one part
  have hlt : ∀ p, μ p < μ (p + 1) := fun p => by simpa [hμ] using hν p.lt_succ_self
  have hone : ∀ p, ∃ i : Fin 3, i ≠ 0 ∧ F.IsPiece (fun t => (γ t : M)) i (μ p) (μ (p + 1)) := by
    intro p
    obtain ⟨i, hi, hsub⟩ := F.exists_part_of_isPreconnected
      (isPreconnected_Ioo.image _ hcont.continuousOn)
      (by rintro _ ⟨t, -, rfl⟩; exact (F.level_subset (γ t).2).2 :
        (fun t => (γ t : M)) '' Ioo (μ p) (μ (p + 1)) ⊆ A')
      (disjoint_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact hμoff p t ht))
    refine ⟨i, hi, hlt p, hcont.continuousOn, fun t ht => ⟨?_, (γ t).2⟩, hμD p, hμD (p + 1),
      hμoff p⟩
    rcases ht.1.eq_or_lt with rfl | h1
    · exact F.mem_part_of_mem hi (F.level_subset (γ _).2).2 (hμD p)
    rcases ht.2.eq_or_lt with rfl | h2
    · exact F.mem_part_of_mem hi (F.level_subset (γ _).2).2 (hμD (p + 1))
    · exact hsub ⟨t, ⟨h1, h2⟩, rfl⟩
  choose i hi hpiece using hone
  have hoff : ∀ p, (μ p + μ (p + 1)) / 2 ∈ Ioo (μ p) (μ (p + 1)) := fun p => by
    have := hlt p
    constructor <;> linarith
  have hsame : ∀ {p : ℕ} {j : Fin 3} {t : ℝ}, j ≠ 0 → t ∈ Ioo (μ p) (μ (p + 1)) →
      (γ t : M) ∈ F.part j → i p = j := fun {p j t} hj ht hmem =>
    F.eq_of_mem_part (hi p) hj ((hpiece p).mapsTo (Ioo_subset_Icc_self ht)).1 hmem (hμoff p t ht)
  -- they are of the two parts in turn
  have halt : ∀ p, i p ≠ i (p + 1) := fun p => by
    refine F.part_ne_of_crossing γ.continuous (by norm_num : (0 : ℝ) < 1 / 4)
      (fun x hx y hy e => hγ.eq_of_abs_lt e
        (abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩))
      (E := Subtype.val '' range γ) (fun t => mem_image_of_mem _ (mem_range_self t)) (hμD (p + 1))
      (by rw [preimage_image_eq _ Subtype.val_injective]; exact hT.cross_dividing _ (hμD (p + 1)))
      (hi p) (hi (p + 1)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (hlt p)] with t ht
      exact ((hpiece p).mapsTo (Ioo_subset_Icc_self ht)).1
    · filter_upwards [Ioo_mem_nhdsGT (hlt (p + 1))] with t ht
      exact ((hpiece (p + 1)).mapsTo (Ioo_subset_Icc_self ht)).1
  have hi0 : i 0 = q := by
    have e : μ 0 = t₀ := by simp [hμ, hzero]
    have hp := hpiece 0
    rw [e] at hp
    have e1 : μ (0 + 1) = t₁ := hp.right_eq h₀
    refine hsame hq (hoff 0) (h₀.mapsTo ?_).1
    rw [← e, ← e1]
    exact Ioo_subset_Icc_self (hoff 0)
  have htwo : ∀ x y z : Fin 3, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → z = x ∨ z = y := by omega
  have hpar : ∀ p, i p = if Even p then q else r := fun p => by
    induction p with
    | zero => simp [hi0]
    | succ p ih =>
      have := htwo q r (i (p + 1)) hq hr (hi _) hqr
      have hne := halt p
      rw [ih] at hne
      by_cases hp : Even p
      · simp only [Nat.even_add_one, hp, not_true, if_false]
        simp only [hp, if_true] at hne
        exact this.resolve_left (Ne.symm hne)
      · simp only [Nat.even_add_one, hp, not_false_iff, if_true]
        simp only [hp, if_false] at hne
        exact this.resolve_right (Ne.symm hne)
  have heven : Even n := by
    by_contra hodd
    have hn0 := hpar n
    rw [if_neg hodd] at hn0
    refine hqr (hi0.symm.trans ((hsame (hi n) (hoff 0) ?_).trans hn0))
    have hx := ((hpiece n).mapsTo (x := (μ 0 + μ (0 + 1)) / 2 + 1) ?_).1
    · rwa [hγ.periodic ((μ 0 + μ (0 + 1)) / 2)] at hx
    · have h1 := hoff 0
      have e0 := hνn 0
      have e1 := hνn 1
      rw [zero_add] at e0
      simp only [hμ, zero_add, show n + 1 = 1 + n by ring, e0, e1] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
  obtain ⟨N, rfl⟩ := heven
  refine ⟨N, μ, by omega, fun a b h => by simpa [hμ] using hν h, by simp [hμ, hzero],
    by simp [hμ, two_mul, hν1, add_comm], fun p => hpar p ▸ hpiece p, fun p => ?_⟩
  have := hν.monotone (show p + 1 ≤ p + (N + N) by omega)
  rw [hνn] at this
  simp only [hμ]
  linarith

/-- **The tight word.** Let both levels in the part `q` of multiplicity two go on with the level
`l` of the part `r`, where no piece has winding zero, and let a run of pieces in turn wind once
in `q`. The word of the windings from its start, in the form of the group of the top side, has
tight syllables, which start with the letters of the run, each with the winding after it, the
last with a multiple of that. -/
theorem exists_tight_word (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3}
    (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r) {W : Fin 3 → M → Circle}
    {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i))
    (hβq : β q = 2) (hcq : IsCoprime (α q) (β q)) (hβr : 2 ≤ β r) (hcr : IsCoprime (α r) (β r))
    {k₀ e l j : ℤ} (hk₀ : stripPart k₀ = q) (he : HasLevel (F.crossingEnds γ k₀) e)
    (he' : HasLevel (F.crossingEnds γ k₀) (e + 1)) (hmid : F.IsMiddleLevel γ k₀ e l)
    {k₁ : ℤ} (hk₁ : stripPart k₁ = r) (hj : HasLevel (F.crossingEnds γ k₁) j)
    (hcase : HasLevel (F.crossingEnds γ k₁) (j + 1) ∧ 3 ≤ β r ∨ (α r + β r * j).natAbs ≠ 1)
    {m : ℕ} {t : ℕ → ℝ} {w₀ : ℕ → ℤ}
    (hrun : ∀ p ≤ 2 * m, F.IsPiece (fun x => (γ x : M)) (if Even p then q else r) (t p) (t (p + 1))
      ∧ HasWinding (W (if Even p then q else r)) (fun x => (γ x : M)) (t p) (t (p + 1)) (w₀ p))
    (hunit : ∀ p ≤ 2 * m, Even p → w₀ p = 1 ∨ w₀ p = -1) (hspan : t (2 * m + 1) ≤ t 0 + 1) :
    ∃ (N : ℕ) (ν : ℕ → ℝ) (w : ℕ → ℤ) (n : ℕ) (g : ℤ) (rest : List (Bool × ℤ)),
      StrictMono ν ∧ ν (2 * N) = ν 0 + 1 ∧ m < N ∧
      (∀ p ≤ 2 * m, ν p = t p ∧ ν (p + 1) = t (p + 1) ∧ w p = w₀ p) ∧
      (∀ p, (if Even p then q else r) ≠ 0 ∧
        F.IsPiece (fun x => (γ x : M)) (if Even p then q else r) (ν p) (ν (p + 1)) ∧
        HasWinding (W (if Even p then q else r)) (fun x => (γ x : M)) (ν p) (ν (p + 1)) (w p)) ∧
      1 ≤ n ∧ g = (n : ℤ) * w (2 * m + 1) ∧ (rest = [] → w (2 * N - 1) = w (2 * m + 1)) ∧
      IsTight (((List.range m).map fun i => (decide (0 < w₀ (2 * i)), w₀ (2 * i + 1))) ++
        (decide (0 < w₀ (2 * m)), g) :: rest) ∧
      syllableProd (((List.range m).map fun i => (decide (0 < w₀ (2 * i)), w₀ (2 * i + 1))) ++
          (decide (0 < w₀ (2 * m)), g) :: rest) =
        ((List.range (2 * N)).map fun p =>
          of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod := by
  obtain ⟨N, ν, hN, hν, hν0, hν2, hpiece, hlen⟩ :=
    hT.exists_cut hfin hq hr hqr (by simpa using (hrun 0 (Nat.zero_le _)).1)
  have hpart : ∀ p : ℕ, (if Even p then q else r) ≠ 0 := fun p => by split_ifs <;> assumption
  choose w hw using fun p : ℕ => exists_hasWinding (W := W (if Even p then q else r)) (hpiece p).lt.le
    ((hM _ (hpart p)).isPartTurn.1.comp (hpiece p).continuousOn fun x hx =>
      ((hpiece p).mapsTo hx).1)
    ((hM _ (hpart p)).isPartTurn.2.1 _
      ⟨((hpiece p).mapsTo (left_mem_Icc.2 (hpiece p).lt.le)).1, (hpiece p).start_mem⟩)
    ((hM _ (hpart p)).isPartTurn.2.1 _
      ⟨((hpiece p).mapsTo (right_mem_Icc.2 (hpiece p).lt.le)).1, (hpiece p).end_mem⟩)
  -- the run is the start
  have ht : ∀ p ≤ 2 * m + 1, ν p = t p := fun p => by
    induction p with
    | zero => exact fun _ => hν0
    | succ p ih =>
      intro hp
      have h := hpiece p
      rw [ih (by omega)] at h
      exact h.right_eq (hrun p (by omega)).1
  have hwrun : ∀ p ≤ 2 * m, w p = w₀ p := fun p hp => by
    have h := hw p
    rw [ht p (by omega), ht (p + 1) (by omega)] at h
    exact h.unique (hrun p hp).1.lt.le (hrun p hp).2
  -- it is shorter than the period
  have hmN : m < N := by
    by_contra hge
    have h1 := hν (show 2 * N < 2 * m + 1 by omega)
    rw [hν2, ht (2 * m + 1) le_rfl] at h1
    linarith
  have hlen' : ∀ p, ν (p + 1) ≤ ν p + 1 := hlen
  have hb : ∀ i, w (2 * i + 1) ≠ 0 := fun i => by
    have hp := hpiece (2 * i + 1)
    have h := hw (2 * i + 1)
    rw [if_neg (Nat.not_even_two_mul_add_one i)] at hp h
    exact hT.winding_ne_zero hr (hM r hr) hk₁ hj hβr hcr hcase hp (hlen' _) h
  have hzero : ∀ i, w (2 * (i + 1)) = 0 → w (2 * i + 1) = w (2 * (i + 1) + 1) := by
    intro i h0
    have hp := hpiece (2 * (i + 1))
    have h := hw (2 * (i + 1))
    rw [if_pos (even_two_mul _)] at hp h
    rw [h0] at h
    obtain ⟨σ, hσ, x, c, hd, k', hd', hc, hc', hk, hk', ha, hx, hx', hb', e₁, e₂⟩ :=
      hT.exists_crossings_of_winding_zero hq (hM q hq) hk₀ he he' hβq hcq hp (hlen' _) h
    have hiq : stripPart k₀ ≠ r := hk₀ ▸ hqr
    have hp₁ := hpiece (2 * i + 1)
    have h₁ := hw (2 * i + 1)
    have hp₂ := hpiece (2 * (i + 1) + 1)
    have h₂ := hw (2 * (i + 1) + 1)
    rw [if_neg (Nat.not_even_two_mul_add_one _)] at hp₁ h₁ hp₂ h₂
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring] at hp₁ h₁
    have w₁ := (hT.hasWinding_of_junction hmid hr (hM r hr) hiq (hk.trans hk₀.symm) hc
      (.inl ⟨rfl, rfl⟩) ha hx hσ e₁ hp₁ (hlen' (2 * i + 1)) (.inr rfl)).1 rfl
    have w₂ := (hT.hasWinding_of_junction hmid hr (hM r hr) hiq (hk'.trans hk₀.symm) hc'
      (.inr ⟨rfl, rfl⟩) hb' hx' (ρ := -σ) (by omega) (by push_cast; linarith) hp₂
      (hlen' _) (.inl rfl)).2 rfl
    rw [h₁.unique hp₁.lt.le w₁, h₂.unique hp₂.lt.le w₂, neg_neg]
  set v : ℕ → ℤ × ℤ := fun i => (w (2 * i), w (2 * i + 1)) with hv
  obtain ⟨d, hd⟩ : ∃ d, N = m + 1 + d := ⟨N - (m + 1), by omega⟩
  obtain ⟨n, rest, hn, hlast, htight, hprod⟩ := exists_tight_syllables
    (pre := (List.range m).map v) (u := v m) (post := (List.range d).map fun i => v (m + 1 + i))
    (by
      simp only [List.forall_mem_map, List.mem_range, hv]
      exact fun i hi => ⟨hwrun (2 * i) (by omega) ▸ hunit _ (by omega) (even_two_mul i), hb i⟩)
    ⟨show w (2 * m) = 1 ∨ w (2 * m) = -1 by rw [hwrun _ le_rfl]; exact hunit _ le_rfl (even_two_mul m),
      hb m⟩
    (by simp only [List.forall_mem_map, hv]; exact fun i _ => hb _)
    (by
      rw [show v m :: (List.range d).map (fun i => v (m + 1 + i)) =
        (List.range (d + 1)).map fun i => v (m + i) by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp [Function.comp_def, add_assoc, add_comm 1]]
      refine List.isChain_iff_getElem.2 fun i hi h0 => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, hv] at h0 ⊢
      rw [← add_assoc] at h0 ⊢
      exact hzero _ h0)
  have hpre : ((List.range m).map v).map (fun x => (decide (0 < x.1), x.2)) =
      (List.range m).map fun i => (decide (0 < w₀ (2 * i)), w₀ (2 * i + 1)) := by
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    simp [hv, hwrun (2 * i) (by omega), hwrun (2 * i + 1) (by omega)]
  rw [hpre, show (v m).1 = w₀ (2 * m) from hwrun _ le_rfl] at htight hprod
  refine ⟨N, ν, w, n, (n : ℤ) * w (2 * m + 1), rest, hν, by linarith, hmN,
    fun p hp => ⟨ht p (by omega), ht (p + 1) (by omega), hwrun p hp⟩,
    fun p => ⟨hpart p, hpiece p, hw p⟩, hn, rfl, fun hr0 => ?_, htight, hprod.trans ?_⟩
  · rcases d with - | d
    · rw [show 2 * N - 1 = 2 * m + 1 by omega]
    · have := hlast hr0 (v (m + 1 + d))
        (List.mem_map.2 ⟨d, List.mem_range.2 d.lt_succ_self, rfl⟩)
      simp only [hv] at this
      rwa [show 2 * N - 1 = 2 * (m + 1 + d) + 1 by omega]
  · have hall : (List.range m).map v ++ v m :: (List.range d).map (fun i => v (m + 1 + i)) =
        (List.range N).map v := by
      rw [hd, List.range_add, List.range_succ]
      simp [Function.comp_def]
    rw [hall]
    clear hall hd hν2 hmN hpre hlast hprod htight hN
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih,
        show 2 * (N + 1) = 2 * N + 1 + 1 by ring, List.range_succ (n := 2 * N + 1), List.range_succ (n := 2 * N)]
      simp [hv, hqr.symm]

end IsTautCircle

end Manifold3.SeifertIsotopy.LevelFrame
