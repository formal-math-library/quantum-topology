/-
No passage returns in a part with no unit, where the word is in the orbit of two powers.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CrossingParity
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.GapClasses
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.NonunitPieces
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ReturnClasses
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightTight

/-!
# No return beside a wave, in a part with no unit

Let the circle wind nowhere by zero in the part `q` of multiplicity two, let the other part `r`
have no unit winding, and let a passage return to its side in `r` while a wave crosses it twice.
Beside the return the pieces in `r` cross one strip at most, so their windings are no units modulo
the multiplicity, and two of them are no multiples of it. If all windings in `q` are `±1` then the
returns are even in number, as the crossings with the bottom circle are. In any case both classes
of gaps occur twice, which the orbit of a product of two powers does not allow.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.false_of_return_nonunit`
-/

open Set Function
open FreeGroup (of)
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

omit [T2Space M] in
/-- A time of a cut at which the curve is on the dividing circle is one of the cuts. -/
private theorem exists_cut_eq {e : ℝ → M} {τ : ℕ → Fin 3} {K : ℕ} {ν : ℕ → ℝ}
    (hp : ∀ p, F.IsPiece e (τ p) (ν p) (ν (p + 1))) {t : ℝ} (ht : t ∈ Ico (ν 0) (ν K))
    (hD : e t ∈ D') : ∃ p < K, ν p = t := by
  induction K with
  | zero => exact absurd (ht.1.trans_lt ht.2) (lt_irrefl _)
  | succ K ih =>
    rcases lt_trichotomy t (ν K) with g | g | g
    · obtain ⟨p, hpK, e⟩ := ih ⟨ht.1, g⟩
      exact ⟨p, hpK.trans K.lt_succ_self, e⟩
    · exact ⟨K, K.lt_succ_self, g.symm⟩
    · exact absurd hD ((hp K).notMem t ⟨g, ht.2⟩)

/-- **No return in a part with no unit.** In the orbit of `x ^ A * y ^ B`, if no piece in the part
of multiplicity two winds by zero, an even number of crossings with the bottom circle and a wave
of three periods leave no return in the other part. -/
theorem IsTautCircle.false_of_return_nonunit (hT : F.IsTautCircle γ)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle}
    {R : Fin 3 → M → ℝ} (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i)) (hβq : β q = 2)
    (hβr : 3 ≤ β r) (hcr : IsCoprime (α r) (β r))
    (hunit : ∀ d, ¬(α r + β r * d = 1 ∨ α r + β r * d = -1))
    (hqne : ∀ a b z, F.IsPiece (fun t => (γ t : M)) q a b →
      HasWinding (W q) (fun t => (γ t : M)) a b z → z ≠ 0)
    {n : ℕ} (hn : Even n) {μ : ℕ → ℝ} (hμ : StrictMono μ) (hμn : μ n = μ 0 + 1)
    (hμD : ∀ i ≤ n, (γ (μ i) : M) ∈ D)
    (hμoff : ∀ i < n, ∀ t ∈ Ioo (μ i) (μ (i + 1)), (γ t : M) ∉ D)
    {k : ℤ} {u w : ℝ} {c : ℝ → ℂ} (hk : stripPart k = r) (hc : F.IsPassage γ k u w c)
    (hu : c u ∉ spots) (hw : c w ∉ spots) (hre : (c u).re = (c w).re)
    {a b : ℝ} {d : ℝ → ℂ} {P : ℤ} (hwave : F.IsReturn (fun t => (γ t : M)) a b d)
    (hlen : b ≤ a + 1) (hP : 3 ≤ |P|) (hdP : (d b).re = (d a).re + P)
    (horbit : ∀ (N : ℕ) (ν : ℕ → ℝ) (z : ℕ → ℤ), StrictMono ν → ν (2 * N) = ν 0 + 1 →
      (∀ p, (if Even p then q else r) ≠ 0 ∧
        F.IsPiece (fun t => (γ t : M)) (if Even p then q else r) (ν p) (ν (p + 1)) ∧
        HasWinding (W (if Even p then q else r)) (fun t => (γ t : M)) (ν p) (ν (p + 1)) (z p)) →
      ∃ (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ),
        IsConj ((List.range (2 * N)).map fun p =>
            of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ z p).prod
          (φ (of 0 ^ A * of 1 ^ B))) : False := by
  classical
  have hper : Periodic (fun t => (γ t : M)) 1 := fun t =>
    congrArg Subtype.val (hT.isCrossingCircle.periodic t)
  have hret : F.IsPiece (fun t => (γ t : M)) r u w := hk ▸ hc.isPiece hu hw
  -- the pieces in turn from one of `q`
  obtain ⟨N, ν₀, hN, hν₀, hν₀0, hν₀2, hp₀, -⟩ := hT.exists_cut hfin hr hq hqr.symm hret
  set τ : ℕ → Fin 3 := fun p => if Even p then q else r with hτ
  set ν : ℕ → ℝ := fun p => ν₀ (p + 1) with hνdef
  have hν : StrictMono ν := fun x y h => hν₀ (Nat.succ_lt_succ h)
  have hτ0 : ∀ p, τ p ≠ 0 := fun p => by simp only [hτ]; split_ifs <;> assumption
  have hpiece : ∀ p, F.IsPiece (fun t => (γ t : M)) (τ p) (ν p) (ν (p + 1)) := fun p => by
    have h := hp₀ (p + 1)
    by_cases e : Even p <;> simp [hτ, hνdef, Nat.even_add_one, e] at h ⊢ <;> exact h
  have hν2 : ν (2 * N) = ν 0 + 1 := by
    have h₁ := hp₀ 0
    have h₂ := hp₀ (2 * N)
    rw [if_pos Even.zero] at h₁
    rw [if_pos (even_two_mul N)] at h₂
    obtain ⟨z, hz⟩ : ∃ z, HasWinding (W r) (fun t => (γ t : M)) (ν₀ 0) (ν₀ (0 + 1)) z :=
      let ⟨_, _, _, x, y, _, _, h⟩ := hT.exists_torus_winding hr (hM r hr) h₁
      ⟨_, h⟩
    have h₃ := (h₁.add_int hper hz 1).1
    rw [Int.cast_one, hν₀0, ← hν₀2] at h₃
    exact h₂.right_eq h₃
  choose θ hθ hθG x y hxe hxy hwin using fun p =>
    hT.exists_torus_winding (hτ0 p) (hM _ (hτ0 p)) (hpiece p)
  set z : ℕ → ℤ := fun p => α (τ p) * x p + β (τ p) * y p with hz
  have hqτ : ∀ i, τ (2 * i) = q := fun i => if_pos (even_two_mul i)
  have hrτ : ∀ i, τ (2 * i + 1) = r := fun i => if_neg (Nat.not_even_two_mul_add_one i)
  -- a passage across gives a level
  obtain ⟨k₁, k₂, t₁, t₂, t₃, t₄, hk₁, hk₂, ha1, h12, h23, h34, hb4, hend₁, hend₂, hin₁, hin₂⟩ :=
    hwave.exists_two_crossings hr hP hdP
  have hcross : ∀ {k' : ℤ} {s t : ℝ}, a < s → s < t → t < b →
      ((d s).re = k' / 2 ∧ (d t).re = ((k' : ℝ) + 1) / 2 ∨
        (d s).re = ((k' : ℝ) + 1) / 2 ∧ (d t).re = k' / 2) →
      (∀ x ∈ Ioo s t, (d x).re ∈ Ioo ((k' : ℝ) / 2) ((k' + 1) / 2)) →
      F.IsPassage γ k' s t d ∧ d s ∉ spots ∧ d t ∉ spots := fun {k' s t} hs hst ht hend hin =>
    ⟨⟨hst, hwave.continuousOn.mono (Icc_subset_Icc hs.le ht.le), hin,
      fun x hx => (hwave.lift x ⟨hs.trans hx.1, hx.2.trans ht⟩).2,
      hend.elim (fun g => .inl g.1) fun g => .inr g.1,
      hend.elim (fun g => .inr g.2) fun g => .inl g.2⟩,
      (hwave.lift s ⟨hs, hst.trans ht⟩).1, (hwave.lift t ⟨hs.trans hst, ht⟩).1⟩
  obtain ⟨hc₁, hd₁, hd₂⟩ := hcross ha1 h12 (h23.trans_lt (h34.trans hb4)) hend₁ hin₁
  obtain ⟨hc₂, hd₃, hd₄⟩ := hcross (ha1.trans (h12.trans_le h23)) h34 hb4 hend₂ hin₂
  obtain ⟨j, hj⟩ : ∃ j, HasLevel (F.crossingEnds γ k) j := by
    rw [← F.crossingEnds_eq_of_stripPart (γ := γ) (hk₁.trans hk.symm)]
    have hgap : ∀ s, d s ∈ stripSides k₁ → d s ∉ spots → IsGap (d s).im := fun s hs hsp =>
      hs.elim (fun g => isGap_of_notMem_spots (m := k₁) g hsp)
        fun g => isGap_of_notMem_spots (m := k₁ + 1) (by simpa using g) hsp
    rcases hend₁ with ⟨g, g'⟩ | ⟨g, g'⟩
    · exact ⟨_, ((d t₁).im, (d t₂).im),
        ⟨t₁, t₂, d, hc₁, .inl ⟨Complex.ext g rfl, Complex.ext g' rfl⟩⟩,
        hgap t₁ hc₁.left_mem hd₁, hgap t₂ hc₁.right_mem hd₂, (add_sub_cancel _ _).symm⟩
    · exact ⟨_, ((d t₂).im, (d t₁).im),
        ⟨t₁, t₂, d, hc₁, .inr ⟨Complex.ext g rfl, Complex.ext g' rfl⟩⟩,
        hgap t₂ hc₁.right_mem hd₂, hgap t₁ hc₁.left_mem hd₁, (add_sub_cancel _ _).symm⟩
  -- the classes of the windings in `r`
  have hndvd : ¬β r ∣ α r := fun hd => by
    have := Int.isUnit_iff.1 (hcr.isUnit_of_dvd' (x := β r) hd dvd_rfl)
    omega
  have hx1 : ∀ i, |x (2 * i + 1)| ≤ 1 := fun i => by
    have h₁ := hpiece (2 * i + 1)
    have h₂ := hθG (2 * i + 1)
    rw [hrτ] at h₁ h₂
    exact hT.abs_crossed_le_one_of_return hr (hM r hr) hk hj hc hu hw hre h₁ (hθ _) h₂ (hxe _)
  have hclass : ∀ i, z (2 * i + 1) ≠ 0 ∧ ¬β r ∣ z (2 * i + 1) - 1 ∧ ¬β r ∣ z (2 * i + 1) + 1 ∧
      (β r ∣ z (2 * i + 1) ↔ x (2 * i + 1) = 0) := by
    intro i
    have hy := hxy (2 * i + 1)
    simp only [hz, hrτ]
    rcases (show x (2 * i + 1) = 0 ∨ x (2 * i + 1) = 1 ∨ x (2 * i + 1) = -1 by
      have := abs_le.1 (hx1 i); omega) with e | e | e <;> rw [e]
    · refine ⟨by simp [show β r ≠ 0 by omega, hy e], fun hd => ?_, fun hd => ?_, by simp⟩
      · have := Int.le_of_dvd one_pos ((dvd_sub_right (by simp)).1 hd)
        omega
      · have := Int.le_of_dvd one_pos ((dvd_add_right (by simp)).1 hd)
        omega
    · refine ⟨fun h0 => hndvd ⟨-y (2 * i + 1), by linarith⟩, fun ⟨c, hc⟩ => ?_, fun ⟨c, hc⟩ => ?_,
        iff_of_false (fun hd => hndvd ?_) one_ne_zero⟩
      · exact hunit (y (2 * i + 1) - c) (.inl (by linarith))
      · exact hunit (y (2 * i + 1) - c) (.inr (by linarith))
      · simpa using hd
    · refine ⟨fun h0 => hndvd ⟨y (2 * i + 1), by linarith⟩, fun ⟨c, hc⟩ => ?_, fun ⟨c, hc⟩ => ?_,
        iff_of_false (fun hd => hndvd ?_) (by norm_num)⟩
      · exact hunit (c - y (2 * i + 1)) (.inr (by linarith))
      · exact hunit (c - y (2 * i + 1)) (.inl (by linarith))
      · simpa using hd
  -- the cut of a passage of `r`
  have hlocate : ∀ {k' : ℤ} {s t : ℝ} {e : ℝ → ℂ}, stripPart k' = r → F.IsPassage γ k' s t e →
      e s ∉ spots → e t ∉ spots → ∃ i < N, ∃ l : ℤ, ν (2 * i + 1) = s + l ∧
        (β r ∣ z (2 * i + 1) ↔ (e t).re = (e s).re) := by
    intro k' s t e hk' he hs ht
    have hp : F.IsPiece (fun t => (γ t : M)) r s t := hk' ▸ he.isPiece hs ht
    obtain ⟨θ', hθ', hθ'G, x', y', hx', -, hwin'⟩ := hT.exists_torus_winding hr (hM r hr) hp
    set l : ℤ := -⌊s - ν 0⌋ with hl
    obtain ⟨hp', hwin''⟩ := hp.add_int hper hwin' l
    have hI : s + (l : ℝ) ∈ Ico (ν 0) (ν (2 * N)) := by
      rw [hν2, hl]
      push_cast
      constructor <;> linarith [Int.floor_le (s - ν 0), Int.lt_floor_add_one (s - ν 0)]
    obtain ⟨p, hpN, hps⟩ := exists_cut_eq hpiece hI hp'.start_mem
    have hq' := hpiece p
    rw [hps] at hq'
    have hpt : ν (p + 1) = t + l := hq'.right_eq hp'
    rw [hpt] at hq'
    obtain ⟨v, hv⟩ := nonempty_Ioo.2 hp'.lt
    have hτr : τ p = r := F.eq_of_mem_part (hτ0 p) hr (hq'.mapsTo (Ioo_subset_Icc_self hv)).1
      (hp'.mapsTo (Ioo_subset_Icc_self hv)).1 (hp'.notMem v hv)
    obtain ⟨i, rfl⟩ : ∃ i, p = 2 * i + 1 := by
      rcases Nat.even_or_odd' p with ⟨i, e | e⟩
      · exact absurd ((e ▸ hqτ i : τ p = q).symm.trans hτr) hqr
      · exact ⟨i, e⟩
    refine ⟨i, by omega, l, hps, ?_⟩
    have hwp := hwin (2 * i + 1)
    rw [hps, hpt, hrτ] at hwp
    have e₁ : z (2 * i + 1) = α r * x' + β r * y' := by
      simp only [hz, hrτ]
      exact hwp.unique hp'.lt.le hwin''
    have e₂ := (hT.lift_step (hM r hr) hp hθ' hθ'G he hk' le_rfl le_rfl).1
    rw [hx'] at e₂
    rw [e₁, dvd_add_left (dvd_mul_right _ _)]
    constructor
    · intro hd
      have hx0 : β r ∣ x' := hcr.symm.dvd_of_dvd_mul_left hd
      obtain ⟨x₁, hx₁, e₃⟩ := he.re_cases
      have hxx : x' = x₁ := by exact_mod_cast e₂.trans e₃
      have : x' = 0 := Int.eq_zero_of_abs_lt_dvd hx0 (by rw [hxx]; omega)
      rw [this, Int.cast_zero] at e₂
      linarith
    · intro hd
      have : x' = 0 := by exact_mod_cast (show (x' : ℝ) = 0 by rw [e₂, hd]; ring)
      simp [this]
  -- the word
  obtain ⟨φ, A, B, hconj⟩ := horbit N ν z hν hν2 fun p => ⟨hτ0 p, hpiece p, hwin p⟩
  set L₀ : List (ℤ × ℤ) := (List.range N).map fun i => (z (2 * i), z (2 * i + 1)) with hL₀
  have hprod : (L₀.map fun p => of 0 ^ p.1 * of 1 ^ p.2).prod = ((List.range (2 * N)).map fun p =>
      of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ z p).prod := by
    simp only [hL₀]
    clear * - hqr
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih,
        show 2 * (N + 1) = 2 * N + 1 + 1 by ring, List.range_succ (n := 2 * N + 1),
        List.range_succ (n := 2 * N)]
      simp [hqr.symm]
  set S : Finset ℕ := (Finset.range N).filter fun i => β r ∣ z (2 * i + 1) with hS
  set S' : Finset ℕ := (Finset.range N).filter fun i => ¬β r ∣ z (2 * i + 1) with hS'
  have hcount : (L₀.map Prod.snd).countP (fun v => decide (β r ∣ v)) = S.card ∧
      (L₀.map Prod.snd).countP (fun v => !decide (β r ∣ v)) = S'.card := by
    simp only [hL₀, List.map_map, List.countP_map]
    constructor <;> rw [List.countP_eq_length_filter]
    · rfl
    · rw [hS', Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range,
        Multiset.filter_coe, Multiset.coe_card]
      refine congrArg List.length (List.filter_congr fun i _ => ?_)
      simp [decide_not]
  have hS'2 : 2 ≤ S'.card := by
    obtain ⟨i₁, hi₁, l₁, hs₁, he₁⟩ := hlocate hk₁ hc₁ hd₁ hd₂
    obtain ⟨i₂, hi₂, l₂, hs₂, he₂⟩ := hlocate hk₂ hc₂ hd₃ hd₄
    refine Finset.one_lt_card.2 ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi₁, fun hd => ?_⟩,
      i₂, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi₂, fun hd => ?_⟩, fun e => ?_⟩
    · rcases hend₁ with ⟨g, g'⟩ | ⟨g, g'⟩ <;> have := he₁.1 hd <;> rw [g, g'] at this <;> linarith
    · rcases hend₂ with ⟨g, g'⟩ | ⟨g, g'⟩ <;> have := he₂.1 hd <;> rw [g, g'] at this <;> linarith
    · rw [← e, hs₁] at hs₂
      have hlt : |((l₂ - l₁ : ℤ) : ℝ)| < 1 := by
        push_cast
        rw [abs_lt]
        constructor <;> linarith
      have hll : l₂ - l₁ = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      rw [show l₂ = l₁ by omega] at hs₂
      linarith
  have hS1 : 1 ≤ S.card := by
    obtain ⟨i, hi, -, -, he⟩ := hlocate hk hc hu hw
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, he.2 hre.symm⟩⟩
  have hqz : ∀ i, z (2 * i) ≠ 0 := fun i => by
    have h₁ := hpiece (2 * i)
    have h₂ := hwin (2 * i)
    simp only [hz, hqτ] at h₁ h₂ ⊢
    exact hqne _ _ _ h₁ h₂
  have hsum : 2 ≤ S.card + (L₀.map fun p => p.1.natAbs - 1).sum := by
    by_contra hlt
    -- each piece of `q` winds once, so crosses an odd number of strips
    have hone : ∀ i < N, x (2 * i) % 2 = 1 := by
      intro i hi
      have h1 : (z (2 * i)).natAbs - 1 ≤ (L₀.map fun p => p.1.natAbs - 1).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, rfl⟩)
      have h2 := hqz i
      have h3 : z (2 * i) = α q * x (2 * i) + 2 * y (2 * i) := by simp only [hz, hqτ, hβq]
      by_contra h4
      obtain ⟨v, hv⟩ : (2 : ℤ) ∣ x (2 * i) := by omega
      rw [hv, mul_left_comm, ← mul_add] at h3
      generalize α q * v + y (2 * i) = v' at h3
      omega
    obtain ⟨v, hv⟩ := hT.two_dvd_sum_crossed_sub hM hμ hμn hμD hμoff hν hν2
      (fun p => ⟨hτ0 p, hpiece p⟩) hθ hθG hxe
    have hsplit : ∑ p ∈ Finset.range (2 * N), x p =
        ∑ i ∈ Finset.range N, (x (2 * i) + x (2 * i + 1)) := by
      clear * -
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]
        ring
    obtain ⟨m, hm⟩ : (2 : ℤ) ∣ (∑ i ∈ Finset.range N, (x (2 * i) + x (2 * i + 1))) - S.card := by
      rw [hS, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i hi => ?_
      have h1 := abs_le.1 (hx1 i)
      have h2 := hone i (Finset.mem_range.1 hi)
      have h3 := (hclass i).2.2.2
      split_ifs with h4
      · have := h3.1 h4
        omega
      · have := mt h3.2 h4
        omega
    obtain ⟨n', rfl⟩ := hn
    rw [hsplit] at hv
    omega
  refine false_of_two_classes φ A B hβr Prod.fst Prod.snd (w := L₀) ?_ ?_ (hcount.1 ▸ hsum)
    (hcount.2 ▸ hS'2) (hprod ▸ hconj)
  · simp only [hL₀, List.forall_mem_map]
    exact fun i _ => hqz i
  · simp only [hL₀, List.forall_mem_map]
    exact fun i _ => ⟨(hclass i).1, (hclass i).2.1, (hclass i).2.2.1⟩

end Manifold3.SeifertIsotopy.LevelFrame

end
