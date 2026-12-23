/-
A circle with a wave thin at both unit levels has only single turns in that part.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.DoubledGaps
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightTight
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveEnds

/-!
# Single turns in the part of a thin wave

Let the word of a taut circle, none of whose pieces has winding zero, be in the orbit of the
commutator or of a product of two powers, and let a straight wave be thin in a part `q` of
multiplicity two at both its unit levels and not thin in the other part. The wave then winds
both ways in `q` and somewhere more than once in `r`. As a doubled letter would make all gaps
units, every piece in `q` winds once: every return is thin there and has no stretch back.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.winding_sign_of_thin`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.winding_ne_zero_of_straight`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.re_ne_of_winding_sign`
-/

open Set Function List
open FreeGroup (of)

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β}

/-- A piece moved by a number of periods, with its winding. -/
private theorem IsPiece.add_int {e : ℝ → M} (hper : Periodic e 1) {i : Fin 3} {a b : ℝ}
    (h : F.IsPiece e i a b) {W : M → Circle} {n : ℤ} (hn : HasWinding W e a b n) (m : ℤ) :
    F.IsPiece e i (a + m) (b + m) ∧ HasWinding W e (a + m) (b + m) n := by
  have hsub : ∀ t ∈ Icc (a + m) (b + m), t - m ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : ∀ t : ℝ, e (t - m) = e t := fun t => by simpa using hper.sub_int_mul_eq m (x := t)
  obtain ⟨θ, hθ, hθW, hθn⟩ := hn
  refine ⟨⟨by linarith [h.lt], ?_, fun t ht => he t ▸ h.mapsTo (hsub t ht),
    by simpa [← he (a + m)] using h.start_mem, by simpa [← he (b + m)] using h.end_mem,
    fun t ht => he t ▸ h.notMem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, fun t => θ (t - m),
    hθ.comp (by fun_prop) hsub, fun t ht => he t ▸ hθW _ (hsub t ht), by simpa using hθn⟩
  exact (h.continuousOn.comp (f := fun t : ℝ => t - m) (by fun_prop) hsub).congr
    fun t _ => (he t).symm

/-- The word of the pieces in turn by the pairs of a piece of `q` and the one after it. -/
private theorem prod_range_two_mul {q r : Fin 3} (hqr : q ≠ r) (w : ℕ → ℤ) : ∀ N : ℕ,
    ((List.range (2 * N)).map fun p =>
        of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod =
      ((List.range N).map fun i => of 0 ^ w (2 * i) * of 1 ^ w (2 * i + 1)).prod
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ (n := N), List.map_append, List.prod_append, ← prod_range_two_mul hqr w N,
      show 2 * (N + 1) = 2 * N + 1 + 1 by ring, List.range_succ (n := 2 * N + 1),
      List.range_succ (n := 2 * N)]
    simp [hqr.symm]

variable {γ : C(ℝ, L)}

/-- A stretch of a straight wave from a side of a strip to a side of it runs to the right. -/
private theorem IsStraightWave.sides {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {k P α₀ : ℤ} {s : ℤ → ℝ}
    (h : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) {l : ℤ} {u v : ℝ} (hau : a < u) (huv : u < v)
    (hvb : v < b) {x₁ x₂ : ℤ} (hx₁ : x₁ = 0 ∨ x₁ = 1) (hx₂ : x₂ = 0 ∨ x₂ = 1)
    (e₁ : (c u).re = (l + x₁) / 2) (e₂ : (c v).re = (l + x₂) / 2) : x₁ = 0 ∧ x₂ = 1 := by
  have hline : ∀ {t : ℝ} {i : ℤ}, t ∈ Ioo a b → (c t).re = (i : ℝ) / 2 → t ∈ Icc a₁ b₁ := by
    intro t i ht hti
    constructor <;> by_contra hlt <;> push Not at hlt
    · have g := h.left_strip t ⟨ht.1, hlt⟩
      rw [hti] at g
      have g₁ : k - 1 < i := by exact_mod_cast (show (k : ℝ) - 1 < i by linarith [g.1])
      have g₂ : i < k := by exact_mod_cast (show (i : ℝ) < k by linarith [g.2])
      omega
    · have g := h.right_strip t ⟨hlt, ht.2⟩
      rw [hti] at g
      have g₁ : k + 2 * P < i := by exact_mod_cast (show (k : ℝ) + 2 * P < i by linarith [g.1])
      have g₂ : i < k + 2 * P + 1 := by
        exact_mod_cast (show (i : ℝ) < k + 2 * P + 1 by linarith [g.2])
      omega
  have hu : u ∈ Icc a₁ b₁ :=
    hline ⟨hau, huv.trans hvb⟩ (i := l + x₁) (by rw [e₁]; push_cast; rfl)
  have hv : v ∈ Icc a₁ b₁ :=
    hline ⟨hau.trans huv, hvb⟩ (i := l + x₂) (by rw [e₂]; push_cast; rfl)
  obtain ⟨i, hi0, hi1, hi⟩ := h.straight.exists_index h.one_le ⟨hu.1, huv.trans_le hv.2⟩
  rcases hi.1.eq_or_lt with g | g
  · have g' := h.straight.re_eq i hi0 hi1.le
    rw [g, e₁] at g'
    suffices x₁ < x₂ by omega
    by_cases hlt : v < s (i + 1)
    · have g'' := h.straight.re_mem i hi0 hi1 v ⟨g ▸ huv, hlt⟩
      rw [e₂, ← g'] at g''
      exact_mod_cast (show (x₁ : ℝ) < x₂ by linarith [g''.1])
    · have g'' := h.straight.le_re h.one_le (j := i + 1) (by omega) (by omega) (t := v)
        ⟨not_lt.1 hlt, hv.2⟩
      rw [e₂] at g''
      push_cast at g' g''
      exact_mod_cast (show (x₁ : ℝ) < x₂ by linarith)
  · have g' := h.straight.re_mem i hi0 hi1 u ⟨g, hi.2⟩
    rw [e₁] at g'
    push_cast at g'
    have g₁ : k + i < l + x₁ := by exact_mod_cast (show (k : ℝ) + i < l + x₁ by linarith [g'.1])
    have g₂ : l + x₁ < k + i + 1 := by
      exact_mod_cast (show (l : ℝ) + x₁ < k + i + 1 by linarith [g'.2])
    omega

/-- **No winding zero in the part where a straight wave is not thin.** -/
theorem IsTautCircle.winding_ne_zero_of_straight [T2Space M] (hT : F.IsTautCircle γ) {r : Fin 3}
    (hr : r ≠ 0) {W : M → Circle} {G : M → Circle × Circle} {R : M → ℝ}
    (hM : F.IsPartMap r W G R) (hβr : 2 ≤ β r) (hcr : IsCoprime (α r) (β r))
    {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {k P α₀ : ℤ} {s : ℤ → ℝ}
    (hw : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hbig : ¬IsThinIn α β r c a b)
    {t₁ t₂ : ℝ} (hpiece : F.IsPiece (fun t => (γ t : M)) r t₁ t₂) (hlen : t₂ ≤ t₁ + 1) {n : ℤ}
    (hn : HasWinding W (fun t => (γ t : M)) t₁ t₂ n) : n ≠ 0 := by
  simp only [IsThinIn, not_forall] at hbig
  obtain ⟨l, hl, u, v, hau, huv, hvb, hin, x₁, x₂, hx₁, hx₂, e₁, e₂, hbig⟩ := hbig
  obtain ⟨rfl, rfl⟩ := hw.sides hau huv hvb hx₁ hx₂ e₁ e₂
  have hpass : F.IsPassage γ l u v c := ⟨huv,
    hw.isReturn.continuousOn.mono (Icc_subset_Icc hau.le hvb.le), hin,
    fun t ht => (hw.isReturn.lift t ⟨hau.trans ht.1, ht.2.trans hvb⟩).2,
    .inl (by simpa using e₁), .inr (by simpa using e₂)⟩
  have hgap : ∀ (x : ℤ) {t : ℝ}, t ∈ Ioo a b → (c t).re = (l + x) / 2 → IsGap (c t).im :=
    fun x t ht e => isGap_of_notMem_spots (m := l + x) (by rw [e]; push_cast; ring)
      (hw.isReturn.lift t ht).1
  have hlevel : HasLevel (F.crossingEnds γ l) (⌊(c v).im⌋ - ⌊(c u).im⌋) :=
    ⟨((c u).im, (c v).im), ⟨u, v, c, hpass,
      .inl ⟨Complex.ext (by simpa using e₁) rfl, Complex.ext (by simpa using e₂) rfl⟩⟩,
      hgap 0 ⟨hau, huv.trans hvb⟩ e₁, hgap 1 ⟨hau.trans huv, hvb⟩ e₂, by simp⟩
  refine hT.winding_ne_zero hr hM hl hlevel hβr hcr (.inr fun h => hbig ?_) hpiece hlen hn
  simp only [sub_zero, mul_one]
  exact (Int.abs_eq_natAbs _).trans_le (by exact_mod_cast h.le)

/-- **Every piece in the part of a thin wave winds once.** -/
theorem IsTautCircle.winding_sign_of_thin [T2Space M] (hT : F.IsTautCircle γ)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {W : Fin 3 → M → Circle} (hW : ∀ i, i ≠ 0 → F.IsPartTurn i (W i))
    (hβq : β q = 2) {e : ℤ} (he1 : α q + 2 * e = -1)
    (hne : ∀ i a b n, i ≠ 0 → F.IsPiece (fun t => (γ t : M)) i a b → b ≤ a + 1 →
      HasWinding (W i) (fun t => (γ t : M)) a b n → n ≠ 0)
    (horbit : ∀ (N : ℕ) (ν : ℕ → ℝ) (w : ℕ → ℤ), StrictMono ν → ν (2 * N) = ν 0 + 1 →
      (∀ p, (if Even p then q else r) ≠ 0 ∧
        F.IsPiece (fun t => (γ t : M)) (if Even p then q else r) (ν p) (ν (p + 1)) ∧
        HasWinding (W (if Even p then q else r)) (fun t => (γ t : M)) (ν p) (ν (p + 1)) (w p)) →
      ∃ φ : MulAut (FreeGroup (Fin 2)),
        (∃ n : ℤ, IsConj ((List.range (2 * N)).map fun p =>
            of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod
          (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹))) ∨
        ∃ A B : ℤ, IsConj ((List.range (2 * N)).map fun p =>
            of (if (if Even p then q else r) = q then 0 else 1 : Fin 2) ^ w p).prod
          (φ (of 0 ^ A * of 1 ^ B)))
    {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {k P α₀ : ℤ} {s : ℤ → ℝ}
    (hw : F.IsStraightWave γ a a₁ b₁ b c k P α₀ s) (hthin : IsThinIn α β q c a b)
    (he : ¬IsLevelThrough e q c a b) (he' : ¬IsLevelThrough (e + 1) q c a b)
    (hbig : ¬IsThinIn α β r c a b) {t₁ t₂ : ℝ} {n : ℤ}
    (hpiece : F.IsPiece (fun t => (γ t : M)) q t₁ t₂)
    (hn : HasWinding (W q) (fun t => (γ t : M)) t₁ t₂ n) : n = 1 ∨ n = -1 := by
  by_contra hno
  have hshort : t₂ ≤ t₁ + 1 := le_of_not_gt fun h => hpiece.notMem (t₁ + 1) ⟨lt_add_one t₁, h⟩ (by
    simpa only [hT.isCrossingCircle.periodic t₁] using hpiece.start_mem)
  have htwo : 2 ≤ n.natAbs := by have := hne q _ _ _ hq hpiece hshort hn; omega
  -- the pieces in turn from this one, with the others among them
  obtain ⟨N, ν, hN, hν, hν0, hν2, hcut, hlen⟩ := hT.exists_cut hfin hq hr hqr hpiece
  have hpart : ∀ p : ℕ, (if Even p then q else r) ≠ 0 := fun p => by split_ifs <;> assumption
  choose w hwin using fun p : ℕ => exists_hasWinding (W := W (if Even p then q else r))
    (hcut p).lt.le ((hW _ (hpart p)).1.comp (hcut p).continuousOn fun x hx =>
      ((hcut p).mapsTo hx).1)
    ((hW _ (hpart p)).2.1 _
      ⟨((hcut p).mapsTo (left_mem_Icc.2 (hcut p).lt.le)).1, (hcut p).start_mem⟩)
    ((hW _ (hpart p)).2.1 _
      ⟨((hcut p).mapsTo (right_mem_Icc.2 (hcut p).lt.le)).1, (hcut p).end_mem⟩)
  have hper : Periodic (fun t => (γ t : M)) 1 := fun t => by
    simp only [hT.isCrossingCircle.periodic t]
  have hfind : ∀ {i : Fin 3} {u v : ℝ} {j : ℤ}, i ≠ 0 → F.IsPiece (fun t => (γ t : M)) i u v →
      HasWinding (W i) (fun t => (γ t : M)) u v j →
      ∃ l < N, i = q ∧ w (2 * l) = j ∨ i = r ∧ w (2 * l + 1) = j := by
    intro i u v j hi hp hj
    set m : ℤ := ⌊u - t₁⌋ with hm
    obtain ⟨hp', hj'⟩ := hp.add_int hper hj (-m)
    set u' := u + ((-m : ℤ) : ℝ) with hu'
    have h0 : ν 0 ≤ u' := by
      have := Int.floor_le (u - t₁)
      rw [hu', hν0]
      push_cast
      linarith
    have h1 : u' < ν (2 * N) := by
      have := Int.lt_floor_add_one (u - t₁)
      rw [hu', hν2]
      push_cast
      linarith
    obtain ⟨p, hpN, hpu, hup⟩ : ∃ p < 2 * N, ν p ≤ u' ∧ u' < ν (p + 1) := by
      have key : ∀ K, u' < ν K → ∃ p < K, ν p ≤ u' ∧ u' < ν (p + 1) := by
        intro K
        induction K with
        | zero => exact fun h => absurd h0 h.not_ge
        | succ K ih =>
          intro h
          by_cases hK : u' < ν K
          · obtain ⟨p, hp, h'⟩ := ih hK
            exact ⟨p, hp.trans K.lt_succ_self, h'⟩
          · exact ⟨K, K.lt_succ_self, not_lt.1 hK, h⟩
      exact key _ h1
    have hpu' : ν p = u' := hpu.eq_or_lt.resolve_right fun h =>
      (hcut p).notMem u' ⟨h, hup⟩ hp'.start_mem
    rw [← hpu'] at hp' hj'
    have hend := hp'.right_eq (hcut p)
    rw [hend] at hp' hj'
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 (hcut p).lt
    obtain rfl : i = if Even p then q else r := F.eq_of_mem_part hi (hpart p)
      (hp'.mapsTo (Ioo_subset_Icc_self hx)).1 ((hcut p).mapsTo (Ioo_subset_Icc_self hx)).1
      ((hcut p).notMem x hx)
    have hwp : w p = j := (hwin p).unique (hcut p).lt.le hj'
    rcases Nat.even_or_odd' p with ⟨l, rfl | rfl⟩
    · exact ⟨l, by omega, .inl ⟨by simp, hwp⟩⟩
    · exact ⟨l, by omega, .inr ⟨by simp, hwp⟩⟩
  have hfindq : ∀ {u v : ℝ} {j : ℤ}, F.IsPiece (fun t => (γ t : M)) q u v →
      HasWinding (W q) (fun t => (γ t : M)) u v j → ∃ l ∈ List.range N, w (2 * l) = j := by
    intro u v j hp hj
    obtain ⟨l, hl, ⟨-, h⟩ | ⟨h, -⟩⟩ := hfind hq hp hj
    exacts [⟨l, List.mem_range.2 hl, h⟩, absurd h hqr]
  -- the wave winds both ways in `q`
  have hsign : ∀ d, (d = e ∨ d = e + 1) → ¬IsLevelThrough d q c a b → ∃ u v j,
      F.IsPiece (fun t => (γ t : M)) q u v ∧ HasWinding (W q) (fun t => (γ t : M)) u v j ∧
        (d = e ∧ j = 1 ∨ d = e + 1 ∧ j = -1) := by
    intro d hd hlev
    simp only [IsLevelThrough, not_forall] at hlev
    obtain ⟨k', u, v, hk', hau, huv, hvb, hu, hv, hin, hne'⟩ := hlev
    obtain ⟨x₁, hx₁, e₁⟩ : ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ (c u).re = (k' + x) / 2 := by
      rcases hu with g | g
      exacts [⟨0, .inl rfl, by simpa using g⟩, ⟨1, .inr rfl, by simpa using g⟩]
    obtain ⟨x₂, hx₂, e₂⟩ : ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ (c v).re = (k' + x) / 2 := by
      rcases hv with g | g
      exacts [⟨0, .inl rfl, by simpa using g⟩, ⟨1, .inr rfl, by simpa using g⟩]
    obtain ⟨hp, hj⟩ := hw.isReturn.isPiece_passage (hW q hq) hk' hau huv hvb hin hx₁ hx₂ e₁ e₂
    have hthin' := hthin k' hk' u v hau huv hvb hin x₁ x₂ hx₁ hx₂ e₁ e₂
    have hj0 := hne q _ _ _ hq hp (by linarith [hw.length_le]) hj
    rw [hβq] at hthin' hj hj0
    obtain ⟨rfl, rfl⟩ := hw.sides hau huv hvb hx₁ hx₂ e₁ e₂
    refine ⟨u, v, _, hp, hj, ?_⟩
    rw [sideLevel_of_re e₁, sideLevel_of_re e₂] at hne'
    have hlev' : ⌊(c u).im⌋ - d * 0 ≠ ⌊(c v).im⌋ - d * 1 := fun g => hne' (by rw [g])
    rw [abs_le] at hthin'
    omega
  obtain ⟨u, v, j, hp, hj, hje⟩ := hsign e (.inl rfl) he
  obtain ⟨lp, hlp, hwp⟩ := hfindq hp hj
  obtain ⟨u', v', j', hp', hj', hje'⟩ := hsign (e + 1) (.inr rfl) he'
  obtain ⟨ln, hln, hwn⟩ := hfindq hp' hj'
  obtain ⟨l₀, hl₀, hw₀⟩ := hfindq hpiece hn
  -- the gaps are units, so the wave is thin in `r`
  obtain ⟨φ, hφ⟩ := horbit N ν w hν (by rw [hν0, hν2]) fun p => ⟨hpart p, hcut p, hwin p⟩
  simp only [prod_range_two_mul hqr] at hφ
  have hgaps := natAbs_eq_one_of_doubled φ (fun i => w (2 * i)) (fun i => w (2 * i + 1))
    (fun i _ => hne _ _ _ _ (hpart _) (hcut _) (hlen _) (hwin _))
    (fun i _ => hne _ _ _ _ (hpart _) (hcut _) (hlen _) (hwin _))
    ⟨l₀, hl₀, hw₀ ▸ htwo⟩ ⟨lp, hlp, by omega⟩ ⟨ln, hln, by omega⟩ hφ
  refine hbig (hw.isReturn.isThinIn (hW r hr) fun u v _ _ hp j hj => ?_)
  obtain ⟨l, hl, ⟨h, -⟩ | ⟨-, h⟩⟩ := hfind hr hp hj
  · exact absurd h hqr.symm
  · have := hgaps l (List.mem_range.2 hl)
    rw [h] at this
    rw [abs_le]
    omega

/-- **No stretch back where the pieces wind once.** In a part of multiplicity two a stretch back to
its side has an even winding. -/
theorem IsReturn.re_ne_of_winding_sign {e : ℝ → M} {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsReturn e a b c) {q : Fin 3} {W : M → Circle} (hW : F.IsPartTurn q W)
    (hβq : β q = 2)
    (hone : ∀ u v n, F.IsPiece e q u v → HasWinding W e u v n → n = 1 ∨ n = -1)
    {j : ℤ} (hj : stripPart j = q) {u v : ℝ} (hu : a < u) (huv : u < v) (hv : v < b)
    (hin : ∀ t ∈ Ioo u v, (c t).re ∈ Ioo ((j : ℝ) / 2) ((j + 1) / 2))
    (hue : c u ∈ stripSides j) : (c v).re ≠ (c u).re := by
  intro heq
  obtain ⟨x, hx, ex⟩ : ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ (c u).re = (j + x) / 2 := by
    rcases hue with g | g
    exacts [⟨0, .inl rfl, by simpa using g⟩, ⟨1, .inr rfl, by simpa using g⟩]
  obtain ⟨hp, hw⟩ := h.isPiece_passage hW hj hu huv hv hin hx hx ex (heq.trans ex)
  have := hone _ _ _ hp hw
  rw [hβq] at this
  simp only [sub_self, mul_zero, zero_add] at this
  omega

end Manifold3.SeifertIsotopy.LevelFrame
