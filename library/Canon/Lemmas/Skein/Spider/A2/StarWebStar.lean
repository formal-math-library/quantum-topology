/-
The stars of a plane A2 web without joints.
-/
import Canon.Lemmas.Jordan.LineShift
import Canon.Lemmas.Jordan.StarHalfPlane
import Canon.Lemmas.Skein.Spider.A2.StarWebStep

/-!
# The stars of a plane A2 web without joints

A plane A2 web in the lower half plane whose legs all end on the real axis consists of stars with
two or three legs. An innermost star is a cup or a vertex, and becomes the top layer.

## Main results

* `Skein.A2.IsStarWeb.isDrawn_of_star`
-/

open Set Complex Jordan

/-- A list with a known middle part. -/
theorem List.take_append_append_drop {α : Type*} {s t : List α} {p : ℕ} (hp : p ≤ s.length)
    (h : ∀ k < t.length, s[p + k]? = t[k]?) :
    s.take p ++ t ++ s.drop (p + t.length) = s := by
  refine List.ext_getElem? fun i => ?_
  rw [List.append_assoc]
  rcases lt_or_ge i p with h1 | h1
  · rw [List.getElem?_append_left (by rwa [List.length_take_of_le hp]),
      List.getElem?_take_of_lt h1]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [List.getElem?_append_right (by rwa [List.length_take_of_le hp]),
      List.length_take_of_le hp, Nat.add_sub_cancel_left]
    rcases lt_or_ge k t.length with h2 | h2
    · rw [List.getElem?_append_left h2, h k h2]
    · rw [List.getElem?_append_right h2, List.getElem?_drop]
      congr 1
      lia

namespace Jordan

/-- The points of the segment from a point at height `-1` to the real axis. -/
theorem mem_segment_tip {m k : ℝ} {z : ℂ} :
    z ∈ segment ℝ (⟨m, -1⟩ : ℂ) ⟨k, 0⟩ ↔
      -1 ≤ z.im ∧ z.im ≤ 0 ∧ z.re - m = (z.im + 1) * (k - m) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨z.im + 1, ⟨by linarith, by linarith⟩, Complex.ext ?_ ?_⟩
    · simp
      linarith
    · simp

/-- Two straight legs from a point at height `-1` to different points of the real axis meet in
this point only. -/
theorem segment_tip_inter {m k l : ℝ} (h : k ≠ l) :
    segment ℝ (⟨m, -1⟩ : ℂ) ⟨k, 0⟩ ∩ segment ℝ (⟨m, -1⟩ : ℂ) ⟨l, 0⟩ = {⟨m, -1⟩} := by
  refine Subset.antisymm (fun z ⟨h1, h2⟩ => ?_) (singleton_subset_iff.2
    ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
  rw [mem_segment_tip] at h1 h2
  have h3 : (z.im + 1) * (k - l) = 0 := by linear_combination h2.2.2 - h1.2.2
  have h4 : z.im + 1 = 0 := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h)
  have h5 : z.re - m = 0 := by rw [h1.2.2, h4, zero_mul]
  exact Complex.ext (sub_eq_zero.1 h5) (eq_neg_of_add_eq_zero_left h4)

end Jordan

namespace Skein.A2

/-- Among finitely many finite families of places one is innermost. -/
theorem exists_innermost {Λ α : Type*} [Finite Λ] [Nonempty Λ] (c : Λ → α) (K : Λ → ℕ) :
    ∃ i j, c j = c i ∧ (∀ n, c n = c i → K i ≤ K n ∧ K n ≤ K j) ∧
      ∀ n, c n ≠ c i → ∃ m, c m = c n ∧ (K m ≤ K i ∨ K j ≤ K m) := by
  have key : ∀ l, ∃ x : Λ × Λ, c x.1 = c l ∧ c x.2 = c l ∧
      ∀ n, c n = c l → K x.1 ≤ K n ∧ K n ≤ K x.2 := fun l => by
    obtain ⟨i, hi, hi'⟩ := exists_min_image {n | c n = c l} K (toFinite _) ⟨l, rfl⟩
    obtain ⟨j, hj, hj'⟩ := exists_max_image {n | c n = c l} K (toFinite _) ⟨l, rfl⟩
    exact ⟨(i, j), hi, hj, fun n hn => ⟨hi' n hn, hj' n hn⟩⟩
  choose x hx1 hx2 hx using key
  obtain ⟨l, hl⟩ := Finite.exists_min fun l => K (x l).2 - K (x l).1
  refine ⟨(x l).1, (x l).2, (hx2 l).trans (hx1 l).symm, fun n hn => hx l n (hn.trans (hx1 l)),
    fun n _ => ?_⟩
  by_contra! h
  have h1 := h _ (hx1 n)
  have h2 := h _ (hx2 n)
  have h3 := (hx n _ (hx1 n)).2
  have h4 := hl n
  lia

namespace IsStarWeb

variable {Λ : Type*} {s : List ℤˣ} {a : Λ → Set ℂ} {c f : Λ → ℂ} {σ : Λ → ℤˣ}

/-- The places of the legs of a web without joints. -/
theorem exists_place (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ)
    (hf : ∀ n, (f n).im = 0) :
    ∃ K : Λ → ℕ, (∀ n, f n = ⟨K n, 0⟩) ∧ (∀ n, s[K n]? = some (σ n)) ∧
      (∀ m n, K m = K n → m = n) ∧ ∀ k < s.length, ∃ n, K n = k := by
  have key : ∀ n, ∃ k : ℕ, f n = k ∧ s[k]? = some (σ n) ∧ ∀ m, f m = f n → m = n := fun n =>
    (h.foot n).resolve_left fun h1 => (show (f n).im < 0 from h1.1).ne (hf n)
  choose K hK hs hK' using key
  refine ⟨K, fun n => (hK n).trans (Complex.ext (by simp) (by simp)), hs, fun m n hmn => hK' n m ?_,
    fun k hk => ?_⟩
  · rw [hK, hK, hmn]
  · obtain ⟨n, hn⟩ := h.place k hk
    exact ⟨n, by exact_mod_cast (hK n).symm.trans hn⟩

open PlanarWebSignature

variable {K : Λ → ℕ}

/-- A star with neighbouring feet is a cup or a vertex. -/
theorem exists_piece (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ)
    (hs : ∀ n, s[K n]? = some (σ n)) (hinj : ∀ m n, K m = K n → m = n) {i j : Λ}
    (hij : ∀ n, c n = c i → K i ≤ K n ∧ K n ≤ K j) (hji : c j = c i)
    (hall : ∀ k, K i ≤ k → k ≤ K j → ∃ n, c n = c i ∧ K n = k) :
    ∃ y : signature.Piece, y.dom = [] ∧ 2 ≤ y.cod.length ∧ K i + y.cod.length = K j + 1 ∧
      ∀ k < y.cod.length, s[K i + k]? = y.cod[k]? := by
  rcases h.centre i with ⟨l, hl, hli, hσ, hall'⟩ | ⟨l, n, hl, hn, hln, hli, hni, hσl, hσn, hall'⟩
  · have h1 : K l ≠ K i := fun e => hl (hinj _ _ e)
    have h2 := hij l hli
    have h3 : K j = K l := by
      rcases hall' j hji with rfl | rfl
      · lia
      · rfl
    obtain ⟨k, hk, hk'⟩ := hall (K i + 1) (by lia) (by lia)
    have h4 : K l = K i + 1 := by
      rcases hall' k hk with rfl | rfl <;> lia
    refine ⟨.cup (σ i), rfl, le_rfl, by simp [Piece.cod, h3, h4], fun k hk => ?_⟩
    rw [show (Piece.cod (S := signature) (.cup (σ i))).length = 2 from rfl] at hk
    interval_cases k
    · exact hs i
    · exact h4 ▸ (hs l).trans (by rw [hσ]; rfl)
  · have h1 : K l ≠ K i := fun e => hl (hinj _ _ e)
    have h2 : K n ≠ K i := fun e => hn (hinj _ _ e)
    have h3 : K l ≠ K n := fun e => hln (hinj _ _ e)
    have h4 := hij l hli
    have h5 := hij n hni
    have h6 : K j = K i + 2 := by
      obtain ⟨k, hk, hk'⟩ := hall (K i + 1) (by lia) (by lia)
      obtain ⟨k', hk2, hk2'⟩ := hall (K i + 2) (by lia) (by lia)
      rcases hall' j hji with rfl | rfl | rfl <;> rcases hall' k hk with rfl | rfl | rfl <;>
        rcases hall' k' hk2 with rfl | rfl | rfl <;> lia
    refine ⟨.vertex (σ i), rfl, by simp [Piece.cod], by simp [Piece.cod, h6], fun k hk => ?_⟩
    rw [show (Piece.cod (S := signature) (.vertex (σ i))).length = 3 from rfl] at hk
    obtain ⟨n', hn', hn2⟩ := hall (K i + k) (by lia) (by lia)
    have h7 : σ n' = σ i := by
      rcases hall' n' hn' with rfl | rfl | rfl
      exacts [rfl, hσl, hσn]
    rw [← hn2, hs, h7]
    interval_cases k <;> rfl

/-- The legs with another centre run below an innermost straight star. -/
theorem below_of_straight (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ)
    (hK : ∀ n, f n = ⟨K n, 0⟩) (hinj : ∀ m n, K m = K n → m = n) {i j : Λ} (hji : c j = c i)
    {m r : ℝ} (hr : 0 < r) (hi : K i = m - r) (hj : K j = m + r)
    (hstar : ∀ n, c n = c i → a n = segment ℝ (⟨m, -1⟩ : ℂ) ⟨K n, 0⟩)
    (hout : ∀ n, c n ≠ c i → ∃ l, c l = c n ∧ (K l ≤ K i ∨ K j ≤ K l)) {n : Λ} (hn : c n ≠ c i)
    {z : ℂ} (hz : z ∈ a n) : (z.im + 1) * r < |z.re - m| := by
  set F : ℂ → ℝ := fun z => (z.im + 1) * r - |z.re - m| with hF
  have hFc : Continuous F := by fun_prop
  have hne : ∀ n, c n ≠ c i → ∀ z ∈ a n, F z ≠ 0 := by
    intro n hn z hz h0
    have h1 : z.im ≤ 0 := by
      by_cases hzf : z = f n
      · rw [hzf, hK]
      · exact (show z.im < 0 from h.inner n z hz hzf).le
    have h2 : ∀ l, c l = c i → z ∉ a l := fun l hl hzl => by
      rcases h.inter l n (fun e => hn (e ▸ hl)) z hzl hz with e | e
      · exact hn (e.2.symm.trans (e.1.trans hl))
      · have h3 := e.1.symm.trans e.2
        rw [hK, hK, Complex.mk.injEq] at h3
        exact hn (hinj l n (by exact_mod_cast h3.1) ▸ hl)
    have h3 : (z.im + 1) * r = |z.re - m| := sub_eq_zero.1 h0
    have h4 : 0 ≤ z.im + 1 := nonneg_of_mul_nonneg_left (h3 ▸ abs_nonneg _) hr
    rcases le_total 0 (z.re - m) with h5 | h5
    · refine h2 j hji (hstar j hji ▸ mem_segment_tip.2 ⟨by linarith, h1, ?_⟩)
      rw [abs_of_nonneg h5] at h3
      rw [← h3, hj]
      ring
    · refine h2 i rfl (hstar i rfl ▸ mem_segment_tip.2 ⟨by linarith, h1, ?_⟩)
      rw [abs_of_nonpos h5] at h3
      rw [hi]
      linear_combination h3
  have hpos : ∀ n, c n ≠ c i → ∀ z ∈ a n, ∀ w ∈ a n, 0 < F z → 0 < F w := by
    intro n hn z hz w hw h1
    by_contra! h2
    obtain ⟨x, hx, hx0⟩ := (h.isArc n).isConnected.isPreconnected.intermediate_value hw hz
      hFc.continuousOn ⟨h2, h1.le⟩
    exact hne n hn x hx hx0
  by_contra! h1
  have h2 : 0 < F z := lt_of_le_of_ne (sub_nonneg.2 h1) (hne n hn z hz).symm
  have h3 := hpos n hn z hz _ (h.isArc n).left_mem h2
  obtain ⟨l, hl, hl'⟩ := hout n hn
  have h4 := hpos l (hl ▸ hn) _ (h.isArc l).left_mem _ (h.isArc l).right_mem (hl ▸ h3)
  rw [hF, hK] at h4
  have h5 := abs_lt.1 (show |(K l : ℝ) - m| < r by simpa using h4)
  rcases hl' with h6 | h6
  · have h7 : (K l : ℝ) ≤ K i := by exact_mod_cast h6
    linarith
  · have h7 : (K j : ℝ) ≤ K l := by exact_mod_cast h6
    linarith

/-- A plane web without joints that has a straight star with neighbouring feet above its other legs
is drawn when the webs without this star are drawn. -/
theorem isDrawn_of_straight [Finite Λ] {Λ' : Type*} {e : Λ' → Λ} (he : Function.Injective e)
    (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ) (hK : ∀ n, f n = ⟨K n, 0⟩)
    {i : Λ} (hei : ∀ n, n ∈ range e ↔ c n ≠ c i) {y : signature.Piece} (hy : y.dom = [])
    (hy0 : y.cod ≠ [])
    (hs : s.take (K i) ++ y.cod ++ s.drop (K i + y.cod.length) = s) (hi : K i ≤ s.length)
    {m r : ℝ} (hr : 0 < r) (hmi : K i = m - r) (hmj : K i + y.cod.length = m + r + 1)
    (hstar : ∀ n, c n = c i → a n = segment ℝ (⟨m, -1⟩ : ℂ) ⟨K n, 0⟩)
    (hij : ∀ n, c n = c i → ∃ k < y.cod.length, K n = K i + k)
    (hall : ∀ k < y.cod.length, ∃ n, c n = c i ∧ K n = K i + k)
    (hbelow : ∀ n, c n ≠ c i → ∀ z ∈ a n, (z.im + 1) * r < |z.re - m|)
    {η : ℝ} (hη : 0 < η) (hup : ∀ n, c n ≠ c i → ∀ z ∈ a n, -η ≤ z.im → z.re = K n)
    (ih : ∀ (s' : List ℤˣ) (a' : Λ' → Set ℂ) (c' f' : Λ' → ℂ),
      IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s' a' c' f' (σ ∘ e) →
      (∀ n, (f' n).im = 0) → IsDrawn (S := signature) s'
        {z | ∃ k l, k ≠ l ∧ c' k = z ∧ c' l = z ∧ (σ ∘ e) k = (σ ∘ e) l} (⋃ n, a' n)) :
    IsDrawn (S := signature) s {z | ∃ k l, k ≠ l ∧ c k = z ∧ c l = z ∧ σ k = σ l}
      (⋃ n, a n) := by
  have h0 : ∀ n, (f n).im = 0 := fun n => by rw [hK]
  have he' : ∀ n, c (e n) ≠ c i := fun n => (hei _).1 (mem_range_self n)
  -- the graph
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ n, c n ≠ c i → ∀ z ∈ a n, z.im < |z.re - m| / r - 1 - δ := by
    have key : ∀ n : {n // c n ≠ c i}, ∃ M < 0, ∀ z ∈ a n, z.im - (|z.re - m| / r - 1) ≤ M := by
      intro n
      obtain ⟨w, hw, hw'⟩ := (h.isArc n).isCompact.exists_isMaxOn ⟨_, (h.isArc n).left_mem⟩
        (f := fun z : ℂ => z.im - (|z.re - m| / r - 1)) (by fun_prop)
      refine ⟨_, ?_, fun z hz => hw' hz⟩
      have h1 := (lt_div_iff₀ hr).2 (hbelow n n.2 w hw)
      linarith
    choose M hM hM' using key
    obtain ⟨δ, hδ, h1⟩ := Pi.exists_forall_pos_add_lt hM
    exact ⟨δ, hδ, fun n hn z hz => by linarith [h1 ⟨n, hn⟩, hM' ⟨n, hn⟩ z hz]⟩
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ n, (c n).im + ε < 0 :=
    Pi.exists_forall_pos_add_lt fun n => h.inner n _ (h.isArc n).left_mem (h.isArc n).ne
  obtain ⟨u, hu, hm, hsur, hul, hur⟩ := exists_strictMono_shift (α := K i - 1)
    (β := K i + y.cod.length) (δ := -y.cod.length) (by linarith) (by linarith)
  have hlen : (s.take (K i)).length = K i := List.length_take_of_le hi
  have hE : IsEmpty (Fin y.dom.length) := by
    rw [hy]
    exact Fin.isEmpty
  have hpos : 0 < y.cod.length := List.length_pos_iff.2 hy0
  have key : IsDrawn (S := signature) (s.take (K i) ++ y.cod ++ s.drop (K i + y.cod.length))
      {z | ∃ k l, k ≠ l ∧ c k = z ∧ c l = z ∧ σ k = σ l} (⋃ n, a n) := by
    refine isDrawn_of_layer (x := (s.take (K i), y, s.drop (K i + y.cod.length)))
      (g := fun t => min (-min η ε) (|t - m| / r - 1 - δ)) (c₀ := ⟨m, -1⟩)
      (q := Sum.elim (fun _ => 0) fun k => ⟨K i + (k : ℕ), 0⟩)
      (b := Sum.elim (fun _ => ∅) fun k => segment ℝ ⟨m, -1⟩ ⟨K i + (k : ℕ), 0⟩)
      (e := e) (hs.symm ▸ h) ?_ ?_ ?_ ?_ hu hm hsur ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 2
      · first
          | exact h0
          | (show y.dom.length + y.cod.length ≠ 0; lia)
          | exact hy0
          | exact hy
          | assumption
          | exact fun n => (h0 n).le
          | exact fun n => h.inner n _ (h.isArc n).left_mem (h.isArc n).ne
          | (simp [hy, hy0]; done)
          | (simp [hy]; lia)
          | (cases y <;> first
              | exact absurd rfl hy0
              | exact absurd hy (List.cons_ne_nil _ _)
              | decide
              | (clear hE; (try dsimp only); clear * - hr; decide +revert)
              | (simp; done))
          | (dsimp only; cases y <;> first
              | exact (hy0 rfl).elim
              | exact (List.cons_ne_nil _ _ hy).elim
              | exact iff_of_true ⟨_, rfl⟩ (by decide : (2 : ℕ) < 3)
              | exact iff_of_false (fun ⟨_, h⟩ => nomatch h) (Nat.lt_irrefl 2)
              | (rename_i v; cases v <;> first
                  | exact (hy0 rfl).elim
                  | exact (List.cons_ne_nil _ _ hy).elim
                  | exact iff_of_true ⟨_, rfl⟩ (by decide : (2 : ℕ) < 3)
                  | exact iff_of_false (fun ⟨_, h⟩ => nomatch h) (Nat.lt_irrefl 2))
              | (rename_i v; rcases Int.units_eq_one_or v with rfl | rfl <;> first
                  | exact (hy0 rfl).elim
                  | exact (List.cons_ne_nil _ _ hy).elim
                  | exact iff_of_true ⟨_, rfl⟩ (by decide : (2 : ℕ) < 3)
                  | exact iff_of_false (fun ⟨_, h⟩ => nomatch h) (Nat.lt_irrefl 2)))
    · fun_prop
    · exact fun t => (min_le_left _ _).trans_lt (neg_lt_zero.2 (lt_min hη hε))
    · intro t ht
      exact hul t (by simpa [hlen] using ht)
    · intro t ht
      rw [hur t (by simpa [hlen] using ht)]
      simp [hy]
    · exact fun k => hE.elim k
    · intro k
      simp [hlen]
    · rintro (k | k)
      · exact hE.elim k
      · exact isArc_segment fun e => by simpa using congrArg Complex.im e
    · rintro (k | k) z hz hzq
      · exact hE.elim k
      · obtain ⟨h1, h2, h3⟩ := mem_segment_tip.1 hz
        have hk : (k : ℝ) + 1 ≤ y.cod.length := by exact_mod_cast k.2
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have h4 : |z.re - m| ≤ (z.im + 1) * r := by
          rw [h3, abs_mul, abs_of_nonneg (by linarith : 0 ≤ z.im + 1)]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
        have h5 : |z.re - m| ≤ r := h4.trans (mul_le_of_le_one_left hr.le (by linarith))
        obtain ⟨h6, h7⟩ := abs_le.1 h5
        refine ⟨⟨?_, ?_⟩, (min_le_right _ _).trans_lt ?_, lt_of_le_of_ne h2 fun h8 => hzq ?_⟩
        · rw [hlen]
          linarith
        · rw [hlen]
          linarith
        · have := (div_le_iff₀ hr).2 h4
          linarith
        · rw [h8, zero_add, one_mul] at h3
          exact Complex.ext (sub_left_inj.1 h3) h8
    · rintro (k | k) (l | l) hkl
      · exact hE.elim k
      · exact hE.elim k
      · exact hE.elim l
      · exact segment_tip_inter fun e => hkl (congrArg Sum.inr (Fin.ext (by
          exact_mod_cast add_left_cancel e)))
    · exact he
    · exact fun n => lt_min (by linarith [hε' (e n), min_le_right η ε])
        (hδ' _ (he' n) _ (h.isArc _).left_mem)
    · refine fun n => Or.inr (Or.inl ⟨h0 _, fun z hz hz' => ?_⟩)
      rcases min_le_iff.1 hz' with h1 | h1
      · rw [hK]
        exact hup _ (he' n) z hz (by linarith [min_le_left η ε])
      · exact absurd (hδ' _ (he' n) z hz) h1.not_gt
    · exact fun k => hE.elim k
    · rintro k
      obtain ⟨n, hn, hn'⟩ := hall k k.2
      exact ⟨n, by simpa [hei] using hn, by simp [hstar n hn, hn']⟩
    · intro n hn
      rw [hei, not_not] at hn
      obtain ⟨k, hk, hk'⟩ := hij n hn
      exact ⟨⟨k, hk⟩, by simp [hstar n hn, hk']⟩
    · exact fun n k hk => (hei k).2 (hk ▸ he' n)
    · exact fun a' c' f' h' hf' => ih _ a' c' f' h' fun n => (h'.foot_im n).resolve_left
        fun h1 => (hf' n h1).1.ne (h0 _)
  rwa [hs] at key

/-- **The star step.** A plane web without joints is drawn when the webs with one star less are
drawn. -/
theorem isDrawn_of_star [Finite Λ] [Nonempty Λ]
    (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ) (hf : ∀ n, (f n).im = 0)
    (ih : ∀ (l : Λ) (s' : List ℤˣ) (a' : {n // c n ≠ c l} → Set ℂ)
      (c' f' : {n // c n ≠ c l} → ℂ),
      IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s' a' c' f' (fun n => σ n) →
      (∀ n, (f' n).im = 0) → IsDrawn (S := signature) s'
        {z | ∃ k l, k ≠ l ∧ c' k = z ∧ c' l = z ∧ σ k = σ l} (⋃ n, a' n)) :
    IsDrawn (S := signature) s
      {z | ∃ k l, k ≠ l ∧ c k = z ∧ c l = z ∧ σ k = σ l} (⋃ n, a n) := by
  obtain ⟨K, hK, hs, hinj, hplace⟩ := h.exists_place hf
  obtain ⟨i, j, hji, hij, hout⟩ := exists_innermost c K
  have hlt : K i < K j := by
    obtain ⟨l, hl, hli⟩ : ∃ l, l ≠ i ∧ c l = c i := by
      rcases h.centre i with ⟨l, hl, hli, -⟩ | ⟨l, -, hl, -, -, hli, -⟩ <;> exact ⟨l, hl, hli⟩
    have h1 : K l ≠ K i := fun e => hl (hinj _ _ e)
    have h2 := hij l hli
    lia
  have hlt' : (K i : ℝ) < K j := by exact_mod_cast hlt
  set m : ℝ := (K i + K j) / 2 with hm
  have hfl : Function.Injective f := fun l n e => hinj l n (by
    rw [hK, hK, Complex.mk.injEq] at e
    exact_mod_cast e.1)
  have hmem : ∀ n, c n = c i → c i ∈ a n := fun n hn => hn ▸ (h.isArc n).left_mem
  have hseg : ∀ n, IsArc (segment ℝ (⟨m, -1⟩ : ℂ) ⟨K n, 0⟩) ⟨m, -1⟩ ⟨K n, 0⟩ := fun n =>
    isArc_segment fun e => by simpa using congrArg Complex.im e
  obtain ⟨H, hH, -, hHa⟩ := exists_homeomorph_star_halfPlane (ι := {n // c n = c i}) (c := c i)
    (c' := ⟨m, -1⟩) (q := fun n => f n) (a := fun n => a n)
    (a' := fun n => segment ℝ ⟨m, -1⟩ ⟨K n, 0⟩) (fun n => hf n)
    (hfl.comp Subtype.val_injective) (h.inner i _ (h.isArc i).left_mem (h.isArc i).ne)
    (fun n => by
      have := h.isArc n
      rwa [n.2] at this) (fun n => h.inner n)
    (fun n l hnl => Subset.antisymm (fun z hz => by
      rcases h.inter n l (fun e => hnl (Subtype.ext e)) z hz.1 hz.2 with e | e
      · exact e.1.trans n.2
      · exact absurd (Subtype.ext (hfl (e.1.symm.trans e.2))) hnl)
      (singleton_subset_iff.2 ⟨hmem n n.2, hmem l l.2⟩))
    (by simp) (fun n => hK n ▸ hseg n)
    (fun n z hz hzf => lt_of_le_of_ne (mem_segment_tip.1 hz).2.1 fun e => hzf (by
      have := (mem_segment_tip.1 hz).2.2
      rw [e, zero_add, one_mul] at this
      rw [hK]
      exact Complex.ext (sub_left_inj.1 this) e))
    (fun n l hnl => segment_tip_inter fun e => hnl (Subtype.ext (hinj _ _ (by exact_mod_cast e))))
  have h1 := h.map hH
  obtain ⟨φ, hφ, hφB, η, hη, hup⟩ := h1.exists_upright
    (B := ⋃ n : {n // c n = c i}, segment ℝ ⟨m, -1⟩ ⟨K n, 0⟩)
    (isClosed_iUnion_of_finite fun n => (hseg n).isClosed)
  have h2 := h1.map hφ
  have hc2 : ∀ n l, (φ ∘ H ∘ c) n = (φ ∘ H ∘ c) l ↔ c n = c l := fun n l => by simp
  have hK2 : ∀ n, (φ ∘ H ∘ f) n = ⟨K n, 0⟩ := fun n => by
    rw [← hK]
    simp [hH _ (hf n).ge, hφ _ (hf n).ge]
  have hstar : ∀ n, (φ ∘ H ∘ c) n = (φ ∘ H ∘ c) i →
      φ '' (H '' a n) = segment ℝ (⟨m, -1⟩ : ℂ) ⟨K n, 0⟩ := fun n hn => by
    have h3 := hHa ⟨n, (hc2 n i).1 hn⟩
    dsimp only at h3
    rw [h3, image_congr fun z hz => hφB z (mem_iUnion.2 ⟨⟨n, (hc2 n i).1 hn⟩, hz⟩), image_id']
  refine IsDrawn.of_image hH (IsDrawn.of_image hφ ?_)
  have hV : φ '' (H '' {z | ∃ k l, k ≠ l ∧ c k = z ∧ c l = z ∧ σ k = σ l}) =
      {z | ∃ k l, k ≠ l ∧ (φ ∘ H ∘ c) k = z ∧ (φ ∘ H ∘ c) l = z ∧ σ k = σ l} := by
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨k, l, hkl, rfl, hl, hσ⟩, rfl⟩, rfl⟩
      exact ⟨k, l, hkl, rfl, (hc2 l k).2 hl, hσ⟩
    · rintro ⟨k, l, hkl, rfl, hl, hσ⟩
      exact ⟨H (c k), ⟨c k, ⟨k, l, hkl, rfl, (hc2 l k).1 hl, hσ⟩, rfl⟩, rfl⟩
  rw [hV, image_iUnion, image_iUnion]
  have hbelow := fun n (hn : (φ ∘ H ∘ c) n ≠ (φ ∘ H ∘ c) i) z (hz : z ∈ φ '' (H '' a n)) =>
    h2.below_of_straight hK2 hinj ((hc2 j i).2 hji) (r := (K j - K i) / 2) (by linarith)
      (by rw [hm]; ring) (by rw [hm]; ring) hstar (by simpa only [hc2, ne_eq] using hout) hn hz
  have hlen := (List.getElem?_eq_some_iff.1 (hs j)).1
  have hall : ∀ k, K i ≤ k → k ≤ K j → ∃ n, c n = c i ∧ K n = k := by
    intro k hk hk'
    obtain ⟨n, rfl⟩ := hplace k (hk'.trans_lt hlen)
    refine ⟨n, by_contra fun hn => ?_, rfl⟩
    have h3 := hbelow n (mt (hc2 n i).1 hn) _ (h2.isArc n).right_mem
    have h4 : (K i : ℝ) ≤ K n := by exact_mod_cast hk
    have h5 : (K n : ℝ) ≤ K j := by exact_mod_cast hk'
    rw [hK2, zero_add, one_mul, lt_abs] at h3
    rcases h3 with h3 | h3 <;> linarith
  obtain ⟨y, hy, hy2, hyl, hys⟩ := h.exists_piece hs hinj hij hji hall
  have hyl' : (K i : ℝ) + y.cod.length = K j + 1 := by exact_mod_cast hyl
  refine isDrawn_of_straight (e := Subtype.val (p := fun n => c n ≠ c i)) Subtype.val_injective h2
    hK2 (i := i) (fun n => by simp) hy (List.length_pos_iff.1 (by lia))
    (List.take_append_append_drop (by lia) hys) (by lia) (m := m) (r := (K j - K i) / 2)
    (by linarith) (by linarith) (by linarith) hstar (fun n hn => ?_) (fun k hk => ?_) hbelow hη
    (fun n hn z hz hz' => ?_) (ih i)
  · have h3 := hij n ((hc2 n i).1 hn)
    exact ⟨K n - K i, by lia, by lia⟩
  · obtain ⟨n, hn, hn'⟩ := hall (K i + k) (by lia) (by lia)
    exact ⟨n, (hc2 n i).2 hn, hn'⟩
  · have hHf : (H ∘ f) n = ⟨K n, 0⟩ := (hH _ (hf n).ge).trans (hK n)
    have h3 := (hup n (fun _ h4 => ?_) z hz hz').1
    · rwa [hHf] at h3
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (hHf ▸ h4)
      have h5 := (mem_segment_tip.1 hl).2.2
      rw [zero_add, one_mul, sub_left_inj, Nat.cast_inj] at h5
      exact hn ((hc2 n i).2 (hinj n l h5 ▸ l.2))

end IsStarWeb

end Skein.A2
