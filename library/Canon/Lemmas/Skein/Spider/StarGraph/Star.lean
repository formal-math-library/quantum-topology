/-
The stars of a plane graph without joints.
-/
import Canon.Lemmas.Jordan.LineShift
import Canon.Lemmas.Jordan.StarHalfPlane
import Canon.Lemmas.Jordan.TentGraph
import Canon.Lemmas.Skein.Spider.StarGraph.Hair
import Canon.Lemmas.Skein.Spider.StarGraph.Step

/-!
# The stars of a plane graph without joints

A plane graph in the lower half plane whose legs all end on the real axis consists of stars and
isolated vertices. An isolated vertex, or else an innermost star, becomes the top layer.

## Main results

* `Skein.IsStarGraph.isDrawn_of_isolated`
* `Skein.IsStarGraph.isDrawn_of_star`
-/

open Set Complex Jordan

universe u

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

namespace Skein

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

namespace IsStarGraph

variable {Λ : Type u} {s s₁ s₂ : List Unit} {V : Set ℂ} {a : Λ → Set ℂ} {c f : Λ → ℂ} {K : Λ → ℕ}

/-- The places of the legs of a graph without joints. -/
theorem exists_place {N : ℕ} (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) N V a c f)
    (hf : ∀ n, (f n).im = 0) :
    ∃ K : Λ → ℕ, (∀ n, f n = ⟨K n, 0⟩) ∧ (∀ n, K n < N) ∧
      (∀ m n, K m = K n → m = n) ∧ ∀ k < N, ∃ n, K n = k := by
  have key : ∀ n, ∃ k < N, f n = (k : ℕ) ∧ ∀ m, f m = f n → m = n := fun n =>
    (h.foot n).resolve_left fun h1 => (show (f n).im < 0 from h1.1).ne (hf n)
  choose K hs hK hK' using key
  refine ⟨K, fun n => (hK n).trans (Complex.ext (by simp) (by simp)), hs, fun m n hmn => hK' n m ?_,
    fun k hk => ?_⟩
  · rw [hK, hK, hmn]
  · obtain ⟨n, hn⟩ := h.place k hk
    exact ⟨n, by exact_mod_cast (hK n).symm.trans hn⟩

open PlanarWebSignature

/-- The legs with another centre run below an innermost straight star. -/
theorem below_of_straight {N : ℕ} (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) N V a c f)
    (hK : ∀ n, f n = ⟨K n, 0⟩) (hinj : ∀ m n, K m = K n → m = n) {i j : Λ} (hji : c j = c i)
    {m r : ℝ} (hr : 0 < r) (hi : K i = m - r) (hj : K j = m + r)
    (hstar : ∀ n, c n = c i → a n = segment ℝ (⟨m, -1⟩ : ℂ) ⟨K n, 0⟩)
    (hout : ∀ n, c n ≠ c i → ∃ l, c l = c n ∧ (K l ≤ K i ∨ K j ≤ K l)) {n : Λ} (hn : c n ≠ c i)
    {z : ℂ} (hz : z ∈ a n) : (z.im + 1) * r < |z.re - m| := by
  set F : ℂ → ℝ := fun z => (z.im + 1) * r - |z.re - m| with hF
  have hFc : Continuous F := by fun_prop
  have hne : ∀ n, c n ≠ c i → ∀ z ∈ a n, F z ≠ 0 := by
    intro n hn z hz h0
    have h1 := h.im_nonpos hz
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

/-- A plane graph without joints that has a straight star above its other parts is drawn when the
graphs without this star are drawn. -/
theorem isDrawn_of_straight [Finite Λ] {y : plainSignature.Piece} (hy : y.dom = [])
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) (s₁ ++ y.cod ++ s₂).length V a c f)
    (hf : ∀ n, (f n).im = 0) {m μ : ℝ} (hm : s₁.length - 1 < m)
    (hm' : m < s₁.length + y.cod.length)
    (hμ : ∀ k : ℕ, k < y.cod.length → μ * |s₁.length + k - m| ≤ 1)
    (hstar : ∀ n, c n = ⟨m, -1⟩ → ∃ k : ℕ, k < y.cod.length ∧
      a n = segment ℝ (⟨m, -1⟩ : ℂ) ⟨s₁.length + k, 0⟩)
    (hall : ∀ k : ℕ, k < y.cod.length → ∃ n, c n = ⟨m, -1⟩ ∧
      a n = segment ℝ (⟨m, -1⟩ : ℂ) ⟨s₁.length + k, 0⟩)
    (hv : (∃ v, y = .vertex v) ↔ (⟨m, -1⟩ : ℂ) ∈ V)
    (hbelow : ∀ n, c n ≠ ⟨m, -1⟩ → ∀ z ∈ a n, z.im < μ * |z.re - m| - 1)
    (hV : ∀ z ∈ V, z ≠ ⟨m, -1⟩ → z.im < μ * |z.re - m| - 1)
    {η : ℝ} (hη : 0 < η) (hup : ∀ n, c n ≠ ⟨m, -1⟩ → ∀ z ∈ a n, -η ≤ z.im → z.re = (f n).re)
    (ih : ∀ (Λ' : Type u) [Finite Λ'] (s' : List Unit) (V' : Set ℂ) (a' : Λ' → Set ℂ)
      (c' f' : Λ' → ℂ), IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s'.length V' a' c' f' →
      Nat.card Λ' + V'.ncard < Nat.card Λ + V.ncard → (∀ n, (f' n).im = 0) →
      IsDrawn (S := plainSignature) s' V' (V' ∪ ⋃ n, a' n)) :
    IsDrawn (S := plainSignature) (s₁ ++ y.cod ++ s₂) V (V ∪ ⋃ n, a n) := by
  set t₀ : ℂ := ⟨m, -1⟩ with ht₀
  have hE : IsEmpty (Fin y.dom.length) := by
    rw [hy]
    exact Fin.isEmpty
  have hk0 : (0 : ℝ) ≤ y.cod.length := Nat.cast_nonneg _
  -- the graph
  set R : Set ℂ := V \ {t₀} ∪ ⋃ n : {n // c n ≠ t₀}, a n
  have hR : IsCompact R := (h.finite.subset sdiff_subset).isCompact.union
    (isCompact_iUnion fun n => (h.isArc _).isCompact)
  obtain ⟨δ₀, hδ₀, hδR⟩ := hR.exists_forall_le' (f := fun z => μ * |z.re - m| - 1 - z.im)
    (by fun_prop) (a := 0) (by
      rintro z (hz | hz)
      · exact sub_pos.2 (hV z hz.1 hz.2)
      · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
        exact sub_pos.2 (hbelow n n.2 z hn))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hδ₀
  have hfin : (V ∪ range c).Finite := h.finite.union (finite_range c)
  have := hfin.to_subtype
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ z : ↥(V ∪ range c), (z : ℂ).im + ε < 0 :=
    Pi.exists_forall_pos_add_lt (by
      rintro ⟨z, hz | ⟨n, rfl⟩⟩
      exacts [h.subset hz, h.centre_mem n])
  set g : ℝ → ℝ := fun t => min (-min η ε) (μ * |t - m| - 1 - δ) with hg
  have hgR : ∀ z ∈ R, z ∈ V ∪ range c → z.im < g z.re := fun z hz hz' =>
    lt_min (by linarith [hε' ⟨z, hz'⟩, min_le_right η ε]) (by linarith [hδR z hz])
  obtain ⟨u, hu, hum, hsur, hul, hur⟩ := exists_strictMono_shift (α := s₁.length - 1)
    (β := s₁.length + y.cod.length) (δ := -y.cod.length) (by linarith) (by linarith)
  refine isDrawn_of_layer (x := (s₁, y, s₂)) (V' := V \ {t₀}) (g := g) (c₀ := t₀) (u := u)
    (q := Sum.elim (fun _ => 0) fun k => ⟨s₁.length + (k : ℕ), 0⟩)
    (b := Sum.elim (fun _ => ∅) fun k => segment ℝ t₀ ⟨s₁.length + (k : ℕ), 0⟩)
    (e := Subtype.val (p := fun n => c n ≠ t₀)) h (by fun_prop)
    (fun t => (min_le_left _ _).trans_lt (neg_lt_zero.2 (lt_min hη hε))) hu hum hsur hul
    (fun t ht => ?_) ⟨⟨hm, hm'⟩, (min_le_right _ _).trans_lt ?_, ?_⟩ (fun k => hE.elim k)
    (fun k => rfl) ?_ ?_ ?_ ?_ ?_ Subtype.val_injective (fun n => hgR _ ?_ (Or.inr ⟨n, rfl⟩)) ?_
    (fun k => hE.elim k) ?_ ?_ ?_ fun V'' a' c' f' h' hV' hf' => ih _ _ V'' a' c' f' h' ?_ ?_
  · rw [hur t ht, hy]
    simp
  · simp [ht₀, hδ]
  · simp [ht₀]
  · rintro (k | k)
    · exact hE.elim k
    · exact isArc_segment fun e => by simpa [ht₀] using congrArg Complex.im e
  · rintro (k | k) z hz hzq
    · exact hE.elim k
    obtain ⟨h1, h2, h3⟩ := mem_segment_tip.1 hz
    have h4 : 0 ≤ z.im + 1 := by linarith
    refine ⟨?_, (min_le_right _ _).trans_lt ?_, lt_of_le_of_ne h2 fun h8 => hzq ?_⟩
    · have hk : (k : ℝ) + 1 ≤ y.cod.length := by exact_mod_cast k.2
      have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      exact ⟨(convex_halfSpace_re_gt (s₁.length - 1 : ℝ)).segment_subset hm
          (show (s₁.length - 1 : ℝ) < s₁.length + (k : ℕ) by linarith) hz,
        (convex_halfSpace_re_lt (s₁.length + y.cod.length : ℝ)).segment_subset hm'
          (show (s₁.length + (k : ℕ) : ℝ) < s₁.length + y.cod.length by linarith) hz⟩
    · have h5 : μ * |z.re - m| ≤ z.im + 1 := by
        rw [h3, abs_mul, abs_of_nonneg h4, mul_left_comm]
        exact mul_le_of_le_one_right h4 (hμ k k.2)
      linarith
    · rw [h8, zero_add, one_mul] at h3
      exact Complex.ext (sub_left_inj.1 h3) h8
  · rintro (k | k) (l | l) hkl
    · exact hE.elim k
    · exact hE.elim k
    · exact hE.elim l
    · exact segment_tip_inter fun e => hkl (congrArg Sum.inr (Fin.ext (by
        exact_mod_cast add_left_cancel e)))
  · ext z
    simp only [hv, mem_union, mem_sdiff, mem_singleton_iff, mem_ofPred_eq]
    by_cases hz : z = t₀
    · simp [hz]
    · simp [hz]
  · exact fun z hz => hgR z (Or.inl hz) (Or.inl hz.1)
  · exact Or.inr (mem_iUnion.2 ⟨n, (h.isArc _).left_mem⟩)
  · refine fun n => Or.inr (Or.inl ⟨hf _, fun z hz hz' => ?_⟩)
    rcases min_le_iff.1 hz' with h1 | h1
    · exact hup _ n.2 z hz (by linarith [min_le_left η ε])
    · have := hδR z (Or.inr (mem_iUnion.2 ⟨n, hz⟩))
      linarith
  · rintro k
    obtain ⟨n, hn, hn'⟩ := hall k k.2
    exact ⟨n, by simpa using hn, hn'⟩
  · intro n hn
    obtain ⟨k, hk, hk'⟩ := hstar n (by simpa using hn)
    exact ⟨⟨k, hk⟩, hk'⟩
  · exact fun n k hk => ⟨⟨k, hk ▸ n.2⟩, rfl⟩
  · rw [hV']
    by_cases hV0 : t₀ ∈ V
    · exact add_lt_add_of_le_of_lt (Finite.card_subtype_le _)
        (ncard_sdiff_singleton_lt_of_mem hV0 h.finite)
    · obtain ⟨n, hn, -⟩ := hall 0 (by
        rcases y with c | c | v
        · exact Nat.succ_pos 1
        · simp [Piece.dom] at hy
        · exact absurd (hv.1 ⟨v, rfl⟩) hV0)
      exact add_lt_add_of_lt_of_le (Finite.card_subtype_lt (x := n) (by simpa using hn))
        (ncard_le_ncard sdiff_subset h.finite)
  · exact fun n => (h'.foot_im n).resolve_left fun h1 => (hf' n h1).1.ne (hf _)

/-- **An isolated vertex** of a plane graph without joints becomes the top layer. -/
theorem isDrawn_of_isolated [Finite Λ]
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s.length V a c f) (hf : ∀ n, (f n).im = 0)
    {v : ℂ} (hv : v ∈ V) (hvc : ∀ n, c n ≠ v)
    (ih : ∀ (Λ' : Type u) [Finite Λ'] (s' : List Unit) (V' : Set ℂ) (a' : Λ' → Set ℂ)
      (c' f' : Λ' → ℂ), IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s'.length V' a' c' f' →
      Nat.card Λ' + V'.ncard < Nat.card Λ + V.ncard → (∀ n, (f' n).im = 0) →
      IsDrawn (S := plainSignature) s' V' (V' ∪ ⋃ n, a' n)) :
    IsDrawn (S := plainSignature) s V (V ∪ ⋃ n, a n) := by
  obtain ⟨φ, hφ, -, η, hη, hVη, hup⟩ := h.exists_upright (B := ∅) isClosed_empty
  have h₁ := h.map hφ
  have hφf : ∀ n, (φ ∘ f) n = f n := fun n => hφ _ (hf n).ge
  obtain ⟨p, hp, L, hL, hL0, hLV, hLa⟩ := h₁.exists_hair_vertex (fun n => by rw [hφf, hf]) hη
    (by
      rintro z (⟨w, hw, rfl⟩ | ⟨n, rfl⟩)
      exacts [hVη w (Or.inl hw), hVη _ (Or.inr ⟨n, rfl⟩)])
    (fun n z hz h1 => hφf n ▸ (hup n (fun _ => notMem_empty _) z hz h1).1)
    (mem_image_of_mem φ hv) fun n e => hvc n (φ.injective e)
  obtain ⟨ψ, hψ, hψv, hψL, η', hη', hVη', hup'⟩ := h₁.exists_straight_hair rfl hL hL0
    fun n _ hn => hLa n _ hn (h₁.isArc n).right_mem
  have h₂ := h₁.map hψ
  dsimp only at hψv hψL
  have hseg : ∀ z, (ψ z).im ≤ 0 → (ψ z).re = p - 1 / 2 → -1 ≤ (ψ z).im → z ∈ L :=
    fun z h1 h2 h3 => by
      rw [← hψL, segment_symm, mem_segment_vertical rfl (by norm_num)]
      exact ⟨h2, h3, h1⟩
  -- the tent
  have hR : IsCompact (ψ '' (φ '' V) \ {ψ (φ v)} ∪ ⋃ n, ψ '' (φ '' a n)) :=
    (h₂.finite.subset sdiff_subset).isCompact.union
      (isCompact_iUnion fun n => (h₂.isArc n).isCompact)
  obtain ⟨μ, hμ⟩ := exists_tent hR (x₀ := p - 1 / 2) (D := 1) (by
    rintro z (⟨⟨w, hw, rfl⟩, hz⟩ | hz) h1
    · by_contra! h2
      have h3 := hseg w (h₂.subset (mem_image_of_mem ψ hw)).le h1 h2
      exact hz (congrArg ψ (hLV w h3 hw))
    · obtain ⟨n, w, hw, rfl⟩ := mem_iUnion.1 hz
      by_contra! h2
      exact hLa n w (hseg w (h₂.im_nonpos (mem_image_of_mem ψ hw)) h1 h2) hw)
  refine IsDrawn.of_image hφ (IsDrawn.of_image hψ ?_)
  rw [image_union, image_union, image_iUnion, image_iUnion]
  have hlen : (s.take p).length = p := List.length_take_of_le hp
  have e : s = s.take p ++ (Piece.vertex (S := plainSignature) 0).cod ++ s.drop p := by
    simp [Piece.cod]
  rw [e] at h₂ ⊢
  have hc : ∀ n, ψ (φ (c n)) ≠ ⟨p - 1 / 2, -1⟩ := fun n h1 =>
    hvc n (φ.injective (ψ.injective (h1.trans hψv.symm)))
  refine isDrawn_of_straight (m := p - 1 / 2) (μ := μ) rfl h₂ (fun n => ?_) ?_ ?_
    (fun k hk => absurd hk (Nat.not_lt_zero k)) (fun n hn => absurd hn (hc n))
    (fun k hk => absurd hk (Nat.not_lt_zero k)) ?_
    (fun n _ z hz => hμ μ le_rfl z (Or.inr (mem_iUnion.2 ⟨n, hz⟩)))
    (fun z hz h1 => hμ μ le_rfl z (Or.inl ⟨hz, fun h2 => h1 (h2.trans hψv)⟩)) hη'
    (fun n _ z hz h1 => ?_) ?_
  · rw [Function.comp_apply, hφf, hψ _ (hf n).ge, hf]
  · rw [hlen]
    linarith
  · rw [hlen]
    simp [Piece.cod]
  · exact iff_of_true ⟨0, rfl⟩ ⟨_, mem_image_of_mem φ hv, hψv⟩
  · rw [Function.comp_apply, hφf, hψ _ (hf n).ge, ← hφf]
    exact (hup' n z hz h1).1
  · rwa [ncard_image_of_injective _ ψ.injective, ncard_image_of_injective _ φ.injective]

/-- **The star step.** A plane graph whose legs all end on the real axis, without isolated vertices,
is drawn when the graphs with one star less are drawn. -/
theorem isDrawn_of_star [Finite Λ] [Nonempty Λ]
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s.length V a c f) (hf : ∀ n, (f n).im = 0)
    (hVc : V ⊆ range c)
    (ih : ∀ (Λ' : Type u) [Finite Λ'] (s' : List Unit) (V' : Set ℂ) (a' : Λ' → Set ℂ)
      (c' f' : Λ' → ℂ), IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s'.length V' a' c' f' →
      Nat.card Λ' + V'.ncard < Nat.card Λ + V.ncard → (∀ n, (f' n).im = 0) →
      IsDrawn (S := plainSignature) s' V' (V' ∪ ⋃ n, a' n)) :
    IsDrawn (S := plainSignature) s V (V ∪ ⋃ n, a n) := by
  obtain ⟨K, hK, hKs, hinj, hplace⟩ := h.exists_place hf
  obtain ⟨i, j, hji, hij, hout⟩ := exists_innermost c K
  have hle : (K i : ℝ) ≤ K j := by exact_mod_cast (hij i rfl).2
  set m : ℝ := (K i + K j) / 2 with hm
  have hfl : Function.Injective f := fun l n e => hinj l n (by
    rw [hK, hK, Complex.mk.injEq] at e
    exact_mod_cast e.1)
  have hmem : ∀ n, c n = c i → c i ∈ a n := fun n hn => hn ▸ (h.isArc n).left_mem
  have hseg : ∀ n, IsArc (segment ℝ (⟨m, -1⟩ : ℂ) ⟨K n, 0⟩) ⟨m, -1⟩ ⟨K n, 0⟩ := fun n =>
    isArc_segment fun e => by simpa using congrArg Complex.im e
  -- the star becomes straight, and the other legs upright
  obtain ⟨H, hH, hHc, hHa⟩ := exists_homeomorph_star_halfPlane (ι := {n // c n = c i}) (c := c i)
    (c' := ⟨m, -1⟩) (q := fun n => f n) (a := fun n => a n)
    (a' := fun n => segment ℝ ⟨m, -1⟩ ⟨K n, 0⟩) (fun n => hf n)
    (hfl.comp Subtype.val_injective) (h.centre_mem i)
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
  obtain ⟨φ, hφ, hφB, η, hη, hVη, hup⟩ := h1.exists_upright
    (B := ⋃ n : {n // c n = c i}, segment ℝ ⟨m, -1⟩ ⟨K n, 0⟩)
    (isClosed_iUnion_of_finite fun n => (hseg n).isClosed)
  have h2 := h1.map hφ
  have hφc : φ (H (c i)) = ⟨m, -1⟩ := by
    rw [hHc, hφB _ (mem_iUnion.2 ⟨⟨i, rfl⟩, left_mem_segment ℝ _ _⟩)]
  have hc2 : ∀ n, (φ ∘ H ∘ c) n = ⟨m, -1⟩ ↔ c n = c i := fun n => by
    rw [← hφc]
    simp
  have hc3 : ∀ n l, (φ ∘ H ∘ c) n = (φ ∘ H ∘ c) l ↔ c n = c l := fun n l => by simp
  have hK2 : ∀ n, (φ ∘ H ∘ f) n = ⟨K n, 0⟩ := fun n => by
    rw [← hK]
    simp [hH _ (hf n).ge, hφ _ (hf n).ge]
  have hstar : ∀ n, c n = c i → φ '' (H '' a n) = segment ℝ (⟨m, -1⟩ : ℂ) ⟨K n, 0⟩ := fun n hn => by
    have h3 := hHa ⟨n, hn⟩
    dsimp only at h3
    rw [h3, image_congr fun z hz => hφB z (mem_iUnion.2 ⟨⟨n, hn⟩, hz⟩), image_id']
  refine IsDrawn.of_image hH (IsDrawn.of_image hφ ?_)
  rw [image_union, image_union, image_iUnion, image_iUnion]
  -- the slope
  obtain ⟨μ, hμ0, hμ1, hbelow⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ μ * (K j - K i) ≤ 2 ∧
      ∀ n, c n ≠ c i → ∀ z ∈ φ '' (H '' a n), z.im < μ * |z.re - m| - 1 := by
    rcases hle.eq_or_lt with hij' | hij'
    · obtain ⟨μ, hμ⟩ := exists_tent (x₀ := m) (D := 1)
        (isCompact_iUnion fun n : {n // c n ≠ c i} => (h2.isArc n).isCompact) (by
          intro z hz h3
          obtain ⟨⟨n, hn⟩, hz⟩ := mem_iUnion.1 hz
          by_contra! h4
          have h5 : z ∈ φ '' (H '' a i) := by
            rw [hstar i rfl, mem_segment_tip, h3, hm, ← hij']
            exact ⟨h4, h2.im_nonpos hz, by ring⟩
          rcases h2.inter i n (fun e => hn (e ▸ rfl)) z h5 hz with e | e
          · exact hn ((hc3 n i).1 (e.2.symm.trans e.1))
          · have h6 := e.1.symm.trans e.2
            rw [hK2, hK2, Complex.mk.injEq] at h6
            exact hn (hinj i n (by exact_mod_cast h6.1) ▸ rfl))
      refine ⟨max μ 0, le_max_right _ _, by rw [hij', sub_self, mul_zero]; exact zero_le_two,
        fun n hn z hz => hμ _ (le_max_left _ _) z (mem_iUnion.2 ⟨⟨n, hn⟩, hz⟩)⟩
    · have hr : (0 : ℝ) < (K j - K i) / 2 := by linarith
      refine ⟨((K j - K i) / 2 : ℝ)⁻¹, (inv_pos.2 hr).le, ?_, fun n hn z hz => ?_⟩
      · rw [inv_mul_le_iff₀ hr]
        linarith
      · have h3 := h2.below_of_straight hK2 hinj ((hc3 j i).2 hji) hr (by rw [hm]; ring)
          (by rw [hm]; ring) (fun n hn => hstar n ((hc3 n i).1 hn))
          (by simpa only [hc3, ne_eq] using hout) (mt (hc3 n i).1 hn) hz
        have h4 := (lt_inv_mul_iff₀ hr).2 ((mul_comm _ _).trans_lt h3)
        linarith
  -- the feet of the star are neighbours
  have hall : ∀ k, K i ≤ k → k ≤ K j → ∃ n, c n = c i ∧ K n = k := by
    intro k hk hk'
    obtain ⟨n, rfl⟩ := hplace k (hk'.trans_lt (hKs j))
    refine ⟨n, by_contra fun hn => ?_, rfl⟩
    have h3 := hbelow n hn _ (h2.isArc n).right_mem
    have h4 : (K i : ℝ) ≤ K n := by exact_mod_cast hk
    have h5 : (K n : ℝ) ≤ K j := by exact_mod_cast hk'
    rw [hK2] at h3
    have h6 : |(K n : ℝ) - m| ≤ (K j - K i) / 2 :=
      abs_le.2 ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
    have h7 := mul_le_mul_of_nonneg_left h6 hμ0
    simp only at h3
    linarith
  obtain ⟨y, hy, hyl, hyV⟩ : ∃ y : plainSignature.Piece, y.dom = [] ∧
      K i + y.cod.length = K j + 1 ∧ ((∃ v, y = .vertex v) ↔ c i ∈ V) := by
    have hle' := (hij i rfl).2
    by_cases hV : c i ∈ V
    · exact ⟨.vertex (K j + 1 - K i), rfl, by simp [Piece.cod]; lia, iff_of_true ⟨_, rfl⟩ hV⟩
    · obtain ⟨l, hl, hli, hil⟩ := (h.centre i).resolve_left hV
      refine ⟨.cup (), rfl, ?_, iff_of_false (by simp) hV⟩
      have h3 : K l ≠ K i := fun e => hl (hinj _ _ e)
      have h4 := hij l hli
      obtain ⟨n, hn, hn'⟩ := hall (K i + 1) (by lia) (by lia)
      have h5 : K j = K l := by
        rcases hil j hji with rfl | rfl
        · lia
        · rfl
      rcases hil n hn with rfl | rfl
      · lia
      · rw [h5, hn']
        rfl
  have hlen : (s.take (K i)).length = K i := List.length_take_of_le (hKs i).le
  have e : s = s.take (K i) ++ y.cod ++ s.drop (K j + 1) :=
    List.ext_getElem (by simp; have := hKs i; have := hKs j; lia) fun _ _ _ => rfl
  have hyl' : (K i : ℝ) + y.cod.length = K j + 1 := by exact_mod_cast hyl
  rw [e] at h2 ⊢
  refine isDrawn_of_straight (m := m) (μ := μ) hy h2 (fun n => by rw [hK2]) ?_ ?_ (fun k hk => ?_)
    (fun n hn => ?_) (fun k hk => ?_) ?_ (fun n hn => hbelow n (mt (hc2 n).2 hn)) ?_ hη
    (fun n hn z hz hz' => ?_) ?_
  · rw [hlen]
    linarith
  · rw [hlen]
    linarith
  · have h3 : (k : ℝ) + 1 ≤ y.cod.length := by exact_mod_cast hk
    have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hlen]
    have h6 : |(K i : ℝ) + k - m| ≤ (K j - K i) / 2 :=
      abs_le.2 ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
    linarith [mul_le_mul_of_nonneg_left h6 hμ0]
  · rw [hc2] at hn
    have h3 := hij n hn
    refine ⟨K n - K i, by lia, ?_⟩
    rw [hstar n hn, hlen, Nat.cast_sub h3.1, add_sub_cancel]
  · obtain ⟨n, hn, hn'⟩ := hall (K i + k) (by lia) (by lia)
    refine ⟨n, (hc2 n).2 hn, ?_⟩
    rw [hstar n hn, hlen, hn']
    push_cast
    rfl
  · rw [hyV, ← hφc, φ.injective.mem_set_image, H.injective.mem_set_image]
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ h3
    obtain ⟨n, rfl⟩ := hVc hw
    exact hbelow n (mt (hc2 n).2 h3) _ (h2.isArc n).left_mem
  · have hHf : (H ∘ f) n = ⟨K n, 0⟩ := (hH _ (hf n).ge).trans (hK n)
    have h3 := (hup n (fun _ h4 => ?_) z hz hz').1
    · rwa [hHf, ← hK2] at h3
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (hHf ▸ h4)
      have h5 := (mem_segment_tip.1 hl).2.2
      rw [zero_add, one_mul, sub_left_inj, Nat.cast_inj] at h5
      exact hn ((hc2 n).2 (hinj n l h5 ▸ l.2))
  · rwa [ncard_image_of_injective _ φ.injective, ncard_image_of_injective _ H.injective]

end IsStarGraph

end Skein
