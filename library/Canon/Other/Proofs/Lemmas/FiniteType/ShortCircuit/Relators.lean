import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Inverse
import Canon.Other.Proofs.Lemmas.GroupTheory.AlternatingValue

/-!
# Relators

Let values be given to pure braids on every odd number of strands, unchanged by braids absorbed at
the maxima or at the minima and by changes in `γₙ₊₁`, and additive under splicing. Then the
alternating values at lists of pure braids whose depths add up to more than `n` vanish.

## Main results

* `Canon.SlicedTangle.IsClosureValue.altValue_eq_zero`
-/

namespace Canon.SlicedTangle

open BraidGroup (ofWord pureBraidGroup pureGamma shift shift_mem_pureBraidGroup shift_mem_pureGamma)
open scoped commutatorElement

variable {A : Type*} [AddCommGroup A] {n k : ℕ}

/-- Values of pure braids that behave as the class of the short-circuit closure modulo
`γₙ₊₁`. -/
structure IsClosureValue (n : ℕ) (f : ∀ k : ℕ, BraidGroup (2 * k + 1) → A) : Prop where
  /-- Braids absorbed by the maxima are not seen. -/
  top : ∀ {k : ℕ} {t : BraidWord (2 * k + 1)} {y : BraidGroup (2 * k + 1)}, TopFree k t →
    ofWord t ∈ pureBraidGroup (2 * k + 1) → y ∈ pureBraidGroup _ → f k (ofWord t * y) = f k y
  /-- Braids absorbed by the minima are not seen. -/
  bottom : ∀ {k : ℕ} {y : BraidGroup (2 * k + 1)} {b : BraidWord (2 * k + 1)}, BottomFree k b →
    ofWord b ∈ pureBraidGroup (2 * k + 1) → y ∈ pureBraidGroup _ → f k (y * ofWord b) = f k y
  /-- Braids of `γₙ₊₁` are not seen. -/
  deep : ∀ {k : ℕ}, ∀ c ∈ pureGamma (n + 1) (2 * k + 1), ∀ y ∈ pureBraidGroup (2 * k + 1),
    f k (c * y) = f k y
  /-- The values add under splicing. -/
  splice : ∀ {k l : ℕ} {w : BraidGroup (2 * k + 1)} {v : BraidGroup (2 * l + 1)},
    w ∈ pureBraidGroup _ → v ∈ pureBraidGroup _ →
      f (l + k) (shift 0 (by omega) v * shift (2 * l) (by omega) w) = f k w + f l v

theorem mem_pureGamma_one {N : ℕ} {β : BraidGroup N} (h : β ∈ pureBraidGroup N) :
    β ∈ pureGamma 1 N :=
  ⟨⟨β, h⟩, by simp, rfl⟩

/-- Braids on strands far apart commute. -/
theorem commute_shift_shift {m m' N i : ℕ} (hm : 0 + m ≤ N) (hm' : i + m' ≤ N) (h : m ≤ i)
    (a : BraidGroup m) (b : BraidGroup m') : Commute (shift 0 hm a) (shift i hm' b) := by
  suffices hg : ∀ (j : Fin (m - 1)) (b : BraidGroup m'),
      Commute (BraidGroup.σ (⟨0 + j, by omega⟩ : Fin (N - 1))) (shift i hm' b) by
    induction a using BraidGroup.induction_on with
    | one => simp
    | σ_mul j a ih => simpa using (hg j b).mul_left ih
    | inv_σ_mul j a ih => simpa using (hg j b).inv_left.mul_left ih
  intro j b
  induction b using BraidGroup.induction_on with
  | one => simp
  | σ_mul l b ih => simpa using (BraidGroup.commute_σ (Or.inl (by simp; omega))).mul_right ih
  | inv_σ_mul l b ih =>
    simpa using (BraidGroup.commute_σ (Or.inl (by simp; omega))).inv_right.mul_right ih

variable {f : ∀ k : ℕ, BraidGroup (2 * k + 1) → A}

/-- A braid on the first strands of a larger line and the same braid moved to the last strands
have one value. -/
theorem IsClosureValue.shift_eq (hf : IsClosureValue n f) (l : ℕ) {x : BraidGroup (2 * k + 1)}
    (hx : x ∈ pureBraidGroup _) :
    f (l + k) (shift (2 * l) (by omega) x) = f (l + k) (shift 0 (by omega) x) := by
  obtain ⟨t, b, ht, hb, gt, gb, e⟩ := exists_isGammaTwist_shift l (mem_pureGamma_one hx)
  have hS := shift_mem_pureBraidGroup (k := 0) (N := 2 * (l + k) + 1) (by omega) hx
  rw [e, hf.bottom hb (pureGamma_le_pure _ _ gb) (mul_mem (pureGamma_le_pure _ _ gt) hS),
    hf.top ht (pureGamma_le_pure _ _ gt) hS]

/-- Straight strands change the values by a constant. -/
theorem IsClosureValue.shift_zero_eq (hf : IsClosureValue n f) (l : ℕ) {x : BraidGroup (2 * k + 1)}
    (hx : x ∈ pureBraidGroup _) :
    f (l + k) (shift 0 (by omega) x) = f k x + f l 1 := by
  rw [← hf.shift_eq l hx, ← hf.splice hx (one_mem _), map_one, one_mul]

/-- A moved braid under braids of the first strands adds a constant. -/
theorem IsClosureValue.shift_mul_eq (hf : IsClosureValue n f) {x y : BraidGroup (2 * k + 1)}
    (hx : x ∈ pureBraidGroup _) (hy : y ∈ pureBraidGroup _) :
    f (k + 1 + k) (shift (2 * (k + 1)) (by omega) x * shift 0 (by omega) y) =
      f (k + 1 + k) (shift 0 (by omega) y) + (f k x - f k 1) := by
  have hy' := shift_mem_pureBraidGroup (k := 0) (N := 2 * (k + 1) + 1) (by omega) hy
  have e₂ : shift 0 (by omega) (shift 0 (by omega) y : BraidGroup (2 * (k + 1) + 1)) =
      (shift 0 (by omega) y : BraidGroup (2 * (k + 1 + k) + 1)) :=
    DFunLike.congr_fun (show (shift 0 (by omega : 0 + (2 * (k + 1) + 1) ≤ 2 * (k + 1 + k) + 1)).comp
        (shift 0 (by omega : 0 + (2 * k + 1) ≤ 2 * (k + 1) + 1)) = shift 0 (by omega) from
      BraidGroup.hom_ext fun i => by simp) y
  have h₁ := hf.splice hx hy'
  have h₂ := hf.splice (one_mem (pureBraidGroup (2 * k + 1))) hy'
  rw [map_one, mul_one, e₂] at h₂
  rw [e₂] at h₁
  rw [← (commute_shift_shift _ _ (by omega) y x).eq, h₁, h₂]
  abel

/-- A braid conjugated is as deep as before. -/
theorem conj_mem_pureGamma {N j : ℕ} (g : BraidGroup N) {x : BraidGroup N}
    (hx : x ∈ pureGamma j N) : g * x * g⁻¹ ∈ pureGamma j N :=
  (pureGamma_normal j N).conj_mem _ hx g

/-- **Relators vanish.** The alternating values at pure braids whose depths add up to more than
`n` are zero. -/
theorem IsClosureValue.altValue_eq_zero (hf : IsClosureValue n f)
    (L : List (BraidGroup (2 * k + 1) × ℕ))
    (hL : ∀ p ∈ L, 1 ≤ p.2 ∧ p.1 ∈ pureGamma p.2 (2 * k + 1))
    (hsum : n + 1 ≤ (L.map Prod.snd).sum) {g y : BraidGroup (2 * k + 1)}
    (hg : g ∈ pureBraidGroup _) (hy : y ∈ pureBraidGroup _) :
    altValue (f k) g (L.map Prod.fst) y = 0 := by
  suffices H : ∀ s e : ℕ, ∀ (k : ℕ) (L : List (BraidGroup (2 * k + 1) × ℕ)), L.length = s →
      (∀ p ∈ L, 1 ≤ p.2 ∧ p.1 ∈ pureGamma p.2 (2 * k + 1)) → n + 1 ≤ (L.map Prod.snd).sum →
      s * n + 1 ≤ (L.map Prod.snd).sum + e → ∀ g y : BraidGroup (2 * k + 1),
        g ∈ pureBraidGroup _ → y ∈ pureBraidGroup _ → altValue (f k) g (L.map Prod.fst) y = 0 from
    H _ (L.length * n + 1) k L rfl hL hsum (by omega) g y hg hy
  clear hy hg hsum hL L
  intro s
  induction s using Nat.strong_induction_on with
  | h s ihs =>
  intro e
  induction e using Nat.strong_induction_on with
  | h e ihe =>
  intro k L hs hL hsum hfuel g y hg hy
  have pure_of : ∀ p ∈ L, p.1 ∈ pureBraidGroup (2 * k + 1) := fun p hp =>
    pureGamma_le_pure _ _ (hL p hp).2
  by_cases hdeep : ∃ p ∈ L, n + 1 ≤ p.2
  · obtain ⟨p, hp, hd⟩ := hdeep
    refine Canon.altValue_eq_zero_of_mem (N := pureGamma (n + 1) _) hy hf.deep
      (fun x hx => ?_) hg ⟨p.1, List.mem_map_of_mem hp, pureGamma_antitone hd (hL p hp).2⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact pure_of q hq
  push Not at hdeep
  obtain ⟨⟨x, d⟩, rest, rfl⟩ : ∃ p rest, L = p :: rest :=
    List.exists_cons_of_ne_nil fun h => by simp [h] at hsum
  obtain ⟨hd1, hxd⟩ := hL _ List.mem_cons_self
  have hxp := pureGamma_le_pure _ _ hxd
  have hdn := hdeep _ List.mem_cons_self
  have hrest : rest ≠ [] := by
    rintro rfl
    simp at hsum hdn
    omega
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum hfuel hs hdn
  -- move everything to the first strands of a larger line
  let K := k + 1 + k
  let S₀ : BraidGroup (2 * k + 1) →* BraidGroup (2 * K + 1) := shift 0 (by omega)
  let S : BraidGroup (2 * k + 1) →* BraidGroup (2 * K + 1) := shift (2 * (k + 1)) (by omega)
  have hS₀ : ∀ {a : BraidGroup (2 * k + 1)}, a ∈ pureBraidGroup _ → S₀ a ∈ pureBraidGroup _ :=
    fun ha => shift_mem_pureBraidGroup _ ha
  rw [← mul_one g, ← mul_one g, mul_one (g * 1), ← one_mul (g * 1), altValue_mul_conj, mul_one]
  set L' : List (BraidGroup (2 * K + 1) × ℕ) :=
    rest.map fun p => (S₀ (g * p.1 * g⁻¹), p.2) with hL'
  set X := S₀ (g * x * g⁻¹) with hX
  set Y := S₀ (g * y) with hY
  have hXp : X ∈ pureBraidGroup _ := hS₀ (mul_mem (mul_mem hg hxp) (inv_mem hg))
  have hYp : Y ∈ pureBraidGroup _ := hS₀ (mul_mem hg hy)
  have hgr : ∀ z ∈ (((x, d) :: rest).map Prod.fst).map (fun x => g * x * g⁻¹),
      z ∈ pureBraidGroup (2 * k + 1) := fun z hz => by
    obtain ⟨_, hz', rfl⟩ := List.mem_map.1 hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz'
    exact mul_mem (mul_mem hg (pure_of p hp)) (inv_mem hg)
  rw [← altValue_congr_add_const (f := fun h => f K (S₀ h)) (f' := f k) (by simp) hgr (one_mem _)
      (mul_mem hg hy) (f (k + 1) 1) (fun h hh => hf.shift_zero_eq (k + 1) hh),
    ← altValue_map S₀, map_one]
  have emap : ((((x, d) :: rest).map Prod.fst).map fun x => g * x * g⁻¹).map S₀ =
      X :: L'.map Prod.fst := by
    simp [hX, hL', Function.comp_def]
  rw [emap]
  -- the first entry moved to the last strands
  have hLg : ∀ p ∈ L', 1 ≤ p.2 ∧ p.1 ∈ pureGamma p.2 (2 * K + 1) := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨(hL q (List.mem_cons_of_mem _ hq)).1,
      shift_mem_pureGamma _ (conj_mem_pureGamma g (hL q (List.mem_cons_of_mem _ hq)).2)⟩
  have hLp : ∀ z ∈ L'.map Prod.fst, z ∈ pureBraidGroup (2 * K + 1) := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    exact pureGamma_le_pure _ _ (hLg p hp).2
  have hR : altValue (f K) 1 (S (g * x * g⁻¹) :: L'.map Prod.fst) Y = 0 := by
    have hx' : g * x * g⁻¹ ∈ pureBraidGroup (2 * k + 1) := mul_mem (mul_mem hg hxp) (inv_mem hg)
    have e' : L'.map Prod.fst = (rest.map fun p => g * p.1 * g⁻¹).map S₀ := by
      simp [hL', Function.comp_def]
    rw [altValue_cons, one_mul, ← mul_one (S (g * x * g⁻¹)), altValue_mul_left, e',
      ← map_one S₀, hY, altValue_map, altValue_map, sub_eq_zero]
    refine altValue_congr_add_const (by simpa using hrest) (fun z hz => ?_) (one_mem _)
      (mul_mem hg hy) (f k (g * x * g⁻¹) - f k 1) fun h hh => ?_
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact mul_mem (mul_mem hg (pure_of p (List.mem_cons_of_mem _ hp))) (inv_mem hg)
    · exact hf.shift_mul_eq hx' hh
  obtain ⟨t, b, ht, hb, gt, gb, etw⟩ :=
    exists_isGammaTwist_shift (k + 1) (conj_mem_pureGamma g hxd)
  have htp := pureGamma_le_pure _ _ gt
  have hbp := pureGamma_le_pure _ _ gb
  rw [show S (g * x * g⁻¹) = ofWord t * X * ofWord b from etw, altValue_cons, one_mul,
    mul_assoc, altValue_mul_left,
    altValue_congr hYp (f' := f K) hLp (mul_mem hXp hbp) (fun h hh => hf.top ht htp hh)] at hR
  rw [altValue_cons, one_mul]
  refine Eq.trans ?_ hR
  congr 1
  -- the twist travels to the end
  have hsumL : (L'.map Prod.snd).sum = (rest.map Prod.snd).sum := by
    simp [hL', Function.comp_def]
  have hlenL : L'.length = rest.length := by simp [hL']
  suffices H : ∀ post pre : List (BraidGroup (2 * K + 1) × ℕ), pre ++ post = L' →
      altValue (f K) X ((pre ++ (ofWord b, d) :: post).map Prod.fst) Y = 0 by
    have h := H L' [] rfl
    rw [List.nil_append, List.map_cons, altValue_cons, sub_eq_zero] at h
    exact h.symm
  intro post
  induction post with
  | nil =>
    intro pre hpre
    rw [List.append_nil] at hpre
    subst hpre
    have he : e - 1 < e := by
      have h₁ := List.sum_le_card_nsmul (rest.map Prod.snd) n fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        have := hdeep p (List.mem_cons_of_mem _ hp)
        omega
      simp only [List.length_map, smul_eq_mul] at h₁
      rw [← hs, add_mul, one_mul] at hfuel
      omega
    have hc : ⁅ofWord b, Y⁆ ∈ pureGamma (d + 1) (2 * K + 1) :=
      commutator_mem_pureGamma hd1 gb hYp
    rw [List.map_append, List.map_cons, List.map_nil, altValue_concat,
      show ofWord b * Y = ⁅ofWord b, Y⁆ * (Y * ofWord b) by
        simp only [commutatorElement_def]; group]
    have hz := ihe (e - 1) he K
      (L' ++ [(⁅ofWord b, Y⁆, d + 1)]) (by simp [hlenL]; omega)
      (fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact hLg p hp
        · rw [List.mem_singleton.1 hp]; exact ⟨by simp, hc⟩)
      (by simp [List.map_append, hsumL]; omega) (by simp [List.map_append, hsumL]; omega)
      X (Y * ofWord b) hXp (mul_mem hYp hbp)
    rw [List.map_append, List.map_cons, List.map_nil, altValue_concat, sub_eq_zero] at hz
    rw [hz, sub_eq_zero, altValue_mul_right,
      altValue_congr hYp (f' := f K) hLp hXp (fun h hh => hf.bottom hb hbp hh)]
  | cons p post ih =>
    intro pre hpre
    obtain ⟨q, e'⟩ := p
    have hmem : (q, e') ∈ L' := hpre ▸ by simp
    have hq := (hLg _ hmem).2
    have hmoved := ih (pre ++ [(q, e')]) (by simpa using hpre)
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append] at hmoved ⊢
    rw [altValue_swap, hmoved, zero_add]
    set h := q * ofWord b with hh
    have hhp : h ∈ pureBraidGroup (2 * K + 1) := mul_mem (pureGamma_le_pure _ _ hq) hbp
    have hsum' : (pre.map Prod.snd).sum + (e' + (post.map Prod.snd).sum) =
        (rest.map Prod.snd).sum := by
      rw [← hsumL, ← hpre]; simp
    have hlen' : pre.length + (post.length + 1) = rest.length := by
      rw [← hlenL, ← hpre]; simp
    have hz := ihs (pre.length + (post.length + 1)) (by omega)
      ((pre.length + (post.length + 1)) * n + 1) K
      (pre ++ (⁅ofWord b, q⁆, d + e') :: post.map fun p => (h * p.1 * h⁻¹, p.2))
      (by simp)
      (fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact hLg p (hpre ▸ List.mem_append_left _ hp)
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨by omega, commutator_mem_pureGamma_add hd1 (hLg _ hmem).1 gb hq⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
          have := hLg r (hpre ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hr))
          exact ⟨this.1, conj_mem_pureGamma h this.2⟩)
      (by
        have : (post.map fun x => x.2).sum = (post.map Prod.snd).sum := rfl
        simp [Function.comp_def]; omega) (by omega) X (h * Y) hXp (mul_mem hhp hYp)
    simpa [Function.comp_def] using hz

end Canon.SlicedTangle
