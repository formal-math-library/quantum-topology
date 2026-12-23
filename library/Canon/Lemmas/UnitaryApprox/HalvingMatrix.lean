import Canon.Lemmas.UnitaryApprox.GreedyMatrix
import Canon.Lemmas.UnitaryApprox.Halving
import Canon.Lemmas.UnitaryApprox.OneMove

/-!
# The greedy scheme with halved levels for special unitary matrices

The abstract scheme of `Canon.Lemmas.UnitaryApprox.Halving`, the greedy descent
`UnitaryApprox.approx` over the halved levels `UnitaryApprox.famH`, is run in the group of
unitary matrices with the Frobenius distance, with the directions `UnitaryApprox.frame` and the
rational rotations `UnitaryApprox.rot`. The matrix of the word of the level `J` is within
`C / 2 ^ J` of the target, and the length of the word is at most
`ℓn + K' ℓ₀ ∑ i < J, (4 K) ^ Nat.size i`, a polynomial in `J`.

The main statement `exists_halving_scheme_of_base` assumes that every special unitary matrix is
approximated by matrices of words of determinant one.
-/

open Matrix

namespace UnitaryApprox

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- **The scheme with halved levels approximates special unitary matrices.** The hypotheses:
the letters have unitary matrices `M a`, the map `inv` inverts letters, the matrices of the
words of determinant one come arbitrarily close to every special unitary matrix (`hbase`), and
for the constants `a`, `s`, `r₀`, `ηm` one family of steps of size `u`, one for each direction
of the frame and exact up to `ηm u`, brings every special unitary matrix at a distance between
`a u` and `r₀` from the identity closer to the identity by `s u` (`hmove`). The conclusion is
about the words `UnitaryApprox.approx` over the halved levels `UnitaryApprox.famH`. Let the
numeric functions follow, up to `ε / 2 ^ j` at the level `j`, the Frobenius distances to the
rotations `rot c (t / 2 ^ j)` on the words of length at most `ℓ₀ (4 K) ^ Nat.size j` and to the
target `U` on the words of length at most `ℓn + K' ℓ₀ ∑ i < j, (4 K) ^ Nat.size i`. Then the
word of the level `J` is no longer than `ℓn + K' ℓ₀ ∑ i < J, (4 K) ^ Nat.size i`, and its matrix
is within `C / 2 ^ J` of `U`. -/
theorem exists_halving_scheme_of_move (M : α → Matrix ι ι ℂ)
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (inv : α → α) (hinv : ∀ a, M (inv a) = star (M a))
    (hbase : ∀ U ∈ specialUnitaryGroup ι ℂ, ∀ ε : ℝ, 0 < ε → ∃ w : List α,
      ((w.map M).prod).det = 1 ∧ ∑ i, ∑ j, Complex.normSq (((w.map M).prod - U) i j) < ε ^ 2)
    {a s r₀ ηm : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hr₀ : 0 < r₀) (hηm : 0 < ηm) (hηm1 : ηm ≤ 1)
    (hmove : ∀ Δ ∈ specialUnitaryGroup ι ℂ, ∀ u : ℝ, 0 < u → ∀ g : FrameIndex ι → Matrix ι ι ℂ,
      (∀ c, Real.sqrt (∑ i, ∑ k, Complex.normSq ((g c - 1 - (u : ℂ) • frame c) i k)) ≤ ηm * u) →
      a * u ≤ Real.sqrt (∑ i, ∑ k, Complex.normSq ((Δ - 1) i k)) →
      Real.sqrt (∑ i, ∑ k, Complex.normSq ((Δ - 1) i k)) ≤ r₀ →
      ∃ c, Real.sqrt (∑ i, ∑ k, Complex.normSq ((Δ - g c) i k)) ≤
        Real.sqrt (∑ i, ∑ k, Complex.normSq ((Δ - 1) i k)) - s * u)
    (idx : List (FrameIndex ι)) (hidx : ∀ c, c ∈ idx) :
    ∃ (t : ℚ) (K K' ℓ₀ ℓn : ℕ) (base : FrameIndex ι → List α) (net : List (List α)) (ε C : ℝ),
      0 < t ∧ 0 < ε ∧ 0 < C ∧ 0 < K ∧ (∀ c, (base c).length ≤ ℓ₀) ∧
      (∀ w ∈ net, w.length ≤ ℓn) ∧
      ∀ (β : Type) [LinearOrder β] (ndR : ℕ → FrameIndex ι → List α → β)
        (eR : ℕ → FrameIndex ι → List α → ℝ) (ndU : ℕ → List α → β) (eU : ℕ → List α → ℝ)
        (U : Matrix ι ι ℂ), U ∈ specialUnitaryGroup ι ℂ →
        (∀ j c v w, ndR j c v ≤ ndR j c w → eR j c v ≤ eR j c w) →
        (∀ j c (w : List α), w.length ≤ ℓ₀ * (4 * K) ^ Nat.size j →
          |eR j c w - Real.sqrt (∑ i, ∑ k, Complex.normSq
            ((rot c ((t : ℝ) * (1 / 2) ^ j) - (w.map M).prod) i k))| ≤ ε * (1 / 2) ^ j) →
        (∀ j v w, ndU j v ≤ ndU j w → eU j v ≤ eU j w) →
        (∀ j (w : List α),
          w.length ≤ ℓn + K' * (ℓ₀ * ∑ i ∈ Finset.range j, (4 * K) ^ Nat.size i) →
          |eU j w - Real.sqrt (∑ i, ∑ k, Complex.normSq ((U - (w.map M).prod) i k))| ≤
            ε * (1 / 2) ^ j) →
        ∀ J : ℕ,
          Real.sqrt (∑ i, ∑ k, Complex.normSq ((U - ((approx idx
            (famH (fun w => (w.map inv).reverse) idx FrameIndex.left FrameIndex.right base ndR K)
            net ndU K' J).map M).prod) i k)) ≤ C * (1 / 2) ^ J ∧
          (approx idx (famH (fun w => (w.map inv).reverse) idx FrameIndex.left FrameIndex.right
            base ndR K) net ndU K' J).length ≤
              ℓn + K' * (ℓ₀ * ∑ i ∈ Finset.range J, (4 * K) ^ Nat.size i) := by
  classical
  simp only [← frobenius_norm_eq_sqrt_sum_normSq] at hmove ⊢
  -- the group of unitary matrices, the values of the words, the subgroup of determinant one
  let Mu : α → Matrix.unitaryGroup ι ℂ := fun a => ⟨M a, hM a⟩
  let ρ : List α → Matrix.unitaryGroup ι ℂ := fun w => (w.map Mu).prod
  have hρval : ∀ w, (ρ w : Matrix ι ι ℂ) = (w.map M).prod := fun w => by
    change ((w.map Mu).prod : Matrix.unitaryGroup ι ℂ).1 = _
    rw [Submonoid.coe_list_prod, List.map_map]
    rfl
  have hρ : ∀ v w, ρ (v ++ w) = ρ v * ρ w := fun v w => by
    change ((v ++ w).map Mu).prod = _
    rw [List.map_append, List.prod_append]
  have hρ1 : ρ [] = 1 := rfl
  let H : Subgroup (Matrix.unitaryGroup ι ℂ) :=
    (Matrix.detMonoidHom.comp (Matrix.unitaryGroup ι ℂ).subtype).ker
  have hH : ∀ g : Matrix.unitaryGroup ι ℂ, g ∈ H ↔ g.1 ∈ specialUnitaryGroup ι ℂ := fun g => by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    exact ⟨fun h => ⟨g.2, MonoidHom.mem_ker.1 h⟩, fun h => MonoidHom.mem_ker.2 h.2⟩
  let D : Matrix.unitaryGroup ι ℂ → Matrix.unitaryGroup ι ℂ → ℝ := fun x y => ‖x.1 - y.1‖
  have hD : ∀ a x y, D (a * x) (a * y) = D x y := norm_unitary_mul_sub
  let iw : List α → List α := fun w => (w.map inv).reverse
  have hiwl : ∀ w, (iw w).length = w.length := fun w => by
    change ((w.map inv).reverse).length = w.length
    rw [List.length_reverse, List.length_map]
  have hMuinv : ∀ a, Mu (inv a) = (Mu a)⁻¹ := fun a => Subtype.ext (hinv a)
  have hiw : ∀ w, ρ (iw w) = (ρ w)⁻¹ := fun w => by
    change (((w.map inv).reverse).map Mu).prod = ((w.map Mu).prod)⁻¹
    rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
    congr 2
    exact List.map_congr_left fun a _ => hMuinv a
  let P : ℝ → ℝ → FrameIndex ι → Matrix.unitaryGroup ι ℂ → Prop := fun η u c g =>
    g ∈ H ∧ ‖g.1 - 1 - (u : ℂ) • frame c‖ ≤ η * u
  let rotU : FrameIndex ι → ℝ → Matrix.unitaryGroup ι ℂ := fun c t =>
    ⟨rot c t, (Matrix.mem_specialUnitaryGroup_iff.1 (rot_mem_specialUnitaryGroup c t)).1⟩
  have hrotH : ∀ c t, rotU c t ∈ H := fun c t => (hH _).2 (rot_mem_specialUnitaryGroup c t)
  -- the constants
  set η : ℝ := ηm / 24 with hη
  have hη0 : 0 < η := by positivity
  have hB : (0 : ℝ) < min (ηm / 96) (min (1 / 25) (min (r₀ / 4)
      (min (η / (32 * (a + 1))) (r₀ / (2 * a + 2))))) :=
    lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  obtain ⟨t, ht0, htB⟩ := exists_rat_btwn hB
  set tr : ℝ := (t : ℝ) with htr
  have ht1 : tr ≤ ηm / 96 := htB.le.trans (min_le_left _ _)
  have ht2 : tr ≤ 1 / 25 := htB.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : tr ≤ r₀ / 4 :=
    htB.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht4 : tr ≤ η / (32 * (a + 1)) :=
    htB.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have ht5 : tr ≤ r₀ / (2 * a + 2) :=
    htB.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have ht4' : 8 * a * tr ≤ η / 4 := by
    rw [le_div_iff₀ (by positivity)] at ht4
    nlinarith
  have ht5' : (2 * a + 2) * tr ≤ r₀ := by
    rw [le_div_iff₀ (by positivity)] at ht5
    linarith
  set ε₁ : ℝ := min (4 * s * tr) (min (η / 4) (min (s / 2) (1 / 2))) with hε₁
  have hε₁0 : 0 < ε₁ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hε1 : ε₁ ≤ 4 * s * tr := min_le_left _ _
  have hε2 : ε₁ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε₁ ≤ s / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε4 : ε₁ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set K : ℕ := ⌈1 / (2 * s * tr)⌉₊ + 1 with hK
  have hK1 : 2 < 4 * (K : ℝ) * s * tr := by
    have h1 : 1 / (2 * s * tr) < (K : ℝ) := by
      rw [hK]
      push_cast
      exact (Nat.le_ceil _).trans_lt (lt_add_one _)
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  set K' : ℕ := ⌈r₀ / (s * tr)⌉₊ + ⌈(4 * a + 4) / s⌉₊ + 1 with hK'
  have hK'1 : r₀ < (K' : ℝ) * s * tr := by
    have h1 : r₀ / (s * tr) < (K' : ℝ) := by
      rw [hK']
      push_cast
      have := Nat.le_ceil (r₀ / (s * tr))
      have := Nat.cast_nonneg (α := ℝ) ⌈(4 * a + 4) / s⌉₊
      linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hK'2 : 4 * a + 4 < (K' : ℝ) * s := by
    have h1 : (4 * a + 4) / s < (K' : ℝ) := by
      rw [hK']
      push_cast
      have := Nat.le_ceil ((4 * a + 4) / s)
      have := Nat.cast_nonneg (α := ℝ) ⌈r₀ / (s * tr)⌉₊
      linarith
    rwa [div_lt_iff₀ hs] at h1
  -- the properties of the steps
  have hPH : ∀ η' u c g, P η' u c g → g ∈ H := fun _ _ _ _ h => h.1
  have hmove' : ∀ u, 0 < u → ∀ g : FrameIndex ι → Matrix.unitaryGroup ι ℂ,
      (∀ c, P ηm u c (g c)) → ∀ Δ ∈ H, a * u ≤ D Δ 1 → D Δ 1 ≤ r₀ →
      ∃ c, D Δ (g c) ≤ D Δ 1 - s * u := fun u hu g hg Δ hΔ h1 h2 =>
    hmove Δ.1 ((hH Δ).1 hΔ) u hu (fun c => (g c).1) (fun c => (hg c).2) h1 h2
  have hcomm : ∀ u v c x y, 0 < u → u ≤ ηm / 48 → 0 < v → v ≤ ηm / 48 →
      P η u (FrameIndex.left c) x → P η v (FrameIndex.right c) y →
      P ηm (2 * u * v) c (x * y * x⁻¹ * y⁻¹) := by
    intro u v c x y hu hu' hv hv' hx hy
    refine ⟨H.mul_mem (H.mul_mem (H.mul_mem hx.1 hy.1) (H.inv_mem hx.1)) (H.inv_mem hy.1), ?_⟩
    have h := norm_commutator_sub_frame_le x.2 y.2 hu.le hv.le hη0.le (by rw [hη]; linarith) c
      hx.2 hy.2
    have e : (x * y * x⁻¹ * y⁻¹ : Matrix.unitaryGroup ι ℂ).1 = x.1 * y.1 * star x.1 * star y.1 :=
      rfl
    rw [e]
    refine h.trans ?_
    have h3 : 24 * (η + u + v) ≤ 2 * ηm := by rw [hη]; linarith
    calc 24 * (η + u + v) * (u * v) ≤ 2 * ηm * (u * v) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = ηm * (2 * u * v) := by ring
  have hrot : ∀ c t' g, g ∈ H → 0 < t' → t' ≤ min (η / 4) (1 / 25) → D (rotU c t') g ≤ η * t' →
      P η (2 * t') c g := by
    intro c t' g hg ht' ht'' hd
    refine ⟨hg, (norm_sub_one_sub_frame_le c t' g.1).trans ?_⟩
    have h1 : t' ≤ η / 4 := ht''.trans (min_le_left _ _)
    have h2 : ‖rot c t' - g.1‖ ≤ η * t' := hd
    nlinarith
  have hrot1 : ∀ c t', 0 < t' → t' ≤ min (η / 4) (1 / 25) → D (rotU c t') 1 ≤ 3 * t' :=
    fun c t' ht' ht'' => norm_rot_sub_one_le c ht'.le (ht''.trans (min_le_right _ _))
  have htt : tr ≤ min (η / 4) (1 / 25) := le_min (by rw [hη]; linarith) ht2
  -- the words of the level `0`
  have hbw : ∀ c : FrameIndex ι, ∃ w : List α, P η (2 * tr) c (ρ w) := by
    intro c
    obtain ⟨w, hw1, hw2⟩ := exists_sqrt_sum_normSq_lt_of_base
      (fun w : List α => (w.map M).prod) hbase
      (rot_mem_specialUnitaryGroup c tr) (rot c tr) (δ := η * tr) (by
        rw [sub_self]
        simp only [Matrix.zero_apply, map_zero, Finset.sum_const_zero, Real.sqrt_zero]
        positivity)
    have hwH : ρ w ∈ H := (hH _).2 (by
      rw [hρval]
      exact Matrix.mem_specialUnitaryGroup_iff.2 ⟨by rw [← hρval]; exact (ρ w).2, hw1⟩)
    refine ⟨w, hrot c tr (ρ w) hwH ht0 htt ?_⟩
    change ‖rot c tr - (ρ w).1‖ ≤ η * tr
    rw [hρval, norm_sub_rev, frobenius_norm_eq_sqrt_sum_normSq]
    exact hw2.le
  choose base hbw using hbw
  -- the net
  obtain ⟨Wn, hWn1, hWn2⟩ := exists_finset_net_of_base
    (fun w : List α => (w.map M).prod) hbase (r := r₀ / 2)
    (by positivity)
  refine ⟨t, K, K', Finset.univ.sup fun c => (base c).length, Wn.sup List.length, base,
    Wn.toList, ε₁ * tr, r₀ + 2 * (2 * a + 2 * ε₁) * tr, Rat.cast_pos.1 ht0, by positivity,
    by positivity, by omega,
    fun c => Finset.le_sup (f := fun c => (base c).length) (Finset.mem_univ c),
    fun w hw => Finset.le_sup (f := List.length) (Finset.mem_toList.1 hw), ?_⟩
  intro β _ ndR eR ndU eU U hU heR hδR heU hδU
  set ℓ₀ : ℕ := Finset.univ.sup fun c => (base c).length with hℓ₀
  set ℓn : ℕ := Wn.sup List.length with hℓn
  have hbl : ∀ c, (base c).length ≤ ℓ₀ := fun c =>
    Finset.le_sup (f := fun c => (base c).length) (Finset.mem_univ c)
  have hnl : ∀ w ∈ Wn.toList, w.length ≤ ℓn := fun w hw =>
    Finset.le_sup (f := List.length) (Finset.mem_toList.1 hw)
  set F : ℕ → FrameIndex ι → List α :=
    famH iw idx FrameIndex.left FrameIndex.right base ndR K with hF
  have hFl : ∀ j c, (F j c).length ≤ ℓ₀ * (4 * K) ^ Nat.size j := fun j c =>
    length_famH_le hiwl idx FrameIndex.left FrameIndex.right hbl ndR K j c
  -- the levels are accurate
  have hFP : ∀ j c, P η (2 * (tr * (1 / 2) ^ j)) c (ρ (F j c)) := by
    intro j c
    refine famH_near (P := P η) (P' := P ηm) (rot := rotU) (eR := eR) (ε := ε₁) hD hρ hρ1 hiw
      hiwl H (hPH η) ha hmove' hcomm hrotH hrot hrot1 hidx hbl ht0 (by norm_num) (by norm_num)
      hε₁0.le (by linarith) htt hbw heR ?_ ?_ ?_ ?_ ?_ j c
    · intro j c w hw
      have h := hδR j c w hw
      have e : D (rotU c (tr * (1 / 2) ^ j)) (ρ w) =
          ‖rot c (tr * (1 / 2) ^ j) - (w.map M).prod‖ := by
        change ‖rot c (tr * (1 / 2) ^ j) - (ρ w).1‖ = _
        rw [hρval]
      rw [e]
      calc |eR j c w - ‖rot c (tr * (1 / 2) ^ j) - (w.map M).prod‖| ≤ ε₁ * tr * (1 / 2) ^ j := h
        _ = ε₁ * (tr * (1 / 2) ^ j) := by ring
    · linarith
    · nlinarith
    · linarith
    · linarith
  have hFP' : ∀ j c, P ηm (2 * (tr * (1 / 2) ^ j)) c (ρ (F j c)) := by
    intro j c
    refine ⟨(hFP j c).1, (hFP j c).2.trans ?_⟩
    have : (0 : ℝ) < 2 * (tr * (1 / 2) ^ j) := by positivity
    have h3 : η ≤ ηm := by rw [hη]; linarith
    exact mul_le_mul_of_nonneg_right h3 this.le
  -- the target and the net
  let Uu : Matrix.unitaryGroup ι ℂ := ⟨U, (Matrix.mem_specialUnitaryGroup_iff.1 hU).1⟩
  have hUH : Uu ∈ H := (hH Uu).2 hU
  have hDU : ∀ w, D Uu (ρ w) = ‖U - (w.map M).prod‖ := fun w => by
    change ‖U - (ρ w).1‖ = _
    rw [hρval]
  have hnH : ∀ w ∈ Wn.toList, ρ w ∈ H := fun w hw => (hH _).2 (by
    rw [hρval]
    exact Matrix.mem_specialUnitaryGroup_iff.2
      ⟨by rw [← hρval]; exact (ρ w).2, hWn1 w (Finset.mem_toList.1 hw)⟩)
  have hnet : ∃ w ∈ Wn.toList, D Uu (ρ w) ≤ r₀ / 2 := by
    obtain ⟨w, hw, hwd⟩ := hWn2 U hU
    refine ⟨w, Finset.mem_toList.2 hw, ?_⟩
    rw [hDU, norm_sub_rev, frobenius_norm_eq_sqrt_sum_normSq]
    exact (Real.sqrt_le_left (by positivity)).2 hwd.le
  have hδ0 : ∀ w : List α, w.length ≤ ℓn → |eU 0 w - D Uu (ρ w)| ≤ ε₁ * tr := by
    intro w hw
    have h := hδU 0 w (by simpa using hw)
    rw [hDU]
    simpa using h
  have hδU' : ∀ j (w : List α),
      w.length ≤ ℓn + K' * ∑ i ∈ Finset.range (j + 1), ℓ₀ * (4 * K) ^ Nat.size i →
      |eU (j + 1) w - D Uu (ρ w)| ≤ ε₁ * (tr * (1 / 2) ^ j) := by
    intro j w hw
    have h := hδU (j + 1) w (by rw [Finset.mul_sum]; exact hw)
    rw [hDU]
    refine h.trans ?_
    have h1 : (0 : ℝ) < ε₁ * tr * (1 / 2) ^ j := by positivity
    have e : ε₁ * tr * (1 / 2) ^ (j + 1) = ε₁ * tr * (1 / 2) ^ j * (1 / 2) := by
      rw [pow_succ]; ring
    rw [e]
    nlinarith
  have hlen : ∀ J, (approx idx F Wn.toList ndU K' J).length ≤
      ℓn + K' * (ℓ₀ * ∑ i ∈ Finset.range J, (4 * K) ^ Nat.size i) := fun J => by
    have h := length_approx_le idx hFl hnl ndU K' J
    rwa [← Finset.mul_sum] at h
  intro J
  refine ⟨?_, hlen J⟩
  rw [← hρval]
  change D Uu (ρ (approx idx F Wn.toList ndU K' J)) ≤ _
  cases J with
  | zero =>
    have h := dist_approx_zero_le (D := D) (ρ := ρ) idx F hnl hnet K' (heU 0) hδ0
    rw [pow_zero, mul_one]
    have h1 : 0 ≤ 2 * (2 * a + 2 * ε₁) * tr := by positivity
    have e1 : ε₁ * tr ≤ 1 / 2 * tr := mul_le_mul_of_nonneg_right hε4 ht0.le
    linarith
  | succ J =>
    have e1 : ε₁ * tr ≤ 1 / 2 * tr := mul_le_mul_of_nonneg_right hε4 ht0.le
    have g2 : r₀ / 2 + 4 * ε₁ * tr ≤ r₀ := by linarith
    have g3 : (2 * a + 4 * ε₁) * tr ≤ r₀ := by
      have : (2 * a + 4 * ε₁) * tr = 2 * a * tr + 4 * (ε₁ * tr) := by ring
      rw [this]
      linarith
    have h := dist_approx_lt (P := P ηm) (ε := ε₁) hD hρ H (hPH ηm) ha hmove' hidx hFl ht0
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hε₁0.le hFP' hUH hnl hnH hnet heU hδ0 hδU'
      (by linarith) g2 g3 (by linarith) (by linarith) J
    refine h.le.trans ?_
    have h1 : (0 : ℝ) < tr * (1 / 2) ^ J := by positivity
    have e : (r₀ + 2 * (2 * a + 2 * ε₁) * tr) * (1 / 2) ^ (J + 1) =
        r₀ * (1 / 2) ^ (J + 1) + (2 * a + 2 * ε₁) * (tr * (1 / 2) ^ J) := by
      rw [pow_succ]; ring
    rw [e]
    have h2 : (0 : ℝ) < r₀ * (1 / 2) ^ (J + 1) := by positivity
    linarith

/-- **The scheme with halved levels, in size at least two.** Let the letters have unitary
matrices `M a`, let `inv` invert letters, and let the matrices of the words of determinant one
come arbitrarily close to every special unitary matrix (`hbase`). Then the constants of
`UnitaryApprox.exists_halving_scheme_of_move` exist: a rational `t > 0`, numbers of steps
`K > 0` and `K'`, words `base c` for the directions of the frame, a finite list `net` of words,
and `ε > 0`, `C > 0`, such that for all numeric functions that follow the Frobenius distances
to the rotations `rot c (t / 2 ^ j)` and to a special unitary `U` up to `ε / 2 ^ j` at the level
`j`, the word `UnitaryApprox.approx … J` over the halved levels `UnitaryApprox.famH` is no
longer than `ℓn + K' ℓ₀ ∑ i < J, (4 K) ^ Nat.size i` and its matrix is within `C / 2 ^ J` of
`U`. -/
theorem exists_halving_scheme_of_base [Nontrivial ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ a, M a ∈ Matrix.unitaryGroup ι ℂ) (inv : α → α) (hinv : ∀ a, M (inv a) = star (M a))
    (hbase : ∀ U ∈ specialUnitaryGroup ι ℂ, ∀ ε : ℝ, 0 < ε → ∃ w : List α,
      ((w.map M).prod).det = 1 ∧ ∑ i, ∑ j, Complex.normSq (((w.map M).prod - U) i j) < ε ^ 2)
    (idx : List (FrameIndex ι)) (hidx : ∀ c, c ∈ idx) :
    ∃ (t : ℚ) (K K' ℓ₀ ℓn : ℕ) (base : FrameIndex ι → List α) (net : List (List α)) (ε C : ℝ),
      0 < t ∧ 0 < ε ∧ 0 < C ∧ 0 < K ∧ (∀ c, (base c).length ≤ ℓ₀) ∧
      (∀ w ∈ net, w.length ≤ ℓn) ∧
      ∀ (β : Type) [LinearOrder β] (ndR : ℕ → FrameIndex ι → List α → β)
        (eR : ℕ → FrameIndex ι → List α → ℝ) (ndU : ℕ → List α → β) (eU : ℕ → List α → ℝ)
        (U : Matrix ι ι ℂ), U ∈ specialUnitaryGroup ι ℂ →
        (∀ j c v w, ndR j c v ≤ ndR j c w → eR j c v ≤ eR j c w) →
        (∀ j c (w : List α), w.length ≤ ℓ₀ * (4 * K) ^ Nat.size j →
          |eR j c w - Real.sqrt (∑ i, ∑ k, Complex.normSq
            ((rot c ((t : ℝ) * (1 / 2) ^ j) - (w.map M).prod) i k))| ≤ ε * (1 / 2) ^ j) →
        (∀ j v w, ndU j v ≤ ndU j w → eU j v ≤ eU j w) →
        (∀ j (w : List α),
          w.length ≤ ℓn + K' * (ℓ₀ * ∑ i ∈ Finset.range j, (4 * K) ^ Nat.size i) →
          |eU j w - Real.sqrt (∑ i, ∑ k, Complex.normSq ((U - (w.map M).prod) i k))| ≤
            ε * (1 / 2) ^ j) →
        ∀ J : ℕ,
          Real.sqrt (∑ i, ∑ k, Complex.normSq ((U - ((approx idx
            (famH (fun w => (w.map inv).reverse) idx FrameIndex.left FrameIndex.right base ndR K)
            net ndU K' J).map M).prod) i k)) ≤ C * (1 / 2) ^ J ∧
          (approx idx (famH (fun w => (w.map inv).reverse) idx FrameIndex.left FrameIndex.right
            base ndR K) net ndU K' J).length ≤
              ℓn + K' * (ℓ₀ * ∑ i ∈ Finset.range J, (4 * K) ^ Nat.size i) := by
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hc1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  set C₁ : ℝ := (Fintype.card ι : ℝ) ^ 2 * (1 + 2 * Fintype.card ι) ^ Fintype.card ι with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine exists_halving_scheme_of_move M hM inv hinv hbase
    (a := 4 * Fintype.card ι) (s := 1 / (8 * Fintype.card ι)) (r₀ := 1 / (1 + 2 * C₁))
    (ηm := 1 / (8 * Fintype.card ι)) (by positivity) (by positivity) (by positivity)
    (by positivity) ?_ ?_ idx hidx
  · rw [div_le_one (by positivity)]
    linarith
  · intro Δ hΔ u hu g hg h1 h2
    obtain ⟨c, hc'⟩ := exists_sqrt_sum_normSq_sub_frame_le hΔ g hu hg
      (by rw [mul_one_div, div_self (by positivity)]) h1 (by
        rw [le_div_iff₀ (by positivity)] at h2
        linarith)
    refine ⟨c, hc'.trans (le_of_eq ?_)⟩
    rw [one_div_mul_eq_div]

end Frobenius

end UnitaryApprox
