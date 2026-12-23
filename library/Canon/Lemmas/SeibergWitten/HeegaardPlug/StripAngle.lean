/-
Fields that follow a disc are near the aligned field in the strips behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteepFactor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinGuide

/-!
# Guided fields in the strips

A field that follows a holomorphic disc is equal to the aligned field off the strips behind the
pages, and in them it is near it. So vectors that make acute angles with the aligned field, and are
nearly parallel to it in the strips, make acute angles with the guided field, and with its means.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_dotProduct_sub_le`: the distance of the fields.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.dotProduct_le_of_strip`: the angles.
-/

open Complex Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Lengths in the strips. -/
private theorem turnSq_le {ν : ℂ} {h : ℝ} (hν : 0 < ν.im) (hh : 0 < h) (u : ℂ × ℝ) :
    turnSq ν u ≤
      (ν.im / h * (1 + |ν.re / ν.im| * h) ^ 2 + h / ν.im + 1) * stripNorm h u ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = √h := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hh
  have hsh : h = s ^ 2 := by rw [hs, Real.sq_sqrt hh.le]
  obtain ⟨S, hS⟩ : ∃ S, S = stripNorm h u := ⟨_, rfl⟩
  have h0 : S = s * |u.1.re| + |u.1.im| / s + |u.2| := by rw [hS, stripNorm, hs]
  have h1 : |u.1.re| ≤ S / s := by
    rw [le_div_iff₀ hs0, h0, mul_comm]
    linarith [(by positivity : 0 ≤ |u.1.im| / s), abs_nonneg u.2]
  have h2 : |u.1.im| ≤ S * s := by
    rw [← div_le_iff₀ hs0, h0]
    linarith [(by positivity : 0 ≤ s * |u.1.re|), abs_nonneg u.2]
  have h3 : |u.2| ≤ S := by
    rw [h0]
    linarith [(by positivity : 0 ≤ s * |u.1.re| + |u.1.im| / s)]
  obtain ⟨B, hB⟩ : ∃ B, B = ν.re / ν.im := ⟨_, rfl⟩
  have h4 : |u.1.re - B * u.1.im| ≤ S / s * (1 + |B| * h) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, hsh]
    have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg B)
    have h6 : S / s * (1 + |B| * s ^ 2) = S / s + |B| * (S * s) := by field_simp
    linarith
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h6 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h7 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at h5 h6 h7
  rw [turnSq_eq hν.ne', ← hS, ← hB]
  calc _ ≤ ν.im * (S / s * (1 + |B| * h)) ^ 2 + (S * s) ^ 2 / ν.im + S ^ 2 := by gcongr
    _ = _ := by
      rw [hsh]
      field_simp

/-- A bound for products of vectors. -/
private theorem abs_dotProduct_le {u v : Fin 3 → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ⬝ᵥ u ≤ a ^ 2) (hv : v ⬝ᵥ v ≤ b ^ 2) : |u ⬝ᵥ v| ≤ a * b := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg ha hb)
  have h1 : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [mul_pow]
  exact h1.trans (mul_le_mul hu hv h0 (sq_nonneg a))

/-- Balls are convex. -/
private theorem convex_dotProduct_sub_le (n : Fin 3 → ℝ) (r : ℝ) :
    Convex ℝ {u : Fin 3 → ℝ | (u - n) ⬝ᵥ (u - n) ≤ r} := by
  intro u hu v hv a b ha hb hab
  have h0 : 0 ≤ (u - v) ⬝ᵥ (u - v) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 : (a • u + b • v - n) ⬝ᵥ (a • u + b • v - n) =
      a * ((u - n) ⬝ᵥ (u - n)) + b * ((v - n) ⬝ᵥ (v - n)) - a * b * ((u - v) ⬝ᵥ (u - v)) := by
    obtain rfl : b = 1 - a := by linarith
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  change (a • u + b • v - n) ⬝ᵥ (a • u + b • v - n) ≤ r
  rw [h1]
  linarith [mul_le_mul_of_nonneg_left hu.out ha, mul_le_mul_of_nonneg_left hv.out hb,
    mul_nonneg (mul_nonneg ha hb) h0, congrArg (· * r) hab]

/-- A field that is nearly a multiple of a unit vector `n` is nearly parallel to fields near `n`. -/
private theorem dotProduct_self_mem_Icc {n u v : Fin 3 → ℝ} {a : ℝ} (ha : a ∈ Icc 0 2)
    (hn : n ⬝ᵥ n = 1) (hu : (u - n) ⬝ᵥ (u - n) ≤ 1 / 16)
    (hv : (v - a • n) ⬝ᵥ (v - a • n) ≤ (a / 8) ^ 2) :
    u ⬝ᵥ u ∈ Icc (1 / 4) 4 ∧ v ⬝ᵥ v ≤ 5 * (v ⬝ᵥ u) := by
  obtain ⟨x, rfl⟩ : ∃ x, u = n + x := ⟨u - n, by abel⟩
  obtain ⟨y, rfl⟩ : ∃ y, v = a • n + y := ⟨v - a • n, by abel⟩
  rw [add_sub_cancel_left] at hu hv
  have h1 := abs_le.1 (abs_dotProduct_le zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by rw [hn]; norm_num) (hu.trans_eq (by norm_num)))
  have h2 := abs_le.1 (abs_dotProduct_le zero_le_one (by linarith [ha.1] : 0 ≤ a / 8)
    (by rw [hn]; norm_num) hv)
  have h3 := abs_le.1 (abs_dotProduct_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by linarith [ha.1] : 0 ≤ a / 8) (hu.trans_eq (by norm_num)) hv)
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h4 : (n + x) ⬝ᵥ (n + x) = 1 + 2 * (n ⬝ᵥ x) + x ⬝ᵥ x := by
    simp only [add_dotProduct, dotProduct_add, hn, dotProduct_comm x n]
    ring
  have h5 : (a • n + y) ⬝ᵥ (a • n + y) = a ^ 2 + 2 * a * (n ⬝ᵥ y) + y ⬝ᵥ y := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hn,
      dotProduct_comm y n, smul_eq_mul]
    ring
  have h6 : (a • n + y) ⬝ᵥ (n + x) = a + a * (n ⬝ᵥ x) + n ⬝ᵥ y + x ⬝ᵥ y := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, hn,
      dotProduct_comm y n, dotProduct_comm y x, smul_eq_mul]
    ring
  rw [h4, h5, h6]
  refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
  have h7 := mul_le_mul_of_nonneg_left h2.2 ha.1
  have h8 := mul_le_mul_of_nonneg_left h1.1 ha.1
  have h9 := mul_le_mul_of_nonneg_left ha.2 ha.1
  nlinarith [h2.1, h3.1]

/-- Lengths in the strips until the time `μ`. -/
private theorem IsSqueeze.exists_turnSq_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {P : ℂ → S} {ν : ℂ × ℝ → ℂ} {w δ₀ δ' a : ℝ} (hν : IsSqueeze w δ₀ P ν) (hw : 0 < w)
    (hδ' : δ' < δ₀) (ha : 0 < a) (b : ℝ) : ∃ C, ∀ (z : ℂ) (t h : ℝ) (u : ℂ × ℝ), |z.im| ≤ δ' →
      t ∈ Icc 0 1 → h ∈ Icc a b → turnSq (ν (z, t)) u ≤ C * stripNorm h u ^ 2 := by
  have hK := (((isCompact_Icc (a := 0) (b := w)).reProdIm (isCompact_Icc (a := -δ')
    (b := δ'))).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod (isCompact_Icc (a := a) (b := b))
  have h1 : ContinuousOn (fun x : (ℂ × ℝ) × ℝ => ν x.1) (((Icc 0 w ×ℂ Icc (-δ') δ') ×ˢ Icc 0 1) ×ˢ
      Icc a b) := hν.contDiffOn.continuousOn.comp continuousOn_fst fun x hx =>
    ⟨(abs_le.2 hx.1.1.2).trans_lt hδ', mem_univ _⟩
  have h2 : ∀ x ∈ ((Icc 0 w ×ℂ Icc (-δ') δ') ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc a b, (ν x.1).im ≠ 0 :=
    fun x hx => (hν.im_pos x.1.1 x.1.2 ((abs_le.2 hx.1.1.2).trans_lt hδ')).ne'
  have h3 := continuous_re.comp_continuousOn h1
  have h4 := continuous_im.comp_continuousOn h1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun x => (ν x.1).im / x.2 *
    (1 + |(ν x.1).re / (ν x.1).im| * x.2) ^ 2 + x.2 / (ν x.1).im + 1)
    ((((h4.div continuousOn_snd fun x hx => (ha.trans_le hx.2.1).ne').mul
      ((continuousOn_const.add (((h3.div h4 h2).abs).mul continuousOn_snd)).pow 2)).add
        (continuousOn_snd.div h4 h2)).add continuousOn_const)
  refine ⟨C, fun z t h u hz ht hh => ?_⟩
  have h5 : Function.Periodic (fun z : ℂ => ν (z, t)) w := fun z => hν.add_period z _
  have h6 := (le_div_iff₀ hw).1 (Int.floor_le (z.re / w))
  have h7 := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one (z.re / w))
  rw [← h5.sub_int_mul_eq ⌊z.re / w⌋]
  refine (turnSq_le (hν.im_pos _ _ ?_) (ha.trans_le hh.1) u).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hC ((z - ⌊z.re / w⌋ * w, t), h) ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ht⟩, hh⟩))
      (sq_nonneg _))
  · simpa using hz.trans_lt hδ'
  · simpa using h6
  · simp only [sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero, sub_zero]
    linarith
  · simpa using abs_le.1 hz

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ B : ℝ}

/-- **In the strips** behind the pages guided fields are near the aligned field. -/
theorem exists_dotProduct_sub_le (F : PlugField o ι a b c thin T L) (A : Set M)
    (H : Handle w d) (ε B : ℝ) (hw : 0 < w) {δ₀ : ℝ} (hδ : δ ∈ Ioc 0 δ₀)
    (hP : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) : ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0,
      ∀ (N : AlignedField F A H P ν ε δ μ B) (K κ ℓ : ℝ) (q : ℂ → SymmetricProductSpace S g)
        (G : ℝ → ExactField o) (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ)
        (V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ), N.IsGuided K κ ℓ η q G ξ V →
      ∀ j s, ∀ p ∈ N.strip η j, ((G s).field (N.line j p) - N.field (N.line j p)) ⬝ᵥ
        ((G s).field (N.line j p) - N.field (N.line j p)) ≤ 1 / 16 := by
  choose k hk hkν hh using fun j => (hP j).exists_neckHeight_eq (hδ.1.trans_le hδ.2) H
  choose C hC using fun j => (hP j).exists_turnSq_le hw (δ' := δ / 2) (by linarith [hδ.1, hδ.2])
    (mul_pos (hk j) (Real.exp_pos (-2))) (k j)
  obtain ⟨k₀, hk₀⟩ := Finite.exists_le k
  obtain ⟨C₀, hC₀⟩ := Finite.exists_le C
  refine ⟨δ / (2 * max k₀ 1), div_pos hδ.1 (by positivity), fun η hη => ?_⟩
  have h0 : Tendsto (fun μ : ℝ => |C₀| * μ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun μ : ℝ => |C₀| * μ) (𝓝 0) (𝓝 (|C₀| * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_all.2 fun j => hh j 1 1 one_pos, self_mem_nhdsWithin,
    h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))]
    with μ hμh hμ hμC N K κ ℓ q G ξ V h j s p hp
  replace hμ : 0 < μ := hμ
  have hν := h.im_turn_pos j p hp
  have hL := h.isLineMap j p hp
  have hσ : -zeroSign j = 1 ∨ -zeroSign j = -1 := by cases j <;> simp [zeroSign]
  have hσσ : -zeroSign j * -zeroSign j = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have h1 : (G s).field (N.line j p) - N.field (N.line j p) = -zeroSign j •
      N.coord (N.line j p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p (V j (s, p) - (0, 1))) := by
    let D : ℂ × ℝ →ₗ[ℝ] Fin 3 → ℝ := (N.coord (N.line j p)).toLinearMap ∘ₗ
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p).toLinearMap
    have h2 : N.coord (N.line j p) ((G s).vector ((G s).field (N.line j p)) (N.line j p)) =
        -zeroSign j • D (V j (s, p)) :=
      (congrArg (N.coord (N.line j p)) (h.vector_field j s p hp)).trans (map_smul _ _ _)
    have h3 : D (0, 1) = -zeroSign j • N.coord (N.line j p)
        (N.vector (N.field (N.line j p)) (N.line j p)) :=
      (congrArg (N.coord (N.line j p)) hL.mfderiv_apply).trans (map_smul _ _ _)
    have h4 : (G s).vector ((G s).field (N.line j p)) (N.line j p) =
        N.vector ((G s).field (N.line j p)) (N.line j p) := by
      simp only [ExactField.vector, h.frame_eq]
    rw [h4, N.coord_vector] at h2
    rw [N.coord_vector] at h3
    change _ = -zeroSign j • D (V j (s, p) - (0, 1))
    rw [map_sub, smul_sub, ← h2, h3, smul_smul, hσσ, one_smul]
  have h2 := hL.dotProduct_coord hσ hν (V j (s, p) - (0, 1))
  rw [h1, smul_dotProduct, dotProduct_smul, smul_smul, hσσ, one_smul]
  refine h2.trans_le ?_
  obtain ⟨u, hu⟩ : ∃ u, u = V j (s, p) - (0, 1) := ⟨_, rfl⟩
  rw [← hu]
  rcases lt_or_ge p.2 μ with h5 | h5
  · have h6 := N.lt_delay j
    have h7 : N.height j p.2 = k j * Real.exp (-2 * p.2 / μ) :=
      (hμh j (N.delay j) (N.isNeck hδ.1 j)).2.1 p.2 (by nlinarith)
    have h8 := (h.isGuide j).stripNorm_sub_le_sqrt s p hp (by nlinarith)
    rw [← hu] at h8
    have h9 : p.2 / μ ∈ Icc 0 1 := ⟨div_nonneg hp.1.1.le hμ.le, (div_le_one hμ).2 h5.le⟩
    have h10 : N.height j p.2 ∈ Icc (k j * Real.exp (-2)) (k j) := by
      rw [h7, mul_div_assoc]
      exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h9.2])) (hk j).le,
        mul_le_of_le_one_right (hk j).le (Real.exp_le_one_iff.2 (by linarith [h9.1]))⟩
    have h11 : |p.1.im| ≤ δ / 2 := by
      refine hp.2.le.trans ((mul_le_mul hη.2 (h10.2.trans ((hk₀ j).trans (le_max_left _ 1)))
        ?_ ?_).trans_eq ?_)
      · exact (neckHeight_pos H.stretch_pos hμ.ne' _).le
      · exact div_nonneg hδ.1.le (by positivity)
      · field_simp
    have h12 : N.turn j p = ν j (p.1, p.2 / μ) := if_pos h5
    rw [h12]
    refine (hC j p.1 _ _ u h11 h9 h10).trans (le_trans ?_ hμC.le)
    exact mul_le_mul ((hC₀ j).trans (le_abs_self _))
      ((pow_le_pow_left₀ (stripNorm_nonneg _ _) h8 2).trans_eq (Real.sq_sqrt hμ.le)) (sq_nonneg _)
        (abs_nonneg _)
  · have h6 : N.turn j p = N.height j p.2 * I := if_neg h5.not_gt
    have h7 : 0 < N.height j p.2 := neckHeight_pos H.stretch_pos hμ.ne' _
    have h8 := (h.isGuide j).stripNorm_sub_le s p hp
    rw [← hu] at h8
    rw [h6]
    refine (turnSq_le (by simpa using h7) h7 u).trans ?_
    have h9 := pow_le_pow_left₀ (stripNorm_nonneg _ _) h8 2
    rw [re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one, zero_div, abs_zero, zero_mul,
      add_zero, div_self h7.ne']
    linarith

/-- **Angles with the means of a guided field.** The vectors `Z` make acute angles with the aligned
field and are multiples of it in the strips, and the vectors `W` in the strips are small. Then their
sums make acute angles with the means. -/
theorem IsGuided.dotProduct_le_of_strip {μ K κ ℓ η : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V)
    (hG : ∀ j s, ∀ p ∈ N.strip η j, ((G s).field (N.line j p) - N.field (N.line j p)) ⬝ᵥ
      ((G s).field (N.line j p) - N.field (N.line j p)) ≤ 1 / 16) {v : M → Fin 3 → ℝ}
    (hv : Continuous v) (hvG : ∀ x, v x ∈ closedConvexHull ℝ (range fun s => (G s).field x))
    {Z W : M → Fin 3 → ℝ} (hZ : Continuous Z) (hW : Continuous W) {C m β : ℝ} (hC : 0 ≤ C)
    (hm : 0 ≤ m) (hβ : β ∈ Icc 0 1) (hZN : ∀ x, Z x ⬝ᵥ Z x ≤ C * (Z x ⬝ᵥ N.field x))
    (hZ0 : ∀ x, N.field x ⬝ᵥ N.field x ≠ 1 → Z x = 0)
    (hZs : ∀ j, ∀ p ∈ N.strip η j, p.2 ≤ N.delay j - μ →
      ∃ a ∈ Icc m 2, Z (N.line j p) = a • N.field (N.line j p))
    (hW0 : ∀ x, (∀ j, ∀ p ∈ N.strip η j, p.2 ∈ Ioo (μ / 16) (N.delay j - μ) → N.line j p ≠ x) →
      W x = 0) (hWm : ∀ x, W x ⬝ᵥ W x ≤ (m / 8) ^ 2) (x : M) :
    (β • (Z x + W x) ≠ 0 → v x ⬝ᵥ v x ∈ Icc (1 / 4) 4) ∧
      (β • (Z x + W x)) ⬝ᵥ (β • (Z x + W x)) ≤ max C 5 * ((β • (Z x + W x)) ⬝ᵥ v x) := by
  have key (h1 : (Z x + W x) ⬝ᵥ (Z x + W x) ≤ max C 5 * ((Z x + W x) ⬝ᵥ v x)) :
      (β • (Z x + W x)) ⬝ᵥ (β • (Z x + W x)) ≤ max C 5 * ((β • (Z x + W x)) ⬝ᵥ v x) := by
    have h2 : 0 ≤ (Z x + W x) ⬝ᵥ (Z x + W x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [smul_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [mul_left_comm (max C 5)]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h2 hβ.2).trans h1) hβ.1
  set U : Set M := {x | ∃ j, ∃ p ∈ N.strip η j, p.2 ∈ Ioo (μ / 16) (N.delay j - μ) ∧
    N.line j p = x}
  by_cases hx : x ∈ closure U
  · have h1 : IsClosed {x | v x ⬝ᵥ v x ∈ Icc (1 / 4) 4 ∧
        (Z x + W x) ⬝ᵥ (Z x + W x) ≤ 5 * ((Z x + W x) ⬝ᵥ v x)} :=
      (isClosed_Icc.preimage (hv.dotProduct hv)).inter
        (isClosed_le ((hZ.add hW).dotProduct (hZ.add hW))
          (continuous_const.mul ((hZ.add hW).dotProduct hv)))
    obtain ⟨h2, h3⟩ := closure_minimal (fun y hy => by
      obtain ⟨j, p, hp, ht, rfl⟩ := hy
      obtain ⟨a, ha, hZa⟩ := hZs j p hp ht.2.le
      refine dotProduct_self_mem_Icc (a := a) ⟨hm.trans ha.1, ha.2⟩
        (h.isLineMap j p hp).dotProduct_self
          (dotProduct_sub_le_of_mem (fun s => hG j s p hp) (hvG _)) ?_
      rw [hZa, add_sub_cancel_left]
      exact (hWm _).trans (pow_le_pow_left₀ (by positivity) (by linarith [ha.1]) 2)) h1 hx
    refine ⟨fun _ => h2, key (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_))⟩
    have h4 : 0 ≤ (Z x + W x) ⬝ᵥ (Z x + W x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  · have h1 : W x = 0 := hW0 x fun j p hp ht hpx => hx (subset_closure ⟨j, p, hp, ht, hpx⟩)
    have h2 : v x = N.field x := by
      refine eq_of_mem (fun s => ?_) (hvG x)
      refine ExactField.field_eq_of_eventually ?_ fun k => by rw [h.frame_eq s]
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact h.form_eq s y fun j p hp ht hpy => hy (subset_closure ⟨j, p, hp, ht, hpy⟩)
    refine ⟨fun h3 => ?_, key ?_⟩
    · have h4 : N.field x ⬝ᵥ N.field x = 1 := by
        by_contra h4
        refine h3 ?_
        rw [hZ0 x h4, h1, add_zero, smul_zero]
      rw [h2, h4]
      norm_num
    · rw [h1, add_zero, h2]
      have h3 : 0 ≤ Z x ⬝ᵥ Z x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      rcases le_or_gt 0 (Z x ⬝ᵥ N.field x) with h4 | h4
      · exact (hZN x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h4)
      · have h5 := dotProduct_self_eq_zero.1
          (((hZN x).trans (mul_nonpos_of_nonneg_of_nonpos hC h4.le)).antisymm h3)
        rw [h5, zero_dotProduct] at h4
        exact absurd h4 (lt_irrefl _)

end AlignedField

end SeibergWitten.HeegaardPlug
