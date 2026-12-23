/-
Functions that fall along the lines of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedNecks

/-!
# The fall in the handles

Near the lines that lead given points of the curves to the handles, a function falls along the lines
of a field, strictly off these lines. We bound the fall below on compact parts of the handles: by a
number, or by the square of the distance from the line in the neck.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsFall`: the fall of such a function.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsFall.exists_forall_le`: **the lower bound.**
-/

open Complex Filter Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The coordinates of a neck are open. -/
private theorem Handle.image_neckPoint_mem_nhds (H : Handle w d) {q : ℂ × ℝ} (hq : 0 ≤ q.2)
    {V : Set (ℂ × ℝ)} (hV : V ∈ 𝓝 q) :
    neckPoint w H.radius '' V ∈ 𝓝 (neckPoint w H.radius q) := by
  have hR := H.radius_pos hq
  have hR' := H.deriv_radius_pos q.2
  have hw := H.period_ne_zero
  have h1 := ((contDiffAt_neckPoint w H.contDiff_radius hR.ne').hasStrictFDerivAt (by simp))
    |>.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 <|
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
        ((injective_iff_map_eq_zero _).2 fun v hv => ?_))
  · exact h1 ▸ image_mem_map hV
  have h2 := (H.fderiv_neckPoint hq v).symm.trans hv
  set α := 2 * π * q.1.re / w
  have h3 : deriv H.radius q.2 * v.2 * Real.cos α -
      H.radius q.2 * (Real.sin α * (2 * π * v.1.re / w)) = 0 := congrArg (· 0) h2
  have h4 : deriv H.radius q.2 * v.2 * Real.sin α +
      H.radius q.2 * (Real.cos α * (2 * π * v.1.re / w)) = 0 := congrArg (· 1) h2
  have h5 : w * v.1.im / (π * H.radius q.2 ^ 2) -
      2 * (w * q.1.im) * (deriv H.radius q.2 * v.2) / (π * H.radius q.2 ^ 3) = 0 :=
    congrArg (· 2) h2
  have h6 : deriv H.radius q.2 * v.2 = 0 := by
    linear_combination Real.cos α * h3 + Real.sin α * h4 -
      deriv H.radius q.2 * v.2 * Real.sin_sq_add_cos_sq α
  have h7 : H.radius q.2 * (2 * π * v.1.re / w) = 0 := by
    linear_combination Real.cos α * h4 - Real.sin α * h3 -
      H.radius q.2 * (2 * π * v.1.re / w) * Real.sin_sq_add_cos_sq α
  rw [h6] at h5
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simpa [hR.ne', hw, Real.pi_ne_zero] using h7
  · simpa [hR.ne', hw, Real.pi_ne_zero] using h5
  · simpa [hR'.ne'] using h6

namespace AlignedField

/-- In the handles the function `m` is positive off the surface with the curves `ξ`, and off small
discs about the zeros. In the necks it is at least like the square of the distance from these
curves. -/
structure IsFall (N : AlignedField F A H P ν ε δ μ B) (η : ℝ) (x : SymmetricProductSpace S g)
    (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (m : M → ℝ) : Prop where
  continuousOn (j : Fin g ⊕ Fin g) : ContinuousOn m (N.handle j '' ball 0 B)
  pos (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B)
    (hpx : (0, N.handle j p) ∉ N.surface (fun _ => x) ξ ∪ N.planes (H.radius (3 / 4))) :
    0 < m (N.handle j p)
  exists_mul_sq_le : ∃ k > 0, ∀ j z t, t ∈ Ioo 0 (N.delay j - 3 / 4 * μ) →
    |z.im| ≤ η * N.height j t / 2 → |(z - ξ j (0, t)).re| ≤ w / 2 →
      N.line j (z, t) ∈ N.handle j '' ball 0 B → k * ‖z - ξ j (0, t)‖ ^ 2 ≤ m (N.line j (z, t))

variable {N : AlignedField F A H P ν ε δ μ B} {j : Fin g ⊕ Fin g}

/-- In the coordinates of the necks the constant edges lead to the handles along `neckCurve`. -/
theorem curve_guide_const (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hd : 2 < d)
    (j : Fin g ⊕ Fin g) (x t : ℝ) :
    (N.guide j fun _ => x).curve (0, t) = neckCurve d x ((N.delay j - t) / μ) := by
  have h1 : Real.smoothTransition (2 - 16 * t / μ) = 0 ∨
      Real.smoothTransition (((N.delay j - t) / μ - 1) / (d - 2)) = 1 := by
    rcases le_total (μ / 8) t with ht | ht
    · refine .inl (Real.smoothTransition.zero_of_nonpos ?_)
      rw [sub_nonpos, le_div_iff₀ hμ]
      linarith
    · refine .inr (Real.smoothTransition.one_of_one_le ?_)
      rw [one_le_div (by linarith), le_sub_iff_add_le, le_div_iff₀ hμ]
      nlinarith [N.lt_delay j]
  rcases h1 with h1 | h1 <;> simp [guide, edgeGuide, edgeCurve, neckCurve, h1]

/-- The necks in the balls of the handles end before the pages. -/
private theorem mul_lt_delay (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hδ : 0 < δ)
    (hd : 2 < d) (hε : ε < 1 / 2)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A) (j : Fin g ⊕ Fin g)
    {t : ℝ} (ht : H.radius t < B) : μ * t < N.delay j := by
  by_contra! h1
  have h0 := N.lt_delay j
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), H.radius ((N.delay j - s) / μ) < B := by
    have h2 : Continuous fun s => H.radius ((N.delay j - s) / μ) :=
      H.contDiff_radius.continuous.comp (by fun_prop)
    refine h2.continuousAt.eventually_lt_const ((H.strictMono_radius.monotone ?_).trans_lt ht)
    rw [sub_zero, div_le_iff₀ hμ]
    linarith
  obtain ⟨s, hs, h3, h4⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT (neg_lt_zero.2 (lt_min hδ (sub_pos.2 hε))))).exists
  rw [neg_lt, lt_min_iff] at h3
  have h5 : 0 < (N.delay j - s) / μ := div_pos (by nlinarith) hμ
  have h6 : neckPoint w H.radius ((0 : ℝ), (N.delay j - s) / μ) ∈ ball 0 B :=
    mem_ball_zero_iff.2 ((H.norm_neckPoint_ofReal 0 h5.le).trans_lt hs)
  have h7 := N.line_eq_handle j (0 : ℝ) _ h5 (by simpa using pow_pos (H.stretch_pos _) 2) h6
  have h8 : s ∈ Ioo (-δ) (μ / 16) := ⟨by linarith, h4.trans (by positivity)⟩
  have h9 : |((0 : ℝ) : ℂ).im| < δ := by simpa
  have h10 : N.line j ((0 : ℝ), s) =
      N.handle j (neckPoint w H.radius ((0 : ℝ), (N.delay j - s) / μ)) := by
    rw [← h7]
    simp [mul_div_cancel₀ _ hμ.ne']
  refine hF _ (N.page_mem j _ s h9 h8) ?_ ?_
  · cases j <;> constructor <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] <;> linarith
  · rw [← N.line_eq_page j _ s h9 h8, h10]
    exact N.handle_subset j ((N.handle j).map_source ((N.isScaled j).source_eq ▸ h6))

variable {η : ℝ} {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {m : M → ℝ}

/-- In the ball of a handle, off a disc about the zero, the still lines are in the neck. -/
private theorem exists_eq_neckPoint (hδ : 0 < δ) (hμ : 0 < μ) (hd : 2 < d)
    (hB : H.radius (3 / 4) < B) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B)
    (hp0 : p 2 = 0 → H.radius (3 / 4) < ‖p‖) (h : (0, N.handle j p) ∈
      N.surface (fun _ => y) (fun j => (N.guide j fun _ => x j).curve) ∪
        N.planes (H.radius (3 / 4))) :
    ∃ t, 3 / 4 < t ∧ μ * t < N.delay j ∧ p = neckPoint w H.radius (neckCurve d (x j) t, t) := by
  have hs {i} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) : p ∈ (N.handle i).source :=
    (N.isScaled i).source_eq ▸ hp
  obtain ⟨r, t₀, ht₀, hr, hrt⟩ : ∃ r : ℝ, ∃ t ∈ Ico 0 (N.delay j),
      (N.guide j fun _ => x j).curve (0, t) = r ∧ N.line j (r, t) = N.handle j p := by
    rcases h with h1 | ⟨i, p', hp', h2, h3⟩
    · refine (exists_eq_of_mem_stillLines hδ ((H.strictMono_radius (by norm_num)).trans hB) hε hF
        hp h1).resolve_left ?_
      rintro ⟨r, hr, rfl⟩
      have h2 := hp0 (by simp [spacePoint])
      have h3 : ‖spacePoint ((r : ℂ), 0)‖ ^ 2 = r ^ 2 := by simp [norm_spacePoint_sq]
      nlinarith [H.strictMono_radius (by norm_num : (0 : ℝ) < 3 / 4), hr.1, hr.2]
    · exfalso
      have h4 : p' ∈ ball 0 B := mem_ball_zero_iff.2 (h2.trans_lt hB)
      obtain rfl | hij := eq_or_ne i j
      · obtain rfl := (N.handle i).injOn (hs h4) (hs hp) h3
        exact (hp0 hp').not_ge h2
      · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source (hs h4)))
          (.inl (h3 ▸ (N.handle j).map_source (hs hp)))
  have hdom {r t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) :
      ((r : ℂ), t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ⟨⟨by linarith [ht.1], ht.2⟩, by simpa using mul_pos hδ (Real.exp_pos _)⟩
  have h2 := hline p hp r t₀ ht₀ hrt
  obtain ⟨r', t, ht, h3, rfl⟩ := H.exists_neckPoint_eq h2 (hp0 h2)
  have h4 := N.mul_lt_delay hμ hδ hd hε.2 hF j (h3.trans_lt (mem_ball_zero_iff.1 hp))
  have h5 := N.line_eq_handle j r' t (by linarith) (by simpa using pow_pos (H.stretch_pos t) 2) hp
  rw [ofReal_im, ofReal_zero, mul_zero, zero_mul, add_zero, ofReal_re, ← hrt,
    (N.isLineStrip j).eq_iff _ _ (hdom ⟨by linarith, by nlinarith⟩) (hdom ht₀)] at h5
  obtain ⟨k, hk⟩ := h5
  have h6 : (r : ℂ) = r' + k * w := congrArg Prod.fst hk
  obtain rfl : t₀ = N.delay j - μ * t := congrArg Prod.snd hk
  rw [curve_guide_const N hμ hd, sub_sub_cancel, mul_div_cancel_left₀ _ hμ.ne'] at hr
  refine ⟨t, ht, h4, ?_⟩
  rw [hr]
  exact (neckPoint_add_period H.period_ne_zero H.radius k (r', t)).symm.trans
    (congrArg _ (by simp [h6]))

/-- **The fall near the line of a neck.** On a compact part of a handle, off a disc about the zero,
a function that falls is bounded below, or the point is near the line in the neck, and the function
is at least like the square of the distance from it. -/
theorem IsFall.exists_forall_le
    (hm : N.IsFall η y (fun j => (N.guide j fun _ => x j).curve) m) (hw : 0 < w) (hδ : 0 < δ)
    (hμ : 0 < μ) (hη : 0 < η) (hd : 2 < d) (hB : H.radius (3 / 4) < B) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hCB : C ⊆ ball 0 B)
    (hC0 : ∀ p ∈ C, p 2 = 0 → H.radius (3 / 4) < ‖p‖) {κ : ℝ} (hκ : 0 < κ) :
    ∃ k > 0, ∀ p ∈ C, k ≤ m (N.handle j p) ∨ ∃ (z : ℂ) (t : ℝ), 3 / 4 < t ∧
      p = neckPoint w H.radius (z, t) ∧ ‖z - neckCurve d (x j) t‖ ≤ κ ∧
        k * ‖z - neckCurve d (x j) t‖ ^ 2 ≤ m (N.handle j p) := by
  let Q (k : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Prop := k ≤ m (N.handle j p) ∨
    ∃ (z : ℂ) (t : ℝ), 3 / 4 < t ∧ p = neckPoint w H.radius (z, t) ∧
      ‖z - neckCurve d (x j) t‖ ≤ κ ∧ k * ‖z - neckCurve d (x j) t‖ ^ 2 ≤ m (N.handle j p)
  have hQ {k k' p} (h : Q k' p) (hk : k ≤ k') : Q k p :=
    h.imp hk.trans fun ⟨z, t, h1, h2, h3, h4⟩ =>
      ⟨z, t, h1, h2, h3, (mul_le_mul_of_nonneg_right hk (by positivity)).trans h4⟩
  refine hC.induction_on (p := fun K => ∃ k > 0, ∀ p ∈ K, Q k p) ⟨1, one_pos, fun _ h => h.elim⟩
    (fun _ _ h ⟨k, hk, h'⟩ => ⟨k, hk, fun p hp => h' p (h hp)⟩)
    (fun K K' ⟨k, hk, h⟩ ⟨k', hk', h'⟩ => ⟨min k k', lt_min hk hk', fun p hp => hp.elim
      (fun hp => hQ (h p hp) (min_le_left _ _)) fun hp => hQ (h' p hp) (min_le_right _ _)⟩)
    fun p hp => ?_
  suffices h : ∃ k > 0, ∀ᶠ q in 𝓝 p, q ∈ ball 0 B → Q k q by
    obtain ⟨k, hk, h⟩ := h
    exact ⟨_, inter_mem_nhdsWithin _ h, k, hk, fun q hq => hq.2 (hCB hq.1)⟩
  by_cases h1 : (0, N.handle j p) ∈ N.surface (fun _ => y)
    (fun j => (N.guide j fun _ => x j).curve) ∪ N.planes (H.radius (3 / 4))
  swap
  · have h2 := hm.pos j p (hCB hp) h1
    have h3 : ContinuousOn (fun q => m (N.handle j q)) (ball 0 B) :=
      (hm.continuousOn j).comp ((N.isScaled j).source_eq ▸ (N.handle j).continuousOn)
        (mapsTo_image _ _)
    exact ⟨m (N.handle j p) / 2, half_pos h2, ((h3.continuousAt (isOpen_ball.mem_nhds
      (hCB hp))).eventually_const_lt (half_lt_self h2)).mono fun q hq _ => .inl hq.le⟩
  obtain ⟨t, ht, h2, rfl⟩ := exists_eq_neckPoint hδ hμ hd hB hε hF hline (hCB hp) (hC0 p hp) h1
  have hV : {q : ℂ × ℝ | 3 / 4 < q.2 ∧ μ * q.2 < N.delay j ∧
      |q.1.im| < min 1 (η / 2) * H.stretch q.2 ^ 2 ∧
        ‖q.1 - neckCurve d (x j) q.2‖ < min κ (w / 2)} ∈ 𝓝 ((neckCurve d (x j) t : ℂ), t) := by
    have h1 := H.contDiff_stretch.continuous
    have h3 := (contDiff_neckCurve d (x j)).continuous
    have h4 := H.stretch_pos t
    refine IsOpen.mem_nhds ?_ ⟨ht, h2, by simpa using by positivity, by simpa using ⟨hκ, hw⟩⟩
    refine (isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and
      (isOpen_lt ?_ ?_))) <;> fun_prop
  obtain ⟨k, hk, h3⟩ := hm.exists_mul_sq_le
  refine ⟨k * min 1 (μ ^ 4), by positivity, ?_⟩
  filter_upwards [H.image_neckPoint_mem_nhds (by linarith) hV] with p ⟨⟨z, t⟩, h4, hp'⟩ hpB
  subst hp'
  obtain ⟨h4, h5, h6, h7⟩ := h4
  refine .inr ⟨z, t, h4, rfl, h7.le.trans (min_le_left _ _), ?_⟩
  have h8 := N.line_eq_handle j z t (by linarith)
    (h6.trans_le (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))) hpB
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have ht : (N.delay j - (N.delay j - μ * t)) / μ = t := by
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hμ.ne']
  have hz : (z.re + zeroSign j * μ ^ 2 * z.im * I : ℂ) = ⟨z.re, zeroSign j * μ ^ 2 * z.im⟩ := by
    apply Complex.ext <;> simp [← ofReal_pow, ← ofReal_mul]
  rw [hz] at h8
  have h9 := h3 j _ _ ⟨by linarith, by nlinarith⟩ ?_ ?_ ⟨_, hpB, h8.symm⟩
  · rw [curve_guide_const N hμ hd, ht, h8] at h9
    refine le_trans ?_ h9
    rw [mul_assoc]
    gcongr
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    have h10 : zeroSign j * μ ^ 2 * z.im * (zeroSign j * μ ^ 2 * z.im) =
        μ ^ 4 * (z.im * z.im) := by linear_combination μ ^ 4 * z.im ^ 2 * hσ
    rw [mul_add, h10]
    exact add_le_add (mul_le_of_le_one_left (mul_self_nonneg _) (min_le_left _ _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_self_nonneg _))
  · change |zeroSign j * μ ^ 2 * z.im| ≤ η * (μ ^ 2 * H.stretch _ ^ 2) / 2
    have h10 : |zeroSign j| = 1 := by cases j <;> simp [zeroSign]
    rw [ht, abs_mul, abs_mul, h10, one_mul, abs_sq]
    have h11 := h6.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left h11 (sq_nonneg μ)).trans_eq (by ring)
  · rw [curve_guide_const N hμ hd, ht]
    exact (abs_re_le_norm (z - neckCurve d (x j) t)).trans (h7.le.trans (min_le_right _ _))

end AlignedField

end SeibergWitten.HeegaardPlug
