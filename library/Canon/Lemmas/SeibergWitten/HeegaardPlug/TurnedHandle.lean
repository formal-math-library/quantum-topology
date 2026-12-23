/-
The full turn of a handle of an aligned field, and the lines that lead points to the handles.
-/
import Canon.Lemmas.Manifold.CarriedIsotopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FullTurn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineInHandle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# The full turn of a handle

The lines that lead a point of a curve to a handle are turned in its neck. If the point moves once
about the curve, then the lines are turned once more. A full turn of the inner part of the handle
removes this turn, and after it the two lines do not meet in the neck, because the line is also
pushed off the plane of the handle.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.stillLines`: the lines that lead points to the handles.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isotopy`: isotopies of the balls of the handles.
* `SeibergWitten.HeegaardPlug.AlignedField.eventually_eq_of_mem_stillLines`: the lines after a turn.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The distance of the points of the neck from the axis. -/
private theorem Handle.sqrt_neckPoint (H : Handle w d) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    √(neckPoint w H.radius (z, t) 0 ^ 2 + neckPoint w H.radius (z, t) 1 ^ 2) = H.radius t := by
  rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos ht).le]

/-- The coordinates of a point of the neck are unique up to periods. -/
theorem Handle.eq_of_neckPoint_eq (H : Handle w d) {z z' : ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (ht' : 0 ≤ t') (h : neckPoint w H.radius (z, t) = neckPoint w H.radius (z', t')) :
    t = t' ∧ z.im = z'.im ∧ ∃ k : ℤ, z.re - z'.re = k * w := by
  have hw := H.period_ne_zero
  have h0 := H.radius_pos ht
  obtain rfl : t = t' := by
    refine H.strictMono_radius.injective ?_
    rw [← H.sqrt_neckPoint z ht, h, H.sqrt_neckPoint z' ht']
  have h1 (k : Fin 3) := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p k) h
  simp only [neckPoint_eq] at h1
  have h2 : w * z.im / (π * H.radius t ^ 2) = w * z'.im / (π * H.radius t ^ 2) := h1 2
  have h3 : Real.cos (2 * π * z.re / w) = Real.cos (2 * π * z'.re / w) :=
    mul_left_cancel₀ h0.ne' (h1 0)
  have h4 : Real.sin (2 * π * z.re / w) = Real.sin (2 * π * z'.re / w) :=
    mul_left_cancel₀ h0.ne' (h1 1)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h3 h4)
  refine ⟨rfl, ?_, k, ?_⟩
  · rw [div_left_inj' (by positivity)] at h2
    exact mul_left_cancel₀ hw h2
  · field_simp at hk
    linarith

/-- A full turn moves the line of the point `x` off that of the point `x + w`. -/
private theorem IsTurn.neckPoint_ne {a b κ : ℝ} {χ β : ℝ → ℝ} (h : IsTurn a b κ χ β)
    (H : Handle w d) (hd : 2 < d) (x : ℝ) {t t' : ℝ} (ht : t ∈ Ioo 1 (d - 1)) (ht' : 0 ≤ t') :
    let k (t : ℝ) := Real.smoothTransition ((t - 1) / (d - 2))
    neckPoint w H.radius ((k t * x : ℝ) + (w * χ t : ℝ) + (β t : ℝ) * I, t) ≠
      neckPoint w H.radius ((k t' * (x + w) : ℝ), t') := by
  intro k h0
  obtain ⟨rfl, h1, n, hn⟩ := H.eq_of_neckPoint_eq (by linarith [ht.1]) ht' h0
  have hd' : 0 < d - 2 := sub_pos.2 hd
  have hk0 : 0 < k t := Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 ht.1) hd')
  have hk1 : k t < 1 := Real.smoothTransition.lt_one_of_lt_one
    ((div_lt_one hd').2 (by linarith [ht.2]))
  have h2 : β t = 0 := by simpa using h1
  have h3 : χ t - k t = n := by
    rw [← mul_left_inj' H.period_ne_zero, ← hn]
    simp
    ring
  obtain ⟨m, hm⟩ : ∃ m : ℤ, χ t = m := by
    obtain ⟨a', b', -, -, -, h4, h5, h6⟩ := h.exists_times
    by_cases h7 : t ≤ a'
    · exact ⟨0, by simp [h4 t h7]⟩
    by_cases h8 : b' ≤ t
    · exact ⟨1, by simp [h5 t h8]⟩
    · exact ((h6 t ⟨(not_le.1 h7).le, (not_le.1 h8).le⟩).ne' h2).elim
  have h4 : k t = (m - n : ℤ) := by
    push_cast
    linarith
  rw [h4] at hk0 hk1
  norm_cast at hk0 hk1
  omega

namespace AlignedField

/-- The points of the lines that lead the points `x j` of the curves to the handles. -/
def stillLines (N : AlignedField F A H P ν ε δ μ B) (y : SymmetricProductSpace S g)
    (x : Fin g ⊕ Fin g → ℝ) : Set M :=
  {z | (0, z) ∈ N.surface (fun _ => y) fun j => (N.guide j fun _ => x j).curve}

variable {N : AlignedField F A H P ν ε δ μ B} {y : SymmetricProductSpace S g}
  {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)}

/-- The still lines in the ball of a handle are on its axis, or lead to it. -/
theorem exists_eq_of_mem_stillLines (hδ : 0 < δ) (hB : H.radius 0 < B)
    (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) (hp : p ∈ ball 0 B)
    (h : N.handle j p ∈ N.stillLines y x) :
    (∃ r ∈ Icc 0 (H.radius 0), p = spacePoint (r, 0)) ∨
      ∃ r : ℝ, ∃ t ∈ Ico 0 (N.delay j), (N.guide j fun _ => x j).curve (0, t) = r ∧
        N.line j (r, t) = N.handle j p := by
  have hsource (i) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ ball 0 B) : q ∈ (N.handle i).source :=
    (N.isScaled i).source_eq ▸ hq
  have hpt := (N.handle j).map_source (hsource j hp)
  rcases h with (⟨ζ, hζ, q, -, hq0, hq⟩ | ⟨i, t, ht, hi⟩) | ⟨i, r, hr, hi⟩
  · have hq : F.page (q, 2 - ζ.re) = N.handle j p := congrArg Prod.snd hq
    have h1 : (q, 2 - ζ.re) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo hq0
      ⟨by simp only; linarith [hζ.2, hε.1], by simp only; linarith [hζ.1, hε.1]⟩
    have h2 : 2 - ζ.re ∈ closure (Ioo (1 + ε) (2 - ε)) := by
      rw [closure_Ioo (by linarith [hε.2])]
      exact ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
    have h3 := (F.page.isOpen_inter_preimage (N.handle j).open_target).preimage
      (Continuous.prodMk_right q)
    obtain ⟨t, ht, ht'⟩ := mem_closure_iff.1 h2 _ h3 ⟨h1, mem_preimage.2 (hq ▸ hpt)⟩
    exact (hF _ ht.1 ht' (N.handle_subset j ht.2)).elim
  · have h1 : (N.guide i fun _ => x i).curve (0, t) =
        (((N.guide i fun _ => x i).curve (0, t)).re : ℂ) :=
      Complex.ext rfl (by simp [guide, edgeGuide, edgeCurve])
    obtain rfl | hij := eq_or_ne i j
    · exact Or.inr ⟨_, t, ht, h1, h1 ▸ hi⟩
    · refine (disjoint_left.1 (N.disjoint hij) (Or.inr ⟨_, ?_, hi⟩) (Or.inl hpt)).elim
      have h2 : |((N.guide i fun _ => x i).curve (0, t)).im| = 0 := by rw [h1, ofReal_im, abs_zero]
      exact ⟨⟨by linarith [ht.1], ht.2⟩, h2.trans_lt (by positivity)⟩
  · have h1 : spacePoint (r, 0) ∈ ball 0 B := by
      refine mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 (by linarith [hr.1, hr.2]) ?_)
      rw [norm_spacePoint_sq, norm_real, Real.norm_of_nonneg hr.1]
      nlinarith [hr.1, hr.2]
    obtain rfl | hij := eq_or_ne i j
    · exact Or.inl ⟨r, hr, (N.handle i).injOn (hsource i hp) (hsource i h1) hi.symm⟩
    · exact (disjoint_left.1 (N.disjoint hij) (Or.inl ((N.handle i).map_source (hsource i h1)))
        (Or.inl (hi ▸ hpt))).elim

/-- The still lines in the ball of a handle are on its axis, or lead the point of the curve through
its neck. -/
theorem eq_of_mem_stillLines (hμ : 0 < μ) (hδ : 0 < δ) (hB : H.radius 0 < B)
    (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) (hp : p ∈ ball 0 B) {b : ℝ} (hb : b < d)
    (hpb : √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius b) (h : N.handle j p ∈ N.stillLines y x) :
    (∃ r ∈ Icc 0 (H.radius 0), p = spacePoint (r, 0)) ∨ ∃ t ∈ Ioc 0 b, p = neckPoint w H.radius
      ((Real.smoothTransition ((t - 1) / (d - 2)) * x j : ℝ), t) := by
  refine (exists_eq_of_mem_stillLines hδ hB hε hF hp h).imp_right fun ⟨r, t, ht, hr, hrt⟩ => ?_
  have h0 := hline p hp r t ht hrt
  have h1 : ‖p‖ ≤ H.radius b := by
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_three, h0, norm_zero, zero_pow two_ne_zero, add_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have h2 : p = neckPoint w H.radius (r, (N.delay j - t) / μ) := N.eq_neckPoint hμ hδ j hp h0
    (h1.trans (H.strictMono_radius.monotone (by linarith))) ht hrt
  have h3 : 0 < (N.delay j - t) / μ := div_pos (sub_pos.2 ht.2) hμ
  have h4 : (N.delay j - t) / μ ≤ b := by
    rw [h2, H.sqrt_neckPoint _ h3.le] at hpb
    exact H.strictMono_radius.le_iff_le.1 hpb
  have h5 : 2 - 16 * t / μ ≤ 0 := by
    have h5 := N.lt_delay j
    rw [div_le_iff₀ hμ] at h4
    rw [sub_nonpos, le_div_iff₀ hμ]
    nlinarith
  refine ⟨_, ⟨h3, h4⟩, h2.trans ?_⟩
  rw [← hr]
  simp [guide, edgeGuide, edgeCurve, Real.smoothTransition.zero_of_nonpos h5]

/-- **An isotopy of the ball of a handle**, carried over to the manifold. -/
theorem exists_isotopy [T2Space M] (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hψ : IsCompactlySupportedIsotopy (𝓡 3) ψ) {C₀ : ℝ} (hC : C₀ < B)
    (hψC : ∀ s p, C₀ ≤ ‖p‖ → ψ s p = p) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsCompactlySupportedIsotopy (𝓡 3) Φ ∧
      (∀ s, ∀ p ∈ ball 0 B, Φ s (N.handle j p) = N.handle j (ψ s p)) ∧
        ∀ s, ∀ x ∉ (N.handle j).target, Φ s x = x := by
  rw [← (N.isScaled j).source_eq]
  obtain ⟨Φ, hΦ, h1, h2⟩ := hψ.exists_carried (N.handle j).open_source
    (fun p hp => (N.isScaled j).isSmoothChart.isLocalDiffeomorphAt hp) (N.handle j).injOn
    isClosed_closedBall ((closedBall_subset_ball hC).trans_eq (N.isScaled j).source_eq.symm)
    fun s p hp => hψC s p (le_of_not_ge fun h => hp (mem_closedBall_zero_iff.2 h))
  exact ⟨Φ, hΦ, h1, fun s x hx => h2 s x fun p hp hpx =>
    (hx (hpx ▸ (N.handle j).map_source hp)).elim⟩

/-- **After a full turn** the lines of the point `x j` of a curve meet those of the point `x j + w`
only where nothing moves. -/
theorem eventually_eq_of_mem_stillLines [T2Space M] (hμ : 0 < μ) (hδ : 0 < δ) (hd : 2 < d) {h : ℝ}
    (hh : 0 < h) (hB : H.radius (d + 1) + h ≤ B) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {a b κ : ℝ} {χ β : ℝ → ℝ}
    (hturn : IsTurn a b κ χ β) (ha : 1 < a) (hb : b < d - 1)
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hψ : Function.Injective ψ)
    (hψa : ∀ p, √(p 0 ^ 2 + p 1 ^ 2) < H.radius a → |p 2| < h / 2 → ψ p = p)
    (hψb : ∀ p, H.radius b < √(p 0 ^ 2 + p 1 ^ 2) ∨ h < |p 2| → ψ p = p)
    (hneck : ∀ x t : ℝ, 0 ≤ t → ψ (neckPoint w H.radius (x, t)) =
      neckPoint w H.radius (x + (w * χ t : ℝ) + (β t : ℝ) * I, t)) {Φ : M → M}
    (hΦ : ∀ p ∈ ball 0 B, Φ (N.handle j p) = N.handle j (ψ p))
    (hΦ' : ∀ z ∉ (N.handle j).target, Φ z = z) {z : M} (hz : z ∈ N.stillLines y x)
    (hz' : Φ z ∈ N.stillLines y (Function.update x j (x j + w))) : ∀ᶠ z' in 𝓝 z, Φ z' = z' := by
  have hR := H.strictMono_radius
  have hab : a < b := by
    obtain ⟨a', b', h1, h2, h3, -⟩ := hturn.exists_times
    exact h1.trans (h2.trans h3)
  have hB0 : H.radius 0 < B := by linarith [hR (by linarith : 0 < d + 1)]
  have hsource {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) : p ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ hp
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2) := by fun_prop
  have hcont' : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 2| := by fun_prop
  -- the part of the ball that moves
  set C : Set (EuclideanSpace ℝ (Fin 3)) := {p | √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius b ∧ |p 2| ≤ h}
  have hψC (p) (hp : p ∉ C) : ψ p = p := hψb p <| by
    by_contra! h1
    exact hp h1
  have hCB : C ⊆ ball 0 B := fun p hp => by
    refine mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 (by linarith [H.radius_pos le_rfl]) ?_)
    have h1 := Real.sq_sqrt (add_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1)))
    have h2 := Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2)
    have h3 : √(p 0 ^ 2 + p 1 ^ 2) < H.radius (d + 1) := hp.1.trans_lt (hR (by linarith))
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← h1, ← sq_abs (p 2)]
    nlinarith [abs_nonneg (p 2), hp.2]
  have hC : IsCompact (N.handle j '' C) := (isCompact_of_isClosed_isBounded
    ((isClosed_le hcont continuous_const).inter (isClosed_le hcont' continuous_const))
    (isBounded_ball.subset hCB)).image_of_continuousOn
      ((N.handle j).continuousOn.mono fun p hp => hsource (hCB hp))
  by_cases hzC : z ∈ N.handle j '' C
  swap
  · filter_upwards [hC.isClosed.isOpen_compl.eventually_mem hzC] with z' hz'
    by_cases h1 : z' ∈ (N.handle j).target
    · rw [← (N.handle j).image_source_eq_target, (N.isScaled j).source_eq] at h1
      obtain ⟨p, hp, rfl⟩ := h1
      rw [hΦ p hp, hψC p fun hpC => hz' ⟨p, hpC, rfl⟩]
    · exact hΦ' z' h1
  obtain ⟨p, hp, rfl⟩ := hzC
  rw [hΦ p (hCB hp)] at hz'
  have hp' : ψ p ∈ C := by
    by_contra h1
    rw [hψ (hψC _ h1)] at h1
    exact h1 hp
  have hlines {x : Fin g ⊕ Fin g → ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ C) :=
    eq_of_mem_stillLines (y := y) (x := x) hμ hδ hB0 hε hF hline (hCB hq) (by linarith : b < d) hq.1
  have hid (hpa : √(p 0 ^ 2 + p 1 ^ 2) < H.radius a) (hp2 : p 2 = 0) :
      ∀ᶠ z' in 𝓝 (N.handle j p), Φ z' = z' := by
    rw [(N.handle j).eventually_nhds _ (hsource (hCB hp))]
    filter_upwards [isOpen_ball.mem_nhds (hCB hp),
      hcont.continuousAt.eventually_lt continuousAt_const hpa,
      hcont'.continuousAt.eventually_lt continuousAt_const
        (show |p 2| < h / 2 by simpa [hp2] using hh)] with q hq hqa hq2
    rw [hΦ q hq, hψa q hqa hq2]
  have haxis {r : ℝ} (hr : r ∈ Icc 0 (H.radius 0)) :
      √(spacePoint (r, 0) 0 ^ 2 + spacePoint (r, 0) 1 ^ 2) ≤ H.radius 0 := by
    simpa [spacePoint, Real.sqrt_sq hr.1] using hr.2
  rcases hlines hp hz with ⟨r, hr, rfl⟩ | ⟨t, ht, hpt⟩
  · exact hid ((haxis hr).trans_lt (hR (by linarith))) rfl
  by_cases hta : t < a
  · refine hid ?_ (by simp [hpt, neckPoint_eq])
    rw [hpt, H.sqrt_neckPoint _ ht.1.le]
    exact hR hta
  have h1 := hneck (Real.smoothTransition ((t - 1) / (d - 2)) * x j) t ht.1.le
  rw [← hpt] at h1
  rcases hlines hp' hz' with ⟨r, hr, hr'⟩ | ⟨t', ht', hpt'⟩
  · refine ((haxis hr).not_gt ?_).elim
    rw [← hr', h1, H.sqrt_neckPoint _ ht.1.le]
    exact hR ht.1
  · rw [Function.update_self] at hpt'
    exact (hturn.neckPoint_ne H hd (x j) ⟨by linarith, by linarith [ht.2]⟩ ht'.1.le
      (h1.symm.trans hpt')).elim

end AlignedField

end SeibergWitten.HeegaardPlug
