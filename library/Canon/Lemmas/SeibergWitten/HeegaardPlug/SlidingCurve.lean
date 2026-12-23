/-
The surface of the lines of a static field, one of which slides in a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpeedCurve

/-!
# The surface of lines that slide

The still lines of a static field lead points of the curves to the handles. A slide moves one of
them in the neck of a handle. The surface of the moving lines is a holomorphic curve for the field
that belongs to the speed of the slide.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.neck_mem_stillLines`: the still lines in the neck.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.isMovingCurve`: **the surface of the lines.**
-/

open Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The points of a neck in the plane of the handle. -/
theorem Handle.norm_neckPoint_ofReal (H : Handle w d) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖neckPoint w H.radius (r, t)‖ = H.radius t := by
  refine (sq_eq_sq₀ (norm_nonneg _) (H.radius_pos ht).le).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, neckPoint_sq_add_sq]
  simp [neckPoint_eq]

namespace AlignedField

variable {N : AlignedField F A H P ν ε δ μ B} {y : SymmetricProductSpace S g}
  {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g}

/-- The still lines in the neck of a handle. -/
theorem neck_mem_stillLines (hμ : 0 < μ) (hB : H.radius d < B) {t : ℝ} (ht : t ∈ Ioo 0 d) :
    N.neck j ((x j * Real.smoothTransition ((t - 1) / (d - 2)) : ℝ), t) ∈ N.stillLines y x := by
  have h1 := N.lt_delay j
  have h2 : 0 ≤ N.delay j - μ * t := by nlinarith [ht.2]
  have h3 : 2 - 16 * (N.delay j - μ * t) / μ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hμ]
    nlinarith [ht.2]
  refine .inl (.inr ⟨j, N.delay j - μ * t, ⟨h2, by nlinarith [mul_pos hμ ht.1]⟩, ?_⟩)
  have h4 : (N.guide j fun _ => x j).curve (0, N.delay j - μ * t) =
      (x j * Real.smoothTransition ((t - 1) / (d - 2)) : ℝ) := by
    simp [guide, edgeGuide, edgeCurve, Real.smoothTransition.zero_of_nonpos h3, hμ.ne', mul_comm]
  refine (congrArg (fun z => N.line j (z, N.delay j - μ * t)) h4).trans ?_
  simpa [neck] using N.line_eq_handle j (x j * Real.smoothTransition ((t - 1) / (d - 2)) : ℝ) t ht.1
    (by simpa using pow_pos (H.stretch_pos t) 2) (mem_ball_zero_iff.2
      ((H.norm_neckPoint_ofReal _ ht.1.le).trans_lt ((H.strictMono_radius ht.2).trans hB)))

/-- The still lines in the neck of a handle, at a given distance from the axis. -/
theorem eq_neck_of_mem_stillLines (hμ : 0 < μ) (hδ : 0 < δ) (hB : H.radius 0 < B)
    (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B)
    {t : ℝ} (ht : t ∈ Ioo 0 d) (hpt : √(p 0 ^ 2 + p 1 ^ 2) = H.radius t)
    (h : N.handle j p ∈ N.stillLines y x) : N.handle j p =
      N.neck j ((x j * Real.smoothTransition ((t - 1) / (d - 2)) : ℝ), t) := by
  obtain ⟨r, hr, rfl⟩ | ⟨t', ht', rfl⟩ :=
    eq_of_mem_stillLines hμ hδ hB hε hF hline hp ht.2 hpt.le h
  · have h1 : √(r ^ 2) = H.radius t := by simpa [spacePoint] using hpt
    rw [Real.sqrt_sq hr.1] at h1
    exact absurd (H.strictMono_radius ht.1) (h1 ▸ hr.2).not_gt
  · rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos ht'.1.le).le] at hpt
    rw [H.strictMono_radius.injective hpt, mul_comm]
    rfl

variable {E : Slide} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o} {G : ExactField o} {s₁ : ℝ}

/-- The line that slides. -/
theorem IsSlide.apply_neck (hK : N.IsSlide j E Θ K) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 d) :
    Θ s (N.neck j (0 + E.curve (0, t), t)) = N.neck j (E.curve (s, t), t) := by
  obtain ⟨r, hr, -, h1⟩ := hK.exists_pos
  obtain ⟨⟨v, hv, h2⟩, -⟩ := h1 s (0 + E.curve (0, t)) t ht (by simpa)
  rw [h2, hv (by simp)]
  exact congrArg (N.neck j) (Prod.ext (Complex.ext (by simp) (by simp)) rfl)

/-- The line that slides, near its points in the neck. -/
private theorem IsSlide.eventually_apply_mem_iff (hK : N.IsSlide j E Θ K)
    (hKG : N.IsStillAt j E K y x G s₁) (hμ : 0 < μ) (hδ : 0 < δ) (hB : H.radius d < B)
    (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {t : ℝ} (ht : t ∈ Ioo 0 d) {s : ℝ} (hs : 0 < s)
    (hst : s ≤ min t (d - t)) :
    ∀ᶠ z in 𝓝 (N.neck j (0 + E.curve (0, t), t)), Θ s₁ z ∈ N.stillLines y x ↔
      ∃ t', |t' - t| < s ∧ N.neck j (0 + E.curve (0, t'), t') = z := by
  have hs' {t' : ℝ} (h : |t' - t| < s) : t' ∈ Ioo 0 d := by
    have h1 := abs_lt.1 (h.trans_le hst)
    exact ⟨by linarith [min_le_left t (d - t)], by linarith [min_le_right t (d - t)]⟩
  have h1 : neckPoint w H.radius (E.curve (s₁, t), t) ∈ ball 0 B := mem_ball_zero_iff.2
    ((H.norm_neckPoint_ofReal _ ht.1.le).trans_lt ((H.strictMono_radius ht.2).trans hB))
  have h1' := (N.isScaled j).source_eq.ge h1
  have h2 := hK.apply_neck s₁ ht ▸ (Θ s₁).continuous.tendsto (N.neck j (0 + E.curve (0, t), t))
  have h3 := ((N.handle j).tendsto_symm h1').comp h2
  have h4 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2) := by fun_prop
  have h5 : √(neckPoint w H.radius (E.curve (s₁, t), t) 0 ^ 2 +
      neckPoint w H.radius (E.curve (s₁, t), t) 1 ^ 2) ∈
        Ioo (H.radius (t - s)) (H.radius (t + s)) := by
    rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos ht.1.le).le]
    exact ⟨H.strictMono_radius (by linarith), H.strictMono_radius (by linarith)⟩
  filter_upwards [h2.eventually ((N.handle j).open_target.mem_nhds ((N.handle j).map_source h1')),
    h3.eventually (isOpen_ball.mem_nhds h1),
    h3.eventually ((isOpen_Ioo.preimage h4).mem_nhds h5)] with z h6 h7 h8
  refine ⟨fun hz => ?_, fun ⟨t', ht', hz⟩ => ?_⟩
  · obtain ⟨t', ht', h9⟩ := intermediate_value_Ioo (by linarith)
      H.contDiff_radius.continuous.continuousOn h8
    have h10 : |t' - t| < s := abs_lt.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    rw [Function.comp_apply] at h7 h9
    have h11 := (N.handle j).right_inv h6
    have h12 := eq_neck_of_mem_stillLines hμ hδ ((H.strictMono_radius (ht.1.trans ht.2)).trans hB)
      hε hF hline h7 (hs' h10) h9.symm (h11.symm ▸ hz)
    refine ⟨t', h10, (Θ s₁).injective ((hK.apply_neck s₁ (hs' h10)).trans ?_)⟩
    exact (hKG.neck_eq t' (hs' h10)).trans (h12.symm.trans h11)
  · rw [← hz, hK.apply_neck s₁ (hs' ht'), hKG.neck_eq t' (hs' ht')]
    exact neck_mem_stillLines hμ hB (hs' ht')

/-- **The surface of lines that slide** is a holomorphic curve. -/
theorem IsSlide.isMovingCurve [T2Space M] [CompactSpace M] (hK : N.IsSlide j E Θ K)
    (hKG : N.IsStillAt j E K y x G s₁) (hμ : 0 < μ) (hδ : 0 < δ) (hB : H.radius d + 1 ≤ B)
    (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) (hG : G.frame = N.frame)
    (hS : IsMovingCurve (fun _ => G) N.offAxes (univ ×ˢ N.stillLines y x)) {n : ℂ × ℝ → M}
    (hn : n = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ}
    (hζ : ζ ∈ Ioc 0 1) (hnN : MapsTo n (lineBox E.first E.last ζ) (N.handle j).target)
    (hZ : IsSlidingLine K Θ Z n E.first E.last ζ) {Γ : ℝ → ℝ → ExactField o}
    (hΓ : IsSpeedFamily K Θ Z n E.first E.last ζ Γ) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsMovingCurve (fun t => Γ (c t) (deriv c t)) N.offAxes
      {p | p.2 ∈ (fun z => Θ (c p.1) ((Θ s₁).symm z)) '' N.stillLines y x} := by
  obtain ⟨h1, h2⟩ :=
    hK.isMovingCurve_or hμ hδ hε hB hF hline hG hKG hS hn hζ hnN hZ hΓ hc.continuous
  have h3 (t : ℝ) : (fun z => Θ (c t) ((Θ s₁).symm z)) '' N.stillLines y x =
      Θ (c t) '' (Θ s₁ ⁻¹' N.stillLines y x) :=
    (image_image _ _ _).symm.trans (congrArg _ ((Θ s₁).toEquiv.image_symm_eq_preimage _))
  simp only [h3] at h1 h2 ⊢
  have h4 (p : ℝ × M) (hp : p ∈ {p : ℝ × M | p.2 ∈ Θ (c p.1) '' (Θ s₁ ⁻¹' N.stillLines y x)} ∩
      N.offAxes) := (h2 p hp).elim (fun ⟨t, ht, hpt⟩ => by
    have ht' : t ∈ Ioo 0 d := ⟨by linarith [ht.1, hK.isFlat.one_le, hζ.2],
      by linarith [ht.2, hK.isFlat.le_sub, hζ.2]⟩
    subst hn
    obtain ⟨t₀, z⟩ := p
    obtain rfl : z = Θ (c t₀) (N.neck j (0 + E.curve (0, t), t)) := hpt
    exact ⟨hΓ.isCurveAt hZ hc ht hζ.1 (lt_min ht'.1 (sub_pos.2 ht'.2)) fun s hs =>
      hK.eventually_apply_mem_iff hKG hμ hδ (by linarith) hε hF hline ht' hs,
        hΓ.dotProduct_self_eq_one hZ hc ht⟩) id
  exact ⟨h1, fun p hp => (h4 p hp).1, fun p hp => (h4 p hp).2.1, fun p hp => (h4 p hp).2.2⟩

end AlignedField

end SeibergWitten.HeegaardPlug
