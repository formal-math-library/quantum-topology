/-
Where the strips of lines that slide are.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DisjointStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideRigid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCover
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripAxis
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales

/-!
# Where the strips of a slide are

The lines of a generator consist of strips that do not move, and a slide moves a part of one of
them. The moved strips cover the surface of the slide, up to the places near the zeros of the field
where they end, and they are far from the short orbit.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillStrip.notMem_closedBall`: between its barriers a
  still strip is far from the zeros.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsSliding.mem_surface`: **where the
  strips of a slide are.**
-/

open Complex HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface
open SymmetricProductSpace
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {K κ α : ℝ}

/-- The closed pages do not meet the handles. -/
theorem page_notMem_target (N : AlignedField F A H P ν ε δ μ B) (hε : ε < 1 / 2)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) {p : S} {t : ℝ}
    (hp : (p, t) ∈ F.page.source) (ht : t ∈ Icc (1 + ε) (2 - ε)) (k : Fin g ⊕ Fin g) :
    F.page (p, t) ∉ (N.handle k).target := by
  intro h
  rw [← closure_Ioo (by linarith)] at ht
  obtain ⟨t', h1, h2⟩ := mem_closure_iff.1 ht _ ((F.page.isOpen_inter_preimage
    (N.handle k).open_target).preimage (Continuous.prodMk_right p)) ⟨hp, h⟩
  exact hF _ h1.1 h2 (N.handle_subset k h1.2)

/-- Between its barriers a still strip does not meet the balls in which the barriers end. -/
theorem IsStillStrip.notMem_closedBall {v : M → Fin 3 → ℝ} {a₀ b₁ : ℝ} {i i' : Fin g} {u : ℂ}
    {F₁ : ℂ → ℝ × M} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R : Set ℝ} {m c' : ℂ → ℝ} {A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ}
    {y₀ y₁ y₂ y₃ : ℝ}
    (h : N.IsStillStrip v y x a₀ b₁ i i' K κ α u F₁ E R m c' A₁ A₁' Q y₀ y₁ y₂ y₃) (hμ : 0 < μ)
    (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4)) (hB : H.radius 0 < B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hP : P (.inl i) (x (.inl i)) ≠ c.symm 0) {Γ : Fin g ⊕ Fin g → EdgeAxis w d}
    (hΓ : ∀ k, StrictMono (Γ k).point ∧ (Γ k).point 0 = H.radius 0) {u' : Fin g ⊕ Fin g → ℂ}
    {p q : Fin g ⊕ Fin g → ℝ} (hpq : ∀ k, p k ≤ q k)
    (hA : ∀ k, k = .inl i ∨ k = .inr i' → N.FollowsAxis (Γ k) k (u' k) (p k) F₁ E m c') {r : ℝ}
    (hr : r ≤ H.radius 0) (hq : ∀ k, (Γ k).point ((N.delay k + (1 - 2 * ε) * q k) / μ) = r) {z : ℂ}
    (hz : z.re ∈ Ioo (q (.inr i')) (1 - q (.inl i))) (k : Fin g ⊕ Fin g) :
    (F₁ z).2 ∉ N.handle k '' closedBall 0 r := by
  have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
  -- behind the edges
  have key (j : Fin g ⊕ Fin g) (hj : j = .inl i ∨ j = .inr i')
      (hz0 : (edgeCoord (zeroSign j) z).re ≤ 0) (hzq : q j < (edgeCoord (zeroSign j) z).re) :
      (F₁ z).2 ∉ N.handle k '' closedBall 0 r := by
    obtain ht | ht := le_or_gt (N.neckTime j z) 0
    · rw [(hA j hj z ((hpq j).trans_lt hzq) ht).1]
      refine N.axis_notMem j ?_ ?_ k
      · rw [← hq j]
        refine (hΓ j).1 ?_
        rw [neckTime]
        gcongr
      · exact (((hΓ j).1.monotone ht).trans_eq (hΓ j).2).trans_lt hB
    · obtain ⟨p', hp', h1, -⟩ := h.exists_line_eq hμ hδ hε hj hz0 ht
      exact h1 ▸ N.line_notMem_closedBall hp' hr hB k
  obtain h0 | h0 := le_or_gt z.re 0
  · refine key (.inr i') (.inr rfl) ?_ ?_ <;>
    · simp only [edgeCoord, zeroSign, Sum.elim_inr]
      linarith [hz.1]
  obtain h1 | h1 := le_or_gt 1 z.re
  · refine key (.inl i) (.inl rfl) ?_ ?_ <;>
    · simp only [edgeCoord, zeroSign, Sum.elim_inl]
      linarith [hz.2]
  -- in the page
  obtain ⟨t, h2, h3, h4⟩ := h.exists_page_eq hε hP ⟨h0.le, h1.le⟩
  rintro ⟨p', hp', h5⟩
  refine hF _ h2 (h4 ⟨h0, h1⟩) (h3.trans h5.symm ▸ N.handle_subset k ((N.handle k).map_source ?_))
  rw [(N.isScaled k).source_eq]
  exact closedBall_subset_ball (hr.trans_lt hB) hp'

/-- A slide does not move points into the balls about the zeros. -/
theorem IsSlide.apply_notMem_closedBall {j : Fin g ⊕ Fin g} {E : Slide}
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Kf : ℝ → ExactField o} (hK : N.IsSlide j E Θ Kf)
    (hB : H.radius d + 1 ≤ B) {r : ℝ} (hr : r ≤ H.radius 0) {z : M}
    (hz : ∀ k, z ∉ N.handle k '' closedBall 0 r) (s s' : ℝ) (k : Fin g ⊕ Fin g) :
    Θ s ((Θ s').symm z) ∉ N.handle k '' closedBall 0 r := by
  obtain ⟨-, h1⟩ | ⟨-, p, hp, h1⟩ := hK.apply_eq_or s s' z
  · exact h1.symm ▸ hz k
  rw [← h1]
  rintro ⟨p', hp', h2⟩
  have hE := hK.isFlat
  have h3 : H.radius 0 < H.radius E.first := H.strictMono_radius (by linarith [hE.one_le])
  have h4 : H.radius E.first < H.radius d := H.strictMono_radius (by linarith [hE.lt, hE.le_sub])
  have h5 : p ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ hE.part_subset hB hp
  have h6 : p' ∈ (N.handle k).source := (N.isScaled k).source_eq ▸
    closedBall_subset_ball (by linarith) hp'
  obtain rfl : k = j := by
    by_contra hkj
    exact disjoint_left.1 (N.disjoint hkj) (.inl ((N.handle k).map_source h6))
      (.inl (h2 ▸ (N.handle j).map_source h5))
  obtain rfl := (N.handle k).injOn h6 h5 h2
  have h7 : √(p' 0 ^ 2 + p' 1 ^ 2) ≤ ‖p'‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (p' 2)]
  linarith [hp.1.1, mem_closedBall_zero_iff.1 hp']

section Surface

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [RiemannSurface S]
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k : ℕ} {δ₁ η₁ : ℝ}

/-- **Where the strips of a slide are.** They belong to the surface of the slide, and they cover it
off the balls in which they end. They are far from the short orbit. Between the barriers they do not
meet the balls in which these end, and between the axes they do not meet the handles inside of the
first sphere. Over the pages nothing moves. -/
theorem SolvableSurface.IsSliding.mem_surface
    {R : N.SolvableSurface he u G₁ G₂ k k 0 δ₁ η₁} {Γ : ℝ → ℝ → ExactField o}
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {c' : ℝ → ℝ} {s₁ K₂ : ℝ} (hR : R.IsSliding Γ Θ c' s₁ y x K₂)
    {j : Fin g ⊕ Fin g} {E : Slide} {Kf : ℝ → ExactField o} (hK : N.IsSlide j E Θ Kf)
    {s : FineScale w d} (hs : 156 ≤ s.room) {a' b' : ℝ} (hH : s.handle.IsRaised H a' b')
    (hw : 0 < w) (hd : 2 < d) (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4))
    (hB : H.radius d + 1 ≤ B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hwind : ∀ j, ∀ y ∈ (N.handle j).target, ‖F.winding y‖ = 1)
    (hy : ∀ q, q ∈ points y ↔ ∃ i, q = P (.inl i) (x (.inl i)))
    (hP : ∀ i, P (.inl i) (x (.inl i)) ≠ c.symm 0) {v : M → Fin 3 → ℝ} {τ : Fin g ≃ Fin g}
    {u₁ : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M} {E₁ : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R₁ : Fin g → Set ℝ}
    {m c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}
    (hS : ∀ i, N.IsStillStrip v y x (s.start + s.room / 2 + 3 / 2) s.right i (τ i) K κ α (u₁ i)
      (F₁ i) (E₁ i) (R₁ i) (m i) (c₁ i) (A₁ i) (A₁' i) (Q i) (N.rayPlace s s.right (.inr (τ i)))
      (N.rayPlace s s.strip (.inr (τ i))) (N.rayPlace s s.strip (.inl i))
      (N.rayPlace s s.right (.inl i)))
    (hA : ∀ i k, k = .inl i ∨ k = .inr (τ i) → N.FollowsAxis (s.axis o ι a b c T L k) k
      (k.elim (fun _ => u₁ i) fun _ => 1) (N.rayPlace s s.strip k - 8 * μ) (F₁ i) (E₁ i) (m i)
      (c₁ i)) :
    let F₂ (i : Fin g) (z : ℂ) : ℝ × M := ((F₁ i z).1, Θ (c' (F₁ i z).1) ((Θ s₁).symm (F₁ i z).2))
    (∀ i z, z.re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i)) - 8 * μ)
        (1 - N.rayPlace s s.strip (.inl i) + 8 * μ) →
      F₂ i z ∈ R.surface ∧ (F₂ i z).1 = (1 - 2 * ε) * z.im ∧ ‖F.winding (F₂ i z).2‖ = 1 ∧
        ∀ j, (F₂ i z).2 ∉ N.handle j '' closedBall 0 (s.start + s.room / 2 + 3 / 2)) ∧
    (∀ i z, z.re ∈ Ioo (N.rayPlace s s.right (.inr (τ i))) (1 - N.rayPlace s s.right (.inl i)) →
      ∀ j, (F₂ i z).2 ∉ N.handle j '' closedBall 0 s.right) ∧
    (∀ i z, z.re ∈ Ioo (N.axisPlace 0 (.inr (τ i))) (1 - N.axisPlace 0 (.inl i)) →
      ∀ j, (F₂ i z).2 ∉ N.handle j '' closedBall 0 (H.radius 0)) ∧
    (∀ p ∈ R.surface, (∀ j, p.2 ∉ N.handle j '' closedBall 0 s.strip) →
      ∃ i z, z.re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i))) (1 - N.rayPlace s s.strip (.inl i)) ∧
        F₂ i z = p) ∧
    ∀ i z, z.re ∈ Icc 0 1 → F₂ i z = F₁ i z := by
  intro F₂
  have h0 := s.hasLongRay
  have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hstart : s.start + s.room / 2 + 3 / 2 < s.strip := by
    rw [FineScale.strip]
    linarith
  have hstrip : s.strip < s.right := by
    rw [FineScale.strip]
    linarith [h0.add_le, h0.lt]
  have hright : s.right < H.radius 0 := by
    linarith [h0.add_le_tubeLength, hH.tubeLength_eq, H.tubeLength_le_core, H.le_radius 0 le_rfl]
  have hB0 : H.radius 0 < B := by linarith [H.strictMono_radius (show 0 < d by linarith)]
  -- the places on the axes
  have hax := (s.isCommon_axis hs hw hd o ι a b c T L).2
  have hΓ (k : Fin g ⊕ Fin g) : StrictMono (s.axis o ι a b c T L k).point ∧
      (s.axis o ι a b c T L k).point 0 = H.radius 0 :=
    ⟨(hax k).strictMono, (hax k).point_zero.trans (congrFun hH.radius_eq 0).symm⟩
  have hq {r : ℝ} (hr : r ≤ s.right) (k : Fin g ⊕ Fin g) :=
    N.point_rayPlace s hs hw hd (by linarith) hμ.ne' (r := r)
      (by linarith [h0.add_le_tubeLength]) k
  have hmono {r r' : ℝ} (hr : r' ≤ s.right) (h : r < r') (k : Fin g ⊕ Fin g) :
      N.rayPlace s r k < N.rayPlace s r' k := by
    have h1 := (hΓ k).1.lt_iff_lt.1 ((hq (h.le.trans hr) k).trans_lt (h.trans_eq (hq hr k).symm))
    rw [div_lt_div_iff_of_pos_right hμ] at h1
    exact lt_of_mul_lt_mul_left (by linarith) hε'.le
  have hzero (k : Fin g ⊕ Fin g) : N.delay k + (1 - 2 * ε) * N.axisPlace 0 k = 0 := by
    rw [axisPlace, mul_div_cancel₀ _ hε'.ne']
    simp
  have hneg {r : ℝ} (hr : r ≤ s.right) (k : Fin g ⊕ Fin g) :
      N.rayPlace s r k < N.axisPlace 0 k ∧ N.axisPlace 0 k < 0 := by
    have h1 := (hΓ k).1.lt_iff_lt.1 ((hq hr k).trans_lt ((hr.trans_lt hright).trans_eq
      (hΓ k).2.symm))
    rw [div_lt_iff₀ hμ, zero_mul, ← hzero k] at h1
    refine ⟨lt_of_mul_lt_mul_left (by linarith) hε'.le, ?_⟩
    by_contra h2
    nlinarith [N.delay_pos hμ (by linarith) k, hzero k]
  have hmove {i : Fin g} {z : ℂ} {r : ℝ} (hr : r ≤ H.radius 0)
      (h : ∀ k, (F₁ i z).2 ∉ N.handle k '' closedBall 0 r) (k : Fin g ⊕ Fin g) :
      (F₂ i z).2 ∉ N.handle k '' closedBall 0 r := hK.apply_notMem_closedBall hB hr h _ _ k
  refine ⟨fun i z hz => ?_,
    fun i z hz => hmove hright.le ((hS i).notMem_closedBall hμ hδ hε hB0 hF (hP i) hΓ
      (fun k => by linarith [hmono le_rfl hstrip k]) (hA i) hright.le (hq le_rfl) hz),
    fun i z hz => hmove le_rfl ((hS i).notMem_closedBall hμ hδ hε hB0 hF (hP i) hΓ
      (fun k => by linarith [(hneg hstrip.le k).1]) (hA i) le_rfl
      (fun k => by rw [hzero, zero_div, (hΓ k).2]) hz), fun p hp hpj => ?_, fun i z hz => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := (hS i).mem_stillLines z hz
    refine ⟨?_, h1, ?_, hmove (by linarith) h4⟩
    · rw [hR.surface_eq]
      exact ⟨_, h2, rfl⟩
    · obtain ⟨-, h5⟩ | ⟨-, q, hq, h5⟩ := hK.apply_eq_or (c' (F₁ i z).1) s₁ (F₁ i z).2
      · exact (congrArg (fun y => ‖F.winding y‖) h5).trans h3
      · exact hwind j _ (mem_of_eq_of_mem h5.symm ((N.handle j).map_source
          ((N.isScaled j).source_eq ▸ hK.isFlat.part_subset hB hq)))
  · rw [hR.surface_eq] at hp
    obtain ⟨z, hz, hzp⟩ := hp
    dsimp only at hzp
    obtain ⟨k, r, hr, rfl⟩ | ⟨i, ζ, hζ, h1⟩ := exists_eq_of_mem_stillLines_of_strips hμ
      (by linarith) hε τ.surjective hy hS hz p.1
    · -- on the axes nothing moves
      have h1 := (hK.apply_eq_or (c' p.1) s₁ _).elim And.right fun h =>
        (hK.axis_notMem (by linarith) hB k ⟨hr.1, hr.2.trans hright.le⟩ h.1).elim
      rw [h1] at hzp
      have h2 : s.strip < r := by
        by_contra h2
        refine hpj k ⟨_, ?_, hzp⟩
        have h3 := norm_spacePoint_sq ((r : ℂ), 0)
        simp only [norm_real, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero] at h3
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg (spacePoint ((r : ℂ), 0)), hr.1]
      obtain ⟨i, hi⟩ : ∃ i, k = .inl i ∨ k = .inr (τ i) := by
        rcases k with i | i
        exacts [⟨i, .inl rfl⟩, ⟨τ.symm i, .inr (by simp)⟩]
      set ζ := edgeCoord (zeroSign k) ⟨N.rayPlace s r k, p.1 / (1 - 2 * ε)⟩ with hζ
      have h3 : edgeCoord (zeroSign k) ζ = ⟨N.rayPlace s r k, p.1 / (1 - 2 * ε)⟩ :=
        edgeCoord_edgeCoord (by rcases hi with rfl | rfl <;> simp [zeroSign]) _
      have h4 := hq hr.2 k
      have h5 := hA i k hi ζ
      rw [neckTime, h3] at h5
      have h6 := (h5 (by linarith [hmono hr.2 h2 k]) ((hΓ k).1.le_iff_le.1 (by
        rw [h4, (hΓ k).2]
        exact hr.2.trans hright.le))).1
      simp only [h4] at h6
      refine ⟨i, ζ, ?_, ?_⟩
      · have h7 (k) := (hneg hr.2 k).1.trans (hneg hr.2 k).2
        have h8 (k) := hmono hr.2 h2 k
        rcases hi with rfl | rfl <;>
          simp only [hζ, edgeCoord, zeroSign, Sum.elim_inl, Sum.elim_inr] <;> constructor <;>
          linarith [h7 (.inl i), h7 (.inr (τ i)), h8 (.inl i), h8 (.inr (τ i))]
      · have h7 : (1 - 2 * ε) * ζ.im = p.1 := mul_div_cancel₀ _ hε'.ne'
        simp only [F₂, h6, h7, h1]
        exact Prod.ext rfl hzp
    · refine ⟨i, ζ, ⟨(hmono le_rfl hstrip _).trans hζ.1, hζ.2.trans ?_⟩, ?_⟩
      · linarith [hmono le_rfl hstrip (.inl i)]
      · simp only [F₂, h1]
        exact Prod.ext rfl hzp
  · obtain ⟨-, h1⟩ | ⟨⟨q, hq', h1⟩, -⟩ := hK.apply_eq_or (c' (F₁ i z).1) s₁ (F₁ i z).2
    · exact Prod.ext rfl h1
    have h2 := mul_nonneg hε'.le hz.1
    have h3 := mul_le_of_le_one_right hε'.le hz.2
    have h4 : F.page (P (.inl i) (x (.inl i)), 2 - (ε + (1 - 2 * ε) * z.re)) = (F₁ i z).2 := by
      rw [(hS i).page z hz]
      refine congrArg (fun t : ℝ => F.page (P (.inl i) (x (.inl i)), 2 - t)) ?_
      simp
    refine (N.page_notMem_target (by linarith) hF (PlugField.mem_page_source_of_mem_Ioo (hP i)
      ⟨by simp only; linarith [hε.1], by simp only; linarith [hε.1]⟩) ⟨by linarith, by linarith⟩ j
      (h4.trans h1.symm ▸ (N.handle j).map_source ?_)).elim
    exact (N.isScaled j).source_eq ▸ hK.isFlat.part_subset hB hq'

end Surface

end SeibergWitten.HeegaardPlug.AlignedField
