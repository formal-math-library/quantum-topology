/-
How often solutions near a surface turn about the short orbit at late times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantMiddle
import Canon.Lemmas.SeibergWitten.MovingPath.LocalPhases
import Canon.Lemmas.SeibergWitten.MovingPath.NearLimit
import Canon.Lemmas.SeibergWitten.VortexEnd.LimitZeros
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtRest

/-!
# Winding numbers at the ends

Solutions near a surface run from one generator of a Heegaard diagram to another. Their winding
numbers about the short orbit at early and late times are those of the generators.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.eventually_hasWinding`
-/

open Complex EmbeddedContact.Ends Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace
open Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (HaveBoundsOver exists_le_dist fieldDirection)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε E μ' : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o} {y : SymmetricProductSpace S g}
  {l : ℕ} {s : M → ℍ[ℝ]}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡 3) x} {J Λ : Type*} [Finite J] [Subsingleton Λ]
  {N : StillSet he u J} {v : ℝ → M → Fin 3 → ℝ} {μ : ℝ → M → ℝ} {Q : Λ → LinearTube e}
  {k m m' : Λ → ℕ} {ν : Λ → ℝ} {V : Set M} {Z : Set (ℝ × M)} {p : (i : Λ) → Fin (m i) → ℂ → ℂ}
  {p' : (i : Λ) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → M → ℍ[ℝ]} {ς : ℤˣ}

/-- **The winding numbers at the ends** of solutions near a surface, from their labels. -/
theorem PlugField.IsVariant.eventually_hasWinding (hG : F.IsVariant A G E μ')
    (hD : IsPlugDiagram a b c T) (hε : F.IsFine ε)
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hs : F.IsLabelSection G (direction he u) y l s) (h : N.HasSurface v μ Q k m m' ν V Z p p' σ)
    (hN : ∀ j, (N.chart j).toFun '' closure (N.chart j).region ⊆ A)
    (hE : N.IsEndSection v μ σ (ς : ℤ) G.field s) {i : Λ} (hQ : ∀ p, Q i p = F.short p)
    (hQr : (Q i).radius ≤ F.short.radius) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {W : ℕ → ℝ → M → Fin 3 → ℝ}
    (hW : ∀ n t (p : ℝ × ℂ), ‖p.2‖ < F.short.radius → W n t (F.short p) = r n • ![1, 0, 0]) {n : ℕ}
    {κ : M → EuclideanSpace ℝ (Fin n)} (hκ : Continuous κ) (hκ' : Function.Injective κ)
    {σ' : ℝ → M → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t y, ‖σ' t y‖ < δ →
      ∃ q : ℝ × M, dist (t, κ y) (q.1, κ q.2) ≤ η ∧ (q ∈ N.surface V Z ∨
        q.2 ∈ N.domain ∧ N.field q.2 = 0 ∨ ∃ i s, k i ≠ 0 ∧ Q i (s, 0) = q.2)) {O : Set M}
    (hO : F.short.image F.short.radius ⊆ O) {E' : ℝ} {X : Type*}
    {z : X → ℕ → ℝ → MonopoleFloer.Field M} {j : X} (hz : HasZeroLimitOver he u O E' r W σ' (z j))
    (hz' : HaveBoundsOver he u r W (N.unitField v) (O ∩ {y | y ∈ N.domain → N.field y ≠ 0}) z)
    (hl : ∀ᶠ n in atTop, ∃ᶠ t : ℝ in atTop, ∃ x, F.HasLabel (direction he u) ε y l x ∧
      ∀ y, ‖(√(r n))⁻¹ • (z j n ((ς : ℤ) * t)).2 y - x.2 y‖ ≤ 1 / 16) :
    ∀ᶠ n in atTop, ∃ᶠ t : ℝ in atTop, HasWinding (fun x => tubeSection he u (Q i) (ν i)
      (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) (((ς : ℤ) * t : ℝ),
        ((Q i).radius / 2 : ℝ) * exp (2 * Real.pi * x * I))) 1 l := by
  have hr0 := (Q i).radius_pos
  have hF0 := F.short.radius_pos
  -- the discs across the short orbit
  have hdisc := hε.isLabelDisc_short (y := y) (fun p hp => mem_circleSet_of_mem_points hy hp) hD
  let B : Set M := (fun w : ℂ => F.short (0, w)) ''
    {w | (Q i).radius / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ F.short.radius / 2}
  have hBA {y : M} (hy : y ∈ B) : y ∉ A := fun h1 => by
    obtain ⟨w, hw, rfl⟩ := hy
    exact disjoint_left.1 hG.disjoint h1 (.inr ⟨(0, w), hw.2, rfl⟩)
  have hBc : IsCompact B := by
    refine ((isCompact_closedBall 0 (F.short.radius / 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm
        continuous_const)) fun w hw => mem_closedBall_zero_iff.2 hw.2).image_of_continuousOn
          (F.short.contMDiffOn.continuousOn.comp (by fun_prop) fun w hw => ?_)
    exact (hw.2.trans_lt (half_lt_self hF0) : ‖w‖ < F.short.radius)
  have hBs {y : M} (hy : y ∈ B) : s y ≠ 0 := fun h1 => by
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨ζ, rfl⟩ : ∃ ζ : ℂ, F.short.radius / 2 * ζ = w :=
      ⟨w / (F.short.radius / 2), mul_div_cancel₀ _ (by simpa using hF0.ne')⟩
    have h2 : ‖(F.short.radius / 2 * ζ : ℂ)‖ = F.short.radius / 2 * ‖ζ‖ := by
      rw [norm_mul, norm_div, norm_real, norm_ofNat, Real.norm_of_nonneg hF0.le]
    have h3 : ‖ζ‖ ≤ 1 := by
      have := hw.2
      rw [h2] at this
      exact le_of_mul_le_mul_left (this.trans_eq (mul_one _).symm) (half_pos hF0)
    have h4 : ζ ≠ 0 := fun h4 => by
      have := hw.1
      rw [h4, mul_zero, norm_zero] at this
      linarith
    obtain h5 | ⟨p, hp, t, ht, h5⟩ := hs.winding_eq_zero_or _ (hdisc.mem_screen ζ h3) h1
    · exact hdisc.winding_ne_zero ζ h3 h4 h5
    · exact hdisc.ne_page ζ h3 h4 p hp t ht h5
  have hBO : B ⊆ N.offZeros Q := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨fun h1 h2 => ?_, fun i' t h1 => ?_⟩
    · have h3 := (hG.eventually_eq (x := F.short (0, w))
        (.inr ⟨(0, w), hw.2, rfl⟩)).self_of_nhds.2.2.2
      rw [← hE.field_eq _ h1, h2] at h3
      simp at h3
    · rw [Subsingleton.elim i' i, hQ] at h1
      have h2 := ((F.short.eq_iff (t, 0) (0, w) (by simpa using hF0) (by
        simpa using hw.2.trans_lt (half_lt_self hF0))).1 h1).1
      have h3 := hw.1
      rw [← show (0 : ℂ) = w from h2, norm_zero] at h3
      linarith
  -- the surface at late times
  obtain ⟨t₁, ht₁, U, hU, hBU⟩ := mem_prod_iff.1 (hBc.mem_prod_nhdsSet_of_forall fun y hy =>
    hE.eventually_notMem_surface h (hBs hy) fun j hj => hBA hy (hN j hj))
  obtain ⟨S₀, hS₀⟩ := mem_atTop_sets.1 ht₁
  obtain ⟨U', hU', hBU', hUU'⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨c₁, hc₁, h1⟩ := exists_le_dist hκ hκ' hBc.isClosed hU'.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hBU')
  obtain ⟨c₂, hc₂, h2⟩ := exists_le_dist hκ hκ' hBc.isClosed N.isOpen_offZeros.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hBO)
  obtain ⟨δ, hδ, h3⟩ := hσ (min (min (c₁ / 2) (c₂ / 2)) 1) (by positivity)
  have hBO' : B ⊆ O ∩ {y | y ∈ N.domain → N.field y ≠ 0} := fun y hy => ⟨by
    obtain ⟨w, hw, rfl⟩ := hy
    exact hO ⟨(0, w), hw.2.trans_lt (half_lt_self hF0), rfl⟩, (hBO hy).1⟩
  filter_upwards [hz'.eventually_norm_lt hn hr (hz.mono inter_subset_left) hBc hBO' hδ,
    hr.eventually_gt_atTop 0, hl, hz.eventually_flow] with n h4 hrn hln hzn
  refine (hln.and_eventually (eventually_ge_atTop (S₀ + 1))).mono fun t ⟨⟨_, ht, ht'⟩, htS⟩ => ?_
  have h0 (w : ℂ) (hw₁ : (Q i).radius / 2 ≤ ‖w‖) (hw₂ : ‖w‖ ≤ F.short.radius / 2) :
      3 / 4 ≤ ‖alphaPart ![1, 0, 0] (direction he u (F.short (0, w)))
        ((√(r n))⁻¹ • (z j n ((ς : ℤ) * t)).2 (F.short (0, w)))‖ ^ 2 := by
    by_contra! h5
    have hB : F.short (0, w) ∈ B := ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
    have hw := hW n ((ς : ℤ) * t) (0, w) (hw₂.trans_lt (half_lt_self hF0))
    have h6 : √(W n ((ς : ℤ) * t) (F.short (0, w)) ⬝ᵥ W n ((ς : ℤ) * t) (F.short (0, w))) =
        r n := by
      rw [hw]
      simp [dotProduct, Fin.sum_univ_three, hrn.le]
    have h7 : 4 * ‖MovingPath.alphaField he u (fieldDirection (W n)) (z j n) ((ς : ℤ) * t)
        (F.short (0, w))‖ ^ 2 ≤ 3 * r n := by
      rw [MovingPath.alphaField, fieldDirection, h6, hw, inv_smul_smul₀ hrn.ne']
      rw [alphaPart, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm, ← alphaPart,
        norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt hrn.le, inv_mul_lt_iff₀ hrn] at h5
      linarith
    obtain ⟨q, h8, h9⟩ := h3 _ _ (h4 ((ς : ℤ) * t) _ hB (h6 ▸ h7))
    rw [Prod.dist_eq, max_le_iff, le_min_iff, le_min_iff, le_min_iff, le_min_iff] at h8
    rcases h9 with h9 | h9
    · have h10 : q.2 ∈ U' := by_contra fun h10 => by
        linarith [h1 _ hB q.2 h10, h8.2.1.1]
      have h11 : ((ς : ℤ) : ℝ) * ((ς : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
      have h12 : S₀ ≤ (ς : ℤ) * q.1 := by
        have h13 := abs_le.1 ((Real.dist_eq _ _).symm.trans_le h8.1.2)
        rcases Int.units_eq_one_or ς with rfl | rfl <;> simp at h13 ⊢ <;> linarith
      have h13 := hBU (mk_mem_prod (hS₀ _ h12) (hUU' h10))
      rw [mem_ofPred_eq, ← mul_assoc, h11, one_mul] at h13
      exact h13 h9
    · have h10 : q.2 ∉ N.offZeros Q := by
        rintro ⟨h10, h11⟩
        rcases h9 with h9 | ⟨i, s, -, h9⟩
        · exact h10 h9.1 h9.2
        · exact h11 i s h9
      linarith [h2 _ hB q.2 h10, h8.2.1.2]
  have h5 := PlugField.HasLabel.hasWinding
    (x := ((z j n ((ς : ℤ) * t)).1, (√(r n))⁻¹ • (z j n ((ς : ℤ) * t)).2)) ht ht' hdir hn ⟨?_, ?_⟩
    hQ hQr (fun p hp => (h.isAdapted i 0).direction_eq p hp) h0 (ν i)
  · simpa [tubeSection, lineCoordinate, LinearTube.flatBox, alphaPath] using h5
  · exact hzn.1.1.comp (contMDiff_const.prodMk contMDiff_snd)
  · exact (contDiff_const_smul (√(r n))⁻¹).contMDiff.comp
      (hzn.1.2.comp (contMDiff_const.prodMk contMDiff_snd))

end SeibergWitten.HeegaardPlug
