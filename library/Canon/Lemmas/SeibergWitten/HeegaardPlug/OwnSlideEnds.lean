/-
The static curves at the ends of lines near a surface of strips.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HasStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCurveEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom

/-!
# The ends of lines that slide

The surface of lines that slide slowly in a neck consists of strips. If the clock of the slide rests
at an end of the time, then neither the field nor the strips move there. So the curve of the lines
near this surface has a static curve as its end.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips.exists_isEnd`: **the ends of
  lines near a surface of strips**.
-/

open Complex Filter HeegaardFloer Manifold Metric SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {s : FineScale w d} {K κ h : ℝ}
  {τ : Fin g ≃ Fin g} {v : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {B₁ : Fin g → Set ℝ} {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {Z : StripSize g} {K₁ : ℝ} {a' : Fin g → Bool → ℂ}
  {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {π₀ : ℝ × M → ℂ}
  {L₀ L₀' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {n₁ n₁' : Fin g → ℂ → ℂ} {S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ} {X : WideCurve M g} {f : ℂ → ℝ} {ε₁ : ℝ}
  {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
  {x' : Fin g ⊕ Fin g → ℝ} {ξ l : Fin g ⊕ Fin g → ℝ → ℝ} {J : Set ℝ}

/-- **The ends of lines near a surface of strips**. At late times in `J` neither the strips nor the
field move. Then the curve `X` of the lines has a static end `X₀`, and it consists of the strips at
one time `r`. -/
theorem HasStrips.exists_isEnd (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q)
    (hs : R.HasRoom s) (hF : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hμ : μ ≤ 1 / 4) (hε : ε ∈ Ico 0 (1 / 2))
    -- the frame over the pages, and the numbers
    (hK₁ : 1 ≤ K₁) (hG : IsPageFrame τ (fun i => conj (v i) / v i) (4 * Z.ℓ) K₁ a' G)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t b, G s (X.S (s, t) b) = -(I • deriv G s b))
    (hZ : N.IsStripSize s Z) (hℓ : Z.ℓ ≤ 1 / 8) (hKK : 4 * K₁ ^ 2 * K ^ 6 ≤ Z.K)
    (hκκ : 3 * κ ≤ Z.κ) (hh : Z.h ≤ h)
    -- the curve
    (Λ : R.LineStart f ε₁ x₁ x₂ z) (hr : 2 * Λ.r ≤ R.radius) (hXv : X.v = R.unit) (hXσ : X.σ = Λ.σ)
    (hXP : X.P = Λ.P) (hXB : X.B = Λ.B) (hXμ : X.μ = R.length)
    (hXΩ : X.Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
      (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}) (hXZ : X.Z = ∅)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hXs : IsStripCurve he u Z.K Z.r (4 * Z.ℓ) τ a' G Z.p Z.q' F₁ E m₁ c₁ A₁ A₁' Q π₀ L₀ L₀' k' n₁
      n₁' S₂ X)
    -- the end
    {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {G₀ : ExactField o}
    (hJ : ∀ᶠ t in atTop, ς * t ∈ J ∧ (R.field (ς * t)).field = G₀.field)
    (hrest : N.FollowLines e τ v x' (N.rayPlace s s.strip) ξ l F₁ E m₁ c₁ A₁ A₁' Q J) :
    ∃ (r : ℝ) (X₀ : WideCurve M g) (π₁ : ℝ × M → ℂ)
      (L₁ L₁' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) (k₁' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ])
      (n₂ n₂' : Fin g → ℂ → ℂ) (S₁ : Fin g → ℂ → ℂ →L[ℝ] ℂ), let z₀ (z : ℂ) : ℂ := ⟨z.re, r⟩
      (1 - 2 * ε) * r ∈ J ∧ (R.field ((1 - 2 * ε) * r)).field = G₀.field ∧ X.IsEnd he u Z ς X₀ ∧
      X₀.S = X.S ∧ (∀ i z, z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r) →
        X₀.v 0 (F₁ i (z₀ z)).2 = R.unit ((1 - 2 * ε) * r) (F₁ i (z₀ z)).2) ∧
      AreStrips he X₀.v K κ h Z.r τ (fun i => conj (v i) / v i) Z.p Z.q Z.q'
        (fun i z => ((1 - 2 * ε) * z.im, (F₁ i (z₀ z)).2)) (fun i z => E i (z₀ z)) B₁
        (fun i z => m₁ i (z₀ z)) (fun i z => c₁ i (z₀ z)) (fun i z => A₁ i (z₀ z))
        (fun i z => A₁' i (z₀ z)) (fun i z => Q i (z₀ z)) ∧
      IsStripCurve he u Z.K Z.r (4 * Z.ℓ) τ a' G Z.p Z.q'
        (fun i z => ((1 - 2 * ε) * z.im, (F₁ i (z₀ z)).2)) (fun i z => E i (z₀ z))
        (fun i z => m₁ i (z₀ z)) (fun i z => c₁ i (z₀ z)) (fun i z => A₁ i (z₀ z))
        (fun i z => A₁' i (z₀ z)) (fun i z => Q i (z₀ z)) π₁ L₁ L₁' k₁' n₂ n₂' S₁ X₀ := by
  have hr0 := Z.r_pos
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hςς : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  -- a late time
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hJ
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, (1 - 2 * ε) * s₀ = t₀ + 1 := ⟨(t₀ + 1) / (1 - 2 * ε), by field_simp⟩
  have hlate (x : ℝ) (hx : s₀ ≤ ς * x) : (1 - 2 * ε) * x ∈ J ∧
      ∀ᶠ t in 𝓝 ((1 - 2 * ε) * x), (R.field t).field = G₀.field := by
    have h1 : t₀ < ς * ((1 - 2 * ε) * x) := by
      have h1 := mul_le_mul_of_nonneg_left hx hc.le
      nlinarith
    have h2 (t : ℝ) (ht : t₀ < ς * t) : t ∈ J ∧ (R.field t).field = G₀.field := by
      have h2 := ht₀ _ ht.le
      rwa [← mul_assoc, hςς, one_mul] at h2
    refine ⟨(h2 _ h1).1, ?_⟩
    have h3 : Continuous fun t => ς * t := by fun_prop
    filter_upwards [(isOpen_Ioi.preimage h3).mem_nhds h1] with t ht using (h2 t ht).2
  have hςs : s₀ ≤ ς * (ς * s₀) := by rw [← mul_assoc, hςς, one_mul]
  -- the strips
  have hpl (i : Fin g) : Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r) =
      Ioo (N.rayPlace s s.strip (.inr (τ i)) - 8 * μ)
        (1 - N.rayPlace s s.strip (.inl i) + 8 * μ) := by
    rw [hZ.q'_eq, hZ.r_eq]
    simp only [edgePlaces, if_true, Bool.false_eq_true, if_false]
    congr 1 <;> ring
  have hR' : AreStrips he X.v K κ h Z.r τ (fun i => conj (v i) / v i) Z.p Z.q Z.q' F₁ E B₁ m₁ c₁ A₁
      A₁' Q := by
    rw [hXv, hZ.r_eq, hZ.p_eq, hZ.q_eq, hZ.q'_eq]
    exact hR.toAreStrips
  obtain ⟨W, -, hStW, hWs⟩ := hs.exists_isOpen
  have hnot (i : Fin g) (z : ℂ)
      (hz : z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r)) :
      (F₁ i z).2 ∉ R.still.carrier ∧ (F₁ i z).2 ∉ R.tube.image R.radius := by
    obtain ⟨h1, -, h2, h3⟩ := hR.mem_surface i z (hpl i ▸ hz)
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · obtain ⟨j, r, hr, h5⟩ := hWs _ h1 (hStW h4)
      refine h3 j ⟨_, mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (hr.1.trans hr.2)).2, h5⟩
      rw [norm_spacePoint_sq]
      simpa using pow_le_pow_left₀ hr.1 hr.2 2
    · have h5 := hF _ (image_mono (fun q hq => lt_of_lt_of_le hq R.radius_le) h4)
      rw [h2] at h5
      norm_num at h5
  have hends (i : Fin g) (z : ℂ)
      (hz : z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r)) :
      (F₁ i z).2 ∉ R.ends := fun h =>
    (hnot i z hz).1 (interior_subset (R.hasSurface.subset_interior h))
  -- the places where the curve at rest can be
  let U : Set M := (R.still.carrier ∪ R.tube '' {p | ‖p.2‖ ≤ R.radius / 2})ᶜ
  have hU : IsOpen U := (R.still.isClosed_carrier.union (VortexLine.LinearTube.isClosed_image
    (half_lt_self R.radius_pos))).isOpen_compl
  have hUΩ : univ ×ˢ U ⊆ X.Ω := by
    rintro ⟨t, y⟩ ⟨-, hy⟩
    have h1 {x : ℝ} (hx : x ≤ R.radius / 2) : y ∉ R.tube.image x := fun h =>
      hy (.inr (image_mono (fun _ hp => (lt_of_lt_of_le hp hx).le) h))
    have h2 : y ∉ R.tube.image (1 / 2 * R.radius) := h1 (by linarith)
    rw [hXΩ]
    exact ⟨fun _ => ⟨fun _ => h1 (by linarith), fun _ _ => h2, fun _ _ => h2⟩,
      fun h => hy (.inl (interior_subset h))⟩
  have hst (i : Fin 4) : IsSteady e (![X.σ, X.P, X.B, fun t y => imQ (X.v t y)] i) := by
    rw [hXσ, hXP, hXB, hXv]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact R.hasSurface.isSteady_field.clm he imQCLM
    · convert Λ.isSteady i using 1
      fin_cases i <;> rfl
  have hFU (i : Fin g) (z : ℂ)
      (hz : z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r)) :
      (F₁ i z).2 ∈ U ∧ X.σ (F₁ i z).1 (F₁ i z).2 = 0 ∧ (F₁ i z).1 = Z.c * z.im :=
    ⟨fun h => h.elim (hnot i z hz).1 fun h => (hnot i z hz).2
        (image_mono (fun p hp => lt_of_le_of_lt hp (half_lt_self R.radius_pos)) h),
      (hXs.zero i z hz).2, by rw [hZ.c_eq, (hR.mem_surface i z (hpl i ▸ hz)).2.1]⟩
  obtain ⟨X₀, π₁, L₁, L₁', k₁', n₂, n₂', S₁, h1, -, h2, h3, h4, h5⟩ := hXs.exists_isEnd (T := s₀) hX
    hXZ hR' hR.term_eq_zero hK hκ (by rw [hZ.r_eq]; linarith) hℓ (by rw [hZ.c_eq]; linarith [hε.1])
    hK₁ hG hS hKK hκκ hh hst (hXμ ▸ R.hasSurface.isSteady_length) hς hU hUΩ hFU fun i z hz hzs => by
      have h1 := hrest.add_eq i ⟨z.re, ς * s₀⟩ (z.im - ς * s₀) (hpl i ▸ hz) (hlate _ hςs).1 (by
        change (1 - 2 * ε) * (ς * s₀ + (z.im - ς * s₀)) ∈ J
        rw [add_sub_cancel]
        exact (hlate _ hzs).1)
      have h2 : (⟨z.re, ς * s₀⟩ + (z.im - ς * s₀ : ℝ) * I : ℂ) = z := by
        apply Complex.ext <;> simp
      rw [h2] at h1
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h1
      refine ⟨(congrArg Prod.snd h1 :), h2, h3, h4, h5, h6, h7, ?_⟩
      have h8 : ∀ᶠ p in 𝓝 (F₁ i z), p.2 ∉ R.ends :=
        continuous_snd.continuousAt (R.hasSurface.isClosed.isOpen_compl.mem_nhds (hends i z hz))
      have h9 : ∀ᶠ p in 𝓝 (F₁ i z), (R.field p.1).field = G₀.field :=
        continuous_fst.continuousAt (by
          rw [(hR.mem_surface i z (hpl i ▸ hz)).2.1]
          exact (hlate _ hzs).2)
      filter_upwards [h8, h9] with p h8 h9
      filter_upwards [hJ] with t ht
      rw [hXv, ← ((R.isFilled _).unit_eq h8).2, ← ((R.isFilled _).unit_eq h8).2, h9, ht.2]
  rw [hZ.c_eq] at h4 h5
  refine ⟨ς * s₀, X₀, π₁, L₁, L₁', k₁', n₂, n₂', S₁, (hlate _ hςs).1, (hlate _ hςs).2.self_of_nhds,
    h1, h2, fun i z hz => ?_, h4, h5⟩
  rw [h3 i ⟨z.re, ς * s₀⟩ hz hςs, hXv, (hR.mem_surface i ⟨z.re, ς * s₀⟩ (hpl i ▸ hz)).2.1]

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface
