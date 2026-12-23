/-
The wide curves of lines near a surface that consists of strips.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WidePassages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsStripCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FarStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaceOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceStrips
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCurrent

/-!
# The lines near strips

The surface of lines that slide slowly in a neck consists of strips between two handles. We show
that the solutions near it have wide curves with the maps of these strips, so all that the estimates
on wide strips read holds for them.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_hasLine_of_hasStrips`: **the lines
  near a surface that consists of strips** have wide curves.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric FurtherProofs.InstantonKnot
open SeibergWitten.DiscSurface SeibergWitten.LargeField SeibergWitten.VortexEnd
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Properties of the sizes of explicit pairs. -/
private theorem exists_sizes {Φ : ℝ → ℝ → ℝ → ℝ → Prop} (h : ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0,
    ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0, Φ l ε' S r) {C ρ : ℝ} (hρ : 0 < ρ) :
    ∃ p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
      ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) ∧
      ∀ {l ε' S r K τ}, p l ε' S r K τ → Φ l ε' S r ∧ r ∈ Ioc 0 ρ ∧ C * τ ≤ 1 := by
  refine ⟨fun l ε' S r _ τ => Φ l ε' S r ∧ r ∈ Ioc 0 ρ ∧ C * τ ≤ 1, ?_, id⟩
  have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), C * τ ≤ 1 := Tendsto.eventually_le_const (v := 0) one_pos
    ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
  filter_upwards [h] with l h
  filter_upwards [h] with ε' h
  filter_upwards [h] with S h
  filter_upwards [h, Ioc_mem_nhdsGT hρ] with r h hr K
  exact h1.mono fun τ hτ => ⟨h, hr, hτ⟩

section Rays

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}

/-- The places on a ray are in the order of the points, and they are behind the edges. -/
private theorem AlignedField.places (N : AlignedField F A H P ν ε δ μ B) (hs : 156 ≤ s.room)
    (hw : 0 < w) (hd : 2 < d) (hμ : 0 < μ) (hε : ε ∈ Ioc 0 (1 / 4)) (j : Fin g ⊕ Fin g) :
    N.rayPlace s s.strip j ≤ N.rayPlace s (s.right + s.room / 4) j ∧
      N.rayPlace s (s.right + s.room / 4) j + 4 * μ ≤ N.rayPlace s (s.right + 3 * s.room / 4) j ∧
      N.rayPlace s (s.right + 3 * s.room / 4) j ≤ N.axisPlace 0 j ∧ N.axisPlace 0 j < 0 := by
  have hl := s.hasLongRay
  have h1 := hl.lt
  have h2 := hl.add_le
  have h3 := hl.add_le_tubeLength
  have hε' : ε ∈ Ico 0 (1 / 2) := ⟨hε.1.le, by linarith [hε.2]⟩
  have h4 := N.rayPlace_add_le hs hw hd hε' hμ (r := s.strip) (r' := s.right + s.room / 4) le_rfl
    (by rw [FineScale.strip]; linarith) (by linarith) j
  have h5 := N.rayPlace_add_le hs hw hd hε' hμ (r := s.right + s.room / 4)
    (r' := s.right + 3 * s.room / 4) (x := 4) (by norm_num) (by linarith) (by linarith) j
  refine ⟨by linarith [h4.1], h5.1, h5.2, ?_⟩
  rw [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (N.delay_pos hμ (by linarith) j)) (by linarith [hε.2])

/-- The places of the strip between the ends and the axes are in their order. -/
private theorem AlignedField.IsStripSize.places (hZ : N.IsStripSize s Z) (hs : 156 ≤ s.room)
    (hw : 0 < w) (hd : 2 < d) (hμ : 0 < μ) (hε : ε ∈ Ioc 0 (1 / 4)) (i : Fin g) :
    let p' := edgePlaces (N.rayPlace s (s.right + 3 * s.room / 4))
    Z.q' i false ≤ Z.p₁ i false ∧ Z.p₁ i false + Z.r ≤ p' i false ∧ p' i false ≤ Z.p i false ∧
      Z.p i true ≤ p' i true ∧ p' i true + Z.r ≤ Z.p₁ i true ∧ Z.p₁ i true ≤ Z.q' i true := by
  obtain ⟨h1, h2, h3, -⟩ := N.places hs hw hd hμ hε (.inl i)
  obtain ⟨h4, h5, h6, -⟩ := N.places hs hw hd hμ hε (.inr i)
  rw [hZ.q'_eq, hZ.p₁_eq, hZ.p_eq, hZ.r_eq]
  simp only [edgePlaces, if_true, Bool.false_eq_true, if_false]
  exact ⟨h4, h5, h6, by linarith, by linarith, by linarith⟩

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {K κ h : ℝ} {τ : Fin g ≃ Fin g} {v : Fin g → ℂ}
  {F₁ : Fin g → ℂ → ℝ × M} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B₁ : Fin g → Set ℝ}
  {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}

omit [CompactSpace M] in
/-- The walls along the rays do not move. -/
private theorem AlignedField.SolvableSurface.HasStrips.wall_ray
    (hR : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q) (hs : 156 ≤ s.room) (hw : 0 < w)
    (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right) (hμ : 0 < μ) (hε : ε ∈ Ioc 0 (1 / 4))
    (hZ : N.IsStripSize s Z) {W V : Fin g → ℝ × ℝ →ᵇ ℝ}
    (hWl : ∀ i, ∀ z : ℂ, z.re ∈ Ioo (Z.q' (τ i) false - Z.r) 0 →
      W (τ i) (z.re, z.im) = m₁ i z ∧ V (τ i) (z.re, z.im) = c₁ i z)
    (hWr : ∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (Z.q' i true + Z.r) →
      W i (z.re, z.im) = -m₁ i z ∧ V i (z.re, z.im) = c₁ i z) (i : Fin g) (x t : ℝ) :
    let p' := edgePlaces (N.rayPlace s (s.right + 3 * s.room / 4))
    (x ∈ Icc (Z.q' i false) (p' i false) →
      W i (x, t) = W i (x, 0) ∧ Z.r⁻¹ ≤ W i (x, t) ∧ V i (x, t) = 0) ∧
      (x ∈ Icc (p' i true) (Z.q' i true) →
        W i (x, t) = W i (x, 0) ∧ Z.r⁻¹ ≤ -W i (x, t) ∧ V i (x, t) = 0) := by
  have hr := Z.r_pos
  constructor <;> intro hx
  · obtain ⟨-, -, h1, h2⟩ := N.places hs hw hd hμ hε (.inr i)
    obtain ⟨i, rfl⟩ := τ.surjective i
    have h3 (t : ℝ) := hWl i ⟨x, t⟩ ⟨by linarith [hx.1], by
      have := hx.2
      simp only [edgePlaces, Bool.false_eq_true, if_false] at this
      linarith⟩
    obtain ⟨h4, h5, h6⟩ := hR.wall_eq hs hw hd hH hμ hε.2 (j := .inr (τ i)) (.inr rfl) (z := ⟨x, t⟩)
      (by
        rw [hZ.q'_eq] at hx
        simpa [edgePlaces, edgeCoord, zeroSign] using hx)
    have h7 := (h3 0).1
    rw [(h3 t).1, (h3 t).2, hZ.r_eq]
    exact ⟨h4.trans h7.symm, h5, h6⟩
  · obtain ⟨-, -, h1, h2⟩ := N.places hs hw hd hμ hε (.inl i)
    have h3 (t : ℝ) := hWr i ⟨x, t⟩ ⟨by
      have := hx.1
      simp only [edgePlaces, if_true] at this
      linarith, by linarith [hx.2]⟩
    obtain ⟨h4, h5, h6⟩ := hR.wall_eq hs hw hd hH hμ hε.2 (j := .inl i) (.inl rfl) (z := ⟨x, t⟩) (by
      rw [hZ.q'_eq] at hx
      simp only [edgePlaces, if_true] at hx
      simp only [edgeCoord, zeroSign, Sum.elim_inl]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    have h7 := (h3 0).1
    rw [(h3 t).1, (h3 t).2, hZ.r_eq, neg_neg]
    exact ⟨(congrArg _ h4).trans h7.symm, h5, h6⟩

end Rays

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- Off the tube and the still set, the zeros of the section are the surface. -/
private theorem AlignedField.SolvableSurface.LineStart.mem_region {thin : Set (S × ℝ)} {w d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
    {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {f : ℂ → ℝ} {ε₁ : ℝ}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (Λ : R.LineStart f ε₁ x₁ x₂ z) (hr : Λ.r ≤ R.radius)
    (hF : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) {p : ℝ × M}
    (hp : 1 / 2 < ‖F.winding p.2‖) (hp' : p.2 ∉ R.still.carrier) :
    p ∈ interior (simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
      (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}) ∧
        (Λ.σ p.1 p.2 = 0 ↔ p ∈ R.surface) := by
  have h1 : IsOpen {p : ℝ × M | 1 / 2 < ‖F.winding p.2‖ ∧ p.2 ∉ R.still.carrier} :=
    (isOpen_lt continuous_const (F.contMDiff_winding.continuous.norm.comp continuous_snd)).inter
      (R.still.isClosed_carrier.isOpen_compl.preimage continuous_snd)
  have h2 := interior_maximal (t := {p : ℝ × M | 1 / 2 < ‖F.winding p.2‖ ∧ p.2 ∉ R.still.carrier})
    (s := simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m) (Λ.S + Λ.l)
      Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}) (fun q hq => by
      have h2 {x : ℝ} (hx : x ≤ R.radius) : q.2 ∉ R.tube.image x := fun h2 =>
        (hF _ (image_mono (fun q hq => lt_of_lt_of_le hq (hx.trans R.radius_le)) h2)).not_gt hq.1
      have h4 : 1 / 2 * R.radius ≤ R.radius := by linarith [R.radius_pos]
      exact ⟨fun _ => ⟨fun _ => h2 hr, fun _ _ => h2 h4, fun _ _ => h2 h4⟩,
        fun h2 => hq.2 (interior_subset h2)⟩) h1 ⟨hp, hp'⟩
  refine ⟨h2, ?_⟩
  rw [IsPositiveMultiple.eq_zero_iff Λ.isPositiveMultiple (interior_subset h2),
    (R.hasSurface.isMovingSectionAt p fun h1 => hp' (interior_subset
      (R.hasSurface.subset_interior h1))).eventually_eq_zero_iff.self_of_nhds, or_iff_left]
  rintro ⟨-, t, -, h1⟩
  rw [(F.winding_eq_zero_iff _).2 ⟨t, h1⟩, norm_zero] at hp
  norm_num at hp

/-- **The lines near a surface that consists of strips have wide curves** with the maps of these
strips. The sizes of the lines and the function `θ'`, where their curves can be exchanged with
others, are chosen before the lines. -/
theorem AlignedField.SolvableSurface.exists_hasLine_of_hasStrips [RiemannSurface S]
    (hT : Irrational T) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    ∃ ε₁ η₁ : ℝ, lineBound M g ≤ ε₁ ∧ 0 < η₁ ∧ ∀ K > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ {thin : Set (S × ℝ)} {w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
      {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
      {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m : ℕ} {δ₂ η₂ : ℝ}
      (R : N.SolvableSurface he u G₁ G₂ k m 0 δ₂ η₂), η₂ ≤ η₁ → 0 < w → 2 < d →
      μ ∈ Ioc 0 (1 / 8) → ε ∈ Ioc 0 (1 / 4) → H.radius 0 < B →
      (∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) →
      (∀ j, ∀ y ∈ (N.handle j).target, 1 / 2 < ‖F.winding y‖) → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) →
      -- the room on the rays
      ∀ {s : FineScale w d}, s.handle.IsRaised H s.left s.right → 156 ≤ s.room → R.HasRoom s →
      R.still.IsInvertibleWith R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
        (fun _ => m) R.σ R.weight R.test s.bound →
      -- the strips
      ∀ {K' κ h : ℝ} {τ : Fin g ≃ Fin g} {v : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M}
        {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B₁ : Fin g → Set ℝ} {m₁ c₁ : Fin g → ℂ → ℝ}
        {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}, R.HasStrips s K' κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q →
        1 ≤ K' → 0 ≤ κ →
      -- the frame over the pages, and the potential
      ∀ {Z : StripSize g} {K₁ : ℝ} {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
        {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}, 1 ≤ K₁ →
      let a₁ (i : Fin g) (s : Bool) : ℂ := if s then (v i)⁻¹ else 1
      IsPageFrame τ (fun i => conj (v i) / v i) (4 * Z.ℓ) K₁ a₁ G →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t b, G s (S₁ (s, t) b) = -(I • deriv G s b)) → ‖S₁‖ ≤ Z.A →
      (∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ Z.A ∧
        let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S₁) w
        T.IsInvertible ∧ ∀ x, ‖x‖ ≤ Z.A * ‖T x‖) →
      -- the numbers
      N.IsStripSize s Z → Z.ℓ ≤ 1 / 8 → Z.K = K → Z.inner = K → Z.ends = C₀ →
      4 * K₁ ^ 2 * K' ^ 6 ≤ K → 3 * κ ≤ Z.κ → Z.h ≤ h →
      -- where the curve can be exchanged with others
      ∀ {θ : M → ℝ}, N.IsEdgeFunction ((1 - 2 * ε) * (Z.ℓ / 2)) (s.right + s.room / 4)
        (s.right + s.room / 4 + 1) θ →
    -- the sizes of the lines
    ∃ (θ' : M → ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop),
      (∃ O, IsOpen O ∧ EqOn θ' θ O ∧ closure (Prod.snd '' R.surface) ⊆ O) ∧
      (∀ y, θ' y ≠ 0 → θ y ≠ 0) ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ' ∧
      (∀ y ∈ R.still.carrier ∪ R.tube.image R.radius, θ' y = 0) ∧
      (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0,
        p l ε' S r K τ) ∧
    -- the lines and their curve
    ∀ {ε₂ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
      (Λ : R.LineStart f ε₂ x₁ x₂ z), ε₂ ≤ ε₁ → p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ' →
      ∃ d₁ ∈ Ioc 0 Λ.d, ∃ X : WideCurve M g, X.Z = ∅ ∧ X.S = S₁ ∧ X.μ = R.length ∧ X.v = R.unit ∧
        X.Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
          (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier} ∧
        X.σ = Λ.σ ∧ X.P = Λ.P ∧ X.B = Λ.B ∧ X.d = d₁ ∧ X.foot = Λ.foot ∧
        (∃ (π₀ : ℝ × M → ℂ) (L₀ L₀' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
          (k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (n n' : Fin g → ℂ → ℂ) (S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ),
          IsStripCurve he u Z.K Z.r (4 * Z.ℓ) τ a₁ G Z.p Z.q' F₁ E m₁ c₁ A₁ A₁' Q π₀ L₀ L₀' k' n n'
            S₂ X) ∧
        (∀ t y, ‖Λ.σ t y‖ < d₁ → X.IsOverStrip Z (Λ.foot (t, y)) → y ∉ R.still.carrier) ∧
        Λ.HasClass Z θ' (l := 0) nofun X ∧ X.HasLine he u Z f (fun _ => θ') (m := 0) (n := 0) nofun
          (fun _ => nofun) Λ.A Λ.φ fun ρ => z (ρ ^ 2) := by
  obtain ⟨ε₁, η₁, hε₁, hη₁, HG⟩ := AlignedField.SolvableSurface.exists_hasLine (M := M) (S := S)
    (g := g) (o := o) (ι := ι) (a := a) (b := b) (c := c) (L := L) hT hf
  refine ⟨ε₁, η₁, hε₁, hη₁, fun K hK => ?_⟩
  obtain ⟨C₀, hC₀, HG⟩ := HG K hK
  refine ⟨C₀, hC₀, ?_⟩
  intro thin w d F A H P ν ε δ μ B N e he u G₁ G₂ k m δ₂ η₂ R hη₂ hw hd hμ hε hB hF hN hu0 hu s
    hH hs hroom hI K' κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q hR hK' hκ Z K₁ G S₁ hK₁ a₁ hG hS₁ hA
    hclock hZ hℓ hZK hZi hZe hKK hκκ hh θ hθ
  have hμ0 := hμ.1
  have hℓ0 := Z.ℓ_pos
  -- the neighbourhood of the still set, and the functions on the rays
  obtain ⟨W, O₁, ψ, θ', hW, hStW, hWs, hO₁, hsO, hθ4, hθ3, hθs, hθt, hWψ, hψs, N₀, hN₀, Hev⟩ :=
    HG R hη₂ hμ0 hB hF hN hu0 hu hH hs hroom hI hθ (.refl (Fin 0)) fun l => l.elim0
  -- the walls, the pages and the sheets
  have hR' : AreStrips he R.unit K' κ h Z.r τ (fun i => conj (v i) / v i) Z.p Z.q Z.q' F₁ E B₁ m₁ c₁
      A₁ A₁' Q := by
    rw [hZ.r_eq, hZ.p_eq, hZ.q_eq, hZ.q'_eq]
    exact hR.toAreStrips
  have hr : Z.r ∈ Ioc 0 1 := ⟨Z.r_pos, by rw [hZ.r_eq]; linarith [hμ.2]⟩
  obtain ⟨D, W₁, W₁', V₁, V₁', hWl, hWr, hwall, hatlas⟩ := hR'.exists_isStripCurve hR.term_eq_zero
    hK' hκ hr ⟨by positivity, by linarith⟩ hK₁ hG hS₁ hKK
  obtain ⟨hbar, hwall⟩ := hwall Z.α Z.β fun i => by
    have h1 (j : Fin g ⊕ Fin g) : |N.rayPlace s s.strip j| ≤ ∑ j, |N.rayPlace s s.strip j| :=
      Finset.single_le_sum (f := fun j => |N.rayPlace s s.strip j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    rw [hZ.β_eq, hZ.α_eq, hZ.q'_eq, hZ.r_eq]
    simp only [edgePlaces, if_true, Bool.false_eq_true, if_false]
    exact ⟨by linarith [h1 (.inr i), neg_abs_le (N.rayPlace s s.strip (.inr i))],
      by linarith [h1 (.inl i), neg_abs_le (N.rayPlace s s.strip (.inl i))]⟩
  have hKK' : 2 * K' ≤ K := by
    have h1 : K' ≤ K' ^ 6 := le_self_pow₀ hK' (by norm_num)
    have h2 : 1 ≤ K₁ ^ 2 := one_le_pow₀ hK₁
    nlinarith
  -- the lines
  obtain ⟨p, hp, hpΦ⟩ := exists_sizes Hev (C := N₀) (half_pos R.radius_pos)
  refine ⟨θ', p, ⟨O₁, hO₁, hθ4, hsO⟩, hθ3, hθs, fun y hy => hy.elim (fun h => (hWψ y (hStW h)).2)
    (hθt y), hp, fun {ε₂ x₁ x₂ z} Λ hε₂ hΛ => ?_⟩
  obtain ⟨HΛ, hr', hτ⟩ := hpΦ hΛ
  obtain ⟨d₁, hd₁, HΛ⟩ := HΛ Λ hε₂ rfl rfl rfl rfl hτ
  obtain ⟨hcar, HΛ⟩ := HΛ d₁ ⟨hd₁.1, le_rfl⟩
  set Ω : Set (ℝ × M) := simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
    (fun _ => m) (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}
  have hset : IsCurveSetting he u R.unit Ω Λ.σ Λ.P Λ.B d₁ Λ.foot Λ.R :=
    Λ.isCurveSetting.mono hd₁.1 hd₁.2
  have hmem {p : ℝ × M} (hp : 1 / 2 < ‖F.winding p.2‖) (hp' : p.2 ∉ R.still.carrier) :=
    Λ.mem_region (by linarith [hr'.2, R.radius_pos]) hF hp hp'
  have hstrip (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i)) - 8 * μ)
      (1 - N.rayPlace s s.strip (.inl i) + 8 * μ)) : (F₁ i z).2 ∉ W := fun h4 => by
    obtain ⟨h1, -, h2, h3⟩ := hR.mem_surface i z hz
    obtain ⟨j, r, hr, h5⟩ := hWs _ h1 h4
    refine h3 j ⟨_, mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (hr.1.trans hr.2)).2, h5⟩
    rw [norm_spacePoint_sq]
    simpa using pow_le_pow_left₀ hr.1 hr.2 2
  have hΩ (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i)) - 8 * μ)
      (1 - N.rayPlace s s.strip (.inl i) + 8 * μ)) :
      F₁ i z ∈ interior Ω ∧ Λ.σ (F₁ i z).1 (F₁ i z).2 = 0 := by
    obtain ⟨h1, -, h2, -⟩ := hR.mem_surface i z hz
    obtain ⟨h3, h4⟩ := hmem (p := F₁ i z) (by rw [h2]; norm_num) fun h4 => hstrip i z hz (hStW h4)
    exact ⟨h3, h4.2 h1⟩
  obtain ⟨π₀, L₀, L₀', k', n, n', S₃, hX, hπ, hfactor, hcurve⟩ := hatlas hset fun i z hz =>
    hΩ i z (by
      rw [hZ.q'_eq, hZ.r_eq] at hz
      convert hz using 2 <;> simp only [edgePlaces, if_true, Bool.false_eq_true, if_false] <;> ring)
  have hparts := hR.hasStripParts hroom hs hμ0 hF hZ hℓ hW hStW hWs (S' := Λ.S) (r' := Λ.r)
    (by linarith [hr'.2]) hπ (σ := Λ.σ) (a' := a₁)
    (k₁ := fun i z => (derivMap e Λ.σ (F₁ i z)).comp (E i z)) (k' := k') (n' := n') (S₂ := S₃)
  have hσ (t : ℝ) (y : M) (h0 : Λ.σ t y = 0) (h1 : ψ y ≠ 0 ∨ θ' y ≠ 0) : (t, y) ∈ R.surface := by
    have h2 : y ∉ W := fun h2 => h1.elim (· (hWψ y h2).1) (· (hWψ y h2).2)
    refine (hmem (p := (t, y)) ?_ fun h3 => h2 (hStW h3)).2.1 h0
    obtain h1 | h1 := h1
    · obtain ⟨j, p, hp, -, rfl⟩ := hψs y h1
      exact hN j _ ((N.handle j).map_source
        ((N.isScaled j).source_eq ▸ closedBall_subset_ball hB hp))
    · by_contra! h3
      exact hθ3 y h1 (hθ.short_eq h3)
  have hrays := hR.hasRays hs hw hd hH hK' hμ hε hB hZ hℓ (a' := a₁) (fun i => ⟨rfl, rfl⟩) hset hΩ
    hfactor (S₂ := S₃) hσ hψs hθ hθ3
  have hbar' : HasBarriers Z.r Z.α Z.β Z.h W₁ V₁ Z.p Z.q Z.q' := { hbar with
    exists_left := fun j => (hbar.exists_left j).imp fun w h =>
      ⟨h.1, h.2.1, hh.trans h.2.2.1, h.2.2.2⟩
    exists_right := fun j => (hbar.exists_right j).imp fun w h =>
      ⟨h.1, h.2.1, hh.trans h.2.2.1, h.2.2.2⟩ }
  obtain ⟨X, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hjoin, hclass, hline⟩ :=
    HΛ (O := ∅) (Z := Z) (Z₁ := ∅) hZK hZi hZe hZ.r_eq hℓ hZ.K₁_eq.ge isClosed_empty (by simp) hX
      hparts ⟨D, W₁', V₁', fun j => ⟨(hwall j).2.mono Z.r_pos (by rwa [abs_of_nonneg (by linarith)])
        (by rwa [abs_of_nonneg (by linarith)]), (hwall j).1⟩⟩ hbar' hA hclock (k₀ := 1 - 2 * ε)
      (by linarith [hε.2]) hrays (hR.wall_ray hs hw hd hH hμ0 hε hZ hWl hWr)
      (hZ.places hs hw hd hμ0 hε) fun l => l.elim0
  have hcurve := hcurve X h5 h6 h7 h8 h9 h10 h11 h13 h14 h15 h16 hjoin
  refine ⟨d₁, hd₁, X, h13, h14, h12, h5, h6, h7, h8, h9, h10, h11,
    ⟨π₀, L₀, L₀', k', n, n', S₃, hZK ▸ hcurve⟩, fun t y hy hy' => ?_, ?_, ?_⟩
  · obtain ⟨i, z, hz, h1⟩ := hcurve.exists_of_isOverStrip Z.r_pos (by linarith) (fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := N.places hs hw hd hμ0 hε (.inl i)
      obtain ⟨h5, h6, h7, h8⟩ := N.places hs hw hd hμ0 hε (.inr i)
      rw [hZ.q'_eq]
      simp only [edgePlaces, if_true, Bool.false_eq_true, if_false]
      constructor <;> linarith) hy'
    refine hcar t y hy (h1 ▸ hstrip i z ?_)
    rw [hZ.q'_eq, hZ.r_eq] at hz
    simp only [edgePlaces, if_true, Bool.false_eq_true, if_false] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · convert hclass
  · convert hline

end SeibergWitten.HeegaardPlug
