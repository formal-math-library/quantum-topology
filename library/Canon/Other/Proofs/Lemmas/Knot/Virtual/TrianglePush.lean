import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Knot.Virtual.ClearPiece
import Canon.Other.Proofs.Lemmas.Knot.Virtual.FaceLoop

/-!
# Pushing a side of a triangle past the opposite crossing

In the projection of a cellular link the side of a triangle can be deformed, the short arms at its
two ends fixed, to a piece that runs beside the other two sides and passes beyond the third
crossing, where it meets the two strands of that crossing once each, in the other order and with
the signs of the crossings it had with them.

## Main definition

* `Canon.pushOver`: how far the pushed piece is along a side, by its distance from it.

## Main result

* `Canon.SurfaceLink.IsCellular.exists_trianglePiece`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- How far along an edge of length `ℓ` the pushed piece is at the height `y`: it climbs from the
start of the edge to beyond its end. -/
def pushOver (ℓ η y : ℝ) : ℝ := Real.smoothTransition (8 * y / η + 6) * (ℓ + η / 4 + y)

/-- The pushed piece is smooth. -/
theorem contDiff_pushOver (ℓ η : ℝ) : ContDiff ℝ ∞ (pushOver ℓ η) := by
  unfold pushOver
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)

section PushOver

variable {ℓ η y y' : ℝ}

/-- Low down the pushed piece has not left the start of the edge. -/
theorem pushOver_eq_zero (hη : 0 < η) (hy : y ≤ -(3 * η / 4)) : pushOver ℓ η y = 0 := by
  have : 8 * y / η ≤ -6 := (div_le_iff₀ hη).2 (by linarith)
  rw [pushOver, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- Only low down is the pushed piece at the start of the edge. -/
theorem pushOver_eq_zero_iff (hη : 0 < η) (hℓ : η ≤ ℓ) (hy : -η ≤ y) :
    pushOver ℓ η y = 0 ↔ y ≤ -(3 * η / 4) := by
  refine ⟨fun h => ?_, pushOver_eq_zero hη⟩
  rw [pushOver, mul_eq_zero, or_iff_left (by linarith : ℓ + η / 4 + y ≠ 0),
    Real.smoothTransition.zero_iff_nonpos] at h
  have := (div_le_iff₀ hη).1 (show 8 * y / η ≤ -6 by linarith)
  linarith

/-- Higher up the pushed piece runs straight. -/
theorem pushOver_eq (hη : 0 < η) (hy : -(5 * η / 8) ≤ y) : pushOver ℓ η y = ℓ + η / 4 + y := by
  have : -5 ≤ 8 * y / η := (le_div_iff₀ hη).2 (by linarith)
  rw [pushOver, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The pushed piece stays between the start of the edge and its straight course. -/
theorem pushOver_mem (hη : 0 < η) (hℓ : η ≤ ℓ) (hy : -η ≤ y) :
    pushOver ℓ η y ∈ Icc 0 (ℓ + η / 4 + y) := by
  have hpos : 0 ≤ ℓ + η / 4 + y := by linarith
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) hpos,
    mul_le_of_le_one_left hpos (Real.smoothTransition.le_one _)⟩

/-- Once it has left the start of the edge the pushed piece only moves on. -/
theorem pushOver_lt (hη : 0 < η) (hℓ : η ≤ ℓ) (hy : -η ≤ y) (hlt : y < y')
    (hne : pushOver ℓ η y ≠ 0) : pushOver ℓ η y < pushOver ℓ η y' := by
  have hmono : Real.smoothTransition (8 * y / η + 6) ≤ Real.smoothTransition (8 * y' / η + 6) :=
    Real.smoothTransition.monotone (by gcongr)
  have hpos : 0 < Real.smoothTransition (8 * y / η + 6) :=
    (Real.smoothTransition.nonneg _).lt_of_ne' fun h => hne (by rw [pushOver, h, zero_mul])
  exact mul_lt_mul' hmono (by linarith) (by linarith) (hpos.trans_le hmono)

/-- The pushed piece is straight and past the crossing only at the height of the crossing. -/
theorem pushOver_eq_length_iff (hη : 0 < η) (hℓ : η ≤ ℓ) (hy : -η ≤ y) :
    pushOver ℓ η y = ℓ ↔ y = -(η / 4) := by
  have h4 : pushOver ℓ η (-(η / 4)) = ℓ := by rw [pushOver_eq hη (by linarith)]; ring
  refine ⟨fun h => ?_, fun h => h ▸ h4⟩
  rcases lt_trichotomy y (-(η / 4)) with hlt | rfl | hlt
  · exact absurd h ((pushOver_lt hη hℓ hy hlt (by rw [h]; linarith)).trans_eq h4).ne
  · rfl
  · rw [pushOver_eq hη (by linarith)] at h
    linarith

end PushOver

/-- Two convex charts make a homotopy on adjacent intervals when they agree along the path of the
point between. -/
theorem IntervalHomotopic.of_convex₂ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set X} {a m b : ℝ} {f g : ℝ → X} {C₁ C₂ : Set E} {φ₁ φ₂ : E → X}
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) (hφ₁ : ContinuousOn φ₁ C₁) (hφ₂ : ContinuousOn φ₂ C₂)
    (hW₁ : MapsTo φ₁ C₁ W) (hW₂ : MapsTo φ₂ C₂ W) (ham : a ≤ m) (hmb : m ≤ b)
    {α₁ β₁ α₂ β₂ : ℝ → E} (hα₁ : ContinuousOn α₁ (Icc a m)) (hβ₁ : ContinuousOn β₁ (Icc a m))
    (hα₂ : ContinuousOn α₂ (Icc m b)) (hβ₂ : ContinuousOn β₂ (Icc m b))
    (hαC₁ : MapsTo α₁ (Icc a m) C₁) (hβC₁ : MapsTo β₁ (Icc a m) C₁)
    (hαC₂ : MapsTo α₂ (Icc m b) C₂) (hβC₂ : MapsTo β₂ (Icc m b) C₂)
    (ha : α₁ a = β₁ a) (hb : α₂ b = β₂ b)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1,
      φ₁ ((1 - s) • α₁ m + s • β₁ m) = φ₂ ((1 - s) • α₂ m + s • β₂ m))
    (hf₁ : ∀ t ∈ Icc a m, f t = φ₁ (α₁ t)) (hf₂ : ∀ t ∈ Icc m b, f t = φ₂ (α₂ t))
    (hg₁ : ∀ t ∈ Icc a m, g t = φ₁ (β₁ t)) (hg₂ : ∀ t ∈ Icc m b, g t = φ₂ (β₂ t)) :
    IntervalHomotopic W a b f g := by
  set K₁ : ℝ × ℝ → X := fun p => φ₁ ((1 - p.1) • α₁ p.2 + p.1 • β₁ p.2)
  set K₂ : ℝ × ℝ → X := fun p => φ₂ ((1 - p.1) • α₂ p.2 + p.1 • β₂ p.2)
  set M : ℝ × ℝ → X := fun p => if p.2 ≤ m then K₁ p else K₂ p
  have h₁ : EqOn M K₁ (Icc 0 1 ×ˢ Icc a m) := fun p hp => if_pos hp.2.2
  have h₂ : EqOn M K₂ (Icc 0 1 ×ˢ Icc m b) := fun p hp => by
    by_cases hle : p.2 ≤ m
    · simp only [M, if_pos hle, K₁, K₂, le_antisymm hle hp.2.1]
      exact hseam p.1 hp.1
    · exact if_neg hle
  have hmem : ∀ {C : Set E} {α β : ℝ → E} {J : Set ℝ}, Convex ℝ C → MapsTo α J C → MapsTo β J C →
      MapsTo (fun p : ℝ × ℝ => (1 - p.1) • α p.2 + p.1 • β p.2) (Icc 0 1 ×ˢ J) C :=
    fun hC hα hβ p hp => hC (hα hp.2) (hβ hp.2) (by linarith [hp.1.2]) hp.1.1 (by ring)
  have hcont : ∀ {α β : ℝ → E} {J : Set ℝ}, ContinuousOn α J → ContinuousOn β J →
      ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) • α p.2 + p.1 • β p.2) (Icc 0 1 ×ˢ J) :=
    fun hα hβ => ((continuousOn_const.sub continuousOn_fst).smul
      (hα.comp continuousOn_snd fun p hp => hp.2)).add
        (continuousOn_fst.smul (hβ.comp continuousOn_snd fun p hp => hp.2))
  have hsplit : Icc (0 : ℝ) 1 ×ˢ Icc a b = Icc 0 1 ×ˢ Icc a m ∪ Icc 0 1 ×ˢ Icc m b := by
    rw [← prod_union, Icc_union_Icc_eq_Icc ham hmb]
  refine ⟨M, ?_, ?_, fun t ht => ?_, fun s hs => ⟨?_, ?_⟩⟩
  · rw [hsplit]
    exact ((hφ₁.comp (hcont hα₁ hβ₁) (hmem hC₁ hαC₁ hβC₁)).congr h₁).union_of_isClosed
      ((hφ₂.comp (hcont hα₂ hβ₂) (hmem hC₂ hαC₂ hβC₂)).congr h₂)
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  · rw [hsplit]
    rintro p (hp | hp)
    · rw [h₁ hp]; exact hW₁ (hmem hC₁ hαC₁ hβC₁ hp)
    · rw [h₂ hp]; exact hW₂ (hmem hC₂ hαC₂ hβC₂ hp)
  · rcases le_total t m with h | h
    · rw [h₁ ⟨left_mem_Icc.2 zero_le_one, ht.1, h⟩, h₁ ⟨right_mem_Icc.2 zero_le_one, ht.1, h⟩]
      simp [K₁, hf₁ t ⟨ht.1, h⟩, hg₁ t ⟨ht.1, h⟩]
    · rw [h₂ ⟨left_mem_Icc.2 zero_le_one, h, ht.2⟩, h₂ ⟨right_mem_Icc.2 zero_le_one, h, ht.2⟩]
      simp [K₂, hf₂ t ⟨h, ht.2⟩, hg₂ t ⟨h, ht.2⟩]
  · rw [h₁ ⟨hs, le_rfl, ham⟩]
    simp [K₁, ← ha, ← add_smul, hf₁ a ⟨le_rfl, ham⟩]
  · rw [h₂ ⟨hs, hmb, le_rfl⟩]
    simp [K₂, ← hb, ← add_smul, hf₂ b ⟨hmb, le_rfl⟩]

variable {S : ClosedOrientedManifold 2}

/-- Curves that are images of plane curves near a common point meet there with the sign of the
determinant read in the map. -/
theorem isPositiveFrame_of_eventuallyEq_comp_plane {f : ℝ × ℝ → S.carrier} {γ η : ℝ → ℝ × ℝ}
    {a b : ℝ × ℝ} {P Q : ℝ → S.carrier} {t u : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f U) (hz : γ t ∈ U)
    (hbij : Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (γ t))) (hγ : HasDerivAt γ a t)
    (hη : HasDerivAt η b u) (he : η u = γ t) (hdet : a.1 * b.2 - a.2 * b.1 ≠ 0)
    (hP : P =ᶠ[𝓝 t] f ∘ γ) (hQ : Q =ᶠ[𝓝 u] f ∘ η) :
    P t = Q u ∧ LinearIndependent ℝ ![(curveVelocity (𝓡 2) P t : EuclideanSpace ℝ (Fin 2)),
        curveVelocity (𝓡 2) Q u] ∧
      (IsPositiveFrame (S.orientation.orient (P t))
          (planeFrame (curveVelocity (𝓡 2) P t) (curveVelocity (𝓡 2) Q u)) ↔
        (IsPositiveMapAt f (γ t) ↔ 0 < a.1 * b.2 - a.2 * b.1)) := by
  have hPt : P t = f (γ t) := hP.eq_of_nhds
  have hQu : Q u = f (γ t) := hQ.eq_of_nhds.trans (congrArg f he)
  obtain ⟨h₁, h₂⟩ := isPositiveFrame_comp_plane
    ((hf.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)) hbij hγ hη he hdet
  have hvP : (curveVelocity (𝓡 2) P t : EuclideanSpace ℝ (Fin 2)) =
      curveVelocity (𝓡 2) (f ∘ γ) t := by
    rw [curveVelocity, curveVelocity, hP.mfderiv_eq]
    rfl
  have hvQ : (curveVelocity (𝓡 2) Q u : EuclideanSpace ℝ (Fin 2)) =
      curveVelocity (𝓡 2) (f ∘ η) u := by
    rw [curveVelocity, curveVelocity, hQ.mfderiv_eq]
    rfl
  rw [hvP, hvQ, hPt]
  exact ⟨hQu.symm, h₁, h₂⟩

namespace SurfaceLink

variable {L : SurfaceLink S}

/-- The sign of a strip is that of the coordinates it starts with, turned by its factors. -/
theorem IsEdgeStrip.isPositiveMapAt_iff {p q₀ q₁ : Fin L.numComponents × ℝ} {δ ℓ ε₀ ε₁ r R : ℝ}
    {ψ₀ ψ₁ c : ℝ × ℝ → S.carrier} (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r)
    (h₀ : L.IsCrossingMap q₀ q₁ ψ₀ R) (hδε : δ * ε₀ ≠ 0) {z : ℝ × ℝ} (hz : z ∈ edgeRect ℓ r) :
    IsPositiveMapAt c z ↔ (IsPositiveMapAt ψ₀ 0 ↔ 0 < δ * ε₀) := by
  have hr := h.pos
  have hℓ := h.two_mul_lt
  have h0 : (0 : ℝ × ℝ) ∈ edgeRect ℓ r :=
    mem_edgeRect.2 ⟨⟨by simp [hr], by simp; linarith⟩, by simp [hr], by simp [hr]⟩
  rw [h.sign z hz 0 h0]
  have hev : c =ᶠ[𝓝 (0 : ℝ × ℝ)] fun y => ψ₀ (δ * (y.1 - 0), ε₀ * y.2) := by
    filter_upwards [ball_mem_nhds (0 : ℝ × ℝ) hr] with y hy
    simpa using h.start y hy
  have h00 : ((δ * ((0 : ℝ × ℝ).1 - 0), ε₀ * (0 : ℝ × ℝ).2) : ℝ × ℝ) = 0 := by simp
  have hs := (isPositiveMapAt_comp_diag (f := ψ₀) (z := (0 : ℝ × ℝ)) (c := 0) hδε
    (by rw [h00]
        exact (h₀.smoothOn.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self h₀.pos))
          ).mdifferentiableAt (by simp))
    (by rw [h00]; exact h₀.bijective _ (mem_ball_self h₀.pos))).2
  rw [h00] at hs
  refine Iff.trans ?_ hs
  simp only [IsPositiveMapAt, differential, hev.mfderiv_eq, hev.eq_of_nhds]

/-- The velocity of a curve that is locally the image of a plane curve in a strip is not zero when
that of the plane curve is not. -/
theorem IsEdgeStrip.curveVelocity_ne_zero {p : Fin L.numComponents × ℝ} {δ ℓ ε₀ ε₁ r : ℝ}
    {ψ₀ ψ₁ c : ℝ × ℝ → S.carrier} (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ₁ c r) {P : ℝ → S.carrier}
    {γ : ℝ → ℝ × ℝ} {a : ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ a t) (ha : a ≠ 0)
    (hz : γ t ∈ edgeRect ℓ r) (hP : P =ᶠ[𝓝 t] c ∘ γ) :
    (curveVelocity (𝓡 2) P t : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  have hd := _root_.Canon.curveVelocity_comp_plane (f := c)
    ((h.smoothOn.contMDiffAt ((isOpen_edgeRect ℓ r).mem_nhds hz)).mdifferentiableAt (by simp)) hγ
  have hv : (curveVelocity (𝓡 2) P t : EuclideanSpace ℝ (Fin 2)) =
      curveVelocity (𝓡 2) (c ∘ γ) t := by
    rw [curveVelocity, curveVelocity, hP.mfderiv_eq]
    rfl
  rw [hv, hd]
  exact fun h0 => ha ((h.bijective _ hz).injective (h0.trans (map_zero _).symm))

/-- The strand across the start of a strip runs along the line over the start. -/
theorem IsEdgeStrip.apply_zero_start {p q : Fin L.numComponents × ℝ} {δ ℓ ε₀ ε₁ r : ℝ}
    {ψ ψ₁ c : ℝ × ℝ → S.carrier} (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ (ψ ∘ Prod.swap) ψ₁ c r)
    (hψ : L.IsCrossingMap q p ψ r) (hε : ε₀ = 1 ∨ ε₀ = -1) {v : ℝ} (hv : |v| < r) :
    c (0, v) = L.shadow q.1 (q.2 + ε₀ * v) := by
  rw [h.start (0, v) (mem_ball_zero_prod.2 ⟨by simpa using h.pos, hv⟩), comp_apply,
    Prod.swap_prod_mk, mul_zero]
  exact hψ.left _ (by rcases hε with rfl | rfl <;> simpa using hv)

/-- Two strips that end in one crossing with their edges on different strands agree there after
the turn. -/
theorem IsEdgeStrip.finish_turn {p p' : Fin L.numComponents × ℝ} {δ δ' ℓ ℓ' ε₀ ε₀' r : ℝ}
    {ψ₀ ψ₀' ψ c c' : ℝ × ℝ → S.carrier} (h : L.IsEdgeStrip p δ ℓ ε₀ (-δ') ψ₀ ψ c r)
    (h' : L.IsEdgeStrip p' δ' ℓ' ε₀' (-δ) ψ₀' (ψ ∘ Prod.swap) c' r) {x y : ℝ} (hx : |x| < r)
    (hy : |y| < r) : c (ℓ + x, y) = c' (ℓ' - y, -x) := by
  rw [h.finish (x, y) (mem_ball_zero_prod.2 ⟨hx, hy⟩), sub_eq_add_neg,
    h'.finish (-y, -x) (mem_ball_zero_prod.2 ⟨by simpa using hy, by simpa using hx⟩), comp_apply,
    Prod.swap_prod_mk]
  congr 1
  ext <;> ring

/-- Thin strips whose edges meet only in a crossing at their ends meet only in the common part of
their ends. -/
theorem IsEdgeStrip.exists_thin {p p' q q' : Fin L.numComponents × ℝ}
    {δ δ' ℓ ℓ' ε₀ ε₀' r ρ : ℝ} {ψ₀ ψ₀' ψ c c' : ℝ × ℝ → S.carrier} (hδ : δ = 1 ∨ δ = -1)
    (hδ' : δ' = 1 ∨ δ' = -1) (hψ : L.IsCrossingMap q q' ψ r)
    (h : L.IsEdgeStrip p δ ℓ ε₀ (-δ') ψ₀ ψ c r)
    (h' : L.IsEdgeStrip p' δ' ℓ' ε₀' (-δ) ψ₀' (ψ ∘ Prod.swap) c' r) (hρr : ρ < r)
    (hmeet : ∀ u ∈ Icc 0 (ℓ + ρ), ∀ u' ∈ Icc 0 (ℓ' + ρ),
      L.shadow p.1 (p.2 + δ * u) = L.shadow p'.1 (p'.2 + δ' * u') → u = ℓ ∧ u' = ℓ') :
    ∃ θ > 0, ∀ z ∈ Icc 0 (ℓ + ρ) ×ˢ Ioo (-θ) θ, ∀ w ∈ Icc 0 (ℓ' + ρ) ×ˢ Ioo (-θ) θ,
      c z = c' w → z.1 - ℓ = -w.2 ∧ z.2 = -(w.1 - ℓ') := by
  have hr := h.pos
  have hev : ∀ᶠ y : ℝ × ℝ in 𝓝 0, ∀ u ∈ Icc 0 (ℓ + ρ) ×ˢ Icc 0 (ℓ' + ρ),
      c (u.1, y.1) = c' (u.2, y.2) → |u.1 - ℓ| < r ∧ |u.2 - ℓ'| < r := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun u hu => ?_
    have hu₁ : u.1 ∈ Ioo (-r) (ℓ + r) := ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
    have hu₂ : u.2 ∈ Ioo (-r) (ℓ' + r) := ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
    have hk₁ : Tendsto (fun w : (ℝ × ℝ) × ℝ × ℝ => (w.2.1, w.1.1)) (𝓝 (0, u))
        (𝓝 (u.1, (0 : ℝ))) := Continuous.tendsto' (by fun_prop) _ _ rfl
    have hk₂ : Tendsto (fun w : (ℝ × ℝ) × ℝ × ℝ => (w.2.2, w.1.2)) (𝓝 (0, u))
        (𝓝 (u.2, (0 : ℝ))) := Continuous.tendsto' (by fun_prop) _ _ rfl
    by_cases heq : c (u.1, 0) = c' (u.2, 0)
    · rw [h.axis _ hu₁, h'.axis _ hu₂] at heq
      obtain ⟨e₁, e₂⟩ := hmeet u.1 hu.1 u.2 hu.2 heq
      filter_upwards [hk₁.eventually (ball_mem_nhds (u.1, (0 : ℝ)) hr),
        hk₂.eventually (ball_mem_nhds (u.2, (0 : ℝ)) hr)] with w hw hw' _
      simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, e₁, e₂] at hw hw'
      exact ⟨hw.1, hw'.1⟩
    · have hc := ((h.smoothOn.continuousOn.continuousAt ((isOpen_edgeRect ℓ r).mem_nhds
        ((mem_edgeRect (z := (u.1, (0 : ℝ)))).2 ⟨hu₁, neg_lt_zero.2 hr, hr⟩))).tendsto.comp hk₁)
      have hc' := ((h'.smoothOn.continuousOn.continuousAt ((isOpen_edgeRect ℓ' r).mem_nhds
        ((mem_edgeRect (z := (u.2, (0 : ℝ)))).2 ⟨hu₂, neg_lt_zero.2 hr, hr⟩))).tendsto.comp hk₂)
      filter_upwards [(hc.prodMk_nhds hc').eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds heq)] with w hw h
      exact absurd h hw
  obtain ⟨θ, hθ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min θ r, lt_min hθ hr, fun z hz w hw he => ?_⟩
  have hlt : ∀ {y : ℝ}, y ∈ Ioo (-min θ r) (min θ r) → |y| < θ ∧ |y| < r := fun hy =>
    ⟨(abs_lt.2 hy).trans_le (min_le_left _ _), (abs_lt.2 hy).trans_le (min_le_right _ _)⟩
  obtain ⟨hn₁, hn₂⟩ := hball (z.2, w.2) (mem_ball_zero_prod.2 ⟨(hlt hz.2).1, (hlt hw.2).1⟩)
    (z.1, w.1) ⟨hz.1, hw.1⟩ he
  have e₁ := h.finish (z.1 - ℓ, z.2) (mem_ball_zero_prod.2 ⟨hn₁, (hlt hz.2).2⟩)
  have e₂ := h'.finish (w.1 - ℓ', w.2) (mem_ball_zero_prod.2 ⟨hn₂, (hlt hw.2).2⟩)
  rw [show (ℓ + (z.1 - ℓ), z.2) = z from Prod.ext (by simp) rfl] at e₁
  rw [show (ℓ' + (w.1 - ℓ'), w.2) = w from Prod.ext (by simp) rfl, comp_apply,
    Prod.swap_prod_mk] at e₂
  have habs : ∀ {d : ℝ}, (d = 1 ∨ d = -1) → ∀ x : ℝ, |d * x| = |x| ∧ |(-d) * x| = |x| :=
    fun hd x => by rcases hd with rfl | rfl <;> simp
  have := hψ.injOn
    (mem_ball_zero_prod.2 ⟨by simpa only [(habs hδ _).1] using hn₁,
      by simpa only [(habs hδ' _).2] using (hlt hz.2).2⟩)
    (mem_ball_zero_prod.2 ⟨by simpa only [(habs hδ _).2] using (hlt hw.2).2,
      by simpa only [(habs hδ' _).1] using hn₂⟩)
    (e₁.symm.trans (he.trans e₂))
  simp only [Prod.mk.injEq] at this
  rcases hδ with rfl | rfl <;> rcases hδ' with rfl | rfl <;> constructor <;>
    linarith [this.1, this.2]

/-- One side of a triangle of a cellular link with short arms at its ends is homotopic to any path
that runs in the strips of the other two sides and changes over between them at a point near the
third crossing. -/
theorem IsCellular.intervalHomotopic_trianglePath (hc : L.IsCellular)
    {i : Fin L.numComponents} {p₁ p₂ : Fin L.numComponents × ℝ}
    {t₀ g δ₁ δ₂ ℓ₁ ℓ₂ r ρ η : ℝ} {ψX ψY ψz c₀ c₁ c₂ : ℝ × ℝ → S.carrier}
    (hX : L.IsCrossingMap (i, t₀) p₁ ψX r) (hY : L.IsCrossingMap (i, t₀ + g) p₂ ψY r)
    (h₀ : L.IsEdgeStrip (i, t₀) 1 g δ₁ δ₂ ψX ψY c₀ r)
    (h₁ : L.IsEdgeStrip p₁ δ₁ ℓ₁ 1 (-δ₂) (ψX ∘ Prod.swap) ψz c₁ r)
    (h₂ : L.IsEdgeStrip p₂ δ₂ ℓ₂ (-1) (-δ₁) (ψY ∘ Prod.swap) (ψz ∘ Prod.swap) c₂ r)
    (hη : 0 < η) (hηρ : η < ρ) (hρr : 2 * ρ < r)
    {W : Set S.carrier} (hWc : L.shadowImageᶜ ⊆ W)
    (hWT : ∀ t ∈ Icc (t₀ - ρ) (t₀ + g + ρ), L.shadow i t ∈ W)
    (hW₁ : MapsTo c₁ (Icc 0 (ℓ₁ + ρ) ×ˢ Icc (-ρ) ρ) W)
    (hW₂ : MapsTo c₂ (Icc 0 (ℓ₂ + ρ) ×ˢ Icc (-ρ) ρ) W)
    {P' : ℝ → S.carrier} {β₁ β₂ : ℝ → ℝ × ℝ} (hβ₁ : Continuous β₁) (hβ₂ : Continuous β₂)
    (hβ₁C : MapsTo β₁ (Icc (t₀ - η) (t₀ + g / 2)) (Icc 0 (ℓ₁ + ρ) ×ˢ Icc (-ρ) ρ))
    (hβ₂C : MapsTo β₂ (Icc (t₀ + g / 2) (t₀ + g + η)) (Icc 0 (ℓ₂ + ρ) ×ˢ Icc (-ρ) ρ))
    (ha : β₁ (t₀ - η) = (0, -η)) (hb : β₂ (t₀ + g + η) = (0, -η))
    (hm : ∃ x y : ℝ, |x| ≤ η ∧ |y| ≤ η ∧ β₁ (t₀ + g / 2) = (ℓ₁ + x, y) ∧
      β₂ (t₀ + g / 2) = (ℓ₂ - y, -x))
    (hP₁ : ∀ t ∈ Icc (t₀ - η) (t₀ + g / 2), P' t = c₁ (β₁ t))
    (hP₂ : ∀ t ∈ Icc (t₀ + g / 2) (t₀ + g + η), P' t = c₂ (β₂ t)) :
    IntervalHomotopic W (t₀ - η) (t₀ + g + η) (L.shadow i) P' := by
  have hg0 : 0 < g := by linarith [h₀.pos, h₀.two_mul_lt]
  have hℓ₁ : r < ℓ₁ := by linarith [h₁.pos, h₁.two_mul_lt]
  have hℓ₂ : r < ℓ₂ := by linarith [h₂.pos, h₂.two_mul_lt]
  have harm₁ : ∀ v, |v| < r → c₁ (0, v) = L.shadow i (t₀ + v) := fun v hv => by
    simpa using h₁.apply_zero_start hX (.inl rfl) hv
  have harm₂ : ∀ v, |v| < r → c₂ (0, v) = L.shadow i (t₀ + g - v) := fun v hv => by
    simpa [sub_eq_add_neg] using h₂.apply_zero_start hY (.inr rfl) hv
  have htri := hc.intervalHomotopic_triangle h₁ h₂.reverse h₀.reverse hWc
    (fun u hu => hW₁ ⟨⟨hu.1, by linarith [hu.2]⟩, by linarith, by linarith⟩)
    (fun u hu => hW₂ ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, by linarith, by linarith⟩)
    (fun u hu => by
      rw [h₀.axis (g - u) ⟨by linarith [hu.2, h₀.pos], by linarith [hu.1, h₀.pos]⟩, one_mul]
      exact hWT _ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (fun v hv => h₁.corner h₂.reverse rfl rfl hv)
    (fun v hv => h₂.reverse.corner
      (show L.IsEdgeStrip ((i, t₀).1, (i, t₀).2 + 1 * g) (-1) g δ₂ δ₁
        ((ψY ∘ Prod.swap) ∘ Prod.swap) ψX _ r from h₀.reverse) rfl (neg_neg δ₂).symm hv)
    (fun v hv => h₀.reverse.corner h₁ rfl (neg_neg (1 : ℝ)).symm hv)
  set α₁ : ℝ → ℝ × ℝ := fun t => (ℓ₁ * max 0 (2 * (t - t₀) / g), min 0 (t - t₀))
  set α₂ : ℝ → ℝ × ℝ := fun t => (ℓ₂ * max 0 (2 * (t₀ + g - t) / g), min 0 (t₀ + g - t))
  set m := t₀ + g / 2 with hmdef
  have hα₁z : ∀ t ≤ t₀, α₁ t = (0, t - t₀) := fun t ht => by
    simp only [α₁, min_eq_right (sub_nonpos.2 ht),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (t - t₀) ≤ 0) hg0.le),
      mul_zero]
  have hα₂z : ∀ t, t₀ + g ≤ t → α₂ t = (0, t₀ + g - t) := fun t ht => by
    simp only [α₂, min_eq_right (sub_nonpos.2 ht),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (t₀ + g - t) ≤ 0) hg0.le),
      mul_zero]
  have hα₁m : α₁ m = (ℓ₁, 0) := by
    simp only [α₁, hmdef, add_sub_cancel_left, min_eq_left (by linarith : (0 : ℝ) ≤ g / 2),
      show 2 * (g / 2) / g = 1 by field_simp, max_eq_right zero_le_one, mul_one]
  have hα₂m : α₂ m = (ℓ₂, 0) := by
    simp only [α₂, hmdef, show t₀ + g - (t₀ + g / 2) = g / 2 by ring,
      min_eq_left (by linarith : (0 : ℝ) ≤ g / 2),
      show 2 * (g / 2) / g = 1 by field_simp, max_eq_right zero_le_one, mul_one]
  have hαmem : ∀ {ℓ x : ℝ}, r < ℓ → x ≤ g / 2 → -η ≤ x →
      (ℓ * max 0 (2 * x / g), min 0 x) ∈ Icc 0 (ℓ + ρ) ×ˢ Icc (-ρ) ρ := by
    intro ℓ x hℓ hx hy
    have h1 : max 0 (2 * x / g) ≤ 1 := max_le zero_le_one ((div_le_one hg0).2 (by linarith))
    have hℓ0 : 0 ≤ ℓ := by linarith [hX.pos]
    exact ⟨⟨mul_nonneg hℓ0 (le_max_left _ _), by linarith [mul_le_of_le_one_right hℓ0 h1]⟩,
      le_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith)⟩
  set F : ℝ → S.carrier := fun t => if t ≤ m then c₁ (α₁ t) else c₂ (α₂ t)
  refine (IntervalHomotopic.trans (g := F) ?_ ?_ (by linarith))
  · refine (IntervalHomotopic.concat (m := t₀) ?_ ?_ (by linarith) (by linarith)).concat
      (m := t₀ + g) ?_ (by linarith) (by linarith)
    · refine (IntervalHomotopic.refl (L.contMDiff_shadow i).continuous.continuousOn
        fun t ht => hWT t ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr (by linarith)
        (fun _ _ => rfl) fun t ht => ?_
      simp only [F, if_pos (show t ≤ m by linarith [ht.2]), hα₁z t ht.2]
      rw [harm₁ _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩), add_sub_cancel]
    · refine (htri.comp (σ := fun t => (t - t₀) / g) (by fun_prop)
        (fun t ht => ⟨div_nonneg (by linarith [ht.1]) hg0.le,
          (div_le_one hg0).2 (by linarith [ht.2])⟩) (by simp) (by simp [hg0.ne'])).congr
        (by linarith) (fun t ht => ?_) fun t ht => ?_
      · simp only
        rw [show g - g * (1 - (t - t₀) / g) = t - t₀ by field_simp; ring,
          h₀.axis _ ⟨by linarith [ht.1, h₀.pos], by linarith [ht.2, h₀.pos]⟩, one_mul,
          add_sub_cancel]
      · have hiff : (t - t₀) / g ≤ 1 / 2 ↔ t ≤ m := by
          rw [div_le_iff₀ hg0]
          constructor <;> intro <;> linarith
        simp only [F, hiff]
        split_ifs with h
        · simp only [α₁, min_eq_left (sub_nonneg.2 ht.1),
            max_eq_right (div_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ 2 * (t - t₀)) hg0.le)]
          congr 3
          ring
        · simp only [α₂, min_eq_left (sub_nonneg.2 ht.2),
            max_eq_right (div_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 2 * (t₀ + g - t)) hg0.le)]
          congr 2
          field_simp
          ring
    · refine (IntervalHomotopic.refl (L.contMDiff_shadow i).continuous.continuousOn
        fun t ht => hWT t ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr (by linarith)
        (fun _ _ => rfl) fun t ht => ?_
      simp only [F, if_neg (show ¬t ≤ m by linarith [ht.1]), hα₂z t ht.1]
      rw [harm₂ _ (abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩), sub_sub_cancel]
  · obtain ⟨x, y, hx, hy, hm₁, hm₂⟩ := hm
    have hC : ∀ {ℓ : ℝ}, Icc 0 (ℓ + ρ) ×ˢ Icc (-ρ) ρ ⊆ edgeRect ℓ r := fun {ℓ} z hz =>
      mem_edgeRect.2 ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
        by linarith [hz.2.2]⟩
    refine IntervalHomotopic.of_convex₂ (m := m) ((convex_Icc _ _).prod (convex_Icc _ _))
      ((convex_Icc _ _).prod (convex_Icc _ _)) (h₁.smoothOn.continuousOn.mono hC)
      (h₂.smoothOn.continuousOn.mono hC) hW₁ hW₂ (by linarith) (by linarith)
      (α₁ := α₁) (α₂ := α₂) (β₁ := β₁) (β₂ := β₂) ?_ hβ₁.continuousOn ?_ hβ₂.continuousOn
      (fun t ht => hαmem hℓ₁ (by linarith [ht.2]) (by linarith [ht.1])) hβ₁C
      (fun t ht => hαmem hℓ₂ (by linarith [ht.1]) (by linarith [ht.2])) hβ₂C ?_ ?_
      (fun s hs => ?_) (fun t ht => if_pos ht.2) (fun t ht => ?_) hP₁ hP₂
    · exact Continuous.continuousOn (by simp only [α₁]; fun_prop)
    · exact Continuous.continuousOn (by simp only [α₂]; fun_prop)
    · rw [hα₁z _ (by linarith), ha, sub_sub_cancel_left]
    · rw [hα₂z _ (by linarith), hb, sub_add_cancel_left]
    · have hsmall : ∀ {w : ℝ}, |w| ≤ η → |s * w| < r := fun hw => by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt (by linarith)
      simp only [hα₁m, hα₂m, hm₁, hm₂, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      rw [show (1 - s) * ℓ₁ + s * (ℓ₁ + x) = ℓ₁ + s * x by ring,
        show (1 - s) * 0 + s * y = s * y by ring, h₁.finish_turn h₂ (hsmall hx) (hsmall hy)]
      congr 1
      ext <;> ring
    · rcases ht.1.eq_or_lt with rfl | hlt
      · refine (if_pos le_rfl).trans ?_
        simp only [hα₁m, hα₂m]
        simpa using h₁.finish_turn h₂ (x := 0) (y := 0) (by simpa using h₁.pos)
          (by simpa using h₁.pos)
      · exact if_neg (not_le.2 hlt)

end SurfaceLink

/-- In the rectangles over the two sides there are paths from the lines over their starts that
pass beyond the ends and there change over into one another. -/
theorem exists_trianglePath (t₀ : ℝ) {g ℓ₁ ℓ₂ η : ℝ} (hη : 0 < η) (hg : 4 * η < g)
    (hℓ₁ : η ≤ ℓ₁) (hℓ₂ : η ≤ ℓ₂) :
    ∃ (β₁ β₂ : ℝ → ℝ × ℝ) (τY τX : ℝ), ContDiff ℝ ∞ β₁ ∧ ContDiff ℝ ∞ β₂ ∧
      β₁ =ᶠ[𝓝 (t₀ - η)] (fun t => (0, t - t₀)) ∧
      β₂ =ᶠ[𝓝 (t₀ + g + η)] (fun t => (0, t₀ + g - t)) ∧
      (∀ᶠ t in 𝓝 (t₀ + g / 2), ∃ x y : ℝ, |x| ≤ η ∧ |y| ≤ η ∧ β₁ t = (ℓ₁ + x, y) ∧
        β₂ t = (ℓ₂ - y, -x)) ∧
      (∀ t ∈ Icc (t₀ - η) (t₀ + g / 2), β₁ t ∈ Icc 0 (ℓ₁ + η / 2) ×ˢ Icc (-η) (η / 4) ∧
        deriv β₁ t ≠ 0 ∧ ((β₁ t).1 - ℓ₁ ≤ (β₁ t).2 + η / 4) ∧
        ((β₁ t).1 = 0 → (β₁ t).2 ≤ -(3 * η / 4)) ∧ ((β₁ t).1 = ℓ₁ → t = τY) ∧
        ((β₁ t).2 = 0 → t = τX) ∧ ((β₁ t).2 = η / 4 → t = t₀ + g / 2)) ∧
      InjOn (fun t => (β₁ t).2) (Icc (t₀ - η) (t₀ + g / 2)) ∧
      (∀ t ∈ Icc (t₀ + g / 2) (t₀ + g + η),
        β₂ t ∈ Icc 0 (ℓ₂ - η / 4) ×ˢ Icc (-η) (-(η / 2)) ∧ deriv β₂ t ≠ 0 ∧
        ((β₂ t).2 = -(η / 2) → t = t₀ + g / 2)) ∧
      InjOn (fun t => (β₂ t).2) (Icc (t₀ + g / 2) (t₀ + g + η)) ∧
      t₀ - η ≤ τY ∧ τY < τX ∧ τX ≤ t₀ + g / 2 ∧ β₁ τY = (ℓ₁, -(η / 4)) ∧
      β₁ τX = (ℓ₁ + η / 4, 0) ∧ (∃ d, 0 < d ∧ HasDerivAt β₁ (d, d) τY) ∧
      ∃ d, 0 < d ∧ HasDerivAt β₁ (d, d) τX := by
  set a := t₀ - η with ha
  set b := t₀ + g + η with hb
  set m := t₀ + g / 2 with hm
  have ham : a < m := by linarith
  have hmb : m < b := by linarith
  have haff : ∀ s u t : ℝ, HasDerivAt (fun x : ℝ => s + (x - u)) 1 t := fun s u t =>
    ((hasDerivAt_id' t).sub_const u).const_add s
  obtain ⟨φ, hφ, hφa, hφm, hφd⟩ := exists_increasing_germs ham isOpen_univ (mem_univ a)
    (f := fun t => 0 + (t - t₀)) (g := fun t => η / 4 + (t - m)) (by fun_prop) isOpen_univ
    (mem_univ m) (by fun_prop) (by rw [(haff 0 t₀ a).deriv]; norm_num)
    (by rw [(haff (η / 4) m m).deriv]; norm_num) (by simp only [ha]; linarith)
  obtain ⟨χ, hχ, hχm, hχb, hχd⟩ := exists_increasing_germs hmb isOpen_univ (mem_univ m)
    (f := fun t => η / 2 + (t - m)) (g := fun t => 0 + (t - (t₀ + g))) (by fun_prop) isOpen_univ
    (mem_univ b) (by fun_prop) (by rw [(haff (η / 2) m m).deriv]; norm_num)
    (by rw [(haff 0 (t₀ + g) b).deriv]; norm_num) (by simp only [hb]; linarith)
  have hφmono : StrictMonoOn φ (Icc a m) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hφ.continuous.continuousOn fun t ht => hφd t (interior_subset ht)
  have hχmono : StrictMonoOn χ (Icc m b) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hχ.continuous.continuousOn fun t ht => hχd t (interior_subset ht)
  have hφa' : φ a = -η := by rw [hφa.eq_of_nhds]; simp [ha]
  have hφm' : φ m = η / 4 := by rw [hφm.eq_of_nhds]; simp
  have hχm' : χ m = η / 2 := by rw [hχm.eq_of_nhds]; simp
  have hχb' : χ b = η := by rw [hχb.eq_of_nhds]; simp [hb]
  have hφI : ∀ t ∈ Icc a m, φ t ∈ Icc (-η) (η / 4) := fun t ht =>
    ⟨hφa' ▸ hφmono.monotoneOn ⟨le_rfl, ham.le⟩ ht ht.1,
      hφm' ▸ hφmono.monotoneOn ht ⟨ham.le, le_rfl⟩ ht.2⟩
  have hχI : ∀ t ∈ Icc m b, χ t ∈ Icc (η / 2) η := fun t ht =>
    ⟨hχm' ▸ hχmono.monotoneOn ⟨le_rfl, hmb.le⟩ ht ht.1,
      hχb' ▸ hχmono.monotoneOn ht ⟨hmb.le, le_rfl⟩ ht.2⟩
  set β₁ : ℝ → ℝ × ℝ := fun t => (pushOver ℓ₁ η (φ t), φ t)
  set β₂ : ℝ → ℝ × ℝ := fun t => (pushOver ℓ₂ η (-χ t), -χ t)
  have hd₁ : ∀ t, deriv β₁ t = 0 → deriv φ t = 0 := fun t ht => by
    have h := (((contDiff_pushOver ℓ₁ η).comp hφ).differentiable (by simp) t).hasDerivAt.prodMk
      ((hφ.differentiable (by simp)) t).hasDerivAt
    exact congrArg Prod.snd (h.deriv.symm.trans ht)
  have hd₂ : ∀ t, deriv β₂ t = 0 → deriv χ t = 0 := fun t ht => by
    have h := (((contDiff_pushOver ℓ₂ η).comp hχ.neg).differentiable (by simp) t).hasDerivAt.prodMk
      ((hχ.differentiable (by simp)) t).hasDerivAt.neg
    exact neg_eq_zero.1 (congrArg Prod.snd (h.deriv.symm.trans ht))
  obtain ⟨τY, hτYI, hτY⟩ : ∃ τ ∈ Icc a m, φ τ = -(η / 4) :=
    intermediate_value_Icc ham.le hφ.continuous.continuousOn
      ⟨by rw [hφa']; linarith, by rw [hφm']; linarith⟩
  obtain ⟨τX, hτXI, hτX⟩ : ∃ τ ∈ Icc a m, φ τ = 0 :=
    intermediate_value_Icc ham.le hφ.continuous.continuousOn
      ⟨by rw [hφa']; linarith, by rw [hφm']; linarith⟩
  have hlin : ∀ τ ∈ Icc a m, -(5 * η / 8) < φ τ →
      ∃ d, 0 < d ∧ HasDerivAt β₁ (d, d) τ := fun τ hτ hgt => by
    have hev : β₁ =ᶠ[𝓝 τ] fun s => (ℓ₁ + η / 4 + φ s, φ s) := by
      filter_upwards [hφ.continuous.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
      simp [β₁, pushOver_eq hη (le_of_lt hs)]
    exact ⟨_, hφd τ hτ, ((((hφ.differentiable (by simp)) τ).hasDerivAt.const_add _).prodMk
      ((hφ.differentiable (by simp)) τ).hasDerivAt).congr_of_eventuallyEq hev⟩
  refine ⟨β₁, β₂, τY, τX, ((contDiff_pushOver ℓ₁ η).comp hφ).prodMk hφ,
    ((contDiff_pushOver ℓ₂ η).comp hχ.neg).prodMk hχ.neg, ?_, ?_, ?_, fun t ht => ?_,
    hφmono.injOn, fun t ht => ?_, fun s hs t ht e => hχmono.injOn hs ht (neg_injective e),
    hτYI.1, (hφmono.lt_iff_lt hτYI hτXI).1 (by rw [hτY, hτX]; linarith), hτXI.2, ?_, ?_,
    hlin τY hτYI (by rw [hτY]; linarith), hlin τX hτXI (by rw [hτX]; linarith)⟩
  · filter_upwards [hφa, ball_mem_nhds a (show 0 < η / 4 by linarith)] with t e ht
    rw [mem_ball, Real.dist_eq, abs_lt] at ht
    simp only [β₁, e, zero_add]
    rw [pushOver_eq_zero hη (by linarith)]
  · filter_upwards [hχb, ball_mem_nhds b (show 0 < η / 4 by linarith)] with t e ht
    rw [mem_ball, Real.dist_eq, abs_lt] at ht
    simp only [β₂, e, zero_add]
    rw [pushOver_eq_zero hη (by linarith), neg_sub]
  · filter_upwards [hφm, hχm, ball_mem_nhds m (show 0 < η / 8 by linarith)] with t e₁ e₂ ht
    rw [mem_ball, Real.dist_eq, abs_lt] at ht
    refine ⟨η / 2 + (t - m), η / 4 + (t - m), abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · simp only [β₁, e₁]
      rw [pushOver_eq hη (by linarith)]
      congr 1
      ring
    · simp only [β₂, e₂]
      rw [pushOver_eq hη (by linarith)]
      congr 1
      ring
  · have hmem := pushOver_mem hη hℓ₁ (hφI t ht).1
    exact ⟨⟨⟨hmem.1, by linarith [hmem.2, (hφI t ht).2]⟩, hφI t ht⟩,
      fun h => (hφd t ht).ne' (hd₁ t h), by linarith [hmem.2],
      fun h => (pushOver_eq_zero_iff hη hℓ₁ (hφI t ht).1).1 h,
      fun h => hφmono.injOn ht hτYI
        (((pushOver_eq_length_iff hη hℓ₁ (hφI t ht).1).1 h).trans hτY.symm),
      fun h => hφmono.injOn ht hτXI (h.trans hτX.symm),
      fun h => hφmono.injOn ht ⟨ham.le, le_rfl⟩ (h.trans hφm'.symm)⟩
  · have hmem := pushOver_mem (y := -χ t) hη hℓ₂ (by linarith [(hχI t ht).2])
    exact ⟨⟨⟨hmem.1, by linarith [hmem.2, (hχI t ht).1]⟩, by linarith [(hχI t ht).2],
        by linarith [(hχI t ht).1]⟩, fun h => (hχd t ht).ne' (hd₂ t h),
      fun h => hχmono.injOn ht ⟨le_rfl, hmb.le⟩ ((neg_injective h).trans hχm'.symm)⟩
  · simp only [β₁, hτY, Prod.mk.injEq, and_true]
    rw [pushOver_eq hη (by linarith)]
    ring
  · simp only [β₁, hτX, Prod.mk.injEq, and_true]
    rw [pushOver_eq hη (by linarith)]
    ring

namespace SurfaceLink

variable {L : SurfaceLink S}

/-- A strip that leaves a crossing along its lower strand has the sign of that crossing turned
by the direction of the edge. -/
theorem IsEdgeStrip.sign_from_swap {p q : Fin L.numComponents × ℝ} {δ ℓ ε₁ r : ℝ}
    {ψ₀ ψ₁ c : ℝ × ℝ → S.carrier} (hδ : δ = 1 ∨ δ = -1)
    (h : L.IsEdgeStrip p δ ℓ 1 ε₁ (ψ₀ ∘ Prod.swap) ψ₁ c r) (hψ₀ : L.IsCrossingMap q p ψ₀ r)
    {z : ℝ × ℝ} (hz : z ∈ edgeRect ℓ r) :
    IsPositiveMapAt c z ↔ (¬IsPositiveMapAt ψ₀ 0 ↔ 0 < δ) := by
  have key : ∀ A B D : Prop, ¬(A ↔ B) → ((B ↔ D) ↔ (¬A ↔ D)) := fun A B D => by
    by_cases A <;> by_cases B <;> simp_all
  rw [h.isPositiveMapAt_iff hψ₀.swap (by rcases hδ with rfl | rfl <;> norm_num) hz, mul_one]
  exact key _ _ _ hψ₀.isPositiveMapAt_swap

/-- A curve that crosses the end line of a strip with equal speeds along and across it meets the
strand there with the sign of its crossing at the start, turned by both directions. -/
theorem IsEdgeStrip.meets_finish {p q q₁ q₂ : Fin L.numComponents × ℝ} {δ δ' ℓ r τ y d : ℝ}
    {ψ₀ ψ c : ℝ × ℝ → S.carrier} {P : ℝ → S.carrier} {β : ℝ → ℝ × ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hδ' : δ' = 1 ∨ δ' = -1) (h : L.IsEdgeStrip p δ ℓ 1 (-δ') (ψ₀ ∘ Prod.swap) ψ c r)
    (hψ₀ : L.IsCrossingMap q p ψ₀ r) (hψ : L.IsCrossingMap q₁ q₂ ψ r) (hβ : β τ = (ℓ, y))
    (hy : |y| < r) (hd : 0 < d) (hβd : HasDerivAt β (d, d) τ) (hP : P =ᶠ[𝓝 τ] c ∘ β) :
    P τ = L.shadow q₂.1 (q₂.2 + -δ' * y) ∧
      LinearIndependent ℝ ![(curveVelocity (𝓡 2) P τ : EuclideanSpace ℝ (Fin 2)),
        L.shadowVelocity q₂.1 (q₂.2 + -δ' * y)] ∧
      (IsPositiveFrame (S.orientation.orient (P τ)) (planeFrame (curveVelocity (𝓡 2) P τ)
          (L.shadowVelocity q₂.1 (q₂.2 + -δ' * y))) ↔
        ((¬IsPositiveMapAt ψ₀ 0 ↔ 0 < δ) ↔ ¬0 < δ')) := by
  have hℓ := h.two_mul_lt
  have hmem : β τ ∈ edgeRect ℓ r := hβ ▸ mem_edgeRect.2
    ⟨⟨by linarith [h.pos], by linarith [h.pos]⟩, (abs_lt.1 hy).1, (abs_lt.1 hy).2⟩
  have hne : -δ' * -δ' = 1 := by rcases hδ' with rfl | rfl <;> norm_num
  obtain ⟨h₁, h₂, h₃⟩ := isPositiveFrame_of_eventuallyEq_comp_plane (isOpen_edgeRect ℓ r)
    h.smoothOn hmem (h.bijective _ hmem) hβd (η := fun u => (ℓ, -δ' * (u - q₂.2))) (b := (0, -δ'))
    (u := q₂.2 + -δ' * y)
    ((hasDerivAt_const _ ℓ).prodMk (by
      simpa using ((hasDerivAt_id' (q₂.2 + -δ' * y)).sub_const q₂.2).const_mul (-δ')))
    (by
      rw [hβ, add_sub_cancel_left, ← mul_assoc, hne, one_mul])
    (by rcases hδ' with rfl | rfl <;> simpa using hd.ne')
    hP (Q := L.shadow q₂.1) (by
      filter_upwards [ball_mem_nhds (q₂.2 + -δ' * y) (sub_pos.2 hy)] with u hu
      rw [mem_ball, Real.dist_eq] at hu
      have habs : |(-δ') * (u - q₂.2)| < r := by
        rw [show -δ' * (u - q₂.2) = -δ' * (u - (q₂.2 + -δ' * y)) + y by
          linear_combination y * hne]
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_mul, show |(-δ')| = 1 by rcases hδ' with rfl | rfl <;> simp, one_mul]
        linarith
      have hf := h.finish (0, -δ' * (u - q₂.2))
        (mem_ball_zero_prod.2 ⟨by simpa using h.pos, habs⟩)
      rw [add_zero, mul_zero, ← mul_assoc, hne, one_mul] at hf
      rw [comp_apply, hf, hψ.right _ (by
        rwa [abs_mul, show |(-δ')| = 1 by rcases hδ' with rfl | rfl <;> simp, one_mul] at habs)]
      congr 1
      ring)
  refine ⟨h₁, h₂, h₃.trans ?_⟩
  have hpos : 0 < (d, d).1 * ((0 : ℝ), -δ').2 - (d, d).2 * ((0 : ℝ), -δ').1 ↔ ¬0 < δ' := by
    rcases hδ' with rfl | rfl <;> simp [hd, hd.le]
  rw [h.sign_from_swap hδ hψ₀ hmem, hpos]

/-- A curve that crosses the axis of a strip with equal speeds along and across it meets the edge
there with the sign of its crossing at the start. -/
theorem IsEdgeStrip.meets_axis {p q : Fin L.numComponents × ℝ} {δ ℓ ε₁ r τ x d : ℝ}
    {ψ₀ ψ₁ c : ℝ × ℝ → S.carrier} {P : ℝ → S.carrier} {β : ℝ → ℝ × ℝ} (hδ : δ = 1 ∨ δ = -1)
    (h : L.IsEdgeStrip p δ ℓ 1 ε₁ (ψ₀ ∘ Prod.swap) ψ₁ c r) (hψ₀ : L.IsCrossingMap q p ψ₀ r)
    (hβ : β τ = (x, 0)) (hx : x ∈ Ioo (-r) (ℓ + r)) (hd : 0 < d) (hβd : HasDerivAt β (d, d) τ)
    (hP : P =ᶠ[𝓝 τ] c ∘ β) :
    P τ = L.shadow p.1 (p.2 + δ * x) ∧
      LinearIndependent ℝ ![(curveVelocity (𝓡 2) P τ : EuclideanSpace ℝ (Fin 2)),
        L.shadowVelocity p.1 (p.2 + δ * x)] ∧
      (IsPositiveFrame (S.orientation.orient (P τ)) (planeFrame (curveVelocity (𝓡 2) P τ)
          (L.shadowVelocity p.1 (p.2 + δ * x))) ↔ IsPositiveMapAt ψ₀ 0) := by
  have hmem : β τ ∈ edgeRect ℓ r := hβ ▸ mem_edgeRect.2 ⟨hx, neg_lt_zero.2 h.pos, h.pos⟩
  have hne : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  obtain ⟨h₁, h₂, h₃⟩ := isPositiveFrame_of_eventuallyEq_comp_plane (isOpen_edgeRect ℓ r)
    h.smoothOn hmem (h.bijective _ hmem) hβd (η := fun u => (δ * (u - p.2), (0 : ℝ))) (b := (δ, 0))
    (u := p.2 + δ * x)
    (HasDerivAt.prodMk (by
      simpa using ((hasDerivAt_id' (p.2 + δ * x)).sub_const p.2).const_mul δ)
      (hasDerivAt_const _ (0 : ℝ)))
    (by rw [hβ, add_sub_cancel_left, ← mul_assoc, hne, one_mul])
    (by rcases hδ with rfl | rfl <;> simpa using hd.ne')
    hP (Q := L.shadow p.1) (by
      filter_upwards [((show Continuous fun u : ℝ => δ * (u - p.2) by fun_prop).tendsto'
        (p.2 + δ * x) x (by rw [add_sub_cancel_left, ← mul_assoc, hne, one_mul])).eventually
          (Ioo_mem_nhds hx.1 hx.2)] with u hu
      rw [comp_apply, h.axis _ hu, ← mul_assoc, hne, one_mul, add_sub_cancel])
  refine ⟨h₁, h₂, h₃.trans ?_⟩
  have hpos : 0 < (d, d).1 * (δ, (0 : ℝ)).2 - (d, d).2 * (δ, (0 : ℝ)).1 ↔ ¬0 < δ := by
    rcases hδ with rfl | rfl <;> simp [hd, hd.le]
  have key : ∀ X D : Prop, ((¬X ↔ D) ↔ ¬D) ↔ X := fun X D => by
    by_cases X <;> by_cases D <;> simp_all
  rw [h.sign_from_swap hδ hψ₀ hmem, hpos]
  exact key _ _

/-- The projection meets the line over the start of a strip only in the strand there. -/
theorem IsEdgeStrip.sameParam_of_start {p q x : Fin L.numComponents × ℝ} {δ ℓ ε₀ ε₁ r : ℝ}
    {ψ ψ₁ c : ℝ × ℝ → S.carrier} (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ (ψ ∘ Prod.swap) ψ₁ c r)
    (hψ : L.IsCrossingMap q p ψ r) (hε : ε₀ = 1 ∨ ε₀ = -1) {z : ℝ × ℝ} (hz : |z.2| < r)
    (h0 : z.1 = 0) (hne : z.2 ≠ 0) (hx : L.shadow x.1 x.2 = c z) :
    SameParam x (q.1, q.2 + ε₀ * z.2) := by
  have hv : |ε₀ * z.2| < r := by rcases hε with rfl | rfl <;> simpa using hz
  rw [show z = ((0 : ℝ), z.2) from Prod.ext h0 rfl, h.apply_zero_start hψ hε hz] at hx
  rcases hψ.eq_shadow (ε₀ * z.2, 0) (mem_ball_zero_prod.2 ⟨hv, by simpa using hψ.pos⟩) x
      (hx.trans (hψ.left _ hv).symm) with ⟨-, h'⟩ | ⟨e, -⟩
  · exact h'
  · exact absurd e (mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hne)

/-- The projection meets the line over the end of a strip only in the strand there. -/
theorem IsEdgeStrip.sameParam_of_finish {p q₁ q₂ x : Fin L.numComponents × ℝ} {δ ℓ ε₀ ε₁ r : ℝ}
    {ψ₀ ψ c : ℝ × ℝ → S.carrier} (h : L.IsEdgeStrip p δ ℓ ε₀ ε₁ ψ₀ ψ c r)
    (hψ : L.IsCrossingMap q₁ q₂ ψ r) (hε : ε₁ = 1 ∨ ε₁ = -1) {z : ℝ × ℝ} (hz : |z.2| < r)
    (hℓ : z.1 = ℓ) (hne : z.2 ≠ 0) (hx : L.shadow x.1 x.2 = c z) :
    SameParam x (q₂.1, q₂.2 + ε₁ * z.2) := by
  have hv : |ε₁ * z.2| < r := by rcases hε with rfl | rfl <;> simpa using hz
  have hf := h.finish (0, z.2) (mem_ball_zero_prod.2 ⟨by simpa using h.pos, hz⟩)
  rw [add_zero, mul_zero, ← show z = (ℓ, z.2) from Prod.ext hℓ rfl] at hf
  rcases hψ.eq_shadow (0, ε₁ * z.2) (mem_ball_zero_prod.2 ⟨by simpa using hψ.pos, hv⟩) x
      (hx.trans hf) with ⟨e, -⟩ | ⟨-, h'⟩
  · exact absurd e (mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hne)
  · exact h'

/-- A parameter is in the piece that is replaced, up to turns, or keeps its point. -/
theorem sameParam_or_update_eq {i : Fin L.numComponents} {a b : ℝ} {P' : ℝ → S.carrier}
    (hper : Periodic P' 1) (heq : ∀ t ∈ Icc b (a + 1), P' t = L.shadow i t)
    (q : Fin L.numComponents × ℝ) :
    (∃ s ∈ Icc a b, SameParam q (i, s) ∧ Function.update L.shadow i P' q.1 q.2 = P' s) ∨
      (∀ s ∈ Icc a b, ¬SameParam q (i, s)) ∧
        Function.update L.shadow i P' q.1 q.2 = L.shadow q.1 q.2 := by
  by_cases hin : q.1 = i ∧ ∃ k : ℤ, q.2 + k ∈ Icc a b
  · obtain ⟨hi, k, hk⟩ := hin
    refine .inl ⟨_, hk, ⟨hi, k, rfl⟩, ?_⟩
    rw [hi, update_self]
    simpa using ((hper.int_mul k) q.2).symm
  refine .inr ⟨fun s hs ⟨hi, k, hk⟩ => hin ⟨hi, k, hk ▸ hs⟩, ?_⟩
  by_cases hi : q.1 = i
  · set k := -⌊q.2 - b⌋
    have hk : q.2 + k ∈ Ico b (b + 1) := by
      simp only [k, Int.cast_neg]
      constructor <;> linarith [Int.floor_le (q.2 - b), Int.lt_floor_add_one (q.2 - b)]
    have hle : q.2 + k ≤ a + 1 := by
      by_contra! hgt
      exact hin ⟨hi, k - 1, by push_cast; linarith, by push_cast; linarith [hk.2]⟩
    rw [hi, update_self, ← show P' (q.2 + k) = P' q.2 by simpa using (hper.int_mul k) q.2,
      heq _ ⟨hk.1, hle⟩, L.shadow_add_int]
  · rw [update_of_ne hi]

/-- Paths in the strips of two sides of a triangle that change over into one another beyond the
third crossing make an immersed and embedded piece of a closed curve. -/
theorem exists_embeddedPiece {i : Fin L.numComponents} {p₁ p₂ : Fin L.numComponents × ℝ}
    {t₀ g δ₁ δ₂ ℓ₁ ℓ₂ r ρ η θ : ℝ} {ψX ψY ψz c₁ c₂ : ℝ × ℝ → S.carrier}
    (hX : L.IsCrossingMap (i, t₀) p₁ ψX r) (hY : L.IsCrossingMap (i, t₀ + g) p₂ ψY r)
    (h₁ : L.IsEdgeStrip p₁ δ₁ ℓ₁ 1 (-δ₂) (ψX ∘ Prod.swap) ψz c₁ r)
    (h₂ : L.IsEdgeStrip p₂ δ₂ ℓ₂ (-1) (-δ₁) (ψY ∘ Prod.swap) (ψz ∘ Prod.swap) c₂ r)
    (hinj₁ : InjOn c₁ (edgeRect ℓ₁ r)) (hinj₂ : InjOn c₂ (edgeRect ℓ₂ r))
    (hthin : ∀ z ∈ Icc 0 (ℓ₁ + ρ) ×ˢ Ioo (-θ) θ, ∀ w ∈ Icc 0 (ℓ₂ + ρ) ×ˢ Ioo (-θ) θ,
      c₁ z = c₂ w → z.1 - ℓ₁ = -w.2 ∧ z.2 = -(w.1 - ℓ₂))
    (hρr : 2 * ρ < r) (hη : 0 < η) (hηρ : η < ρ) (hηθ : η < θ) (hg0 : 0 < g)
    (hg : g + 2 * ρ < 1) {β₁ β₂ : ℝ → ℝ × ℝ} (hβ₁s : ContDiff ℝ ∞ β₁) (hβ₂s : ContDiff ℝ ∞ β₂)
    (hβa : β₁ =ᶠ[𝓝 (t₀ - η)] fun t => (0, t - t₀))
    (hβb : β₂ =ᶠ[𝓝 (t₀ + g + η)] fun t => (0, t₀ + g - t))
    (hjoin : ∀ᶠ t in 𝓝 (t₀ + g / 2), ∃ x y : ℝ, |x| ≤ η ∧ |y| ≤ η ∧ β₁ t = (ℓ₁ + x, y) ∧
      β₂ t = (ℓ₂ - y, -x))
    (hβ₁ : ∀ t ∈ Icc (t₀ - η) (t₀ + g / 2), β₁ t ∈ Icc 0 (ℓ₁ + η / 2) ×ˢ Icc (-η) (η / 4) ∧
      deriv β₁ t ≠ 0 ∧ ((β₁ t).1 - ℓ₁ ≤ (β₁ t).2 + η / 4) ∧
      ((β₁ t).2 = η / 4 → t = t₀ + g / 2))
    (hβ₁i : InjOn (fun t => (β₁ t).2) (Icc (t₀ - η) (t₀ + g / 2)))
    (hβ₂ : ∀ t ∈ Icc (t₀ + g / 2) (t₀ + g + η),
      β₂ t ∈ Icc 0 (ℓ₂ - η / 4) ×ˢ Icc (-η) (-(η / 2)) ∧ deriv β₂ t ≠ 0 ∧
      ((β₂ t).2 = -(η / 2) → t = t₀ + g / 2))
    (hβ₂i : InjOn (fun t => (β₂ t).2) (Icc (t₀ + g / 2) (t₀ + g + η))) :
    ∃ P' : ℝ → S.carrier, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ P' ∧ Periodic P' 1 ∧
      (∀ t ∈ Icc (t₀ + g + η) (t₀ - η + 1), P' t = L.shadow i t) ∧
      (∀ t ∈ Icc (t₀ - η) (t₀ + g + η),
        (curveVelocity (𝓡 2) P' t : EuclideanSpace ℝ (Fin 2)) ≠ 0) ∧
      InjOn P' (Icc (t₀ - η) (t₀ + g + η)) ∧
      (∀ t ∈ Icc (t₀ - η) (t₀ + g / 2), P' =ᶠ[𝓝 t] c₁ ∘ β₁) ∧
      ∀ t ∈ Icc (t₀ + g / 2) (t₀ + g + η), P' =ᶠ[𝓝 t] c₂ ∘ β₂ := by
  set a := t₀ - η with ha
  set b := t₀ + g + η with hb
  set m := t₀ + g / 2 with hm
  have ham : a < m := by linarith
  have hmb : m < b := by linarith
  have hC : ∀ {ℓ : ℝ}, Icc 0 (ℓ + ρ) ×ˢ Icc (-ρ) ρ ⊆ edgeRect ℓ r := fun {ℓ} z hz' =>
    mem_edgeRect.2 ⟨⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩, by linarith [hz'.2.1],
      by linarith [hz'.2.2]⟩
  have hβ₁C : MapsTo β₁ (Icc a m) (Icc 0 (ℓ₁ + ρ) ×ˢ Icc (-ρ) ρ) := fun t ht =>
    prod_mono (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) (by linarith))
      (hβ₁ t ht).1
  have hβ₂C : MapsTo β₂ (Icc m b) (Icc 0 (ℓ₂ + ρ) ×ˢ Icc (-ρ) ρ) := fun t ht =>
    prod_mono (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) (by linarith))
      (hβ₂ t ht).1
  set Q : ℝ → S.carrier := fun t => if t ≤ m then c₁ (β₁ t) else c₂ (β₂ t)
  have hjoin' : ∀ᶠ t in 𝓝 m, c₁ (β₁ t) = c₂ (β₂ t) := hjoin.mono fun t ⟨x, y, hx, hy, e₁, e₂⟩ => by
    rw [e₁, e₂, h₁.finish_turn h₂ (by linarith) (by linarith)]
  have hQ₁ : ∀ t ∈ Icc a m, Q =ᶠ[𝓝 t] c₁ ∘ β₁ := fun t ht => by
    rcases ht.2.eq_or_lt with e | hlt
    · rw [e]
      filter_upwards [hjoin'] with s hs
      by_cases h : s ≤ m
      · exact if_pos h
      · simp only [Q, if_neg h, comp_apply, hs]
    · filter_upwards [Iio_mem_nhds hlt] with s hs
      exact if_pos (le_of_lt hs)
  have hQ₂ : ∀ t ∈ Icc m b, Q =ᶠ[𝓝 t] c₂ ∘ β₂ := fun t ht => by
    rcases ht.1.eq_or_lt with e | hlt
    · rw [← e]
      filter_upwards [hjoin'] with s hs
      by_cases h : s ≤ m
      · simp only [Q, if_pos h, comp_apply, hs]
      · exact if_neg h
    · filter_upwards [Ioi_mem_nhds hlt] with s hs
      exact if_neg (not_le.2 hs)
  have harm₁ : ∀ v, |v| < r → c₁ (0, v) = L.shadow i (t₀ + v) := fun v hv => by
    simpa using h₁.apply_zero_start hX (.inl rfl) hv
  have harm₂ : ∀ v, |v| < r → c₂ (0, v) = L.shadow i (t₀ + g - v) := fun v hv => by
    simpa [sub_eq_add_neg] using h₂.apply_zero_start hY (.inr rfl) hv
  obtain ⟨P', hP', hper, hout, hgerm⟩ := exists_periodic_piece (Q := Q)
    (L.contMDiff_shadow i) (fun t => by simpa using L.shadow_add_int i t 1) (ham.trans hmb)
    (by linarith)
    (fun t ht => by
      rcases le_total t m with h | h
      · exact ((h₁.smoothOn.contMDiffAt ((isOpen_edgeRect _ _).mem_nhds
          (hC (hβ₁C ⟨ht.1, h⟩)))).comp t hβ₁s.contMDiff.contMDiffAt).congr_of_eventuallyEq
          (hQ₁ t ⟨ht.1, h⟩)
      · exact ((h₂.smoothOn.contMDiffAt ((isOpen_edgeRect _ _).mem_nhds
          (hC (hβ₂C ⟨h, ht.2⟩)))).comp t hβ₂s.contMDiff.contMDiffAt).congr_of_eventuallyEq
          (hQ₂ t ⟨h, ht.2⟩))
    (by
      filter_upwards [hQ₁ a ⟨le_rfl, ham.le⟩, hβa, ball_mem_nhds a hη] with t e₁ e₂ ht
      rw [mem_ball, Real.dist_eq, abs_lt] at ht
      rw [e₁, comp_apply, e₂, harm₁ _ (abs_lt.2 ⟨by linarith, by linarith⟩), add_sub_cancel])
    (by
      filter_upwards [hQ₂ b ⟨hmb.le, le_rfl⟩, hβb, ball_mem_nhds b hη] with t e₁ e₂ ht
      rw [mem_ball, Real.dist_eq, abs_lt] at ht
      rw [e₁, comp_apply, e₂, harm₂ _ (abs_lt.2 ⟨by linarith, by linarith⟩), sub_sub_cancel])
  have hP₁ : ∀ t ∈ Icc a m, P' =ᶠ[𝓝 t] c₁ ∘ β₁ := fun t ht =>
    (hgerm t ⟨ht.1, by linarith [ht.2]⟩).trans (hQ₁ t ht)
  have hP₂ : ∀ t ∈ Icc m b, P' =ᶠ[𝓝 t] c₂ ∘ β₂ := fun t ht =>
    (hgerm t ⟨by linarith [ht.1], ht.2⟩).trans (hQ₂ t ht)
  -- the piece is embedded
  have hinj : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, P' s = P' t → s = t := by
    have h11 : ∀ {s t}, s ∈ Icc a m → t ∈ Icc a m → P' s = P' t → s = t := fun {s t} hs ht e => by
      rw [(hP₁ s hs).eq_of_nhds, (hP₁ t ht).eq_of_nhds] at e
      exact hβ₁i hs ht (congrArg Prod.snd (hinj₁ (hC (hβ₁C hs)) (hC (hβ₁C ht)) e))
    have h22 : ∀ {s t}, s ∈ Icc m b → t ∈ Icc m b → P' s = P' t → s = t := fun {s t} hs ht e => by
      rw [(hP₂ s hs).eq_of_nhds, (hP₂ t ht).eq_of_nhds] at e
      exact hβ₂i hs ht (congrArg Prod.snd (hinj₂ (hC (hβ₂C hs)) (hC (hβ₂C ht)) e))
    have h12 : ∀ {s t}, s ∈ Icc a m → t ∈ Icc m b → P' s = P' t → s = t := fun {s t} hs ht e => by
      rw [(hP₁ s hs).eq_of_nhds, (hP₂ t ht).eq_of_nhds] at e
      obtain ⟨⟨-, hs₁, hs₂⟩, -, hle, hm₁⟩ := hβ₁ s hs
      obtain ⟨⟨-, ht₁, ht₂⟩, -, hm₂⟩ := hβ₂ t ht
      obtain ⟨e₁, -⟩ := hthin _ ⟨(hβ₁C hs).1, by linarith, by linarith⟩ _
        ⟨(hβ₂C ht).1, by linarith, by linarith⟩ e
      exact (hm₁ (by linarith)).trans (hm₂ (by linarith)).symm
    intro s hs t ht e
    rcases le_total s m with h | h <;> rcases le_total t m with h' | h'
    exacts [h11 ⟨hs.1, h⟩ ⟨ht.1, h'⟩ e, h12 ⟨hs.1, h⟩ ⟨h', ht.2⟩ e,
      (h12 ⟨ht.1, h'⟩ ⟨h, hs.2⟩ e.symm).symm, h22 ⟨h, hs.2⟩ ⟨h', ht.2⟩ e]
  refine ⟨P', hP', hper, hout, fun t ht => ?_, fun s hs t ht => hinj s hs t ht, hP₁, hP₂⟩
  rcases le_total t m with h | h
  · exact h₁.curveVelocity_ne_zero (hβ₁s.differentiable (by simp) t).hasDerivAt
      (hβ₁ t ⟨ht.1, h⟩).2.1 (hC (hβ₁C ⟨ht.1, h⟩)) (hP₁ t ⟨ht.1, h⟩)
  · exact h₂.curveVelocity_ne_zero (hβ₂s.differentiable (by simp) t).hasDerivAt
      (hβ₂ t ⟨h, ht.2⟩).2.1 (hC (hβ₂C ⟨h, ht.2⟩)) (hP₂ t ⟨h, ht.2⟩)

/-- The side `[t₀, t₀ + g]` of a triangle of a cellular link, whose other sides are the edges
from its crossings at `p₁` and `p₂` to the third crossing, is homotopic, with short arms at both
ends, to an embedded piece that meets the rest only in two points, beyond the third crossing,
first the strand of `p₂` and then that of `p₁`, with the signs of the old crossings with them. -/
theorem IsCellular.exists_trianglePiece (hc : L.IsCellular) {i : Fin L.numComponents}
    {p₁ p₂ : Fin L.numComponents × ℝ} {t₀ g δ₁ δ₂ ℓ₁ ℓ₂ r ρ : ℝ}
    {ψX ψY ψz c₀ c₁ c₂ : ℝ × ℝ → S.carrier} (hδ₁ : δ₁ = 1 ∨ δ₁ = -1) (hδ₂ : δ₂ = 1 ∨ δ₂ = -1)
    (hX : L.IsCrossingMap (i, t₀) p₁ ψX r) (hY : L.IsCrossingMap (i, t₀ + g) p₂ ψY r)
    (hz : L.IsCrossingMap (p₁.1, p₁.2 + δ₁ * ℓ₁) (p₂.1, p₂.2 + δ₂ * ℓ₂) ψz r)
    (h₀ : L.IsEdgeStrip (i, t₀) 1 g δ₁ δ₂ ψX ψY c₀ r)
    (h₁ : L.IsEdgeStrip p₁ δ₁ ℓ₁ 1 (-δ₂) (ψX ∘ Prod.swap) ψz c₁ r)
    (h₂ : L.IsEdgeStrip p₂ δ₂ ℓ₂ (-1) (-δ₁) (ψY ∘ Prod.swap) (ψz ∘ Prod.swap) c₂ r)
    (hinj₁ : InjOn c₁ (edgeRect ℓ₁ r)) (hinj₂ : InjOn c₂ (edgeRect ℓ₂ r))
    (hsignY : 0 < δ₁ ↔ (IsPositiveMapAt ψY 0 ↔ IsPositiveMapAt ψz 0))
    (hsignX : 0 < δ₂ ↔ (IsPositiveMapAt ψX 0 ↔ IsPositiveMapAt ψz 0))
    (hρ : 0 < ρ) (hρr : 2 * ρ < r) (hg : g + 2 * ρ < 1)
    {W : Set S.carrier} (hWc : L.shadowImageᶜ ⊆ W)
    (hWT : ∀ t ∈ Icc (t₀ - ρ) (t₀ + g + ρ), L.shadow i t ∈ W)
    (hW₁ : MapsTo c₁ (Icc 0 (ℓ₁ + ρ) ×ˢ Icc (-ρ) ρ) W)
    (hW₂ : MapsTo c₂ (Icc 0 (ℓ₂ + ρ) ×ˢ Icc (-ρ) ρ) W)
    (hmeet : ∀ u ∈ Icc 0 (ℓ₁ + ρ), ∀ u' ∈ Icc 0 (ℓ₂ + ρ),
      L.shadow p₁.1 (p₁.2 + δ₁ * u) = L.shadow p₂.1 (p₂.2 + δ₂ * u') → u = ℓ₁ ∧ u' = ℓ₂) :
    ∃ (η τY τX : ℝ) (P' : ℝ → S.carrier), 0 < η ∧ η < ρ ∧ t₀ - η ≤ τY ∧ τY < τX ∧
      τX ≤ t₀ + g + η ∧ ContMDiff 𝓘(ℝ) (𝓡 2) ∞ P' ∧ Periodic P' 1 ∧
      (∀ t ∈ Icc (t₀ + g + η) (t₀ - η + 1), P' t = L.shadow i t) ∧
      (∀ t ∈ Icc (t₀ - η) (t₀ + g + η),
        (curveVelocity (𝓡 2) P' t : EuclideanSpace ℝ (Fin 2)) ≠ 0) ∧
      (P' τY = L.shadow p₂.1 (p₂.2 + δ₂ * (ℓ₂ + η / 4)) ∧
        LinearIndependent ℝ ![(curveVelocity (𝓡 2) P' τY : EuclideanSpace ℝ (Fin 2)),
          L.shadowVelocity p₂.1 (p₂.2 + δ₂ * (ℓ₂ + η / 4))] ∧
        (IsPositiveFrame (S.orientation.orient (P' τY))
          (planeFrame (curveVelocity (𝓡 2) P' τY)
            (L.shadowVelocity p₂.1 (p₂.2 + δ₂ * (ℓ₂ + η / 4)))) ↔ IsPositiveMapAt ψY 0)) ∧
      (P' τX = L.shadow p₁.1 (p₁.2 + δ₁ * (ℓ₁ + η / 4)) ∧
        LinearIndependent ℝ ![(curveVelocity (𝓡 2) P' τX : EuclideanSpace ℝ (Fin 2)),
          L.shadowVelocity p₁.1 (p₁.2 + δ₁ * (ℓ₁ + η / 4))] ∧
        (IsPositiveFrame (S.orientation.orient (P' τX))
          (planeFrame (curveVelocity (𝓡 2) P' τX)
            (L.shadowVelocity p₁.1 (p₁.2 + δ₁ * (ℓ₁ + η / 4)))) ↔ IsPositiveMapAt ψX 0)) ∧
      (∀ t ∈ Icc (t₀ - η) (t₀ + g + η), ∀ q : Fin L.numComponents × ℝ,
        Function.update L.shadow i P' q.1 q.2 = P' t → SameParam q (i, t) ∨
          t = τY ∧ SameParam q (p₂.1, p₂.2 + δ₂ * (ℓ₂ + η / 4)) ∨
          t = τX ∧ SameParam q (p₁.1, p₁.2 + δ₁ * (ℓ₁ + η / 4))) ∧
      IntervalHomotopic W (t₀ - η) (t₀ + g + η) (L.shadow i) P' := by
  have hg0 : 0 < g := by linarith [h₀.pos, h₀.two_mul_lt]
  have hℓ₁ : r < ℓ₁ := by linarith [h₁.pos, h₁.two_mul_lt]
  have hℓ₂ : r < ℓ₂ := by linarith [h₂.pos, h₂.two_mul_lt]
  obtain ⟨θ, hθ, hthin⟩ := h₁.exists_thin hδ₁ hδ₂ hz h₂ (by linarith) hmeet
  obtain ⟨η, hη, hηρ, hηθ, hηg⟩ : ∃ η, 0 < η ∧ η < ρ ∧ η < θ ∧ 4 * η < g :=
    ⟨min (min ρ θ) g / 5, div_pos (lt_min (lt_min hρ hθ) hg0) (by norm_num),
      by linarith [min_le_left (min ρ θ) g, min_le_left ρ θ],
      by linarith [min_le_left (min ρ θ) g, min_le_right ρ θ],
      by linarith [min_le_right (min ρ θ) g]⟩
  obtain ⟨β₁, β₂, τY, τX, hβ₁s, hβ₂s, hβa, hβb, hjoin, hβ₁, hβ₁i, hβ₂, hβ₂i, hτY0, hτlt, hτXm,
    hβY, hβX, ⟨dY, hdY, hdY'⟩, ⟨dX, hdX, hdX'⟩⟩ :=
    exists_trianglePath t₀ (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) hη hηg (by linarith) (by linarith)
  obtain ⟨P', hP', hper, hout, himm, hinj, hP₁, hP₂⟩ := exists_embeddedPiece hX hY h₁ h₂ hinj₁
    hinj₂ hthin hρr hη hηρ hηθ hg0 hg hβ₁s hβ₂s hβa hβb hjoin
    (fun t ht => ⟨(hβ₁ t ht).1, (hβ₁ t ht).2.1, (hβ₁ t ht).2.2.1, (hβ₁ t ht).2.2.2.2.2.2⟩)
    hβ₁i hβ₂ hβ₂i
  set a := t₀ - η with ha
  set b := t₀ + g + η with hb
  set m := t₀ + g / 2 with hm
  have hmb : m < b := by linarith
  have hC : ∀ {ℓ : ℝ}, Icc 0 (ℓ + ρ) ×ˢ Icc (-ρ) ρ ⊆ edgeRect ℓ r := fun {ℓ} z hz' =>
    mem_edgeRect.2 ⟨⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩, by linarith [hz'.2.1],
      by linarith [hz'.2.2]⟩
  have hβ₁C : MapsTo β₁ (Icc a m) (Icc 0 (ℓ₁ + ρ) ×ˢ Icc (-ρ) ρ) := fun t ht =>
    prod_mono (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) (by linarith))
      (hβ₁ t ht).1
  have hβ₂C : MapsTo β₂ (Icc m b) (Icc 0 (ℓ₂ + ρ) ×ˢ Icc (-ρ) ρ) := fun t ht =>
    prod_mono (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) (by linarith))
      (hβ₂ t ht).1
  -- the two crossings
  have hτYI : τY ∈ Icc a m := ⟨hτY0, by linarith⟩
  have hτXI : τX ∈ Icc a m := ⟨by linarith, hτXm⟩
  have hy4 : |(-(η / 4))| < r := by
    rw [abs_neg, abs_of_pos (by linarith)]
    linarith
  have hplace : p₂.2 + δ₂ * ℓ₂ + -δ₂ * -(η / 4) = p₂.2 + δ₂ * (ℓ₂ + η / 4) := by ring
  have hY' := h₁.meets_finish hδ₁ hδ₂ hX hz hβY hy4 hdY hdY' (hP₁ τY hτYI)
  simp only [hplace] at hY'
  have hX' := h₁.meets_axis hδ₁ hX hβX ⟨by linarith, by linarith⟩ hdX hdX' (hP₁ τX hτXI)
  refine ⟨η, τY, τX, P', hη, hηρ, hτY0, hτlt, hτXI.2.trans hmb.le, hP', hper, hout, himm,
    ⟨hY'.1, hY'.2.1, hY'.2.2.trans ?_⟩, hX', fun t ht q hq => ?_,
    hc.intervalHomotopic_trianglePath hX hY h₀ h₁ h₂ hη hηρ hρr hWc hWT hW₁ hW₂
      hβ₁s.continuous hβ₂s.continuous hβ₁C hβ₂C (hβa.eq_of_nhds.trans (by simp [ha]))
      (hβb.eq_of_nhds.trans (by simp [hb])) hjoin.self_of_nhds
      (fun t ht => (hP₁ t ht).eq_of_nhds) fun t ht => (hP₂ t ht).eq_of_nhds⟩
  · have key : ∀ X Y Z : Prop, ((¬X ↔ (Y ↔ Z)) ↔ ¬(X ↔ Z)) ↔ Y := fun X Y Z => by
      by_cases hX : X <;> by_cases hY : Y <;> by_cases hZ : Z <;>
        simp only [hX, hY, hZ, not_true, not_false_eq_true, iff_self, iff_false, iff_true]
    rw [hsignY, hsignX]
    exact key _ _ _
  · -- what the piece meets
    rcases L.sameParam_or_update_eq hper hout q with ⟨s, hs, hsame, e⟩ | ⟨hnot, e⟩
    · exact .inl (hinj hs ht (e.symm.trans hq) ▸ hsame)
    rw [e] at hq
    rcases le_total t m with h | h
    · have ht' : t ∈ Icc a m := ⟨ht.1, h⟩
      rw [(hP₁ t ht').eq_of_nhds, comp_apply] at hq
      obtain ⟨⟨-, hy₁, hy₂⟩, -, -, hzero, hfin, haxis, -⟩ := hβ₁ t ht'
      have habs : |(β₁ t).2| < r := abs_lt.2 ⟨by linarith, by linarith⟩
      rcases h₁.eq_shadow _ (hC (hβ₁C ht')) q hq with ⟨e, h'⟩ | e | e
      · obtain rfl := haxis e
        exact .inr (.inr ⟨rfl, by simpa [hβX] using h'⟩)
      · exfalso
        have e' := hzero e
        exact hnot _ ⟨by linarith, by linarith⟩ (h₁.sameParam_of_start hX (.inl rfl) habs e
          (by linarith) hq)
      · obtain rfl := hfin e
        have h' := h₁.sameParam_of_finish hz (hδ₂.symm.imp
          (by simp +contextual) (by simp +contextual))
          habs e (by rw [hβY]; simp only; linarith) hq
        rw [hβY] at h'
        exact .inr (.inl ⟨rfl, hplace ▸ h'⟩)
    · exfalso
      have ht' : t ∈ Icc m b := ⟨h, ht.2⟩
      rw [(hP₂ t ht').eq_of_nhds, comp_apply] at hq
      obtain ⟨⟨⟨-, hx₂⟩, hy₁, hy₂⟩, -⟩ := hβ₂ t ht'
      have habs : |(β₂ t).2| < r := abs_lt.2 ⟨by linarith, by linarith⟩
      rcases h₂.eq_shadow _ (hC (hβ₂C ht')) q hq with ⟨e, -⟩ | e | e
      · linarith
      · exact hnot _ ⟨by linarith, by linarith⟩ (h₂.sameParam_of_start hY (.inr rfl) habs e
          (by linarith) hq)
      · linarith

end SurfaceLink

end Canon

end
