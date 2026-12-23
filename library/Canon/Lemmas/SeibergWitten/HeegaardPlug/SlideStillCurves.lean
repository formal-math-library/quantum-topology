/-
The wide curves of slides at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrozenLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaceOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripsAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom

/-!
# Slides at rest

The lines over a surface whose strips follow lines at rest have a wide curve that consists of lines
at rest. So do the static curves at the ends of a slide.

## Main results

In the namespace `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips`:

* `isStillCurve`: **the wide curves of slides at rest**.
* `isStillCurve_freeze`: **the static curves at the ends of slides**.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {s : FineScale w d} {τ : Fin g ≃ Fin g} {v : Fin g → ℂ}
  {x' : Fin g ⊕ Fin g → ℝ} {ξ f : Fin g ⊕ Fin g → ℝ → ℝ} {F₁ : Fin g → ℂ → ℝ × M}
  {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {K ℓ : ℝ} {G₀ : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {π₀ : ℝ × M → ℂ} {L₀ L₀' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n₁ n' : Fin g → ℂ → ℂ} {S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {X : WideCurve M g} {x : SymmetricProductSpace S g}
  {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {G G₁ G₂ : ExactField o} {k m n : ℕ}
  {δ₁ η₁ δ₀ K₁ κ h : ℝ} {B₁ : Fin g → Set ℝ} {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁}
  {Z : StripSize g}

omit [T2Space M] [RiemannSurface S] [Nonempty S] in
/-- The fields point into the direction of the surface along the strips. -/
theorem exists_field_eq (hR : R.HasStrips s K₁ κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q) (hroom : R.HasRoom s)
    {i : Fin g} {z : ℂ} (hz : z.re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i)) - 8 * μ)
      (1 - N.rayPlace s s.strip (.inl i) + 8 * μ)) (t : ℝ) :
    ∃ k : ℝ, 0 < k ∧ (R.field t).field (F₁ i z).2 = k • R.unit t (F₁ i z).2 := by
  obtain ⟨h1, -, -, h2⟩ := hR.mem_surface i z hz
  obtain ⟨W, -, hSW, hW⟩ := hroom.exists_isOpen
  refine ⟨_, (R.isFilled t).pos _, (R.isFilled t).field_eq _ fun h3 => ?_⟩
  obtain ⟨k, r, hr, h4⟩ := hW _ h1 (hSW (interior_subset (R.hasSurface.subset_interior h3)))
  refine h2 k ⟨_, ?_, h4⟩
  have h5 := norm_spacePoint_sq ((r : ℂ), 0)
  simp at h5
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg (spacePoint ((r : ℂ), 0)), hr.1, hr.2]

omit [MeasurableSpace M] [BorelSpace M] [Nonempty S] in
/-- The strips begin behind the axes. -/
private theorem rayPlace_lt_axisPlace (N : AlignedField F A H P ν ε δ μ B) (hs : 156 ≤ s.room)
    (hw : 0 < w) (hd : 2 < d) (hμ : 0 < μ) (hε : ε ∈ Ioc 0 (1 / 4)) (j : Fin g ⊕ Fin g) :
    N.rayPlace s s.strip j < N.axisPlace 0 j ∧ N.axisPlace 0 j < 0 := by
  have hlen := (s.hasLongRay_strip hs).add_le_tubeLength
  have hlt := (s.hasLongRay_strip hs).lt
  have h1 := N.rayPlace_add_le hs hw hd ⟨hε.1.le, by linarith [hε.2]⟩ hμ zero_le_one (r := s.strip)
    (r' := s.strip + 1) le_rfl (by linarith [s.hasLongRay.nine_le]) j
  exact ⟨by linarith [h1.1, h1.2], N.axisPlace_zero_neg (by linarith) (by linarith [hε.2]) hμ j⟩

/-- **The wide curves of slides at rest** consist of lines at rest. -/
theorem isStillCurve (hR : R.HasStrips s K₁ κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q) (hroom : R.HasRoom s)
    (hF : N.FollowLines e τ v x' (N.rayPlace s s.strip) ξ f F₁ E m₁ c₁ A₁ A₁' Q univ)
    (hZ : N.IsStripSize s Z)
    (hX : IsStripCurve he u K Z.r ℓ τ (fun i s => if s then (v i)⁻¹ else 1) G₀ Z.p Z.q' F₁ E m₁ c₁
      A₁ A₁' Q π₀ L₀ L₀' k' n₁ n' S₂ X) (hXv : X.v = R.unit)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => X.σ p.1 p.2)
    (hσ0 : ∀ t, X.σ t = X.σ 0) (hG : (R.field 0).field = G.field)
    (hx : ∀ p, p ∈ points x ↔ ∃ i, P (.inl i) (x' (.inl i)) = p)
    (hv : ∀ i, IsCorner P ν x' i (τ i) (v i)) (hD : IsPlugDiagram a b c T)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j)) (hG₀ : Continuous G₀)
    (hW : ∀ i, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
      closedBall c r ⊆ φ.target → x ∈ onePoint φ c r g → P (.inl i) (x' (.inl i)) ∈ φ.source →
      ‖φ (P (.inl i) (x' (.inl i))) - c‖ < r → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ b : EuclideanSpace ℂ (Fin g), let k := Sum.inr (α := Fin g) (τ i)
        fderiv ℝ (fun v => coordinate φ c r ((extChartAt 𝓘(ℝ, Fin g → ℂ) x).symm v))
            (extChartAt 𝓘(ℝ, Fin g → ℂ) x x) (W (discPlace ε μ s).re b) =
          fderiv ℝ (fun y => φ (P k y)) (x' k) (collarFrame (ν k) (x' k) (G₀ s b i)))
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right)
    (hB : H.radius 0 < B) (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4))
    (hℓ : ℓ ∈ Ioc 0 (1 / 2)) : N.IsStillCurve s G x W ξ f X := by
  rw [hZ.r_eq, hZ.p_eq, hZ.q'_eq] at hX
  refine hF.isStillCurve hX hσ hσ0 hR.followsAxis hR.frame_eq (fun i z hz => ?_) hx hv hD hP hG₀ hW
    hs hw hd hH hB hμ hδ hε hℓ (rayPlace_lt_axisPlace N hs hw hd hμ hε)
  rw [← hG, hXv]
  exact hR.exists_field_eq hroom ⟨by simpa using by linarith [hz.1],
    by simpa using by linarith [hz.2]⟩ 0

/-- **The static curves at the ends of slides** consist of lines at rest. Their strips are those of
one time `r` of rest, continued to all times. -/
theorem isStillCurve_freeze (hR : R.HasStrips s K₁ κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q)
    (hroom : R.HasRoom s) {J : Set ℝ}
    (hF : N.FollowLines e τ v x' (N.rayPlace s s.strip) ξ f F₁ E m₁ c₁ A₁ A₁' Q J) {r t₀ : ℝ}
    (hr : (1 - 2 * ε) * r ∈ J) (hZ : N.IsStripSize s Z)
    (hX : let z₀ (z : ℂ) : ℂ := ⟨z.re, r⟩
      IsStripCurve he u K Z.r ℓ τ (fun i s => if s then (v i)⁻¹ else 1) G₀ Z.p Z.q'
        (fun i z => (Z.c * z.im, (F₁ i (z₀ z)).2)) (fun i z => E i (z₀ z)) (fun i z => m₁ i (z₀ z))
        (fun i z => c₁ i (z₀ z)) (fun i z => A₁ i (z₀ z)) (fun i z => A₁' i (z₀ z))
        (fun i z => Q i (z₀ z)) π₀ L₀ L₀' k' n₁ n' S₂ X)
    (hXv : ∀ i (z : ℂ), z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (Z.q' i true + 2 * Z.r) →
      X.v 0 (F₁ i ⟨z.re, r⟩).2 = R.unit t₀ (F₁ i ⟨z.re, r⟩).2)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => X.σ p.1 p.2)
    (hσ0 : ∀ t, X.σ t = X.σ 0) (hG : (R.field t₀).field = G.field)
    (hx : ∀ p, p ∈ points x ↔ ∃ i, P (.inl i) (x' (.inl i)) = p)
    (hv : ∀ i, IsCorner P ν x' i (τ i) (v i)) (hD : IsPlugDiagram a b c T)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j)) (hG₀ : Continuous G₀)
    (hW : ∀ i, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
      closedBall c r ⊆ φ.target → x ∈ onePoint φ c r g → P (.inl i) (x' (.inl i)) ∈ φ.source →
      ‖φ (P (.inl i) (x' (.inl i))) - c‖ < r → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ b : EuclideanSpace ℂ (Fin g), let k := Sum.inr (α := Fin g) (τ i)
        fderiv ℝ (fun v => coordinate φ c r ((extChartAt 𝓘(ℝ, Fin g → ℂ) x).symm v))
            (extChartAt 𝓘(ℝ, Fin g → ℂ) x x) (W (discPlace ε μ s).re b) =
          fderiv ℝ (fun y => φ (P k y)) (x' k) (collarFrame (ν k) (x' k) (G₀ s b i)))
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hH : s.handle.IsRaised H s.left s.right)
    (hB : H.radius 0 < B) (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4))
    (hℓ : ℓ ∈ Ioc 0 (1 / 2)) : N.IsStillCurve s G x W ξ f X := by
  rw [hZ.r_eq, hZ.p_eq, hZ.q'_eq, hZ.c_eq] at hX
  rw [hZ.r_eq, hZ.q'_eq] at hXv
  have haxis := rayPlace_lt_axisPlace N hs hw hd hμ hε
  refine (hF.freeze hr fun j => by linarith [haxis j]).isStillCurve hX hσ hσ0
    (fun i j hj => (hR.followsAxis i j hj).freeze r) hR.frame_eq (fun i z hz => ?_) hx hv hD hP hG₀
    hW hs hw hd hH hB hμ hδ hε hℓ haxis
  have hz' : (⟨(z : ℂ).re, r⟩ : ℂ).re ∈ Ioo (N.rayPlace s s.strip (.inr (τ i)) - 8 * μ)
      (1 - N.rayPlace s s.strip (.inl i) + 8 * μ) :=
    ⟨by simpa using by linarith [hz.1], by simpa using by linarith [hz.2]⟩
  rw [← hG, hXv i z ⟨hz'.1.trans_eq' ?_, hz'.2.trans_eq ?_⟩]
  · exact hR.exists_field_eq hroom hz' t₀
  all_goals simp [edgePlaces]; ring

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasStrips
