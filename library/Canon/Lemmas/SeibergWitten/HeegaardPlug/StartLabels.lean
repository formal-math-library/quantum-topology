/-
The start lines of a rigid surface are near generators at early and late times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelInterval
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Labelling
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LateSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantMiddle
import Canon.Lemmas.SeibergWitten.MovingPath.LocalPhases
import Canon.Lemmas.SeibergWitten.VortexSurface.LineEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallNear

/-!
# The labels of the start lines

Some solutions for large multiples of the moving field of a rigid surface are known: their zeros
tend to the surface. So they have common bounds at all times. At early and late times they are near
the two generators of the disc of the surface, from a time on that does not depend on the solution.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.haveBoundsOver`
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.eventually_forall_le_norm_sq`: the
  spinors are large off the zeros of the surface.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.exists_forall_le_norm_sq`: the same
  at early and late times, off the lines of a generator.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.exists_forall_isNearLabel`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open SeibergWitten.LargeField (alphaPart alphaPath betaPart)
open SeibergWitten.MovingPath (HaveBoundsOver exists_le_dist scaledPath)
open SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Bounds

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ ε₀ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x y : SymmetricProductSpace S g} {k m n : ℕ}
  {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}

/-- **The start lines** have common bounds. -/
theorem AlignedField.RigidSurface.AreLines.haveBoundsOver {σ₀ : Option ℂ}
    {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀} (h : R.AreLines y ε₀ x₁ x₂ z)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hu1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    HaveBoundsOver N.isFrame u r (fun i => R.perturbation (r i)) (R.still.unitField R.unit)
      {y | y ∈ R.still.domain → R.still.field y ≠ 0} fun (_ : Unit) i => z (r i) := by
  obtain ⟨p, τ, hτ, hτc, hτd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨σ, hσ, hσ0, hσn⟩ := exists_isNearOver_of_norm_lt N.isFrame hτ.continuous R.zeros
  obtain ⟨E, hE⟩ := h.exists_hasZeroLimit
  obtain ⟨D, hD₁⟩ := h.exists_integral_le
  refine R.haveBoundsOver hu hu1 hD hA hAF hF hκ hℓ hμ hd hε hB hH hq hr hτ.continuous
    hτc.injective hσ hσn (fun _ => hE σ hσ hσ0 r hr) (D := D + 1) ?_
  filter_upwards [hr.eventually h.eventually_isMovingLine, hr.eventually hD₁] with i h2 h3 _
  obtain ⟨⟨-, S, w₀, w₁, -, -, h4⟩, h5⟩ := h2
  exact (eventually_integral_norm_starCurvature_le hu
    (fun t => (isSmoothField_slice h5.smooth t).1) (h4 _ (.inl rfl)).2.1.smooth.1
    h5.tendsto_atBot.1).frequently.mono fun t ht => ht.trans (add_le_add_left (h3 _ (.inl rfl)) 1)

/-- Spinors that are nearly as long as those of the vacuum have a large part `α`. -/
private theorem le_norm_sq_alphaPart {v f e : Fin 3 → ℝ} {φ : ℍ[ℝ]} {κ r l : ℝ} (hr : 1 ≤ r)
    (hκ : 0 ≤ κ) (hκr : 32 * (κ * (1 + κ)) ≤ r) (hl : 1 ≤ κ * l) (hv : v ⬝ᵥ v = 1)
    (hf : f ⬝ᵥ f = 1) (he : e ⬝ᵥ e = 1) (hvf : r • f = (r * l) • v) (hφ : 31 / 32 ≤ ‖φ‖ ^ 2)
    (hβ : r * ‖betaPart v e φ‖ ^ 2 ≤ κ * (l - ‖φ‖ ^ 2 + κ / r)) :
    7 / 8 ≤ ‖alphaPart f e φ‖ ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < l := pos_of_mul_pos_right (by linarith) hκ
  have h1 : f = l • v := by
    have h2 := congrArg (r⁻¹ • ·) hvf
    simpa only [smul_smul, inv_mul_cancel₀ hr0.ne', inv_mul_cancel_left₀ hr0.ne', one_smul] using h2
  have h2 : l * l = 1 := by
    rw [h1, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one] at hf
    exact hf
  obtain rfl : l = 1 := by nlinarith
  rw [one_smul] at h1
  subst h1
  have h3 := LargeField.norm_sq_eq (φ := φ) hf he
  have h4 : κ / r ≤ κ := div_le_self hκ hr
  have h5 : r * ‖betaPart f e φ‖ ^ 2 ≤ r * (1 / 32) := by
    refine hβ.trans ((mul_le_mul_of_nonneg_left (by linarith : _ ≤ 1 + κ) hκ).trans (by linarith))
  linarith [le_of_mul_le_mul_left h5 hr0]

/-- Off the set `A` the perturbation is a multiple of the field of the plug. -/
theorem AlignedField.RigidSurface.perturbation_eq_of_notMem {σ₀ : Option ℂ}
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) (hA : IsClosed A) (hμ : 0 < μ)
    (hB : H.radius 0 < B) (r t : ℝ) {x : M} (hx : x ∉ A) :
    R.perturbation r t x = r • F.field x :=
  congrArg (r • ·) (R.isMovingField.stoppedField_mem (convex_singleton (F.field x))
    isClosed_singleton (x := x) (fun s => ((R.isGuided.eventually_field_eq_of_notMem hμ
      hx).self_of_nhds s).trans (N.field_eq_of_notMem hA hB hx).1) (sq_nonneg (Real.log r)) t)

end Bounds

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ ε₀ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x y : SymmetricProductSpace S g} {k m n : ℕ}
  {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}

/-- **The start lines off the zeros of the surface**: if these zeros are not near the compact set
`Z` at the times in `J`, the spinors are large there. -/
theorem AlignedField.RigidSurface.AreLines.eventually_forall_le_norm_sq
    {σ₀ : Option ℂ} {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀}
    (h : R.AreLines y ε₀ x₁ x₂ z)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hu1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {J : Set ℝ} {Z O : Set M} (hZ : IsCompact Z) (hZA : Disjoint Z A) (hO : IsOpen O) (hZO : Z ⊆ O)
    (hJ : ∀ t ∈ J, ∀ p ∈ R.zeros, |t - p.1| ≤ 1 → p.2 ∉ O) :
    ∀ᶠ i in atTop, ∀ t ∈ J, ∀ x ∈ Z, 7 / 8 ≤ ‖alphaPart (F.field x)
      (direction N.isFrame u x) ((scaledPath (r i) (z (r i)) t).2 x)‖ ^ 2 := by
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  have hZA {x : M} (hx : x ∈ Z) : x ∉ A := disjoint_left.1 hZA hx
  obtain ⟨p, τ, hτ, hτc, hτd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨σ, hσ, hσ0, hσn⟩ := exists_isNearOver_of_norm_lt N.isFrame hτ.continuous R.zeros
  obtain ⟨E, hE⟩ := h.exists_hasZeroLimit
  -- a section with these zeros
  obtain ⟨e, he, h1⟩ := exists_le_dist hτ.continuous hτc.injective hZ.isClosed hO.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hZO)
  obtain ⟨b, hb, h2⟩ := hσn (min 1 (e / 2)) (by positivity)
  have h3 (t) (ht : t ∈ J) (x) (hx : x ∈ Z) : b ≤ ‖σ t x‖ := by
    by_contra! h3
    obtain ⟨q, hq, h4⟩ := h2 (t, x) h3 trivial
    rw [Prod.dist_eq, max_le_iff, le_min_iff, le_min_iff] at h4
    have h5 : dist (τ x) (τ q.2) ≤ e / 2 := h4.2.2
    linarith [h1 x hx q.2 (hJ t ht q hq h4.1.1)]
  obtain ⟨κ', hb'⟩ := h.haveBoundsOver hu hu1 hD hA hAF hF hκ hℓ hμ hd hε hB hH hq hr Z hZ
    fun x hx _ => by
      rw [R.still_field_eq, (N.field_eq_of_notMem hA hB0 (hZA hx)).1]
      exact fun h0 => by simpa [h0] using (N.field_eq_of_notMem hA hB0 (hZA hx)).2
  filter_upwards [hb', (hE σ hσ hσ0 r hr).eventually_isVacuumOff (min b (1 / 32)) (by positivity),
    hr.eventually_ge_atTop 1, hr.eventually_ge_atTop (32 * (κ' * (1 + κ')))] with i h4 h5 h6 h7 t ht
    x hx
  obtain ⟨l, v, h8, h9⟩ := h4
  obtain ⟨h10, h11, -⟩ := h8 t x hx
  have hf := (N.field_eq_of_notMem hA hB0 (hZA hx)).2
  have hr0 : 0 < r i := by linarith
  rw [R.perturbation_eq_of_notMem hA hμ hB0 _ _ (hZA hx)] at h10
  have h12 := h5 t x ((min_le_left _ _).trans (h3 t ht x hx))
  rw [R.perturbation_eq_of_notMem hA hμ hB0 _ _ (hZA hx), smul_dotProduct, dotProduct_smul, hf,
    smul_eq_mul, smul_eq_mul, mul_one, Real.sqrt_mul_self hr0.le] at h12
  refine le_norm_sq_alphaPart (κ := κ') h6 ?_ h7 h11.one_le
    h11.eventually_dotProduct_self.self_of_nhds hf (hu1 x) h10 ?_
    ((h9 ()).1 t x hx).norm_sq_betaField_le
  · exact (MovingPath.derivSize_nonneg _ _ _ _).trans h11.derivSize_length_le
  · have h13 : ‖(scaledPath (r i) (z (r i)) t).2 x‖ ^ 2 = ‖(z (r i) t).2 x‖ ^ 2 / r i := by
      change ‖(√(r i))⁻¹ • (z (r i) t).2 x‖ ^ 2 = _
      rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hr0.le, inv_mul_eq_div]
    rw [h13, le_div_iff₀ hr0]
    nlinarith [min_le_right b (1 / 32)]

variable [RiemannSurface S]

/-- **The start lines off the lines of a generator**: if a compact set in the middle of the plug
does not meet the lines of the generator at an end of the surface, the spinors are large there, from
a time on that does not depend on the line. -/
theorem AlignedField.RigidSurface.AreLines.exists_forall_le_norm_sq
    {σ₀ : Option ℂ} {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀}
    (h : R.AreLines y ε₀ x₁ x₂ z)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hu1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hAt : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      F.winding y = Complex.exp (2 * Real.pi / T * (t * Complex.I)))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 4)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    {y' : SymmetricProductSpace S g}
    (hy' : ∀ W ∈ 𝓝 y', ∃ R, ∀ s ∈ Icc ε (1 - ε), ∀ t ≥ R, narrowDisc ε μ q ⟨s, ς * t⟩ ∈ W)
    {Z : Set M} (hZ : IsCompact Z) (hZF : ∀ x ∈ Z, x ∈ F.middle ∧ F.winding x ≠ 0 ∧
      ∀ p ∈ points y', ∀ t ∈ Ioo 1 2, x ≠ F.page (p, t)) :
    ∃ t₀, ∀ᶠ r in atTop, ∀ t ≥ t₀, ∀ x ∈ Z, 7 / 8 ≤ ‖alphaPart (F.field x)
      (direction N.isFrame u x) ((scaledPath r (z r) (ς * t)).2 x)‖ ^ 2 := by
  obtain ⟨O, hO, hZO, t₀, ht₀⟩ := R.exists_forall_notMem_zeros hD hA hAF hAt hμ hd hε
    (by linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]) hs hq hς hy' hZ
    hZF
  have hς1 : ς * ς = 1 := by obtain rfl | rfl := hς <;> norm_num
  have hJ : ∀ t ∈ (ς * ·) '' Ioi (t₀ + 1), ∀ p ∈ R.zeros, |t - p.1| ≤ 1 → p.2 ∉ O := by
    rintro _ ⟨t, ht, rfl⟩ p hp h1 h2
    refine ht₀ (ς * p.1) ?_ p.2 h2 (by rwa [← mul_assoc, hς1, one_mul])
    rw [abs_le] at h1
    obtain rfl | rfl := hς <;> linarith [h1.1, h1.2, mem_Ioi.1 ht]
  refine ⟨t₀ + 2, eventually_iff_seq_eventually.2 fun r hr => (h.eventually_forall_le_norm_sq hu hu1
    hD hA hAF hF hκ hℓ hμ hd ⟨hε.1, by linarith [hε.2]⟩ hB hH hq hr hZ
    (disjoint_left.2 fun x hx h => disjoint_left.1 hAF h (hZF x hx).1) hO hZO hJ).mono
      fun i hi t ht => hi _ ⟨t, mem_Ioi.2 (by linarith), rfl⟩⟩

/-- **The start lines are near generators** at early and late times, from a time on that does not
depend on the line. -/
theorem AlignedField.RigidSurface.AreLines.exists_forall_isNearLabel
    {σ₀ : Option ℂ} {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀}
    (h : R.AreLines y ε₀ x₁ x₂ z)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hu1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hAt : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      F.winding y = Complex.exp (2 * Real.pi / T * (t * Complex.I)))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 4)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hFt : F.IsThin) (hε₀ : F.IsFine ε₀)
    (hxy : ∀ z ∈ ({x, y} : Set (SymmetricProductSpace S g)),
      z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hqx : ∀ W ∈ 𝓝 x, ∃ R, ∀ s ∈ Icc ε (1 - ε), ∀ t ≥ R, narrowDisc ε μ q ⟨s, -1 * t⟩ ∈ W)
    (hqy : ∀ W ∈ 𝓝 y, ∃ R, ∀ s ∈ Icc ε (1 - ε), ∀ t ≥ R, narrowDisc ε μ q ⟨s, 1 * t⟩ ∈ W)
    {Q : PathSequence o} (hQF : ∀ i, Q.field i = F.toExactField)
    (hQu : Q.direction = direction N.isFrame u) (hQ : ∀ i, Q.path i = scaledPath (r i) (z (r i))) :
    ∃ t₀, ∀ᶠ i in atTop, ∀ t, (t < -t₀ → IsNearLabel Q F ε₀ x k i t) ∧
      (t₀ < t → IsNearLabel Q F ε₀ y m i t) := by
  have hsm : ∀ᶠ i in atTop, IsSmoothFamily (Q.path i) := by
    filter_upwards [hr.eventually h.eventually_isMovingLine] with i hi
    rw [hQ]
    exact ⟨hi.2.smooth.1, ((√(r i))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hi.2.smooth.2⟩
  -- the labels do not change
  have key {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {y' : SymmetricProductSpace S g}
      (hyT : y' ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
      (hy' : ∀ W ∈ 𝓝 y', ∃ R, ∀ s ∈ Icc ε (1 - ε), ∀ t ≥ R, narrowDisc ε μ q ⟨s, ς * t⟩ ∈ W) {l : ℕ}
      (hl : ∀ᶠ i in atTop, ∀ᶠ t in atTop, IsNearLabel Q F ε₀ y' l i (ς * t)) :
      ∃ t₀, ∀ᶠ i in atTop, ∀ t > t₀, IsNearLabel Q F ε₀ y' l i (ς * t) := by
    have hyc (p : S) (hp : p ∈ points y') : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b :=
      mem_circleSet_of_mem_points hyT hp
    have hZ := hε₀.isCompact_screen_inter hyc
    have hZF {x} (hx : x ∈ F.screen ∩ {x | ε₀ ≤ ‖F.winding x‖ ∧ ∀ p ∈ points y',
        ∀ q ∈ chartDisc p ε₀, ∀ t ∈ Ioo 1 2, x ≠ F.page (q, t)}) :=
      And.intro (F.screen_subset_middle hD.lt hx.1)
        (And.intro (norm_pos_iff.1 (hε₀.pos.trans_le hx.2.1)) fun p hp t ht => hx.2.2 p hp p
          ⟨_, mem_ball_self hε₀.pos, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩ t ht)
    obtain ⟨t₀, ht₀⟩ := h.exists_forall_le_norm_sq hu hu1 hD hA hAF hAt hF hκ hℓ hμ hd hε hB hH hs
      hq hς hy' hZ fun x hx => hZF hx
    have hς1 : ς * ς = 1 := by obtain rfl | rfl := hς <;> norm_num
    refine ⟨t₀ + 1, ?_⟩
    filter_upwards [hr.eventually ht₀, hl, hsm] with i h1 h2 h3 t ht
    obtain ⟨t₁, h4, h5⟩ := (h2.and (eventually_gt_atTop (t₀ + 1))).exists
    refine h4.of_isPreconnected hFt hD hε₀ hyc (hQF i) h3 (J := (ς * ·) '' Ioi (t₀ + 1))
      (isPreconnected_Ioi.image _ (by fun_prop)) ⟨t₁, h5, rfl⟩ ⟨t, ht, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩ s' hs' x hx h6 h7
    have h8 := h1 (s + ς * s') ?_ x ⟨hx, h6, h7⟩
    · rw [mul_add, ← mul_assoc, hς1, one_mul] at h8
      rw [alphaPath, Q.direction_eq, hQF, hQ, hQu]
      exact h8
    · obtain rfl | rfl := hς <;>
        linarith [(abs_le.1 hs').1, (abs_le.1 hs').2, mem_Ioi.1 hs]
  -- the labels of the ends
  have hend {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {y' : SymmetricProductSpace S g}
      (hyT : y' ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {l i : ℕ}
      (hi : IsSmoothFamily (Q.path i)) {p : MonopoleFloer.Field M} (hp : IsSmoothField p)
      (hpl : F.HasLabel (direction N.isFrame u) ε₀ y' l (p.1, (√(r i))⁻¹ • p.2)) (hri : 1 ≤ r i)
      (h1 : ∀ᶠ t in atTop, ∀ w, ‖(z (r i) (ς * t)).2 w - p.2 w‖ < 1 / 16) :
      ∀ᶠ t in atTop, IsNearLabel Q F ε₀ y' l i (ς * t) := by
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 h1
    filter_upwards [eventually_ge_atTop (t₁ + 1)] with t ht
    refine hFt.isNearLabel_of_hasLabel hD hε₀ hyT (hQF i) hi fun s hs =>
      ⟨(p.1, (√(r i))⁻¹ • p.2), ⟨hp.1, ((√(r i))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
        hp.2⟩, hQu ▸ hpl, fun w => ?_⟩
    have h2 : ‖(z (r i) s).2 w - p.2 w‖ < 1 / 16 := by
      have h3 : ς * (ς * s) = s := by obtain rfl | rfl := hς <;> ring
      have h4 := ht₁ (ς * s) (by
        obtain rfl | rfl := hς <;> linarith [(abs_le.1 hs).1, (abs_le.1 hs).2]) w
      rwa [h3] at h4
    rw [hQ]
    change ‖(√(r i))⁻¹ • (z (r i) s).2 w - (√(r i))⁻¹ • p.2 w‖ ≤ _
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hri))).trans h2.le
  obtain ⟨t₁, h1⟩ := key (.inr rfl) (hxy x (by simp)) hqx (l := k) (by
    filter_upwards [hr.eventually h.eventually_isMovingLine, hr.eventually h.eventually_hasLabel,
      hsm, hr.eventually_ge_atTop 1] with i h1 h2 h3 h4
    obtain ⟨⟨-, S, w₀, w₁, -, -, h5⟩, h6⟩ := h1
    refine hend (.inr rfl) (hxy x (by simp)) h3 (h5 _ (.inl rfl)).2.1.smooth h2.1 h4 ?_
    simp only [neg_one_mul]
    exact tendsto_neg_atTop_atBot.eventually (h6.tendsto_atBot.2 [] (1 / 16) (by norm_num)))
  obtain ⟨t₂, h2⟩ := key (.inl rfl) (hxy y (by simp)) hqy (l := m) (by
    filter_upwards [hr.eventually h.eventually_isMovingLine, hr.eventually h.eventually_hasLabel,
      hsm, hr.eventually_ge_atTop 1] with i h1 h2 h3 h4
    obtain ⟨⟨-, S, w₀, w₁, -, -, h5⟩, h6⟩ := h1
    obtain ⟨γ, hγ, h7⟩ := h6.exists_tendsto_atTop
    refine hend (.inl rfl) (hxy y (by simp)) h3 (p := gaugeField N.isFrame u γ (x₂ (r i))) ?_ ?_ h4
      ?_
    · exact isSmoothField_gaugeField hu hγ (h5 _ (.inr rfl)).2.1.smooth
    · exact PlugField.HasLabel.of_eq_spinorSMul hu1 hu h2.2 hγ fun w =>
        (spinorSMul_smul _ _ _ _).symm
    · simp only [one_mul]
      exact h7.2 [] (1 / 16) (by norm_num))
  refine ⟨max t₁ t₂, ?_⟩
  filter_upwards [h1, h2] with i h1 h2 t
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · simpa using h1 (-t) (by linarith [le_max_left t₁ t₂])
  · simpa using h2 t ((le_max_right _ _).trans_lt ht)

end SeibergWitten.HeegaardPlug
