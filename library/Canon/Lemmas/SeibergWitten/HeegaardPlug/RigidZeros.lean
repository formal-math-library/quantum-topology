/-
The points of a rigid surface are limits of the zeros of the lines near it.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartLabels
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceZeros

/-!
# The zeros of the lines near a rigid surface

For large perturbations there are lines near the surface of a holomorphic disc of a Heegaard
diagram, or near such a surface and a page outside the plug. The zeros of these lines tend to the
surface. Now we show that there are zeros near each of its points.

## Main results

In the namespace `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines`:

* `eventually_exists_mem_zeroSet`: zeros near each point of the surface.
* `eventually_exists_alphaPart_eq_zero`: zeros near each point of the page.
-/

open Filter HeegaardFloer Manifold Metric MonopoleFloer Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (alphaField fieldDirection zeroSet)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x y : SymmetricProductSpace S g} {k m n : ℕ}
  (hδ₁ : δ₁ ≤ 1 / 10)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0)
  (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
  (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
    F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
  (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
  (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
  (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
  (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
    p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R)
  (hxy : ∀ z ∈ ({x, y} : Set (SymmetricProductSpace S g)),
    z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {G₁' G₂' : ExactField o}
  {E₁ E₂ μ₁ μ₂ : ℝ} (hG₁ : F.IsVariant A G₁' E₁ μ₁) (hG₂ : F.IsVariant A G₂' E₂ μ₂) {ε₀ : ℝ}
  (hε₀ : F.IsFine ε₀) {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
include hδ₁ hu hu0 hD hA hF hκ hℓ hμ hd hε hB hH hs hq hxy hG₁ hG₂ hε₀

/-- **Zeros near each point of a rigid surface**, for the lines near it. -/
theorem AlignedField.RigidSurface.AreLines.eventually_exists_mem_zeroSet {σ₀ : Option ℂ}
    {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀}
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => m) (fun _ => F.short.rotation 0) R.ends (N.surfaceWith q R.curve σ₀) R.σ R.weight
        R.test)
    (h₁ : ∃ s, F.IsLabelSection G₁' (direction N.isFrame u) x k s ∧
      R.still.IsEndSection R.unit R.length R.σ (-1) G₁'.field s)
    (h₂ : ∃ s, F.IsLabelSection G₂' (direction N.isFrame u) y m s ∧
      R.still.IsEndSection R.unit R.length R.σ 1 G₂'.field s)
    (hz : R.AreLines y ε₀ x₁ x₂ z) {p : ℝ × M}
    (hp : p ∈ R.still.surface R.ends (N.surfaceWith q R.curve σ₀))
    (hpO : p.2 ∈ R.still.offZeros fun _ : Unit => R.tube) {U : Set (ℝ × M)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ r in atTop, ∃ p' ∈ U, p' ∈ zeroSet N.isFrame u (R.perturbation r) (z r) := by
  refine eventually_iff_seq_eventually.2 fun r hr => ?_
  have hdir := contMDiff_direction N.isFrame u hu hu0
  have hn (y : M) := dotProduct_direction_self N.isFrame u (hu0 y)
  have hBc : H.core < B := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  obtain ⟨p, τ, hτ, hτc, hτd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨σ, hσ, hσ0, hσn⟩ := exists_isNearOver_of_norm_lt N.isFrame hτ.continuous R.zeros
  obtain ⟨E, hE⟩ := hz.exists_hasZeroLimit
  obtain ⟨D, hD₁⟩ := hz.exists_integral_le
  have hE' := hE σ hσ hσ0 r hr
  have hb := hz.haveBoundsOver hdir hn hD hA hG₁.disjoint hF hκ hℓ hμ hd hε hB hH hq hr
  have hl : ∀ᶠ i in atTop, (∃ᶠ t in atBot, ∃ p, F.HasLabel (direction N.isFrame u) ε₀ x k p ∧
        ∀ w, ‖(√(r i))⁻¹ • (z (r i) t).2 w - p.2 w‖ ≤ 1 / 16) ∧
      ∃ᶠ t in atTop, ∃ p, F.HasLabel (direction N.isFrame u) ε₀ y m p ∧
        ∀ w, ‖(√(r i))⁻¹ • (z (r i) t).2 w - p.2 w‖ ≤ 1 / 16 := by
    filter_upwards [hr.eventually hz.eventually_isMovingLine, hr.eventually hz.eventually_hasLabel,
      hr.eventually hD₁, hr.eventually_ge_atTop 1] with i h2 h3 h4 h5
    obtain ⟨⟨-, S, w₀, w₁, -, -, h6⟩, h7⟩ := h2
    exact (PlugField.frequently_hasLabel hdir hn h5 h7 (h6 _ (.inl rfl)).2.1.smooth h3.1 h3.2
      (h4 _ (.inl rfl))).imp_left fun h => h.mono fun t ht => ht.1
  have hN : R.still.IsSlow (1 / 10) := fun j => ⟨fun t => ((R.isSlow j).1 t).trans (by gcongr),
    fun p hp hp' => ((R.isSlow j).2 p hp hp').trans (by gcongr)⟩
  exact hR.eventually_exists_mem_zeroSet hdir hn R.hasSurface hN hr
    (fun i t _ p hp => R.perturbation_short hμ hBc hH hs _ t (hp.trans_le R.radius_le))
    ⟨hτ, hτc.injective, hτd⟩ (fun η hη => R.exists_dist_le_of_norm_lt hμ hBc hσn hη)
    (z := fun (_ : Fin 2) i => z (r i)) (j := 0) hE'
    (fun A hA hAO => (hb A hA hAO).imp fun κ h => h.mono fun i ⟨l, v, h1, h2⟩ =>
      ⟨l, v, h1, fun _ => h2 ()⟩)
    (fun _ ς => ⟨R.radius / 2, ⟨half_pos R.radius_pos, half_lt_self R.radius_pos⟩,
      R.eventually_hasWinding hμ hBc hu hu0 hD hH hs hxy hG₁ hG₂ h₁ h₂ hr hτ.continuous
        hτc.injective hσn (j := ()) hE' hb hε₀ hl ς⟩) hp hpO hU

/-- **Zeros near each point of the page** of a rigid surface, for the lines near it. -/
theorem AlignedField.RigidSurface.AreLines.eventually_exists_alphaPart_eq_zero {σ₀ : ℂ}
    {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ (some σ₀)}
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => m) (fun _ => F.short.rotation 0) R.ends (N.surfaceWith q R.curve (some σ₀)) R.σ
        R.weight R.test)
    (h₁ : ∃ s, F.IsLabelSection G₁' (direction N.isFrame u) x k s ∧
      R.still.IsEndSection R.unit R.length R.σ (-1) G₁'.field s)
    (h₂ : ∃ s, F.IsLabelSection G₂' (direction N.isFrame u) y m s ∧
      R.still.IsEndSection R.unit R.length R.σ 1 G₂'.field s)
    (hz : R.AreLines y ε₀ x₁ x₂ z) {p : ℝ × M} (hp : p ∈ F.plane σ₀) (hpA : p.2 ∉ A)
    {U : Set (ℝ × M)} (hU : U ∈ 𝓝 p) : ∀ᶠ r in atTop, ∃ p' ∈ U,
      alphaPart (F.field p'.2) (direction N.isFrame u p'.2) ((z r p'.1).2 p'.2) = 0 := by
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  have h0 (y : M) (hy : y ∉ A) := N.field_eq_of_notMem hA hB0 hy
  have hpE : p.2 ∉ R.ends := fun h => by
    obtain ⟨W, -, hW, h1⟩ := R.exists_isOpen
    obtain ⟨j, t, h2, -, h3⟩ :=
      h1 p (.inr hp) (hW (interior_subset (R.hasSurface.subset_interior h)))
    exact hpA (h3 ▸ N.handle_subset j (R.chart_subset j ⟨_, subset_closure h2, rfl⟩))
  have h1 := hz.eventually_exists_mem_zeroSet hδ₁ hu hu0 hD hA hF hκ hℓ hμ hd hε hB hH hs hq hxy hG₁
    hG₂ hε₀ hR h₁ h₂ (p := p) (.inl ⟨.inr hp, hpE⟩) ⟨fun _ h => ?_, fun _ t ht =>
      PlugField.ne_short_of_mem_plane hp t ht.symm⟩
    (inter_mem hU ((hA.isOpen_compl.preimage continuous_snd).mem_nhds hpA))
  · filter_upwards [h1, eventually_gt_atTop 0] with r ⟨p', hp', h2⟩ hr
    refine ⟨p', hp'.1, ?_⟩
    have h3 := (h0 _ hp'.2).2
    have h4 : fieldDirection (R.perturbation r) p'.1 p'.2 = F.field p'.2 := by
      rw [fieldDirection, R.perturbation_eq_of_notMem hA hμ hB0 _ _ hp'.2, smul_dotProduct,
        dotProduct_smul, h3, smul_eq_mul, smul_eq_mul, mul_one, Real.sqrt_mul_self hr.le,
        inv_smul_smul₀ hr.ne']
    have h5 : alphaField N.isFrame u (fieldDirection (R.perturbation r)) (z r) p'.1 p'.2 = 0 := h2
    rwa [alphaField, h4] at h5
  · have h2 := h0 _ hpA
    rw [R.still_field_eq, h2.1] at h
    simpa [h] using h2.2

end SeibergWitten.HeegaardPlug
