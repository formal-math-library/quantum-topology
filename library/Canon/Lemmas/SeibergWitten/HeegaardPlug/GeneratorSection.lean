/-
The section of a generator, for a direction that is constant on the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisSpinor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticSection
import Canon.Lemmas.SeibergWitten.SpinorFlow.UnitSpinors

/-!
# The section of a generator

The spinor line bundle of a vector field in the class of a generator has a section that vanishes
along the lines of the generator and along the short orbit. If the direction of the vector field is
constant on the handles, the section is explicit there.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isLabelSection`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- **The section of a generator**, for a direction that is constant on the handles. -/
theorem AlignedField.IsGuided.exists_isLabelSection (hD : IsPlugDiagram a b c T) {E μ' : ℝ}
    (hv : F.IsVariant F.handles F.toExactField E μ') (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hAT : Disjoint A (F.short.image F.short.radius))
    (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hμ : 0 < μ)
    (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
    (hP : ∀ j, ∀ r : ℝ, P j r ∈ range (Sum.elim a b j)) {H₁ H₂ : Set M} (hF : F.HasClasses H₁ H₂)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {K κ ℓ η : ℝ}
    (hℓ : 0 < ℓ) {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) ξ V)
    (hξ : ∀ j s t, (ξ j (s, t)).im = 0 ∧ ξ j (s, t) = ξ j (0, t)) {r₀ r₁ : ℝ} (hr₀ : 1 ≤ r₀)
    (hr₁ : r₀ ≤ r₁) (hk : ∀ r ≥ r₀, H.speed r = 1) (hm : ∀ r ≤ r₁ + 1, 0 < H.rate r)
    (hH₁ : r₁ + 2 ≤ H.tubeLength)
    (hH₂ : ∀ q : ℂ × ℝ, q.1.re ∈ Icc (-1 / 2) r₁ → q.1.im ^ 2 + q.2 ^ 2 ≤ 1 / 16 →
      0 < H.field (spacePoint q) 0 → H.field (spacePoint q) 1 = 0 → H.field (spacePoint q) 2 = 0 →
        0 ≤ q.1.re ∧ q.1.im = 0 ∧ q.2 = 0)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) (hux : ∀ t, SymmetricProductSpace.mk t = x → IsGeneratorSpinClass H₁ H₂
      (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ t)
        (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0)))
    (hfit : N.IsFitting (direction N.isFrame u))
    (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y) (k : ℕ) :
    let v (y : M) : Fin 3 → ℝ := (√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y
    let Z : Set M := {y | (0, y) ∈ N.surface (fun _ => x) ξ}
    let x₀ := N.axisSpinor (direction N.isFrame u)
    ∃ (n₀ : Fin g ⊕ Fin g → Fin 3 → ℝ) (s : M → ℍ[ℝ]) (i₀ : ℤ),
      (∀ j, ∀ y ∈ (N.handle j).target, direction N.isFrame u y = n₀ j) ∧
      (∀ j, ‖x₀ j‖ = 1 ∧ imQ ![zeroSign j, 0, 0] * x₀ j = -(x₀ j * imQ (n₀ j))) ∧
      F.IsLabelSection G (direction N.isFrame u) x k s ∧
      (∀ y, G.field y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧
        imQ (v y) * s y = s y * imQ (direction N.isFrame u y) ∧
        (s y = 0 ↔ y ∈ Z ∨ (k ≠ 0 ∧ ∃ t, y = F.short (t, 0)))) ∧
      (∀ y, (∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint (r, 0)) ≠ y) →
        IsSectionAt N.isFrame u v (fun _ : Unit => F.short.congr hFN) (fun _ => k) (univ ×ˢ Z)
          (fun _ => s) (0, y)) ∧
      (∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)), direction N.isFrame u y = n₀ j ∧
          s y = alphaPart (v y) (n₀ j) ((2 * μ) • x₀ j)) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ < F.short.radius / 2 →
        s (F.short p) = orbitSpinor (exp (2 * π * I * i₀ * p.1) * p.2 ^ k) := by
  intro v Z x₀
  have hR0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  have hlR := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  choose n₀ hn₀ using hfit.exists_eq
  have hx₀ (j) : ‖x₀ j‖ = 1 ∧ imQ ![zeroSign j, 0, 0] * x₀ j = -(x₀ j * imQ (n₀ j)) := by
    rw [← hn₀ j (N.handle j 0) ((N.handle j).map_source ((N.isScaled j).source_eq ▸
      mem_ball_self ((H.radius_pos le_rfl).trans hR0)))]
    exact N.axisSpinor_spec (hfit.dotProduct_self _)
  obtain ⟨⟨p, hp, rfl⟩, q, hq, hpq⟩ := id hx
  obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff q p).1 hpq
  have hS := hG.isMovingCurve_const hD hA hFA hx hℓ hμ ⟨hε.1, by linarith [hε.2]⟩ hd hB
  let D : Set (ℂ × ℝ) :=
    {p | p.1.re ∈ Icc (-1 / 2) r₁ ∧ p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16}
  have hDB (q : ℂ × ℝ) (hq : q ∈ D ∪ {q | q.1.re ∈ Icc 0 (r₁ + 1) ∧ q.1.im = 0 ∧ q.2 = 0}) :
      spacePoint q ∈ ball 0 (H.radius 0) := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (H.radius_pos le_rfl).le,
      norm_spacePoint_sq, ← normSq_eq_norm_sq, normSq_apply]
    obtain ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    · nlinarith
    · rw [h3, h4]
      nlinarith
  have hDn (j) (q : ℂ × ℝ)
      (hq : q ∈ D ∪ {q | q.1.re ∈ Icc 0 (r₁ + 1) ∧ q.1.im = 0 ∧ q.2 = 0}) :
      ∀ᶠ y in 𝓝 (N.handle j (spacePoint q)), direction N.isFrame u y = n₀ j := by
    filter_upwards [(N.handle j).open_target.mem_nhds ((N.handle j).map_source
      ((N.isScaled j).source_eq ▸ ball_subset_ball hR0.le (hDB q hq)))] using hn₀ j
  have hDs : StarConvex ℝ 0 D := starConvex_zero_iff.2 fun q ⟨⟨h1, h2⟩, h3⟩ r hr hr1 => by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_re, smul_im, smul_eq_mul]
    · nlinarith
    · nlinarith
    · nlinarith [mul_le_mul hr1 hr1 hr one_pos.le]
  obtain ⟨s, i₀, h1, h2, h3, h4⟩ := hG.exists_staticSection hD hFA hμ hε hd hB hP hF (σ := 1)
    (τ := τ) hp (fun k => hq (τ k)) hℓ (fun j s t _ => (hξ j s t).2)
    (fun j t _ => (hξ j 0 t).1) hS (r₀ := r₀) (r₁ := r₁ + 1) (by linarith) (by linarith)
    (by linarith) hk (fun r hr => hm r hr.le) hu hu0 (hux _ rfl) (n₀ := n₀) hA hAT hFN
    hfit.eq_of_mem_short (isCompact_setOf_re_mem r₁) hDs
    (fun q hq => hq.1.2.trans_lt (lt_add_one r₁)) (fun q hq => hH₂ q hq.1 hq.2)
    (fun q hq => hDB q (.inl hq)) hDn
    (w₀ := fun j => (2 * μ) • x₀ j)
    (fun j => smul_ne_zero (by positivity) fun h => by simpa [h] using (hx₀ j).1)
    (fun j => by rw [mul_smul_comm, smul_mul_assoc, (hx₀ j).2, smul_neg])
    (half_lt_self F.short.radius_pos) k
  refine ⟨n₀, s, i₀, hn₀, hx₀, ?_, h1, h2,
    fun j q hq hq' => (hDn j q (.inl ⟨hq, hq'⟩)).and (h3 j q ⟨hq, hq'⟩), h4⟩
  exact hG.isLabelSection hD hv hA hAF hμ hε hd hB hx hℓ (contMDiff_direction N.isFrame u hu hu0)
    hfit.dotProduct_self hFN hfit.eq_of_mem_short (half_pos F.short.radius_pos)
    (r₀ := r₀) ⟨by linarith, by linarith⟩ h1 h2 h4

end SeibergWitten.HeegaardPlug
