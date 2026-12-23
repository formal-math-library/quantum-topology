/-
The ends of the solutions near rigid surfaces have the phases of references.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLine
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence

/-!
# References at the ends of a rigid surface

The solutions near a rigid surface lead from one generator to another one. Their ends have the same
phases as monopoles near these generators, and the degrees of these differ by the number of clocks.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.eventually_exists_isReference_ends`
-/

open Filter HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace
open SeibergWitten.MovingPath (scaledPath)
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {ε₀ : ℝ} {J : Type*} {gen : J → SymmetricProductSpace S g}
  {Q : DataPath M} (hQ1 : ∀ p, Q.direction p ⬝ᵥ Q.direction p = 1) {Z : Set S} (hF : F.IsThin)
  (hε : F.IsFine ε₀) (hZ : IsCompact Z) (hZ1 : Disjoint Z (c.symm '' closedBall 0 1))
  (hZ2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint Z (chartDisc p ε₀))
include hQ1 hF hε hZ hZ1 hZ2

omit [ConnectedSpace M] in
/-- A path that tends to a pair near a generator has its phase in the end. -/
private theorem PlugField.eventually_isClear {r : ℝ} (hr : 1 ≤ r)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {f : Filter ℝ} {z : ℝ → MonopoleFloer.Field M}
    {p : MonopoleFloer.Field M} {x : SymmetricProductSpace S g} {k : ℕ}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hz : ∀ t, IsSmoothField (z t)) (hp : IsSmoothField p)
    (hpx : p ∈ F.labelSet Q.direction ε₀ r x k) (h : TendsToField e f z p) :
    ∀ᶠ t in f, F.IsClear Q.direction Z ((z t).1, (√r)⁻¹ • (z t).2) ∧
      F.phaseClass Q.direction Z ((z t).1, (√r)⁻¹ • (z t).2) (p.1, (√r)⁻¹ • p.2) = 1 := by
  obtain ⟨p', -, hL, hpp⟩ := hpx
  have hs {p : MonopoleFloer.Field M} (hp : IsSmoothField p) : IsSmoothField (p.1, (√r)⁻¹ • p.2) :=
    ⟨hp.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hp.2⟩
  filter_upwards [h.2 [] (1 / 32) (by norm_num)] with t ht
  suffices h3 : ∀ q, ‖(√r)⁻¹ • (z t).2 q - p'.2 q‖ ≤ 1 / 16 from
    ⟨hL.isClear Q.contMDiff_direction hQ1 hε hZ1 hZ2 hx (hs (hz t)) h3, hL.phaseClass_eq_one
      Q.contMDiff_direction hQ1 hε hZ1 hZ2 hx hF hZ (hs (hz t)) h3 (hs hp)
        fun q => (hpp q).le.trans (by norm_num)⟩
  intro q
  have h1 : (√r)⁻¹ • (z t).2 q - p'.2 q =
      (√r)⁻¹ • ((z t).2 q - p.2 q) + ((√r)⁻¹ • p.2 q - p'.2 q) := by
    rw [smul_sub, sub_add_sub_cancel]
  have h2 : ‖(√r)⁻¹ • ((z t).2 q - p.2 q)‖ ≤ 1 / 32 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hr))).trans (ht q).le
  rw [h1]
  linarith [norm_add_le ((√r)⁻¹ • ((z t).2 q - p.2 q)) ((√r)⁻¹ • p.2 q - p'.2 q), hpp q]

variable {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
  {q : ℂ → SymmetricProductSpace S g} {G₁ G₂ : ExactField o} {x y : J} {k m i : ℕ} {σ₀ : Option ℂ}
  [MeasurableSpace M] [BorelSpace M]

/-- **The ends of the start lines** have the phases of references, whose degrees differ by the
number of clocks. -/
theorem AlignedField.RigidSurface.AreLines.eventually_exists_isReference_ends
    {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ (gen x) k m i δ₁ η₁ σ₀}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (h : R.AreLines (gen y) ε₀ x₁ x₂ z) {G₀ : ExactField o} (hQ : IsFieldPath Q G₀)
    (hG₀ : G₀.frame = N.frame) (hQu : direction N.isFrame u = Q.direction)
    (hgen : ∀ j, gen j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hk : k < T)
    (hm : m < T) {v₁ v₂ : J → M → Fin 3 → ℝ} (hv₁ : v₁ x = G₁.field) (hv₂ : v₂ y = G₂.field) :
    ∀ᶠ r in atTop, ∃ w₁ w₂ p, (F.IsReference Q gen v₁ ε₀ r (gen x, k) w₁ p ∧
      ∀ᶠ t in atBot, F.IsClear Q.direction Z (scaledPath r (z r) t) ∧
        F.phaseClass Q.direction Z (scaledPath r (z r) t) w₁ = 1) ∧
      F.IsReference Q gen v₂ ε₀ r (gen y, m) w₂ (p - i) ∧
        ∀ᶠ t in atTop, F.IsClear Q.direction Z (scaledPath r (z r) t) ∧
          F.phaseClass Q.direction Z (scaledPath r (z r) t) w₂ = 1 := by
  filter_upwards [h.eventually_isRigidLine hQ1 hQ hG₀ hQu, eventually_ge_atTop 1]
    with r ⟨left, hl, right, hr, h1, h2, h3, h4⟩ hr1
  have hls := h1.choose_spec.1.smooth
  have hrs := h2.choose_spec.1.smooth
  obtain ⟨i₁, hi₁⟩ : ∃ i, (Q.opposite.datum r).HasDegree left i :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hls)
  obtain ⟨i₂, hi₂⟩ : ∃ i, (Q.opposite.datum r).HasDegree right i :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hrs)
  have h5 : -(-i₂ - (i : ℤ)) = i₁ := by linarith [(hi₁.sub_eq_flow hi₂ hls hrs).trans h3]
  have hz := isSmoothField_slice h4.isMovingLine.smooth
  have h8 {t : ℝ} {w x : MonopoleFloer.Field M} (hx : x.2 = (√r)⁻¹ • (z r (- -t)).2)
      (h : F.IsClear Q.direction Z x ∧ F.phaseClass Q.direction Z x w = 1) :
      F.IsClear Q.direction Z (scaledPath r (z r) t) ∧
        F.phaseClass Q.direction Z (scaledPath r (z r) t) w = 1 := by
    obtain ⟨x₁, x₂⟩ := x
    rw [neg_neg] at hx
    obtain rfl := hx
    exact ⟨⟨h.1.continuous, h.1.ne_zero⟩, h.2⟩
  have h6 := PlugField.eventually_isClear hQ1 hF hε hZ hZ1 hZ2 hr1 (hgen x) hz hrs hr
    h4.tendsto_atTop
  have h7 := PlugField.eventually_isClear hQ1 hF hε hZ hZ1 hZ2 hr1 (hgen y) hz hls hl
    h4.isMovingLine.tendsto_atBot
  refine ⟨(right.1, (√r)⁻¹ • right.2), (left.1, (√r)⁻¹ • left.2), -i₂,
    ⟨⟨hk, x, rfl, right, hr, hv₁ ▸ h2, (neg_neg i₂).symm ▸ hi₂, rfl⟩, ?_⟩,
    ⟨hm, y, rfl, left, hl, hv₂ ▸ h1, h5.symm ▸ hi₁, rfl⟩, ?_⟩
  · exact (tendsto_neg_atBot_atTop.eventually h6).mono fun t => h8 rfl
  · exact (tendsto_neg_atTop_atBot.eventually h7).mono fun t => h8 rfl

end SeibergWitten.HeegaardPlug
