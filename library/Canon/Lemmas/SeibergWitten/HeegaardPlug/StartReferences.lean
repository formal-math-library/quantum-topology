/-
The ends of the exact lines near a rigid surface, and their degrees.
-/
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLine

/-!
# References near rigid surfaces

The ends of the exact lines near a rigid surface are monopoles near generators. So they are
references for the degrees of the pairs near these generators.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.eventually_isReference`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {ε₀ : ℝ} {J : Type*} {gen : J → SymmetricProductSpace S g}
  {Q : DataPath M} {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
  {q : ℂ → SymmetricProductSpace S g} {G₁ G₂ : ExactField o} {x y : J} {k m n : ℕ} {σ₀ : Option ℂ}
  [MeasurableSpace M] [BorelSpace M]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- Multiples of functions that converge smoothly converge uniformly. -/
private theorem tendstoUniformly_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {l : Filter ℝ} {f : ℝ → M → V} {g : M → V}
    (h : TendsSmoothly e l f g) (k : ℝ) : TendstoUniformly (fun t => k • f t) (k • g) l :=
  (uniformContinuous_const_smul k).comp_tendstoUniformly <| Metric.tendstoUniformly_iff.2
    fun ε hε => (h [] ε hε).mono fun t ht y => by
      rw [dist_comm, dist_eq_norm]
      exact ht y

/-- **The ends of the lines near a rigid surface** are references, and their degrees differ by the
number of the clocks. -/
theorem AlignedField.RigidSurface.AreLines.eventually_isReference
    {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ (gen x) k m n δ₁ η₁ σ₀}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (h : R.AreLines (gen y) ε₀ x₁ x₂ z) {G₀ : ExactField o} (hQ : IsFieldPath Q G₀)
    (hG₀ : G₀.frame = N.frame) (hQu : direction N.isFrame u = Q.direction)
    (hQ1 : ∀ p, Q.direction p ⬝ᵥ Q.direction p = 1) (hk : k < T) (hm : m < T)
    {v v' : J → M → Fin 3 → ℝ} (hv : v x = G₁.field) (hv' : v' y = G₂.field) :
    ∀ᶠ r in atTop, ∃ z₀ z₁ i, TendstoUniformly (fun t => (√r)⁻¹ • (z r t).2) z₀.2 atBot ∧
      TendstoUniformly (fun t => (√r)⁻¹ • (z r t).2) z₁.2 atTop ∧
      F.IsReference Q gen v ε₀ r (gen x, k) z₀ i ∧
      F.IsReference Q gen v' ε₀ r (gen y, m) z₁ (i - n) := by
  filter_upwards [h.eventually_isRigidLine hQ1 hQ hG₀ hQu] with r
    ⟨left, hll, right, hrl, h9, h8, h1, h2⟩
  let B := Q.opposite.datum r
  have hl : IsSmoothField left := h2.isNondegenerate_left.1.smooth
  have hr : IsSmoothField right := h2.isNondegenerate_right.1.smooth
  -- the degrees
  obtain ⟨p, hp⟩ : ∃ p, B.HasDegree right p :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hr)
  obtain ⟨p', hp'⟩ : ∃ p, B.HasDegree left p :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hl)
  have h3 : p' - p = n := (hp'.sub_eq_flow hp hl hr).trans h1
  -- the perturbations at the ends
  rw [← hv] at h8
  rw [← hv'] at h9
  -- the limits, read backwards
  have h4 (t : ℝ) : (z r t).2 = (reverseField (z r) (-t)).2 :=
    (by rw [neg_neg] : (z r t).2 = (z r (- -t)).2)
  have h5 {l l' : Filter ℝ} (hl : Tendsto (fun t : ℝ => -t) l' l) {f : M → Quaternion ℝ}
      (hf : TendstoUniformly (fun t => (√r)⁻¹ • (reverseField (z r) t).2) f l) :
      TendstoUniformly (fun t => (√r)⁻¹ • (z r t).2) f l' := by
    simp only [h4]
    intro s hs
    exact hl.eventually (hf s hs)
  have h6 := tendstoUniformly_smul h2.tendsto_atTop.2 (√r)⁻¹
  have h7 := tendstoUniformly_smul h2.isMovingLine.tendsto_atBot.2 (√r)⁻¹
  have h10 : B.HasDegree right (- -p) := (congrArg (B.HasDegree right) (neg_neg p)).mpr hp
  have h11 : B.HasDegree left (-(-p - n)) :=
    (congrArg (B.HasDegree left) (by omega : -(-p - (n : ℤ)) = p')).mpr hp'
  exact ⟨(right.1, (√r)⁻¹ • right.2), (left.1, (√r)⁻¹ • left.2), -p,
    h5 tendsto_neg_atBot_atTop h6, h5 tendsto_neg_atTop_atBot h7,
    ⟨hk, x, rfl, right, hrl, h8, h10, rfl⟩, ⟨hm, y, rfl, left, hll, h9, h11, rfl⟩⟩

end SeibergWitten.HeegaardPlug
