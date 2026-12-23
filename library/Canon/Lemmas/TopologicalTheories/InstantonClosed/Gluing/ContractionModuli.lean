/-
The one-dimensional moduli space of a contraction, and the chain homotopy from its curves and ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CurveAtlas
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ExceptionalSolutions

/-!
# The moduli space of a contraction

The solutions along a contraction at parameters inside the interval whose linearisation in the
parameter and the path has one line of kernel are a subspace of the pairs of a real number and a
continuous path.  If each of them lies on a curve of such solutions with a reading that increases
along the curves, and the composite pairs, the constant solution and the broken exceptional
solutions give half-lines in it, with all sequences subconvergent or going out along them, the
composite of the continuation maps is homotopic to the identity.

* `FarTopology.InstantonClosed.parametrisedModuli`: the space.
* `FarTopology.InstantonClosed.exists_isEndSystem_of_curves`: atlas and end system from curves.
* `FarTopology.InstantonClosed.exists_homotopy_of_curves`: the chain homotopy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- **Atlas and ends from curves and half-lines**: curves through every point with readings that
increase along them, and finitely many half-lines that leave the compact sets, are disjoint in the
end and take all sequences without a limit, give an oriented atlas with an end system. -/
theorem exists_isEndSystem_of_curves {X E : Type*} [TopologicalSpace X] [T2Space X]
    [MetrizableSpace X] [Finite E] (G : X → ℝ → X) (g : X → X → ℝ) (f : E → ℝ → X) (σ : E → ℤ)
    (T₀ : ℝ) (hc : ∀ x, ContinuousOn (G x) (Icc (-1) 1)) (hi : ∀ x, InjOn (G x) (Icc (-1) 1))
    (h0 : ∀ x, G x 0 = x) (hn : ∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x)
    (hg : ∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G x u) ↔ 0 < u) ∧ (g x (G x u) < 0 ↔ u < 0))
    (hinc : ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G x r) (G x (r + h)))
    (hfc : ∀ i, ContinuousOn (f i) (Ici T₀)) (hfi : ∀ i, InjOn (f i) (Ici T₀))
    (hleave : ∀ i, ∀ K, IsCompact K → ∀ᶠ T in atTop, f i T ∉ K)
    (hdisj : Pairwise fun i j => ∃ T, Disjoint (f i '' Ici T) (f j '' Ici T))
    (hseq : ∀ u : ℕ → X, ∃ r : ℕ → ℕ, StrictMono r ∧ ((∃ x, Tendsto (u ∘ r) atTop (𝓝 x)) ∨
      ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u (r n) ∈ ⋃ i, f i '' Ioi T))
    (hsign : ∀ i, ∃ T > T₀, ∀ᶠ T' in 𝓝[>] T,
      σ i = 1 ∧ 0 < g (f i T) (f i T') ∨ σ i = -1 ∧ g (f i T) (f i T') < 0) :
    ∃ (φ : X → OpenPartialHomeomorph X ℝ) (f' : E → ℝ → X),
      IsOrientedAtlas φ ∧ IsEndSystem φ f' σ := by
  obtain ⟨φ, hφ, hφg⟩ := exists_curveAtlas_of_readings G g hc hi h0 hn hg hinc
  have hcpt := isCompact_compl_of_subseq hφ f T₀ hfc hfi hseq
  obtain ⟨T, -, hT⟩ := exists_isEndSystem hφ f σ T₀ hfc hfi hleave hdisj hcpt fun i => by
    obtain ⟨T, hT, hev⟩ := hsign i
    obtain ⟨hsrc, h00, hread⟩ := hφg (f i T)
    refine ⟨T, hT, f i T, hsrc, ?_⟩
    have hcont : Tendsto (f i) (𝓝[>] T) (𝓝 (f i T)) :=
      ((hfc i).continuousAt (Ici_mem_nhds hT)).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hev, hcont.eventually hread] with T' h h'
    rw [h00]
    exact h.imp (And.imp_right h'.1.2) (And.imp_right h'.2.2)
  exact ⟨φ, _, hφ, hT⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The solutions along the contraction inside the interval of the parameter from the
representative of `a` to the class `z`, each with its parameter, whose linearisation in the
parameter and the path has one line of kernel, as continuous paths of coefficients. -/
def parametrisedModuli (H : Homotopy P π P' π') (K : Homotopy P' π' P π) (T : ℝ)
    (c : ℝ → ℝ → ℕ → ℝ) (F : ℝ → ℝ → OrientedFrame o) (d : OrientationData P π)
    (a z : IrreducibleCriticalClass P π) : Set (ℝ × C(ℝ × M, Fin 3 → ℍ[ℝ])) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ (B : ℝ → Form M) (g : M → ℍ[ℝ]), g ∈ gaugeGroup M ∧
    IsPathSolution e (F p.1) (contractionGradient H K T c p.1) (d.rep a)
        (gaugeTransform e g (d.rep z)) B ∧
      (∃ (τ₀ : ℝ) (v : PairPath M), v ∈ sections e ∧ (τ₀ ≠ 0 ∨ v ≠ 0) ∧
        parametrisedLinearization e F (contractionGradient H K T c) p.1 B τ₀ v = 0 ∧
        ∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e F (contractionGradient H K T c) p.1 B τ u = 0 →
            ∃ r : ℝ, τ = r * τ₀ ∧ u = r • v) ∧
      ∀ t x i, p.2 (t, x) i = B t i x}

variable [CompactSpace M]

/-- **The chain homotopy from curves and ends.**  Let the classes be finitely many and the counted
sets finite with one sign each.  If each point of every moduli space of the contraction is the
centre of a curve with a reading that increases along the curves, and the composite pairs, the
constant solution and the broken exceptional solutions give half-lines that leave the compact
sets, with the signs as directions up to one common unit, and all sequences subconverge or go out
along the half-lines, the composite of the continuation maps is homotopic to the identity. -/
theorem exists_homotopy_of_curves [Finite (IrreducibleCriticalClass P π)]
    [Finite (IrreducibleCriticalClass P' π')] (H : Homotopy P π P' π')
    (K : Homotopy P' π' P π) (T : ℝ) (c : ℝ → ℝ → ℕ → ℝ) (F : ℝ → ℝ → OrientedFrame o)
    (d : OrientationData P π) (d' : OrientationData P' π')
    (hA : ∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (hA' : ∀ b z, (Prod.fst '' K.indexZeroSolutions d' d b z).Finite)
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite)
    (hW : ∀ a b, (exceptionalSolutions H K T c F d a b).Finite)
    (t : IrreducibleCriticalClass P π → IrreducibleCriticalClass P' π' → (ℝ → Form M) → ℤ)
    (t' : IrreducibleCriticalClass P' π' → IrreducibleCriticalClass P π → (ℝ → Form M) → ℤ)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (w : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → ℝ × (ℝ → Form M) → ℤ)
    (ht : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      H.IsSolutionSign d d' a b A (t a b A) ∧
        ∀ σ, H.IsSolutionSign d d' a b A σ → σ = t a b A)
    (ht' : ∀ b z, ∀ A ∈ Prod.fst '' K.indexZeroSolutions d' d b z,
      K.IsSolutionSign d' d b z A (t' b z A) ∧
        ∀ σ, K.IsSolutionSign d' d b z A σ → σ = t' b z A)
    (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
    (hmoduli : ∀ a z, ∃ (G : parametrisedModuli H K T c F d a z → ℝ →
        parametrisedModuli H K T c F d a z)
      (g : parametrisedModuli H K T c F d a z → parametrisedModuli H K T c F d a z → ℝ)
      (f : pairsOver (fun b => Prod.fst '' H.indexZeroSolutions d d' a b)
          (fun b => Prod.fst '' K.indexZeroSolutions d' d b z) ⊕ {_u : Unit // a = z} ⊕
          (Σ b, exceptionalSolutions H K T c F d a b × trajectoryOrbits d b z) ⊕
          (Σ b, trajectoryOrbits d a b × exceptionalSolutions H K T c F d b z) →
        ℝ → parametrisedModuli H K T c F d a z)
      (σ : _ → ℤ) (ε : ℤ) (T₀ : ℝ),
      (∀ x, ContinuousOn (G x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G x) (Icc (-1) 1)) ∧
      (∀ x, G x 0 = x) ∧ (∀ x η, 0 < η → η ≤ 1 → G x '' Ioo (-η) η ∈ 𝓝 x) ∧
      (∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G x u) ↔ 0 < u) ∧ (g x (G x u) < 0 ↔ u < 0)) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G x r) (G x (r + h))) ∧
      (∀ i, ContinuousOn (f i) (Ici T₀)) ∧ (∀ i, InjOn (f i) (Ici T₀)) ∧
      (∀ i, ∀ S, IsCompact S → ∀ᶠ τ in atTop, f i τ ∉ S) ∧
      (Pairwise fun i j => ∃ τ, Disjoint (f i '' Ici τ) (f j '' Ici τ)) ∧
      (∀ u : ℕ → parametrisedModuli H K T c F d a z, ∃ r : ℕ → ℕ, StrictMono r ∧
        ((∃ x, Tendsto (u ∘ r) atTop (𝓝 x)) ∨
          ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u (r n) ∈ ⋃ i, f i '' Ioi τ)) ∧
      (∀ i, ∃ τ > T₀, ∀ᶠ τ' in 𝓝[>] τ,
        σ i = 1 ∧ 0 < g (f i τ) (f i τ') ∨ σ i = -1 ∧ g (f i τ) (f i τ') < 0) ∧
      IsUnit ε ∧ (∀ p, σ (.inl p) = ε * (t a p.1.1 p.1.2.1 * t' p.1.1 z p.1.2.2)) ∧
      (∀ u, σ (.inr (.inl u)) = -(ε * 1)) ∧
      (∀ b p q, σ (.inr (.inr (.inl ⟨b, p, q⟩))) = -(ε * (w a b p.1 * s b z q.1))) ∧
      ∀ b p q, σ (.inr (.inr (.inr ⟨b, p, q⟩))) = -(ε * (s a b p.1 * w b z q.1))) :
    ∃ k : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P π →₀ ℤ),
      K.continuationMap d' d ∘ₗ H.continuationMap d d' - LinearMap.id =
        differential d ∘ₗ k + k ∘ₗ differential d := by
  refine exists_homotopy_of_exceptional d d' hA hA' hO hW t t' s w ht ht' hs fun a z => ?_
  obtain ⟨G, g, f, σ, ε, T₀, hc, hi, h0, hn, hg, hinc, hfc, hfi, hleave, hdisj, hseq, hsign, hε,
    h₁, h₂, h₃, h₄⟩ := hmoduli a z
  have := (finite_pairsOver (hA a) fun b => hA' b z).to_subtype
  have : ∀ a b, Finite (exceptionalSolutions H K T c F d a b) := fun a b => (hW a b).to_subtype
  have : ∀ a b, Finite (trajectoryOrbits d a b) := fun a b => (hO a b).to_subtype
  obtain ⟨φ, f', hφ, hf'⟩ := exists_isEndSystem_of_curves G g f σ T₀ hc hi h0 hn hg hinc hfc hfi
    hleave hdisj hseq hsign
  exact ⟨_, inferInstance, inferInstance, _, φ, f', σ, ε, hφ, hf', hε, h₁, h₂, h₃, h₄⟩

end FarTopology.InstantonClosed

end
