/-
The moduli space of solutions of index one, and the chain map law from its charts and ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CurveAtlas
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliChainMap

/-!
# The moduli space of solutions of index one

The solutions of index one of interpolating data from the representative of a class to the class
of a second one are paths of connections in temporal gauge, so they are a subspace of the
continuous paths with compact convergence.  If each of them lies on a curve of solutions with a
reading that increases along the curves, and the broken solutions give half-lines of solutions,
with all sequences subconvergent or going out along them, the continuation map is a chain map.

* `FarTopology.InstantonClosed.moduliSpace`: the space.
* `FarTopology.InstantonClosed.continuationMap_comm_of_curves`: the chain map law.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- A solution of interpolating data whose linearisation has one line of decaying kernel. -/
def IsIndexOneSolution (H : Homotopy P π P' π') (α γ : Form M) (B : ℝ → Form M) : Prop :=
  H.IsFlowLine α γ B ∧ ∃ v ∈ sections e, v ≠ 0 ∧ H.linearizedOperator B v = 0 ∧
    ∀ u ∈ sections e, H.linearizedOperator B u = 0 → ∃ r : ℝ, u = r • v

/-- The moduli space of solutions of index one from the representative of `a` to the class `c`, as
continuous paths of coefficients. -/
def moduliSpace (H : Homotopy P π P' π') (d : OrientationData P π) (d' : OrientationData P' π')
    (a : IrreducibleCriticalClass P π) (c : IrreducibleCriticalClass P' π') :
    Set C(ℝ × M, Fin 3 → ℍ[ℝ]) :=
  {F | ∃ (B : ℝ → Form M) (g : M → ℍ[ℝ]), g ∈ gaugeGroup M ∧
    IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) B ∧
      ∀ t x i, F (t, x) i = B t i x}

/-- A solution of index one is a point of the moduli space. -/
theorem exists_mem_moduliSpace {H : Homotopy P π P' π'} {d : OrientationData P π}
    {d' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} {B : ℝ → Form M} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hB : IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) B) :
    ∃ F ∈ moduliSpace H d d' a c, ∀ t x i, F (t, x) i = B t i x :=
  ⟨⟨fun p i => B p.1 i p.2, continuous_pi fun i => (hB.1.2.1 i).continuous⟩,
    ⟨B, g, hg, hB, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

variable [CompactSpace M]

/-- **The chain map law from curves and ends.**  Let the classes be finitely many and the counted
sets finite with one sign each.  If each point of every moduli space of index one is the centre of
a curve with a reading that increases along the curves, and each broken solution gives a half-line
that leaves the compact sets, with the product of the signs as direction before and minus it
after, and all sequences subconverge or go out along the half-lines, the continuation map commutes
with the differentials. -/
theorem continuationMap_comm_of_curves (H : Homotopy P π P' π') (d : OrientationData P π)
    (d' : OrientationData P' π') [Finite (IrreducibleCriticalClass P π)]
    [Finite (IrreducibleCriticalClass P' π')]
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite) (hO' : ∀ a b, (trajectoryOrbits d' a b).Finite)
    (hA : ∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (s' : IrreducibleCriticalClass P' π' → IrreducibleCriticalClass P' π' → Set (ℝ → Form M) → ℤ)
    (t : IrreducibleCriticalClass P π → IrreducibleCriticalClass P' π' → (ℝ → Form M) → ℤ)
    (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
    (hs' : ∀ a b, ∀ O ∈ trajectoryOrbits d' a b,
      IsOrbitSign d' a b O (s' a b O) ∧ ∀ σ, IsOrbitSign d' a b O σ → σ = s' a b O)
    (ht : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      H.IsSolutionSign d d' a b A (t a b A) ∧
        ∀ σ, H.IsSolutionSign d d' a b A σ → σ = t a b A)
    (hmoduli : ∀ a c, ∃ (G : moduliSpace H d d' a c → ℝ → moduliSpace H d d' a c)
      (g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ)
      (E : brokenBefore H d d' a c ⊕ brokenAfter H d d' a c → ℝ → moduliSpace H d d' a c)
      (T₀ : ℝ),
      (∀ x, ContinuousOn (G x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G x) (Icc (-1) 1)) ∧
      (∀ x, G x 0 = x) ∧ (∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G x u) ↔ 0 < u) ∧ (g x (G x u) < 0 ↔ u < 0)) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G x r) (G x (r + h))) ∧
      (∀ i, ContinuousOn (E i) (Ici T₀)) ∧ (∀ i, InjOn (E i) (Ici T₀)) ∧
      (∀ i, ∀ K, IsCompact K → ∀ᶠ T in atTop, E i T ∉ K) ∧
      (Pairwise fun i j => ∃ T, Disjoint (E i '' Ici T) (E j '' Ici T)) ∧
      (∀ u : ℕ → moduliSpace H d d' a c, ∃ r : ℕ → ℕ, StrictMono r ∧
        ((∃ x, Tendsto (u ∘ r) atTop (𝓝 x)) ∨
          ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u (r n) ∈ ⋃ i, E i '' Ioi T)) ∧
      (∀ p : brokenBefore H d d' a c, ∃ T > T₀, ∀ᶠ T' in 𝓝[>] T,
        s a p.1.1 p.1.2.1 * t p.1.1 c p.1.2.2 = 1 ∧ 0 < g (E (.inl p) T) (E (.inl p) T') ∨
          s a p.1.1 p.1.2.1 * t p.1.1 c p.1.2.2 = -1 ∧ g (E (.inl p) T) (E (.inl p) T') < 0) ∧
      ∀ q : brokenAfter H d d' a c, ∃ T > T₀, ∀ᶠ T' in 𝓝[>] T,
        -(t a q.1.1 q.1.2.1 * s' q.1.1 c q.1.2.2) = 1 ∧ 0 < g (E (.inr q) T) (E (.inr q) T') ∨
          -(t a q.1.1 q.1.2.1 * s' q.1.1 c q.1.2.2) = -1 ∧
            g (E (.inr q) T) (E (.inr q) T') < 0) :
    H.continuationMap d d' ∘ₗ differential d = differential d' ∘ₗ H.continuationMap d d' := by
  refine continuationMap_comp_differential_of_moduli H d d' hO hO' hA s s' t hs hs' ht
    fun a c => ?_
  obtain ⟨G, g, E, T₀, hc, hi, h0, hn, hg, hinc, hEc, hEi, hleave, hdisj, hseq, hsb, hsa⟩ :=
    hmoduli a c
  obtain ⟨φ, hφ, hφg⟩ := exists_curveAtlas_of_readings G g hc hi h0 hn hg hinc
  have hcpt := isCompact_compl_of_subseq hφ E T₀ hEc hEi hseq
  have := (finite_brokenBefore H d d' (hO a) fun b => hA b c).to_subtype
  have := (finite_brokenAfter H d d' (hA a) fun b => hO' b c).to_subtype
  have hsign : ∀ i, ∃ T > T₀, ∀ᶠ T' in 𝓝[>] T,
      Sum.elim (fun p : brokenBefore H d d' a c => s a p.1.1 p.1.2.1 * t p.1.1 c p.1.2.2)
          (fun q : brokenAfter H d d' a c => -(t a q.1.1 q.1.2.1 * s' q.1.1 c q.1.2.2)) i = 1 ∧
          0 < g (E i T) (E i T') ∨
        Sum.elim (fun p : brokenBefore H d d' a c => s a p.1.1 p.1.2.1 * t p.1.1 c p.1.2.2)
            (fun q : brokenAfter H d d' a c => -(t a q.1.1 q.1.2.1 * s' q.1.1 c q.1.2.2)) i = -1 ∧
          g (E i T) (E i T') < 0 := Sum.rec hsb hsa
  obtain ⟨T, -, hT⟩ := exists_isEndSystem hφ E _ T₀ hEc hEi hleave hdisj hcpt fun i => by
    obtain ⟨T, hT, hev⟩ := hsign i
    obtain ⟨hsrc, h00, hread⟩ := hφg (E i T)
    refine ⟨T, hT, E i T, hsrc, ?_⟩
    have hcont : Tendsto (E i) (𝓝[>] T) (𝓝 (E i T)) :=
      ((hEc i).continuousAt (Ici_mem_nhds hT)).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hev, hcont.eventually hread] with T' h h'
    rw [h00]
    exact h.imp (And.imp_right h'.1.2) (And.imp_right h'.2.2)
  exact ⟨_, inferInstance, inferInstance, _, φ, _, hφ, hT⟩

end FarTopology.InstantonClosed

end
