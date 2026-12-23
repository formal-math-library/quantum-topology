/-
The moduli space of trajectories of index two, and the square of the differential.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CurveAtlas
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MatrixCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSign
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# The moduli space of trajectories of index two

The trajectories with two lines of decaying kernel from the representative of a class are
normalised by the time at which they have lost a fixed amount of the functional, below every drop
of a moving trajectory.  Near a broken pair the first trajectory then keeps its time and the
second moves to `+∞`, so all ends are of one kind and their sum, the entry of the square of the
differential, vanishes.

* `FarTopology.InstantonClosed.IsIndexTwoTrajectory`: a trajectory with two lines of kernel.
* `FarTopology.InstantonClosed.trajectoryModuli`: the space.
* `FarTopology.InstantonClosed.IsPositivePlane`, `FarTopology.InstantonClosed.IsPositiveTangent`:
  the orientation of the space by translation first.
* `FarTopology.InstantonClosed.brokenPairs`: the pairs of trajectories of index one.
* `FarTopology.InstantonClosed.differential_comp_differential_of_curves`: the square vanishes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- A trajectory whose linearisation has two lines of decaying kernel. -/
def IsIndexTwoTrajectory (P : PerturbationFamily e) (π : P.Element) (α γ : Form M)
    (B : ℝ → Form M) : Prop :=
  InstantonFloer.Closed.IsFlowLine P π α γ B ∧ ∃ v w : PairPath M,
    v ∈ sections e ∧ w ∈ sections e ∧
    LinearIndependent ℝ ![v, w] ∧ linearizedOperator P π B v = 0 ∧
      linearizedOperator P π B w = 0 ∧
    ∀ u ∈ sections e, linearizedOperator P π B u = 0 → ∃ r s : ℝ, u = r • v + s • w

variable (d : OrientationData P π)

/-- The trajectories of index two from the representative of `a` to the class `c` which have lost
`η` at the time zero, as continuous paths of coefficients. -/
def trajectoryModuli (η : ℝ) (a c : IrreducibleCriticalClass P π) :
    Set C(ℝ × M, Fin 3 → ℍ[ℝ]) :=
  {F | ∃ (B : ℝ → Form M) (g : M → ℍ[ℝ]), g ∈ gaugeGroup M ∧
    IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e g (d.rep c)) B ∧
      perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (B 0) = η ∧
      ∀ t x i, F (t, x) i = B t i x}

/-- A normalised trajectory of index two is a point of the moduli space. -/
theorem exists_mem_trajectoryModuli {η : ℝ} {a c : IrreducibleCriticalClass P π}
    {B : ℝ → Form M} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hB : IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e g (d.rep c)) B)
    (hη : perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (B 0) = η) :
    ∃ F ∈ trajectoryModuli d η a c, ∀ t x i, F (t, x) i = B t i x :=
  ⟨⟨fun p i => B p.1 i p.2, continuous_pi fun i => (hB.1.2.1 i).continuous⟩,
    ⟨B, g, hg, hB, hη, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

/-- The plane of the vectors `v`, `k`, in this order, has sign one for the framings `fα`, `fβ` of
the ends of the path `L`: so has a framing by two equations which is positive on it. -/
def IsPositivePlane (e : OrientedFrame o) (L : ℝ → Pair M → Pair M)
    (fα fβ : Border (PairPath M) (PairPath M)) (v k : PairPath M) : Prop :=
  ∃ (b : Border (PairPath M) (PairPath M)) (hn : b.n = 2), b.m = 0 ∧ IsPathFraming e L b ∧
    IsPathSign e L b fα fβ 1 ∧
      0 < b.Q v (Fin.cast hn.symm 0) * b.Q k (Fin.cast hn.symm 1) -
        b.Q v (Fin.cast hn.symm 1) * b.Q k (Fin.cast hn.symm 0)

/-- The vector `k` of the kernel points in the positive direction at the point `F` of the moduli
space: with the velocity first it spans a positive plane. -/
def IsPositiveTangent (a c : IrreducibleCriticalClass P π) (F : C(ℝ × M, Fin 3 → ℍ[ℝ]))
    (k : PairPath M) : Prop :=
  ∃ (B : ℝ → Form M) (g : M → ℍ[ℝ]), g ∈ gaugeGroup M ∧
    InstantonFloer.Closed.IsFlowLine P π (d.rep a) (gaugeTransform e g (d.rep c)) B ∧
    (∀ t x i, F (t, x) i = B t i x) ∧ k ∈ sections e ∧ linearizedOperator P π B k = 0 ∧
      IsPositivePlane e (fun t => hessian P π (B t)) (d.framing a)
        ((d.framing c).transport (gaugeConj g) (gaugeConj g⁻¹)) (velocity B) k

/-- The trajectories of index one from `a` followed by trajectories of index one to `c`. -/
def brokenPairs (a c : IrreducibleCriticalClass P π) :
    Set (IrreducibleCriticalClass P π × Set (ℝ → Form M) × Set (ℝ → Form M)) :=
  pairsOver (fun b => trajectoryOrbits d a b) fun b => trajectoryOrbits d b c

variable [CompactSpace M]

/-- **The square of the differential vanishes** if the classes are finitely many, the
trajectories of index one finitely many with one sign each, and each space of normalised
trajectories of index two has curves with increasing readings and one half-line at each broken
pair, running in the direction of the product of the signs, with all sequences subconvergent or
going out along them. -/
theorem differential_comp_differential_of_curves [Finite (IrreducibleCriticalClass P π)]
    (hO : ∀ a b, (trajectoryOrbits d a b).Finite)
    (s : IrreducibleCriticalClass P π → IrreducibleCriticalClass P π → Set (ℝ → Form M) → ℤ)
    (hs : ∀ a b, ∀ O ∈ trajectoryOrbits d a b,
      IsOrbitSign d a b O (s a b O) ∧ ∀ σ, IsOrbitSign d a b O σ → σ = s a b O)
    (hmoduli : ∀ a c, ∃ (η : ℝ)
      (G : trajectoryModuli d η a c → ℝ → trajectoryModuli d η a c)
      (g : trajectoryModuli d η a c → trajectoryModuli d η a c → ℝ)
      (E : brokenPairs d a c → ℝ → trajectoryModuli d η a c) (T₀ : ℝ),
      (∀ x, ContinuousOn (G x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G x) (Icc (-1) 1)) ∧
      (∀ x, G x 0 = x) ∧ (∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G x u) ↔ 0 < u) ∧ (g x (G x u) < 0 ↔ u < 0)) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G x r) (G x (r + h))) ∧
      (∀ i, ContinuousOn (E i) (Ici T₀)) ∧ (∀ i, InjOn (E i) (Ici T₀)) ∧
      (∀ i, ∀ K, IsCompact K → ∀ᶠ T in atTop, E i T ∉ K) ∧
      (Pairwise fun i j => ∃ T, Disjoint (E i '' Ici T) (E j '' Ici T)) ∧
      (∀ u : ℕ → trajectoryModuli d η a c, ∃ r : ℕ → ℕ, StrictMono r ∧
        ((∃ x, Tendsto (u ∘ r) atTop (𝓝 x)) ∨
          ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u (r n) ∈ ⋃ i, E i '' Ioi T)) ∧
      ∀ p : brokenPairs d a c, ∃ T > T₀, ∀ᶠ T' in 𝓝[>] T,
        s a p.1.1 p.1.2.1 * s p.1.1 c p.1.2.2 = 1 ∧ 0 < g (E p T) (E p T') ∨
          s a p.1.1 p.1.2.1 * s p.1.1 c p.1.2.2 = -1 ∧ g (E p T) (E p T') < 0) :
    differential d ∘ₗ differential d = 0 := by
  rw [differential, matrixMap_comp]
  have hzero : matrixMap (fun _ _ => 0 : IrreducibleCriticalClass P π →
      IrreducibleCriticalClass P π → ℤ) = 0 := (eq_matrixMap_of_apply fun _ _ => by simp).symm
  refine (congrArg matrixMap (funext₂ fun a c => ?_)).trans hzero
  simp only [count]
  rw [finsum_signedSum_mul_eq (hO a) (fun b => hO b c) (hs a) fun b => hs b c]
  obtain ⟨η, G, g, E, T₀, hc, hi, h0, hn, hg, hinc, hEc, hEi, hleave, hdisj, hseq, hsign⟩ :=
    hmoduli a c
  obtain ⟨φ, hφ, hφg⟩ := exists_curveAtlas_of_readings G g hc hi h0 hn hg hinc
  have hcpt := isCompact_compl_of_subseq hφ E T₀ hEc hEi hseq
  have hfin : (brokenPairs d a c).Finite := finite_pairsOver (hO a) fun b => hO b c
  have := hfin.fintype
  obtain ⟨T, -, hT⟩ := exists_isEndSystem hφ E
    (fun p => s a p.1.1 p.1.2.1 * s p.1.1 c p.1.2.2) T₀ hEc hEi hleave hdisj hcpt fun i => by
      obtain ⟨T, hT, hev⟩ := hsign i
      obtain ⟨hsrc, h00, hread⟩ := hφg (E i T)
      refine ⟨T, hT, E i T, hsrc, ?_⟩
      have hcont : Tendsto (E i) (𝓝[>] T) (𝓝 (E i T)) :=
        ((hEc i).continuousAt (Ici_mem_nhds hT)).tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [hev, hcont.eventually hread] with T' h h'
      rw [h00]
      exact h.imp (And.imp_right h'.1.2) (And.imp_right h'.2.2)
  rw [Finset.sum_subtype _ (p := (· ∈ brokenPairs d a c)) (fun p => by
    rw [Set.Finite.mem_toFinset]; rfl) (fun p => s a p.1 p.2.1 * s p.1 c p.2.2)]
  exact hT.sum_eq_zero hφ

end FarTopology.InstantonClosed

end
