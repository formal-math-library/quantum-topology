/-
The first Chern class of a class of triangles and that of the structure of its first corner.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.LoopPairing
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading

/-!
# Two values of the first Chern class

The value of the first Chern class on a periodic domain is defined for a class of triangles from
the index (`FloerAnalysis.HasTriangleChernPairing`) and for a `Spin^c` structure of the
three-manifold of a diagram as a degree (`HeegaardFloer.HasChernPairing`).  On the periodic
domains of the first two families of a triple the two agree, for the structure of the first
corner of the triangles: the structure of the class of triangles restricts to it.

## Main results

* `SharedLemmasB.ChernPairings.exists_loop`: a periodic domain is that of a loop at the generator.
* `SharedLemmasB.ChernPairings.isTriplyPeriodicDomain`: a periodic domain of the first pair.
* `SharedLemmasB.ChernPairings.exists_isTranslatedBy`: a loop spliced at the first corner.
* `SharedLemmasB.ChernPairings.hasTriangleChernPairing_iff`: the two values agree.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace SharedLemmasB.ChernPairings

/-- A family of attaching circles is a family of curves. -/
private theorem attaching_isCurveFamily {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {g : Fin d → Circle → S} {z : S}
    (h : IsAttachingFamily g z) : IsCurveFamily g :=
  Diag.isCurveFamily_of_isSmoothEmbedding h.1 h.2.1

/-- Transverse families cross. -/
private theorem transverse_crosses {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {g g' : Fin d → Circle → S} (h : IsTransversePair g g') : Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {s : Manifold.VectorFieldClass (𝓡 3) M}

omit [CompactSpace M] in
/-- **The loop of a periodic domain**: up to a multiple of the surface it is the domain of a class
from the generator to itself. -/
theorem exists_loop (D : AnalyticDiagram o) (hg : 0 < D.genus) (x : D.Generator)
    {P : D.Surface → ℤ} {B : Set D.Surface}
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) B P) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x)
      (k : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun p => P p + k := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  rcases Nat.lt_or_ge 1 (D.genus + 1 - 1) with h2 | h1
  · obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain
      (D := AnalyticBridge.pointed D hd) h2 x hP
    exact ⟨φ, 0, by simpa using hφ⟩
  · exact PointedDiagram.exists_isDomain_add_of_isPeriodicDomain
      (D := AnalyticBridge.pointed D hd) (show D.genus + 1 - 1 = 1 by omega) x.2 hP

/-- **A periodic domain of the first two families is triply periodic**, without jumps across the
third. -/
theorem isTriplyPeriodicDomain {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S}
    (hT : IsPointedTriple a b c z) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {P : S → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a) (Manifold3.circleSet b) {z} P) :
    IsTriplyPeriodicDomain a b c z P := by
  have := hT.1.compactSpace
  have hA := attaching_isCurveFamily hT.2.1
  have hB := attaching_isCurveFamily hT.2.2.1
  obtain ⟨ja, jb, hja, hjb⟩ :=
    SpinPairing.exists_jumps hA hB (transverse_crosses hT.2.2.2.2.1) hx hP
  have hjump : ∀ {γ : Circle → S} {T : Set S} {k : ℤ},
      (∀ t, γ (Circle.exp t) ∉ T → HasJump P γ t k) → HasCircleJump P T γ k := fun h s hs => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    filter_upwards [h t hs] with r hr
    simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hr
  have hloc : ∀ p ∉ Manifold3.circleSet a ∪ Manifold3.circleSet b, ∀ᶠ q in 𝓝 p, P q = P p :=
    fun p hp => DomainBoundary.eventually_eq_of_regions (DomainBoundary.isClosed_curves hA)
      (DomainBoundary.isClosed_curves hB) (DomainBoundary.eq_on_regions_of_isPeriodicDomain hP) hp
  refine ⟨ja, jb, 0, fun p hp q hq => BP.eq_of_mem_connectedComponentIn
    (U' := offTriple a b c) (fun w hw => hloc w fun h => hw (Or.inl h)) hq,
    hP.2.1 z rfl, fun i => hjump fun t ht => hja i t fun j hj => ?_,
    fun i => hjump fun t ht => hjb i t fun j hj => ?_, fun i => hjump fun t ht => ?_⟩
  · exact ht (Or.inl (Or.inl (mem_iUnion.2 ⟨j, hj⟩)))
  · exact ht (Or.inl (Or.inl (mem_iUnion.2 ⟨j, hj⟩)))
  · have ev := (tendsto_sidePoint (c i) t).eventually (hloc _ fun h => ht (Or.inl h))
    have hneg : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ neg_zero
    filter_upwards [nhdsWithin_le_nhds ev, nhdsWithin_le_nhds (hneg.eventually ev)] with e e₁ e₂
    rw [e₁, e₂, sub_self, Pi.zero_apply]

/-- **A loop spliced at the first corner** translates a class of triangles by its domain and adds
its index less twice its multiplicity at the basepoint. -/
theorem exists_isTranslatedBy {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S}
    (hT : IsPointedTriple a b c z) {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {P : S → ℤ} {k μ F : ℤ}
    (hφ : IsDomain (range ∘ a) (range ∘ b) φ fun p => P p + k)
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ) (hz : P z = 0)
    (hF : HasShiftedIndex z ψ F) :
    ∃ ψ', IsTranslatedBy ψ ψ' P ∧ HasShiftedIndex z ψ' (F + (μ - 2 * k)) := by
  have := hT.1.compactSpace
  have hz3 : z ∈ offTriple a b c := fun h =>
    h.elim (fun h => h.elim hT.2.1.2.2.2 hT.2.2.1.2.2.2) hT.2.2.2.1.2.2.2
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  have hmult : ∀ {p : S}, p ∈ offTriple a b c →
      (∀ k, p ∉ (range ∘ a) k) ∧ (∀ k, p ∉ (range ∘ b) k) ∧ ∀ k, p ∉ (range ∘ c) k := fun hp =>
    ⟨fun k h => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  have hm : ∀ p ∈ offTriple a b c, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a)
      (range ∘ b) p φ (P p + k) := fun p hp => (hφ p (fun h => hp (Or.inl h)) _).2 rfl
  obtain ⟨ν, n, hν, hn, rfl⟩ := hF
  refine ⟨spliceFirst φ ψ, ⟨k, fun p hp => ?_⟩, μ + ν, P z + k + n,
    Polygon.isTriangleIndex_spliceFirst (attaching_isCurveFamily ha) (attaching_isCurveFamily hb)
      (attaching_isCurveFamily hc) (transverse_crosses hab) (transverse_crosses hbc)
      (transverse_crosses hac) hμ hν, ?_, by rw [hz]; ring⟩
  · obtain ⟨hpa, hpb, hpc⟩ := hmult hp
    obtain ⟨m, hm'⟩ := exists_isTriangleMultiplicity hpa hpb hpc ψ
    refine ⟨m, hm', ?_⟩
    have := isTriangleMultiplicity_spliceFirst hpa hpb hpc (hm p hp) hm'
    rwa [show P p + k + m = m + P p + k by ring] at this
  · obtain ⟨hpa, hpb, hpc⟩ := hmult hz3
    exact isTriangleMultiplicity_spliceFirst hpa hpb hpc (hm z hz3) hn

/-- **The two values of the first Chern class agree**: on a periodic domain of the first two
families of a triple, a class of triangles has the value of the structure of its first corner. -/
theorem hasTriangleChernPairing_iff (D : AnalyticDiagram o) (hg : 0 < D.genus)
    {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hT : IsPointedTriple D.lower D.upper c D.basepoint) {x : D.Generator}
    (hx : x ∈ D.spinGenerators s) {y v : D.SymProduct}
    (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (torus (range ∘ c))
      (x : D.SymProduct) y v) {P : D.Surface → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} P) (l : ℤ) :
    HasTriangleChernPairing D.basepoint ψ P l ↔
      HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s l := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hι := D.isDiagram.complexStructure
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨φ, k, hφ⟩ := exists_loop D hg x hP
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  have hz : P D.basepoint = 0 := hP.2.1 _ rfl
  -- the value of the structure
  have hK := (FloerTheory.TriangleEdges.hasChernPairing_loop D.isDiagram.isPointed o hι.contMDiff
    hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb hab
    (AnalyticBridge.pointed D hd).contMDiff_lower (AnalyticBridge.pointed D hd).contMDiff_upper
    x.2 hx hμ hφ).2
  simp only [hz, zero_add, add_sub_cancel_right] at hK
  -- the value of the class of triangles
  have hQ : HasQuadraticIndex D.lower D.upper c D.basepoint (x : D.SymProduct) y v :=
    FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos hd hT
  obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ
  have hP3 := isTriplyPeriodicDomain hT x.2 hP
  have key : HasTriangleChernPairing D.basepoint ψ P (μ - 2 * k) := by
    obtain ⟨χ, -, -, hχ, hχμ⟩ := exists_inverse_class ha hb hab x.2 x.2 φ
    obtain ⟨F, hF⟩ := hQ.exists_index ψ
    obtain ⟨ψ₁, h₁, hF₁⟩ := exists_isTranslatedBy hT ψ hφ hμ hz hF
    obtain ⟨ψ₂, h₂, hF₂⟩ := exists_isTranslatedBy hT ψ (P := -P) (k := -k)
      (by simpa [Pi.neg_def, neg_add_rev, add_comm] using hχ _ hφ) (hχμ μ hμ) (by simp [hz]) hF
    exact ⟨ψ₁, ψ₂, _, _, h₁, h₂, hF₁, hF₂, by ring⟩
  rw [hL P hP3, ← (hL P hP3 _).1 key]
  exact ⟨fun h => h ▸ hK, fun h => SpinAdmissible.hasChernPairing_unique D.isDiagram.isPointed h hK⟩

end SharedLemmasB.ChernPairings
