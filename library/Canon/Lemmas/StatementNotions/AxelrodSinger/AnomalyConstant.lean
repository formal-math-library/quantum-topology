/-
The constant of the framing anomaly in order one.
-/
import Canon.Lemmas.FurtherTheory.KKT.ThetaFace
import Canon.Lemmas.StatementNotions.AxelrodSinger.MetricPath
import Canon.Lemmas.StatementNotions.AxelrodSinger.TwoVertices
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalVariation

/-!
# The anomaly of order one

On two vertices only the theta graph contributes to the anomaly.  So from one metric to another the
sum of the graph integrals changes by the change of the gravitational Chern–Simons integral times
minus three halves of the sum of the squares of the structure constants.

## Main results

* `StatementNotions.AxelrodSinger.sum_graphIntegral_sub`: the sum of the graph integrals.
* `StatementNotions.AxelrodSinger.loopContribution_one_sub`: the contribution of order one.
-/

open Module Manifold Jacobi Jacobi.Diagram Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Two vertices without an edge from a vertex to itself are joined by three edges; they have six
namings. -/
theorem theta_pairings :
    (∀ f : Equiv.Perm (Fin 2 × Fin 3), (∀ h, f (f h) = h ∧ f h ≠ h) → (∀ h, (f h).1 ≠ h.1) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, f (0, i) = (1, π i)) ∧
    (Finset.univ.filter fun f : Equiv.Perm (Fin 2 × Fin 3) =>
      (∀ h, f (f h) = h ∧ f h ≠ h) ∧ ∀ h, (f h).1 ≠ h.1).card = 6 := by
  decide +kernel

/-- There are six connected graphs on two vertices without an edge from a vertex to itself. -/
theorem card_connected_two : (Vacuum.connected 2).card = 6 := by
  rw [← theta_pairings.2]
  refine Finset.card_bij (fun D _ => D.slotPair) (fun D hD => ?_) (fun D _ D' _ h => ?_)
    fun f hf => ?_
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ((slotsEquiv 2) D).2,
      (Vacuum.isLoopFree_iff D).1 (Vacuum.mem_connected.1 hD).1⟩
  · exact (slotsEquiv 2).injective (Subtype.ext h)
  · obtain ⟨-, hf, hne⟩ := Finset.mem_filter.1 hf
    have h : ((slotsEquiv 2).symm ⟨f, hf⟩).slotPair = f :=
      congrArg Subtype.val ((slotsEquiv 2).apply_symm_apply ⟨f, hf⟩)
    exact ⟨_, Vacuum.mem_connected.2 ⟨(Vacuum.isLoopFree_iff _).2 (by rwa [h]), connected_two _⟩, h⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E} {b : Basis (Fin (finrank ℝ E)) ℝ E}

omit [T2Space G] [CompactSpace G] in
/-- The weight of a named theta graph is the sign of its naming times the sum of the squares of the
structure constants. -/
theorem colourWeight_theta (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) {D : Diagram (Fin 2) Empty}
    {π : Equiv.Perm (Fin 3)} (hD : ∀ i, D.slotPair (0, i) = (1, π i)) :
    colourWeight 𝓘(ℝ, E) G D B b = ((Equiv.Perm.sign π : ℤ) : ℝ) *
      ∑ i, ∑ j, ∑ k, structureConstant 𝓘(ℝ, E) (G := G) B b i j k ^ 2 := by
  have hcyc := (isBracketTensor_structureConstant hB hinv hb).cycle
  have hD' : ∀ i, D.slotPair (1, i) = (0, π.symm i) := fun i => by
    rw [← Vacuum.slotPair_slotPair D (0, π.symm i), hD, π.apply_symm_apply]
  have h3 : ∀ c : Fin 2 × Fin 3 → Fin (finrank ℝ E), ∀ i,
      ![c (0, 0), c (0, 1), c (0, 2)] i = c (0, i) := fun c i => by fin_cases i <;> rfl
  have hsum : ∑ i, ∑ j, ∑ k, structureConstant 𝓘(ℝ, E) (G := G) B b i j k ^ 2 =
      ∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E) × Fin (finrank ℝ E),
        structureConstant 𝓘(ℝ, E) (G := G) B b p.1 p.2.1 p.2.2 ^ 2 := by
    simp only [Fintype.sum_prod_type]
  rw [hsum, colourWeight, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun c => (c (0, 0), c (0, 1), c (0, 2)))
    (fun p h => ![p.1, p.2.1, p.2.2] (if h.1 = 0 then h.2 else π.symm h.2))
    (fun _ _ => Finset.mem_univ _) (fun c _ => ?_) (fun c hc => ?_) (fun c _ => ?_) fun c hc => ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨v, i⟩
    fin_cases v <;> simp [hD, hD']
  · have hc := (Finset.mem_filter.1 hc).2
    funext ⟨v, i⟩
    rw [h3]
    fin_cases v
    · rfl
    · exact (congrArg c (hD' i)).symm.trans (hc (1, i)).symm
  · rfl
  · have hc := (Finset.mem_filter.1 hc).2
    have h1 : ∀ i, c (1, i) = c (0, π.symm i) := fun i => (hc (1, i)).trans (congrArg c (hD' i))
    rw [Fin.prod_univ_two, h1, h1, h1, structureConstant_perm hcyc π.symm fun i => c (0, i),
      Equiv.Perm.sign_symm]
    ring

/-- The coefficient of a named theta graph on the full face. -/
theorem faceAnomalyCoefficient_theta {D : Diagram (Fin 2) Empty} {π : Equiv.Perm (Fin 3)}
    (hD : ∀ i, D.slotPair (0, i) = (1, π i)) :
    faceAnomalyCoefficient D = -(((Equiv.Perm.sign π : ℤ) : ℝ) / (64 * Real.pi ^ 2)) := by
  have hcard : D.tailSlots.card = 3 := by simp [FurtherTheory.ThetaFace.tailSlots_eq hD]
  rw [← FurtherTheory.ThetaFace.graphCoefficient_eq hD, faceAnomalyCoefficient,
    Manifold3.KKT.graphCoefficient, hcard]
  ring

omit [T2Space G] [CompactSpace G] in
/-- The sum of the coefficients of the anomaly over the graphs on two vertices. -/
theorem sum_colourWeight_two (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    ∑ D ∈ Vacuum.connected 2, colourWeight 𝓘(ℝ, E) G D B b * faceAnomalyCoefficient D =
      -(6 / (64 * Real.pi ^ 2) *
        ∑ i, ∑ j, ∑ k, structureConstant 𝓘(ℝ, E) (G := G) B b i j k ^ 2) := by
  rw [Finset.sum_congr rfl (g := fun _ => -(1 / (64 * Real.pi ^ 2) *
        ∑ i, ∑ j, ∑ k, structureConstant 𝓘(ℝ, E) (G := G) B b i j k ^ 2)) fun D hD => ?_,
    Finset.sum_const, card_connected_two]
  · simp
    ring
  · obtain ⟨π, hπ⟩ := theta_pairings.1 D.slotPair ((slotsEquiv 2) D).2
      ((Vacuum.isLoopFree_iff D).1 (Vacuum.mem_connected.1 hD).1)
    have hs : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    rw [colourWeight_theta hB hinv hb hπ, faceAnomalyCoefficient_theta hπ]
    linear_combination -(1 / (64 * Real.pi ^ 2) *
        ∑ i, ∑ j, ∑ k, structureConstant 𝓘(ℝ, E) (G := G) B b i j k ^ 2) * hs

/-- **The anomaly of order one.**  From one metric to another the sum of the graph integrals over
the connected graphs on two vertices changes by the change of the gravitational Chern–Simons
integral times minus three halves of the sum of the squares of the structure constants. -/
theorem sum_graphIntegral_sub
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (X : FramedFlatBundle 𝓘(ℝ, E) G)
    (hΘ : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩)
    {g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)}
    {L L' : X.bundle.E → X.bundle.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hL : IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
      X.manifold.orientation B L)
    (hd : Gauge.HasDiagonalValue (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ L)
    (hL' : IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g'
      X.manifold.orientation B L')
    (hd' : Gauge.HasDiagonalValue (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ L')
    {J J' : Diagram (Fin 2) Empty → ℝ}
    (hJ : ∀ D, D.Connected → IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B L (J D))
    (hJ' : ∀ D, D.Connected → IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B L' (J' D))
    {s s' : ℝ} (hs : Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s)
    (hs' : Manifold.IsGravitationalChernSimons X.manifold.orientation g' X.framing s') :
    ∑ᶠ D ∈ {D : Diagram (Fin 2) Empty | D.Connected}, J' D -
        ∑ᶠ D ∈ {D : Diagram (Fin 2) Empty | D.Connected}, J D =
      -(3 / 2 * ∑ i, ∑ j, ∑ k, structureConstant 𝓘(ℝ, E) (G := G) B b i j k ^ 2) * (s' - s) := by
  obtain ⟨τ, α, Ω, ρ, hf, hΩ, h₀, h₁, hint⟩ :=
    exists_isLoopFamily_metrics hB X hΘ hL hd hL' hd' hs hs'
  have h := hΩ.sum_sub_eq (n := 0) hf (fun x y => hB.1.eq x y) hB.2.2 hb
    (fun D hD => h₀ _ D _ (hJ D hD)) fun D hD => h₁ _ D _ (hJ' D hD)
  rw [hint, sum_colourWeight_two (fun x y => hB.1.eq x y) hB.2.2 hb] at h
  refine h.trans ?_
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The anomaly of the contribution of order one.**  From one metric to another it changes by the
change of the gravitational Chern–Simons integral times a forty-eighth of the sum of the squares of
the structure constants. -/
theorem loopContribution_one_sub (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (X : FramedFlatBundle 𝓘(ℝ, E) G)
    {g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)} {r r' s s' : ℝ}
    (h : IsLoopContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
      X.manifold.orientation B 1 r)
    (h' : IsLoopContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g'
      X.manifold.orientation B 1 r')
    (hs : Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s)
    (hs' : Manifold.IsGravitationalChernSimons X.manifold.orientation g' X.framing s') :
    r' - r =
      (s' - s) / 48 * ∑ i, ∑ j, ∑ k, structureConstant 𝓘(ℝ, E) (G := G) B b i j k ^ 2 := by
  obtain ⟨-, hΘ, ⟨L, hL, hd⟩, h⟩ := h
  obtain ⟨-, -, ⟨L', hL', hd'⟩, h'⟩ := h'
  obtain ⟨J, hJ, rfl⟩ := h L hL hd
  obtain ⟨J', hJ', rfl⟩ := h' L' hL' hd'
  have key := sum_graphIntegral_sub ⟨⟨hL.1.1.eq⟩, hL.1.2⟩ hb X hΘ hL hd hL' hd' hJ hJ' hs hs'
  rw [show namingCount 1 = 72 by decide]
  push_cast
  linear_combination -key / 72

end StatementNotions.AxelrodSinger

end
