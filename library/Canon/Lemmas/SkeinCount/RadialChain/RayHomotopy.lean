/-
Short rays that start at a Lagrangian.
-/
import Canon.Lemmas.Manifold.RelativeSmoothing
import Canon.Lemmas.Manifold.SectionSheets
import Canon.Lemmas.SkeinCount.SingularBrane
import Canon.Lemmas.Topology.ProperNeighbourhood

/-!
# Short rays from a Lagrangian

Let a neighbourhood of a Lagrangian `L` be identified with one of the zero section of `T*L`.  The
covectors of a field on `L`, multiplied by small positive and negative numbers, give short rays on
both sides of `L`.  If they are short enough, then two copies of `L` are led along them from their
endpoints to `L` by a proper homotopy.

## Main results

* `SkeinsOnBranes.CotangentTube.exists_rayHomotopy`: the homotopy.
-/

open Set Topology
open scoped ContDiff Manifold

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **Short rays**: a proper homotopy leads the endpoints of short rays back to the Lagrangian. -/
theorem CotangentTube.exists_rayHomotopy {i : C(M, X)} (hi : IsClosedEmbedding i)
    (T : CotangentTube σ IM i) {α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ}
    (hα : ContMDiff IM (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      fun m => (⟨m, α m⟩ : Manifold.CotangentBundle IM M)) :
    ∃ (δ : M → ℝ) (H : C(unitInterval × (M ⊕ M), X)), Continuous δ ∧ (∀ m, 0 < δ m ∧ δ m < 1) ∧
      (∀ m (t : ℝ), |t| ≤ δ m → (⟨m, t • α m⟩ : Manifold.CotangentBundle IM M) ∈ T.domain) ∧
      IsProperMap H ∧ ∀ t b, H (t, b) = T.toFun ⟨Sum.elim id id b,
        (sheetSign b * min (1 - t : ℝ) (δ (Sum.elim id id b))) • α (Sum.elim id id b)⟩ := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have : T2Space M := hi.isEmbedding.t2Space
  have : SigmaCompactSpace M := hi.sigmaCompactSpace
  have : LocallyCompactSpace M := hi.locallyCompactSpace
  -- the multiples of the covectors
  let ψ : ℝ × M → Manifold.CotangentBundle IM M := fun p => ⟨p.2, p.1 • α p.2⟩
  have hψ : Continuous ψ := ContMDiff.continuous (I := 𝓘(ℝ, ℝ).prod IM)
    (I' := IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (n := ∞) fun p => Manifold.contMDiffAt_smul_section (hα p.2)
  have hψ0 (m) : ψ (0, m) = ⟨m, 0⟩ := congrArg (Bundle.TotalSpace.mk m) (zero_smul ℝ _)
  have hU : IsOpen (ψ ⁻¹' T.domain) := T.isOpen_domain.preimage hψ
  have hT : ContinuousOn (T.toFun ∘ ψ) (ψ ⁻¹' T.domain) :=
    T.isLocalDiffeomorphOn.contMDiffOn.continuousOn.comp hψ.continuousOn fun _ h => h
  -- those whose points are so near to the Lagrangian that homotopies through them are proper
  obtain ⟨O, hO, hiO, hp⟩ := Manifold.exists_isOpen_isProperMap (E := E)
    (F := ⟨Sum.elim i i, by fun_prop⟩) (isProperMap_sumElim hi.isProperMap hi.isProperMap)
  let V (j : M → M ⊕ M) : Set (ℝ × M) :=
    ψ ⁻¹' T.domain ∩ (fun p => (j p.2, T.toFun (ψ p))) ⁻¹' O
  have hV {j : M → M ⊕ M} (hj : Continuous j) : IsOpen (V j) :=
    ((hj.comp continuous_snd).continuousOn.prodMk hT).isOpen_inter_preimage hU hO
  have h0V {j : M → M ⊕ M} (hj : ∀ m, Sum.elim i i (j m) = i m) (m : M) : (0, m) ∈ V j :=
    ⟨by rw [mem_preimage, hψ0]; exact T.zero_mem_domain m, by
      rw [mem_preimage, hψ0, T.apply_zero, ← hj]; exact hiO _⟩
  -- the length of the rays
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun m => {c : ℝ | (0 < c ∧ c < 1) ∧ ∀ s, |s| ≤ c → (s, m) ∈ V Sum.inl ∩ V Sum.inr})
    (fun m => OrdConnected.convex ⟨fun a ha b hb c hc =>
      ⟨⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩, fun s hs => hb.2 s (hs.trans hc.2)⟩⟩)
    fun m => by
      obtain ⟨A, hA, N, hN, h⟩ := mem_nhds_prod_iff.1
        (((hV continuous_inl).inter (hV continuous_inr)).mem_nhds
          ⟨h0V (fun _ => rfl) m, h0V (fun _ => rfl) m⟩)
      obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
      refine ⟨min (ε / 2) (1 / 2), ?_⟩
      filter_upwards [hN] with x hx
      refine ⟨⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, fun s hs =>
        h ⟨hεA ?_, hx⟩⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (hs.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  let q : M ⊕ M → M := Sum.elim id id
  have hq : Continuous q := continuous_id.sumElim continuous_id
  have hs : Continuous (sheetSign : M ⊕ M → ℝ) := continuous_const.sumElim continuous_const
  have hlen (p : unitInterval × (M ⊕ M)) :
      |sheetSign p.2 * min (1 - p.1 : ℝ) (δ (q p.2))| ≤ δ (q p.2) := by
    have h1 : |min (1 - p.1 : ℝ) (δ (q p.2))| ≤ δ (q p.2) := by
      rw [abs_of_nonneg (le_min (sub_nonneg.2 p.1.2.2) (hδ _).1.1.le)]
      exact min_le_right _ _
    rcases p with ⟨t, b | b⟩ <;> simpa [sheetSign] using h1
  let g : unitInterval × (M ⊕ M) → ℝ × M := fun p =>
    (sheetSign p.2 * min (1 - p.1 : ℝ) (δ (q p.2)), q p.2)
  have hg : Continuous g := by fun_prop
  refine ⟨δ, ⟨fun p => T.toFun (ψ (g p)), hT.comp_continuous hg fun p =>
    ((hδ _).2 _ (hlen p)).1.1⟩, δ.continuous, fun m => (hδ m).1, fun m t ht => ((hδ m).2 t ht).1.1,
    hp _ fun p => ?_, fun _ _ => rfl⟩
  have h1 := (hδ _).2 _ (hlen p)
  rcases p with ⟨t, b | b⟩
  exacts [h1.1.2, h1.2.2]

end SkeinsOnBranes
