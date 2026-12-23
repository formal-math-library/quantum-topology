/-
Lemmas only: maps over a path that are not critical lie on weighted arcs.
-/
import Canon.Lemmas.SkeinCount.Path.Interval
import Canon.Lemmas.SkeinCount.Path.Prolonged

/-!
# Arcs at points that are not critical

Where the projection to the time is a local homeomorphism and the weights are locally constant, the
maps over a path form weighted arcs.  Over a prolonged path with isolated maps at its ends this is
so before and after the path.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {A : B.RelativeClass}
  {S : PerturbationScheme B A} {w : S.IntegralWeights}

/-- A map that is not critical, near which the weights are constant, lies on a weighted arc. -/
theorem isWeightedArc_of_isLocalHomeomorphOn {γ : ℝ → S.Param} {q : S.over γ}
    (h : IsLocalHomeomorphOn (fun q : S.over γ => q.1.1) {q})
    (hw : ∀ᶠ q' in 𝓝 q, w (γ q'.1.1) q'.1.2 = w (γ q.1.1) q.1.2) : S.IsWeightedArc w γ q := by
  obtain ⟨e, he, heq⟩ := h q rfl
  have heq' : ∀ q : S.over γ, q.1.1 = e q := fun q => congrFun heq q
  obtain ⟨r, hr, hre⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source he)
  rw [Real.ball_eq_Ioo] at hre
  let J : Set ℝ := Ioo (e q - r) (e q + r)
  have hδ : IsOpenEmbedding fun x : J => e.symm x :=
    e.symm.isOpenEmbedding_restrict.comp
      (.inclusion hre (isOpen_Ioo.preimage continuous_subtype_val))
  have hx : ∀ x : J, (e.symm x).1.1 = x := fun x => (heq' _).trans (e.right_inv (hre x.2))
  have hmono : ∀ s : Set J, StrictMonoOn (fun x : J => (e.symm x).1.1) s := fun s x _ y _ hxy => by
    simp only [hx]
    exact hxy
  let x₀ : J := ⟨e q, by constructor <;> linarith⟩
  have hx₀ : e.symm x₀ = q := e.left_inv he
  obtain ⟨η, hη, hη₀, hηw, hηo, hηp⟩ := exists_strictMono_isOpenEmbedding (Y := S.over γ)
    (f := fun q => q.1.1) continuous_time_over ordConnected_Ioo hδ
    (a := ⟨e q - r / 2, by constructor <;> linarith⟩) (x₀ := x₀)
    (b := ⟨e q + r / 2, by constructor <;> linarith⟩) (Subtype.mk_lt_mk.2 (by linarith))
    (Subtype.mk_lt_mk.2 (by linarith)) (.inl (hmono _)) (.inl (hmono _))
    (N := {q' | w (γ q'.1.1) q'.1.2 = w (γ q.1.1) q.1.2}) (by rwa [hx₀])
  refine ⟨fun x => e.symm (η x), w (γ q.1.1) q.1.2, hηo, ?_, hηp, fun I hI => ⟨1, .inl ⟨rfl, ?_⟩,
    fun x _ => (hηw x).trans (one_mul _).symm⟩⟩
  · simp only [hη₀, hx₀]
  · exact fun x _ y _ hxy => hmono univ (mem_univ _) (mem_univ _) (hη hxy)

/-- Where the parameters of a path are constant and have isolated maps, no map is critical and the
weights are constant. -/
theorem isLocalHomeomorphOn_of_mem_interior (w : S.IntegralWeights) {γ : ℝ → S.Param} {K : Set ℝ}
    (hK : IsClosed K) (hγ : ∀ s ∈ K, ∀ t ∈ K, γ s = γ t) {z : S.over γ} (hz : z.1.1 ∈ interior K)
    (hd : IsDiscrete (S.moduli (γ z.1.1))) :
    IsLocalHomeomorphOn (fun z : S.over γ => z.1.1) {z} ∧
      ∀ᶠ z' in 𝓝 z, w (γ z'.1.1) z'.1.2 = w (γ z.1.1) z.1.2 := by
  obtain ⟨O, hO, hOz⟩ := nhds_inter_eq_singleton_of_mem_discrete hd z.2
  have hU : ∀ᶠ z' in 𝓝 z, z'.1.1 ∈ interior K ∧ z'.1.2 ∈ O :=
    inter_mem (continuous_time_over.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hz))
      ((continuous_snd.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hO)
  have h : ∀ z' : S.over γ, z'.1.1 ∈ interior K → z'.1.2 ∈ O → γ z'.1.1 = γ z.1.1 ∧
      z'.1.2 = z.1.2 := fun z' h1 h2 => by
    have h3 := hγ _ (interior_subset h1) _ (interior_subset hz)
    exact ⟨h3, hOz.subset ⟨h2, (congrArg S.moduli h3).subset z'.2⟩⟩
  refine ⟨(isLocalHomeomorphOn_singleton_iff continuous_time_over).2 ⟨_, hU,
    fun x hx y hy hxy =>
      Subtype.ext (Prod.ext hxy ((h x hx.1 hx.2).2.trans (h y hy.1 hy.2).2.symm)),
    fun x hx => ?_⟩, hU.mono fun x hx => ?_⟩
  · exact (nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hx.1)).symm.trans_le
      (nhdsWithin_le_map_time hK hγ x)
  · obtain ⟨h1, h2⟩ := h x hx.1 hx.2
    rw [h1, h2]

variable {a b : S.Param} {γ : Path a b}

/-- Before and after a path with isolated maps at its ends no map is critical, and all lie on
weighted arcs. -/
theorem isWeightedArc_of_notMem (w : S.IntegralWeights) (ha : IsDiscrete (S.moduli a))
    (hb : IsDiscrete (S.moduli b)) {z : S.over γ.extend} (hz : z.1.1 ∉ Icc (0 : ℝ) 1) :
    IsLocalHomeomorphOn (fun z : S.over γ.extend => z.1.1) {z} ∧ S.IsWeightedArc w γ.extend z := by
  suffices h : IsLocalHomeomorphOn (fun z : S.over γ.extend => z.1.1) {z} ∧
      ∀ᶠ z' in 𝓝 z, w (γ.extend z'.1.1) z'.1.2 = w (γ.extend z.1.1) z.1.2 from
    ⟨h.1, isWeightedArc_of_isLocalHomeomorphOn h.1 h.2⟩
  by_cases h : z.1.1 < 0
  · refine isLocalHomeomorphOn_of_mem_interior w isClosed_Iic (K := Iic 0) (fun s hs t ht => ?_)
      (by rwa [interior_Iic]) ?_
    · rw [γ.extend_of_le_zero hs, γ.extend_of_le_zero ht]
    · rwa [γ.extend_of_le_zero h.le]
  · have h1 : 1 < z.1.1 := not_le.1 fun h' => hz ⟨not_lt.1 h, h'⟩
    refine isLocalHomeomorphOn_of_mem_interior w isClosed_Ici (K := Ici 1) (fun s hs t ht => ?_)
      (by rwa [interior_Ici]) ?_
    · rw [γ.extend_of_one_le hs, γ.extend_of_one_le ht]
    · rwa [γ.extend_of_one_le h1.le]

end SkeinsOnBranes.PerturbationScheme

end
