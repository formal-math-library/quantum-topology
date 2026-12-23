/-
Embeddings of compact manifolds with a prescribed germ along a closed set.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Embeddings with a prescribed germ

A compact manifold, possibly with boundary or corners, embeds in `T × V`, for an
infinite-dimensional Banach space `V`, with a prescribed germ along a closed set, provided the
germ is an embedding.  If the first coordinate of the germ stays in a convex set, so does that of
the embedding, and it is interior wherever this is so for the germ.  The new directions avoid the
secants and tangents of the germ, a countable union of compact sets and hence meagre.

## Main results

* `Manifold.exists_linear_disjoint`: subspaces of every finite dimension meeting a σ-compact set
  trivially.
* `Manifold.exists_embedding_eq_nhdsSet`: the embedding.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The tangent bundle of a compact manifold with corners is σ-compact. -/
theorem sigmaCompactSpace_tangentBundle_of_compactSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] : SigmaCompactSpace (TangentBundle I M) := by
  have := I.secondCountableTopology
  have := I.locallyCompactSpace
  have : LocallyCompactSpace (ModelProd H E) := inferInstanceAs (LocallyCompactSpace (H × E))
  have : SecondCountableTopology (ModelProd H E) :=
    inferInstanceAs (SecondCountableTopology (H × E))
  have : LocallyCompactSpace (TangentBundle I M) := ChartedSpace.locallyCompactSpace (ModelProd H E) _
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source H x⟩
  have : SecondCountableTopology (TangentBundle I M) := by
    refine ChartedSpace.secondCountable_of_countable_cover (ModelProd H E)
      (s := (fun x : M => (⟨x, 0⟩ : TangentBundle I M)) '' (t : Set M)) ?_
      (t.finite_toSet.image _).countable
    refine eq_univ_of_forall fun v => ?_
    obtain ⟨x, hx, hvx⟩ := mem_iUnion₂.1 (ht (mem_univ v.proj))
    refine mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hx, ?_⟩
    rw [TangentBundle.mem_chart_source_iff]
    exact hvx
  infer_instance

/-- An infinite-dimensional Banach space has subspaces of every finite dimension which meet a
given countable union of compact sets at most in zero. -/
theorem exists_linear_disjoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (hV : ¬FiniteDimensional ℝ V) {A : Set V} (hA : IsSigmaCompact A) (K : Type*)
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] :
    ∃ L : K →L[ℝ] V, ∀ c, L c ∈ A → c = 0 := by
  -- a vector with no nonzero multiple in a countable union of compact sets
  have step : ∀ B : Set V, IsSigmaCompact B → ∃ v : V, ∀ t : ℝ, t • v ∈ B → t = 0 := by
    intro B hB
    have hS : IsSigmaCompact ((fun p : ℝ × V => p.1 • p.2) '' (univ ×ˢ B)) := by
      obtain ⟨C, hC, hCB⟩ := hB
      refine IsSigmaCompact.image (by fun_prop) ?_
      rw [← hCB, prod_iUnion]
      exact isSigmaCompact_iUnion _ fun n => by
        obtain ⟨D, hD, hDu⟩ := isSigmaCompact_univ (X := ℝ)
        rw [← hDu, iUnion_prod_const]
        exact isSigmaCompact_iUnion _ fun k => ((hD k).prod (hC n)).isSigmaCompact
    obtain ⟨C, hC, hCS⟩ := hS
    by_contra hcon
    push Not at hcon
    have huniv : ⋃ n, C n = univ := by
      rw [hCS]
      refine eq_univ_of_forall fun v => ?_
      obtain ⟨t, ht, ht0⟩ := hcon v
      exact ⟨(t⁻¹, t • v), ⟨trivial, ht⟩, inv_smul_smul₀ ht0 v⟩
    obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed (fun n => (hC n).isClosed) huniv
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    refine hV ?_
    refine FiniteDimensional.of_isCompact_closedBall (𝕜 := ℝ) (r := ε / 2) (by linarith) (c := x) ?_
    exact (hC n).of_isClosed_subset Metric.isClosed_closedBall
      ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  have main : ∀ n : ℕ, ∃ v : Fin n → V, ∀ c : Fin n → ℝ, (∑ i, c i • v i) ∈ A → c = 0 := by
    intro n
    induction n with
    | zero => exact ⟨0, fun c _ => funext fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := step ((fun p : (Fin n → ℝ) × V => p.2 - ∑ i, p.1 i • v i) '' (univ ×ˢ A)) (by
        refine IsSigmaCompact.image (by fun_prop) ?_
        obtain ⟨C, hC, hCA⟩ := hA
        obtain ⟨D, hD, hDu⟩ := isSigmaCompact_univ (X := Fin n → ℝ)
        rw [← hCA, ← hDu, prod_iUnion]
        refine isSigmaCompact_iUnion _ fun k => ?_
        rw [iUnion_prod_const]
        exact isSigmaCompact_iUnion _ fun j => ((hD j).prod (hC k)).isSigmaCompact)
      refine ⟨Fin.cons w v, fun c hc => ?_⟩
      rw [Fin.sum_univ_succ] at hc
      simp only [Fin.cons_zero, Fin.cons_succ] at hc
      have h0 : c 0 = 0 := hw _ ⟨(Fin.tail c, _), ⟨trivial, hc⟩, by simp [Fin.tail]⟩
      rw [h0, zero_smul, zero_add] at hc
      have := hv _ hc
      exact funext fun i => Fin.cases h0 (fun j => congrFun this j) i
  obtain ⟨v, hv⟩ := main (Module.finrank ℝ K)
  refine ⟨((Module.finBasis ℝ K).constr ℝ v).toContinuousLinearMap, fun c hc => ?_⟩
  have h : ((Module.finBasis ℝ K).constr ℝ v) c ∈ A := hc
  rw [Module.Basis.constr_apply_fintype] at h
  exact (Module.finBasis ℝ K).equivFun.injective ((hv _ h).trans (map_zero _).symm)

/-- Where the differential of a function kills a vector, that of its product with a map is the
multiple of the differential of the map. -/
theorem mfderiv_smul_apply_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → ℝ} {g : M → W}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ, W) g x)
    {v : TangentSpace I x} (hv : mfderiv I 𝓘(ℝ) f x v = 0) :
    mfderiv I 𝓘(ℝ, W) (fun y => f y • g y) x v = f x • (mfderiv I 𝓘(ℝ, W) g x v : W) := by
  have hΦ : HasFDerivAt (fun p : ℝ × W => p.1 • p.2)
      (f x • ContinuousLinearMap.snd ℝ ℝ W + (ContinuousLinearMap.fst ℝ ℝ W).smulRight (g x))
      (f x, g x) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (f x, g x))).smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (f x, g x)))
  have hp : HasMFDerivAt I 𝓘(ℝ, ℝ × W) (fun y => (f y, g y)) x
      ((mfderiv I 𝓘(ℝ) f x).prod (mfderiv I 𝓘(ℝ, W) g x)) :=
    ⟨hf.continuousAt.prodMk hg.continuousAt,
      hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  have h := hΦ.hasMFDerivAt.comp x hp
  refine (DFunLike.congr_fun h.mfderiv v).trans ?_
  show f x • (id (α := W) (mfderiv I 𝓘(ℝ, W) g x v)) +
    (id (α := ℝ) (mfderiv I 𝓘(ℝ) f x v)) • g x = f x • (id (α := W) (mfderiv I 𝓘(ℝ, W) g x v))
  rw [show id (α := ℝ) (mfderiv I 𝓘(ℝ) f x v) = 0 from hv, zero_smul, add_zero]

/-- A compact manifold embeds with a prescribed germ along a closed set. -/
theorem exists_embedding_eq_nhdsSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (hV : ¬FiniteDimensional ℝ V)
    {B U : Set M} (hB : IsClosed B) (hU : IsOpen U) (hBU : B ⊆ U) {G : M → T × V}
    (hG : ContMDiffOn I 𝓘(ℝ, T × V) ∞ G U) (hinj : InjOn G U)
    (himm : ∀ x ∈ U, Injective (mfderiv I 𝓘(ℝ, T × V) G x)) {C : Set T} (hC : Convex ℝ C) {c : T}
    (hc : c ∈ interior C) (hGC : ∀ x ∈ U, (G x).1 ∈ C)
    (hGint : ∀ x ∈ U, x ∉ B → (G x).1 ∈ interior C) :
    ∃ F : M → T × V, ContMDiff I 𝓘(ℝ, T × V) ∞ F ∧ IsClosedEmbedding F ∧
      (∀ x, Injective (mfderiv I 𝓘(ℝ, T × V) F x)) ∧ (∀ᶠ x in 𝓝ˢ B, F x = G x) ∧
      ∀ x, (F x).1 ∈ C ∧ (x ∉ B → (F x).1 ∈ interior C) := by
  obtain ⟨n, w, hw, hwemb, hwd⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨U', hU'o, hBU', hU'U⟩ := normal_exists_closure_subset hB hU hBU
  obtain ⟨ρ, hρB, hρ0, hρ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    (t := closure U') hB (hBU'.trans (interior_maximal subset_closure hU'o))
  have hρU : ∀ x, ρ x ≠ 0 → x ∈ U := fun x hx =>
    hU'U (not_not.1 fun h => hx (hρ0 x h))
  set G₀ : M → T × V := fun x => ρ x • (G x - (c, 0)) + (c, 0)
  have hG₀ : ContMDiff I 𝓘(ℝ, T × V) ∞ G₀ := by
    refine ContMDiff.add ?_ contMDiff_const
    refine contMDiff_of_tsupport fun x hx => ?_
    have hxU : x ∈ U := hU'U ((closure_minimal (fun y hy => ?_) isClosed_closure) hx)
    · exact (ρ.contMDiff.contMDiffOn.smul (hG.sub contMDiffOn_const) x hxU).contMDiffAt
        (hU.mem_nhds hxU)
    · exact not_not.1 fun h => hy (by simp [hρ0 y h])
  -- the secants and tangents of the germ in the second coordinate
  set g : M → V := fun x => (G₀ x).2
  have hg : ContMDiff I 𝓘(ℝ, V) ∞ g := (contMDiff_prod_module_iff _).1 hG₀ |>.2
  set A : Set V := range (fun p : M × M => g p.1 - g p.2) ∪
    range (fun v : TangentBundle I M => (tangentMap I 𝓘(ℝ, V) g v).2) with hA
  have hAσ : IsSigmaCompact A := by
    have := sigmaCompactSpace_tangentBundle_of_compactSpace (I := I) (M := M)
    have hd : Continuous fun v : TangentBundle I M => (tangentMap I 𝓘(ℝ, V) g v).2 :=
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous).comp
        (hg.continuous_tangentMap (by simp))
    have h1 : IsSigmaCompact (range fun p : M × M => g p.1 - g p.2) :=
      (isCompact_range ((hg.continuous.comp continuous_fst).sub
        (hg.continuous.comp continuous_snd))).isSigmaCompact
    have h2 := isSigmaCompact_range hd
    rw [hA, ← sUnion_pair]
    exact isSigmaCompact_sUnion _ ((countable_singleton _).insert _) (by
      rintro ⟨s, hs⟩
      rcases hs with rfl | rfl
      exacts [h1, h2])
  obtain ⟨L, hL⟩ := exists_linear_disjoint hV hAσ (ℝ × EuclideanSpace ℝ (Fin n))
  set Q : M → ℝ × EuclideanSpace ℝ (Fin n) := fun x => (1 - ρ x, (1 - ρ x) • w x)
  set F : M → T × V := fun x => G₀ x + (0, L (Q x))
  have hQ : ContMDiff I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞ Q :=
    (contMDiff_const.sub ρ.contMDiff).prodMk_space ((contMDiff_const.sub ρ.contMDiff).smul hw)
  have hLQ : ContMDiff I 𝓘(ℝ, T × V) ∞ fun x => ((0 : T), L (Q x)) :=
    contMDiff_const.prodMk_space (L.contMDiff.comp hQ)
  have hF : ContMDiff I 𝓘(ℝ, T × V) ∞ F := hG₀.add hLQ
  have hone : ∀ x, (Q x).1 = 0 → x ∈ U ∧ F x = G x ∧ ρ x = 1 := fun x h => by
    have h1 : ρ x = 1 := (sub_eq_zero.1 (show 1 - ρ x = 0 from h)).symm
    exact ⟨hρU x (by simp [h1]), by simp [F, G₀, Q, h1, ← Prod.zero_eq_mk], h1⟩
  refine ⟨F, hF, hF.continuous.isClosedEmbedding fun x y h => ?_, fun x => ?_, ?_, fun x => ?_⟩
  · have hq : Q x = Q y := by
      refine (sub_eq_zero.1 (hL _ (Or.inl ⟨(x, y), ?_⟩))).symm
      have h2 : g x + L (Q x) = g y + L (Q y) := congrArg Prod.snd h
      show g x - g y = L (Q y - Q x)
      rw [map_sub, sub_eq_sub_iff_add_eq_add, h2, add_comm]
    by_cases h0 : (Q x).1 = 0
    · obtain ⟨hx, hFx, -⟩ := hone x h0
      obtain ⟨hy, hFy, -⟩ := hone y (hq ▸ h0)
      exact hinj hx hy (hFx ▸ hFy ▸ h)
    · refine hwemb.injective (smul_right_injective _ h0 ?_)
      have h2 := congrArg Prod.snd hq
      have h1 := congrArg Prod.fst hq
      simp only [Q] at h1 h2
      rwa [← h1] at h2
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hFd := ((hG₀.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.add
      (hLQ.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
    have hd2 : HasMFDerivAt I 𝓘(ℝ, T × V) (fun y => ((0 : T), L (Q y))) x
        (((0 : ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] T).prod L).comp
          (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) Q x)) :=
      ((((0 : ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] T).prod L)).hasMFDerivAt).comp x
        (hQ.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [hd2.mfderiv] at hFd
    have hsum := (DFunLike.congr_fun hFd v).symm.trans hv
    have hgd : mfderiv I 𝓘(ℝ, V) g x v =
        (id (α := T × V) (mfderiv I 𝓘(ℝ, T × V) G₀ x v)).2 :=
      DFunLike.congr_fun (((ContinuousLinearMap.snd ℝ T V).hasMFDerivAt).comp x
        (hG₀.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv v
    have hQd : mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) Q x v = 0 := by
      set u : ℝ × EuclideanSpace ℝ (Fin n) :=
        id (α := ℝ × EuclideanSpace ℝ (Fin n)) (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) Q x v)
      show u = 0
      refine neg_eq_zero.1 (hL (-u) (Or.inr ⟨⟨x, v⟩, ?_⟩))
      show id (α := V) (mfderiv I 𝓘(ℝ, V) g x v) = L (-u)
      rw [map_neg, show id (α := V) (mfderiv I 𝓘(ℝ, V) g x v) =
        (id (α := T × V) (mfderiv I 𝓘(ℝ, T × V) G₀ x v)).2 from hgd]
      exact eq_neg_of_add_eq_zero_left (congrArg Prod.snd hsum)
    have hρd : mfderiv I 𝓘(ℝ) (fun y => 1 - ρ y) x v = 0 := by
      have hcomp := (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasMFDerivAt
        (x := Q x)).comp x (hQ.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      exact (DFunLike.congr_fun hcomp v).trans (congrArg Prod.fst hQd)
    by_cases h0 : (Q x).1 = 0
    · obtain ⟨hxU, -, h1⟩ := hone x h0
      have hGd : MDifferentiableAt I 𝓘(ℝ, T × V) G x :=
        (hG.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
      refine himm x hxU ?_
      rw [map_zero]
      have hρ' : mfderiv I 𝓘(ℝ) ρ x v = 0 := by
        have := ((hasMFDerivAt_const (1 : ℝ) x).sub
          (ρ.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
        have h := (DFunLike.congr_fun this v).symm.trans hρd
        exact neg_eq_zero.1 ((zero_sub _).symm.trans h)
      have hGc : HasMFDerivAt I 𝓘(ℝ, T × V) (fun y => G y - (c, 0)) x
          (mfderiv I 𝓘(ℝ, T × V) G x - 0) :=
        hGd.hasMFDerivAt.sub (hasMFDerivAt_const ((c, 0) : T × V) x)
      have hρx : MDifferentiableAt I 𝓘(ℝ) ρ x := ρ.contMDiff.mdifferentiableAt (by simp)
      have hG₀d := ((MDifferentiableAt.smul hρx hGc.mdifferentiableAt).hasMFDerivAt.add
        (hasMFDerivAt_const ((c, 0) : T × V) x)).mfderiv
      have hsmul : mfderiv I 𝓘(ℝ, T × V) (fun y => ρ y • (G y - (c, 0))) x v =
          ρ x • ((mfderiv I 𝓘(ℝ, T × V) G x - 0) v : T × V) := by
        rw [mfderiv_smul_apply_of_eq_zero hρx hGc.mdifferentiableAt hρ', hGc.mfderiv]
        rfl
      have h2 : id (α := T × V) (mfderiv I 𝓘(ℝ, T × V) G₀ x v) = 0 := by
        refine Eq.trans ?_ hsum
        show _ = id (α := T × V) (mfderiv I 𝓘(ℝ, T × V) G₀ x v) +
          ((0 : T), L (id (α := ℝ × EuclideanSpace ℝ (Fin n))
            (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) Q x v)))
        rw [show id (α := ℝ × EuclideanSpace ℝ (Fin n))
          (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) Q x v) = 0 from hQd, map_zero,
          ← Prod.zero_eq_mk, add_zero]
      refine Eq.trans ?_ ((DFunLike.congr_fun hG₀d v).symm.trans h2)
      show _ = id (α := T × V) (mfderiv I 𝓘(ℝ, T × V) (fun y => ρ y • (G y - (c, 0))) x v) + 0
      rw [show id (α := T × V) (mfderiv I 𝓘(ℝ, T × V) (fun y => ρ y • (G y - (c, 0))) x v) = _
        from hsmul, h1, one_smul]
      exact ((add_zero _).trans (sub_zero _)).symm
    · refine hwd x ?_
      rw [map_zero]
      have hQ2 := (((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasMFDerivAt
        (x := Q x)).comp x (hQ.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      have h := (DFunLike.congr_fun hQ2 v).trans (congrArg Prod.snd hQd)
      have h' := mfderiv_smul_apply_of_eq_zero
        ((contMDiff_const.sub ρ.contMDiff).mdifferentiableAt (by simp))
        (hw.mdifferentiableAt (x := x) (by simp)) hρd
      exact (smul_eq_zero.1 (h'.symm.trans h)).resolve_left h0
  · filter_upwards [hρB] with x hx
    simp [F, G₀, Q, hx, ← Prod.zero_eq_mk]
  · have h1 : (F x).1 = ρ x • (G x).1 + (1 - ρ x) • c := by
      simp [F, G₀, smul_sub, sub_smul]
      abel
    rcases eq_or_ne (ρ x) 0 with h | h
    · simp [h1, h, interior_subset hc, hc]
    refine ⟨h1 ▸ hC (hGC x (hρU x h)) (interior_subset hc) (hρ01 x).1 (by linarith [(hρ01 x).2])
      (by ring), fun hxB => ?_⟩
    rcases eq_or_ne (ρ x) 1 with h' | h'
    · simpa [h1, h'] using hGint x (hρU x h) hxB
    · exact h1 ▸ hC.combo_self_interior_mem_interior (hGC x (hρU x h)) hc (hρ01 x).1
        (sub_pos.2 ((hρ01 x).2.lt_of_ne h')) (by ring)

end Manifold
