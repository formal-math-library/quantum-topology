/-
Transverse curves have shifts along `Jν` that are transverse to the chain.
-/
import Canon.Lemmas.Manifold.FreeDeformation
import Canon.Lemmas.SkeinCount.Shift.Exists
import Canon.Lemmas.SkeinCount.Shift.Invariance

/-!
# Generic shifts

Every transverse curve has shifts along `Jν` that are transverse to the four-chain for arbitrarily
small times: a shift is deformed near the boundary, to second order in the time.

## Main results

* `SkeinsOnBranes.BraneFamily.IsTransverse.exists_isShift_transverse`: generic shifts.
-/

open scoped Manifold Topology ContDiff
open Filter Function MeasureTheory Metric Set

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {s : P} {u : NodalMap E X}

/-- A shift stays one when it is deformed in a part of the surface, to second order in the time. -/
theorem NodalMap.IsShift.deform {V K : Set u.carrier} {Φ : ℝ × u.carrier → X}
    (hΦ : u.IsShift B s V Φ) (hVK : V ⊆ K) {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) × ℝ × X → X} (hg : Manifold.IsFreeDeformation E ∅ g)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ ball 0 1) {χ : u.carrier → ℝ}
    (hχ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ χ) (hχK : ∀ p ∉ K, χ p = 0) :
    u.IsShift B s K fun x => g (w, x.1 ^ 2 * χ x.2, Φ x) := by
  have h0 (x : ℝ × u.carrier) (hx : x.1 ^ 2 * χ x.2 = 0) : g (w, x.1 ^ 2 * χ x.2, Φ x) = Φ x :=
    hg.apply_eq w _ _ (Or.inl hx.le)
  refine ⟨?_, fun p => ?_, fun t p hp => ?_, fun p hp => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
        fun x : ℝ × u.carrier => x.1 ^ 2 * χ x.2 :=
      (contMDiff_fst.pow 2).mul (hχ.comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) ∞
        fun x : ℝ × u.carrier => (w, x.1 ^ 2 * χ x.2, Φ x) :=
      contMDiff_const.prodMk (h1.prodMk hΦ.1)
    exact contMDiffOn_univ.1 (hg.contMDiffOn.comp h2.contMDiffOn fun x _ => ⟨hw, mem_univ _⟩)
  · exact (h0 (0, p) (by simp)).trans (hΦ.2.1 p)
  · exact (h0 (t, p) (by simp [hχK p hp])).trans (hΦ.2.2.1 t p fun h => hp (hVK h))
  · obtain ⟨m, τ, ν, h1, h2, h3, h4⟩ := hΦ.2.2.2 p hp
    refine ⟨m, τ, ν, h1, h2, h3, fun v => ?_⟩
    let D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ (t, p)) 0
    have h5 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ (t, p)) 0 D :=
      ((hΦ.1.comp (contMDiff_id.prodMk (contMDiff_const (c := p)))).mdifferentiable (by simp)
        (0 : ℝ)).hasMFDerivAt
    let A : ℝ →L[ℝ] ℝ := fderiv ℝ (fun t : ℝ => t ^ 2 * χ p) 0
    have h6 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2 * χ p) 0 A :=
      (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => t ^ 2 * χ p) 0).hasFDerivAt.hasMFDerivAt
    have h7 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun q => g (w, q))
        (0 ^ 2 * χ p, Φ (0, p)) (ContinuousLinearMap.snd ℝ ℝ E) :=
      hg.hasMFDerivAt w hw _ _ (Or.inl (by simp))
    have h8 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => g (w, t ^ 2 * χ p, Φ (t, p))) 0 D :=
      HasMFDerivAt.comp (0 : ℝ) h7 (h6.prodMk h5)
    have h9 := h4 v
    rw [← h5.mfderiv.trans h8.mfderiv.symm]
    exact h9

/-- **Transverse curves have generic shifts**: in each neighbourhood of the boundary there is a
shift along `Jν` whose curves are transverse to the chain for arbitrarily small times. -/
theorem BraneFamily.IsTransverse.exists_isShift_transverse [T2Space X] [SigmaCompactSpace X]
    (h : B.IsTransverse s u) {K : Set u.carrier} (hK : K ∈ 𝓝ˢ ((𝓡∂ 2).boundary u.carrier)) :
    ∃ Φ, u.IsShift B s K Φ ∧ ∃ᶠ t in 𝓝[>] (0 : ℝ),
      Manifold.Transverse (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Φ (t, p)) (B.chainMap s) := by
  have hC : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ (B.chainMap s) :=
    B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id)
  have (n : ℕ) [NeZero n] : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  have : SecondCountableTopology u.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) u.carrier
  have : SigmaCompactSpace B.Chain := ⟨⟨fun n => B.chainMap s ⁻¹' compactCovering X n, fun n =>
    (isProperMap_slice B.isProperMap_chainMap s).isCompact_preimage (isCompact_compactCovering X n),
    by rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩
  have : SecondCountableTopology B.Chain :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) B.Chain
  obtain ⟨V, hV, hbV, hVK⟩ := normal_exists_closure_subset
    ((𝓡∂ 2).isClosed_boundary (M := u.carrier) (n := ∞) (by simp)) isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hK)
  obtain ⟨Φ₀, hΦ₀⟩ := NodalMap.exists_isShift h.1 (fun p hp m hm => ((h.2.1 p hp).2 m hm).1)
    (hV.mem_nhdsSet.2 hbV)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 2) (n := ⊤)
    isOpen_interior.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hVK)
  obtain ⟨N, g, hg, -⟩ := Manifold.exists_isFreeDeformation (E := E) (X := X) isClosed_empty
    isOpen_univ fun _ => trivial
  have hΦt (t : ℝ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ fun p => Φ₀ (t, p) :=
    hΦ₀.1.comp (contMDiff_const.prodMk contMDiff_id)
  have hid (x : X) (q : B.Chain) :
      Surjective (Manifold.sumDeriv 𝓘(ℝ, E) (𝓡∂ 4) 𝓘(ℝ, E) id (B.chainMap s) x q) := fun v => by
    let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) q
    refine ⟨(v, 0), (Manifold.sumDeriv_apply _ _ _ _ _ _).trans ?_⟩
    exact (congrArg₂ (fun a b : E => a + b) (DFunLike.congr_fun mfderiv_id v) (map_zero D)).trans
      (add_zero v)
  -- a generic deformation, of second order in the time
  have hae (n : ℕ) := hg.ae_surjective_sumDeriv (IA := 𝓡∂ 2)
    (τ := fun p => (1 / ((n : ℝ) + 1)) ^ 2 * χ p) (contMDiff_const.mul χ.contMDiff)
    (hΦt (1 / ((n : ℝ) + 1))) contMDiff_id hC (fun x q _ _ => hid x q) fun p hp q _ hτ he => by
      have h1 : χ p = 0 := le_antisymm (nonpos_of_mul_nonpos_right
        (hτ.resolve_right (notMem_empty _)) (by positivity)) (hχ p).1
      have h2 : p ∉ closure V := fun hpV => one_ne_zero ((hχ1 hpV).symm.trans h1)
      have h3 : (fun p => Φ₀ (1 / ((n : ℝ) + 1), p)) =ᶠ[𝓝 p] u.toFun :=
        eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds h2) fun p hp =>
          hΦ₀.2.2.1 _ p fun hpV => hp (subset_closure hpV)
      have h4 := (h.2.2 p hp).2 q (h3.self_of_nhds.symm.trans he)
      show Surjective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) (fun p => Φ₀ (1 / ((n : ℝ) + 1), p))
        (B.chainMap s) p q)
      unfold Manifold.sumDeriv at h4 ⊢
      rwa [h3.mfderiv_eq]
  obtain ⟨w, hw, hwb⟩ := ((ae_all_iff.2 hae).and_frequently
    (frequently_ae_mem_iff.2 (measure_ball_pos volume 0 one_pos).ne')).exists
  have hΦ := hΦ₀.deform (subset_closure.trans (hVK.trans interior_subset)) hg hwb χ.contMDiff
    fun p hp => hχ0 fun hpK => hp (interior_subset hpK)
  refine ⟨_, hΦ, ?_⟩
  obtain ⟨Θ, hΘ, -, hΘs⟩ := h.exists_family hΦ hΦ
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by
      show (0 : ℝ) < _
      positivity⟩
  refine ht.frequently ((ht.eventually hΘs).mono fun n hn p q he => ?_).frequently
  obtain ⟨-, h1, h2⟩ := hn 0 ⟨le_rfl, zero_le_one⟩ p
  rw [hΘ] at h1 h2
  have hp : p ∈ (𝓡∂ 2).interior u.carrier :=
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p).resolve_right fun hp => h2 hp ⟨q, he.symm⟩
  have hq : q ∈ (𝓡∂ 4).interior B.Chain := by
    refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint q).resolve_right fun hq => ?_
    obtain ⟨m, rfl⟩ : q ∈ range B.boundaryParam := B.isBoundary.2.2.1 ▸ hq
    exact h1 ⟨_, (B.chainMap_boundaryParam s m).symm.trans he.symm⟩
  exact hw n hwb p hp q hq he

end SkeinsOnBranes
