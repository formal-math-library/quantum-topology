/-
The signs and the weights of the solutions of perturbations are locally constant.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Lemmas.BareCurves.CleanFamily
import Canon.Lemmas.BareCurves.Domains.ExactChange
import Canon.Lemmas.BareCurves.LimitEquation
import Canon.Lemmas.BareCurves.NearbyTimes
import Canon.Lemmas.BareCurves.RealVolumes
import Canon.Lemmas.BareCurves.Value.SignLocal
import Canon.Lemmas.SkeinCount.ImmersedCurve

/-!
# Weights are locally constant

Let the almost complex structure of the target, or a perturbation of it, move with the time.  The
solutions near an embedded regular one, at times near its own, have its sign and its weight.  The
threefold is Lagrangian and has Maslov class zero.

## Main results

* `Supplements.eventually_hasSign`: signs are locally constant.
* `Supplements.eventually_hasWeight`: weights are locally constant.
-/

open BareCurves Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace Supplements

/-- What holds for all bare maps that exactly tend to `u` holds for all that tend to `u`. -/
theorem eventually_approach {T : Type*} {l : Filter T} {X : Type} [TopologicalSpace X] {L : Set X}
    {u : BareMap L} {R : T → BareMap L → Prop}
    (h : ∀ Q, ∀ᶠ q in l ×ˢ u.exactApproach Q, R q.1 q.2.1) (P : Finset u.carrier) :
    ∀ᶠ q in l ×ˢ u.approach P, R q.1 q.2.1 := by
  obtain ⟨Q, -, hQ⟩ := u.exists_map_approach_le P
  have h1 : ∀ᶠ q in l ×ˢ (u.exactApproach Q).map Sigma.fst, R q.1 q.2 := by
    rw [prod_map_right]
    exact eventually_map.2 (h Q)
  have h2 := h1.filter_mono (prod_mono_right l hQ)
  rw [prod_map_right] at h2
  exact eventually_map.1 h2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {σ : SymplecticForm 𝓘(ℝ, E) X} {t₀ : ℝ} {u : BareMap (range i)}

section Sign

variable {J : ℝ → EndoField E X} (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hJ : IsSmoothFamily J t₀)
  (hσ : σ.IsTamed (J t₀))

include hi hJ hσ

omit [T2Space X] in
/-- The maps near one that is not holomorphic are not holomorphic. -/
theorem eventually_not_isHolomorphic (hu : ¬ u.IsHolomorphic fun _ => J t₀) (P : Finset u.carrier) :
    ∀ᶠ q in 𝓝 t₀ ×ˢ u.approach P, ¬ q.2.1.IsHolomorphic fun _ => J q.1 := by
  refine eventually_approach (R := fun t v => ¬ v.IsHolomorphic fun _ => J t) (fun Q => ?_) P
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  have hK := isCompact_range u.continuous_toFun
  obtain ⟨K, hKc, hKu⟩ := exists_compact_superset hK
  obtain ⟨r, hr, hlim⟩ := isHolomorphic_of_tendsto.{1} hJ.isAlmostComplexStructure hσ hi hK
  obtain ⟨O, hO, hJO, -⟩ := id hJ
  let G : Set (ℝ × Σ v : BareMap (range i), u.carrier → v.carrier) :=
    {q | q.1 ∈ O ∧ (∀ x ∈ K, IsWithin σ (J t₀) r x (J q.1 x) (J t₀ x)) ∧
      (∀ p, q.2.1.toFun p ∈ K) ∧ q.2.1.IsHolomorphic fun _ => J q.1}
  have h1 : ∀ᶠ q in u.exactApproach Q, ∀ p, q.1.toFun p ∈ K := by
    refine mem_of_superset (mem_iInf_of_mem univ (mem_iInf_of_mem ⟨isOpen_univ, subset_univ _⟩
      (mem_iInf_of_mem {q | q.2 ∈ interior K} (mem_iInf_of_mem
        ⟨isOpen_interior.preimage continuous_snd, fun p => hKu (mem_range_self p)⟩
          (mem_principal_self _))))) fun q hq p => ?_
    obtain ⟨_, -, hp⟩ := hq.2.2 p (by simp)
    exact interior_subset hp
  by_contra h
  have hG : ∃ᶠ q in 𝓝 t₀ ×ˢ u.exactApproach Q, q ∈ G := by
    refine ((not_eventually.1 h).and_eventually ((tendsto_fst.eventually ((eventually_mem_set.2
      hO).and (hJ.eventually_isWithin hσ hKc hr))).and (tendsto_snd.eventually h1))).mono ?_
    exact fun q hq => ⟨hq.2.1.1, hq.2.1.2, hq.2.2, not_not.1 hq.1⟩
  let l : Filter G := comap Subtype.val (𝓝 t₀ ×ˢ u.exactApproach Q)
  have : l.NeBot := comap_neBot_iff_frequently.2 (by simpa using hG)
  refine hu (hlim (α := G) l (fun q => q.1.2.1) (fun q _ => J q.1.1)
    (fun q _ x => (hJO _ q.2.1).comp_self x) (fun q p => q.2.2.1 _ (q.2.2.2.1 p))
    (fun q => q.2.2.2.2) u Q (fun q => q.1.2.2) (tendsto_snd.comp tendsto_comap) mem_range_self
    (fun _ => J t₀) (fun _ x => hJ.isAlmostComplexStructure.comp_self x)
    (hJ.isAlmostComplexStructure.contMDiff.comp contMDiff_snd) fun O _ _ δ hδ => ?_)
  filter_upwards [(tendsto_fst.comp tendsto_comap).eventually
    (hJ.eventually_isWithin hσ hKc hδ)] with q hq p _
  exact hq _ (q.2.2.2.1 _)

/-- **Signs are locally constant**: the holomorphic curves near an embedded regular one, for almost
complex structures near its own, have its sign. -/
theorem eventually_hasSign [ConnectedSpace M] {o : Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o}
    {𝔰 : SpinStructureB o p₀} (hc : IsClosed (range i))
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm (J t₀) i Ω)
    (hu : u.IsHolomorphic fun _ => J t₀) (hinj : Function.Injective u.toFun)
    (huL : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range i) {ε : ℤˣ}
    (hε : HasSign (J t₀) u.toFun i 𝔰 ε) (P : Finset u.carrier) :
    ∀ᶠ q in 𝓝 t₀ ×ˢ u.approach P, q.2.1.IsHolomorphic (fun _ => J q.1) → σ.IsTamed (J q.1) →
      HasSign (J q.1) q.2.1.toFun i 𝔰 ε := by
  obtain ⟨-, -, -, hh, I, -, -, hI, -⟩ := (hasSign_iff_hasSignFor _ _ _ _ _).1 hε
  obtain ⟨_, _, -, -, -, -, -, h⟩ := exists_cleanFamily (isSpinTest_spinStructure 𝔰) hi hc hJ hσ
    ⟨hu.1, hinj, injective_curveDeriv hu.1 hh hI, huL⟩ (hΩ.isRealVolume hu.1)
      ((hasSign_iff_hasSignFor _ _ _ _ _).1 hε).2.2.2
  refine eventually_approach (R := fun t v => v.IsHolomorphic (fun _ => J t) → σ.IsTamed (J t) →
    HasSign (J t) v.toFun i 𝔰 ε) (fun Q => (h Q).mono fun q hq hq' hσ => ?_) P
  exact (hasSign_iff_hasSignFor _ _ _ _ _).2 ⟨hσ.1, ⟨σ, hσ, hi⟩, inferInstance, (hq hq').2.1⟩

end Sign

/-- **The sign** of a curve depends on the almost complex structure near the curve only. -/
theorem _root_.SkeinCount.HasSign.congr {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o}
    {𝔰 : SpinStructureB o p₀} {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {u : S → X}
    {J J₁ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ε : ℤˣ}
    (h : HasSign J u i 𝔰 ε) {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : σ.IsTamed J₁)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hJ : ∀ᶠ x in 𝓝ˢ (range u), J₁ x = J x) :
    HasSign J₁ u i 𝔰 ε := by
  have h1 := (hasSign_iff_hasSignFor _ _ _ _ _).1 h
  exact (hasSign_iff_hasSignFor _ _ _ _ _).2 ⟨hσ.1, ⟨σ, hσ, hi⟩, h1.2.2.1, HasSignFor.congr h1.2.2.2 hJ⟩

/-- What holds on the components of the target that a map meets holds near the map. -/
theorem eventually_nhdsSet_range {S X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {u : S → X} {R : X → Prop} (h : ∀ p, ∀ x ∈ connectedComponent (u p), R x) :
    ∀ᶠ x in 𝓝ˢ (range u), R x :=
  eventually_nhdsSet_iff_forall.2 <| forall_mem_range.2 fun p =>
    Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) (h p)

variable {J : EndoField E X} {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  {Λ : ℝ → Perturbation σ J (range i)} {N : ℕ} {J' : Fin N → ℝ → EndoField E X}
  {u : BareMap (range i)} {O : Set (BareMap (range i))}

/-- **Weights are locally constant**: if near the embedded solution `u` the branches are `N` almost
complex structures that move with the time, then the maps near `u` that solve the same branches as
`u` have the same weight. -/
theorem eventually_hasWeight [Nonempty u.carrier] (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : IsRealVolumeForm J i Ω) (hJ' : ∀ k, IsSmoothFamily (J' k) t₀) (hO : IsOpenSet σ J O)
    (huO : u ∈ O) (h : ∀ᶠ t in 𝓝 t₀, ∀ v ∈ O, ∃ π : Fin N ≃ Fin (Λ t).number,
      ∀ k p, (Λ t).branch v (π k) p = J' k t)
    (hu : Function.Injective u.toFun) (huL : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range i)
    {w : ℚ} (hw : SkeinCount.HasWeight 𝔰 (Λ t₀) u w) (P : Finset u.carrier) :
    ∀ᶠ q in 𝓝 t₀ ×ˢ u.approach P, q.2.1 ∈ O → (∀ k, u.IsHolomorphic (fun _ => J' k t₀) →
      q.2.1.IsHolomorphic fun _ => J' k q.1) → SkeinCount.HasWeight 𝔰 (Λ q.1) q.2.1 w := by
  obtain ⟨p⟩ := ‹Nonempty u.carrier›
  have := ChartedSpace.locallyConnectedSpace E X
  obtain ⟨π₀, hπ₀⟩ := h.self_of_nhds u huO
  obtain ⟨⟨k₀, hk₀⟩, J₀, ε, hε, -, rfl⟩ := hw
  have hb (k) : (Λ t₀).branch u (π₀ k) = fun _ => J' k t₀ := funext (hπ₀ k)
  have hσ (k) : σ.IsTamed (J' k t₀) := hπ₀ k p ▸ (Λ t₀).isTamed_branch u (π₀ k) p
  have key (k) : ∀ᶠ q in 𝓝 t₀ ×ˢ u.approach P, q.2.1.IsHolomorphic (fun _ => J' k q.1) →
      u.IsHolomorphic (fun _ => J' k t₀) ∧
        (σ.IsTamed (J' k q.1) → HasSign (J' k q.1) q.2.1.toFun i 𝔰 (ε (π₀ k))) := by
    by_cases hk : u.IsHolomorphic fun _ => J' k t₀
    · obtain ⟨K, -, hK, hJK⟩ := (Λ t₀).exists_support
      obtain ⟨Ω', hΩ'⟩ := hΩ.exists_of_isTamed (Λ t₀).isTamed.1 (hσ k).1 (Λ t₀).isTamed (hσ k)
        fun m => by
          rw [← hπ₀ k p]
          exact hJK _ _ _ _ fun hm => hK.le_bot ⟨hm, mem_range_self m⟩
      obtain ⟨h1, hs⟩ := hε (π₀ k) (by rwa [hb])
      have hs' : HasSign (J' k t₀) u.toFun i 𝔰 (ε (π₀ k)) := hs.congr (hσ k) hi
        (eventually_nhdsSet_range fun p x hx => by rw [← h1 p x hx, hπ₀])
      exact (eventually_hasSign hi (hJ' k) (hσ k) hc hΩ' hk hu huL hs' P).mono
        fun q hq hq' => ⟨hk, hq hq'⟩
    · exact (eventually_not_isHolomorphic hi (hJ' k) (hσ k) hk P).mono fun q hq hq' =>
        absurd hq' hq
  filter_upwards [h.prod_inl _, eventually_all.2 key] with q hqO hq hv hq'
  obtain ⟨π, hπ⟩ := hqO _ hv
  have hbq (k) : (Λ q.1).branch q.2.1 (π k) = fun _ => J' k q.1 := funext (hπ k)
  have hiff (k) : q.2.1.IsHolomorphic ((Λ q.1).branch q.2.1 (π k)) ↔
      u.IsHolomorphic ((Λ t₀).branch u (π₀ k)) := by
    rw [hbq, hb]
    exact ⟨fun hk => (hq k hk).1, hq' k⟩
  refine ⟨⟨π (π₀.symm k₀), (hiff _).2 (by simpa using hk₀)⟩, fun k => J' (π.symm k) q.1,
    fun k => ε (π₀ (π.symm k)), π.surjective.forall.2 fun k hk => ⟨fun p x _ => ?_, ?_⟩,
    ⟨O, hO, hv, fun v hv => ?_⟩, ?_⟩
  · simp [hπ]
  · simpa using (hq k (by rwa [hbq] at hk)).2 (hπ k (q.2.2 p) ▸ (Λ q.1).isTamed_branch _ _ _)
  · obtain ⟨ρ, hρ⟩ := hqO v hv
    exact ⟨π.symm.trans ρ, fun k _ p x _ => congrFun (hρ (π.symm k) p) x⟩
  · have hN : (Λ t₀).number = (Λ q.1).number := by
      simpa using Fintype.card_congr (π₀.symm.trans π)
    have h1 := finsum_comp_equiv π
      (f := fun k => ∑ᶠ _ : q.2.1.IsHolomorphic ((Λ q.1).branch q.2.1 k), (ε (π₀ (π.symm k)) : ℤ))
    have h2 := finsum_comp_equiv π₀
      (f := fun k => ∑ᶠ _ : u.IsHolomorphic ((Λ t₀).branch u k), (ε k : ℤ))
    simp only [hiff, π.symm_apply_apply] at h1
    exact congrArg₂ (fun (m : ℤ) (n : ℕ) => (m / n : ℚ)) (h2.symm.trans h1) hN

end Supplements
