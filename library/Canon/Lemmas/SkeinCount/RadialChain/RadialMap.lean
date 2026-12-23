/-
Maps of four-manifolds that start at a Lagrangian along rays and do not come back.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteEmbedding
import Canon.Lemmas.FiniteGauge.CylinderPhase
import Canon.Lemmas.Manifold.CollarHomotopyExtension
import Canon.Lemmas.Manifold.ProperCollar
import Canon.Lemmas.Manifold.RelativeSmoothing
import Canon.Lemmas.SkeinCount.SingularBrane.Sheet

/-!
# Radial maps

Let `L` be a closed Lagrangian with a one-form `α` without zeros, and let a neighbourhood of `L` be
identified with one of the zero section of `T*L`.  A four-manifold in the complement of `L`, whose
boundary consists of the endpoints of short rays through `±α`, is led back along these rays.  It is
then a four-manifold with boundary two copies of `L` that starts there along the rays and meets `L`
nowhere else.

## Main results

* `SkeinsOnBranes.CotangentTube.exists_radialMap`: the map, and what it does with chains.
-/

open AlgebraicTopology Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace AlgebraicTopology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The prism over the image of a chain is the prism along the composed homotopy. -/
theorem locallyFinitePrism_push (k : ℕ) {f : C(X, Y)} (hf : IsProperMap f)
    {H : C(unitInterval × Y, Z)} (hH : IsProperMap H) {H' : C(unitInterval × X, Z)}
    (hH' : IsProperMap H') (h : ∀ t x, H (t, f x) = H' (t, x)) (c : locallyFiniteChains X k) :
    locallyFinitePrism k hH (locallyFinitePush k hf c) = locallyFinitePrism k hH' c := by
  rw [locallyFinitePrism, locallyFinitePush, locallyFinitePrism, ← extendChainMap_comp]
  refine extendChainMap_congr _ _ (LinearMap.ext fun z => ?_) c
  rw [LinearMap.comp_apply, prismOperator_singularChainPush]
  exact congrArg (fun G => prismOperator G k z) (ContinuousMap.ext fun p => h p.1 p.2)

end AlgebraicTopology

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **Radial maps**: a proper map `F` of `W` off the Lagrangian that sends the boundary to the
endpoints of short rays is led back along them to a smooth map `G`, which starts along the rays and
meets the Lagrangian in the boundary only.  The images of a chain of `W` under `F` and `G` differ by
the prism of the rays over its boundary, up to a boundary and a chain in the Lagrangian. -/
theorem CotangentTube.exists_radialMap {i : C(M, X)} (hi : IsClosedEmbedding i)
    (h : σ.IsLagrangianEmbedding (𝓡 3) i) (T : CotangentTube σ (𝓡 3) i)
    {α : ∀ m : M, TangentSpace (𝓡 3) m →L[ℝ] ℝ}
    (hα : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      fun m => (⟨m, α m⟩ : CotangentBundle (𝓡 3) M)) (hα0 : ∀ m, α m ≠ 0)
    {δ : M → ℝ} {H : C(unitInterval × (M ⊕ M), X)} (hδ : Continuous δ) (hδ0 : ∀ m, 0 < δ m)
    (hδT : ∀ m (t : ℝ), |t| ≤ δ m →
      (⟨m, t • α m⟩ : CotangentBundle (𝓡 3) M) ∈ T.domain) (hH : IsProperMap H)
    (hHT : ∀ t b, H (t, b) = T.toFun ⟨Sum.elim id id b,
      (sheetSign b * min (1 - t : ℝ) (δ (Sum.elim id id b))) • α (Sum.elim id id b)⟩)
    {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {j : C(M ⊕ M, W)}
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hjp : IsProperMap j) (hje : IsEmbedding j)
    (hjd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j x)) (hjb : range j = (𝓡∂ 4).boundary W)
    {F : C(W, X)} (hF : IsProperMap F) (hFj : ∀ b, F (j b) = H (0, b)) (hFi : ∀ w, F w ∉ range i) :
    ∃ (G : C(W, X)) (hG : IsProperMap G), ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ G ∧
      (∀ b, G (j b) = i (Sum.elim id id b)) ∧ StartsAlongCovectors σ i α G j ∧
      (∀ w, G w ∈ range i → w ∈ range j) ∧
      ∀ (w : locallyFiniteChains W 4) (y : locallyFiniteChains (M ⊕ M) 3),
        locallyFiniteBoundary 3 w = locallyFinitePush 3 hjp y →
        ∃ (b : locallyFiniteChains X 5) (e : locallyFiniteChains M 4),
          locallyFinitePush 4 hG w = locallyFinitePush 4 hF w + locallyFinitePrism 3 hH y +
            locallyFiniteBoundary 4 b + locallyFinitePush 4 hi.isProperMap e := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 4)
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have : SecondCountableTopology M := hi.isEmbedding.secondCountableTopology
  obtain ⟨c, hc, hinj, hcj, hcl⟩ := exists_collar_of_sigmaCompact (m := 3) (I := 𝓡 3) (by simp)
    hj hje hjd hjb
  have hco : IsOpenEmbedding c := hc.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  obtain ⟨K, hK, hK0, hKj, hKc, hKF⟩ := exists_homotopy_of_collar hco hcl hF hH fun x => by
    rw [hcj, hFj]
  let F₁ : C(W, X) := homotopySlice K 1
  have hF₁ : IsProperMap F₁ := isProperMap_homotopySlice hK 1
  -- near the boundary
  have hc1 (s : EuclideanHalfSpace 1) (b : M ⊕ M) (hs : halfLineCoord s ≤ 1) : F₁ (c (s, b)) =
      T.toFun ⟨Sum.elim id id b, (sheetSign b * min (halfLineCoord s) (δ (Sum.elim id id b))) •
        α (Sum.elim id id b)⟩ := by
    have h1 := hKc ⟨halfLineCoord s, halfLineCoord_nonneg s, hs⟩ b
    rw [halfLineMk_coord] at h1
    refine h1.trans ((hHT _ _).trans ?_)
    simp
  have hF₁i (w : W) (hw : F₁ w ∈ range i) : w ∈ range j := by
    by_cases h1 : w ∈ c '' {p | halfLineCoord p.1 ≤ 1}
    · obtain ⟨⟨s, b⟩, hs, rfl⟩ := h1
      obtain ⟨m, hm⟩ := hw
      rw [hc1 s b hs, ← T.apply_zero m] at hm
      have h0 : 0 ≤ min (halfLineCoord s) (δ (Sum.elim id id b)) :=
        le_min (halfLineCoord_nonneg s) (hδ0 _).le
      obtain ⟨rfl, h2⟩ := Bundle.TotalSpace.mk.inj (T.injOn (T.zero_mem_domain m) (hδT _ _ (by
        rw [abs_mul, abs_of_nonneg h0,
          show |sheetSign b| = 1 by rcases b with b | b <;> simp [sheetSign], one_mul]
        exact min_le_right _ _)) hm)
      have h3 := (smul_eq_zero.1 (eq_of_heq h2).symm).resolve_right (hα0 _)
      have h4 : min (halfLineCoord s) (δ (Sum.elim id id b)) = 0 :=
        (mul_eq_zero.1 h3).resolve_left (by rcases b with b | b <;> simp [sheetSign])
      have h5 : halfLineCoord s = 0 :=
        (min_eq_iff.1 h4).elim And.left fun h => absurd h.1 (hδ0 _).ne'
      exact ⟨b, by rw [← hcj, ← h5, halfLineMk_coord]⟩
    · obtain ⟨w', hw'⟩ := hKF w h1
      exact absurd (hw' ▸ hw) (hFi w')
  obtain ⟨f, V, hV, hjV, hf, hfs, hfF⟩ : ∃ (f : W → X) (V : Set W), IsOpen V ∧ range j ⊆ V ∧
      ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, E) ∞ f V ∧ StartsAlongCovectors σ i α f j ∧ EqOn F₁ f V := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨F, ∅, isOpen_empty, by rintro _ ⟨b, rfl⟩; exact isEmptyElim b, fun w hw => hw.elim,
        isEmptyElim, fun w hw => hw.elim⟩
    obtain ⟨f, V, hV, hjV, hfc, hf, hfs, -⟩ := exists_sheet h T hα (fun m m' hm => by
      obtain ⟨rfl, h1⟩ := Bundle.TotalSpace.mk.inj hm
      exact absurd (eq_of_heq h1) (hα0 m)) hc hinj
    refine ⟨f, V ∩ c '' {p | halfLineCoord p.1 < min 1 (δ (Sum.elim id id p.2))},
      hV.inter (hco.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
        (continuous_const.min (hδ.comp
          ((continuous_id.sumElim continuous_id).comp continuous_snd))))), ?_,
      hf.mono inter_subset_left, (funext hcj : (fun b => c (halfLineMk 0, b)) = j) ▸ hfs, ?_⟩
    · rintro _ ⟨b, rfl⟩
      exact ⟨hcj b ▸ hjV b, _, by simp [hδ0], hcj b⟩
    · rintro _ ⟨-, ⟨s, b⟩, hs, rfl⟩
      have hs' : halfLineCoord s < min 1 (δ (Sum.elim id id b)) := hs
      rw [hc1 s b (hs'.le.trans (min_le_left _ _)), hfc,
        min_eq_left (hs'.le.trans (min_le_right _ _))]
  have hjc : IsClosed (range j) := hjp.isClosedMap.isClosed_range
  obtain ⟨u, hu, hju, huV⟩ := normal_exists_closure_subset hjc hV hjV
  obtain ⟨G₁, hG₁, h0₁, hO₁, hC₁, hs₁, hd₁, -⟩ := exists_properHomotopy_transverse hF₁
    (isClosed_closure (s := u)) (hjb ▸ hju.trans subset_closure)
    (Filter.mem_of_superset (hV.mem_nhdsSet.2 huV) fun w hw =>
      (hf.contMDiffAt (hV.mem_nhds hw)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hV.mem_nhds hw) hfF))
    (O := {p | p.1 ∈ u ∨ p.2 ∉ range i})
    ((hu.preimage continuous_fst).union
      (hi.isClosed_range.isOpen_compl.preimage continuous_snd))
    (fun w => or_iff_not_imp_right.2 fun hw => hju (hF₁i w (not_not.1 hw))) h.1.contMDiff
  have hG (w) (hw : w ∈ closure u) : homotopySlice G₁ 1 w = F₁ w := hC₁ 1 w hw
  have hF₁j (b) : F₁ (j b) = i (Sum.elim id id b) := by
    rw [← hcj]
    refine (hc1 _ b (by simp)).trans ?_
    simp [T.apply_zero, (hδ0 _).le]
  refine ⟨homotopySlice G₁ 1, isProperMap_homotopySlice hG₁ 1, hs₁, fun b =>
    (hG _ (subset_closure (hju (mem_range_self b)))).trans (hF₁j b), fun b ν hν => ?_,
    fun w hw => ?_, fun w y hwy => ?_⟩
  · obtain ⟨r, hr, h1⟩ := hfs b ν hν
    refine ⟨r, hr, fun w => Eq.trans ?_ (h1 w)⟩
    have h2 : @Eq (EuclideanSpace ℝ (Fin 4) →L[ℝ] E)
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (homotopySlice G₁ 1) (j b)) (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (j b)) :=
      (hd₁ _ (subset_closure (hju (mem_range_self b)))).trans
        (Filter.EventuallyEq.mfderiv_eq (Filter.mem_of_superset
          (hV.mem_nhds (hjV (mem_range_self b))) hfF))
    exact congrArg (fun D : EuclideanSpace ℝ (Fin 4) →L[ℝ] E => σ.toFun (i (Sum.elim id id b))
      ![mfderiv (𝓡 3) 𝓘(ℝ, E) i (Sum.elim id id b) w, -D ν]) h2
  · have h1 : w ∈ u := (hO₁ (1, w)).resolve_right (not_not.2 hw)
    exact hF₁i w (hG w (subset_closure h1) ▸ hw)
  · obtain ⟨e, he⟩ := exists_locallyFinitePush_eq hi (locallyFinitePrism_mem hG₁ (S := range j)
      (S' := range i) (fun t x hx => by
        obtain ⟨b, rfl⟩ := hx
        exact ⟨_, ((hC₁ t _ (subset_closure (hju (mem_range_self b)))).trans (hF₁j b)).symm⟩)
      (locallyFinitePush_mem hjp (S := univ) (fun x _ => mem_range_self x) (c := y)
        fun s _ t => mem_univ _))
    obtain rfl : homotopySlice K 0 = F := ContinuousMap.ext hK0
    have h2 : homotopySlice G₁ 0 = homotopySlice K 1 := ContinuousMap.ext h0₁
    have h3 := locallyFiniteBoundary_prism 3 hK w
    have h4 := locallyFiniteBoundary_prism 3 hG₁ w
    rw [hwy, locallyFinitePrism_push 3 hjp hK hH fun t x => (hcj x) ▸ hKj t x] at h3
    rw [hwy, ← he] at h4
    refine ⟨locallyFinitePrism 4 hK w + locallyFinitePrism 4 hG₁ w, e, ?_⟩
    simp only [h2] at h4
    refine (sub_eq_iff_eq_add.1 h4.symm).trans
      ((congrArg (_ + ·) (sub_eq_iff_eq_add.1 h3.symm)).trans ?_)
    rw [map_add]
    abel

end SkeinsOnBranes
