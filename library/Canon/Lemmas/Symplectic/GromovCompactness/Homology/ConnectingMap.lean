/-
Nearby maps into a pair of neighbourhood retracts are homotopic as maps of pairs.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Analysis.Complex.Tietze

/-!
# Paths between nearby points of a pair

If a space `M` and a closed subset `L` are neighbourhood retracts in a Euclidean space, nearby
points of `M` are joined by paths which depend continuously on the two ends, are constant for
equal ends and stay in `L` when both ends lie in `L`.  So two maps of pairs that are uniformly
close are homotopic through maps of pairs.

## Main results

* `GromovCompactness.exists_connectingMap`: the paths between nearby points.
* `GromovCompactness.exists_connectingMap_range`: the same for a compact manifold and the image
  of a compact manifold in it.
-/

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section


namespace GromovCompactness

/-- In a neighbourhood retract `M` of a finite-dimensional space, with a closed subset `L` that is
itself a neighbourhood retract, nearby points are joined by paths that depend continuously on
them, are constant for equal ends and stay in `L` between points of `L`. -/
theorem exists_connectingMap {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : Set M} (hL : IsClosed L) {e : M → E}
    (he : Continuous e) (heL : IsClosed (e '' L)) {U : Set E} (hU : IsOpen U)
    (heU : ∀ x, e x ∈ U) {r : E → M} (hr : ContinuousOn r U) (hre : ∀ x, r (e x) = x)
    {W : Set E} (hW : IsOpen W) (hLW : e '' L ⊆ W) {s : E → M} (hs : ContinuousOn s W)
    (hsW : MapsTo s W L) (hse : ∀ x ∈ L, s (e x) = x) :
    ∃ V : Set (M × M), IsOpen V ∧ (∀ x, (x, x) ∈ V) ∧ ∃ Γ : M × M → I → M,
      ContinuousOn (fun p : (M × M) × I => Γ p.1 p.2) (V ×ˢ univ) ∧
        (∀ p, Γ p 0 = p.1) ∧ (∀ p, Γ p 1 = p.2) ∧ (∀ x t, Γ (x, x) t = x) ∧
          ∀ p ∈ V, p.1 ∈ L → p.2 ∈ L → ∀ t, Γ p t ∈ L := by
  obtain ⟨K, hK, hLK, hKW⟩ := normal_exists_closure_subset heL hW hLW
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' (Y := E) (X := E)
    isClosed_closure.isClosedEmbedding_subtypeVal
    ⟨fun y : closure K => e (s y) - (y : E),
      ((he.comp_continuousOn (hs.mono hKW)).domRestrict).sub continuous_subtype_val⟩
  replace hF : ∀ y ∈ closure K, F y = e (s y) - y := fun y hy => congrFun hF ⟨y, hy⟩
  have hFe : ∀ x ∈ L, F (e x) = 0 := fun x hx => by
    rw [hF _ (subset_closure (hLK (mem_image_of_mem e hx))), hse x hx, sub_self]
  let seg : (M × M) × I → E := fun q =>
    (1 - (q.2 : ℝ)) • e q.1.1 + (q.2 : ℝ) • e q.1.2
  let h : (M × M) × I → E := fun q =>
    seg q + F (seg q) - (1 - (q.2 : ℝ)) • F (e q.1.1) - (q.2 : ℝ) • F (e q.1.2)
  have hseg : Continuous seg := by fun_prop
  have hh : Continuous h := by fun_prop
  have hopen : ∀ {S : Set ((M × M) × I)}, IsOpen S → IsOpen {p : M × M | ∀ t, (p, t) ∈ S} := by
    intro S hS
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨u, v, hu, -, hpu, hIv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := p))
      (isCompact_univ (X := I)) hS fun q hq => by
        obtain ⟨rfl, -⟩ : q.1 = p ∧ q.2 ∈ univ := hq
        exact hp q.2
    exact mem_of_superset (hu.mem_nhds (hpu rfl)) fun q hq t => huv ⟨hq, hIv (mem_univ t)⟩
  refine ⟨{p | ∀ t, (p, t) ∈ h ⁻¹' U} ∩
      ({p | ∀ t, (p, t) ∈ seg ⁻¹' K} ∪ (L ×ˢ L)ᶜ),
    (hopen (hU.preimage hh)).inter ((hopen (hK.preimage hseg)).union (hL.prod hL).isOpen_compl),
    fun x => ⟨fun t => ?_, ?_⟩, fun p t => r (h (p, t)), ?_, fun p => ?_, fun p => ?_,
    fun x t => ?_, fun p hp h1 h2 t => ?_⟩
  · have : h ((x, x), t) = e x := by simp [h, seg, ← add_smul, sub_sub]
    simpa [mem_preimage, this] using heU x
  · by_cases hx : x ∈ L
    · refine Or.inl fun t => ?_
      have : seg ((x, x), t) = e x := by simp [seg, ← add_smul]
      simpa [mem_preimage, this] using hLK (mem_image_of_mem e hx)
    · exact Or.inr fun hx' => hx hx'.1
  · exact hr.comp hh.continuousOn fun q hq => hq.1.1 q.2
  · simp [h, seg, hre]
  · simp [h, seg, hre]
  · have : h ((x, x), t) = e x := by simp [h, seg, ← add_smul, sub_sub]
    simp only [this, hre]
  · have hK' : seg (p, t) ∈ K := (hp.2.resolve_right (not_not.2 ⟨h1, h2⟩)) t
    have hW' : seg (p, t) ∈ W := hKW (subset_closure hK')
    have : h (p, t) = e (s (seg (p, t))) := by
      simp [h, hFe _ h1, hFe _ h2, hF _ (subset_closure hK')]
    simp only [this, hre]
    exact hsW hW'

/-- A compact manifold modelled on a finite-dimensional space is a neighbourhood retract in a
Euclidean space. -/
theorem exists_retraction_finiteDimensional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [Nonempty M] :
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N)) (U : Set (EuclideanSpace ℝ (Fin N)))
      (r : EuclideanSpace ℝ (Fin N) → M), Continuous e ∧ IsOpen U ∧ (∀ x, e x ∈ U) ∧
        ContinuousOn r U ∧ ∀ x, r (e x) = x := by
  let l : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let i₁ : ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) E :=
    l.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  letI i₂ : ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) E M
  have : IsManifold (𝓡 (Module.finrank ℝ E)) ∞ M := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    intro e₁ e₂ he₁ he₂
    rw [show (@atlas _ _ M _ i₂) = image2 OpenPartialHomeomorph.trans (atlas E M)
      (@atlas _ _ E _ i₁) from rfl] at he₁ he₂
    obtain ⟨c₁, hc₁, d₁, hd₁, rfl⟩ := he₁
    obtain ⟨c₂, hc₂, d₂, hd₂, rfl⟩ := he₂
    obtain rfl : d₁ = l.toHomeomorph.toOpenPartialHomeomorph := hd₁
    obtain rfl : d₂ = l.toHomeomorph.toOpenPartialHomeomorph := hd₂
    have h : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
      have := ((contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible hc₁ hc₂).1
      simpa [contDiffPregroupoid] using this
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ]
    refine (l.contDiff.comp_contDiffOn (h.comp l.symm.contDiff.contDiffOn fun x hx => ?_)).congr
      fun x _ => rfl
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_source,
      mem_univ, true_and, and_true] at hx ⊢
    exact hx
  obtain ⟨N, e, U, r, he, hU, hr, heU, hre⟩ :=
    Manifold.exists_smooth_retraction (n := Module.finrank ℝ E) (M := M)
  exact ⟨N, e, U, r, he.continuous, hU, heU, hr.continuousOn, hre⟩

/-- In a compact manifold `M`, nearby points are joined by paths that depend continuously on
them, are constant for equal ends and stay in the image `L` of an injective continuous map of a
compact manifold between points of `L`. -/
theorem exists_connectingMap_range {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M Λ : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] [TopologicalSpace Λ] [ChartedSpace F Λ]
    [IsManifold 𝓘(ℝ, F) ∞ Λ] [CompactSpace Λ] [T2Space Λ] [Nonempty Λ] {j : Λ → M}
    (hj : Continuous j) (hji : Function.Injective j) :
    ∃ V : Set (M × M), IsOpen V ∧ (∀ x, (x, x) ∈ V) ∧ ∃ Γ : M × M → I → M,
      ContinuousOn (fun p : (M × M) × I => Γ p.1 p.2) (V ×ˢ univ) ∧
        (∀ p, Γ p 0 = p.1) ∧ (∀ p, Γ p 1 = p.2) ∧ (∀ x t, Γ (x, x) t = x) ∧
          ∀ p ∈ V, p.1 ∈ range j → p.2 ∈ range j → ∀ t, Γ p t ∈ range j := by
  have : Nonempty M := ⟨j (Classical.arbitrary Λ)⟩
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ :=
    exists_retraction_finiteDimensional (E := E) (M := M)
  obtain ⟨N', e', U', r', he', hU', heU', hr', hre'⟩ :=
    exists_retraction_finiteDimensional (E := F) (M := Λ)
  have hinj : Function.Injective (e ∘ j) := fun a b hab =>
    hji (by simpa [hre] using congrArg r hab)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' (Y := EuclideanSpace ℝ (Fin N'))
    ((he.comp hj).isClosedEmbedding hinj) ⟨e', he'⟩
  replace hG : ∀ a, G (e (j a)) = e' a := fun a => congrFun hG a
  refine exists_connectingMap (isCompact_range hj).isClosed he
    ((isCompact_range hj).image he).isClosed hU heU hr hre
    (hU'.preimage G.continuous) (s := fun y => j (r' (G y))) ?_ ?_ ?_ ?_
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    simpa [hG] using heU' a
  · exact hj.comp_continuousOn (hr'.comp G.continuous.continuousOn fun _ h => h)
  · exact fun y _ => mem_range_self _
  · rintro _ ⟨a, rfl⟩
    simp [hG, hre']

end GromovCompactness
