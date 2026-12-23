/-
A diffeomorphism that carries one function to another one near a set where both vanish to second
order.
-/
import Canon.Lemmas.WebFoams.Facet.Quadratic
import Canon.Lemmas.WebFoams.Facet.TimeField

/-!
# Functions that vanish to second order along a facet

Two functions that vanish to second order, and no more, along a set of codimension two are carried
to each other near a compact piece of it by a diffeomorphism of the manifold.  This fixes the set, a
hypersurface through it on which the functions agree, and a closed set near which they agree.

## Main definition

* `WebFoams.IsPairAt`: two functions in coordinates of the set and of the hypersurface.

## Main result

* `WebFoams.exists_diffeomorph_comp_eventuallyEq`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {S Z C K N : Set M} {Q Q' : M → ℝ}

/-- Coordinates at `p` in which the set `S` lies where the first two vanish, the set `Z` lies where
the second one vanishes, and `Q` and `Q'` are positive quadratic forms in the first two, equal
on `Z`. -/
def IsPairAt (n : ℕ) (I : ModelWithCorners ℝ E H) (S Z : Set M) (Q Q' : M → ℝ) (p : M) : Prop :=
  ∃ ψ : Coord (n + 2) → M, IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) I ∞ ψ 0 ∧ ψ 0 = p ∧
    (∀ᶠ v in 𝓝 0, ψ v ∈ S → v 0 = 0 ∧ v 1 = 0) ∧
    (∀ᶠ v in 𝓝 0, ψ v ∈ Z → v 1 = 0 ∧ Q (ψ v) = Q' (ψ v)) ∧ IsQuadraticAt (Q ∘ ψ) ∧
      IsQuadraticAt (Q' ∘ ψ)

/-- A field near the point `p` that carries the means of the functions to each other. -/
theorem IsPairAt.exists_timeField {p : M} (h : IsPairAt n I S Z Q Q' p) {t₀ : ℝ}
    (ht : t₀ ∈ Icc (0 : ℝ) 1) (hC : p ∈ C → Q =ᶠ[𝓝 p] Q') (hCc : IsClosed C) :
    ∃ W : (z : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) z, ∀ᶠ z in 𝓝 (t₀, p),
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
        (fun z => (⟨z, W z⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) z ∧
      (W z : ℝ × E).1 = 1 ∧ (z.2 ∈ S ∪ Z ∪ C → (W z : ℝ × E).2 = 0) ∧
      MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
        (fun z : ℝ × M => (1 - z.1) * Q z.2 + z.1 * Q' z.2) z ∧
      mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
        (fun z : ℝ × M => (1 - z.1) * Q z.2 + z.1 * Q' z.2) z (W z) = 0 := by
  obtain ⟨ψ, hψ, rfl, hS, hZ, hQ, hQ'⟩ := h
  have hsnd : Tendsto (fun z : ℝ × Coord (n + 2) => z.2) (𝓝 (t₀, 0)) (𝓝 0) :=
    continuous_snd.tendsto' _ _ rfl
  obtain ⟨V, hV, hL, h0⟩ : ∃ V : ℝ × Coord (n + 2) → Coord (n + 2),
      (∀ᶠ z in 𝓝 (t₀, 0), ContDiffAt ℝ ∞ V z) ∧
      (∀ᶠ z in 𝓝 (t₀, 0), ∃ L : ℝ × Coord (n + 2) →L[ℝ] ℝ, HasFDerivAt
        (fun z : ℝ × Coord (n + 2) => (1 - z.1) * Q (ψ z.2) + z.1 * Q' (ψ z.2)) L z ∧
          L (1, V z) = 0) ∧
      ∀ᶠ z in 𝓝 (t₀, 0), ψ z.2 ∈ S ∪ Z ∪ C → V z = 0 := by
    obtain ⟨V, hV, hV', hV0⟩ := hQ.exists_field hQ' ht
    by_cases hp : ψ 0 ∈ C
    · refine ⟨0, .of_forall fun _ => contDiffAt_const, ?_, .of_forall fun _ _ => rfl⟩
      filter_upwards [hV', (hψ.contMDiffAt.continuousAt.tendsto.comp hsnd).eventually (hC hp)]
        with z ⟨L, hL, _⟩ hz
      refine ⟨L, hL, ?_⟩
      have := fderiv_mean hL.differentiableAt
      rw [hL.fderiv] at this
      exact this.trans (sub_eq_zero.2 hz.symm)
    · refine ⟨V, hV, hV', ?_⟩
      filter_upwards [hV0, hsnd.eventually hS, hsnd.eventually hZ,
        (hψ.contMDiffAt.continuousAt.tendsto.comp hsnd).eventually (hCc.isOpen_compl.mem_nhds hp)]
        with z h1 h2 h3 h4
      rintro ((h | h) | h)
      · exact h1 (h2 h).2 (.inl (h2 h).1)
      · exact h1 (h3 h).1 (.inr (h3 h).2)
      · exact absurd h h4
  obtain ⟨W, hW⟩ := exists_timeField_of_coordinates hψ hV
  have hχ : Tendsto (fun z : ℝ × M => (z.1, hψ.localInverse z.2)) (𝓝 (t₀, ψ 0)) (𝓝 (t₀, 0)) := by
    have h : Tendsto hψ.localInverse (𝓝 (ψ 0)) (𝓝 (hψ.localInverse (ψ 0))) :=
      hψ.localInverse_contMDiffAt.continuousAt
    rw [hψ.localInverse_left_inv hψ.localInverse_mem_target] at h
    exact continuousAt_fst.prodMk_nhds (h.comp continuousAt_snd)
  refine ⟨W, ?_⟩
  filter_upwards [hW, hχ.eventually hL, hχ.eventually h0, continuous_snd.continuousAt.eventually
    (hψ.localInverse_open_source.mem_nhds hψ.localInverse_mem_source)]
    with z ⟨h1, h2, h3, h4⟩ ⟨L, hL, hL0⟩ h5 h6
  obtain ⟨h7, h8⟩ := h4 (fun z : ℝ × M => (1 - z.1) * Q z.2 + z.1 * Q' z.2) L hL
  exact ⟨h1, h2, fun h => h3 (h5 (by rwa [hψ.localInverse_right_inv h6])), h7, h8.trans hL0⟩

/-- **A diffeomorphism carries one function to another** near a compact set `K` along which both
vanish to second order. -/
theorem exists_diffeomorph_comp_eventuallyEq [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (hC : IsClosed C) (hK : IsCompact K) (hKS : K ⊆ S) (hN : IsOpen N) (hKN : K ⊆ N)
    (h : ∀ p ∈ K, IsPairAt n I S Z Q Q' p) (hQC : ∀ p ∈ K ∩ C, Q =ᶠ[𝓝 p] Q') :
    ∃ φ : M ≃ₘ^∞⟮I, I⟯ M, (∀ x ∈ S ∪ Z ∪ C, φ x = x) ∧
      (∃ L ⊆ N, IsCompact L ∧ ∀ x ∉ L, φ x = x) ∧ ∀ p ∈ K, ∀ᶠ x in 𝓝 p, Q' (φ x) = Q x := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  set J := 𝓘(ℝ, ℝ).prod I
  let f : ℝ × M → ℝ := fun z => (1 - z.1) * Q z.2 + z.1 * Q' z.2
  obtain ⟨L, hL, hKL, hLN⟩ := exists_compact_between hK hN hKN
  -- where the fields exist
  set G : Set (ℝ × M) := {z | ∃ U : Set (ℝ × M), IsOpen U ∧ z ∈ U ∧
      ∃ W : (z : ℝ × M) → TangentSpace J z, ∀ z ∈ U,
        ContMDiffAt J J.tangent ∞ (fun z => (⟨z, W z⟩ : TangentBundle J (ℝ × M))) z ∧
        (W z : ℝ × E).1 = 1 ∧ (z.2 ∈ S ∪ Z ∪ C → (W z : ℝ × E).2 = 0) ∧
        MDifferentiableAt J 𝓘(ℝ, ℝ) f z ∧ mfderiv J 𝓘(ℝ, ℝ) f z (W z) = 0} ∩
    {z | z.2 ∈ interior L}
  have hG : IsOpen G := by
    refine IsOpen.inter (isOpen_iff_mem_nhds.2 ?_) (isOpen_interior.preimage continuous_snd)
    rintro z ⟨U, hU, hz, h⟩
    exact mem_of_superset (hU.mem_nhds hz) fun z hz => ⟨U, hU, hz, h⟩
  have hKG : Icc (0 : ℝ) 1 ×ˢ K ⊆ G := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    refine ⟨?_, hKL hp⟩
    obtain ⟨W, hW⟩ := (h p hp).exists_timeField ht (fun hc => hQC p ⟨hp, hc⟩) hC
    obtain ⟨U, hU, hUo, hz⟩ := eventually_nhds_iff.1 hW
    exact ⟨U, hUo, hz, W, hU⟩
  obtain ⟨B, hB, hKB, hBG⟩ := exists_compact_between (isCompact_Icc.prod hK) hG hKG
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local J
    (TangentSpace J) (n := (⊤ : ℕ∞))
    (fun z : ℝ × M => {v : TangentSpace J z | (v : ℝ × E).1 = 1 ∧
      (z ∈ B → mfderiv J 𝓘(ℝ, ℝ) f z v = 0) ∧
      (z.2 ∉ interior L ∨ z.2 ∈ S ∪ Z ∪ C → (v : ℝ × E).2 = 0)})
    (fun z v hv w hw a b _ _ hab => ⟨by
        show a * (v : ℝ × E).1 + b * (w : ℝ × E).1 = 1
        rw [hv.1, hw.1]; linarith, fun hz => by
        rw [map_add, map_smul, map_smul, hv.2.1 hz, hw.2.1 hz]
        show a * 0 + b * 0 = (0 : ℝ)
        ring, fun hz => by
        show a • (v : ℝ × E).2 + b • (w : ℝ × E).2 = 0
        rw [hv.2.2 hz, hw.2.2 hz, smul_zero, smul_zero, add_zero]⟩)
    (by
      intro z
      by_cases hz : z ∈ B
      · obtain ⟨⟨U, hU, hzU, W, hW⟩, hzL⟩ := hBG hz
        refine ⟨U ∩ {z | z.2 ∈ interior L}, inter_mem (hU.mem_nhds hzU)
          ((isOpen_interior.preimage continuous_snd).mem_nhds hzL), W,
          fun z hz => (hW z hz.1).1.contMDiffWithinAt, fun z hz => ⟨(hW z hz.1).2.1,
            fun _ => (hW z hz.1).2.2.2.2, fun h => (hW z hz.1).2.2.1 (h.resolve_left
              (not_not_intro hz.2))⟩⟩
      · exact ⟨Bᶜ, hB.isClosed.isOpen_compl.mem_nhds hz, fun _ => ((1 : ℝ), (0 : E)),
          Manifold.contMDiff_timeField.contMDiffOn, fun z hz => ⟨rfl, fun h => absurd h hz,
            fun _ => rfl⟩⟩)
  obtain ⟨ψ, hψ, hψW, hψ0⟩ := Manifold.exists_isotopy_of_timeField W.contMDiff (fun z => (hW z).1)
    hL fun z hz => (hW z).2.2 (.inl fun h => hz (interior_subset h))
  refine ⟨ψ 1, fun x hx => hψ0 x (fun t => (hW (t, x)).2.2 (.inr hx)) 1, ⟨L, hLN, hL,
    fun x hx => hψ0 x (fun t => (hW (t, x)).2.2 (.inl fun h => hx (interior_subset h))) 1⟩,
    fun p hp => ?_⟩
  have hfix (t : ℝ) : ψ t p = p := hψ0 p (fun t => (hW (t, p)).2.2 (.inr (.inl (.inl (hKS hp))))) t
  have hnear : ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1, (t, ψ t x) ∈ interior B := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : Continuous fun z : M × ℝ => (z.2, ψ z.2 z.1) :=
      continuous_snd.prodMk (hψ.1.continuous.comp (continuous_snd.prodMk continuous_fst))
    refine hc.continuousAt.eventually (isOpen_interior.mem_nhds ?_)
    exact hKB ⟨ht, (congrArg (· ∈ K) (hfix t)).mpr hp⟩
  filter_upwards [hnear] with x hx
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => f (t, ψ t x)) 0 t := by
    intro t ht
    have hB := interior_subset (hx t ht)
    obtain ⟨⟨U, -, hzU, W', hW'⟩, -⟩ := hBG hB
    have h1 := (hW' _ hzU).2.2.2.1.hasMFDerivAt.comp t (hψW x t)
    have h2 : HasFDerivAt (fun t => f (t, ψ t x)) (0 : ℝ →L[ℝ] ℝ) t := by
      refine h1.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      refine (congrArg (mfderiv J 𝓘(ℝ, ℝ) f (t, ψ t x)) (one_smul ℝ _)).trans ?_
      exact (hW (t, ψ t x)).2.1 hB
    simpa using h2.hasDerivAt
  have h1 := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have h2 : ψ 0 x = x := by rw [hψ.2.1]; rfl
  simpa [f, h2] using h1

end WebFoams
