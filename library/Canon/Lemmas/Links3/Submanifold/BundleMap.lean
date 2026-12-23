/-
Continuous families of isomorphisms from the tangent spaces of a submanifold onto a vector bundle.
-/
import Canon.Lemmas.Bordism.Higher.StrHomeomorph

/-!
# Fibrewise linear isomorphisms from the tangent bundle of a submanifold

Let `M` be a submanifold of a finite-dimensional real vector space, `E` a vector bundle over a
space `X`, `f` a map from `M` to `X`, and let a linear isomorphism from the tangent space of `M`
onto the fibre of `E` over `f x` be given at every point `x` of `M`.  If the resulting map from the
tangent bundle of `M` to the total space of `E` is continuous, then it is an isomorphism of vector
bundles onto the pullback of `E` along `f`: the inverse is continuous as well.
-/

open Bundle Filter Topology HigherBord

namespace Published3.Submanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {M : Set V}
  {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Let linear isomorphisms from the tangent spaces of a submanifold `M` onto the fibres of `E` form
a continuous map from the tangent bundle of `M` to the total space of `E`.  Then tangent vectors
whose base points and images converge do converge. -/
theorem tendsto_of_tendsto_total
    (hM : ∀ y ∈ M, ∃ (c : ℕ) (G : V → Fin c → ℝ), IsLocalEquation M y G) {f : M → X}
    {triv : ∀ x : M, tangentSpace M (x : V) ≃ₗ[ℝ] E (f x)}
    (hcont : Continuous fun p : {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)} =>
      TotalSpace.mk' F (f p.1.1) (triv p.1.1 ⟨p.1.2, p.2⟩))
    {𝒰 : Ultrafilter {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)}}
    {p₀ : {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)}}
    (hx : Tendsto (fun p : {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)} => p.1.1) 𝒰 (𝓝 p₀.1.1))
    (htot : Tendsto (fun p : {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)} =>
      TotalSpace.mk' F (f p.1.1) (triv p.1.1 ⟨p.1.2, p.2⟩)) 𝒰
      (𝓝 (TotalSpace.mk' F (f p₀.1.1) (triv p₀.1.1 ⟨p₀.1.2, p₀.2⟩)))) :
    Tendsto (fun p : {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)} => p.1.2) 𝒰 (𝓝 p₀.1.2) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  set tot : {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)} → TotalSpace F E := fun p =>
    TotalSpace.mk' F (f p.1.1) (triv p.1.1 ⟨p.1.2, p.2⟩) with htot_def
  -- the vectors scaled into the unit ball
  let t : {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)} → ℝ := fun p => (max 1 ‖p.1.2‖)⁻¹
  have ht0 : ∀ p, 0 < t p := fun p => inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))
  have ht1 : ∀ p, t p ≤ 1 := fun p => inv_le_one_of_one_le₀ (le_max_left _ _)
  have hmul : ∀ p, ‖t p • p.1.2‖ ≤ 1 := fun p => by
    rw [norm_smul, Real.norm_of_nonneg (ht0 p).le, inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _
  have hone : ∀ p, 1 ≤ ‖t p • p.1.2‖ + t p := fun p => by
    rw [norm_smul, Real.norm_of_nonneg (ht0 p).le]
    rcases le_total ‖p.1.2‖ 1 with h | h
    · have : t p = 1 := by simp [t, max_eq_left h]
      rw [this]
      linarith [norm_nonneg p.1.2]
    · have h0 : 0 < ‖p.1.2‖ := one_pos.trans_le h
      have : t p = ‖p.1.2‖⁻¹ := by simp [t, max_eq_right h]
      rw [this, inv_mul_cancel₀ h0.ne']
      linarith [inv_pos.2 h0]
  obtain ⟨⟨u, s⟩, -, hlim⟩ := ((isCompact_closedBall (0 : V) 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).ultrafilter_le_nhds (𝒰.map fun p => (t p • p.1.2, t p))
    (by
      rw [Ultrafilter.coe_map]
      exact le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun p =>
        ⟨mem_closedBall_zero_iff.2 (hmul p), (ht0 p).le, ht1 p⟩)))
  have hlim' : Tendsto (fun p => (t p • p.1.2, t p)) 𝒰 (𝓝 (u, s)) := hlim
  have hu : Tendsto (fun p => t p • p.1.2) 𝒰 (𝓝 u) := (continuous_fst.tendsto (u, s)).comp hlim'
  have hs : Tendsto t 𝒰 (𝓝 s) := (continuous_snd.tendsto (u, s)).comp hlim'
  have huM : u ∈ tangentSpace M (p₀.1.1 : V) :=
    mem_tangentSpace_of_tendsto hM p₀.1.1.2
      ((continuous_subtype_val.tendsto p₀.1.1).comp hx) (Eventually.of_forall fun p => p.1.1.2)
      (Eventually.of_forall fun p => Submodule.smul_mem _ _ p.2) hu
  -- the image of the limit is the limit of the images
  have hsc : Tendsto (fun p => tot ⟨(p.1.1, t p • p.1.2), Submodule.smul_mem _ _ p.2⟩) 𝒰
      (𝓝 (tot ⟨(p₀.1.1, u), huM⟩)) :=
    (hcont.tendsto ⟨(p₀.1.1, u), huM⟩).comp (tendsto_subtype_rng.2 (hx.prodMk_nhds hu))
  let e := trivializationAt F E (f p₀.1.1)
  have hb : f p₀.1.1 ∈ e.baseSet := mem_baseSet_trivializationAt F E _
  have hφ := ((e.tendsto_nhds_iff (e.mem_source.2 hb)).1 htot).2
  have hφ' := ((e.tendsto_nhds_iff (e.mem_source.2 hb)).1 hsc).2
  have hev : ∀ᶠ p in (𝒰 : Filter {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)}),
      (e (tot ⟨(p.1.1, t p • p.1.2), Submodule.smul_mem _ _ p.2⟩)).2 = t p • (e (tot p)).2 := by
    filter_upwards [htot (e.open_source.mem_nhds (e.mem_source.2 hb))] with p hp
    have h1 : triv p.1.1 ⟨t p • p.1.2, Submodule.smul_mem _ _ p.2⟩ =
        t p • triv p.1.1 ⟨p.1.2, p.2⟩ := by
      rw [← map_smul]
      rfl
    change (e ⟨f p.1.1, triv p.1.1 ⟨t p • p.1.2, _⟩⟩).2 = _
    rw [h1]
    exact (e.linear ℝ (e.mem_source.1 hp)).map_smul _ _
  have hlin := e.linear ℝ hb
  have heq := tendsto_nhds_unique (hφ'.congr' hev) (hs.smul hφ)
  have hu' : u = s • p₀.1.2 := by
    have h1 : triv p₀.1.1 ⟨u, huM⟩ = triv p₀.1.1 (s • ⟨p₀.1.2, p₀.2⟩) :=
      (e.continuousLinearEquivAt ℝ _ hb).injective (by
        rw [map_smul]
        exact heq.trans (hlin.map_smul _ _).symm)
    exact congrArg Subtype.val ((triv p₀.1.1).injective h1)
  have hs0 : s ≠ 0 := by
    rintro rfl
    have h1 := ge_of_tendsto' (hu.norm.add hs) hone
    rw [hu', zero_smul, norm_zero, add_zero] at h1
    exact absurd h1 (by norm_num)
  have h1 : Tendsto (fun p => (t p)⁻¹ • t p • p.1.2) 𝒰 (𝓝 (s⁻¹ • u)) := (hs.inv₀ hs0).smul hu
  rw [hu', inv_smul_smul₀ hs0] at h1
  exact h1.congr fun p => inv_smul_smul₀ (ht0 p).ne' _

/-- A continuous map from the tangent bundle of a submanifold `M` to the total space of a vector
bundle `E` that is a linear isomorphism from every tangent space onto a fibre is an isomorphism of
vector bundles onto the pullback of `E`: the map to the total space of the pullback is a
homeomorphism. -/
theorem isHomeomorph_of_continuous
    (hM : ∀ y ∈ M, ∃ (c : ℕ) (G : V → Fin c → ℝ), IsLocalEquation M y G) (f : M → X)
    (triv : ∀ x : M, tangentSpace M (x : V) ≃ₗ[ℝ] E (f x))
    (hcont : Continuous fun p : {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)} =>
      TotalSpace.mk' F (f p.1.1) (triv p.1.1 ⟨p.1.2, p.2⟩)) :
    IsHomeomorph fun p : {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)} =>
      (TotalSpace.mk' F p.1.1 (triv p.1.1 ⟨p.1.2, p.2⟩) : TotalSpace F (f *ᵖ E)) := by
  have hcont' : Continuous fun p : {p : M × V // p.2 ∈ tangentSpace M (p.1 : V)} =>
      (TotalSpace.mk' F p.1.1 (triv p.1.1 ⟨p.1.2, p.2⟩) : TotalSpace F (f *ᵖ E)) := by
    rw [(inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff]
    exact (continuous_fst.comp continuous_subtype_val).prodMk hcont
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨⟨isInducing_iff_nhds.2 fun p₀ => le_antisymm (hcont'.tendsto p₀).le_comap ?_, ?_⟩, ?_⟩
  · rw [le_iff_ultrafilter]
    intro 𝒰 h𝒰
    have h := ((inducing_pullbackTotalSpaceEmbedding F E f).continuous.tendsto _).comp
      (tendsto_iff_comap.2 h𝒰)
    have hx := (continuous_fst.tendsto _).comp h
    have htot := (continuous_snd.tendsto _).comp h
    exact tendsto_id'.1 (tendsto_subtype_rng.2
      (hx.prodMk_nhds (tendsto_of_tendsto_total hM hcont hx htot)))
  · rintro ⟨⟨x, v⟩, hv⟩ ⟨⟨x', v'⟩, hv'⟩ h
    obtain rfl : x = x' := congrArg TotalSpace.proj h
    have h1 : triv x ⟨v, hv⟩ = triv x ⟨v', hv'⟩ := (TotalSpace.mk_inj (E := f *ᵖ E)).1 h
    obtain rfl : v = v' := congrArg Subtype.val ((triv x).injective h1)
    rfl
  · rintro ⟨x, w⟩
    exact ⟨⟨(x, ((triv x).symm w : tangentSpace M (x : V))), ((triv x).symm w).2⟩,
      congrArg (fun y : E (f x) => (TotalSpace.mk' F x y : TotalSpace F (f *ᵖ E)))
        ((triv x).apply_symm_apply w)⟩

end Published3.Submanifold
