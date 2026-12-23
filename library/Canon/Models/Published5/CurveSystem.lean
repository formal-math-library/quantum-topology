/-
Framings of a subset of a normed space that is run through by a curve.
-/
import Canon.Models.Published5.ProductFraming
import Canon.Published5.BlackboardFraming
import Canon.Skein.TangleDiagram

/-!
# Curves that run through a subset

The framing conditions on a curve `K` are read through all curves that stay in `K`.  When `K` is
parametrised near a point, they can be read from the parametrisation.
-/

open Set Filter Asymptotics Skein
open scoped Topology Manifold ContDiff

namespace Published5

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The curve `f` with the parameters in `J` *runs through* the subset `K` near the point `f t₀`:
its points lie in `K`, and near `f t₀` every point of `K` is a point `f s` with a parameter `s` in
`J` that tends to `t₀` as the point tends to `f t₀`. -/
structure RunsThrough (K : Set V) (f : ℝ → V) (J : Set ℝ) (t₀ : ℝ) : Prop where
  mem : ∀ t ∈ J, f t ∈ K
  exists_param : ∃ τ : V → ℝ, Tendsto τ (𝓝[K] f t₀) (𝓝 t₀) ∧
    ∀ᶠ q in 𝓝[K] f t₀, τ q ∈ J ∧ f (τ q) = q

omit [NormedSpace ℝ V] in
/-- A continuous curve with a compact set of parameters runs through its image together with a
closed set that misses the point, if no other parameter gives the point. -/
theorem runsThrough_of_isCompact {K B : Set V} {f : ℝ → V} {J : Set ℝ} {t₀ : ℝ}
    (hJ : IsCompact J) (hf : ContinuousOn f J) (h0 : ∀ s ∈ J, f s = f t₀ → s = t₀)
    (hB : IsClosed B) (hB0 : f t₀ ∉ B) (hJK : ∀ t ∈ J, f t ∈ K) (hK : K ⊆ f '' J ∪ B) :
    RunsThrough K f J t₀ where
  mem := hJK
  exists_param := by
    classical
    have h1 : ∀ᶠ q in 𝓝[K] f t₀, q ∈ f '' J := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hB.isOpen_compl.mem_nhds hB0)] with q hq hq'
      exact (hK hq).resolve_right hq'
    refine ⟨fun q => if h : q ∈ f '' J then h.choose else t₀, ?_, ?_⟩
    · intro N hN
      obtain ⟨N', hN'N, hN', hN't⟩ := mem_nhds_iff.1 hN
      have hC : IsClosed (f '' (J \ N')) :=
        ((hJ.diff hN').image_of_continuousOn (hf.mono sdiff_subset)).isClosed
      have hC0 : f t₀ ∉ f '' (J \ N') := by
        rintro ⟨s, hs, hs'⟩
        exact hs.2 (h0 s hs.1 hs' ▸ hN't)
      rw [mem_map]
      filter_upwards [h1, nhdsWithin_le_nhds (hC.isOpen_compl.mem_nhds hC0)] with q hq hq'
      refine hN'N ?_
      by_contra hcon
      simp only [dif_pos hq] at hcon
      exact hq' ⟨_, ⟨hq.choose_spec.1, hcon⟩, hq.choose_spec.2⟩
    · filter_upwards [h1] with q hq
      simp only [dif_pos hq]
      exact hq.choose_spec

omit [NormedSpace ℝ V] in
/-- A family of points of `K` that tends to `f t₀`, where the curve `f` runs through `K`, is a
family of points of `f` with parameters that tend to `t₀`. -/
theorem RunsThrough.exists_comp {K : Set V} {f : ℝ → V} {J : Set ℝ} {t₀ : ℝ}
    (h : RunsThrough K f J t₀) {l : Filter ℝ} {δ : ℝ → V} (hδ : Tendsto δ l (𝓝 (f t₀)))
    (hK : ∀ᶠ t in l, δ t ∈ K) :
    ∃ τ : ℝ → ℝ, Tendsto τ l (𝓝 t₀) ∧ ∀ᶠ t in l, τ t ∈ J ∧ f (τ t) = δ t := by
  obtain ⟨τ, hτ, hτf⟩ := h.exists_param
  have h1 : Tendsto δ l (𝓝[K] f t₀) := tendsto_nhdsWithin_iff.2 ⟨hδ, hK⟩
  exact ⟨τ ∘ δ, hτ.comp h1, h1.eventually hτf⟩

/-- Along a curve with non-zero velocity at `t₀` the distance of the parameter from `t₀` is bounded
by a multiple of the distance of the point. -/
theorem isBigO_param {f : ℝ → V} {t₀ : ℝ} {u : V} (hu : HasDerivAt f u t₀) (hu0 : u ≠ 0)
    {l : Filter ℝ} {τ : ℝ → ℝ} (hτ : Tendsto τ l (𝓝 t₀)) :
    (fun t => τ t - t₀) =O[l] fun t => f (τ t) - f t₀ := by
  have h1 := (HasDerivAtFilter.isTheta_sub hu hu0).isBigO_symm
  have h2 : Tendsto (fun t => (τ t, t₀)) l (𝓝 t₀ ×ˢ pure t₀) :=
    hτ.prodMk (tendsto_pure.2 (Eventually.of_forall fun _ => rfl))
  exact h1.comp_tendsto h2

/-- The velocity of a curve that stays in `K` is a multiple of the velocity of a curve that runs
through `K` near its starting point. -/
theorem RunsThrough.exists_smul_eq {K : Set V} {f : ℝ → V} {J : Set ℝ} {t₀ : ℝ} {u : V}
    (h : RunsThrough K f J t₀) (hu : HasDerivAt f u t₀) (hu0 : u ≠ 0) {γ : ℝ → V} {w : V}
    (hγ : HasDerivWithinAt γ w (Ici 0) 0) (hK : ∀ᶠ t in 𝓝[≥] 0, γ t ∈ K) (h0 : γ 0 = f t₀) :
    ∃ c : ℝ, w = c • u := by
  have hγt : Tendsto γ (𝓝[≥] 0) (𝓝 (f t₀)) := h0 ▸ hγ.continuousWithinAt
  obtain ⟨τ, hτ, hτf⟩ := h.exists_comp hγt hK
  have e1 : (fun t => f (τ t) - f t₀ - (τ t - t₀) • u) =o[𝓝[≥] 0] fun t => τ t - t₀ :=
    (hasDerivAt_iff_isLittleO.1 hu).comp_tendsto hτ
  have e2 : (fun t => f (τ t) - f t₀) =O[𝓝[≥] 0] fun t : ℝ => t - 0 := by
    have h1 : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝[≥] 0) (𝓝[≥] 0 ×ˢ pure 0) :=
      tendsto_id.prodMk (tendsto_pure.2 (Eventually.of_forall fun _ => rfl))
    refine ((HasDerivAtFilter.isBigO_sub hγ).comp_tendsto h1).congr' ?_ EventuallyEq.rfl
    filter_upwards [hτf] with t ht
    show γ t - γ 0 = _
    rw [ht.2, h0]
  have e3 := e1.trans_isBigO ((isBigO_param hu hu0 hτ).trans e2)
  have e4 : (fun t : ℝ => (t - 0) • w - (τ t - t₀) • u) =o[𝓝[≥] 0] fun t : ℝ => t - 0 := by
    refine (e3.sub (hasDerivWithinAt_iff_isLittleO.1 hγ)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hτf] with t ht
    rw [ht.2, h0]
    abel
  have e5 : Tendsto (fun t : ℝ => t⁻¹ • ((τ t - t₀) • u)) (𝓝[>] 0) (𝓝 w) := by
    have h1 := (e4.mono (nhdsWithin_mono _ Ioi_subset_Ici_self :
      𝓝[>] (0 : ℝ) ≤ 𝓝[≥] 0)).tendsto_inv_smul_nhds_zero
    have h2 := (tendsto_const_nhds (x := w)).sub h1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    rw [sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ ht', one_smul]
    abel
  have e6 : w ∈ (Submodule.span ℝ {u} : Set V) :=
    (Submodule.closed_of_finiteDimensional _).mem_of_tendsto e5 (Eventually.of_forall fun t =>
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 e6
  exact ⟨c, hc.symm⟩

/-! ### Systems of closed curves and arcs -/

section System

variable {n m : ℕ} {γ ν : Fin n ⊕ Fin m → ℝ → V}

/-- The curves `γ κ` are `n` closed curves of period `1` and `m` arcs with the parameters in
`[0, 1]`, of class `C²`, with non-zero velocities, embedded and pairwise disjoint. -/
structure IsCurveSystem (γ : Fin n ⊕ Fin m → ℝ → V) : Prop where
  contDiff : ∀ κ, ContDiff ℝ 2 (γ κ)
  periodic : ∀ i, Function.Periodic (γ (Sum.inl i)) 1
  velocity_ne_zero : ∀ κ, ∀ t ∈ coreDomain n m κ, deriv (γ κ) t ≠ 0
  injective : ∀ κ κ', ∀ t ∈ coreDomain n m κ, ∀ t' ∈ coreDomain n m κ', γ κ t = γ κ' t' →
    κ = κ' ∧ t = t'

/-- The set of points of a system of curves. -/
def curveSet (γ : Fin n ⊕ Fin m → ℝ → V) : Set V :=
  ⋃ κ, γ κ '' coreDomain n m κ

/-- The window of parameters about the parameter `t₀` in which a curve of a system is read: all
parameters of an arc, and half a period to both sides for a closed curve. -/
def curveWindow (n m : ℕ) (κ : Fin n ⊕ Fin m) (t₀ : ℝ) : Set ℝ :=
  Sum.elim (fun _ => Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) (fun _ => Icc 0 1) κ

/-- Every point of a closed curve of a system belongs to a parameter of its domain. -/
theorem IsCurveSystem.exists_eq {γ : Fin n ⊕ Fin m → ℝ → V} (h : IsCurveSystem γ) (i : Fin n)
    (s : ℝ) : Int.fract s ∈ coreDomain n m (Sum.inl i) ∧
      γ (Sum.inl i) (Int.fract s) = γ (Sum.inl i) s := by
  refine ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩
  have h1 := (h.periodic i).sub_int_mul_eq (x := s) ⌊s⌋
  rwa [mul_one] at h1

/-- The image of a component of a system is compact. -/
theorem IsCurveSystem.isCompact_image {γ : Fin n ⊕ Fin m → ℝ → V} (h : IsCurveSystem γ)
    (κ : Fin n ⊕ Fin m) : IsCompact (γ κ '' coreDomain n m κ) := by
  rcases κ with i | j
  · have h1 : γ (Sum.inl i) '' coreDomain n m (Sum.inl i) = γ (Sum.inl i) '' Icc 0 1 := by
      refine Subset.antisymm (image_mono Ico_subset_Icc_self) ?_
      rintro _ ⟨s, -, rfl⟩
      exact ⟨_, h.exists_eq i s⟩
    rw [h1]
    exact isCompact_Icc.image (h.contDiff _).continuous
  · exact isCompact_Icc.image (h.contDiff _).continuous

/-- Each curve of a system runs through the set of points of the system. -/
theorem IsCurveSystem.runsThrough {γ : Fin n ⊕ Fin m → ℝ → V} (h : IsCurveSystem γ)
    (κ : Fin n ⊕ Fin m) {t₀ : ℝ} (ht₀ : t₀ ∈ coreDomain n m κ) :
    RunsThrough (curveSet γ) (γ κ) (curveWindow n m κ t₀) t₀ := by
  have hw : IsCompact (curveWindow n m κ t₀) := by rcases κ with i | j <;> exact isCompact_Icc
  refine runsThrough_of_isCompact (B := ⋃ κ' ∈ ({κ}ᶜ : Set (Fin n ⊕ Fin m)),
    γ κ' '' coreDomain n m κ') hw (h.contDiff κ).continuous.continuousOn ?_ ?_ ?_ ?_ ?_
  · rcases κ with i | j
    · intro s hs hst
      have h1 := (h.injective _ _ _ (h.exists_eq i s).1 _ ht₀ ((h.exists_eq i s).2.trans hst)).2
      have h2 : (⌊s⌋ : ℝ) = s - t₀ := by rw [← h1, Int.self_sub_fract]
      have h3 : |(⌊s⌋ : ℝ)| < 1 := by
        rw [h2, abs_lt]
        have h4 : s ∈ Icc (t₀ - 1 / 2) (t₀ + 1 / 2) := hs
        constructor <;> linarith [h4.1, h4.2]
      have h5 : ⌊s⌋ = 0 := by
        have : |⌊s⌋| < 1 := by exact_mod_cast h3
        exact Int.abs_lt_one_iff.1 this
      rw [h5] at h2
      push_cast at h2
      linarith
    · intro s hs hst
      exact (h.injective _ _ _ hs _ ht₀ hst).2
  · exact Set.Finite.isClosed_biUnion (toFinite _) fun κ' _ => (h.isCompact_image κ').isClosed
  · simp only [mem_iUnion, not_exists]
    rintro κ' hκ' ⟨s, hs, hst⟩
    exact hκ' (h.injective _ _ _ hs _ ht₀ hst).1
  · rcases κ with i | j
    · exact fun s _ => mem_iUnion.2 ⟨Sum.inl i, _, h.exists_eq i s⟩
    · exact fun s hs => mem_iUnion.2 ⟨Sum.inr j, s, hs, rfl⟩
  · rintro x hx
    obtain ⟨κ', s, hs, rfl⟩ := mem_iUnion.1 hx
    by_cases hκ : κ' = κ
    · subst hκ
      left
      rcases κ' with i | j
      · -- shift the parameter by an integer into the window
        have hs' : s ∈ Ico (0 : ℝ) 1 := hs
        have ht' : t₀ ∈ Ico (0 : ℝ) 1 := ht₀
        have hper := h.periodic i
        rcases lt_trichotomy (s - t₀) (-(1 / 2)) with h1 | h1 | h1
        · exact ⟨s + 1, ⟨by linarith [hs'.1, ht'.2], by linarith⟩, hper s⟩
        · exact ⟨s, ⟨by linarith, by linarith⟩, rfl⟩
        · by_cases h2 : s - t₀ ≤ 1 / 2
          · exact ⟨s, ⟨by linarith, by linarith⟩, rfl⟩
          · refine ⟨s - 1, ⟨by linarith, by linarith [hs'.2, ht'.1]⟩, ?_⟩
            have := hper (s - 1)
            rwa [sub_add_cancel, eq_comm] at this
      · exact ⟨s, hs, rfl⟩
    · right
      exact mem_biUnion hκ ⟨s, hs, rfl⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The points of the curves of a system belong to the set of its points. -/
theorem mem_curveSet (γ : Fin n ⊕ Fin m → ℝ → V) {κ : Fin n ⊕ Fin m} {t : ℝ}
    (ht : t ∈ coreDomain n m κ) : γ κ t ∈ curveSet γ :=
  mem_iUnion.2 ⟨κ, t, ht, rfl⟩

/-- The field `v` on the points of a system of curves has the values `ν` along the curves. -/
def IsFieldAlong (γ ν : Fin n ⊕ Fin m → ℝ → V) (v : curveSet γ → V) : Prop :=
  ∀ κ, ∀ t (ht : t ∈ coreDomain n m κ), v ⟨γ κ t, mem_curveSet γ ht⟩ = ν κ t

/-- Every field along the curves of a system is a field on the set of its points. -/
theorem IsCurveSystem.exists_isFieldAlong (h : IsCurveSystem γ) (ν : Fin n ⊕ Fin m → ℝ → V) :
    ∃ v : curveSet γ → V, IsFieldAlong γ ν v := by
  have h1 : ∀ p : curveSet γ, ∃ w : V, ∃ κ, ∃ t ∈ coreDomain n m κ, γ κ t = p ∧ w = ν κ t := by
    rintro ⟨p, hp⟩
    obtain ⟨κ, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, κ, t, ht, rfl, rfl⟩
  choose v κ t ht hp hv using h1
  refine ⟨v, fun κ' t' ht' => ?_⟩
  have h2 := h.injective _ _ _ (ht ⟨γ κ' t', mem_curveSet γ ht'⟩) _ ht' (hp _)
  rw [hv, h2.1, h2.2]

/-- In the window of parameters the field has the values `ν` too. -/
theorem IsCurveSystem.apply_window (h : IsCurveSystem γ)
    (hper : ∀ i, Function.Periodic (ν (Sum.inl i)) 1)
    {v : curveSet γ → V} (hv : IsFieldAlong γ ν v) {κ : Fin n ⊕ Fin m} {t₀ s : ℝ}
    (hs : s ∈ curveWindow n m κ t₀) (q : curveSet γ) (hq : γ κ s = q) : v q = ν κ s := by
  obtain ⟨q, hqK⟩ := q
  subst hq
  rcases κ with i | j
  · have h1 := h.exists_eq i s
    have h2 : ν (Sum.inl i) (Int.fract s) = ν (Sum.inl i) s := by
      have h1 := (hper i).sub_int_mul_eq (x := s) ⌊s⌋
      rwa [mul_one] at h1
    rw [← h2, ← hv _ _ h1.1]
    exact congrArg v (Subtype.ext h1.2.symm)
  · exact hv _ _ hs

/-- The window of parameters about `t₀` is a one-sided neighbourhood of `t₀`. -/
theorem window_mem (κ : Fin n ⊕ Fin m) {t₀ : ℝ} (ht₀ : t₀ ∈ coreDomain n m κ) :
    curveWindow n m κ t₀ ∈ 𝓝[≥] t₀ ∨ curveWindow n m κ t₀ ∈ 𝓝[≤] t₀ := by
  rcases κ with i | j
  · exact Or.inl (nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)))
  · have h1 : t₀ ∈ Icc (0 : ℝ) 1 := ht₀
    rcases h1.2.lt_or_eq with h2 | h2
    · exact Or.inl (Icc_mem_nhdsGE_of_mem ⟨h1.1, h2⟩)
    · exact Or.inr (Icc_mem_nhdsLE_of_mem ⟨by linarith, h1.2⟩)

/-- A field along a system of curves is a framing exactly when it is nowhere a multiple of the
velocity. -/
theorem IsCurveSystem.isCurveFraming_iff (h : IsCurveSystem γ) (hν : ∀ κ, Continuous (ν κ))
    (hper : ∀ i, Function.Periodic (ν (Sum.inl i)) 1) {v : curveSet γ → V}
    (hv : IsFieldAlong γ ν v) :
    Manifold.IsCurveFraming 𝓘(ℝ, V) (curveSet γ) v ↔
      ∀ κ, ∀ t ∈ coreDomain n m κ, ∀ c : ℝ, ν κ t ≠ c • deriv (γ κ) t := by
  have hd : ∀ κ t, HasDerivAt (γ κ) (deriv (γ κ) t) t := fun κ t =>
    ((h.contDiff κ).differentiable (by norm_num) t).hasDerivAt
  constructor
  · rintro ⟨-, h1⟩ κ t ht c hc
    have key : ∀ σ : ℝ, σ ≠ 0 →
        (∀ᶠ s in 𝓝[≥] (0 : ℝ), t + σ * s ∈ curveWindow n m κ t) → False := by
      intro σ hσ hσJ
      have hline : HasDerivAt (fun s : ℝ => t + σ * s) σ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add t
      have hline0 : t + σ * 0 = t := by ring
      have h2 : HasDerivAt (fun s : ℝ => γ κ (t + σ * s)) (σ • deriv (γ κ) t) 0 :=
        HasDerivAt.scomp (h := fun s : ℝ => t + σ * s) 0 (hline0.symm ▸ hd κ t) hline
      have h3 := Manifold.mfderivWithin_one_eq_of_hasDerivAt h2
      refine h1 (fun s => γ κ (t + σ * s)) (hσJ.mono fun s hs => (h.runsThrough κ ht).mem _ hs)
        h3.1 (c / σ) ?_
      have h4 : v ⟨γ κ (t + σ * 0), (h.runsThrough κ ht).mem _
          (hσJ.self_of_nhdsWithin self_mem_Ici)⟩ = c • deriv (γ κ) t := by
        rw [← hc, ← hv κ t ht]
        exact congrArg v (Subtype.ext (by simp))
      have h5 : c • deriv (γ κ) t = (c / σ) • (σ • deriv (γ κ) t) := by
        rw [smul_smul, div_mul_cancel₀ c hσ]
      exact (h4.trans h5).trans (congrArg (fun w : V => (c / σ) • w) h3.2.symm)
    rcases window_mem κ ht with hJ | hJ
    · refine key 1 one_ne_zero (Tendsto.eventually (f := fun s : ℝ => t + 1 * s)
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) hJ)
      · have : Continuous fun s : ℝ => t + 1 * s := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
    · refine key (-1) (by norm_num) (Tendsto.eventually (f := fun s : ℝ => t + -1 * s)
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) hJ)
      · have : Continuous fun s : ℝ => t + -1 * s := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
  · intro h1
    refine ⟨Manifold.continuous_tangentBundle_mk_iff.2 ⟨continuous_subtype_val, ?_⟩, ?_⟩
    · rw [continuous_iff_continuousAt]
      rintro ⟨p, hp⟩
      obtain ⟨κ, t, ht, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨τ, hτ, hτf⟩ := (h.runsThrough κ ht).exists_param
      have h2 : Tendsto (Subtype.val : curveSet γ → V) (𝓝 ⟨γ κ t, hp⟩) (𝓝[curveSet γ] γ κ t) :=
        tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto _,
          Eventually.of_forall fun q => q.2⟩
      have h3 : Tendsto (fun q : curveSet γ => ν κ (τ q)) (𝓝 ⟨γ κ t, hp⟩) (𝓝 (ν κ t)) :=
        ((hν κ).tendsto t).comp (hτ.comp h2)
      have h4 : v ⟨γ κ t, hp⟩ = ν κ t := hv κ t ht
      rw [ContinuousAt, h4]
      refine h3.congr' ?_
      filter_upwards [h2.eventually hτf] with q hq
      exact (h.apply_window hper hv hq.1 q hq.2).symm
    · intro δ hδ hδd c hc
      obtain ⟨κ, t, ht, hδ0⟩ := mem_iUnion.1 (hδ.self_of_nhdsWithin self_mem_Ici)
      obtain ⟨d, hd'⟩ := (h.runsThrough κ ht).exists_smul_eq (hd κ t) (h.velocity_ne_zero κ t ht)
        (Manifold.hasDerivWithinAt_mfderivWithin_one hδd) hδ hδ0.symm
      refine h1 κ t ht (c * d) ?_
      have h2 : ν κ t = v ⟨δ 0, hδ.self_of_nhdsWithin self_mem_Ici⟩ :=
        (hv κ t ht).symm.trans (congrArg v (Subtype.ext hδ0))
      rw [mul_smul]
      exact h2.trans (hc.trans (congrArg (fun w : V => c • w) hd'))
end System

section Thick

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}
  {γ ν : Fin n ⊕ Fin m → ℝ → F × ℝ}

/-- A field along a system of curves in `F × ℝ` is its blackboard framing exactly when it is nowhere
a multiple of the velocity and everywhere vertical and pointing upwards. -/
theorem IsCurveSystem.isBlackboardFraming_iff (h : IsCurveSystem γ) (hν : ∀ κ, Continuous (ν κ))
    (hper : ∀ i, Function.Periodic (ν (Sum.inl i)) 1) {v : curveSet γ → F × ℝ}
    (hv : IsFieldAlong γ ν v) :
    IsBlackboardFraming 𝓘(ℝ, F) (curveSet γ) v ↔
      ∀ κ, ∀ t ∈ coreDomain n m κ,
        (∀ c : ℝ, ν κ t ≠ c • deriv (γ κ) t) ∧ (ν κ t).1 = 0 ∧ 0 < (ν κ t).2 := by
  unfold IsBlackboardFraming
  rw [isCurveFraming_prod_iff, h.isCurveFraming_iff hν hper hv]
  constructor
  · rintro ⟨h1, h2⟩ κ t ht
    have h3 : (v ⟨γ κ t, mem_curveSet γ ht⟩).1 = 0 ∧ 0 < (v ⟨γ κ t, mem_curveSet γ ht⟩).2 := h2 _
    rw [hv κ t ht] at h3
    exact ⟨h1 κ t ht, h3⟩
  · refine fun h1 => ⟨fun κ t ht => (h1 κ t ht).1, ?_⟩
    rintro ⟨p, hp⟩
    obtain ⟨κ, t, ht, rfl⟩ := mem_iUnion.1 hp
    have h2 := (h1 κ t ht).2
    rw [← hv κ t ht] at h2
    exact h2

end Thick

end Published5
