/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinateLink
import Canon.Lemmas.Teichmuller.Penner.CuspPath
import Canon.Lemmas.Teichmuller.Penner.HorocyclePoint
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface
import Canon.Lemmas.Teichmuller.Penner.VectorModelUnique
import Canon.Lemmas.Teichmuller.UniversalCover

/-!
# The horocycle vectors of a decorated point

The universal cover of the surface is the upper half-plane of any uniformisation, the cusps going
to the horoballs of cusp coordinates.  A decorated point therefore gives a vector at every cusp,
up to sign, and the deck transformations move these vectors to one another.

## Main statements

* `Teichmuller.exists_map_cusp_eq`: the cusps go to the horoballs of charts.
* `Teichmuller.mobVec_fst_eq_or_neg`: coordinates with one horoball have one first column.
* `Teichmuller.exists_cusp_vectors`: the vectors of a decorated point.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation MeasureTheory
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- Two coordinates with period one and no shorter period which send high points to the same
horoball have the same first column up to sign. -/
theorem mobVec_fst_eq_or_neg {S : Type*} (f : ℍ → S) {g g' : SL(2, ℝ)}
    (h : map (fun z : ℍ => g • z) atImInfty = map (fun z : ℍ => g' • z) atImInfty)
    (h1 : ∀ z : ℍ, f (g • ((1 : ℝ) +ᵥ z)) = f (g • z))
    (h1' : ∀ z : ℍ, f (g' • ((1 : ℝ) +ᵥ z)) = f (g' • z))
    (h2 : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∃ z : ℍ, f (g • (τ +ᵥ z)) ≠ f (g • z))
    (h2' : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∃ z : ℍ, f (g' • (τ +ᵥ z)) ≠ f (g' • z)) :
    mobVec g (1, 0) = mobVec g' (1, 0) ∨ mobVec g (1, 0) = -mobVec g' (1, 0) := by
  set M := g⁻¹ * g' with hM
  have ht : Tendsto (fun z : ℍ => M • z) atImInfty atImInfty := by
    have h3 : Tendsto (fun z : ℍ => g' • z) atImInfty (map (fun z : ℍ => g • z) atImInfty) :=
      h ▸ tendsto_map
    have h4 : Tendsto (fun z : ℍ => g⁻¹ • z) (map (fun z : ℍ => g • z) atImInfty) atImInfty :=
      tendsto_map'_iff.2 (by simp only [Function.comp_def, inv_smul_smul]; exact tendsto_id)
    simpa only [hM, mul_smul, Function.comp_def] using h4.comp h3
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 (ht ((atImInfty_mem _).2 ⟨2, fun z hz => hz⟩))
  have hM10 : M 1 0 = 0 :=
    lower_left_eq_zero_of_forall_im zero_lt_one fun w (hw : A < w.im) =>
      one_lt_two.trans_le (hA w hw.le)
  have hM00 : M 0 0 ≠ 0 := fun h0 => by
    have := sl2_det M
    simp [hM10, h0] at this
  have e : mobVec M (1, 0) = (M 0 0, 0) := by simp [mobVec, hM10]
  have e' : mobVec g' (1, 0) = mobVec g (M 0 0, 0) := by
    rw [← e, ← mobVec_mul, hM, mul_inv_cancel_left]
  have hkey : |M 0 0| = 1 := by
    refine eq_of_period f (abs_pos.2 hM00) one_pos (v := mobVec g' (1, 0)) ?_ (Or.inl rfl)
      h1 h1' h2 h2'
    rw [e']
    rcases abs_choice (M 0 0) with h0 | h0 <;> rw [h0]
    · exact Or.inl rfl
    · exact Or.inr (by rw [← mobVec_neg]; simp)
  rw [e']
  rcases eq_or_eq_neg_of_abs_eq hkey with h0 | h0 <;> rw [h0]
  · exact Or.inl rfl
  · exact Or.inr (by rw [← mobVec_neg]; simp)

/-- A matrix that fixes two independent vectors up to signs fixes every point of the plane. -/
theorem smul_eq_self_of_mobVec_eq_or_neg {K : SL(2, ℝ)} {v w : ℝ × ℝ} (h : vecDet v w ≠ 0)
    (hv : mobVec K v = v ∨ mobVec K v = -v) (hw : mobVec K w = w ∨ mobVec K w = -w) (z : ℍ) :
    K • z = z := by
  have key : K = 1 ∨ K = -1 := by
    have hd := vecDet_mobVec K v w
    have aux : ∀ s : ℝ, mobVec K v = (s * v.1, s * v.2) → mobVec K w = (s * w.1, s * w.2) →
        (K : Matrix (Fin 2) (Fin 2) ℝ) = !![s, 0; 0, s] := by
      intro s e1 e2
      simp only [mobVec, Prod.mk.injEq] at e1 e2
      simp only [vecDet] at h
      ext i k
      fin_cases i <;> fin_cases k <;> simp <;> refine mul_left_cancel₀ h ?_
      · linear_combination w.2 * e1.1 - v.2 * e2.1
      · linear_combination v.1 * e2.1 - w.1 * e1.1
      · linear_combination w.2 * e1.2 - v.2 * e2.2
      · linear_combination v.1 * e2.2 - w.1 * e1.2
    rcases hv with e1 | e1 <;> rcases hw with e2 | e2
    · left
      refine Subtype.ext ?_
      rw [aux 1 (by simp [e1]) (by simp [e2])]
      simp [Matrix.one_fin_two]
    · rw [e1, e2] at hd
      exact absurd (by simp [vecDet] at hd ⊢; linarith) h
    · rw [e1, e2] at hd
      exact absurd (by simp [vecDet] at hd ⊢; linarith) h
    · right
      refine Subtype.ext ?_
      rw [aux (-1) (by rw [e1]; ext <;> simp) (by rw [e2]; ext <;> simp)]
      simp [Matrix.one_fin_two]
  rcases key with rfl | rfl
  · exact one_smul _ z
  · exact neg_one_smul_eq z

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar}

/-- **The cusps go to the horoballs of charts.**  In any uniformisation of finite area the
universal cover is the upper half-plane, and the neighbourhoods of each cusp are the high parts of
one chart at the puncture under the cusp. -/
theorem exists_map_cusp_eq {g k : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (T : IdealTriangulation G p cusp ι) {P : ℍ → S} (hP : IsFiniteAreaUniformization P)
    {pt : C → Sbar} (hpt : ∀ c, Tendsto (fun e => j (p e)) (cusp c) (𝓝 (pt c)))
    (hmem : ∀ c, pt c ∉ Set.range j) :
    ∃ (Δ : Subgroup SL(2, ℝ)) (Φ : E ≃ₜ ℍ), IsUniformization Δ P ∧ p ∘ Φ.symm = P ∧
      ∀ c, ∃ γ : SL(2, ℝ), IsCuspChart Δ (j ∘ P) (pt c) γ ∧
        map Φ (cusp c) = map (fun z : ℍ => γ • z) atImInfty := by
  obtain ⟨⟨Δ, hΔ⟩, D, hD, hDv⟩ := hP
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨n, T₀, -⟩ := T.exists_surface
  have cov : IsCoveringMap P := isCoveringMap_of_orbits Δ P hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨z₀, hz₀⟩ := hΔ.2.1.surjective (p e₀)
  obtain ⟨Φ, hΦ, -⟩ := T₀.exists_homeomorph_of_simplyConnected
    T.isQuotientCoveringMap.isCoveringMap cov e₀ z₀ hz₀.symm
  have hΦe : ∀ e, P (Φ e) = p e := fun e => congrFun hΦ e
  have hD' : P '' toMeasurable volume D = Set.univ :=
    Set.eq_univ_of_univ_subset (hD ▸ Set.image_mono (subset_toMeasurable _ _))
  refine ⟨Δ, Φ, hΔ, funext fun z => by rw [Function.comp_apply, ← hΦe, Φ.apply_symm_apply],
    fun c => ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := hΔ.exists_isCuspChart hS (measurableSet_toMeasurable _ _) hD'
    (by rwa [measure_toMeasurable]) (hmem c)
  have := T.cusp_neBot c
  obtain ⟨δ, hδ, hev⟩ := hγ₀.exists_eventually_mem_horoball (comp_ne_of_notMem_range (hmem c))
    (hΔ.exists_smul_of_comp_eq hS.2.1.injective) (l := cusp c) (β := Φ)
    (fun s hs => by
      obtain ⟨B, hB, hBs, hBc⟩ := T.exists_isPreconnected_cusp c s hs
      exact ⟨B, hB, hBs, hBc.image _ Φ.continuous.continuousOn⟩)
    (by simpa [Function.comp_def, hΦe] using hpt c)
  have hγ := hγ₀.translate (fun _ h u => hΔ.comp_smul h u) hδ
  refine ⟨δ * γ₀, hγ, ?_⟩
  set γ := δ * γ₀
  set F' := map Φ.symm (map (fun z : ℍ => γ • z) atImInfty) with hF'
  have hle : cusp c ≤ F' := by
    have h1 : Tendsto Φ (cusp c) (map (fun z : ℍ => γ • z) atImInfty) := by
      rw [map_eq_comap_of_inverse (n := fun z : ℍ => γ⁻¹ • z) (funext fun z => smul_inv_smul γ z)
        (funext fun z => inv_smul_smul γ z)]
      exact tendsto_comap_iff.2 (tendsto_atImInfty_of_mem_horoball hev)
    have h2 := map_mono (m := Φ.symm) h1
    rwa [map_map, Homeomorph.symm_comp_self, map_id] at h2
  have hatI : (atImInfty : Filter ℍ).NeBot := atImInfty_basis.neBot_iff.2 fun {A} _ =>
    ⟨⟨⟨0, max A 1⟩, show 0 < max A 1 by positivity⟩, show A ≤ max A 1 from le_max_left _ _⟩
  have hbasis : ∀ A ∈ F', ∃ B ∈ F', B ⊆ A ∧ IsPreconnected B := by
    intro A hA
    obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 hA
    refine ⟨Φ.symm '' cuspHoroball γ (max Y 0), ?_, ?_, ?_⟩
    · refine (atImInfty_mem _).2 ⟨max Y 0 + 1, fun z hz => ?_⟩
      exact ⟨γ • z, smul_mem_cuspHoroball.2 (by linarith), rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have := hY (γ⁻¹ • z) ((le_max_left Y 0).trans (le_of_lt hz))
      simpa using this
    · exact (isPreconnected_cuspHoroball γ (le_max_right _ _)).image _
        Φ.symm.continuous.continuousOn
  have hcoc : Tendsto p F' (cocompact S) := by
    rw [hF', tendsto_map'_iff, tendsto_map'_iff, hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    have hcl := (hK.image hS.2.1.continuous).isClosed
    have hne : pt c ∈ (j '' K)ᶜ := fun ⟨s, _, hs⟩ => hmem c ⟨s, hs⟩
    filter_upwards [hγ.tendsto_atImInfty.eventually (hcl.isOpen_compl.mem_nhds hne)] with z hz
    intro hk
    refine hz ⟨_, hk, ?_⟩
    simp [← hΦe]
  obtain ⟨d, hd⟩ := T.exists_le_cusp F' inferInstance hcoc hbasis
  have hcd : d = c := by
    by_contra hne
    exact (T.cusp_neBot c).ne
      (le_bot_iff.1 (T.disjoint_cusp d c hne (hle.trans hd) le_rfl))
  have heq : cusp c = F' := le_antisymm hle (hcd ▸ hd)
  rw [heq, hF', map_map, Homeomorph.self_comp_symm, map_id]

/-- The vectors of a decorated point over a given uniformisation of its metric, the universal
cover being identified with the half-plane of that uniformisation. -/
theorem exists_cusp_vectors_of {g k : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (T : IdealTriangulation G p cusp ι) (x : DecoratedSpace j) {P : ℍ → S}
    (hP : IsFiniteAreaUniformization P) (hx : x.forget = FiniteAreaSpace.mk P hP) :
    ∃ (Φ : E ≃ₜ ℍ) (u : C → ℝ × ℝ), IsVectorModel T j u Φ x ∧
      (∀ a b, a ≠ b → vecDet (u a) (u b) ≠ 0) ∧ ∀ e, P (Φ e) = p e := by
  obtain ⟨pt, hpt, hrange, horb⟩ := T.exists_punctureMap hS
  have hmem : ∀ c, pt c ∉ Set.range j := fun c => by
    rw [← Set.mem_compl_iff, ← hrange]
    exact Set.mem_range_self c
  obtain ⟨Δ, Φ, hΔ, hcomp, hgam⟩ := exists_map_cusp_eq hS T hP hpt hmem
  choose γ hγ hfilter using hgam
  set q : C → Puncture j := fun c => ⟨pt c, hmem c⟩
  have hh : ∀ c, 0 < (x.horocycleLength (q c) : ℝ) := fun c => (x.horocycleLength (q c)).2
  set t : C → ℝ := fun c => (Real.sqrt (x.horocycleLength (q c)))⁻¹
  have ht : ∀ c, 0 < t c := fun c => inv_pos.2 (Real.sqrt_pos.2 (hh c))
  have hlen : ∀ c, (x.horocycleLength (q c) : ℝ) = 1 / t c ^ 2 := fun c => by
    rw [one_div, inv_pow, inv_inv, Real.sq_sqrt (hh c).le]
  set u : C → ℝ × ℝ := fun c => mobVec (γ c) (t c, 0)
  have hmap : ∀ c, map Φ (cusp c) = comap (fun z => horoHeight z (u c)) (𝓝 0) := fun c => by
    rw [hfilter, comap_horoHeight_mobVec _ (ht c).ne']
  have hne : ∀ a b, a ≠ b → vecDet (u a) (u b) ≠ 0 := by
    intro a b hab h
    have hua : u a ≠ 0 := fun e => (ht a).ne' (by
      have := congrArg (mobVec (γ a)⁻¹) e
      rw [← mobVec_mul, inv_mul_cancel, mobVec_one] at this
      simpa [mobVec] using congrArg Prod.fst this)
    obtain ⟨s, hs⟩ : ∃ s : ℝ, u b = (s * (u a).1, s * (u a).2) := by
      simp only [vecDet] at h
      rcases eq_or_ne (u a).1 0 with h1 | h1
      · have h2 : (u a).2 ≠ 0 := fun h2 => hua (Prod.ext h1 h2)
        refine ⟨(u b).2 / (u a).2, Prod.ext ?_ (by field_simp)⟩
        have : (u b).1 = 0 := by simpa [h1, h2] using h
        simp [h1, this]
      · refine ⟨(u b).1 / (u a).1, Prod.ext (by field_simp) ?_⟩
        field_simp
        linarith
    have hs0 : s ≠ 0 := by
      rintro rfl
      refine (ht b).ne' ?_
      have : u b = 0 := by rw [hs]; simp
      have := congrArg (mobVec (γ b)⁻¹) this
      rw [← mobVec_mul, inv_mul_cancel, mobVec_one] at this
      simpa [mobVec] using congrArg Prod.fst this
    have hub : u b = mobVec (γ a) (s * t a, 0) := by
      rw [hs]
      simp only [u, mobVec]
      ext <;> dsimp only <;> ring
    have e : map Φ (cusp a) = map Φ (cusp b) := by
      rw [hmap b, hub, comap_horoHeight_mobVec _ (mul_ne_zero hs0 (ht a).ne'), hfilter]
    have e2 : cusp a = cusp b := Filter.map_inj Φ.injective |>.1 e
    have := T.cusp_neBot b
    exact (T.cusp_neBot b).ne (disjoint_self.1 (e2 ▸ T.disjoint_cusp a b hab))
  obtain ⟨c₁, c₂, c₃, h12, -, -⟩ := T.exists_three
  have hPΦ : ∀ e, P (Φ e) = p e := fun e => by
    rw [← hcomp, Function.comp_apply, Φ.symm_apply_apply]
  have cov : IsCoveringMap P := isCoveringMap_of_orbits Δ P hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2
  have hdeck : ∀ a : G, ∃ N : SL(2, ℝ), (∀ e, Φ (a • e) = N • Φ e) ∧
      ∀ c, mobVec N (u c) = u (a • c) ∨ mobVec N (u c) = -u (a • c) := by
    intro a
    have hpa : ∀ e, p (a • e) = p e := fun e =>
      T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨a, rfl⟩
    obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
    obtain ⟨N, hN, hNe⟩ := (hΔ.2.2.2 (Φ e₀) (Φ (a • e₀))).1 (by rw [hPΦ, hPΦ, hpa])
    have := T.isQuotientCoveringMap.toContinuousConstSMul
    have hall : ∀ e, Φ (a • e) = N • Φ e := congrFun <| cov.eq_of_comp_eq
      (Φ.continuous.comp (continuous_const_smul a))
      ((continuous_const_smul N).comp Φ.continuous)
      (funext fun e => by simp [hPΦ, hpa, hΔ.apply_smul hN]) e₀ hNe.symm
    refine ⟨N, hall, fun c => ?_⟩
    have hq : q (a • c) = q c := Subtype.ext ((horb c (a • c)).2 ⟨a, rfl⟩).symm
    have hfun : (Φ : E → ℍ) ∘ (a • ·) = (N • ·) ∘ Φ := funext hall
    have hfil : map (fun z : ℍ => (N * γ c) • z) atImInfty =
        map (fun z : ℍ => γ (a • c) • z) atImInfty := by
      rw [← hfilter, ← T.map_smul_cusp, map_map, hfun, ← map_map, hfilter, map_map]
      simp [Function.comp_def, mul_smul]
    obtain ⟨-, h1, h2⟩ := (hγ c).isCuspCoordinate hΔ (q := q c)
    obtain ⟨-, h1', h2'⟩ := (hγ (a • c)).isCuspCoordinate hΔ (q := q (a • c))
    have key := mobVec_fst_eq_or_neg P hfil
      (fun z => by rw [mul_smul, mul_smul, hΔ.apply_smul hN, hΔ.apply_smul hN, h1])
      h1' (fun τ hτ => by
        obtain ⟨z, hz⟩ := h2 τ hτ
        exact ⟨z, by rwa [mul_smul, mul_smul, hΔ.apply_smul hN, hΔ.apply_smul hN]⟩) h2'
    have htc : t (a • c) = t c := by simp only [t, hq]
    have hlin : ∀ (g : SL(2, ℝ)) (s : ℝ),
        mobVec g (s, 0) = (s * (mobVec g (1, 0)).1, s * (mobVec g (1, 0)).2) := fun g s => by
      simp only [mobVec]
      ext <;> dsimp only <;> ring
    simp only [u, ← mobVec_mul, htc]
    rw [hlin (N * γ c), hlin (γ (a • c))]
    rcases key with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  refine ⟨Φ, u, ⟨hmap, fun a N hN e => ?_, fun a => ?_, ⟨hcomp ▸ hP, ?_⟩, fun c => ?_⟩, hne, hPΦ⟩
  · obtain ⟨M, hM, hMu⟩ := hdeck a
    have hfix : ∀ c, mobVec (M⁻¹ * N) (u c) = u c ∨ mobVec (M⁻¹ * N) (u c) = -u c := by
      intro c
      have e0 : mobVec M⁻¹ (mobVec M (u c)) = u c := by
        rw [← mobVec_mul, inv_mul_cancel, mobVec_one]
      rw [mobVec_mul]
      rcases hN c with h | h <;> rcases hMu c with h' | h' <;> rw [h'] at e0 <;> rw [h]
      · exact Or.inl e0
      · exact Or.inr (by rw [← e0, mobVec_neg, neg_neg])
      · exact Or.inr (by rw [mobVec_neg, e0])
      · exact Or.inl e0
    have := smul_eq_self_of_mobVec_eq_or_neg (hne c₁ c₂ h12) (hfix c₁) (hfix c₂) (Φ e)
    rw [mul_smul, inv_smul_eq_iff] at this
    rw [this, hM]
  · obtain ⟨N, -, hN⟩ := hdeck a
    exact ⟨N, hN⟩
  · rw [hx]
    simp only [hcomp]
  · exact ⟨q c, γ c, t c, hpt c, ht c, Or.inl rfl, hcomp ▸ (hγ c).isCuspCoordinate hΔ, hlen c⟩

/-- **The vectors of a decorated point.**  The universal cover is identified with the upper
half-plane of the point, every cusp with the small horoballs of a vector, every deck
transformation with a matrix that moves these vectors to one another, and the horocycles of the
vectors are those of the point. -/
theorem exists_cusp_vectors {g k : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (T : IdealTriangulation G p cusp ι) (x : DecoratedSpace j) :
    ∃ (Φ : E ≃ₜ ℍ) (u : C → ℝ × ℝ), IsVectorModel T j u Φ x ∧
      ∀ a b, a ≠ b → vecDet (u a) (u b) ≠ 0 := by
  obtain ⟨⟨P, hP⟩, hx⟩ := Quot.exists_rep x.forget
  obtain ⟨Φ, u, hm, hne, -⟩ := exists_cusp_vectors_of hS T x hP hx.symm
  exact ⟨Φ, u, hm, hne⟩

end Teichmuller
