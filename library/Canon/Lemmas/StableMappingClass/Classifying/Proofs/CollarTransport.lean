/-
Transport in families of manifolds that are constant products near two levels.
-/
import Canon.CobordismProgram.StructuredFamily
import Canon.Lemmas.Bordism.Higher.Trivialisation
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Diffeomorphisms

/-!
# Transport between two levels of a family of manifolds

Let a family of submanifolds of `ℝ^r × ℝ` over an extended simplex be constant in the parameter
near the levels `a < b`.  A connection that is horizontal near the levels transports the part
between the levels along every straight line of the extended simplex, and leaves it in place
near the levels.

## Main results

* `StableMappingClass.Classifying.exists_collarConnection`: transport between the levels along
  straight lines, horizontal near the levels.
-/

open Filter Set Topology HigherBord CobordismProgram
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {r d l : ℕ} {M : Set (Total r 1 l)} {a b : ℝ} {ε : ExtSimplex l → ℝ}

/-- The family does not depend on the parameter near the two levels. -/
def IsConstantNear (M : Set (Total r 1 l)) (a b : ℝ) (ε : ExtSimplex l → ℝ) : Prop :=
  ∀ x ∈ M, ∀ s : ExtSimplex l,
    (x.2.1 0 < a + ε x.2.2 → x.2.1 0 < a + ε s → (x.1, x.2.1, s) ∈ M) ∧
      (b - ε x.2.2 < x.2.1 0 → b - ε s < x.2.1 0 → (x.1, x.2.1, s) ∈ M)

/-- The closed region near the two levels. -/
def nearLevels (r : ℕ) (a b : ℝ) (ε : ExtSimplex l → ℝ) : Set (Ambient r 1 l) :=
  {e | e.2.1 0 ≤ a + ε (simplexPoint e.2.2) / 2 ∨ b - ε (simplexPoint e.2.2) / 2 ≤ e.2.1 0}

/-- A family over the whole base is closed. -/
theorem isClosed_image_toAmbient (hM : IsFamily d univ M) : IsClosed (Total.toAmbient '' M) := by
  have hMc : IsClosed M := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have : LocallyCompactSpace (ExtSimplex l) :=
      (IsClosed.isClosedEmbedding_subtypeVal (isClosed_eq (continuous_finsetSum _ fun i _ =>
        continuous_apply i) continuous_const)).locallyCompactSpace
    obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds x.2
    have hx' : x ∈ closure (M ∩ Prod.snd ⁻¹' C) := by
      refine mem_closure_iff_nhds.2 fun t ht => ?_
      obtain ⟨y, ⟨hyt, hyC⟩, hy⟩ := mem_closure_iff_nhds.1 hx (t ∩ Prod.snd ⁻¹' C)
        (inter_mem ht (continuous_snd.continuousAt.preimage_mem_nhds hCn))
      exact ⟨y, hyt, hy, hyC⟩
    exact ((hM.isCompact_inter C (subset_univ _) hC).isClosed.closure_subset hx').1
  refine isClosed_of_closure_subset fun e he => ?_
  have hsum : ∑ i, e.2.2 i = 1 := by
    have hs : IsClosed {y : Ambient r 1 l | ∑ i, y.2.2 i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2.2.2) hs he
  refine ⟨(e.1, e.2.1, ⟨e.2.2, hsum⟩), hMc.closure_subset ?_, rfl⟩
  rw [Total.isInducing_toAmbient.closure_eq_preimage_closure_image]
  exact he

/-- A connection of the family that is horizontal near the levels. -/
theorem exists_horizontalLift (hM : IsFamily d univ M) (hεc : Continuous ε)
    (hε : ∀ s, 0 < ε s) (hprod : IsConstantNear M a b ε) :
    ∃ L : Ambient r 1 l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r 1 l, ContDiffOn ℝ ∞ L univ ∧
      ∀ e ∈ Total.toAmbient '' M, ∀ v ∈ simplexDirection l,
        IsTangent (Total.toAmbient '' M) e (L e v) ∧ (L e v).2.2 = v ∧
          (e ∈ nearLevels r a b ε → L e v = (0, 0, v)) := by
  set M' : Set (Ambient r 1 l) := Total.toAmbient '' M
  let π : (Fin (l + 1) → ℝ) →L[ℝ] (Fin (l + 1) → ℝ) :=
    ContinuousLinearMap.id ℝ _ -
      (∑ j, (ContinuousLinearMap.proj j : (Fin (l + 1) → ℝ) →L[ℝ] ℝ)).smulRight (Pi.single 0 1)
  have hπ : ∀ v, π v ∈ simplexDirection l := fun v => by
    simp [π, mem_simplexDirection, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hπv : ∀ v ∈ simplexDirection l, π v = v := fun v hv => by
    simp [π, (mem_simplexDirection _).1 hv]
  let t : Ambient r 1 l → Set ((Fin (l + 1) → ℝ) →L[ℝ] Ambient r 1 l) := fun e =>
    {L | e ∈ M' → ∀ v ∈ simplexDirection l, IsTangent M' e (L v) ∧ (L v).2.2 = v ∧
      (e ∈ nearLevels r a b ε → L v = (0, 0, v))}
  have ht : ∀ e, Convex ℝ (t e) := by
    intro e L₁ h₁ L₂ h₂ p q _ _ hpq he v hv
    obtain ⟨t₁, p₁, c₁⟩ := h₁ he v hv
    obtain ⟨t₂, p₂, c₂⟩ := h₂ he v hv
    refine ⟨fun c F hF => ?_, ?_, fun hn => ?_⟩
    · simp [t₁ c F hF, t₂ c F hF]
    · simp [p₁, p₂, ← add_smul, hpq]
    · simp [c₁ hn, c₂ hn, ← add_smul, hpq]
  have hε' : Continuous fun e : Ambient r 1 l => ε (simplexPoint e.2.2) :=
    hεc.comp (continuous_simplexPoint.comp (continuous_snd.comp continuous_snd))
  have ht' : Continuous fun e : Ambient r 1 l => e.2.1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  have hnear : IsClosed (nearLevels r a b ε) :=
    (isClosed_le ht' (continuous_const.add (hε'.div_const 2))).union
      (isClosed_le (continuous_const.sub (hε'.div_const 2)) ht')
  let O₁ : Set (Ambient r 1 l) :=
    {e | e.2.1 0 < a + ε (simplexPoint e.2.2) ∨ b - ε (simplexPoint e.2.2) < e.2.1 0}
  have hO₁ : IsOpen O₁ :=
    (isOpen_lt ht' (continuous_const.add hε')).union (isOpen_lt (continuous_const.sub hε') ht')
  -- near the levels the horizontal vectors are tangent
  have hhor : ∀ e ∈ M', e ∈ O₁ → ∀ v ∈ simplexDirection l,
      IsTangent M' e ((0, 0, v) : Ambient r 1 l) := by
    rintro _ ⟨x, hx, rfl⟩ hO v hv c F hF
    obtain ⟨hFs, -, U, hU, hxU, hMU⟩ := hF
    have hsum : ∀ τ : ℝ, ∑ j, (x.2.2.1 + τ • v) j = 1 := fun τ => by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, (mem_simplexDirection _).1 hv, x.2.2.2]
    let γ : ℝ → Ambient r 1 l := fun τ => x.toAmbient + τ • ((0, 0, v) : Ambient r 1 l)
    have hγ0 : γ 0 = x.toAmbient := by simp [γ]
    have hγ : HasDerivAt γ ((0, 0, v) : Ambient r 1 l) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, v) : Ambient r 1 l)).const_add
        x.toAmbient
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), γ τ ∈ O₁ ∧ γ τ ∈ U :=
      hγ.continuousAt.eventually ((hγ0.symm ▸ (hO₁.mem_nhds hO)) : O₁ ∈ 𝓝 (γ 0)) |>.and
        (hγ.continuousAt.eventually ((hγ0.symm ▸ hU.mem_nhds hxU) : U ∈ 𝓝 (γ 0)))
    have hbase : x.2.1 0 < a + ε x.2.2 ∨ b - ε x.2.2 < x.2.1 0 := by
      simpa [O₁, Total.toAmbient, simplexPoint_val] using hO
    have hev' : ∀ᶠ τ in 𝓝 (0 : ℝ), (x.2.1 0 < a + ε x.2.2 → x.2.1 0 < a + ε ⟨_, hsum τ⟩) ∧
        (b - ε x.2.2 < x.2.1 0 → b - ε ⟨_, hsum τ⟩ < x.2.1 0) := by
      have hl : Continuous fun τ : ℝ => (⟨_, hsum τ⟩ : ExtSimplex l) :=
        Continuous.subtype_mk (by fun_prop) _
      have h0 : (⟨_, hsum 0⟩ : ExtSimplex l) = x.2.2 := Subtype.ext (by simp)
      refine Filter.Eventually.and ?_ ?_
      · by_cases h : x.2.1 0 < a + ε x.2.2
        · refine ((continuous_const.add (hεc.comp hl)).continuousAt.eventually
            (Ioi_mem_nhds (show x.2.1 0 < a + ε ⟨_, hsum 0⟩ by rw [h0]; exact h))).mono
            fun τ hτ _ => hτ
        · exact Eventually.of_forall fun τ h' => absurd h' h
      · by_cases h : b - ε x.2.2 < x.2.1 0
        · refine ((continuous_const.sub (hεc.comp hl)).continuousAt.eventually
            (Iio_mem_nhds (show b - ε ⟨_, hsum 0⟩ < x.2.1 0 by rw [h0]; exact h))).mono
            fun τ hτ _ => hτ
        · exact Eventually.of_forall fun τ h' => absurd h' h
    have hzero : (fun τ => F (γ τ)) =ᶠ[𝓝 0] fun _ => (0 : Fin c → ℝ) := by
      filter_upwards [hev, hev'] with τ ⟨_, hU'⟩ ⟨hl, hr⟩
      have hmem : ((x.1, x.2.1, ⟨_, hsum τ⟩) : Total r 1 l) ∈ M := by
        rcases hbase with h | h
        · exact (hprod x hx _).1 h (hl h)
        · exact (hprod x hx _).2 h (hr h)
      have he : γ τ = Total.toAmbient ((x.1, x.2.1, ⟨_, hsum τ⟩) : Total r 1 l) := by
        simp [γ, Total.toAmbient]
      exact ((Set.ext_iff.1 hMU (γ τ)).1 ⟨he ▸ mem_image_of_mem _ hmem, hU'⟩).1
    have h1 := (hFs.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    have h2 := (hasDerivAt_const (0 : ℝ) (0 : Fin c → ℝ)).congr_of_eventuallyEq hzero
    rw [hγ0] at h1
    exact h1.unique h2
  obtain ⟨L, hL, hLt⟩ := exists_contDiffOn_forall_mem_convex isOpen_univ ht fun e _ => by
    by_cases heM : e ∈ M'
    case neg =>
      exact ⟨0, M'ᶜ, (isClosed_image_toAmbient hM).isOpen_compl, heM, contDiffOn_const,
        fun y hy _ hyM => absurd hyM hy⟩
    by_cases hec : e ∈ nearLevels r a b ε
    · refine ⟨fun _ => (ContinuousLinearMap.inr ℝ (Fin r → ℝ)
        ((Fin 1 → ℝ) × (Fin (l + 1) → ℝ))).comp
          ((ContinuousLinearMap.inr ℝ (Fin 1 → ℝ) (Fin (l + 1) → ℝ)).comp π), O₁, hO₁, ?_,
        contDiffOn_const, fun y hy _ hyM v hv => ?_⟩
      · rcases hec with h | h
        · exact Or.inl (by linarith [hε (simplexPoint e.2.2)])
        · exact Or.inr (by linarith [hε (simplexPoint e.2.2)])
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hπv v hv]
        exact ⟨hhor y hyM hy v hv, trivial, fun _ => trivial⟩
    · obtain ⟨x, hx, rfl⟩ := heM
      have hsimp : ∀ y ∈ M', ∀ w, IsTangent M' y w → w.2.2 ∈ simplexDirection l := by
        rintro _ ⟨y, hy, rfl⟩ w hw
        obtain ⟨-, c, F, -, hF, hle, -⟩ := hM.submersion y hy
        exact hle w (hw c F hF)
      obtain ⟨L, U, hU, hxU, hLs, hL⟩ := IsSubmersiveOnAt.exists_tangent_lift
        (P := LinearMap.toContinuousLinearMap (simplexProj r 1 l)) (W := fun _ => π)
        (hM.submersion x hx) (fun y hy w hw => hsimp y hy w hw)
        (Eventually.of_forall fun _ => contDiffAt_const) (fun _ v => hπ v)
      exact ⟨L, U ∩ (nearLevels r a b ε)ᶜ, hU.inter hnear.isOpen_compl, ⟨hxU, hec⟩,
        hLs.mono inter_subset_left, fun y hy _ hyM v hv => ⟨(hL y hy.1 hyM v).1,
          (hL y hy.1 hyM v).2.trans (hπv v hv), fun hn => absurd hn hy.2⟩⟩
  exact ⟨L, hL, fun e he => hLt e trivial he⟩

/-- **A connection that transports the part between the levels along straight lines and leaves it in
place near the levels.** -/
theorem exists_collarConnection (hM : IsFamily d univ M) (hεc : Continuous ε)
    (hε : ∀ s, 0 < ε s) (hprod : IsConstantNear M a b ε) :
    ∃ L : Ambient r 1 l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r 1 l, ContDiffOn ℝ ∞ L univ ∧
      (∀ x ∈ M, x.2.1 0 ∈ Icc a b → ∀ s : ExtSimplex l, ∃ γ,
        γ 0 = x.toAmbient ∧ LineTransport.IsCurve univ L (s.1 - x.2.2.1) γ ∧
          ∃ y ∈ M, y.2.1 0 ∈ Icc a b ∧ y.2.2 = s ∧ γ 1 = y.toAmbient) ∧
      ∀ x ∈ M, ∀ s : ExtSimplex l,
        ((∀ τ ∈ Icc (0 : ℝ) 1,
            x.2.1 0 ≤ a + ε (simplexPoint (x.2.2.1 + τ • (s.1 - x.2.2.1))) / 2) ∨
          ∀ τ ∈ Icc (0 : ℝ) 1,
            b - ε (simplexPoint (x.2.2.1 + τ • (s.1 - x.2.2.1))) / 2 ≤ x.2.1 0) →
        LineTransport.endPoint univ L x.toAmbient (s.1 - x.2.2.1) = (x.1, x.2.1, s.1) := by
  obtain ⟨L, hL, hLM⟩ := exists_horizontalLift hM hεc hε hprod
  refine ⟨L, hL, fun x hx hxI s => ?_, fun x hx s hnear => ?_⟩
  swap
  · -- near the levels the horizontal line is the curve
    set v : Fin (l + 1) → ℝ := s.1 - x.2.2.1 with hv
    have hvd : v ∈ simplexDirection l := by
      simp [hv, mem_simplexDirection, Finset.sum_sub_distrib, s.2, x.2.2.2]
    have hsum : ∀ τ : ℝ, ∑ j, (x.2.2.1 + τ • v) j = 1 := fun τ => by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, (mem_simplexDirection _).1 hvd, x.2.2.2]
    have hsp : ∀ τ, simplexPoint (x.2.2.1 + τ • v) = ⟨_, hsum τ⟩ := fun τ =>
      simplexPoint_val ⟨_, hsum τ⟩
    have h0 : (⟨_, hsum 0⟩ : ExtSimplex l) = x.2.2 := Subtype.ext (by simp)
    have hγ : LineTransport.IsCurve univ L v
        fun τ => x.toAmbient + τ • ((0, 0, v) : Ambient r 1 l) := by
      intro τ hτ
      have he : x.toAmbient + τ • ((0, 0, v) : Ambient r 1 l) =
          Total.toAmbient ((x.1, x.2.1, ⟨_, hsum τ⟩) : Total r 1 l) := by
        simp [Total.toAmbient]
      have hmem : ((x.1, x.2.1, ⟨_, hsum τ⟩) : Total r 1 l) ∈ M := by
        rcases hnear with h | h
        · have h1 := h 0 (left_mem_Icc.2 zero_le_one)
          have h2 := h τ hτ
          rw [hsp, h0] at h1
          rw [hsp] at h2
          exact (hprod x hx _).1 (by linarith [hε x.2.2]) (by linarith [hε ⟨_, hsum τ⟩])
        · have h1 := h 0 (left_mem_Icc.2 zero_le_one)
          have h2 := h τ hτ
          rw [hsp, h0] at h1
          rw [hsp] at h2
          exact (hprod x hx _).2 (by linarith [hε x.2.2]) (by linarith [hε ⟨_, hsum τ⟩])
      have hn : Total.toAmbient ((x.1, x.2.1, ⟨_, hsum τ⟩) : Total r 1 l) ∈
          nearLevels r a b ε := by
        rcases hnear with h | h
        · exact Or.inl (h τ hτ)
        · exact Or.inr (h τ hτ)
      refine ⟨trivial, ?_⟩
      show HasDerivAt _ (L (x.toAmbient + τ • ((0, 0, v) : Ambient r 1 l)) v) τ
      rw [he, (hLM _ (mem_image_of_mem _ hmem) v hvd).2.2 hn]
      simpa using ((hasDerivAt_id τ).smul_const ((0, 0, v) : Ambient r 1 l)).const_add x.toAmbient
    rw [LineTransport.endPoint_eq isOpen_univ hL hγ (by simp)]
    simp [Total.toAmbient, hv]
  set v : Fin (l + 1) → ℝ := s.1 - x.2.2.1 with hvdef
  have hv : v ∈ simplexDirection l := by
    simp [hvdef, mem_simplexDirection, Finset.sum_sub_distrib, s.2, x.2.2.2]
  have hsum : ∀ τ : ℝ, ∑ j, (x.2.2.1 + τ • v) j = 1 := fun τ => by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, (mem_simplexDirection _).1 hv, x.2.2.2]
  let line : ℝ → ExtSimplex l := fun τ => ⟨x.2.2.1 + τ • v, hsum τ⟩
  have hline : Continuous line := Continuous.subtype_mk (by fun_prop) _
  let Q : Set ((Fin 1 → ℝ) × ExtSimplex l) :=
    (fun p : ℝ × ℝ => (fun _ => p.1, line p.2)) '' (Icc a b ×ˢ Icc 0 1)
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_pi fun _ => continuous_fst).prodMk (hline.comp continuous_snd))
  let C : Set (Ambient r 1 l) := Total.toAmbient '' (M ∩ Prod.snd ⁻¹' Q)
  have hC : IsCompact C :=
    (hM.isCompact_inter Q (subset_univ _) hQ).image Total.continuous_toAmbient
  have hCmem : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ e ∈ Total.toAmbient '' M, e.2.2 = (line τ).1 →
      e.2.1 0 ∈ Icc a b → e ∈ C := by
    rintro τ hτ _ ⟨y, hy, rfl⟩ hs hI
    refine ⟨y, ⟨hy, (y.2.1 0, τ), ⟨hI, hτ⟩, ?_⟩, rfl⟩
    exact Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) (Subtype.ext hs.symm)
  obtain ⟨X, hXs, hXc, hX0, N, hN, hKN, hNO, hX⟩ :=
    LineTransport.exists_field isOpen_univ hL hC (subset_univ _) v
  obtain ⟨Θ, hΘs, h0, hΘ, -⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  let p₀ : Ambient r 1 l × (Fin (l + 1) → ℝ) := (x.toAmbient, v)
  have hsnd : ∀ τ, (Θ τ p₀).2 = v := fun τ => by
    have hd : ∀ t, HasDerivAt (fun t => (Θ t p₀).2) 0 t := fun t => by
      simpa [hX0, Function.comp_def] using
        (ContinuousLinearMap.snd ℝ (Ambient r 1 l)
          (Fin (l + 1) → ℝ)).hasFDerivAt.comp_hasDerivAt t (hΘ t p₀)
    simpa [h0, p₀] using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) τ 0
  let γ : ℝ → Ambient r 1 l := fun τ => (Θ τ p₀).1
  have hγc : Continuous γ :=
    continuous_fst.comp (hΘs.continuous.comp (continuous_id.prodMk continuous_const))
  have hγd : ∀ τ, (γ τ, v) ∈ N → HasDerivAt γ (L (γ τ) v) τ := fun τ hτ => by
    have h := (ContinuousLinearMap.fst ℝ (Ambient r 1 l)
      (Fin (l + 1) → ℝ)).hasFDerivAt.comp_hasDerivAt τ (hΘ τ p₀)
    have e : Θ τ p₀ = (γ τ, v) := Prod.ext rfl (hsnd τ)
    rw [e, hX _ hτ] at h
    exact h
  have hγ0 : γ 0 = x.toAmbient := by simp [γ, h0, p₀]
  let A : Set ℝ := {τ | γ τ ∈ C ∧ (γ τ).2.2 = x.2.2.1 + τ • v ∧ (γ τ).2.1 0 ∈ Icc a b}
  have hA0 : (0 : ℝ) ∈ A := by
    have hs : (γ 0).2.2 = x.2.2.1 + (0 : ℝ) • v := by simp [hγ0, Total.toAmbient]
    have hI : (γ 0).2.1 0 ∈ Icc a b := by rw [hγ0]; exact hxI
    exact ⟨hCmem 0 (left_mem_Icc.2 zero_le_one) _ (hγ0 ▸ mem_image_of_mem _ hx) hs hI, hs, hI⟩
  have hγt : Continuous fun τ => (γ τ).2.1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp (continuous_snd.comp hγc))
  have hAc : IsClosed A :=
    (hC.isClosed.preimage hγc).inter ((isClosed_eq (continuous_snd.comp (continuous_snd.comp hγc))
      (by fun_prop)).inter (isClosed_Icc.preimage hγt))
  have hall : Icc (0 : ℝ) 1 ⊆ A := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hAc.inter isClosed_Icc) hA0 ?_
    rintro τ ⟨⟨hτC, hτs, hτI⟩, hτ⟩
    have hτN : (γ τ, v) ∈ N := hKN ⟨hτC, rfl⟩
    have hτM : γ τ ∈ Total.toAmbient '' M := image_mono inter_subset_left hτC
    have hevN : ∀ᶠ t in 𝓝 τ, (γ t, v) ∈ N :=
      (hγc.prodMk continuous_const).continuousAt.preimage_mem_nhds (hN.mem_nhds hτN)
    have hmem : ∀ᶠ t in 𝓝[≥] τ, γ t ∈ Total.toAmbient '' M := by
      obtain ⟨y, hy, hyγ⟩ := hτM
      obtain ⟨-, c', F, -, hF, -, -⟩ := hM.submersion y hy
      rw [hyγ] at hF
      refine hF.eventually_mem_of_hasDerivAt (X := fun e => L e v) ⟨y, hy, hyγ⟩ ?_ ?_
        (hevN.mono hγd)
      · exact ((hL.contDiffAt univ_mem).clm_apply contDiffAt_const).of_le (by simp)
      · exact Eventually.of_forall fun e he => (hLM e he v hv).1
    obtain ⟨b', hb', hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (hmem.and (hevN.filter_mono nhdsWithin_le_nhds))
    have hderiv : ∀ t ∈ Icc τ b', HasDerivAt γ (L (γ t) v) t ∧ (L (γ t) v).2.2 = v :=
      fun t ht => ⟨hγd t (hsub ht).2, (hLM _ (hsub ht).1 v hv).2.1⟩
    have hs : ∀ t ∈ Icc τ b', (γ t).2.2 = x.2.2.1 + t • v := fun t ht => by
      have h := constant_of_has_deriv_right_zero
        (f := fun t => (γ t).2.2 - (x.2.2.1 + t • v)) (a := τ) (b := b')
        (Continuous.continuousOn (by fun_prop))
        (fun t ht => by
          have hd := ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ (Fin r → ℝ)
            ((Fin 1 → ℝ) × (Fin (l + 1) → ℝ)))).hasFDerivAt.comp_hasDerivAt t
            (hderiv t (Ico_subset_Icc_self ht)).1
          have hd' : HasDerivAt (fun t => (γ t).2.2) v t := by
            simpa [Function.comp_def, (hderiv t (Ico_subset_Icc_self ht)).2] using hd
          exact ((hd'.sub (((hasDerivAt_id t).smul_const v).const_add x.2.2.1)).congr_deriv
            (by simp)).hasDerivWithinAt) t ht
      rwa [hτs, sub_self, sub_eq_zero] at h
    have hb1 : ∀ᶠ t in 𝓝[≥] τ, t ∈ Icc τ b' ∧ t ∈ Icc (0 : ℝ) 1 :=
      Filter.Eventually.and (Icc_mem_nhdsGE hb') (by
        filter_upwards [Icc_mem_nhdsGE hτ.2] with t ht using ⟨hτ.1.trans ht.1, ht.2⟩)
    have hI : ∀ᶠ t in 𝓝[≥] τ, (γ t).2.1 0 ∈ Icc a b := by
      by_cases hin : (γ τ).2.1 0 ∈ Ioo a b
      · exact ((hγt.continuousAt.eventually (isOpen_Ioo.mem_nhds hin)).filter_mono
          nhdsWithin_le_nhds).mono fun t ht => Ioo_subset_Icc_self ht
      have hcl : ∀ᶠ t in 𝓝 τ, γ t ∈ nearLevels r a b ε := by
        have hec : Continuous fun t => ε (simplexPoint (γ t).2.2) :=
          hεc.comp (continuous_simplexPoint.comp (continuous_snd.comp (continuous_snd.comp hγc)))
        rcases lt_or_ge a ((γ τ).2.1 0) with hlt | hge
        · have heb : (γ τ).2.1 0 = b :=
            le_antisymm hτI.2 (le_of_not_gt fun h => hin ⟨hlt, h⟩)
          have : ∀ᶠ t in 𝓝 τ, b - ε (simplexPoint (γ t).2.2) / 2 < (γ t).2.1 0 :=
            (continuous_const.sub (hec.div_const 2)).continuousAt.eventually_lt hγt.continuousAt
              (by simp only [Pi.sub_apply, heb]; linarith [hε (simplexPoint (γ τ).2.2)])
          exact this.mono fun t ht => Or.inr ht.le
        · have : ∀ᶠ t in 𝓝 τ, (γ t).2.1 0 < a + ε (simplexPoint (γ t).2.2) / 2 :=
            hγt.continuousAt.eventually_lt (continuous_const.add (hec.div_const 2)).continuousAt
              (by linarith [hε (simplexPoint (γ τ).2.2)])
          exact this.mono fun t ht => Or.inl ht.le
      obtain ⟨b'', hb'', hsub'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
        (Filter.Eventually.and (Icc_mem_nhdsGE hb') (hcl.filter_mono nhdsWithin_le_nhds))
      filter_upwards [Icc_mem_nhdsGE hb''] with t ht
      have hd : ∀ t ∈ Icc τ b'', HasDerivAt (fun t => (γ t).2.1 0) 0 t := fun t ht => by
        have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ (Fin r → ℝ)
            ((Fin 1 → ℝ) × (Fin (l + 1) → ℝ))))).hasFDerivAt.comp_hasDerivAt t
          (hderiv t (hsub' ht).1).1
        simpa [Function.comp_def, (hLM _ (hsub (hsub' ht).1).1 v hv).2.2 (hsub' ht).2] using hd
      have := constant_of_has_deriv_right_zero (f := fun t => (γ t).2.1 0)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) t ht
      exact this ▸ hτI
    have hgt : ∀ᶠ t in 𝓝[≥] τ, t ∈ A ∩ Icc 0 1 := by
      filter_upwards [hb1, hI] with t ⟨htb, ht⟩ htI
      exact ⟨⟨hCmem t ht _ (hsub htb).1 (hs t htb) htI, hs t htb, htI⟩, ht⟩
    exact nhdsWithin_mono _ Ioi_subset_Ici_self (hgt.mono fun t ht => ht.1)
  obtain ⟨⟨y, ⟨hy, -⟩, hye⟩, hys, hyI⟩ := hall (right_mem_Icc.2 zero_le_one)
  refine ⟨γ, hγ0, fun τ hτ => ⟨trivial, hγd τ (hKN ⟨(hall hτ).1, rfl⟩)⟩, y, hy, ?_, ?_, hye.symm⟩
  · rw [← hye] at hyI
    exact hyI
  · refine Subtype.ext ?_
    rw [← hye] at hys
    simpa [Total.toAmbient, hvdef] using hys

end StableMappingClass.Classifying
