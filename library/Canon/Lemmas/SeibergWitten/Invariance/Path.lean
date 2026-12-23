/-
The path of data joining two suitable perturbations, without reducible zeros.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.Path
import Canon.Lemmas.SeibergWitten.Invariance.Family
import Canon.Lemmas.SeibergWitten.Invariance.WallPath

/-!
# The path of data and the absence of reducible zeros

Two perturbations off the wall, for two frames of which the second has positive definite matrix in
the first and for fields of one direction, are the ends of a path of frames, fields and
perturbations which stays off the wall.  A zero of the family of such a path in the slice has a
spinor part, so the phases move it.

## Main results

* `SeibergWitten.exists_pathData_of_perturbationPath`, `SeibergWitten.exists_pathData`: the path.
* `SeibergWitten.PathData.phase_ne_zero`: no zero is fixed by the phases.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- **The path of data** from `(e, u, η₀)` to `(e₁, u₁, η₁)` over a path of perturbations off the
wall. -/
theorem exists_pathData_of_perturbationPath (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {e₁ : Fin 3 → (x : M) → TangentSpace I x}
    (he₁ : IsLocalFrameOn I E ∞ e₁ univ) (hpos : ∀ x, (frameMatrix he e₁ x).PosDef)
    {u₁ : (x : M) → TangentSpace I x}
    (hu₁ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u₁ x⟩ : TangentBundle I M)))
    (hu₁0 : ∀ x, u₁ x ≠ 0) (hdir : direction he₁ u₁ = direction he u) {k : ℕ}
    {η₀ η₁ ζ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ closedTwoForms he k) (h₁ : η₁ ∈ closedTwoForms he k)
    (hζ : ζ ∈ closedTwoForms he k)
    (hpath : ∀ t : ℝ,
      (1 - t) • η₀ + t • η₁ + (t * (1 - t)) • ζ ∈ restrictedPerturbations he u k) :
    ∃ P : PathData he u,
      (∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        fun p : ℝ × M => frameMatrix he (P.frame p.1) p.2 i j) ∧
      (∀ t x, (frameMatrix he (P.frame t) x).PosDef) ∧
      (∀ t, P.pert t ∈ restrictedPerturbations (P.isFrame t) (P.field t) k) ∧
      P.frame 0 = e ∧ P.field 0 = u ∧ P.pert 0 = η₀ ∧
      P.frame 1 = e₁ ∧ P.field 1 = u₁ ∧ P.pert 1 = η₁ := by
  classical
  obtain ⟨f, hf, v, hfs, hfpos, hv, hf0, hf1⟩ := exists_framePath he he₁ hpos hu hu0
  -- the fields, with the given ones at the ends
  set field : ℝ → (x : M) → TangentSpace I x := fun t =>
    if t = 0 then u else if t = 1 then u₁ else v t with hfield
  have hf0' : field 0 = u := if_pos rfl
  have hf1' : field 1 = u₁ := by simp [hfield]
  have hmove : ∀ (f' : Fin 3 → (x : M) → TangentSpace I x) (hf' : IsLocalFrameOn I E ∞ f' univ)
      (e' : Fin 3 → (x : M) → TangentSpace I x) (he' : IsLocalFrameOn I E ∞ e' univ)
      (w : (x : M) → TangentSpace I x), f' = e' → direction hf' w = direction he' w := by
    rintro f' hf' e' he' w rfl
    rfl
  have hreg : ∀ t, (ContMDiff I I.tangent ∞ (fun x => (⟨x, field t x⟩ : TangentBundle I M)) ∧
      ∀ x, field t x ≠ 0) ∧ direction (hf t) (field t) = direction he u := fun t => by
    rcases eq_or_ne t 0 with rfl | h0
    · rw [hf0', hmove _ (hf 0) _ he u hf0]
      exact ⟨⟨hu, hu0⟩, rfl⟩
    rcases eq_or_ne t 1 with rfl | h1
    · rw [hf1', hmove _ (hf 1) _ he₁ u₁ hf1]
      exact ⟨⟨hu₁, hu₁0⟩, hdir⟩
    simp only [hfield, if_neg h0, if_neg h1]
    exact ⟨⟨(hv t).1, (hv t).2.1⟩, (hv t).2.2⟩
  -- the perturbations
  have hm : ∀ {η}, η ∈ closedTwoForms he k →
      MemLp (fun x => (fun i : Fin 3 => η x ![e (i + 1) x, e (i + 2) x] : Fin 3 → ℝ)) 2
        (frameVolume e) := fun hη => memLp_pi_iff.2 fun i => (hη.1 _ _).memLp
  obtain ⟨A, hA⟩ := exists_monopoleConstLp he hu hu0 0 (by
    have := isFiniteMeasure_frameVolume he
    exact memLp_const 0)
  let ι : Lp (Fin 3 → ℝ) 2 (frameVolume e) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e) :=
    (-ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)).compLpL 2 (frameVolume e)
  let const : ℝ → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e) := fun t =>
    A + ι ((1 - t) • (hm h₀).toLp + t • (hm h₁).toLp + (t * (1 - t)) • (hm hζ).toLp)
  have hconst : ∀ t, ⇑(const t) =ᵐ[frameVolume e] fun x =>
      seibergWittenAt he u ((1 - t) • η₀ + t • η₁ + (t * (1 - t)) • ζ) x 0 := fun t => by
    filter_upwards [Lp.coeFn_add A (ι ((1 - t) • (hm h₀).toLp + t • (hm h₁).toLp +
        (t * (1 - t)) • (hm hζ).toLp)),
      ContinuousLinearMap.coeFn_compLpL (-ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ))
        ((1 - t) • (hm h₀).toLp + t • (hm h₁).toLp + (t * (1 - t)) • (hm hζ).toLp),
      hA, Lp.coeFn_add ((1 - t) • (hm h₀).toLp + t • (hm h₁).toLp)
        ((t * (1 - t)) • (hm hζ).toLp),
      Lp.coeFn_add ((1 - t) • (hm h₀).toLp) (t • (hm h₁).toLp),
      Lp.coeFn_smul (1 - t) (hm h₀).toLp, Lp.coeFn_smul t (hm h₁).toLp,
      Lp.coeFn_smul (t * (1 - t)) (hm hζ).toLp, (hm h₀).coeFn_toLp, (hm h₁).coeFn_toLp,
      (hm hζ).coeFn_toLp] with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    rw [show const t x = _ from a1, Pi.add_apply, show (ι _) x = _ from a2, a3, a4, Pi.add_apply,
      a5, Pi.add_apply, a6, a7, a8, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, a9, a10, a11,
      seibergWittenAt_zero, seibergWittenAt_zero]
    refine Prod.ext (by simp) (funext fun i => ?_)
    simp
    ring
  obtain ⟨L, Q, ⟨hL, hQ⟩, hLe, hQe, hiff⟩ := exists_monopoleFamily he hf hE
    (fun t x => (hfpos t x).det_pos) hfs hu hu0 (fun t => (hreg t).2)
  refine ⟨{
    frame := f
    isFrame := hf
    det_pos := fun t x => (hfpos t x).det_pos
    field := field
    field_regular := fun t => (hreg t).1
    base_regular := ⟨hu, hu0⟩
    direction_eq := fun t => (hreg t).2
    pert := fun t => (1 - t) • η₀ + t • η₁ + (t * (1 - t)) • ζ
    closed := fun t w hw => ((hpath t).1.2 w hw (HasCompactSupport.of_compactSpace _)).2
    const := const
    lin := L
    quad := Q
    contDiff_const := contDiff_const.add (ι.contDiff.comp
      ((((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)).add
          ((contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const)))
    contDiff_lin := hL
    contDiff_quad := hQ
    const_eq := hconst
    lin_eq := hLe
    quad_eq := hQe
    monopole_iff := fun t c c' hc' => (hiff t _ _ (hconst t) c c' hc').2 },
    hfs, hfpos, fun t => ?_, hf0, hf0', ?_, hf1, hf1', ?_⟩
  · show _ ∈ restrictedPerturbations (hf t) (field t) k
    rw [restrictedPerturbations_eq_of_direction_eq he (hf t) (hreg t).2]
    exact hpath t
  · show (1 - (0 : ℝ)) • η₀ + (0 : ℝ) • η₁ + ((0 : ℝ) * (1 - 0)) • ζ = η₀
    simp
  · show (1 - (1 : ℝ)) • η₀ + (1 : ℝ) • η₁ + ((1 : ℝ) * (1 - 1)) • ζ = η₁
    simp

section Betti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- **The path of data** joining two perturbations off the wall when `b₁ ≥ 2`. -/
theorem exists_pathData (hE : finrank ℝ E = 3) (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {e₁ : Fin 3 → (x : M) → TangentSpace I x}
    (he₁ : IsLocalFrameOn I E ∞ e₁ univ) (hpos : ∀ x, (frameMatrix he e₁ x).PosDef)
    {u₁ : (x : M) → TangentSpace I x}
    (hu₁ : ContMDiff I I.tangent ∞ (fun x => (⟨x, u₁ x⟩ : TangentBundle I M)))
    (hu₁0 : ∀ x, u₁ x ≠ 0) (hdir : direction he₁ u₁ = direction he u) {k : ℕ}
    {η₀ η₁ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ restrictedPerturbations he u k) (h₁ : η₁ ∈ restrictedPerturbations he₁ u₁ k) :
    ∃ P : PathData he u,
      (∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        fun p : ℝ × M => frameMatrix he (P.frame p.1) p.2 i j) ∧
      (∀ t x, (frameMatrix he (P.frame t) x).PosDef) ∧
      (∀ t, P.pert t ∈ restrictedPerturbations (P.isFrame t) (P.field t) k) ∧
      P.frame 0 = e ∧ P.field 0 = u ∧ P.pert 0 = η₀ ∧
      P.frame 1 = e₁ ∧ P.field 1 = u₁ ∧ P.pert 1 = η₁ := by
  rw [restrictedPerturbations_eq_of_direction_eq he he₁ hdir] at h₁
  obtain ⟨ζ, hζ, hpath⟩ := exists_perturbationPath he hu hu0 hb h₀ h₁
  exact exists_pathData_of_perturbationPath hE he hu hu0 he₁ hpos hu₁ hu₁0 hdir h₀.1 h₁.1 hζ hpath

end Betti

/-- **No zero of the family off the wall is fixed by the phases.** -/
theorem PathData.phase_ne_zero {he : IsLocalFrameOn I E ∞ e univ} (P : PathData he u) (hE : finrank ℝ E = 3)
    {J : sliceTarget he →L[ℝ] sliceTarget he}
    (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
    {z : ℝ × coclosedSlice he} {k : ℕ}
    (hP : P.pert z.1 ∈ restrictedPerturbations (P.isFrame z.1) (P.field z.1) k)
    (hz : P.family z = 0) : J (sliceIncl he z.2) ≠ 0 := by
  intro h0
  have hψ : ∀ᵐ x ∂frameVolume e, (z.2.1.1 x).1.1 = 0 := by
    have h1 : ⇑(J (sliceIncl he z.2) : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] 0 := by
      rw [h0]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [h1, hJ (sliceIncl he z.2), coeFn_sliceValue he z.2] with x a1 a2 a3
    rw [a1, coe_sliceIncl, a3, phaseAt_tripleEquiv, Pi.zero_apply, eq_comm,
      EmbeddingLike.map_eq_zero_iff] at a2
    have h2 : (z.2.1.1 x).1.1 * imQ (direction he u x) = 0 := by
      simpa [spinorSMul_I] using congrArg Prod.fst a2
    refine (mul_eq_zero.1 h2).resolve_right fun h3 => ?_
    have h4 := sum_direction_sq he u (P.base_regular.2 x)
    have h5 : ∀ i, direction he u x i = 0 := fun i => by
      fin_cases i
      · simpa [imQ_imI] using congrArg (fun q : ℍ[ℝ] => q.imI) h3
      · simpa [imQ_imJ] using congrArg (fun q : ℍ[ℝ] => q.imJ) h3
      · simpa [imQ_imK] using congrArg (fun q : ℍ[ℝ] => q.imK) h3
    simp [h5] at h4
  obtain ⟨T, hT⟩ := exists_configurationTransport he (P.isFrame z.1)
  have hmono := (P.family_eq_zero_iff_isMonopole hE (hT z.2.1)).1 hz
  obtain ⟨π, hπ⟩ := exists_jetComp (P.isFrame z.1)
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  refine hP.2 ⟨π (T z.2.1), ?_⟩
  filter_upwards [hmono, hT z.2.1, hπ (T z.2.1),
    (frameVolume_absolutelyContinuous_of_frames he (P.isFrame z.1)).ae_le hψ]
    with x b1 b2 b3 b4 i
  have hq : ((T z.2.1).1 x).1.1 = 0 := by
    rw [b2]
    simpa [transportJet] using b4
  have h1 := congrFun (congrArg Prod.snd b1) i
  simp only [seibergWittenAt, hq, Prod.snd_zero, Pi.zero_apply] at h1
  rw [b3]
  simp [quadratic, spinorInner, clifford] at h1 ⊢
  linarith

end SeibergWitten
