/-
A slice for conjugation at a representation of a surface group in a compact group of matrices.
-/
import Canon.Lemmas.WittenVolume.RightDeriv
import Canon.Lemmas.WittenVolume.SliceFrame
import Canon.Lemmas.WittenVolume.SliceSplit

/-!
# The slice chart

Near a tuple of a compact group whose relator is `1` and whose adjoint matrices fix no vector,
every tuple is, in one and only one way, the conjugate by `exp ξ` of a tuple `τ (u, w)` of a
slice, with relator `exp w`.  In exponential coordinates the density of this chart at `ξ = 0`,
`w = 0` is the square root of the determinant of the cup product pairing of the tangent vectors
of `u ↦ τ (u, 0)`.

## Main statements

* `WittenVolume.exists_sliceChart`: the chart.
-/

open Filter Topology MeasureTheory NormedSpace Matrix
open scoped ContDiff

namespace WittenVolume

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : G →* 𝔸} (hι : Continuous ι) (hinj : Function.Injective ι)
  {𝔤 : Submodule ℝ 𝔸} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  {ν : Type*} [Fintype ν] [DecidableEq ν] (bs : Module.Basis ν ℝ 𝔤)
  {ec : (ν → ℝ) → G} (hec : ∀ w, ι (ec w) = exp (ofCoordCLM bs w))

omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [DecidableEq ν] in
/-- The coordinates embed the space of coordinates into the algebra. -/
theorem ofCoordCLM_injective : Function.Injective (ofCoordCLM bs) :=
  fun _ _ h => bs.equivFun.symm.injective (Subtype.ext h)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ν] in
include hinj hec in
/-- The inverse of an exponential is the exponential of the opposite. -/
theorem map_expCoord_inv (w : ν → ℝ) : ι (ec w)⁻¹ = exp (-(ofCoordCLM bs w)) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have h : ι (ec w) * ι (ec (-w)) = ι 1 := by
    rw [hec, hec, map_neg, exp_mul_exp_neg, map_one]
  rw [← map_mul] at h
  rw [inv_eq_of_mul_eq_one_right (hinj h), hec, map_neg]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ν] in
include hec in
/-- The derivative of the exponential at `0`, read on the right, is the identity. -/
theorem hasRightDeriv_expCoord :
    HasRightDeriv ι ec ((ofCoordCLM bs).comp (ContinuousLinearMap.id ℝ (ν → ℝ))) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have h0 : ι (ec 0) = 1 := by rw [hec, map_zero, exp_zero]
  have h₁ : HasFDerivAt (fun w => exp (ofCoordCLM bs w)) (ofCoordCLM bs) 0 := by
    have h := (show HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (ofCoordCLM bs 0) by
      rw [map_zero]; exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt).comp
      (0 : ν → ℝ) (ofCoordCLM bs).hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
  refine (h₁.congr_of_eventuallyEq (Eventually.of_forall fun w => hec w)).congr_fderiv ?_
  ext w
  simp [h0]

variable (ι) in
omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Right derivatives compose with maps that fix `0`. -/
theorem HasRightDeriv.comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : F → G} {k : E → F} {Φ : F →L[ℝ] 𝔸}
    {K : E →L[ℝ] F} (hh : HasRightDeriv ι h Φ) (hk : HasFDerivAt k K 0) (hk0 : k 0 = 0) :
    HasRightDeriv ι (fun v => h (k v)) (Φ.comp K) := by
  show HasFDerivAt (fun v => ι (h (k v))) _ 0
  simp only [hk0]
  have h' : HasFDerivAt (fun v => ι (h v))
      (((ContinuousLinearMap.mul ℝ 𝔸).flip (ι (h 0))).comp Φ) (k 0) := by rw [hk0]; exact hh
  exact h'.comp (0 : E) hk

variable (ι) in
omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Right derivatives depend only on the germ. -/
theorem HasRightDeriv.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h k : E → G}
    {Φ : E →L[ℝ] 𝔸} (hh : HasRightDeriv ι h Φ) (he : k =ᶠ[𝓝 0] h) : HasRightDeriv ι k Φ := by
  show HasFDerivAt (fun v => ι (k v)) _ 0
  rw [he.self_of_nhds]
  exact hh.congr_of_eventuallyEq (he.mono fun v hv => congrArg ι hv)

variable {g : ℕ} (x₀ : Fin g × Fin 2 → G)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ν] in
include hinj hec in
/-- The relator in exponential coordinates is smooth. -/
theorem contDiff_relator_tupleChart (k : ℕ) :
    ContDiff ℝ ∞ fun v => ι (relator (tupleChart ec x₀ v) k) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have hx : ∀ j, ContDiff ℝ ∞ fun v => ι (tupleChart ec x₀ v j) := fun j => by
    simp only [tupleChart, map_mul, hec]
    exact ((contDiff_exp_ofCoord bs).comp (contDiff_apply ℝ (ν → ℝ) j)).mul contDiff_const
  have hx' : ∀ j, ContDiff ℝ ∞ fun v => ι (tupleChart ec x₀ v j)⁻¹ := fun j => by
    simp only [tupleChart, _root_.mul_inv_rev, map_mul, map_expCoord_inv hinj bs hec, ← map_neg]
    exact contDiff_const.mul ((contDiff_exp_ofCoord bs).comp (contDiff_apply ℝ (ν → ℝ) j).neg)
  induction k with
  | zero => simpa [relator_zero] using contDiff_const
  | succ k ih =>
    by_cases hk : k < g
    · simp only [show k + 1 = ((⟨k, hk⟩ : Fin g) : ℕ) + 1 from rfl, relator_succ, handle, map_mul]
      exact ih.mul (((hx _).mul (hx _)).mul (hx' _) |>.mul (hx' _))
    · have : ∀ x : Fin g × Fin 2 → G, relator x (k + 1) = relator x k := fun x => by
        rw [relator, relator, List.take_of_length_le (by simp; omega),
          List.take_of_length_le (by simp; omega)]
      simpa only [this] using ih

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (hO : ∀ p, adMatrix h𝔤 bs p * (adMatrix h𝔤 bs p)ᵀ = 1)

omit [IsTopologicalGroup G] in
include hι hinj h𝔤 hec hO in
/-- **The slice chart.** -/
theorem exists_sliceChart (e : (ν ⊕ κ) ⊕ ν ≃ (Fin g × Fin 2) × ν)
    (hrel : relator x₀ g = 1)
    (hd₀ : Function.Injective
      (SymplecticVolume.coboundary₀ fun j => adMatrix h𝔤 bs (x₀ j)).mulVec)
    {U₀ : Set (ν → ℝ)} (hU₀ : U₀ ∈ 𝓝 0) :
    ∃ (τ : (κ → ℝ) → (ν → ℝ) → Fin g × Fin 2 → G)
      (T : (ν → ℝ) × (κ → ℝ) × (ν → ℝ) → Fin g × Fin 2 → ν → ℝ)
      (D : Set ((ν → ℝ) × (κ → ℝ) × (ν → ℝ))),
      IsOpen D ∧ (0, 0, 0) ∈ D ∧ τ 0 0 = x₀ ∧ ContDiffOn ℝ ∞ T D ∧ Set.InjOn T D ∧
      (∀ s ⊆ D, IsOpen s → IsOpen (T '' s)) ∧ (∀ p ∈ D, ∀ i, T p i ∈ U₀) ∧
      (∀ p ∈ D, ∀ i, ec (T p i) * x₀ i = ec p.1 * τ p.2.1 p.2.2 i * (ec p.1)⁻¹) ∧
      (∀ p ∈ D, relator (τ p.2.1 p.2.2) g = ec p.2.2) ∧
      (∀ p ∈ D, ∀ i, ContDiffAt ℝ ∞ (fun q => ι (τ q.1 q.2 i)) p.2) ∧
      ∀ u, (0, u, 0) ∈ D → ∃ H : Matrix ((Fin g × Fin 2) × ν) κ ℝ,
        SymplecticVolume.coboundary₁ (fun j => adMatrix h𝔤 bs (τ u 0 j)) * H = 0 ∧
        (∀ i k, fderiv ℝ (fun u' => ι (τ u' 0 i)) u (Pi.single k 1) =
          ofCoordCLM bs (fun c => H (i, c) k) * ι (τ u 0 i)) ∧
        tupleDensity bs (T (0, u, 0)) *
            |((fderiv ℝ T (0, u, 0)).comp (coordSplit e).toContinuousLinearMap).det| =
          Real.sqrt |(Hᵀ * SymplecticVolume.cupMatrix (fun j => adMatrix h𝔤 bs (τ u 0 j)) *
            H).det| := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨O, U₁, lg, hOo, hO1, hU₁o, hU₁0, hlg, hleft, hright⟩ :=
    exists_smoothLog hι hinj h𝔤 bs hec
  have hec0 : ec 0 = 1 := hinj (by rw [hec, map_zero, exp_zero, map_one])
  have hlg1 : lg 1 = 0 := by simpa using (hleft 0 hU₁0).2
  have hlgd : HasFDerivAt lg (fderiv ℝ lg 1) 1 :=
    ((hlg.contDiffAt (hOo.mem_nhds hO1)).differentiableAt (by simp)).hasFDerivAt
  have hlgc : ∀ w, fderiv ℝ lg 1 (ofCoordCLM bs w) = w := by
    intro w
    have h₁ := hasRightDeriv_expCoord bs hec
    have h₂ : HasFDerivAt (fun w => lg (ι (ec w)))
        ((fderiv ℝ lg 1).comp (ofCoordCLM bs)) 0 := by
      have h : HasFDerivAt (fun w => ι (ec w)) (ofCoordCLM bs) 0 :=
        HasFDerivAt.congr_fderiv h₁ (by ext v; simp [hec0])
      exact (show HasFDerivAt lg (fderiv ℝ lg 1) (ι (ec 0)) by rwa [hec0, map_one]).comp
        (0 : ν → ℝ) h
    have h₃ : HasFDerivAt (fun w => lg (ι (ec w))) (ContinuousLinearMap.id ℝ (ν → ℝ)) 0 := by
      refine (hasFDerivAt_id (0 : ν → ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hU₁o.mem_nhds hU₁0] with v hv
      rw [hec, (hleft v hv).2]
      rfl
    exact congrArg (fun L => L w) (h₂.unique h₃)
  set a := fun j => adMatrix h𝔤 bs (x₀ j) with ha
  have haO : ∀ j, a j * (a j)ᵀ = 1 := fun j => hO _
  have hprel : SymplecticVolume.prefixProd a g = 1 := by
    rw [← adMatrix_relator h𝔤 bs hO x₀ le_rfl, hrel, adMatrix_one]
  obtain ⟨h, s, hh, hs, hdet⟩ := SymplecticVolume.exists_frame haO hprel hd₀ e
  set d₀ := SymplecticVolume.coboundary₀ a
  set d₁ := SymplecticVolume.coboundary₁ a
  set flat : (Fin g × Fin 2 → ν → ℝ) ≃ₗ[ℝ] ((Fin g × Fin 2) × ν → ℝ) :=
    (LinearEquiv.curry ℝ ℝ (Fin g × Fin 2) ν).symm with hflat
  have hflat_apply : ∀ v p, flat v p = v p.1 p.2 := fun v p => rfl
  set frameMap : Matrix ((Fin g × Fin 2) × ν) ν ℝ → Matrix ((Fin g × Fin 2) × ν) κ ℝ →
      Matrix ((Fin g × Fin 2) × ν) ν ℝ →
      (Fin g × Fin 2 → ν → ℝ) →ₗ[ℝ] (Fin g × Fin 2 → ν → ℝ) := fun D₀ D₁ D₂ =>
    flat.symm.toLinearMap ∘ₗ ((fromCols (fromCols D₀ D₁) D₂).submatrix id e.symm).mulVecLin ∘ₗ
      flat.toLinearMap with hframe
  have hframe_apply : ∀ D₀ D₁ D₂ v, flat (frameMap D₀ D₁ D₂ v) =
      D₀ *ᵥ (coordSplit e v).1 + D₁ *ᵥ (coordSplit e v).2.1 + D₂ *ᵥ (coordSplit e v).2.2 := by
    intro D₀ D₁ D₂ v
    funext p
    simp only [hframe, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      mulVecLin_apply, mulVec, dotProduct, submatrix_apply, id_eq, Pi.add_apply]
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, hflat_apply]
    rfl
  have hframe_det : ∀ D₀ D₁ D₂, LinearMap.det (frameMap D₀ D₁ D₂) =
      ((fromCols (fromCols D₀ D₁) D₂).submatrix id e.symm).det := by
    intro D₀ D₁ D₂
    have := LinearMap.det_conj
      ((fromCols (fromCols D₀ D₁) D₂).submatrix id e.symm).mulVecLin flat.symm
    rw [LinearEquiv.symm_symm] at this
    rw [hframe]
    exact this.trans (LinearMap.det_toLin' _)
  set Fr₀ := frameMap d₀ h s with hFr₀
  have hFr₀u : IsUnit (LinearMap.det Fr₀) := isUnit_iff_ne_zero.2 (by rwa [hframe_det])
  set FrV : (Fin g × Fin 2 → ν → ℝ) ≃L[ℝ] (Fin g × Fin 2 → ν → ℝ) :=
    (LinearMap.equivOfDetNeZero Fr₀ hFr₀u.ne_zero).toContinuousLinearEquiv with hFrV
  have hFrV_apply : ∀ v, FrV v = Fr₀ v := fun v => rfl
  set pr : (Fin g × Fin 2 → ν → ℝ) ≃L[ℝ] (ν → ℝ) × (κ → ℝ) × (ν → ℝ) :=
    FrV.symm.trans (coordSplit e) with hpr
  have hpr_snd : ∀ X, (pr X).2.2 = d₁ *ᵥ flat X := by
    intro X
    obtain ⟨v, rfl⟩ := FrV.surjective X
    rw [hFrV_apply, hFr₀, hframe_apply]
    simp only [mulVec_add, mulVec_mulVec, d₁, d₀,
      SymplecticVolume.coboundary₁_mul_coboundary₀ haO hprel,
      show SymplecticVolume.coboundary₁ a * h = 0 from hh,
      show SymplecticVolume.coboundary₁ a * s = 1 from hs, zero_mulVec, one_mulVec, zero_add]
    show (coordSplit e (FrV.symm (Fr₀ v))).2.2 = _
    rw [← hFrV_apply, FrV.symm_apply_apply]
  have hec_conj : ∀ p : G, ∀ j, HasRightDeriv ι
      (fun v : Fin g × Fin 2 → ν → ℝ => ec (v j) * p)
      ((ofCoordCLM bs).comp (ContinuousLinearMap.proj j)) := by
    intro p j
    have h₁ := HasRightDeriv.comp ι (hasRightDeriv_expCoord bs hec)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g × Fin 2 => ν → ℝ) j).hasFDerivAt rfl
    have h₂ := h₁.mul (HasRightDeriv.const (ι := ι) (E := Fin g × Fin 2 → ν → ℝ) p)
    simpa [ContinuousLinearMap.comp_assoc] using h₂
  set R := fun v : Fin g × Fin 2 → ν → ℝ => ι (relator (tupleChart ec x₀ v) g) with hR
  have hRc : ContDiff ℝ ∞ R := contDiff_relator_tupleChart hinj bs hec x₀ g
  have htc0 : tupleChart ec x₀ 0 = x₀ := by funext i; simp [tupleChart, hec0]
  have hR0 : R 0 = 1 := by rw [hR]; simp only [htc0, hrel, map_one]
  set Φ := fun v => ((pr v).1, (pr v).2.1, lg (R v)) with hΦ
  have hΦc : ContDiffOn ℝ ∞ Φ (R ⁻¹' O) := by
    refine (pr.contDiff.fst.contDiffOn).prodMk ((pr.contDiff.snd.fst.contDiffOn).prodMk ?_)
    exact hlg.comp hRc.contDiffOn fun v hv => hv
  have hΦd : HasFDerivAt Φ (pr : _ →L[ℝ] (ν → ℝ) × (κ → ℝ) × (ν → ℝ)) 0 := by
    obtain ⟨Ψ, hΨ, hΨX⟩ := hasRightDeriv_relator h𝔤 bs hO
      (h := fun j v => ec (v j) * x₀ j) (fun j => ContinuousLinearMap.proj j)
      fun j => hec_conj (x₀ j) j
    have hRd : HasFDerivAt R Ψ 0 := by
      refine HasFDerivAt.congr_fderiv hΨ ?_
      ext X
      simp [hec0, hrel]
    have hl : HasFDerivAt (fun v => lg (R v)) ((fderiv ℝ lg 1).comp Ψ) 0 :=
      (show HasFDerivAt lg (fderiv ℝ lg 1) (R 0) by rwa [hR0]).comp
        (0 : Fin g × Fin 2 → ν → ℝ) hRd
    have hpr0 : HasFDerivAt (fun v => pr v) (pr : _ →L[ℝ] (ν → ℝ) × (κ → ℝ) × (ν → ℝ)) 0 :=
      pr.hasFDerivAt
    refine ((hpr0.fst).prodMk ((hpr0.snd.fst).prodMk hl)).congr_fderiv
      (ContinuousLinearMap.ext fun X => ?_)
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show fderiv ℝ lg 1 (Ψ X) = (pr X).2.2
    rw [hΨX, hlgc, hpr_snd]
    congr 1
    simp [hec0]
    try rfl
  obtain ⟨eΦ, he0, hesrc, heval, hesymm⟩ :=
    SU2Rep.exists_openPartialHomeomorph_of_bijective_fderiv (hOo.preimage hRc.continuous) hΦc
      (a := 0) (by show R 0 ∈ O; rw [hR0]; exact hO1) (by rw [hΦd.fderiv]; exact pr.bijective)
  have heΦ0 : eΦ 0 = (0, 0, 0) := by
    rw [heval]
    simp [hΦ, hR0, hlg1]
  set τ := fun u w => tupleChart ec x₀ (eΦ.symm (0, u, w)) with hτ
  have hsymm0 : eΦ.symm (0, 0, 0) = 0 := by rw [← heΦ0, eΦ.left_inv he0]
  have hτ0 : τ 0 0 = x₀ := by
    simp only [hτ, hsymm0, htc0]
  set ins : (κ → ℝ) × (ν → ℝ) →L[ℝ] (ν → ℝ) × (κ → ℝ) × (ν → ℝ) :=
    ContinuousLinearMap.inr ℝ (ν → ℝ) ((κ → ℝ) × (ν → ℝ)) with hins
  have hins_apply : ∀ q, ins q = (0, q) := fun q => rfl
  set Dτ := {q : (κ → ℝ) × (ν → ℝ) | ((0 : ν → ℝ), q) ∈ eΦ.target} with hDτ
  have hDτo : IsOpen Dτ := eΦ.open_target.preimage (Continuous.prodMk_right 0)
  have hτc : ∀ i, ContDiffOn ℝ ∞ (fun q => ι (τ q.1 q.2 i)) Dτ := fun i => by
    simp only [hτ, tupleChart, map_mul, hec]
    refine (((contDiff_exp_ofCoord bs).comp (contDiff_apply ℝ (ν → ℝ) i)).comp_contDiffOn
      ?_).mul contDiffOn_const
    exact hesymm.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) fun q hq => hq
  have hrelτ : ∀ q ∈ Dτ, relator (τ q.1 q.2) g = ec q.2 := by
    intro q hq
    have h₁ := eΦ.map_target hq
    have h₂ := eΦ.right_inv hq
    rw [heval] at h₂
    have h₃ := congrArg (fun p => p.2.2) h₂
    simp only [hΦ] at h₃
    have h₄ := (hright _ (hesrc h₁)).2
    exact h₄.symm.trans (congrArg ec h₃)
  set arg := fun (i : Fin g × Fin 2) (p : (ν → ℝ) × (κ → ℝ) × (ν → ℝ)) =>
    exp (ofCoordCLM bs p.1) * ι (τ p.2.1 p.2.2 i) * exp (-(ofCoordCLM bs p.1)) * ι (x₀ i)⁻¹
    with harg
  have harg_eq : ∀ i p, arg i p =
      ι (ec p.1 * τ p.2.1 p.2.2 i * (ec p.1)⁻¹ * (x₀ i)⁻¹) := fun i p => by
    simp only [harg, map_mul, hec, map_expCoord_inv hinj bs hec]
  set T := fun p i => lg (arg i p) with hT
  have hargc : ∀ i, ContDiffOn ℝ ∞ (arg i) (Prod.snd ⁻¹' Dτ) := fun i => by
    refine ((((contDiff_exp_ofCoord bs).comp contDiff_fst).contDiffOn.mul
      ((hτc i).comp contDiff_snd.contDiffOn fun p hp => hp)).mul ?_).mul contDiffOn_const
    simp only [← map_neg]
    exact ((contDiff_exp_ofCoord bs).comp contDiff_fst.neg).contDiffOn
  set D₁ : Set ((ν → ℝ) × (κ → ℝ) × (ν → ℝ)) :=
    ⋂ i, (Prod.snd ⁻¹' Dτ) ∩ arg i ⁻¹' O with hD₁
  set D₂ := Prod.snd ⁻¹' Dτ ∩ D₁ with hD₂
  have hD₂o : IsOpen D₂ := (hDτo.preimage continuous_snd).inter (isOpen_iInter_of_finite fun i =>
    (hargc i).continuousOn.isOpen_inter_preimage (hDτo.preimage continuous_snd) hOo)
  have hD₂0 : ((0 : ν → ℝ), (0 : κ → ℝ), (0 : ν → ℝ)) ∈ D₂ := by
    have hq : ((0 : κ → ℝ), (0 : ν → ℝ)) ∈ Dτ := by
      show ((0 : ν → ℝ), (0 : κ → ℝ), (0 : ν → ℝ)) ∈ eΦ.target
      exact heΦ0 ▸ eΦ.map_source he0
    refine ⟨hq, Set.mem_iInter.2 fun i => ⟨hq, ?_⟩⟩
    show arg i _ ∈ O
    rw [harg_eq]
    simpa [hec0, hτ0] using hO1
  have hTc : ContDiffOn ℝ ∞ T D₂ := contDiffOn_pi.2 fun i =>
    hlg.comp ((hargc i).mono fun p hp => hp.1) fun p hp => (Set.mem_iInter.1 hp.2 i).2
  have hTeq : ∀ p ∈ D₂, ∀ i, ec (T p i) * x₀ i = ec p.1 * τ p.2.1 p.2.2 i * (ec p.1)⁻¹ := by
    intro p hp i
    have h₁ : ι (ec p.1 * τ p.2.1 p.2.2 i * (ec p.1)⁻¹ * (x₀ i)⁻¹) ∈ O := by
      rw [← harg_eq]
      exact (Set.mem_iInter.1 hp.2 i).2
    have h₂ := (hright _ h₁).2
    simp only [hT, harg_eq i p, h₂]
    group
  have hT0 : T (0, 0, 0) = 0 := by
    funext i
    simp only [hT, harg_eq]
    simp [hec0, hτ0, hlg1]
  have key : ∀ u, ((0 : ν → ℝ), u, (0 : ν → ℝ)) ∈ D₂ →
      ∃ (H : Matrix ((Fin g × Fin 2) × ν) κ ℝ) (S : Matrix ((Fin g × Fin 2) × ν) ν ℝ)
        (Λ : Fin g × Fin 2 → (ν → ℝ) →L[ℝ] (ν → ℝ)),
        SymplecticVolume.coboundary₁ (fun j => adMatrix h𝔤 bs (τ u 0 j)) * H = 0 ∧
        SymplecticVolume.coboundary₁ (fun j => adMatrix h𝔤 bs (τ u 0 j)) * S = 1 ∧
        (∀ i k, fderiv ℝ (fun u' => ι (τ u' 0 i)) u (Pi.single k 1) =
          ofCoordCLM bs (fun c => H (i, c) k) * ι (τ u 0 i)) ∧
        (∀ i, |(Λ i).det| = coordDensity bs (T (0, u, 0) i)) ∧
        (∀ v, flat (fun i => Λ i (fderiv ℝ T (0, u, 0) (coordSplit e v) i)) =
          flat (frameMap (SymplecticVolume.coboundary₀ fun j => adMatrix h𝔤 bs (τ u 0 j)) H S v)) ∧
        (∀ i (q : (κ → ℝ) × (ν → ℝ)), (fun c => (H *ᵥ q.1 + S *ᵥ q.2) (i, c)) =
          (fderiv ℝ lg 1) ((fderiv ℝ (fun q' => ι (τ q'.1 q'.2 i)) (u, 0) q) *
            ι (τ u 0 i)⁻¹)) := by
    intro u hu
    set p₀ := ((0 : ν → ℝ), u, (0 : ν → ℝ)) with hp₀
    have hq₀ : (u, (0 : ν → ℝ)) ∈ Dτ := hu.1
    have hη : ∀ i, ∃ η : (κ → ℝ) × (ν → ℝ) →L[ℝ] (ν → ℝ),
        HasRightDeriv ι (fun q => τ (u + q.1) ((0 : ν → ℝ) + q.2) i) ((ofCoordCLM bs).comp η) := by
      intro i
      refine exists_rightDeriv hι hinj h𝔤 bs hec ?_
      have h₁ : DifferentiableAt ℝ (fun q => ι (τ q.1 q.2 i))
          ((u, (0 : ν → ℝ)) + (0 : (κ → ℝ) × (ν → ℝ))) := by
        rw [add_zero]
        exact ((hτc i).contDiffAt (hDτo.mem_nhds hq₀)).differentiableAt (by simp)
      exact h₁.comp (0 : (κ → ℝ) × (ν → ℝ)) ((differentiableAt_id).const_add _)
    choose η hη using hη
    set H : Matrix ((Fin g × Fin 2) × ν) κ ℝ :=
      Matrix.of fun p k => η p.1 (Pi.single k 1, 0) p.2 with hH
    set S : Matrix ((Fin g × Fin 2) × ν) ν ℝ :=
      Matrix.of fun p k => η p.1 (0, Pi.single k 1) p.2 with hS
    have hHS : ∀ i (q : (κ → ℝ) × (ν → ℝ)) c,
        (H *ᵥ q.1 + S *ᵥ q.2) (i, c) = η i q c := by
      intro i q c
      have h₁ : η i q = η i (q.1, 0) + η i (0, q.2) := by rw [← map_add]; simp
      have h₂ : η i (q.1, 0) = ∑ k, q.1 k • η i (Pi.single k 1, 0) := by
        conv_lhs => rw [show ((q.1, 0) : (κ → ℝ) × (ν → ℝ)) =
          ∑ k, q.1 k • ((Pi.single k 1, 0) : (κ → ℝ) × (ν → ℝ)) by
            refine Prod.ext ?_ ?_
            · simp only [Prod.fst_sum, Prod.smul_fst]
              exact pi_eq_sum_univ' q.1
            · simp [Prod.snd_sum]]
        simp only [map_sum, map_smul]
      have h₃ : η i (0, q.2) = ∑ k, q.2 k • η i (0, Pi.single k 1) := by
        conv_lhs => rw [show ((0, q.2) : (κ → ℝ) × (ν → ℝ)) =
          ∑ k, q.2 k • ((0, Pi.single k 1) : (κ → ℝ) × (ν → ℝ)) by
            refine Prod.ext ?_ ?_
            · simp [Prod.fst_sum]
            · simp only [Prod.snd_sum, Prod.smul_snd]
              exact pi_eq_sum_univ' q.2]
        simp only [map_sum, map_smul]
      rw [h₁, h₂, h₃]
      simp [hH, hS, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hτu : ∀ i, τ (u + (0 : (κ → ℝ) × (ν → ℝ)).1)
        ((0 : ν → ℝ) + (0 : (κ → ℝ) × (ν → ℝ)).2) i = τ u 0 i := fun i => by simp
    have hd₁ : ∀ q : (κ → ℝ) × (ν → ℝ), SymplecticVolume.coboundary₁
        (fun j => adMatrix h𝔤 bs (τ u 0 j)) *ᵥ (H *ᵥ q.1 + S *ᵥ q.2) = q.2 := by
      intro q
      obtain ⟨Ψ, hΨ, hΨX⟩ := hasRightDeriv_relator h𝔤 bs hO
        (h := fun j q => τ (u + q.1) ((0 : ν → ℝ) + q.2) j) η hη
      have h₁ := HasRightDeriv.comp ι (hasRightDeriv_expCoord bs hec)
        (ContinuousLinearMap.snd ℝ (κ → ℝ) (ν → ℝ)).hasFDerivAt rfl
      have hev : (fun q : (κ → ℝ) × (ν → ℝ) =>
          relator (fun j => τ (u + q.1) ((0 : ν → ℝ) + q.2) j) g) =ᶠ[𝓝 0]
          fun q => ec q.2 := by
        have ht : Tendsto (fun q : (κ → ℝ) × (ν → ℝ) => (u + q.1, (0 : ν → ℝ) + q.2)) (𝓝 0)
            (𝓝 (u, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [ht.eventually (hDτo.mem_nhds hq₀)] with q hq
        rw [hrelτ _ hq, zero_add]
      have huniq := (hΨ.congr ι hev.symm).unique h₁
      have h₂ := congrArg (fun L => L q) huniq
      simp only [hΨX, ContinuousLinearMap.comp_apply] at h₂
      have h₃ := ofCoordCLM_injective bs h₂
      simp only [hτu] at h₃
      rw [show (H *ᵥ q.1 + S *ᵥ q.2) = fun p => η p.1 q p.2 from funext fun p => hHS p.1 q p.2]
      exact h₃
    have hΛ : ∀ i, ∃ Λ : (ν → ℝ) →L[ℝ] (ν → ℝ),
        HasRightDeriv ι (fun δ => ec (T p₀ i + δ)) ((ofCoordCLM bs).comp Λ) ∧
          |Λ.det| = coordDensity bs (T p₀ i) :=
      fun i => exists_expDeriv hι hinj h𝔤 bs hec hO _
    choose Λ hΛ hΛdet using hΛ
    have hHd : ∀ i (q : (κ → ℝ) × (ν → ℝ)), fderiv ℝ (fun q' => ι (τ q'.1 q'.2 i)) (u, 0) q =
        ofCoordCLM bs (η i q) * ι (τ u 0 i) := by
      intro i q
      have h₁ : HasFDerivAt (fun q' => ι (τ q'.1 q'.2 i))
          (fderiv ℝ (fun q' => ι (τ q'.1 q'.2 i)) (u, 0)) ((u, (0 : ν → ℝ)) + 0) := by
        rw [add_zero]
        exact (((hτc i).contDiffAt (hDτo.mem_nhds hq₀)).differentiableAt (by simp)).hasFDerivAt
      have h₂ := h₁.comp (0 : (κ → ℝ) × (ν → ℝ)) ((hasFDerivAt_id _).const_add _)
      have h₃ := congrArg (fun L => L q) (h₂.unique (hη i))
      simpa [hτu] using h₃
    refine ⟨H, S, Λ, ?_, ?_, ?_, hΛdet, ?_, ?_⟩
    · refine ext_of_mulVec_single fun k => ?_
      have h₁ := hd₁ (Pi.single k 1, 0)
      simp only [mulVec_zero, add_zero] at h₁
      rw [← mulVec_mulVec, h₁, zero_mulVec]
    · refine ext_of_mulVec_single fun k => ?_
      have h₁ := hd₁ (0, Pi.single k 1)
      simp only [mulVec_zero, zero_add] at h₁
      rw [← mulVec_mulVec, h₁, one_mulVec]
    · intro i k
      have h₀ : HasFDerivAt (fun q' => ι (τ q'.1 q'.2 i))
          (fderiv ℝ (fun q' => ι (τ q'.1 q'.2 i)) (u, 0))
          ((ContinuousLinearMap.inl ℝ (κ → ℝ) (ν → ℝ)) u) :=
        (((hτc i).contDiffAt (hDτo.mem_nhds hq₀)).differentiableAt (by simp)).hasFDerivAt
      have h₁ : HasFDerivAt (fun u' => ι (τ u' 0 i))
          ((fderiv ℝ (fun q' => ι (τ q'.1 q'.2 i)) (u, 0)).comp
            (ContinuousLinearMap.inl ℝ (κ → ℝ) (ν → ℝ))) u :=
        h₀.comp u ((ContinuousLinearMap.inl ℝ (κ → ℝ) (ν → ℝ)).hasFDerivAt)
      rw [h₁.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hHd]
      rfl
    · intro v
      rw [hframe_apply]
      set z := coordSplit e v
      funext ⟨i, c⟩
      have hTd : HasFDerivAt T (fderiv ℝ T p₀) (p₀ + 0) := by
        rw [add_zero]
        exact ((hTc.contDiffAt (hD₂o.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
      have hk : HasFDerivAt (fun δ => T (p₀ + δ) i - T p₀ i)
          ((ContinuousLinearMap.proj i).comp (fderiv ℝ T p₀)) 0 := by
        have h₁ := (hTd.comp (0 : (ν → ℝ) × (κ → ℝ) × (ν → ℝ)) ((hasFDerivAt_id _).const_add p₀))
        exact (((ContinuousLinearMap.proj i).hasFDerivAt.comp _ h₁).sub_const (T p₀ i))
          |>.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
      have h₁ := (HasRightDeriv.comp ι (hΛ i) hk (by simp)).mul
        (HasRightDeriv.const (ι := ι) (E := (ν → ℝ) × (κ → ℝ) × (ν → ℝ)) (x₀ i))
      have h₂ := ((HasRightDeriv.comp ι (hasRightDeriv_expCoord bs hec)
          (ContinuousLinearMap.fst ℝ (ν → ℝ) ((κ → ℝ) × (ν → ℝ))).hasFDerivAt rfl).mul
        (HasRightDeriv.comp ι (hη i)
          (ContinuousLinearMap.snd ℝ (ν → ℝ) ((κ → ℝ) × (ν → ℝ))).hasFDerivAt rfl)).mul
        (HasRightDeriv.comp ι (hasRightDeriv_expCoord bs hec)
          (ContinuousLinearMap.fst ℝ (ν → ℝ) ((κ → ℝ) × (ν → ℝ))).hasFDerivAt rfl).inv
      have hev : (fun δ => ec (T p₀ i + (T (p₀ + δ) i - T p₀ i)) * x₀ i) =ᶠ[𝓝 0] fun δ =>
          ec δ.1 * τ (u + δ.2.1) ((0 : ν → ℝ) + δ.2.2) i * (ec δ.1)⁻¹ := by
        have ht : Tendsto (fun δ => p₀ + δ) (𝓝 (0 : (ν → ℝ) × (κ → ℝ) × (ν → ℝ))) (𝓝 p₀) :=
          Continuous.tendsto' (by fun_prop) _ _ (add_zero _)
        filter_upwards [ht.eventually (hD₂o.mem_nhds hu)] with δ hδ
        rw [add_sub_cancel, hTeq _ hδ i]
        simp [hp₀]
      have h₃ := congrArg (fun L => L z) ((h₁.congr ι hev.symm).unique h₂)
      simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.neg_apply,
        _root_.zero_apply, map_zero, add_zero, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', hec0, one_mul, inv_one, Prod.fst_zero,
        Prod.snd_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply, map_neg,
        conjCLM_ofCoord h𝔤 bs, adMatrix_one, one_mulVec] at h₃
      rw [← map_neg, ← map_add, ← map_add] at h₃
      have h₄ := congrFun (ofCoordCLM_injective bs h₃) c
      show Λ i _ c = _
      rw [h₄, add_assoc (SymplecticVolume.coboundary₀ _ *ᵥ z.1)]
      have h₅ := hHS i z.2 c
      simp only [Pi.add_apply] at h₅ ⊢
      rw [h₅]
      simp [SymplecticVolume.coboundary₀, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
        Matrix.one_apply]
      abel
    · intro i q
      funext c
      rw [hHS, hHd, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, hlgc]
  have hdetkey : ∀ u, ((0 : ν → ℝ), u, (0 : ν → ℝ)) ∈ D₂ →
      ∀ (H : Matrix ((Fin g × Fin 2) × ν) κ ℝ) (S : Matrix ((Fin g × Fin 2) × ν) ν ℝ)
        (Λ : Fin g × Fin 2 → (ν → ℝ) →L[ℝ] (ν → ℝ)),
      (∀ i, |(Λ i).det| = coordDensity bs (T (0, u, 0) i)) →
      (∀ v, flat (fun i => Λ i (fderiv ℝ T (0, u, 0) (coordSplit e v) i)) =
        flat (frameMap (SymplecticVolume.coboundary₀ fun j => adMatrix h𝔤 bs (τ u 0 j)) H S v)) →
      tupleDensity bs (T (0, u, 0)) *
          |((fderiv ℝ T (0, u, 0)).comp (coordSplit e).toContinuousLinearMap).det| =
        |((fromCols (fromCols (SymplecticVolume.coboundary₀ fun j => adMatrix h𝔤 bs (τ u 0 j)) H)
          S).submatrix id e.symm).det| := by
    intro u hu H S Λ hΛdet hΛ
    have hmap : ((ContinuousLinearMap.pi fun i => (Λ i).comp (ContinuousLinearMap.proj i)).comp
        ((fderiv ℝ T (0, u, 0)).comp (coordSplit e).toContinuousLinearMap)).toLinearMap =
        frameMap (SymplecticVolume.coboundary₀ fun j => adMatrix h𝔤 bs (τ u 0 j)) H S :=
      LinearMap.ext fun v => flat.injective (hΛ v)
    rw [← hframe_det, ← hmap]
    change _ = |LinearMap.det ((ContinuousLinearMap.pi fun i =>
        (Λ i).comp (ContinuousLinearMap.proj i)).toLinearMap ∘ₗ
      ((fderiv ℝ T (0, u, 0)).comp (coordSplit e).toContinuousLinearMap).toLinearMap)|
    rw [LinearMap.det_comp, abs_mul]
    change _ = |(ContinuousLinearMap.pi fun i => (Λ i).comp (ContinuousLinearMap.proj i)).det| * _
    rw [ContinuousLinearMap.det_pi, Finset.abs_prod, tupleDensity]
    simp only [hΛdet]
  have hbij : Function.Bijective (fderiv ℝ T (0, 0, 0)) := by
    obtain ⟨H, S, Λ, -, -, -, hΛdet, hΛ, hlast⟩ := key 0 hD₂0
    have hk := hdetkey 0 hD₂0 H S Λ hΛdet hΛ
    have hHS : H = h ∧ S = s := by
      have hds : HasFDerivAt (fun q : (κ → ℝ) × (ν → ℝ) => eΦ.symm ((0 : ν → ℝ), q))
          ((pr.symm : _ →L[ℝ] _).comp ins) ((0 : κ → ℝ), (0 : ν → ℝ)) := by
        have h₁ : HasFDerivAt eΦ.symm
            (pr.symm : _ →L[ℝ] Fin g × Fin 2 → ν → ℝ) ((0 : ν → ℝ), (0 : κ → ℝ), (0 : ν → ℝ)) := by
          refine eΦ.hasFDerivAt_symm (heΦ0 ▸ eΦ.map_source he0) ?_
          rw [hsymm0]
          exact hΦd.congr_of_eventuallyEq (Eventually.of_forall heval)
        exact h₁.comp ((0 : κ → ℝ), (0 : ν → ℝ)) ins.hasFDerivAt
      have hval : ∀ (q : (κ → ℝ) × (ν → ℝ)) (p : (Fin g × Fin 2) × ν),
          (H *ᵥ q.1 + S *ᵥ q.2) p = (h *ᵥ q.1 + s *ᵥ q.2) p := by
        rintro q ⟨i, c⟩
        have h₂ : fderiv ℝ (fun q' => ι (τ q'.1 q'.2 i)) ((0 : κ → ℝ), (0 : ν → ℝ)) q =
            ofCoordCLM bs (pr.symm (ins q) i) * ι (x₀ i) := by
          have h₃ : HasFDerivAt (fun q : (κ → ℝ) × (ν → ℝ) => eΦ.symm ((0 : ν → ℝ), q) i)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g × Fin 2 => ν → ℝ) i).comp
                ((pr.symm : _ →L[ℝ] Fin g × Fin 2 → ν → ℝ).comp ins))
              ((0 : κ → ℝ), (0 : ν → ℝ)) :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g × Fin 2 => ν → ℝ)
              i).hasFDerivAt.comp _ hds
          have he₀ : eΦ.symm ((0 : ν → ℝ), ((0 : κ → ℝ), (0 : ν → ℝ))) i = 0 := by
            rw [hsymm0]; rfl
          have h₄ := (show HasFDerivAt (fun w => ι (ec w)) (ofCoordCLM bs)
              (eΦ.symm ((0 : ν → ℝ), ((0 : κ → ℝ), (0 : ν → ℝ))) i) by
            rw [he₀]
            exact HasFDerivAt.congr_fderiv (hasRightDeriv_expCoord bs hec)
              (by ext v; simp [hec0])).comp ((0 : κ → ℝ), (0 : ν → ℝ)) h₃
          have h₅ := h₄.mul_const' (ι (x₀ i))
          have h₆ : (fun q' : (κ → ℝ) × (ν → ℝ) => ι (τ q'.1 q'.2 i)) = fun q' =>
              ((fun w => ι (ec w)) ∘ fun q => eΦ.symm ((0 : ν → ℝ), q) i) q' * ι (x₀ i) := by
            funext q'
            simp [hτ, tupleChart]
          rw [h₆, h₅.fderiv]
          simp
        have h₇ := congrFun (hlast i q) c
        rw [h₂, hτ0, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, hlgc] at h₇
        rw [h₇]
        have h₈ : flat (pr.symm (ins q)) = h *ᵥ q.1 + s *ᵥ q.2 := by
          show flat (FrV ((coordSplit e).symm (ins q))) = _
          rw [hFrV_apply, hFr₀, hframe_apply, (coordSplit e).apply_symm_apply, hins_apply]
          simp
        exact congrFun h₈ (i, c)
      exact ⟨ext_of_mulVec_single fun k =>
          funext fun p => by simpa using hval (Pi.single k 1, 0) p,
        ext_of_mulVec_single fun k => funext fun p => by simpa using hval (0, Pi.single k 1) p⟩
    rw [hHS.1, hHS.2] at hk
    simp only [hτ0] at hk
    have hne : ((fderiv ℝ T (0, 0, 0)).comp (coordSplit e).toContinuousLinearMap).det ≠ 0 := by
      intro h0
      rw [h0, abs_zero, mul_zero] at hk
      exact hdet (abs_eq_zero.1 hk.symm)
    have hb := (LinearMap.equivOfDetNeZero _ hne).bijective
    have hcomp : (fderiv ℝ T (0, 0, 0) : _ → _) =
        (fun v => ((fderiv ℝ T (0, 0, 0)).comp (coordSplit e).toContinuousLinearMap) v) ∘
          (coordSplit e).symm := by
      funext p
      simp
    rw [hcomp]
    exact hb.comp (coordSplit e).symm.bijective
  obtain ⟨eT, heT0, heTsrc, heTval, -⟩ :=
    SU2Rep.exists_openPartialHomeomorph_of_bijective_fderiv hD₂o hTc hD₂0 hbij
  have hU₀' : interior U₀ ∈ 𝓝 (0 : ν → ℝ) := interior_mem_nhds.2 hU₀
  set D := eT.source ∩ eT ⁻¹' Set.univ.pi (fun _ => interior U₀) with hD
  have hDo : IsOpen D :=
    eT.isOpen_inter_preimage (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_interior)
  refine ⟨τ, T, D, hDo, ⟨heT0, ?_⟩, hτ0, hTc.mono fun p hp => heTsrc hp.1,
    fun p hp q hq hpq => eT.injOn hp.1 hq.1 (by rw [heTval, heTval]; exact hpq), ?_,
    fun p hp i => interior_subset ?_, fun p hp => hTeq p (heTsrc hp.1),
    fun p hp => hrelτ p.2 (heTsrc hp.1).1,
    fun p hp i => (hτc i).contDiffAt (hDτo.mem_nhds (heTsrc hp.1).1), ?_⟩
  · rw [Set.mem_preimage, heTval, hT0]
    exact fun i _ => mem_interior_iff_mem_nhds.2 hU₀
  · intro s' hs' hs'o
    rw [show T '' s' = eT '' s' from Set.image_congr' fun p => (heTval p).symm]
    exact eT.isOpen_image_of_subset_source hs'o fun p hp => (hs' hp).1
  · have := hp.2 i trivial
    rwa [heTval] at this
  · intro u hu
    obtain ⟨H, S, Λ, h₁, h₂, h₃, h₄, h₅, -⟩ := key u (heTsrc hu.1)
    refine ⟨H, h₁, h₃, ?_⟩
    rw [hdetkey u (heTsrc hu.1) H S Λ h₄ h₅, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
    congr 1
    refine SymplecticVolume.sq_det_frame_eq_abs_det_cupPairing (fun j => hO _) ?_ H S e h₁ h₂
    rw [← adMatrix_relator h𝔤 bs hO _ le_rfl]
    have hr := hrelτ (u, 0) (heTsrc hu.1).1
    dsimp only at hr
    rw [hr, hec0, adMatrix_one]

end WittenVolume
