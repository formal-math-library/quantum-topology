/-
Invariance of the partition function with its level under shaped 3-2 moves.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.FiveTermContinuation
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo

/-!
# Leveled 3-2 moves

For `b + b⁻¹ = Q > 0` the product `exp (πiQ²ℓ/4) Z` is unchanged by a leveled shaped 3-2 move
between absolutely convergent shaped triangulations.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.partitionFunction_of_isThreeTwoMove`
-/

noncomputable section

open MeasureTheory Complex
open scoped Real SchwartzMap

namespace QuantumTeichmuller

open OrderedTriangulation

namespace OrderedTriangulation

variable {X Y : OrderedTriangulation} {b : ℂ} {Q : ℝ}

/-! ### Linear changes of variables -/

private theorem measurePreserving_of_involutive {F : Type*} [Fintype F]
    (J : (F → ℝ) →ₗ[ℝ] (F → ℝ)) (hJ : ∀ x, J (J x) = x) :
    MeasurePreserving J volume volume := by
  have h : LinearMap.det J * LinearMap.det J = 1 := by
    rw [← LinearMap.det_comp, show J ∘ₗ J = LinearMap.id from LinearMap.ext hJ, LinearMap.det_id]
  have h0 : LinearMap.det J ≠ 0 := fun e => by simp [e] at h
  refine ⟨J.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi h0]
  rcases mul_self_eq_one_iff.1 h with h | h <;> simp [h]

private theorem exists_shear {F : Type*} [Fintype F] (m : F) (δ : ℝ) (hδ : δ * δ = 1)
    (l : (F → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ x x' : F → ℝ, (∀ f, f ≠ m → x f = x' f) → l x = l x') :
    ∃ R : (F → ℝ) →ₗ[ℝ] (F → ℝ), MeasurePreserving R volume volume ∧ Function.Injective R ∧
      (∀ x, R x m = δ * x m + l x) ∧ ∀ x f, f ≠ m → R x f = x f := by
  classical
  have hrefl : ∀ l : (F → ℝ) →ₗ[ℝ] ℝ,
      (∀ x x' : F → ℝ, (∀ f, f ≠ m → x f = x' f) → l x = l x') →
      ∃ R : (F → ℝ) →ₗ[ℝ] (F → ℝ), MeasurePreserving R volume volume ∧ Function.Injective R ∧
        (∀ x, R x m = -x m + l x) ∧ ∀ x f, f ≠ m → R x f = x f := by
    intro l hl
    let R : (F → ℝ) →ₗ[ℝ] (F → ℝ) :=
      { toFun := fun x f => if f = m then -x m + l x else x f
        map_add' := fun x y => by
          ext f
          by_cases h : f = m <;> simp [h] <;> ring
        map_smul' := fun c x => by
          ext f
          by_cases h : f = m <;> simp [h] <;> ring }
    have h1 : ∀ x, R x m = -x m + l x := fun x => if_pos rfl
    have h2 : ∀ x f, f ≠ m → R x f = x f := fun x f h => if_neg h
    have hinv : ∀ x, R (R x) = x := by
      intro x
      ext f
      by_cases h : f = m
      · rw [h, h1, h1, hl (R x) x fun f h => h2 x f h]
        ring
      · rw [h2 _ _ h, h2 _ _ h]
    exact ⟨R, measurePreserving_of_involutive R hinv,
      fun x y h => (hinv x).symm.trans ((congrArg R h).trans (hinv y)), h1, h2⟩
  rcases mul_self_eq_one_iff.1 hδ with rfl | rfl
  · obtain ⟨R₀, p₀, i₀, a₀, b₀⟩ := hrefl 0 fun _ _ _ => rfl
    obtain ⟨R₁, p₁, i₁, a₁, b₁⟩ := hrefl l hl
    refine ⟨R₁ ∘ₗ R₀, p₁.comp p₀, i₁.comp i₀, fun x => ?_, fun x f h => ?_⟩
    · rw [LinearMap.comp_apply, a₁, a₀, hl (R₀ x) x fun f h => b₀ x f h, LinearMap.zero_apply]
      ring
    · rw [LinearMap.comp_apply, b₁ _ _ h, b₀ _ _ h]
  · obtain ⟨R₁, p₁, i₁, a₁, b₁⟩ := hrefl l hl
    exact ⟨R₁, p₁, i₁, fun x => by rw [a₁]; ring, b₁⟩

private theorem exists_optMap {F G : Type*} [Fintype F] [Fintype G] (E : Option G ≃ F) :
    ∃ Ω : ((G → ℝ) × ℝ) →ₗ[ℝ] (F → ℝ), MeasurePreserving Ω volume volume ∧
      Function.Injective Ω ∧ Function.Surjective Ω ∧
      (∀ z g, Ω z (E (some g)) = z.1 g) ∧ ∀ z, Ω z (E none) = z.2 := by
  let Ω : ((G → ℝ) × ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun z f => (E.symm f).elim z.2 z.1
      map_add' := fun x y => by
        ext f
        rcases h : E.symm f with _ | g <;> simp [h]
      map_smul' := fun c x => by
        ext f
        rcases h : E.symm f with _ | g <;> simp [h] }
  have hΩ : ∀ z f, Ω z f = (E.symm f).elim z.2 z.1 := fun _ _ => rfl
  have h1 : ∀ z g, Ω z (E (some g)) = z.1 g := fun z g => by rw [hΩ, E.symm_apply_apply]; rfl
  have h2 : ∀ z, Ω z (E none) = z.2 := fun z => by rw [hΩ, E.symm_apply_apply]; rfl
  have hm : Measurable Ω := Ω.continuous_of_finiteDimensional.measurable
  refine ⟨Ω, ⟨hm, ?_⟩, fun z w h => ?_, fun x => ?_, h1, h2⟩
  · symm
    refine Measure.pi_eq (μ := fun _ : F => (volume : Measure ℝ)) fun s hs => ?_
    have hpre : Ω ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun g => s (E (some g))) ×ˢ s (E none) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        exact ⟨fun g => h1 z g ▸ h (E (some g)), h2 z ▸ h (E none)⟩
      · rintro ⟨k1, k2⟩ f
        obtain ⟨c, rfl⟩ := E.surjective f
        rcases c with _ | g
        · rw [h2]; exact k2
        · rw [h1]; exact k1 g
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.volume_eq_prod,
      Measure.prod_prod, volume_pi_pi, ← Equiv.prod_comp E, Fintype.prod_option, mul_comm]
  · refine Prod.ext (funext fun g => ?_) ?_
    · rw [← h1 z g, h, h1]
    · rw [← h2 z, h, h2]
  · refine ⟨(fun g => x (E (some g)), x (E none)), funext fun f => ?_⟩
    obtain ⟨c, rfl⟩ := E.surjective f
    rcases c with _ | g
    · rw [h2]
    · rw [h1]

private theorem exists_optMap₂ {F G : Type*} [Fintype F] [Fintype G]
    (E : Option (Option G) ≃ F) :
    ∃ Ω : (((G → ℝ) × ℝ) × ℝ) →ₗ[ℝ] (F → ℝ), MeasurePreserving Ω volume volume ∧
      Function.Surjective Ω ∧ (∀ z g, Ω z (E (some (some g))) = z.1.1 g) ∧
      (∀ z, Ω z (E (some none)) = z.1.2) ∧ ∀ z, Ω z (E none) = z.2 := by
  obtain ⟨Ω₀, p₀, -, s₀, a₀, b₀⟩ := exists_optMap (Equiv.refl (Option G))
  obtain ⟨Ω₁, p₁, -, s₁, a₁, b₁⟩ := exists_optMap E
  refine ⟨Ω₁ ∘ₗ (Ω₀.prodMap LinearMap.id), p₁.comp (p₀.prod (MeasurePreserving.id volume)),
    ?_, fun z g => ?_, fun z => ?_, fun z => ?_⟩
  · intro x
    obtain ⟨⟨y, w⟩, rfl⟩ := s₁ x
    obtain ⟨y, rfl⟩ := s₀ y
    exact ⟨(y, w), rfl⟩
  · exact (a₁ (Ω₀ z.1, z.2) (some g)).trans (a₀ z.1 g)
  · exact (a₁ (Ω₀ z.1, z.2) none).trans (b₀ z.1)
  · exact b₁ (Ω₀ z.1, z.2)

/-! ### Measures on kernels -/

private def cubeInd (T : Type*) [Fintype T] : (T → ℝ) → ENNReal := (Set.Icc 0 1).indicator 1

private theorem measurable_cubeInd (T : Type*) [Fintype T] : Measurable (cubeInd T) :=
  measurable_one.indicator measurableSet_Icc

private theorem lintegral_cubeInd (T : Type*) [Fintype T] : ∫⁻ x, cubeInd T x = 1 := by
  unfold cubeInd
  rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc_pi]
  simp

private theorem swap' {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    {ν : Measure B} [SFinite μ] [SFinite ν] {f : A × B → ENNReal} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν :=
  lintegral_lintegral_swap (f := fun x y => f (x, y)) hf.aemeasurable

section Slice

variable {F G S T : Type*} [Fintype F] [Fintype G] [Fintype S] [Fintype T]

private def slice (L : (F → ℝ) →L[ℝ] (T → ℝ)) (s : (T → ℝ) →L[ℝ] (F → ℝ)) :
    Measure (F → ℝ) :=
  Measure.map (fun x => x - s (L x)) (volume.restrict (L ⁻¹' Set.Icc 0 1))

private theorem sFinite_slice (L : (F → ℝ) →L[ℝ] (T → ℝ)) (s : (T → ℝ) →L[ℝ] (F → ℝ)) :
    SFinite (slice L s) := by
  unfold slice
  infer_instance

private theorem ae_slice (L : (F → ℝ) →L[ℝ] (T → ℝ)) (s : (T → ℝ) →L[ℝ] (F → ℝ))
    (hs : ∀ y, L (s y) = y) : ∀ᵐ v ∂slice L s, L v = 0 := by
  have hP : Measurable fun x => x - s (L x) := Continuous.measurable (by fun_prop)
  unfold slice
  refine (ae_map_iff hP.aemeasurable
    (L.continuous.measurable (measurableSet_singleton 0))).2 (.of_forall fun x => ?_)
  rw [map_sub, hs, sub_self]
  exact Set.mem_singleton _

private theorem lintegral_slice (L : (F → ℝ) →L[ℝ] (T → ℝ)) (s : (T → ℝ) →L[ℝ] (F → ℝ))
    {g : (F → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ x, g x ∂slice L s = ∫⁻ x, cubeInd T (L x) * g (x - s (L x)) := by
  have hP : Measurable fun x => x - s (L x) := Continuous.measurable (by fun_prop)
  rw [slice, lintegral_map hg hP,
    ← lintegral_indicator (L.continuous.measurable measurableSet_Icc)]
  refine lintegral_congr fun x => ?_
  by_cases h : L x ∈ Set.Icc 0 1
  · rw [Set.indicator_of_mem (show x ∈ L ⁻¹' Set.Icc 0 1 from h), cubeInd,
      Set.indicator_of_mem h, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem (show x ∉ L ⁻¹' Set.Icc 0 1 from h), cubeInd,
      Set.indicator_of_notMem h, zero_mul]

private theorem lintegral_slice_add (L : (F → ℝ) →L[ℝ] (T → ℝ)) (s : (T → ℝ) →L[ℝ] (F → ℝ))
    {k : F → ℝ} (hk : L k = 0) {g : (F → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ x, g (x + k) ∂slice L s = ∫⁻ x, g x ∂slice L s := by
  refine (lintegral_slice L s (g := fun x => g (x + k))
    (hg.comp (measurable_add_const k))).trans (Eq.trans ?_ (lintegral_slice L s hg).symm)
  refine Eq.trans ?_
    (lintegral_add_right_eq_self (fun x => cubeInd T (L x) * g (x - s (L x))) k)
  refine lintegral_congr fun x => ?_
  simp only [map_add, hk, add_zero, sub_add_eq_add_sub]

private theorem lintegral_eq_slice (L : (F → ℝ) →L[ℝ] (T → ℝ)) (s : (T → ℝ) →L[ℝ] (F → ℝ))
    (hs : ∀ y, L (s y) = y) {f : (F → ℝ) × (T → ℝ) → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f (x - s (L x), L x) = ∫⁻ b, ∫⁻ v, f (v, b) ∂slice L s := by
  have hχ := measurable_cubeInd T
  have h1 : ∀ x : F → ℝ, f (x - s (L x), L x) =
      ∫⁻ b, cubeInd T (L x - b) * f (x - s (L x), L x) := fun x => by
    rw [lintegral_mul_const (f := fun b => cubeInd T (L x - b)) _
      (hχ.comp (Continuous.measurable (by fun_prop))),
      lintegral_sub_left_eq_self (cubeInd T) (L x), lintegral_cubeInd, one_mul]
  calc ∫⁻ x, f (x - s (L x), L x)
      = ∫⁻ x, ∫⁻ b, cubeInd T (L x - b) * f (x - s (L x), L x) := lintegral_congr h1
    _ = ∫⁻ b, ∫⁻ x, cubeInd T (L x - b) * f (x - s (L x), L x) :=
        swap' (f := fun p : (F → ℝ) × (T → ℝ) =>
          cubeInd T (L p.1 - p.2) * f (p.1 - s (L p.1), L p.1))
          ((hχ.comp (Continuous.measurable (by fun_prop))).mul
            (hf.comp (Continuous.measurable (by fun_prop))))
    _ = ∫⁻ b, ∫⁻ x, cubeInd T (L x) * f (x - s (L x), L x + b) :=
        lintegral_congr fun b => by
          refine (lintegral_add_right_eq_self
            (fun x => cubeInd T (L x - b) * f (x - s (L x), L x)) (s b)).symm.trans
            (lintegral_congr fun x => ?_)
          simp only [map_add, hs, add_sub_cancel_right, add_sub_add_right_eq_sub]
    _ = ∫⁻ x, ∫⁻ b, cubeInd T (L x) * f (x - s (L x), L x + b) :=
        (swap' (f := fun p : (F → ℝ) × (T → ℝ) =>
          cubeInd T (L p.1) * f (p.1 - s (L p.1), L p.1 + p.2))
          ((hχ.comp (Continuous.measurable (by fun_prop))).mul
            (hf.comp (Continuous.measurable (by fun_prop))))).symm
    _ = ∫⁻ x, ∫⁻ b, cubeInd T (L x) * f (x - s (L x), b) :=
        lintegral_congr fun x =>
          lintegral_add_left_eq_self (fun b => cubeInd T (L x) * f (x - s (L x), b)) (L x)
    _ = ∫⁻ b, ∫⁻ x, cubeInd T (L x) * f (x - s (L x), b) :=
        swap' (f := fun p : (F → ℝ) × (T → ℝ) =>
          cubeInd T (L p.1) * f (p.1 - s (L p.1), p.2))
          ((hχ.comp (Continuous.measurable (by fun_prop))).mul
            (hf.comp (Continuous.measurable (by fun_prop))))
    _ = ∫⁻ b, ∫⁻ v, f (v, b) ∂slice L s :=
        lintegral_congr fun b => (lintegral_slice L s (g := fun v => f (v, b))
          (hf.comp (Continuous.measurable (by fun_prop)))).symm

private theorem slice_eq_map (M : (F → ℝ) →L[ℝ] (T → ℝ)) (s : (T → ℝ) →L[ℝ] (F → ℝ))
    (hs : ∀ y, M (s y) = y) (N : (G → ℝ) →L[ℝ] (S → ℝ)) (s' : (S → ℝ) →L[ℝ] (G → ℝ))
    (hs' : ∀ y, N (s' y) = y) (Ψ : (((G → ℝ) × ℝ) × ℝ) →L[ℝ] (F → ℝ))
    (hΨ : MeasurePreserving Ψ volume volume) (hΨs : Function.Surjective Ψ)
    (U : ((S → ℝ) × ℝ) →L[ℝ] (T → ℝ)) (hU : MeasurePreserving U volume volume)
    (hUi : Function.Injective U) (h : ∀ y t w, M (Ψ ((y, t), w)) = U (N y, w)) :
    slice M s = Measure.map (fun p : (G → ℝ) × ℝ => Ψ ((p.1, p.2), 0))
      ((slice N s').prod volume) := by
  haveI := sFinite_slice N s'
  have hχ := measurable_cubeInd T
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hJ : ∀ k, M k = 0 → ∫⁻ t : ℝ, ∫⁻ v, g (Ψ ((v, t), 0) + k) ∂slice N s' =
      ∫⁻ t : ℝ, ∫⁻ v, g (Ψ ((v, t), 0)) ∂slice N s' := by
    intro k hk
    obtain ⟨⟨⟨v₀, t₀⟩, w₀⟩, rfl⟩ := hΨs k
    rw [h] at hk
    have e0 : (N v₀, w₀) = 0 := hUi (hk.trans (map_zero U).symm)
    have e1 : N v₀ = 0 := congrArg Prod.fst e0
    have e2 : w₀ = 0 := congrArg Prod.snd e0
    have e3 : ∀ t : ℝ, ∫⁻ v, g (Ψ ((v, t), 0) + Ψ ((v₀, t₀), w₀)) ∂slice N s' =
        ∫⁻ v, g (Ψ ((v, t + t₀), 0)) ∂slice N s' := by
      intro t
      refine Eq.trans (lintegral_congr fun v => ?_)
        (lintegral_slice_add N s' e1 (g := fun v => g (Ψ ((v, t + t₀), 0)))
          (hg.comp (Continuous.measurable (by fun_prop))))
      rw [← map_add, e2, Prod.mk_add_mk, Prod.mk_add_mk, add_zero]
    refine (lintegral_congr e3).trans ?_
    exact lintegral_add_right_eq_self
      (fun t : ℝ => ∫⁻ v, g (Ψ ((v, t), 0)) ∂slice N s') t₀
  have hF : Measurable fun z : ((G → ℝ) × ℝ) × ℝ =>
      cubeInd T (M (Ψ z)) * g (Ψ z - s (M (Ψ z))) :=
    (hχ.comp (Continuous.measurable (by fun_prop))).mul
      (hg.comp (Continuous.measurable (by fun_prop)))
  have hR : ∫⁻ x, g x ∂Measure.map (fun p : (G → ℝ) × ℝ => Ψ ((p.1, p.2), 0))
      ((slice N s').prod volume) = ∫⁻ t : ℝ, ∫⁻ v, g (Ψ ((v, t), 0)) ∂slice N s' := by
    have hm : Measurable fun p : (G → ℝ) × ℝ => Ψ ((p.1, p.2), 0) :=
      Continuous.measurable (by fun_prop)
    exact (lintegral_map hg hm).trans (lintegral_prod_symm _ (hg.comp hm).aemeasurable)
  have hcm : ∀ (c : ENNReal) (k : F → ℝ) (t : ℝ),
      ∫⁻ v, c * g (Ψ ((v, t), 0) + k) ∂slice N s' =
        c * ∫⁻ v, g (Ψ ((v, t), 0) + k) ∂slice N s' := fun c k t =>
    lintegral_const_mul (f := fun v => g (Ψ ((v, t), 0) + k)) c
      (hg.comp (Continuous.measurable (by fun_prop)))
  rw [hR]
  calc ∫⁻ x, g x ∂slice M s
      = ∫⁻ x, cubeInd T (M x) * g (x - s (M x)) := lintegral_slice M s hg
    _ = ∫⁻ z, cubeInd T (M (Ψ z)) * g (Ψ z - s (M (Ψ z))) :=
        (hΨ.lintegral_comp (f := fun x => cubeInd T (M x) * g (x - s (M x)))
          ((hχ.comp (Continuous.measurable (by fun_prop))).mul
            (hg.comp (Continuous.measurable (by fun_prop))))).symm
    _ = ∫⁻ w : ℝ, ∫⁻ q : (G → ℝ) × ℝ,
          cubeInd T (M (Ψ (q, w))) * g (Ψ (q, w) - s (M (Ψ (q, w)))) :=
        lintegral_prod_symm _ hF.aemeasurable
    _ = ∫⁻ w : ℝ, ∫⁻ b, cubeInd T (U (b, w)) *
          ∫⁻ t : ℝ, ∫⁻ v, g (Ψ ((v, t), 0)) ∂slice N s' := by
        refine lintegral_congr fun w => ?_
        have hF' : Measurable fun q : (G → ℝ) × ℝ =>
            cubeInd T (M (Ψ (q, w))) * g (Ψ (q, w) - s (M (Ψ (q, w)))) :=
          (hχ.comp (Continuous.measurable (by fun_prop))).mul
            (hg.comp (Continuous.measurable (by fun_prop)))
        refine (lintegral_prod_symm _ hF'.aemeasurable).trans ?_
        have e1 : ∀ t : ℝ, ∫⁻ y, cubeInd T (M (Ψ ((y, t), w))) *
            g (Ψ ((y, t), w) - s (M (Ψ ((y, t), w)))) =
            ∫⁻ b, ∫⁻ v, cubeInd T (U (b, w)) *
              g (Ψ ((v, t), 0) + (Ψ ((s' b, 0), w) - s (U (b, w)))) ∂slice N s' := by
          intro t
          refine Eq.trans (lintegral_congr fun y => ?_) (lintegral_eq_slice N s' hs'
            (f := fun p : (G → ℝ) × (S → ℝ) => cubeInd T (U (p.2, w)) *
              g (Ψ ((p.1, t), 0) + (Ψ ((s' p.2, 0), w) - s (U (p.2, w)))))
            ((hχ.comp (Continuous.measurable (by fun_prop))).mul
              (hg.comp (Continuous.measurable (by fun_prop)))))
          have e : Ψ ((y, t), w) = Ψ ((y - s' (N y), t), 0) + Ψ ((s' (N y), 0), w) := by
            rw [← map_add, Prod.mk_add_mk, Prod.mk_add_mk, sub_add_cancel, add_zero, zero_add]
          rw [h, e, add_sub_assoc]
        refine (lintegral_congr e1).trans ?_
        have hm3 : Measurable fun p : (G → ℝ) × (ℝ × (S → ℝ)) => cubeInd T (U (p.2.2, w)) *
            g (Ψ ((p.1, p.2.1), 0) + (Ψ ((s' p.2.2, 0), w) - s (U (p.2.2, w)))) :=
          (hχ.comp (Continuous.measurable (by fun_prop))).mul
            (hg.comp (Continuous.measurable (by fun_prop)))
        refine (swap' (hm3.lintegral_prod_left' (μ := slice N s'))).trans ?_
        refine lintegral_congr fun b => ?_
        have hk : M (Ψ ((s' b, 0), w) - s (U (b, w))) = 0 := by
          rw [map_sub, h, hs', hs, sub_self]
        rw [← hJ _ hk]
        have hm2 : Measurable fun p : (G → ℝ) × ℝ =>
            g (Ψ ((p.1, p.2), 0) + (Ψ ((s' b, 0), w) - s (U (b, w)))) :=
          hg.comp (Continuous.measurable (by fun_prop))
        refine (lintegral_congr fun t => hcm (cubeInd T (U (b, w)))
          (Ψ ((s' b, 0), w) - s (U (b, w))) t).trans ?_
        exact lintegral_const_mul _ (hm2.lintegral_prod_left' (μ := slice N s'))
    _ = ∫⁻ t : ℝ, ∫⁻ v, g (Ψ ((v, t), 0)) ∂slice N s' := by
        have hm : Measurable fun p : (S → ℝ) × ℝ => cubeInd T (U p) :=
          hχ.comp U.continuous.measurable
        refine (lintegral_prod_symm (μ := (volume : Measure (S → ℝ)))
          (ν := (volume : Measure ℝ)) (fun p => cubeInd T (U p) *
            ∫⁻ t : ℝ, ∫⁻ v, g (Ψ ((v, t), 0)) ∂slice N s')
          (hm.mul_const _).aemeasurable).symm.trans ?_
        refine (lintegral_mul_const _ hm).trans ?_
        have e : ∫⁻ p, cubeInd T (U p) ∂((volume : Measure (S → ℝ)).prod
            (volume : Measure ℝ)) = 1 := (hU.lintegral_comp hχ).trans (lintegral_cubeInd T)
        rw [e, one_mul]

end Slice

/-! ### Correspondences of faces and tetrahedra -/

private theorem exists_equiv {I A B : Type*} (f : I → A) (g : I → B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ i j, f i = f j ↔ g i = g j) : ∃ E : A ≃ B, ∀ i, E (f i) = g i := by
  have he := Function.surjInv_eq hf
  refine ⟨Equiv.ofBijective (fun a => g (Function.surjInv hf a)) ⟨fun a b hab => ?_, fun b => ?_⟩,
    fun i => (h _ _).1 (he _)⟩
  · exact (he a).symm.trans (((h _ _).2 hab).trans (he b))
  · obtain ⟨i, rfl⟩ := hg b
    exact ⟨f i, (h _ _).1 (he _)⟩

private theorem exists_tet_equiv {R₃ R₂ R T S : Type*} (u : R₃ ⊕ R ≃ T) (v : R₂ ⊕ R ≃ S)
    (x x' x'' : R₃) (h1 : x ≠ x') (h2 : x ≠ x'') (h3 : x' ≠ x'')
    (hx : ∀ r, r = x ∨ r = x' ∨ r = x'') (y y' : R₂) (h4 : y ≠ y') (hy : ∀ r, r = y ∨ r = y') :
    ∃ E : Option S ≃ T, E none = u (.inl x') ∧ E (some (v (.inl y))) = u (.inl x) ∧
      E (some (v (.inl y'))) = u (.inl x'') ∧ ∀ o, E (some (v (.inr o))) = u (.inr o) := by
  obtain ⟨E, hE⟩ := exists_equiv
    (fun i : Option (Option (Option R)) => i.elim none fun j =>
      some (v (j.elim (.inl y) fun k => k.elim (.inl y') .inr)))
    (fun i : Option (Option (Option R)) => u (i.elim (.inl x') fun j =>
      j.elim (.inl x) fun k => k.elim (.inl x'') .inr))
    (by
      rintro (_ | t)
      · exact ⟨none, rfl⟩
      · obtain ⟨r | o, rfl⟩ := v.surjective t
        · rcases hy r with h | h
          · exact ⟨some none, by rw [h]; rfl⟩
          · exact ⟨some (some none), by rw [h]; rfl⟩
        · exact ⟨some (some (some o)), rfl⟩)
    (by
      intro t
      obtain ⟨r | o, rfl⟩ := u.surjective t
      · rcases hx r with h | h | h
        · exact ⟨some none, by rw [h]; rfl⟩
        · exact ⟨none, by rw [h]; rfl⟩
        · exact ⟨some (some none), by rw [h]; rfl⟩
      · exact ⟨some (some (some o)), rfl⟩)
    (by
      rintro (_ | _ | _ | o) (_ | _ | _ | o') <;>
        simp [h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm])
  exact ⟨E, hE none, hE (some none), hE (some (some none)), fun o => hE (some (some (some o)))⟩

private theorem exists_face_equiv {C A B : Type*} (f : C → A) (g : C → B) (n : A)
    (m₁ m₂ m₃ : B) (h1 : m₁ ≠ m₂) (h2 : m₁ ≠ m₃) (h3 : m₂ ≠ m₃) (hf : ∀ c, f c ≠ n)
    (g1 : ∀ c, g c ≠ m₁) (g2 : ∀ c, g c ≠ m₂) (g3 : ∀ c, g c ≠ m₃)
    (h : ∀ c c', f c = f c' ↔ g c = g c') (sf : ∀ a, a = n ∨ ∃ c, f c = a)
    (sg : ∀ b, (b = m₁ ∨ b = m₂ ∨ b = m₃) ∨ ∃ c, g c = b) :
    ∃ E : Option (Option A) ≃ B, E none = m₁ ∧ E (some none) = m₂ ∧ E (some (some n)) = m₃ ∧
      ∀ c, E (some (some (f c))) = g c := by
  have hf' := fun c => (hf c).symm
  have g1' := fun c => (g1 c).symm
  have g2' := fun c => (g2 c).symm
  have g3' := fun c => (g3 c).symm
  obtain ⟨E, hE⟩ := exists_equiv
    (fun i : Option (Option (Option C)) => i.elim none fun j =>
      some (j.elim none fun k => some (k.elim n f)))
    (fun i : Option (Option (Option C)) => i.elim m₁ fun j => j.elim m₂ fun k => k.elim m₃ g)
    (by
      rintro (_ | _ | a)
      · exact ⟨none, rfl⟩
      · exact ⟨some none, rfl⟩
      · rcases sf a with rfl | ⟨c, rfl⟩
        · exact ⟨some (some none), rfl⟩
        · exact ⟨some (some (some c)), rfl⟩)
    (by
      intro b
      rcases sg b with (e | e | e) | ⟨c, e⟩
      · exact ⟨none, e.symm⟩
      · exact ⟨some none, e.symm⟩
      · exact ⟨some (some none), e.symm⟩
      · exact ⟨some (some (some c)), e⟩)
    (by
      rintro (_ | _ | _ | c) (_ | _ | _ | c') <;>
        simp [h1, h2, h3, h1.symm, h2.symm, h3.symm, hf, hf', g1, g2, g3, g1', g2', g3', h])
  exact ⟨E, hE none, hE (some none), hE (some (some none)), fun c => hE (some (some (some c)))⟩

private theorem exists_pivot {F : Type*} (f : Fin 4 → F) (k : Fin 4) (hk : k ≠ 3)
    (hf : ∀ j, j ≠ k → f j ≠ f k) :
    ∃ δ : ℝ, δ * δ = 1 ∧ ∀ x x' : F → ℝ, (∀ g, g ≠ f k → x g = x' g) →
      x (f 0) - x (f 1) + x (f 2) - δ * x (f k) =
        x' (f 0) - x' (f 1) + x' (f 2) - δ * x' (f k) := by
  have hd : ∀ k : Fin 4, k ≠ 3 → k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hd k hk with rfl | rfl | rfl
  · exact ⟨1, by norm_num, fun x x' h => by
      rw [h _ (hf 1 (by decide)), h _ (hf 2 (by decide))]; ring⟩
  · exact ⟨-1, by norm_num, fun x x' h => by
      rw [h _ (hf 0 (by decide)), h _ (hf 2 (by decide))]; ring⟩
  · exact ⟨1, by norm_num, fun x x' h => by
      rw [h _ (hf 0 (by decide)), h _ (hf 1 (by decide))]; ring⟩

private theorem face_eq_iff (X : OrderedTriangulation) : ∀ s s' : X.Tet × Fin 4,
    X.face s.1 s.2 = X.face s'.1 s'.2 ↔ s = s' ∨ X.partner s = s' := by
  have hinv : ∀ s, X.partner (X.partner s) = s := by
    first
      | exact X.partner_partner
      | exact X.partner_involutive
      | exact (fun W => by cases W; assumption :
          ∀ W : OrderedTriangulation, ∀ s, W.partner (W.partner s) = s) X
  intro s s'
  constructor
  · intro e
    have e' : Relation.EqvGen (fun s s' => X.partner s = s') s s' := Quot.eqvGen_exact e
    clear e
    induction e' with
    | rel x y h => exact .inr h
    | refl x => exact .inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | rfl
      · exact .inl rfl
      · exact .inr (hinv _)
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | rfl
      · exact ih₂
      · rcases ih₂ with rfl | rfl
        · exact .inr rfl
        · exact .inl (hinv _).symm
  · rintro (rfl | rfl)
    · rfl
    · exact Quot.sound rfl

private theorem exists_face (X : OrderedTriangulation) (f : X.Face) : ∃ t k, X.face t k = f := by
  obtain ⟨⟨t, k⟩, h⟩ := Quot.exists_rep f
  exact ⟨t, k, h⟩

private theorem face_ne (X : OrderedTriangulation) {t t' : X.Tet} {k l j : Fin 4}
    (g : X.partner (t, k) = (t', l)) (ht : t' ≠ t) (hj : j ≠ k) : X.face t j ≠ X.face t k := by
  intro e
  rcases (face_eq_iff X (t, k) (t, j)).1 e.symm with h | h
  · exact hj (Prod.mk.inj h).2.symm
  · rw [g] at h
    exact ht (Prod.mk.inj h).1

private theorem faceForms_apply' (X : OrderedTriangulation) (x : X.Face → ℝ) (t : X.Tet) :
    X.faceForms x t = x (X.face t 0) - x (X.face t 1) + x (X.face t 2) := by
  first
    | rfl
    | (simp [OrderedTriangulation.faceForms]; done)
    | (simp [OrderedTriangulation.faceForms]; ring)

private theorem faceForms_faceSection' (W : OrderedTriangulation)
    (hW : Function.Surjective W.faceForms) (y : W.Tet → ℝ) :
    W.faceForms (W.faceSection y) = y := by
  unfold OrderedTriangulation.faceSection
  first
    | (rw [dif_pos hW]; generalize_proofs h; exact LinearMap.congr_fun h.choose_spec y)
    | (generalize_proofs h; exact LinearMap.congr_fun h.choose_spec y)
    | (rw [dif_pos (LinearMap.exists_rightInverse_of_surjective W.faceForms
        (LinearMap.range_eq_top.2 hW))]
       generalize_proofs h
       exact LinearMap.congr_fun h.choose_spec y)
    | (rw [dif_pos hW]; generalize_proofs h; exact h.choose_spec y)
    | (generalize_proofs h; exact h.choose_spec y)
    | (obtain ⟨x, rfl⟩ := hW y
       generalize_proofs h
       exact LinearMap.congr_fun h.choose_spec x)
    | (split_ifs
       generalize_proofs h
       exact LinearMap.congr_fun h.choose_spec y)
    | skip

private theorem constraintMeasure_eq (W : OrderedTriangulation)
    (hW : Function.Surjective W.faceForms) :
    W.constraintMeasure = slice (LinearMap.toContinuousLinearMap W.faceForms)
      (LinearMap.toContinuousLinearMap W.faceSection) := by
  unfold constraintMeasure
  rw [if_pos hW]
  rfl

private theorem integrand_eq {W : OrderedTriangulation} (γ : W.Shape) (b : ℂ) (x : W.Face → ℝ) :
    γ.integrand b x = ∏ T, tetrahedralFactor b (W.sign T) (γ.angle T 0 / π) (γ.angle T 2 / π)
      fun k => x (W.face T k) := by
  first
    | rfl
    | (simp [Shape.integrand]; done)
    | unfold Shape.integrand

private theorem norm_damping_le {W : OrderedTriangulation} (x : W.Face → ℝ) {ε : ℝ}
    (hε : 0 < ε) : ‖((gaussianDamping ε x : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  unfold gaussianDamping
  try simp only [← Real.exp_sum]
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine (Real.exp_le_exp.2 ?_).trans_eq Real.exp_zero
  rw [← neg_nonneg]
  first
    | positivity
    | (simp only [neg_mul, mul_neg, neg_neg, neg_div, Finset.sum_neg_distrib]; positivity)
    | (simp only [neg_mul, mul_neg, neg_neg, neg_div, dotProduct, ← pow_two]; positivity)

private theorem continuous_damping {W : OrderedTriangulation} (ε : ℝ) :
    Continuous fun x : W.Face → ℝ => (gaussianDamping ε x : ℝ) := by
  unfold gaussianDamping
  first
    | fun_prop
    | continuity

private theorem tendsto_damping {W : OrderedTriangulation} (x : W.Face → ℝ) :
    Filter.Tendsto (fun ε : ℝ => ((gaussianDamping ε x : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
  have hc : Continuous fun ε : ℝ => (gaussianDamping ε x : ℝ) := by
    unfold gaussianDamping
    first
      | fun_prop
      | continuity
  have h0 : (gaussianDamping 0 x : ℝ) = 1 := by simp [gaussianDamping]
  exact ((Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).comp
    (hc.tendsto' 0 1 h0)).mono_left nhdsWithin_le_nhds

private theorem pf_eq {W : OrderedTriangulation} (γ : W.Shape) (b : ℂ)
    (ψ : (W.BoundaryFace → ℝ) → ℂ)
    (h : Integrable (fun x => γ.integrand b x * ψ (W.boundaryValues x)) W.constraintMeasure) :
    γ.partitionFunction b ψ =
      ∫ x, γ.integrand b x * ψ (W.boundaryValues x) ∂W.constraintMeasure := by
  unfold Shape.partitionFunction
  refine Filter.Tendsto.limUnder_eq (tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖γ.integrand b x * ψ (W.boundaryValues x)‖) ?_ ?_ h.norm ?_)
  · exact Filter.Eventually.of_forall fun ε => h.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (continuous_damping ε)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Filter.Eventually.of_forall fun x => ?_
    exact (norm_mul _ _).trans_le
      (mul_le_of_le_one_right (norm_nonneg _) (norm_damping_le x hε))
  · refine Filter.Eventually.of_forall fun x => ?_
    simpa only [mul_one] using
      (tendsto_damping x).const_mul (γ.integrand b x * ψ (W.boundaryValues x))

private theorem boundaryValues_apply' (W : OrderedTriangulation) (x : W.Face → ℝ)
    (s : W.BoundaryFace) : W.boundaryValues x s = x (W.face s.1.1 s.1.2) := by
  first
    | rfl
    | simp [OrderedTriangulation.boundaryValues]

private theorem prod_split {R₃ R T : Type*} [Fintype R₃] [Fintype R] [Fintype T]
    (u : R₃ ⊕ R ≃ T) (f : T → ℂ) :
    ∏ t, f t = (∏ r, f (u (.inl r))) * ∏ o, f (u (.inr o)) :=
  (Equiv.prod_comp u f).symm.trans (Fintype.prod_sum_type fun i => f (u i))

private theorem prod_three {R : Type*} [Fintype R] (x x' x'' : R) (h1 : x ≠ x') (h2 : x ≠ x'')
    (h3 : x' ≠ x'') (hx : ∀ r, r = x ∨ r = x' ∨ r = x'') (f : R → ℂ) :
    ∏ r, f r = f x * f x' * f x'' := by
  classical
  have hu : (Finset.univ : Finset R) = {x, x', x''} := by
    ext r
    simpa using hx r
  rw [hu, Finset.prod_insert (by simp [h1, h2]), Finset.prod_insert (by simp [h3]),
    Finset.prod_singleton, mul_assoc]

private theorem prod_two {R : Type*} [Fintype R] (x x' : R) (h1 : x ≠ x')
    (hx : ∀ r, r = x ∨ r = x') (f : R → ℂ) : ∏ r, f r = f x * f x' := by
  classical
  have hu : (Finset.univ : Finset R) = {x, x'} := by
    ext r
    simpa using hx r
  rw [hu, Finset.prod_insert (by simp [h1]), Finset.prod_singleton]

section Data

variable {B : X.BoundaryFace ≃ Y.BoundaryFace} (D : ThreeTwoData X Y B)

private theorem outerCorr_iff (s : X.Tet × Fin 4) (s' : Y.Tet × Fin 4) :
    OuterCorr D.u D.v s s' ↔
      (∃ o k, s = (D.u (.inr o), k) ∧ s' = (D.v (.inr o), k)) ∨
      ∃ (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) (c : {r : Fin 5 // r = D.p ∨ r = D.q})
        (k l : Fin 4), r.1.succAbove k = c.1 ∧ c.1.succAbove l = r.1 ∧
          s = (D.u (.inl r), k) ∧ s' = (D.v (.inl c), l) := by
  first
    | exact Iff.rfl
    | (constructor
       · intro h
         cases h <;> first
           | exact .inl ⟨_, _, rfl, rfl⟩
           | exact .inr ⟨_, _, _, _, by assumption, by assumption, rfl, rfl⟩
       · rintro (⟨o, k, rfl, rfl⟩ | ⟨r, c, k, l, h1, h2, rfl, rfl⟩)
         · constructor
         · constructor <;> assumption)
    | (unfold OuterCorr; aesop)
    | unfold OuterCorr

private theorem sign_rest' : ∀ o, Y.sign (D.v (.inr o)) = X.sign (D.u (.inr o)) := by
  first
    | (cases D; assumption)
    | exact fun o => ((by cases D; assumption :
        ∀ o, X.sign (D.u (.inr o)) = Y.sign (D.v (.inr o))) o).symm
    | (intro o; cases D; simp_all; done)
    | cases D

private theorem corr_boundary' : ∀ s : X.BoundaryFace, OuterCorr D.u D.v s.1 (B s).1 := by
  first
    | (cases D; assumption)
    | exact fun s => (by cases D; assumption :
        ∀ s (hs : X.partner s = s), OuterCorr D.u D.v s (B ⟨s, hs⟩).1) s.1 s.2
    | (have hB : ∀ (s : X.BoundaryFace) (s' : Y.Tet × Fin 4),
           OuterCorr D.u D.v s.1 s' → (B s).1 = s' := by
         first
           | (cases D; assumption)
           | exact fun s s' h => congrArg Subtype.val ((by cases D; assumption :
               ∀ (s : X.BoundaryFace) (s' : Y.BoundaryFace),
                 OuterCorr D.u D.v s.1 s'.1 → B s = s') s
                   ⟨s', (D.corr_partner _ _ h).1 s.2⟩ h)
           | exact fun s s' h => congrArg Subtype.val ((by cases D; assumption :
               ∀ (s : X.BoundaryFace) (s' : Y.BoundaryFace),
                 OuterCorr D.u D.v s.1 s'.1 ↔ B s = s') s
                   ⟨s', (D.corr_partner _ _ h).1 s.2⟩ |>.1 h)
       intro s
       obtain ⟨s', h⟩ : ∃ s', OuterCorr D.u D.v s.1 s' := by
         obtain ⟨⟨t, k⟩, hs⟩ := s
         obtain ⟨r | o, rfl⟩ := D.u.surjective t
         · have hκ' : ∀ r s : Fin 5, ∃ k : Fin 4, r ≠ s → r.succAbove k = s := by decide
           obtain ⟨l, hl⟩ := hκ' (r.1.succAbove k) r.1
           have hl := hl (Fin.succAbove_ne _ _)
           by_cases h : r.1.succAbove k ≠ D.p ∧ r.1.succAbove k ≠ D.q
           · have g := D.glue_three r ⟨_, h⟩ k l rfl hl
             have e := (Prod.mk.inj (hs.symm.trans g)).1
             exact absurd (congrArg Subtype.val (Sum.inl_injective (D.u.injective e))).symm
               (Fin.succAbove_ne _ _)
           · have h' : r.1.succAbove k = D.p ∨ r.1.succAbove k = D.q := by tauto
             exact ⟨(D.v (.inl ⟨_, h'⟩), l), (outerCorr_iff D _ _).2
               (.inr ⟨r, ⟨_, h'⟩, k, l, rfl, hl, rfl, rfl⟩)⟩
         · exact ⟨(D.v (.inr o), k), (outerCorr_iff D _ _).2 (.inl ⟨o, k, rfl, rfl⟩)⟩
       rw [hB s s' h]
       exact h)
    | cases D

private theorem corr_unique {s t : X.Tet × Fin 4} {s' t' : Y.Tet × Fin 4}
    (h : OuterCorr D.u D.v s s') (h' : OuterCorr D.u D.v t t') : s = t ↔ s' = t' := by
  rcases (outerCorr_iff D _ _).1 h with ⟨o, k, rfl, rfl⟩ | ⟨r, c, k, l, a1, a2, rfl, rfl⟩ <;>
    rcases (outerCorr_iff D _ _).1 h' with
      ⟨o', k', rfl, rfl⟩ | ⟨r', c', k', l', b1, b2, rfl, rfl⟩
  · simp
  · simp
  · simp
  · constructor
    · intro e
      have e1 : r = r' := Sum.inl_injective (D.u.injective (Prod.mk.inj e).1)
      have e2 : k = k' := (Prod.mk.inj e).2
      subst e1 e2
      have e3 : c = c' := Subtype.ext (a1.symm.trans b1)
      subst e3
      rw [Fin.succAbove_right_injective (a2.trans b2.symm)]
    · intro e
      have e1 : c = c' := Sum.inl_injective (D.v.injective (Prod.mk.inj e).1)
      have e2 : l = l' := (Prod.mk.inj e).2
      subst e1 e2
      have e3 : r = r' := Subtype.ext (a2.symm.trans b2)
      subst e3
      rw [Fin.succAbove_right_injective (a1.trans b1.symm)]

private theorem face_corr {s t : X.Tet × Fin 4} {s' t' : Y.Tet × Fin 4}
    (h : OuterCorr D.u D.v s s') (h' : OuterCorr D.u D.v t t') :
    Y.face s'.1 s'.2 = Y.face t'.1 t'.2 ↔ X.face s.1 s.2 = X.face t.1 t.2 := by
  rw [face_eq_iff, face_eq_iff]
  by_cases hp : X.partner s = s
  · rw [hp, (D.corr_partner s s' h).1 hp, corr_unique D h h']
  · rw [corr_unique D h h', corr_unique D ((D.corr_partner s s' h).2 hp).2 h']

private theorem exists_sym (x : X.Face → ℝ) (y : Y.Face → ℝ)
    (hxy : ∀ s s', OuterCorr D.u D.v s s' → x (X.face s.1 s.2) = y (Y.face s'.1 s'.2)) :
    ∃ Z : Fin 5 → Fin 5 → ℝ, (∀ i j, Z i j = Z j i) ∧
      (∀ (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) k,
        Z r.1 (r.1.succAbove k) = x (X.face (D.u (.inl r)) k)) ∧
      ∀ (c : {r : Fin 5 // r = D.p ∨ r = D.q}) k,
        Z c.1 (c.1.succAbove k) = y (Y.face (D.v (.inl c)) k) := by
  classical
  obtain ⟨val, hv1, hv2⟩ : ∃ val : Fin 5 → Fin 4 → ℝ,
      (∀ (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) k, val r.1 k = x (X.face (D.u (.inl r)) k)) ∧
      ∀ (c : {r : Fin 5 // r = D.p ∨ r = D.q}) k, val c.1 k = y (Y.face (D.v (.inl c)) k) :=
    ⟨fun r k => if h : r ≠ D.p ∧ r ≠ D.q then x (X.face (D.u (.inl ⟨r, h⟩)) k)
      else y (Y.face (D.v (.inl ⟨r, by tauto⟩)) k), fun r k => dif_pos r.2,
      fun c k => dif_neg (by have := c.2; tauto)⟩
  have hsym : ∀ r s k l, r.succAbove k = s → s.succAbove l = r → val r k = val s l := by
    intro r s k l h1 h2
    by_cases hr : r ≠ D.p ∧ r ≠ D.q <;> by_cases hs : s ≠ D.p ∧ s ≠ D.q
    · exact (hv1 ⟨r, hr⟩ k).trans ((congrArg x ((face_eq_iff X (D.u (.inl ⟨r, hr⟩), k)
        (D.u (.inl ⟨s, hs⟩), l)).2 (.inr (D.glue_three ⟨r, hr⟩ ⟨s, hs⟩ k l h1 h2)))).trans
        (hv1 ⟨s, hs⟩ l).symm)
    · have hs' : s = D.p ∨ s = D.q := by tauto
      exact (hv1 ⟨r, hr⟩ k).trans ((hxy (D.u (.inl ⟨r, hr⟩), k) (D.v (.inl ⟨s, hs'⟩), l)
        ((outerCorr_iff D _ _).2 (.inr ⟨⟨r, hr⟩, ⟨s, hs'⟩, k, l, h1, h2, rfl, rfl⟩))).trans
        (hv2 ⟨s, hs'⟩ l).symm)
    · have hr' : r = D.p ∨ r = D.q := by tauto
      exact (hv2 ⟨r, hr'⟩ k).trans ((hxy (D.u (.inl ⟨s, hs⟩), l) (D.v (.inl ⟨r, hr'⟩), k)
        ((outerCorr_iff D _ _).2
          (.inr ⟨⟨s, hs⟩, ⟨r, hr'⟩, l, k, h2, h1, rfl, rfl⟩))).symm.trans
        (hv1 ⟨s, hs⟩ l).symm)
    · have hr' : r = D.p ∨ r = D.q := by tauto
      have hs' : s = D.p ∨ s = D.q := by tauto
      exact (hv2 ⟨r, hr'⟩ k).trans ((congrArg y ((face_eq_iff Y (D.v (.inl ⟨r, hr'⟩), k)
        (D.v (.inl ⟨s, hs'⟩), l)).2 (.inr (D.glue_two ⟨r, hr'⟩ ⟨s, hs'⟩ k l h1 h2)))).trans
        (hv2 ⟨s, hs'⟩ l).symm)
  have hκ' : ∀ r s : Fin 5, ∃ k : Fin 4, r ≠ s → r.succAbove k = s := by decide
  choose κ hκ using hκ'
  have hZ : ∀ r k, val r (κ r (r.succAbove k)) = val r k := fun r k =>
    congrArg (val r) (Fin.succAbove_right_injective (hκ r _ (Fin.succAbove_ne r k).symm))
  refine ⟨fun r s => val r (κ r s), fun i j => ?_, fun r k => (hZ _ _).trans (hv1 r k),
    fun c k => (hZ _ _).trans (hv2 c k)⟩
  by_cases h : i = j
  · rw [h]
  · exact hsym _ _ _ _ (hκ i j h) (hκ j i (Ne.symm h))

private theorem exists_relation (h34 : ¬(D.p = 3 ∧ D.q = 4))
    (hne : [D.a, D.a', D.a'', D.p, D.q].Nodup) :
    ∃ δ n₁ n₂ : ℝ, δ * δ = 1 ∧ ∀ e : Fin 5 → ℝ, e 0 - e 1 + e 2 - e 3 = 0 →
      e D.a'' = e D.q → e D.a = δ * e D.p + (n₁ * e D.q + n₂ * e D.a') := by
  obtain ⟨ε, h0, h1, h2, h3, h4⟩ : ∃ ε : Fin 5 → ℝ,
      ε 0 = 1 ∧ ε 1 = -1 ∧ ε 2 = 1 ∧ ε 3 = -1 ∧ ε 4 = 0 :=
    ⟨![1, -1, 1, -1, 0], rfl, rfl, rfl, rfl, rfl⟩
  have hd : ∀ r : Fin 5, r ≠ 4 → r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
  have hε : ∀ r : Fin 5, r ≠ 4 → ε r * ε r = 1 := by
    intro r hr
    rcases hd r hr with h | h | h | h <;> rw [h] <;> simp [h0, h1, h2, h3]
  have hlt : ∀ a b : Fin 5, a < b → a ≠ 4 := by decide
  have ha := hε _ (hlt _ _ D.a_lt)
  have hp := hε _ (hlt _ _ D.pq_lt)
  refine ⟨-(ε D.a * ε D.p), -(ε D.a * (ε D.a'' + ε D.q)), -(ε D.a * ε D.a'), ?_,
    fun e he h => ?_⟩
  · linear_combination (ε D.p * ε D.p) * ha + hp
  · have hu : [D.a, D.a', D.a'', D.p, D.q].toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hne]; simp)
    have hs := List.sum_toFinset (fun r => ε r * e r) hne
    rw [hu, Fin.sum_univ_five, h0, h1, h2, h3, h4] at hs
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
    linear_combination ε D.a * (he - hs) - e D.a * ha - ε D.a * ε D.a'' * h

set_option maxHeartbeats 2000000 in
private theorem exists_param (h34 : ¬(D.p = 3 ∧ D.q = 4))
    (hne : [D.a, D.a', D.a'', D.p, D.q].Nodup)
    (M : (X.Face → ℝ) →ₗ[ℝ] (X.Tet → ℝ)) (N : (Y.Face → ℝ) →ₗ[ℝ] (Y.Tet → ℝ))
    (hM : ∀ x t, M x t = x (X.face t 0) - x (X.face t 1) + x (X.face t 2))
    (hN : ∀ x t, N x t = x (Y.face t 0) - x (Y.face t 1) + x (Y.face t 2)) :
    ∃ (Ψ : (((Y.Face → ℝ) × ℝ) × ℝ) →ₗ[ℝ] (X.Face → ℝ))
      (U : ((Y.Tet → ℝ) × ℝ) →ₗ[ℝ] (X.Tet → ℝ)),
      MeasurePreserving Ψ volume volume ∧ Function.Surjective Ψ ∧
      MeasurePreserving U volume volume ∧ Function.Injective U ∧
      (∀ y t w, M (Ψ ((y, t), w)) = U (N y, w)) ∧
      (∀ z s s', OuterCorr D.u D.v s s' →
        Ψ z (X.face s.1 s.2) = z.1.1 (Y.face s'.1 s'.2)) ∧
      ∀ z (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) k, r.1 = D.a' → r.1.succAbove k = D.a'' →
        Ψ z (X.face (D.u (.inl r)) k) = z.1.2 := by
  classical
  have hκ' : ∀ r s : Fin 5, ∃ k : Fin 4, r ≠ s → r.succAbove k = s := by decide
  choose κ hκ using hκ'
  have κinj : ∀ r s s', r ≠ s → r ≠ s' → κ r s = κ r s' → s = s' := fun r s s' h h' e =>
    (hκ r s h).symm.trans ((congrArg r.succAbove e).trans (hκ r s' h'))
  let rA : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q} := ⟨D.a, (D.mem_iff _).2 (.inl rfl)⟩
  let rB : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q} := ⟨D.a', (D.mem_iff _).2 (.inr (.inl rfl))⟩
  let rC : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q} := ⟨D.a'', (D.mem_iff _).2 (.inr (.inr rfl))⟩
  let cP : {r : Fin 5 // r = D.p ∨ r = D.q} := ⟨D.p, .inl rfl⟩
  let cQ : {r : Fin 5 // r = D.p ∨ r = D.q} := ⟨D.q, .inr rfl⟩
  have nAB : rA ≠ rB := fun e => D.a_lt.ne (congrArg Subtype.val e)
  have nAC : rA ≠ rC := fun e => (D.a_lt.trans D.a'_lt).ne (congrArg Subtype.val e)
  have nBC : rB ≠ rC := fun e => D.a'_lt.ne (congrArg Subtype.val e)
  have nPQ : cP ≠ cQ := fun e => D.pq_lt.ne (congrArg Subtype.val e)
  have hr : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r = rA ∨ r = rB ∨ r = rC := by
    intro r
    rcases (D.mem_iff r.1).1 r.2 with h | h | h
    exacts [.inl (Subtype.ext h), .inr (.inl (Subtype.ext h)), .inr (.inr (Subtype.ext h))]
  have hc : ∀ c : {r : Fin 5 // r = D.p ∨ r = D.q}, c = cP ∨ c = cQ := fun c =>
    c.2.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  have vne : ∀ {p : Fin 5 → Prop} {r r' : Subtype p}, r ≠ r' → r.1 ≠ r'.1 :=
    fun h e => h (Subtype.ext e)
  have GX : ∀ r r' : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r ≠ r' →
      X.partner (D.u (.inl r), κ r.1 r'.1) = (D.u (.inl r'), κ r'.1 r.1) := fun r r' h =>
    D.glue_three r r' _ _ (hκ _ _ (vne h)) (hκ _ _ (vne h.symm))
  have GY : Y.partner (D.v (.inl cQ), κ D.q D.p) = (D.v (.inl cP), κ D.p D.q) :=
    D.glue_two cQ cP _ _ (hκ _ _ D.pq_lt.ne') (hκ _ _ D.pq_lt.ne)
  have hm : ∀ r r' : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r ≠ r' →
      X.face (D.u (.inl r)) (κ r.1 r'.1) = X.face (D.u (.inl r')) (κ r'.1 r.1) := fun r r' h =>
    (face_eq_iff X (D.u (.inl r), κ r.1 r'.1) (D.u (.inl r'), κ r'.1 r.1)).2 (.inr (GX r r' h))
  have mne : ∀ r r' s s' : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r ≠ r' → s ≠ s' →
      X.face (D.u (.inl r)) (κ r.1 r'.1) = X.face (D.u (.inl s)) (κ s.1 s'.1) →
      (r = s ∧ r' = s') ∨ (r' = s ∧ r = s') := by
    intro r r' s s' h h' e
    rcases (face_eq_iff X (D.u (.inl r), κ r.1 r'.1) (D.u (.inl s), κ s.1 s'.1)).1 e with e | e
    · have e1 : r = s := Sum.inl_injective (D.u.injective (Prod.mk.inj e).1)
      have e2 := (Prod.mk.inj e).2
      subst e1
      exact .inl ⟨rfl, Subtype.ext (κinj _ _ _ (vne h) (vne h') e2)⟩
    · rw [GX r r' h] at e
      have e1 : r' = s := Sum.inl_injective (D.u.injective (Prod.mk.inj e).1)
      have e2 := (Prod.mk.inj e).2
      subst e1
      exact .inr ⟨rfl, Subtype.ext (κinj _ _ _ (vne h.symm) (vne h') e2)⟩
  have notX : ∀ r r' : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r ≠ r' → ∀ s',
      ¬OuterCorr D.u D.v (D.u (.inl r), κ r.1 r'.1) s' := by
    intro r r' h s' ho
    rcases (outerCorr_iff D _ _).1 ho with ⟨o, k, e, -⟩ | ⟨r₁, c, k, l, e1, -, e, -⟩
    · exact absurd (D.u.injective (Prod.mk.inj e).1) (by simp)
    · have e2 : r = r₁ := Sum.inl_injective (D.u.injective (Prod.mk.inj e).1)
      have e3 := (Prod.mk.inj e).2
      rw [← e2, ← e3, hκ _ _ (vne h)] at e1
      have h2 := c.2
      rw [← e1] at h2
      exact h2.elim r'.2.1 r'.2.2
  have notY : ∀ c c' : {r : Fin 5 // r = D.p ∨ r = D.q}, c ≠ c' → ∀ s,
      ¬OuterCorr D.u D.v s (D.v (.inl c), κ c.1 c'.1) := by
    intro c c' h s ho
    rcases (outerCorr_iff D _ _).1 ho with ⟨o, k, -, e⟩ | ⟨r, c₁, k, l, -, e1, -, e⟩
    · exact absurd (D.v.injective (Prod.mk.inj e).1) (by simp)
    · have e2 : c = c₁ := Sum.inl_injective (D.v.injective (Prod.mk.inj e).1)
      have e3 := (Prod.mk.inj e).2
      rw [← e2, ← e3, hκ _ _ (vne h)] at e1
      have h2 := c'.2
      rw [e1] at h2
      exact h2.elim r.2.1 r.2.2
  have outX : ∀ s s', OuterCorr D.u D.v s s' → ∀ r r' : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q},
      r ≠ r' → X.face s.1 s.2 ≠ X.face (D.u (.inl r)) (κ r.1 r'.1) := by
    intro s s' ho r r' h e
    rcases (face_eq_iff X (D.u (.inl r), κ r.1 r'.1) s).1 e.symm with e | e
    · rw [← e] at ho
      exact notX r r' h _ ho
    · rw [GX r r' h] at e
      rw [← e] at ho
      exact notX r' r h.symm _ ho
  obtain ⟨m₁, hm₁⟩ : ∃ m, m = X.face (D.u (.inl rB)) (κ rB.1 rA.1) := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m, m = X.face (D.u (.inl rB)) (κ rB.1 rC.1) := ⟨_, rfl⟩
  obtain ⟨m₃, hm₃⟩ : ∃ m, m = X.face (D.u (.inl rC)) (κ rC.1 rA.1) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Y.face (D.v (.inl cQ)) (κ D.q D.p) := ⟨_, rfl⟩
  have d12 : m₁ ≠ m₂ := by
    rw [hm₁, hm₂]
    intro e
    rcases mne _ _ _ _ nAB.symm nBC e with h | h
    exacts [nAC h.2, nAB h.1]
  have d13 : m₁ ≠ m₃ := by
    rw [hm₁, hm₃]
    intro e
    rcases mne _ _ _ _ nAB.symm nAC.symm e with h | h
    exacts [nBC h.1, nAC h.1]
  have d23 : m₂ ≠ m₃ := by
    rw [hm₂, hm₃]
    intro e
    rcases mne _ _ _ _ nBC nAC.symm e with h | h
    exacts [nBC h.1, nAB h.2.symm]
  have o1 : ∀ s s', OuterCorr D.u D.v s s' → X.face s.1 s.2 ≠ m₁ := fun s s' h => by
    rw [hm₁]; exact outX s s' h _ _ nAB.symm
  have o2 : ∀ s s', OuterCorr D.u D.v s s' → X.face s.1 s.2 ≠ m₂ := fun s s' h => by
    rw [hm₂]; exact outX s s' h _ _ nBC
  have o3 : ∀ s s', OuterCorr D.u D.v s s' → X.face s.1 s.2 ≠ m₃ := fun s s' h => by
    rw [hm₃]; exact outX s s' h _ _ nAC.symm
  have on : ∀ s s', OuterCorr D.u D.v s s' → Y.face s'.1 s'.2 ≠ n := by
    intro s s' ho e
    rw [hn] at e
    rcases (face_eq_iff Y (D.v (.inl cQ), κ D.q D.p) s').1 e.symm with e | e
    · rw [← e] at ho
      exact notY cQ cP nPQ.symm _ ho
    · rw [GY] at e
      rw [← e] at ho
      exact notY cP cQ nPQ _ ho
  have key : ∀ r r' : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r ≠ r' →
      X.face (D.u (.inl r)) (κ r.1 r'.1) = m₁ ∨ X.face (D.u (.inl r)) (κ r.1 r'.1) = m₂ ∨
        X.face (D.u (.inl r)) (κ r.1 r'.1) = m₃ := by
    intro r r' h
    rw [hm₁, hm₂, hm₃]
    rcases hr r with e | e | e <;> rcases hr r' with e' | e' | e' <;> rw [e, e'] at h ⊢
    · exact absurd rfl h
    · exact .inl (hm _ _ h)
    · exact .inr (.inr (hm _ _ h))
    · exact .inl rfl
    · exact absurd rfl h
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inr (.inl (hm _ _ h))
    · exact absurd rfl h
  obtain ⟨E, e1, e2, e3, e4⟩ := exists_face_equiv
    (C := {w : (X.Tet × Fin 4) × (Y.Tet × Fin 4) // OuterCorr D.u D.v w.1 w.2})
    (fun c => Y.face c.1.2.1 c.1.2.2) (fun c => X.face c.1.1.1 c.1.1.2) n m₁ m₂ m₃ d12 d13 d23
    (fun c => on _ _ c.2) (fun c => o1 _ _ c.2) (fun c => o2 _ _ c.2) (fun c => o3 _ _ c.2)
    (fun c c' => face_corr D c.2 c'.2)
    (by
      intro f
      obtain ⟨t, k, rfl⟩ := exists_face Y f
      obtain ⟨c | o, rfl⟩ := D.v.surjective t
      · by_cases h : c.1.succAbove k ≠ D.p ∧ c.1.succAbove k ≠ D.q
        · exact .inr ⟨⟨((D.u (.inl ⟨_, h⟩), κ (c.1.succAbove k) c.1), (D.v (.inl c), k)),
            (outerCorr_iff D _ _).2 (.inr ⟨⟨_, h⟩, c, _, k, hκ _ _ (Fin.succAbove_ne _ _), rfl,
              rfl, rfl⟩)⟩, rfl⟩
        · left
          have hs : c.1.succAbove k = D.p ∨ c.1.succAbove k = D.q := by tauto
          have hn' := Fin.succAbove_ne c.1 k
          rw [hn]
          rcases hc c with e | e <;> rw [e] at hs hn' ⊢
          · exact (face_eq_iff Y (D.v (.inl cP), k) (D.v (.inl cQ), κ D.q D.p)).2
              (.inr (D.glue_two cP cQ k _ (hs.resolve_left hn') (hκ _ _ D.pq_lt.ne')))
          · exact congrArg (Y.face (D.v (.inl cQ))) (Fin.succAbove_right_injective
              ((hs.resolve_right hn').trans (hκ D.q D.p D.pq_lt.ne').symm))
      · exact .inr ⟨⟨((D.u (.inr o), k), (D.v (.inr o), k)),
          (outerCorr_iff D _ _).2 (.inl ⟨o, k, rfl, rfl⟩)⟩, rfl⟩)
    (by
      intro f
      obtain ⟨t, k, rfl⟩ := exists_face X f
      obtain ⟨r | o, rfl⟩ := D.u.surjective t
      · by_cases h : r.1.succAbove k ≠ D.p ∧ r.1.succAbove k ≠ D.q
        · left
          have hn' := (Fin.succAbove_ne r.1 k).symm
          have hk : κ r.1 (r.1.succAbove k) = k := Fin.succAbove_right_injective (hκ _ _ hn')
          have := key r ⟨r.1.succAbove k, h⟩ fun e => hn' (congrArg Subtype.val e)
          simpa only [hk] using this
        · have hs : r.1.succAbove k = D.p ∨ r.1.succAbove k = D.q := by tauto
          exact .inr ⟨⟨((D.u (.inl r), k), (D.v (.inl ⟨_, hs⟩), κ (r.1.succAbove k) r.1)),
            (outerCorr_iff D _ _).2 (.inr ⟨r, ⟨_, hs⟩, k, _, rfl,
              hκ _ _ (Fin.succAbove_ne _ _), rfl, rfl⟩)⟩, rfl⟩
      · exact .inr ⟨⟨((D.u (.inr o), k), (D.v (.inr o), k)),
          (outerCorr_iff D _ _).2 (.inl ⟨o, k, rfl, rfl⟩)⟩, rfl⟩)
  have e4' : ∀ s s', OuterCorr D.u D.v s s' →
      E (some (some (Y.face s'.1 s'.2))) = X.face s.1 s.2 := fun s s' h => e4 ⟨(s, s'), h⟩
  -- the pivots
  have hd3 : ∀ r : Fin 5, r.succAbove (3 : Fin 4) = 3 ∨ r.succAbove (3 : Fin 4) = 4 := by decide
  have hk3 : ∀ r s : Fin 5, r ≠ s → s ≠ 3 → s ≠ 4 → κ r s ≠ 3 := by
    intro r s h h3 h4 e
    have h5 := hκ r s h
    rw [e] at h5
    rcases hd3 r with h6 | h6
    exacts [h3 (h5.symm.trans h6), h4 (h5.symm.trans h6)]
  have hlt4 : ∀ a b : Fin 5, a < b → a ≠ 4 := by decide
  have hlt3 : ∀ a b c : Fin 5, a < b → b < c → a ≠ 3 := by decide
  have hgt3 : ∀ b : Fin 5, 3 < b → b = 4 := by decide
  have a3 := hlt3 _ _ _ D.a_lt D.a'_lt
  have a4 := hlt4 _ _ D.a_lt
  have p4 := hlt4 _ _ D.pq_lt
  have p3 : D.p ≠ 3 := fun e => h34 ⟨e, hgt3 _ (e ▸ D.pq_lt)⟩
  have une : ∀ {r r' : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}}, r ≠ r' →
      D.u (.inl r) ≠ D.u (.inl r') := fun h e => h (Sum.inl_injective (D.u.injective e))
  obtain ⟨δ₁, s₁, v₁⟩ := exists_pivot (X.face (D.u (.inl rB))) (κ rB.1 rA.1)
    (hk3 _ _ (vne nAB.symm) a3 a4) fun j hj => face_ne X (GX rB rA nAB.symm) (une nAB) hj
  obtain ⟨δ₃, s₃, v₃⟩ := exists_pivot (X.face (D.u (.inl rC))) (κ rC.1 rA.1)
    (hk3 _ _ (vne nAC.symm) a3 a4) fun j hj => face_ne X (GX rC rA nAC.symm) (une nAC) hj
  obtain ⟨δq, sq, vq⟩ := exists_pivot (Y.face (D.v (.inl cQ))) (κ D.q D.p)
    (hk3 _ _ D.pq_lt.ne' p3 p4) fun j hj => face_ne Y GY
      (fun e => nPQ (Sum.inl_injective (D.v.injective e))) hj
  rw [← hm₁] at v₁
  rw [← hm₃] at v₃
  rw [← hn] at vq
  simp only [← hM] at v₁ v₃
  simp only [← hN] at vq
  have vq' : ∀ x x' : X.Face → ℝ, (∀ g, g ≠ m₃ → x g = x' g) →
      N (fun f => x (E (some (some f)))) (D.v (.inl cQ)) - δq * x m₃ =
        N (fun f => x' (E (some (some f)))) (D.v (.inl cQ)) - δq * x' m₃ := by
    intro x x' h
    have := vq (fun f => x (E (some (some f)))) (fun f => x' (E (some (some f))))
      fun g hg => h _ fun e => hg (Option.some_injective _ (Option.some_injective _
        (E.injective (e.trans e3.symm))))
    simpa only [e3] using this
  obtain ⟨l₃, hl₃⟩ : ∃ l : (X.Face → ℝ) →ₗ[ℝ] ℝ, ∀ x, l x =
      δ₃ * (N (fun f => x (E (some (some f)))) (D.v (.inl cQ)) - M x (D.u (.inl rC))) +
        (1 - δ₃ * δq) * x m₃ :=
    ⟨δ₃ • ((LinearMap.proj (R := ℝ) (φ := fun _ : Y.Tet => ℝ) (D.v (.inl cQ))) ∘ₗ N ∘ₗ
        (LinearMap.funLeft ℝ ℝ fun f => E (some (some f))) -
        (LinearMap.proj (R := ℝ) (φ := fun _ : X.Tet => ℝ) (D.u (.inl rC))) ∘ₗ M) +
      (1 - δ₃ * δq) • LinearMap.proj (R := ℝ) (φ := fun _ : X.Face => ℝ) m₃, fun _ => rfl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ l : (X.Face → ℝ) →ₗ[ℝ] ℝ, ∀ x, l x =
      x m₁ - δ₁ * M x (D.u (.inl rB)) :=
    ⟨LinearMap.proj (R := ℝ) (φ := fun _ : X.Face => ℝ) m₁ -
      δ₁ • ((LinearMap.proj (R := ℝ) (φ := fun _ : X.Tet => ℝ) (D.u (.inl rB))) ∘ₗ M),
      fun _ => rfl⟩
  obtain ⟨R₃, pR₃, iR₃, aR₃, bR₃⟩ := exists_shear m₃ (δ₃ * δq)
    (by rw [mul_mul_mul_comm, s₃, sq, one_mul]) l₃ (fun x x' h => by
      rw [hl₃, hl₃]
      linear_combination δ₃ * vq' x x' h - δ₃ * v₃ x x' h + (x' m₃ - x m₃) * s₃)
  obtain ⟨R₁, pR₁, iR₁, aR₁, bR₁⟩ := exists_shear m₁ δ₁ s₁ l₁ (fun x x' h => by
      rw [hl₁, hl₁]
      linear_combination -δ₁ * v₁ x x' h + (x' m₁ - x m₁) * s₁)
  obtain ⟨Ω, pΩ, sΩ, aΩ, bΩ, cΩ⟩ := exists_optMap₂ E
  obtain ⟨ET, t1, t2, t3, t4⟩ := exists_tet_equiv D.u D.v rA rB rC nAB nAC nBC hr cP cQ nPQ hc
  obtain ⟨ΩT, pT, iT, -, aT, bT⟩ := exists_optMap ET
  obtain ⟨δ, n₁, n₂, hδ, hrel⟩ := exists_relation D h34 hne
  obtain ⟨lU, hlU⟩ : ∃ l : (X.Tet → ℝ) →ₗ[ℝ] ℝ, ∀ x, l x =
      n₁ * x (D.u (.inl rC)) + n₂ * x (D.u (.inl rB)) :=
    ⟨n₁ • LinearMap.proj (R := ℝ) (φ := fun _ : X.Tet => ℝ) (D.u (.inl rC)) +
      n₂ • LinearMap.proj (R := ℝ) (φ := fun _ : X.Tet => ℝ) (D.u (.inl rB)), fun _ => rfl⟩
  obtain ⟨RU, pU, iU, aU, bU⟩ := exists_shear (D.u (.inl rA)) δ hδ lU (fun x x' h => by
    rw [hlU, hlU, h _ (une nAC.symm), h _ (une nAB.symm)])
  have hout : ∀ z s s', OuterCorr D.u D.v s s' →
      R₁ (R₃ (Ω z)) (X.face s.1 s.2) = z.1.1 (Y.face s'.1 s'.2) := by
    intro z s s' h
    rw [bR₁ _ _ (o1 s s' h), bR₃ _ _ (o3 s s' h), ← e4' s s' h, aΩ]
  have hB : ∀ z, M (R₁ (R₃ (Ω z))) (D.u (.inl rB)) = z.2 := by
    intro z
    have h1 := v₁ (R₁ (R₃ (Ω z))) (R₃ (Ω z)) fun g hg => bR₁ _ g hg
    have h2 := aR₁ (R₃ (Ω z))
    rw [hl₁] at h2
    have h3 : R₃ (Ω z) m₁ = z.2 := by rw [bR₃ _ _ d13, ← e1, cΩ]
    rw [← h3]
    linear_combination h1 + δ₁ * h2 +
      (R₃ (Ω z) m₁ - M (R₃ (Ω z)) (D.u (.inl rB))) * s₁
  have hC : ∀ z, M (R₁ (R₃ (Ω z))) (D.u (.inl rC)) = N z.1.1 (D.v (.inl cQ)) := by
    intro z
    have h0 : ∀ j, X.face (D.u (.inl rC)) j ≠ m₁ := by
      intro j e
      rw [hm₁] at e
      rcases (face_eq_iff X (D.u (.inl rB), κ rB.1 rA.1) (D.u (.inl rC), j)).1 e.symm with e | e
      · exact une nBC (Prod.mk.inj e).1
      · rw [GX rB rA nAB.symm] at e
        exact une nAC (Prod.mk.inj e).1
    have h1 := v₃ (R₃ (Ω z)) (Ω z) fun g hg => bR₃ _ g hg
    have h2 := aR₃ (Ω z)
    rw [hl₃] at h2
    have h3 : (fun f => Ω z (E (some (some f)))) = z.1.1 := funext fun f => aΩ z f
    rw [h3] at h2
    have h4 : M (R₁ (R₃ (Ω z))) (D.u (.inl rC)) = M (R₃ (Ω z)) (D.u (.inl rC)) := by
      rw [hM, hM, bR₁ _ _ (h0 0), bR₁ _ _ (h0 1), bR₁ _ _ (h0 2)]
    rw [h4]
    linear_combination h1 + δ₃ * h2 +
      (N z.1.1 (D.v (.inl cQ)) - M (Ω z) (D.u (.inl rC))) * s₃
  refine ⟨R₁ ∘ₗ R₃ ∘ₗ Ω, RU ∘ₗ ΩT, pR₁.comp (pR₃.comp pΩ),
    (LinearMap.injective_iff_surjective.1 iR₁).comp
      ((LinearMap.injective_iff_surjective.1 iR₃).comp sΩ),
    pU.comp pT, iU.comp iT, fun y t w => ?_, hout, fun z r k h1 h2 => ?_⟩
  · change M (R₁ (R₃ (Ω ((y, t), w)))) = RU (ΩT (N y, w))
    have hb1 : ΩT (N y, w) (D.u (.inl rB)) = w := by rw [← t1, bT]
    have hb2 : ΩT (N y, w) (D.u (.inl rA)) = N y (D.v (.inl cP)) := by rw [← t2, aT]
    have hb3 : ΩT (N y, w) (D.u (.inl rC)) = N y (D.v (.inl cQ)) := by rw [← t3, aT]
    funext T
    obtain ⟨r | o, rfl⟩ := D.u.surjective T
    · rcases hr r with e | e | e <;> rw [e]
      · rw [aU, hlU, hb1, hb2, hb3]
        obtain ⟨Z, z1, z2, z3⟩ := exists_sym D (R₁ (R₃ (Ω ((y, t), w)))) y (hout _)
        have hE3 : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q},
            Z r.1 (r.1.succAbove 0) - Z r.1 (r.1.succAbove 1) + Z r.1 (r.1.succAbove 2) =
              M (R₁ (R₃ (Ω ((y, t), w)))) (D.u (.inl r)) := fun r => by
          rw [hM, z2, z2, z2]
        have hE2 : ∀ c : {r : Fin 5 // r = D.p ∨ r = D.q},
            Z c.1 (c.1.succAbove 0) - Z c.1 (c.1.succAbove 1) + Z c.1 (c.1.succAbove 2) =
              N y (D.v (.inl c)) := fun c => by
          rw [hN, z3, z3, z3]
        have h := hrel (fun r => Z r (r.succAbove 0) - Z r (r.succAbove 1) + Z r (r.succAbove 2))
          (by
            change (Z 0 1 - Z 0 2 + Z 0 3) - (Z 1 0 - Z 1 2 + Z 1 3) +
              (Z 2 0 - Z 2 1 + Z 2 3) - (Z 3 0 - Z 3 1 + Z 3 2) = 0
            rw [z1 1 0, z1 2 0, z1 3 0, z1 2 1, z1 3 1, z1 3 2]
            ring)
          ((hE3 rC).trans ((hC _).trans (hE2 cQ).symm))
        have hp := hE2 cP
        have hq := hE2 cQ
        have hb := (hE3 rB).trans (hB _)
        have ha := hE3 rA
        dsimp only [rA, rB, cP, cQ] at h hp hq hb ha ⊢
        rw [ha, hp, hq, hb] at h
        exact h
      · rw [bU _ _ (une nAB.symm), hb1, hB]
      · rw [bU _ _ (une nAC.symm), hb3, hC]
    · have ho : D.u (.inr o) ≠ D.u (.inl rA) := fun e => by
        have := D.u.injective e
        simp at this
      have hk : ∀ k, R₁ (R₃ (Ω ((y, t), w))) (X.face (D.u (.inr o)) k) =
          y (Y.face (D.v (.inr o)) k) := fun k =>
        hout ((y, t), w) (D.u (.inr o), k) (D.v (.inr o), k)
          ((outerCorr_iff D _ _).2 (.inl ⟨o, k, rfl, rfl⟩))
      rw [bU _ _ ho, ← t4 o, aT, t4 o, hM, hk, hk, hk]
      exact (hN y _).symm
  · have e : r = rB := Subtype.ext h1
    rw [e] at h2 ⊢
    have h3 := hκ rB.1 rC.1 (vne nBC)
    have hk : k = κ rB.1 rC.1 := Fin.succAbove_right_injective (h2.trans h3.symm)
    change R₁ (R₃ (Ω z)) _ = _
    rw [hk, ← hm₂, bR₁ _ _ d12.symm, bR₃ _ _ d23, ← e2, bΩ]

set_option maxHeartbeats 2000000 in
private theorem partition_eq (h34 : ¬(D.p = 3 ∧ D.q = 4))
    (hne : [D.a, D.a', D.a'', D.p, D.q].Nodup) {α : X.Shape} {β : Y.Shape}
    (hang : ∀ o : D.Rest, β.angle (D.v (.inr o)) = α.angle (D.u (.inr o))) {c : ℂ}
    (W₃ W₂ : Fin 5 → (Fin 4 → ℝ) → ℂ)
    (hW₃ : ∀ (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) z, W₃ r.1 z =
      tetrahedralFactor b (X.sign (D.u (.inl r))) (α.angle (D.u (.inl r)) 0 / π)
        (α.angle (D.u (.inl r)) 2 / π) z)
    (hW₂ : ∀ (r : {r : Fin 5 // r = D.p ∨ r = D.q}) z, W₂ r.1 z =
      tetrahedralFactor b (Y.sign (D.v (.inl r))) (β.angle (D.v (.inl r)) 0 / π)
        (β.angle (D.v (.inl r)) 2 / π) z)
    (H : ∀ (Z : Fin 5 → Fin 5 → ℝ) (Z' : ℝ → Fin 5 → Fin 5 → ℝ), (∀ i j, Z i j = Z j i) →
      (∀ t i j, Z' t i j = Z' t j i) →
      (∀ t, ∀ r ∈ [D.a, D.a', D.a''], ∀ s ∈ [D.p, D.q], Z' t r s = Z r s) →
      (∀ t, Z' t D.a' D.a'' = t) →
      (∀ r ∈ [D.p, D.q],
        Z r (r.succAbove 0) - Z r (r.succAbove 1) + Z r (r.succAbove 2) = 0) →
      (∀ t, ∀ r ∈ [D.a, D.a', D.a''],
        Z' t r (r.succAbove 0) - Z' t r (r.succAbove 1) + Z' t r (r.succAbove 2) = 0) →
      ∫ t : ℝ, W₃ D.a (fun k => Z' t D.a (D.a.succAbove k)) *
          W₃ D.a' (fun k => Z' t D.a' (D.a'.succAbove k)) *
          W₃ D.a'' (fun k => Z' t D.a'' (D.a''.succAbove k)) =
        c * (W₂ D.p (fun k => Z D.p (D.p.succAbove k)) *
          W₂ D.q (fun k => Z D.q (D.q.succAbove k))))
    (hα : α.IsAbsolutelyConvergent b) (hβ : β.IsAbsolutelyConvergent b)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    α.partitionFunction b φ = c * β.partitionFunction b (fun y => φ fun s => y (B s)) := by
  obtain ⟨hα1, hα2, -⟩ := hα
  obtain ⟨hβ1, hβ2, -⟩ := hβ
  obtain ⟨Ψ, U, pΨ, sΨ, pU, iU, hM, hout, htt⟩ :=
    exists_param D h34 hne X.faceForms Y.faceForms (faceForms_apply' X) (faceForms_apply' Y)
  have hμ : X.constraintMeasure = Measure.map (fun p : (Y.Face → ℝ) × ℝ => Ψ ((p.1, p.2), 0))
      (Y.constraintMeasure.prod volume) := by
    rw [constraintMeasure_eq X hα1, constraintMeasure_eq Y hβ1]
    exact slice_eq_map (LinearMap.toContinuousLinearMap X.faceForms)
      (LinearMap.toContinuousLinearMap X.faceSection) (faceForms_faceSection' X hα1)
      (LinearMap.toContinuousLinearMap Y.faceForms)
      (LinearMap.toContinuousLinearMap Y.faceSection) (faceForms_faceSection' Y hβ1)
      (LinearMap.toContinuousLinearMap Ψ) pΨ sΨ (LinearMap.toContinuousLinearMap U) pU iU hM
  haveI : SFinite Y.constraintMeasure := by
    rw [constraintMeasure_eq Y hβ1]
    exact sFinite_slice _ _
  have hae : ∀ᵐ y ∂Y.constraintMeasure, Y.faceForms y = 0 := by
    rw [constraintMeasure_eq Y hβ1]
    exact ae_slice (LinearMap.toContinuousLinearMap Y.faceForms)
      (LinearMap.toContinuousLinearMap Y.faceSection) (faceForms_faceSection' Y hβ1)
  have hm : Measurable fun p : (Y.Face → ℝ) × ℝ => Ψ ((p.1, p.2), 0) :=
    Ψ.continuous_of_finiteDimensional.measurable.comp
      ((measurable_fst.prodMk measurable_snd).prodMk measurable_const)
  obtain ⟨F, hF⟩ : ∃ F : (X.Face → ℝ) → ℂ,
      ∀ x, F x = α.integrand b x * φ (X.boundaryValues x) := ⟨_, fun _ => rfl⟩
  have hi : Integrable F X.constraintMeasure :=
    (hα2 φ).congr (Filter.Eventually.of_forall fun x => (hF x).symm)
  rw [hμ] at hi
  have hi' := (integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).1 hi
  have e0 : α.partitionFunction b φ = ∫ x, F x ∂X.constraintMeasure :=
    (pf_eq α b φ (hα2 φ)).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x => (hF x).symm))
  have e1 : ∫ x, F x ∂X.constraintMeasure =
      ∫ y : Y.Face → ℝ, (∫ t : ℝ, F (Ψ ((y, t), 0))) ∂Y.constraintMeasure := by
    rw [hμ]
    exact (integral_map hm.aemeasurable hi.aestronglyMeasurable).trans (integral_prod _ hi')
  obtain ⟨φ', hφ'⟩ : ∃ φ' : 𝓢(Y.BoundaryFace → ℝ, ℂ), ∀ y, φ' y = φ fun s => y (B s) :=
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearEquiv.funCongrLeft ℝ ℝ B).toContinuousLinearEquiv φ, fun _ => rfl⟩
  have hβi : Integrable (fun y => β.integrand b y * φ fun s => Y.boundaryValues y (B s))
      Y.constraintMeasure :=
    (hβ2 φ').congr (Filter.Eventually.of_forall fun y =>
      congrArg (fun z : ℂ => β.integrand b y * z) (hφ' (Y.boundaryValues y)))
  rw [e0, e1, pf_eq β b (fun y => φ fun s => y (B s)) hβi, ← integral_const_mul]
  refine integral_congr_ae (hae.mono fun y hy => ?_)
  change ∫ t : ℝ, F (Ψ ((y, t), 0)) =
    c * (β.integrand b y * φ fun s => Y.boundaryValues y (B s))
  have hbd : ∀ t : ℝ, X.boundaryValues (Ψ ((y, t), 0)) = fun s => Y.boundaryValues y (B s) :=
    fun t => funext fun s => (boundaryValues_apply' X _ s).trans
      ((hout ((y, t), 0) s.1 (B s).1 (corr_boundary' D s)).trans
        (boundaryValues_apply' Y y (B s)).symm)
  have hZ := fun t : ℝ => exists_sym D (Ψ ((y, t), 0)) y (hout ((y, t), 0))
  choose Z' z1 z2 z3 using hZ
  obtain ⟨rA, hrA⟩ : ∃ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r.1 = D.a :=
    ⟨⟨D.a, (D.mem_iff _).2 (.inl rfl)⟩, rfl⟩
  obtain ⟨rB, hrB⟩ : ∃ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r.1 = D.a' :=
    ⟨⟨D.a', (D.mem_iff _).2 (.inr (.inl rfl))⟩, rfl⟩
  obtain ⟨rC, hrC⟩ : ∃ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r.1 = D.a'' :=
    ⟨⟨D.a'', (D.mem_iff _).2 (.inr (.inr rfl))⟩, rfl⟩
  obtain ⟨cP, hcP⟩ : ∃ r : {r : Fin 5 // r = D.p ∨ r = D.q}, r.1 = D.p :=
    ⟨⟨D.p, .inl rfl⟩, rfl⟩
  obtain ⟨cQ, hcQ⟩ : ∃ r : {r : Fin 5 // r = D.p ∨ r = D.q}, r.1 = D.q :=
    ⟨⟨D.q, .inr rfl⟩, rfl⟩
  have nAB : rA ≠ rB := fun e =>
    D.a_lt.ne (hrA.symm.trans ((congrArg Subtype.val e).trans hrB))
  have nAC : rA ≠ rC := fun e =>
    (D.a_lt.trans D.a'_lt).ne (hrA.symm.trans ((congrArg Subtype.val e).trans hrC))
  have nBC : rB ≠ rC := fun e =>
    D.a'_lt.ne (hrB.symm.trans ((congrArg Subtype.val e).trans hrC))
  have nPQ : cP ≠ cQ := fun e =>
    D.pq_lt.ne (hcP.symm.trans ((congrArg Subtype.val e).trans hcQ))
  have hr : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r = rA ∨ r = rB ∨ r = rC := by
    intro r
    rcases (D.mem_iff r.1).1 r.2 with h | h | h
    exacts [.inl (Subtype.ext (h.trans hrA.symm)), .inr (.inl (Subtype.ext (h.trans hrB.symm))),
      .inr (.inr (Subtype.ext (h.trans hrC.symm)))]
  have hc : ∀ r : {r : Fin 5 // r = D.p ∨ r = D.q}, r = cP ∨ r = cQ := fun r =>
    r.2.imp (fun h => Subtype.ext (h.trans hcP.symm)) fun h => Subtype.ext (h.trans hcQ.symm)
  have hκ' : ∀ r s : Fin 5, ∃ k : Fin 4, r ≠ s → r.succAbove k = s := by decide
  have hMz : ∀ t : ℝ, X.faceForms (Ψ ((y, t), 0)) = 0 := fun t => by
    rw [hM, hy]
    exact map_zero U
  have q2 : ∀ r : {r : Fin 5 // r = D.p ∨ r = D.q}, Z' 0 r.1 (r.1.succAbove 0) -
      Z' 0 r.1 (r.1.succAbove 1) + Z' 0 r.1 (r.1.succAbove 2) = 0 := fun r => by
    rw [z3, z3, z3]
    exact (faceForms_apply' Y y (D.v (.inl r))).symm.trans (congrFun hy _)
  have q3 : ∀ t, ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, Z' t r.1 (r.1.succAbove 0) -
      Z' t r.1 (r.1.succAbove 1) + Z' t r.1 (r.1.succAbove 2) = 0 := fun t r => by
    rw [z2, z2, z2]
    exact (faceForms_apply' X _ (D.u (.inl r))).symm.trans (congrFun (hMz t) _)
  have key := H (Z' 0) Z' (z1 0) z1
    (fun t r hr' s hs => by
      have hs' : s = D.p ∨ s = D.q := by simpa using hs
      have hr1 : r ≠ D.p ∧ r ≠ D.q := (D.mem_iff r).2 (by simpa using hr')
      obtain ⟨k, hk⟩ := hκ' s r
      have hk := hk fun e => hs'.elim (fun h => hr1.1 (e.symm.trans h))
        fun h => hr1.2 (e.symm.trans h)
      rw [z1 t r s, z1 0 r s, ← hk]
      exact (z3 t ⟨s, hs'⟩ k).trans (z3 0 ⟨s, hs'⟩ k).symm)
    (fun t => by
      obtain ⟨k, hk⟩ := hκ' D.a' D.a''
      have hk := hk D.a'_lt.ne
      have h := (z2 t rB k).trans (htt ((y, t), 0) rB k hrB (by rw [hrB]; exact hk))
      rw [hrB, hk] at h
      exact h)
    (fun r hr' => q2 ⟨r, by simpa using hr'⟩)
    (fun t r hr' => q3 t ⟨r, (D.mem_iff r).2 (by simpa using hr')⟩)
  haveI : Fintype D.Rest := Fintype.ofInjective (fun o => D.u (.inr o))
    fun _ _ h => Sum.inr_injective (D.u.injective h)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → X.Tet → ℂ, ∀ t T, f t T = tetrahedralFactor b (X.sign T)
      (α.angle T 0 / π) (α.angle T 2 / π) fun k => Ψ ((y, t), 0) (X.face T k) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Y.Tet → ℂ, ∀ T, g T = tetrahedralFactor b (Y.sign T)
      (β.angle T 0 / π) (β.angle T 2 / π) fun k => y (Y.face T k) := ⟨_, fun _ => rfl⟩
  have f1 : ∀ t : ℝ, α.integrand b (Ψ ((y, t), 0)) = ∏ T, f t T := fun t =>
    (integrand_eq α b _).trans (Finset.prod_congr rfl fun T _ => (hf t T).symm)
  have g1 : β.integrand b y = ∏ T, g T :=
    (integrand_eq β b _).trans (Finset.prod_congr rfl fun T _ => (hg T).symm)
  have f2 : ∀ t r, f t (D.u (.inl r)) = W₃ r.1 fun k => Z' t r.1 (r.1.succAbove k) :=
    fun t r => by simp only [hf, hW₃, z2]
  have g2 : ∀ r, g (D.v (.inl r)) = W₂ r.1 fun k => Z' 0 r.1 (r.1.succAbove k) :=
    fun r => by simp only [hg, hW₂, z3]
  have f3 : ∀ t o, f t (D.u (.inr o)) = g (D.v (.inr o)) := fun t o => by
    have h : (fun k => Ψ ((y, t), 0) (X.face (D.u (.inr o)) k)) =
        fun k => y (Y.face (D.v (.inr o)) k) := funext fun k =>
      hout ((y, t), 0) (D.u (.inr o), k) (D.v (.inr o), k)
        ((outerCorr_iff D _ _).2 (.inl ⟨o, k, rfl, rfl⟩))
    rw [hf, hg, hang, sign_rest' D, h]
  have hP : ∀ t, ∏ o, f t (D.u (.inr o)) = ∏ o, g (D.v (.inr o)) := fun t =>
    Finset.prod_congr rfl fun o _ => f3 t o
  have hint : ∀ t : ℝ, F (Ψ ((y, t), 0)) =
      (W₃ D.a (fun k => Z' t D.a (D.a.succAbove k)) *
          W₃ D.a' (fun k => Z' t D.a' (D.a'.succAbove k)) *
          W₃ D.a'' (fun k => Z' t D.a'' (D.a''.succAbove k))) *
        ((∏ o, g (D.v (.inr o))) * φ fun s => Y.boundaryValues y (B s)) := fun t => by
    rw [hF, f1, prod_split D.u (f t), hP t, prod_three rA rB rC nAB nAC nBC hr, f2 t rA, f2 t rB,
      f2 t rC, hrA, hrB, hrC, hbd]
    exact mul_assoc _ _ _
  have hy2 : β.integrand b y = W₂ D.p (fun k => Z' 0 D.p (D.p.succAbove k)) *
      W₂ D.q (fun k => Z' 0 D.q (D.q.succAbove k)) * ∏ o, g (D.v (.inr o)) := by
    rw [g1, prod_split D.v g, prod_two cP cQ nPQ hc, g2 cP, g2 cQ, hcP, hcQ]
  refine (integral_congr_ae (μ := (volume : Measure ℝ))
    (Filter.Eventually.of_forall hint)).trans ?_
  rw [integral_mul_const, key, hy2]
  ring

end Data

set_option maxHeartbeats 2000000 in
/-- **Leveled 3-2 moves**: `exp (πiℓ/(4ħ)) Z` is unchanged, `1/ħ` being `Q²`. -/
theorem Shape.partitionFunction_of_isThreeTwoMove (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ} {B : X.BoundaryFace ≃ Y.BoundaryFace}
    (h : α.IsThreeTwoMove β ℓ ℓ' B) (hα : α.IsAbsolutelyConvergent b)
    (hβ : β.IsAbsolutelyConvergent b) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    exp (((π * Q ^ 2 / 4 * ℓ : ℝ) : ℂ) * I) * α.partitionFunction b φ =
      exp (((π * Q ^ 2 / 4 * ℓ' : ℝ) : ℂ) * I) *
        β.partitionFunction b (fun y => φ fun s => y (B s)) := by
  obtain ⟨D, σ, hsX, hsY, hang, h2π, hedge, hlev⟩ := h.exists_data
  by_cases h34 : D.p = 3 ∧ D.q = 4
  · -- the integrand's modulus is constant along a line of inner faces
    exfalso
    obtain ⟨hp, hq⟩ := h34
    obtain ⟨h1, h2, -⟩ := hα
    let r₀ : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q} := ⟨0, by rw [hp, hq]; decide⟩
    let r₁ : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q} := ⟨1, by rw [hp, hq]; decide⟩
    let r₂ : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q} := ⟨2, by rw [hp, hq]; decide⟩
    have g01 := D.glue_three r₀ r₁ 0 0 (show (0 : Fin 5).succAbove 0 = 1 by decide)
      (show (1 : Fin 5).succAbove 0 = 0 by decide)
    have g10 := D.glue_three r₁ r₀ 0 0 (show (1 : Fin 5).succAbove 0 = 0 by decide)
      (show (0 : Fin 5).succAbove 0 = 1 by decide)
    have g02 := D.glue_three r₀ r₂ 1 0 (show (0 : Fin 5).succAbove 1 = 2 by decide)
      (show (2 : Fin 5).succAbove 0 = 0 by decide)
    have g20 := D.glue_three r₂ r₀ 0 1 (show (2 : Fin 5).succAbove 0 = 0 by decide)
      (show (0 : Fin 5).succAbove 1 = 2 by decide)
    have g12 := D.glue_three r₁ r₂ 1 1 (show (1 : Fin 5).succAbove 1 = 2 by decide)
      (show (2 : Fin 5).succAbove 1 = 1 by decide)
    have g21 := D.glue_three r₂ r₁ 1 1 (show (2 : Fin 5).succAbove 1 = 1 by decide)
      (show (1 : Fin 5).succAbove 1 = 2 by decide)
    have n01 : r₀ ≠ r₁ := fun e =>
      absurd (congrArg Subtype.val e) (show ¬(0 : Fin 5) = 1 by decide)
    have n02 : r₀ ≠ r₂ := fun e =>
      absurd (congrArg Subtype.val e) (show ¬(0 : Fin 5) = 2 by decide)
    have n12 : r₁ ≠ r₂ := fun e =>
      absurd (congrArg Subtype.val e) (show ¬(1 : Fin 5) = 2 by decide)
    have hr : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, r = r₀ ∨ r = r₁ ∨ r = r₂ := by
      rintro ⟨r, hr⟩
      have hr' := hr
      rw [hp, hq] at hr'
      have : r = 0 ∨ r = 1 ∨ r = 2 := by clear hr; revert hr'; revert r; decide
      simpa only [r₀, r₁, r₂, Subtype.mk.injEq] using this
    have hface : ∀ s s' : X.Tet × Fin 4,
        X.face s.1 s.2 = X.face s'.1 s'.2 ↔ s = s' ∨ X.partner s = s' := face_eq_iff X
    let f₀ := X.face (D.u (.inl r₀)) 0
    let v : X.Face → ℝ := Set.indicator
      {f | f₀ = f ∨ X.face (D.u (.inl r₀)) 1 = f ∨ X.face (D.u (.inl r₁)) 1 = f} 1
    have hmem : ∀ s : X.Tet × Fin 4, v (X.face s.1 s.2) ≠ 0 →
        s = (D.u (.inl r₀), 0) ∨ s = (D.u (.inl r₁), 0) ∨ s = (D.u (.inl r₀), 1) ∨
          s = (D.u (.inl r₂), 0) ∨ s = (D.u (.inl r₁), 1) ∨ s = (D.u (.inl r₂), 1) := by
      intro s hs
      rcases Set.mem_of_indicator_ne_zero hs with e | e | e
      · rcases (hface (D.u (.inl r₀), 0) s).1 e with e | e
        · exact .inl e.symm
        · exact .inr (.inl (e.symm.trans g01))
      · rcases (hface (D.u (.inl r₀), 1) s).1 e with e | e
        · exact .inr (.inr (.inl e.symm))
        · exact .inr (.inr (.inr (.inl (e.symm.trans g02))))
      · rcases (hface (D.u (.inl r₁), 1) s).1 e with e | e
        · exact .inr (.inr (.inr (.inr (.inl e.symm))))
        · exact .inr (.inr (.inr (.inr (.inr (e.symm.trans g12)))))
    have hv1 : ∀ r, v (X.face (D.u (.inl r)) 0) = 1 ∧ v (X.face (D.u (.inl r)) 1) = 1 := by
      intro r
      have e01 := (hface (D.u (.inl r₀), 0) (D.u (.inl r₁), 0)).2 (.inr g01)
      have e02 := (hface (D.u (.inl r₀), 1) (D.u (.inl r₂), 0)).2 (.inr g02)
      have e12 := (hface (D.u (.inl r₁), 1) (D.u (.inl r₂), 1)).2 (.inr g12)
      rcases hr r with rfl | rfl | rfl
      · exact ⟨Set.indicator_of_mem (.inl rfl) _, Set.indicator_of_mem (.inr (.inl rfl)) _⟩
      · exact ⟨Set.indicator_of_mem (.inl e01) _, Set.indicator_of_mem (.inr (.inr rfl)) _⟩
      · exact ⟨Set.indicator_of_mem (.inr (.inl e02)) _,
          Set.indicator_of_mem (.inr (.inr e12)) _⟩
    have hv2 : ∀ t, v (X.face t 2) = 0 ∧ v (X.face t 3) = 0 := by
      intro t
      constructor
      · by_contra hne
        have := hmem (t, 2) hne
        simp at this
      · by_contra hne
        have := hmem (t, 3) hne
        simp at this
    have hv3 : ∀ t, v (X.face t 0) = v (X.face t 1) := by
      intro t
      obtain ⟨s, rfl⟩ := D.u.surjective t
      rcases s with r | o
      · rw [(hv1 r).1, (hv1 r).2]
      · have h0 : ∀ k, v (X.face (D.u (.inr o)) k) = 0 := by
          intro k
          by_contra hne
          have := hmem (D.u (.inr o), k) hne
          simp at this
        rw [h0, h0]
    have hv : X.faceForms v = 0 := by
      ext t
      simp [OrderedTriangulation.faceForms, hv3 t, (hv2 t).1, (hv2 t).2]
    have hbv : ∀ (x : X.Face → ℝ) (t : ℝ),
        X.boundaryValues (x + t • v) = X.boundaryValues x := by
      intro x t
      ext s
      have hs : v (X.face s.1.1 s.1.2) = 0 := by
        by_contra hne
        have hsp := s.2
        rcases hmem s.1 hne with e | e | e | e | e | e <;> rw [e] at hsp <;>
          simp_all
      simp [OrderedTriangulation.boundaryValues, hs]
    have hn : ∀ (x : X.Face → ℝ) (t : ℝ),
        ‖α.integrand b (x + t • v)‖ = ‖α.integrand b x‖ := by
      intro x t
      unfold Shape.integrand
      rw [norm_prod, norm_prod]
      refine Finset.prod_congr rfl fun T _ => ?_
      rcases Int.units_eq_one_or (X.sign T) with e | e <;>
        simp [tetrahedralFactor, e, (hv2 T).1, (hv2 T).2, Complex.norm_exp]
    have hbr : b.re + b⁻¹.re = Q := by rw [← Complex.add_re, hb, Complex.ofReal_re]
    have hbre : 0 < b.re := by
      by_contra hneg
      have h3 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (Complex.normSq_nonneg b)
      rw [Complex.inv_re] at hbr
      linarith [not_lt.1 hneg]
    have hb0 : ¬ b.re < 0 := not_lt.2 hbre.le
    -- the quantum dilogarithm has no zeros or poles in the strip `|Im z| < Q / 2`
    have hΦ : ∀ z : ℂ, |z.im| < Q / 2 → Complex.faddeevPhiC b z ≠ 0 := by
      have hbne : b ≠ 0 := fun hz => by simp [hz] at hbre
      have hbi : 0 < b⁻¹.re := by
        rw [Complex.inv_re]
        exact div_pos hbre (Complex.normSq_pos.2 hbne)
      obtain ⟨P, hPdef⟩ : ∃ P : ℂ, P = Complex.faddeevPeriod b := ⟨_, rfl⟩
      have hPb : P = b ∨ P = b⁻¹ := by
        rw [hPdef]
        unfold Complex.faddeevPeriod
        split_ifs <;> simp
      obtain ⟨hP0, hPi, hPQ⟩ : 0 < P.re ∧ 0 < P⁻¹.re ∧ P.re + P⁻¹.re = Q := by
        rcases hPb with e | e
        · rw [e]
          exact ⟨hbre, hbi, hbr⟩
        · rw [e, inv_inv]
          exact ⟨hbi, hbre, by linarith⟩
      have hPne : P ≠ 0 := fun hz => by simp [hz] at hP0
      have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hexp : ∀ w : ℂ, 1 + exp (2 * π * P * w) = 0 →
          ∃ m : ℤ, w.im = (m + 2⁻¹) * P⁻¹.re := by
        intro w hw
        have h3 : exp (2 * π * P * w) = exp (π * I) := by
          rw [Complex.exp_pi_mul_I]
          linear_combination hw
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
        refine ⟨m, ?_⟩
        have hw' : w = (((m : ℝ) + 2⁻¹ : ℝ) : ℂ) * (P⁻¹ * I) := by
          refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hPne) (hm.trans ?_)
          push_cast
          linear_combination (-(2 * (π : ℂ) * ((m : ℂ) + 2⁻¹) * I)) * (mul_inv_cancel₀ hPne)
        rw [hw', Complex.im_ofReal_mul, Complex.mul_I_im]
      have hfl : ∀ (y : ℝ) (k : ℕ), k < ⌊|y| / P.re⌋₊ → ((k : ℝ) + 1) * P.re ≤ |y| := by
        intro y k hk
        have h3 : ((k + 1 : ℕ) : ℝ) ≤ |y| / P.re :=
          (Nat.le_floor_iff (div_nonneg (abs_nonneg _) hP0.le)).1 (Nat.succ_le_of_lt hk)
        rw [le_div_iff₀ hP0] at h3
        push_cast at h3
        exact h3
      have him : ∀ k : ℕ, (((k : ℂ) + 2⁻¹) * P * I).im = ((k : ℝ) + 2⁻¹) * P.re := by
        intro k
        have h3 : ((k : ℂ) + 2⁻¹) * P * I = (((k : ℝ) + 2⁻¹ : ℝ) : ℂ) * (P * I) := by
          push_cast
          ring
        rw [h3, Complex.im_ofReal_mul, Complex.mul_I_im]
      have hcase : ∀ (y : ℝ) (k : ℕ) (m : ℤ), ((k : ℝ) + 1) * P.re ≤ y → y < Q / 2 →
          y - ((k : ℝ) + 2⁻¹) * P.re = ((m : ℝ) + 2⁻¹) * P⁻¹.re → False := by
        intro y k m hy hy' hm
        have hk := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hP0.le
        rcases le_or_gt 0 m with h3 | h3
        · have h4 : (0 : ℝ) ≤ m := by exact_mod_cast h3
          nlinarith [mul_nonneg h4 hPi.le]
        · have h4 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -(m : ℝ) - 1) hPi.le]
      intro z hz hzero
      simp [Complex.faddeevPhiC, hb0, not_le.2 hbre, ← hPdef] at hzero
      split_ifs at hzero with hs
      · rcases div_eq_zero_iff.1 hzero with h3 | h3
        · exact Complex.exp_ne_zero _ h3
        · obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.1 h3
          have hk' := hfl _ k (Finset.mem_range.1 hk)
          obtain ⟨m, hm⟩ := hexp _ hk0
          rw [Complex.sub_im, him] at hm
          rw [abs_of_nonneg hs] at hk' hz
          exact hcase _ k m hk' hz hm
      · rcases mul_eq_zero.1 hzero with h3 | h3
        · exact Complex.exp_ne_zero _ h3
        · obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.1 h3
          have hk' := hfl _ k (Finset.mem_range.1 hk)
          obtain ⟨m, hm⟩ := hexp _ hk0
          rw [Complex.add_im, him] at hm
          rw [abs_of_neg (not_le.1 hs)] at hk' hz
          refine hcase _ k (-m - 1) hk' hz ?_
          push_cast
          linear_combination -hm
    have h0 : ∀ x, α.integrand b x ≠ 0 := by
      intro x
      unfold Shape.integrand
      refine Finset.prod_ne_zero_iff.2 fun T _ => ?_
      obtain ⟨w, hw, hwb⟩ : ∃ w : ℝ,
          (1 - ((α.angle T 0 : ℝ) : ℂ) / (π : ℂ)) * (b + b⁻¹) / (2 * I) = (w : ℂ) * I ∧
            |w| < Q / 2 := by
        have a0 : 0 < α.angle T 0 := by apply Shape.angle_pos
        have a1 : 0 < α.angle T 1 := by apply Shape.angle_pos
        have a2 : 0 < α.angle T 2 := by apply Shape.angle_pos
        have hs : α.angle T 0 + α.angle T 1 + α.angle T 2 = π := by
          first
            | exact (Fin.sum_univ_three (α.angle T)).symm.trans (α.sum_angle T)
            | exact α.sum_angle T
        have hu : 0 < α.angle T 0 / π := div_pos a0 Real.pi_pos
        have hu1 : α.angle T 0 / π < 1 := (div_lt_one Real.pi_pos).2 (by linarith)
        refine ⟨-((1 - α.angle T 0 / π) * Q / 2), ?_, ?_⟩
        · rw [hb, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
          push_cast
          linear_combination
            ((1 - ((α.angle T 0 : ℝ) : ℂ) / (π : ℂ)) * (Q : ℂ)) * Complex.I_mul_I
        · rw [abs_lt]
          constructor <;> nlinarith [mul_pos hu hQ, mul_pos (sub_pos.2 hu1) hQ]
      rcases Int.units_eq_one_or (X.sign T) with e | e <;>
        simp [tetrahedralFactor, e, hb0, Complex.exp_ne_zero] <;>
        refine hΦ _ ?_ <;>
        simpa [hw, neg_div] using hwb
    have hL : Continuous X.faceForms := by
      first
        | exact X.faceForms.continuous
        | exact X.faceForms.continuous_of_finiteDimensional
    have hS : Continuous X.faceSection := by
      first
        | exact X.faceSection.continuous
        | exact X.faceSection.continuous_of_finiteDimensional
    have hP : Measurable fun x => x - X.faceSection (X.faceForms x) :=
      (continuous_id.sub (hS.comp hL)).measurable
    have hLt : ∀ (x : X.Face → ℝ) (t : ℝ), X.faceForms (x + t • v) = X.faceForms x := by
      intro x t
      rw [map_add, map_smul, hv, smul_zero, add_zero]
    have hμ : ∀ t : ℝ, MeasurePreserving (fun x => x + t • v) X.constraintMeasure
        X.constraintMeasure := by
      intro t
      have hT : Measurable fun x : X.Face → ℝ => x + t • v := measurable_id.add_const _
      refine ⟨hT, ?_⟩
      unfold constraintMeasure
      rw [if_pos h1, Measure.map_map hT hP]
      have hr' := (measurePreserving_add_right (volume : Measure (X.Face → ℝ))
        (t • v)).restrict_preimage (hL.measurable (measurableSet_Icc (a := 0) (b := 1)))
      have hpre : (fun x => x + t • v) ⁻¹' (X.faceForms ⁻¹' Set.Icc 0 1) =
          X.faceForms ⁻¹' Set.Icc 0 1 := by
        ext x
        simp only [Set.mem_preimage, hLt]
      rw [hpre] at hr'
      conv_rhs => rw [← hr'.map_eq, Measure.map_map hP hT]
      congr 1
      ext1 x
      simp only [Function.comp_apply, hLt]
      abel
    have hzero : ∀ ψ : 𝓢(X.BoundaryFace → ℝ, ℂ),
        ∀ᵐ x ∂X.constraintMeasure, α.integrand b x * ψ (X.boundaryValues x) = 0 := by
      intro ψ
      have hi := h2 ψ
      let G : (X.Face → ℝ) → ENNReal := fun x => ‖α.integrand b x * ψ (X.boundaryValues x)‖ₑ
      have hG : ∀ (x : X.Face → ℝ) (t : ℝ), G (x + t • v) = G x := by
        intro x t
        simp only [G, hbv, enorm_mul]
        rw [← ofReal_norm_eq_enorm (α.integrand b (x + t • v)), hn, ofReal_norm_eq_enorm]
      let A : ℤ → Set (X.Face → ℝ) := fun n => {x | ⌊x f₀⌋ = n}
      have hA : ∀ n, MeasurableSet (A n) := by
        intro n
        have hAn : A n = (fun x : X.Face → ℝ => x f₀) ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1) :=
          Set.ext fun x => Int.floor_eq_iff
        rw [hAn]
        exact measurable_pi_apply f₀ measurableSet_Ico
      have hd : Pairwise (Function.onFun Disjoint A) := fun m n hmn =>
        Set.disjoint_left.2 fun x hm hn' => hmn (Eq.trans (Eq.symm hm) hn')
      have hU : ⋃ n, A n = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨_, rfl⟩
      have hc : ∀ n, ∫⁻ x in A n, G x ∂X.constraintMeasure =
          ∫⁻ x in A 0, G x ∂X.constraintMeasure := by
        intro n
        have ht := (hμ n).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addRight ((n : ℝ) • v)) G (A n)
        have hpre : (fun x => x + (n : ℝ) • v) ⁻¹' A n = A 0 := by
          ext x
          have hf : v f₀ = 1 := (hv1 r₀).1
          simp [A, hf]
        rw [hpre] at ht
        simp only [hG] at ht
        exact ht.symm
      have hsum := lintegral_iUnion (μ := X.constraintMeasure) hA hd G
      rw [hU, setLIntegral_univ] at hsum
      simp only [hc] at hsum
      have hc0 : ∫⁻ x in A 0, G x ∂X.constraintMeasure = 0 := by
        by_contra hne
        rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum
        exact hi.hasFiniteIntegral.ne hsum
      rw [hc0, tsum_zero] at hsum
      filter_upwards [(lintegral_eq_zero_iff' hi.aestronglyMeasurable.enorm).1 hsum] with x hx
      exact enorm_eq_zero.1 hx
    have hbump : ∀ n : ℕ, ∃ ψ : 𝓢(X.BoundaryFace → ℝ, ℂ), ∀ y, ‖y‖ ≤ n → ψ y = 1 := by
      intro n
      let f : ContDiffBump (0 : X.BoundaryFace → ℝ) :=
        ⟨n + 1, n + 2, by positivity, by linarith⟩
      have hf1 : HasCompactSupport fun y => ((f y : ℝ) : ℂ) :=
        f.hasCompactSupport.comp_left ofReal_zero
      have hf2 : ContDiff ℝ (⊤ : ℕ∞) fun y => ((f y : ℝ) : ℂ) :=
        ofRealCLM.contDiff.comp f.contDiff
      refine ⟨hf1.toSchwartzMap hf2, fun y hy => ?_⟩
      have : f y = 1 := f.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]
        change ‖y‖ ≤ (n : ℝ) + 1
        linarith)
      change ((f y : ℝ) : ℂ) = 1
      rw [this, ofReal_one]
    choose ψ hψ using hbump
    have hF : ∀ᵐ _x ∂X.constraintMeasure, False := by
      filter_upwards [ae_all_iff.2 fun n : ℕ => hzero (ψ n)] with x hx
      obtain ⟨n, hn'⟩ := exists_nat_ge ‖X.boundaryValues x‖
      have := hx n
      rw [hψ n _ hn', mul_one] at this
      exact h0 x this
    have hm : X.constraintMeasure = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hF)
    unfold constraintMeasure at hm
    rw [if_pos h1, Measure.map_eq_zero_iff hP.aemeasurable, Measure.restrict_eq_zero] at hm
    have ho : IsOpen (X.faceForms ⁻¹' Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1) :=
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage hL
    obtain ⟨x, hx⟩ := h1 fun _ => 1 / 2
    refine (ho.measure_pos volume ⟨x, ?_⟩).ne' (measure_mono_null ?_ hm)
    · rw [Set.mem_preimage, hx]
      exact fun _ _ => ⟨by norm_num, by norm_num⟩
    · exact fun y hy => ⟨fun i => (hy i trivial).1.le, fun i => (hy i trivial).2.le⟩
  let A : Fin 5 → Fin 3 → ℝ := fun r =>
    if h : r ≠ D.p ∧ r ≠ D.q then α.angle (D.u (.inl ⟨r, h⟩))
    else β.angle (D.v (.inl ⟨r, by tauto⟩))
  have hA3 : ∀ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, A r.1 = α.angle (D.u (.inl r)) :=
    fun r => dif_pos r.2
  have hA2 : ∀ r : {r : Fin 5 // r = D.p ∨ r = D.q}, A r.1 = β.angle (D.v (.inl r)) :=
    fun r => dif_neg (by have := r.2; tauto)
  have hne : [D.a, D.a', D.a'', D.p, D.q].Nodup := by
    simp [D.a_lt.ne, (D.a_lt.trans D.a'_lt).ne, D.a'_lt.ne, D.mem_a, D.mem_a', D.mem_a'',
      D.pq_lt.ne]
  set d : Fin 5 → Fin 3 → ℝ := fun r j =>
    (((-σ * (-1) ^ (r : ℕ) : ℤˣ) : ℤ) : ℝ) * (A r (j + 1) - A r (j - 1)) with hd
  set Δ : ℝ := (6 * π)⁻¹ * (fiveAngle D.a D.p D.q (d D.a) + fiveAngle D.a' D.p D.q (d D.a') +
    fiveAngle D.a'' D.p D.q (d D.a'')) with hΔ
  have hl : ℓ' = ℓ - Δ := by
    rw [hlev, hΔ, ← D.sum_three fun r => fiveAngle r D.p D.q (d r)]
    congr 2
    refine Finset.sum_congr rfl fun r _ => congrArg (fiveAngle r.1 D.p D.q) (funext fun j => ?_)
    simp only [hd, cyclicDiff, hsX r, hA3 r]
  have H := integral_fiveTerm_of_add_inv hQ hb σ D.a D.a' D.a'' D.p D.q D.a_lt D.a'_lt D.pq_lt hne
    (fun e => h34 (Prod.mk.injEq _ _ _ _ ▸ e)) A
    (fun r j => by simp only [A]; split <;> apply Shape.angle_pos)
    (fun r => by simp only [A]; split <;> apply Shape.sum_angle)
    (by
      rw [← D.sum_three fun r => fiveAngle r D.p D.q (A r)]
      simpa only [hA3] using h2π)
    (fun i j hij hne' => by
      rw [← D.sum_three fun r => fiveAngle r i j (A r), ← D.sum_two fun r => fiveAngle r i j (A r)]
      simpa only [hA3, hA2] using hedge i j hij hne')
  have e : α.partitionFunction b φ = exp (-(π * I * Δ * (b + b⁻¹) ^ 2 / 4)) *
      β.partitionFunction b (fun y => φ fun s => y (B s)) :=
    partition_eq D h34 hne hang
      (fun r z => tetrahedralFactor b (-σ * (-1) ^ (r : ℕ)) (A r 0 / π) (A r 2 / π) z)
      (fun r z => tetrahedralFactor b (σ * (-1) ^ (r : ℕ)) (A r 0 / π) (A r 2 / π) z)
      (fun r z => by simp only [hsX r, hA3 r]) (fun r z => by simp only [hsY r, hA2 r])
      (fun Z Z' h1 h2 h3 h4 h5 h6 => H Z Z' h1 h2 h3 h4 h5 h6) hα hβ φ
  rw [e, ← mul_assoc, ← exp_add, hb, hl]
  congr 2
  push_cast
  ring

end OrderedTriangulation

end QuantumTeichmuller

end
