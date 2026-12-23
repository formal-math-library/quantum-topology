/-
Admissible perturbations of monopole Floer theory whose trajectories do not raise labels.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Admissible
import Canon.Lemmas.MonopoleFloer.Lines.PersistingLabels

/-!
# Admissible perturbations which keep labels

Labels of pairs that do not rise along the trajectories of exact perturbations do not rise along
those of near perturbations.  So a segment of exact perturbations may be cut into short steps, and
near its points there are admissible perturbations such that no step raises a label.

## Main results

* `FurtherProofs.MonopoleKnot.IsLabelling.exists_forall_keepsLabels`: short steps.
* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_isAdmissiblePerturbation`: admissible
  perturbations, one after the other.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.Cylinder (frameCurl_add_smul)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {κ : Type*} [Fintype κ] {N : ℕ} {ρ ρ' E : ℝ}

/-- Weaker bounds for small one-forms. -/
private theorem isSmallForm_mono (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {c : Fin N → ℝ} {b : ℝ → Y → Fin 3 → ℝ}
    (h : IsSmallForm e ρ c b) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ') : IsSmallForm e ρ' c b := by
  refine ⟨h.contMDiff, fun j k t hjk => ?_, h.eq_zero⟩
  obtain rfl | h0 := hρ.eq_or_lt
  · have h1 : (fun s => (b s, 0)) = (0 : ℝ → MonopoleFloer.Field Y) := funext fun s =>
      eq_of_fieldNorm_sub_le_zero he (k := 0) ⟨h.contMDiff.comp (contMDiff_const.prodMk
        contMDiff_id), contMDiff_const⟩ ⟨contMDiff_const, contMDiff_const⟩
          ((congrArg (fieldNorm e 0) (sub_zero _)).trans_le
            (h.fieldNorm_timeDeriv_le 0 0 s (by simp)))
    rw [h1]
    refine le_of_eq_of_le ?_ hρ'
    have h2 : timeDeriv j (0 : ℝ → MonopoleFloer.Field Y) t = 0 :=
      Prod.ext (funext fun y => by cases j <;> simp [timeDeriv])
        (funext fun y => by cases j <;> simp [timeDeriv])
    rw [h2, fieldNorm_zero_right]
  · exact (h.fieldNorm_timeDeriv_le j k t (hjk.trans (inv_anti₀ h0 hρ'))).trans hρ'

variable {q : κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {B : ℕ → ℝ} {Λ : Type*}
  [Preorder Λ] {lab : Λ → Set (MonopoleFloer.Field Y)}

/-- The rule for blends up to larger one-forms is stronger. -/
theorem KeepsLabels.anti (h : KeepsLabels he u lab q B N ρ' E) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ') :
    KeepsLabels he u lab q B N ρ E where
  exists_mem := h.exists_mem
  exists_le := fun ⟨c, w, b, hw, hb, hp⟩ =>
    h.exists_le ⟨c, w, b, hw, isSmallForm_mono he hb hρ hρ', hp⟩

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hlab : IsLabelling he u lab) (hq : ∀ i, IsTame he u (q i))
  (h : KeepsLabels he u lab q B N 0 E)
include hu hu0 hlab hq h

/-- **Small changes** in a family of perturbations. -/
private theorem KeepsLabels.exists_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (Q : TameFamily he u V) {ε : κ → ℕ → V}
    (hε : ∀ i, Tendsto (ε i) atTop (𝓝 0)) : ∃ ρ > 0, ∀ᶠ n in atTop,
      KeepsLabels he u lab (fun i => q i + Q.map (ε i n)) B N ρ E := by
  refine h.exists_eventually hu hu0 (fun i => (isTameFamily_const he hu hu0 (hq i)).add hu hu0
    (Q.isTameFamily hu hu0 (hε i))) hq (fun i x hx => ?_) hlab
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  have h1 := ((hε i).norm.const_mul C).mul_const (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)
  rw [norm_zero, mul_zero, zero_mul] at h1
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) h1
  exact (congrArg (fieldNorm e 0) (add_sub_cancel_left _ _)).trans_le (hC _ x hx)

/-- The rule also holds up to a small one-form. -/
private theorem KeepsLabels.exists_pos : ∃ ρ > 0, KeepsLabels he u lab q B N ρ E := by
  obtain ⟨ρ, hρ, h1⟩ := h.exists_eventually hu hu0 (q := fun _ => q)
    (fun i => isTameFamily_const he hu hu0 (hq i)) hq (fun i x _ => by
      simp [fieldNorm_zero_right]) hlab
  exact ⟨ρ, hρ, h1.exists.choose_spec⟩

end

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- Exact perturbations are linear in the one-form. -/
private theorem exactPerturbation_add_smul {ξ η : Y → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (r : ℝ) :
    exactPerturbation he (ξ + r • η) = exactPerturbation he ξ + r • exactPerturbation he η :=
  funext fun _ => Prod.ext (funext₂ fun y k => frameCurl_add_smul hξ hη r k y)
    (by simp [exactPerturbation])

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {B : ℕ → ℝ} {N : ℕ} {E : ℝ} {Λ : Type*} [Preorder Λ] {lab : Λ → Set (MonopoleFloer.Field Y)}
  (hlab : IsLabelling he u lab)

omit [CompactSpace Y] [T2Space Y] in
/-- One perturbation, written several times. -/
private theorem KeepsLabels.const {κ : Type*} [Fintype κ]
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {ρ : ℝ}
    (h : KeepsLabels he u lab (fun _ : Unit => q) B N ρ E) (hB : 1 ≤ B 0) :
    KeepsLabels he u lab (fun _ : κ => q) B N ρ E where
  exists_mem {w x} _ hw hx h1 := h.exists_mem (w := fun _ => 1) (fun _ => zero_le_one) (by simp)
    (by simpa [← Finset.sum_smul, hw] using hx) h1
  exists_le := by
    rintro p z l ⟨c, w, b, hw, hb, hp⟩ hz hE hl
    refine h.exists_le ⟨c, fun _ _ => 1, b, ⟨fun _ => contDiff_const, fun _ _ => zero_le_one,
      fun _ => by simp, fun _ k t => ?_, fun _ _ _ => deriv_const _ _⟩, hb, fun t x => ?_⟩ hz hE hl
    · obtain _ | k := k
      · simpa using hB
      · obtain ⟨i⟩ : Nonempty κ := by
          by_contra h1
          rw [not_nonempty_iff] at h1
          simpa using hw.sum_eq_one 0
        simpa [iteratedDeriv_const] using (abs_nonneg _).trans (hw.abs_iteratedDeriv_le i (k + 1) t)
    · rw [hp, ← Finset.sum_smul, hw.sum_eq_one]
      simp

include hu hu0 hlab

/-- **Short steps** on a segment of exact perturbations do not raise the labels. -/
theorem IsLabelling.exists_forall_keepsLabels {ξ ξ' : Y → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ')
    (hB : 1 ≤ B 0) (h : ∀ s ∈ Icc (0 : ℝ) 1, KeepsLabels he u lab
      (fun _ : Unit => exactPerturbation he (ξ + s • (ξ' - ξ))) B N 0 E) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s' - s| ≤ δ → KeepsLabels he u lab
      ![exactPerturbation he (ξ + s • (ξ' - ξ)), exactPerturbation he (ξ + s' • (ξ' - ξ)),
        exactPerturbation he (ξ + s • (ξ' - ξ)), exactPerturbation he (ξ + s' • (ξ' - ξ))]
          B N 0 E := by
  by_contra! h0
  choose s hs s' hs' hss h1 using fun n : ℕ => h0 (1 / (n + 1)) (by positivity)
  obtain ⟨a, ha, φ, hφ, hφa⟩ := isCompact_Icc.tendsto_subseq hs
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (ξ' - ξ) := hξ'.sub hξ
  have hq : IsTame he u (exactPerturbation he (ξ + a • (ξ' - ξ))) :=
    isTame_exactPerturbation (hξ.add ((a • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hη))
  obtain ⟨Q, hQ⟩ := (isTame_exactPerturbation (he := he) (u := u) hη).exists_tameFamily
  have h2 : Tendsto (fun n => s' (φ n)) atTop (𝓝 a) := by
    have h3 : Tendsto (fun n => s' n - s n) atTop (𝓝 0) :=
      squeeze_zero_norm hss tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using hφa.add (h3.comp hφ.tendsto_atTop)
  have h3 (r : ℝ) : exactPerturbation he (ξ + r • (ξ' - ξ)) =
      exactPerturbation he (ξ + a • (ξ' - ξ)) + Q.map (r - a) := by
    rw [hQ, exactPerturbation_add_smul hξ hη, exactPerturbation_add_smul hξ hη]
    module
  obtain ⟨ρ, hρ, h4⟩ := ((h a ha).const (κ := Fin 4) hB).exists_add hu hu0 hlab (fun _ => hq) Q
    (ε := ![fun n => s (φ n) - a, fun n => s' (φ n) - a, fun n => s (φ n) - a,
      fun n => s' (φ n) - a]) (by
        have h5 := tendsto_sub_nhds_zero_iff.2 hφa
        have h6 := tendsto_sub_nhds_zero_iff.2 h2
        simp only [Fin.forall_fin_succ]
        exact ⟨h5, h6, h5, h6, nofun⟩)
  obtain ⟨n, hn⟩ := h4.exists
  refine h1 (φ n) (Eq.subst (motive := (KeepsLabels he u lab · B N 0 E)) (funext ?_)
    (hn.anti le_rfl hρ.le))
  simp only [Fin.forall_fin_succ]
  exact ⟨(h3 _).symm, (h3 _).symm, (h3 _).symm, (h3 _).symm, nofun⟩

/-- **Admissible perturbations** near exact ones, one after the other, such that the trajectories
for blends of two neighbours do not raise the labels. -/
theorem KeepsLabels.exists_isAdmissiblePerturbation [ConnectedSpace Y] {ξ : ℕ → Y → Fin 3 → ℝ}
    (hξ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (ξ i)) {M : ℕ}
    (h : ∀ i < M, KeepsLabels he u lab ![exactPerturbation he (ξ i),
      exactPerturbation he (ξ (i + 1)), exactPerturbation he (ξ i),
        exactPerturbation he (ξ (i + 1))] B N 0 E)
    {P : ℕ → (MonopoleFloer.Field Y → MonopoleFloer.Field Y) → Prop}
    (hP : ∀ i q, IsTame he u q → P i q → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] (Q : TameFamily he u E) (ε : ℕ → E), Tendsto ε atTop (𝓝 0) →
        (∀ n c, IsCriticalPoint he u (q + Q.map (ε n)) c →
          IsNondegenerate he u (q + Q.map (ε n)) c) → ∃ n, P i (q + Q.map (ε n)))
    (hP0 : ∀ i, P i (exactPerturbation he (ξ i))) :
    ∃ q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y,
      (∀ i, IsTame he u (q i) ∧ P i (q i) ∧ IsAdmissiblePerturbation he u (q i)) ∧
      ∃ ρ > 0, ∀ i < M, KeepsLabels he u lab ![exactPerturbation he (ξ i),
        exactPerturbation he (ξ (i + 1)), q i, q (i + 1)] B N ρ E := by
  let c (i : ℕ) : MonopoleFloer.Field Y → MonopoleFloer.Field Y := exactPerturbation he (ξ i)
  have hc (i : ℕ) : IsTame he u (c i) := isTame_exactPerturbation (hξ i)
  let K (i : ℕ) (q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (ρ : ℝ) : Prop :=
    KeepsLabels he u lab ![c i, c (i + 1), q, q'] B N ρ E
  have hK (i : ℕ) {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q)
      (hq' : IsTame he u q') (h : K i q q' 0) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [CompleteSpace V] (Q : TameFamily he u V) {ε : ℕ → V} (hε : Tendsto ε atTop (𝓝 0)) :
      ∀ᶠ n in atTop, K i (q + Q.map (ε n)) q' 0 ∧ K i q (q' + Q.map (ε n)) 0 := by
    have h0 : Tendsto (0 : ℕ → V) atTop (𝓝 0) := tendsto_const_nhds
    have h2 {ε ε' : ℕ → V} (hε : Tendsto ε atTop (𝓝 0)) (hε' : Tendsto ε' atTop (𝓝 0)) :
        ∀ᶠ n in atTop, K i (q + Q.map (ε n)) (q' + Q.map (ε' n)) 0 := by
      obtain ⟨ρ, hρ, h1⟩ := KeepsLabels.exists_add hu hu0 hlab (q := ![c i, c (i + 1), q, q'])
        (by simp only [Fin.forall_fin_succ]; exact ⟨hc i, hc (i + 1), hq, hq', nofun⟩) h Q
        (ε := ![0, 0, ε, ε']) (by
          simp only [Fin.forall_fin_succ]
          exact ⟨h0, h0, hε, hε', nofun⟩)
      refine h1.mono fun n hn => Eq.subst (motive := (KeepsLabels he u lab · B N 0 E)) (funext ?_)
        (hn.anti le_rfl hρ.le)
      simp only [Fin.forall_fin_succ]
      exact ⟨by simp, by simp, rfl, rfl, nofun⟩
    filter_upwards [h2 hε h0, h2 h0 hε] with n h3 h4
    simp only [Pi.zero_apply, map_zero, add_zero] at h3 h4
    exact ⟨h3, h4⟩
  have key (i : ℕ) {S : (MonopoleFloer.Field Y → MonopoleFloer.Field Y) → Prop} (hS0 : S (c i))
      (hS : ∀ q, IsTame he u q → S q → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
        [CompleteSpace V] (Q : TameFamily he u V) (ε : ℕ → V), Tendsto ε atTop (𝓝 0) →
          ∀ᶠ n in atTop, S (q + Q.map (ε n))) :
      ∃ q, (IsTame he u q ∧ P i q ∧ IsAdmissiblePerturbation he u q) ∧ S q := by
    have h1 := exists_isAdmissiblePerturbation_of_tendsto hu hu0 (hc i) (hξ i) (fun _ _ => rfl)
      (P := fun q => P i q ∧ S q) (fun q hq h2 V _ _ _ Q ε hε hn => by
        obtain ⟨m, hm⟩ := eventually_atTop.1 (hS q hq h2.2 V Q ε hε)
        obtain ⟨n, hn⟩ := hP i q hq h2.1 V Q (fun n => ε (n + m))
          (hε.comp (tendsto_add_atTop_nat m)) fun n => hn (n + m)
        exact ⟨n + m, hn, hm _ (Nat.le_add_left m n)⟩) ⟨hP0 i, hS0⟩
    exact h1.imp fun _ h => ⟨⟨h.1, h.2.1.1, h.2.2⟩, h.2.1.2⟩
  let S (i : ℕ) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) : Prop :=
    (IsTame he u q ∧ P i q ∧ IsAdmissiblePerturbation he u q) ∧ (i < M → K i q (c (i + 1)) 0)
  obtain ⟨q₀, hq₀⟩ : ∃ q, S 0 q := key 0 (h 0) fun q hq h1 V _ _ _ Q ε hε =>
    eventually_imp_distrib_left.2 fun h2 =>
      (hK 0 hq (hc 1) (h1 h2) Q hε).mono fun _ h3 => h3.1
  have step (i : ℕ) (q : {q // S i q}) : ∃ q' : {q // S (i + 1) q}, i < M → K i q q' 0 := by
    obtain ⟨q', h1, h2, h3⟩ := key (i + 1) (S := fun q' => (i < M → K i q q' 0) ∧
      (i + 1 < M → K (i + 1) q' (c (i + 2)) 0)) ⟨q.2.2, h (i + 1)⟩
        fun q' hq' h1 V _ _ _ Q ε hε =>
          (eventually_imp_distrib_left.2 fun h2 =>
            (hK i q.2.1.1 hq' (h1.1 h2) Q hε).mono fun _ h3 => h3.2).and
          (eventually_imp_distrib_left.2 fun h2 =>
            (hK (i + 1) hq' (hc (i + 2)) (h1.2 h2) Q hε).mono fun _ h3 => h3.1)
    exact ⟨⟨q', h1, h3⟩, h2⟩
  choose f hf using step
  let q (i : ℕ) : {q // S i q} := Nat.rec ⟨q₀, hq₀⟩ f i
  refine ⟨fun i => (q i).1, fun i => (q i).2.1, ?_⟩
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range M, K i (q i).1 (q (i + 1)).1 ρ := by
    refine (Finset.eventually_all _).2 fun i hi => ?_
    have h2 : K i (q i).1 (q (i + 1)).1 0 := hf i (q i) (Finset.mem_range.1 hi)
    obtain ⟨ρ, hρ, h3⟩ := KeepsLabels.exists_pos hu hu0 hlab
      (q := ![c i, c (i + 1), (q i).1, (q (i + 1)).1]) (by
        simp only [Fin.forall_fin_succ]
        exact ⟨hc i, hc (i + 1), (q i).2.1.1, (q (i + 1)).2.1.1, nofun⟩) h2
    filter_upwards [Ioc_mem_nhdsGT hρ] with ρ' hρ' using h3.anti hρ'.1.le hρ'.2
  obtain ⟨ρ, hρ, h2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ρ, h2, fun i hi => hρ i (Finset.mem_range.2 hi)⟩

end FurtherProofs.MonopoleKnot
