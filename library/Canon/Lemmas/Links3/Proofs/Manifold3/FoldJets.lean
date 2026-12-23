/-
Folds of maps of 3-manifolds to the plane and nondegenerate critical points of families.
-/
import Canon.Lemmas.Links3.Manifold3.PlaneMapGraph
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphSlice
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Other.Proofs.Lemmas.Analysis.BirthJet
import Canon.Other.Proofs.Lemmas.Manifold.MorseLemmaTwo
import Canon.Published3.Manifold3.PlaneMap

/-!
# Folds as nondegenerate critical points of families

Let a map of a 3-manifold to the plane be `(t, w) ↦ (t, g (t, w))` in local coordinates.

## Main results

* `Published3.Links.FoldJets.isFold_iff`: the fold points are the nondegenerate critical points of
  the functions `w ↦ g (t, w)`.
* `Published3.Links.FoldJets.isDegenerateJet_coord_iff`,
  `Published3.Links.FoldJets.isBadJet_coord_iff`: the jets of a family in other coordinates.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.BirthJet

noncomputable section

namespace Published3.Links.FoldJets

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × E → ℝ}

/-- The derivative of the functions of a family. -/
theorem hasFDerivAt_slice (hg : ContDiff ℝ ∞ g) (q : ℝ × E) :
    HasFDerivAt (fun w => g (q.1, w)) (spaceD g q) q.2 :=
  (hg.differentiable (by simp) q).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)

/-- The second derivative of the functions of a family. -/
theorem hasFDerivAt_fderiv_slice (hg : ContDiff ℝ ∞ g) (q : ℝ × E) (v : E) :
    HasFDerivAt (fun w => fderiv ℝ (fun w => g (q.1, w)) w v) (spaceD (dir v g) q) q.2 := by
  have h1 : (fun w => fderiv ℝ (fun w => g (q.1, w)) w v) = fun w => dir v g (q.1, w) :=
    funext fun w => by rw [(hasFDerivAt_slice hg (q.1, w)).fderiv]; rfl
  rw [h1]
  exact hasFDerivAt_slice (contDiffOn_univ.1 (contDiffOn_dir isOpen_univ hg.contDiffOn v)) q

end Slices

section Coordinates

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {U : Set (ℝ × E)} {G : ℝ × E → ℝ} {g : ℝ × E' → ℝ} {h : ℝ → ℝ}
  {ε : E' ≃L[ℝ] E} {p : ℝ × E'}

/-- The derivative of a family in other coordinates. -/
theorem fderiv_coord (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hp : (h p.1, ε p.2) ∈ U)
    (hh : DifferentiableAt ℝ h p.1) (hg : g =ᶠ[𝓝 p] fun q => G (h q.1, ε q.2)) (t : ℝ) (v : E') :
    fderiv ℝ g p (t, v) = fderiv ℝ G (h p.1, ε p.2) (t * deriv h p.1, ε v) := by
  have h1 : HasFDerivAt (fun q : ℝ × E' => (h q.1, ε q.2))
      (((fderiv ℝ h p.1).comp (.fst ℝ ℝ E')).prod ((ε : E' →L[ℝ] E).comp (.snd ℝ ℝ E'))) p :=
    (hh.hasFDerivAt.comp p hasFDerivAt_fst).prodMk ((ε : E' →L[ℝ] E).hasFDerivAt.comp p
      hasFDerivAt_snd)
  have h2 : HasFDerivAt (fun q => G (h q.1, ε q.2)) _ p :=
    HasFDerivAt.comp p (differentiableAt_of_mem hU hG hp).hasFDerivAt h1
  rw [hg.fderiv_eq, h2.fderiv]
  show fderiv ℝ G _ (fderiv ℝ h p.1 t, ε v) = _
  rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul t, ← map_smul, smul_eq_mul, mul_one]

/-- The differential in space in other coordinates. -/
theorem spaceD_coord (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hp : (h p.1, ε p.2) ∈ U)
    (hh : DifferentiableAt ℝ h p.1) (hg : g =ᶠ[𝓝 p] fun q => G (h q.1, ε q.2)) (v : E') :
    spaceD g p v = spaceD G (h p.1, ε p.2) (ε v) :=
  (fderiv_coord hU hG hp hh hg 0 v).trans (by rw [zero_mul]; rfl)

/-- The derivative in time in other coordinates. -/
theorem timeD_coord (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hp : (h p.1, ε p.2) ∈ U)
    (hh : DifferentiableAt ℝ h p.1) (hg : g =ᶠ[𝓝 p] fun q => G (h q.1, ε q.2)) :
    timeD g p = deriv h p.1 * timeD G (h p.1, ε p.2) := by
  refine (fderiv_coord hU hG hp hh hg 1 0).trans ?_
  have h1 : ((1 * deriv h p.1, ε 0) : ℝ × E) = deriv h p.1 • ((1 : ℝ), (0 : E)) := by simp
  rw [h1, map_smul, smul_eq_mul]
  rfl

variable (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hp : (h p.1, ε p.2) ∈ U)
  (hh : ContDiff ℝ ∞ h) (hg : g =ᶠ[𝓝 p] fun q => G (h q.1, ε q.2))
include hU hG hp hh hg

/-- The derivatives in space in one direction in other coordinates. -/
theorem dir_coord (v : E') : dir v g =ᶠ[𝓝 p] fun q => dir (ε v) G (h q.1, ε q.2) := by
  have hc : ContinuousAt (fun q : ℝ × E' => (h q.1, ε q.2)) p :=
    ((hh.continuous.comp continuous_fst).prodMk
      (ε.continuous.comp continuous_snd)).continuousAt
  filter_upwards [hg.eventuallyEq_nhds, hc (hU.mem_nhds hp)] with q hq hqU
  exact spaceD_coord hU hG hqU (hh.differentiable (by simp) _) hq v

/-- Critical points in space in other coordinates. -/
theorem spaceD_eq_zero_coord_iff : spaceD g p = 0 ↔ spaceD G (h p.1, ε p.2) = 0 := by
  have h1 := spaceD_coord hU hG hp (hh.differentiable (by simp) _) hg
  refine ⟨fun h0 => ContinuousLinearMap.ext fun w => ?_, fun h0 => ContinuousLinearMap.ext
    fun v => (h1 v).trans (by rw [h0]; rfl)⟩
  obtain ⟨v, rfl⟩ := ε.surjective w
  rw [← h1 v, h0]
  rfl

/-- Degenerate critical points in space in other coordinates. -/
theorem isDegenerateJet_coord_iff (v : E') :
    IsDegenerateJet g p v ↔ IsDegenerateJet G (h p.1, ε p.2) (ε v) := by
  rw [IsDegenerateJet, IsDegenerateJet, spaceD_eq_zero_coord_iff hU hG hp hh hg,
    spaceD_eq_zero_coord_iff hU (contDiffOn_dir hU hG _) hp hh (dir_coord hU hG hp hh hg v),
    Ne, Ne, map_eq_zero_iff ε ε.injective]

/-- Bad points in other coordinates. -/
theorem isBadJet_coord_iff (h1 : deriv h p.1 ≠ 0) :
    IsBadJet g p ↔ IsBadJet G (h p.1, ε p.2) := by
  have key : ∀ v, (IsDegenerateJet g p v ∧
      (dir v (dir v (dir v g)) p = 0 ∨ timeD (dir v g) p = 0)) ↔
      (IsDegenerateJet G (h p.1, ε p.2) (ε v) ∧
        (dir (ε v) (dir (ε v) (dir (ε v) G)) (h p.1, ε p.2) = 0 ∨
          timeD (dir (ε v) G) (h p.1, ε p.2) = 0)) := fun v => by
    have e1 := dir_coord hU hG hp hh hg v
    have c1 := contDiffOn_dir hU hG (ε v)
    have e2 := dir_coord hU c1 hp hh e1 v
    have e3 := dir_coord hU (contDiffOn_dir hU c1 (ε v)) hp hh e2 v
    rw [isDegenerateJet_coord_iff hU hG hp hh hg, e3.self_of_nhds,
      timeD_coord hU c1 hp (hh.differentiable (by simp) _) e1, mul_eq_zero, or_iff_right h1]
  exact ⟨fun ⟨v, hv⟩ => ⟨ε v, (key v).1 hv⟩,
    fun ⟨w, hw⟩ => ⟨ε.symm w, (key _).2 (by simpa using hw)⟩⟩

end Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : M → ℝ × ℝ} {P : ℝ × ℝ × ℝ → M} {g : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}

/-- The second derivative of the functions of a family. -/
theorem fderiv_fderiv_slice (hg : ContDiff ℝ ∞ g) (u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun w => g (q.1, w)) q.2 u v = spaceD (dir v g) q u := by
  have hc : DifferentiableAt ℝ (fderiv ℝ fun w => g (q.1, w)) q.2 :=
    ((hg.comp (contDiff_const.prodMk contDiff_id)).fderiv_right (m := ∞)
      (by simp)).differentiable (by simp) _
  have h1 := (hc.hasFDerivAt.clm_apply (hasFDerivAt_const v q.2)).unique
    (hasFDerivAt_fderiv_slice hg q v)
  simpa using DFunLike.congr_fun h1 u

/-- The change of the last two coordinates `(v, w)` to `(v - w, v + w)`. -/
def turn : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ ℝ × ℝ × ℝ where
  toFun p := (p.1, p.2.1 - p.2.2, p.2.1 + p.2.2)
  invFun p := (p.1, (p.2.1 + p.2.2) / 2, (p.2.2 - p.2.1) / 2)
  left_inv p := Prod.ext rfl (Prod.ext (by simp) (by simp))
  right_inv p := Prod.ext rfl (Prod.ext (by simp; ring) (by simp; ring))
  contMDiff_toFun := (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
    (p.1, p.2.1 - p.2.2, p.2.1 + p.2.2)).contMDiff
  contMDiff_invFun := (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
    (p.1, (p.2.1 + p.2.2) / 2, (p.2.2 - p.2.1) / 2)).contMDiff

/-- **A nondegenerate critical point is a fold point.** -/
theorem isFold_of_nondegenerate (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ P q)
    (hg : ContDiff ℝ ∞ g) (hF : ∀ᶠ p in 𝓝 q, F (P p) = (p.1, g p)) (h0 : spaceD g q = 0)
    (hnd : ∀ v, ¬ IsDegenerateJet g q v) :
    PlaneMap.IsDefiniteFold F (P q) ∨ PlaneMap.IsIndefiniteFold F (P q) := by
  obtain ⟨ψ, σ, τ, φ, hq, -, hψq, hσ, hτ, hψ, hψ', hφ, -, he⟩ :=
    Canon.exists_morse_chart_family isOpen_univ hg.contDiffOn (mem_univ q)
      ((hasFDerivAt_slice hg q).fderiv.trans h0) ((injective_iff_map_eq_zero _).2 fun u hu => by
        by_contra hne
        refine hnd u ⟨hne, h0, ContinuousLinearMap.ext fun v => ?_⟩
        rw [spaceD_dir_comm isOpen_univ hg.contDiffOn (mem_univ q), ← fderiv_fderiv_slice hg, hu])
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨κ, h1, h2, h3⟩ := PlaneMap.exists_parametrization (F := F)
    (R := fun p => (p.1, φ p.1 + σ * p.2.1 ^ 2 + τ * p.2.2 ^ 2)) hP
    (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn ψ hψ.contMDiffOn hψ'.contMDiffOn hq) (by
      filter_upwards [hF, ψ.open_source.mem_nhds hq] with p hp hps
      obtain ⟨e1, e2⟩ := he p hps
      rw [hp, e2, ← e1])
  rw [hψq] at h1 h2 h3
  rw [← h2]
  rcases eq_or_ne τ σ with rfl | hne
  · exact Or.inl (PlaneMap.hasForm_of_graph (Q := fun p => p.1 ^ 2 + p.2 ^ 2) (by simp) h1 hσ0 hφ
      (h3.mono fun p hp => by rw [hp, mul_add, add_assoc]))
  · obtain rfl : τ = -σ := by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        first | exact absurd rfl hne | norm_num
    obtain ⟨κ', h4, h5, h6⟩ := PlaneMap.exists_parametrization (F := F)
      (R := fun p => (p.1, φ p.1 + σ * (p.2.1 * p.2.2))) h1 (turn.isLocalDiffeomorph _)
      (h3.mono fun p hp => by
        rw [hp]
        refine Prod.ext rfl ?_
        show _ = φ p.1 + σ * ((p.2.1 - p.2.2) * (p.2.1 + p.2.2))
        ring)
    have h7 : turn (q.1, 0) = (q.1, 0) :=
      Prod.ext rfl (Prod.ext (sub_zero (0 : ℝ)) (add_zero (0 : ℝ)))
    rw [h7] at h4 h5 h6
    rw [← h5]
    exact Or.inr (PlaneMap.hasForm_of_graph (Q := fun p => p.1 * p.2) (by simp) h4 hσ0 hφ h6)

/-- A fold point in coordinates of which the first is the first component of the map. -/
theorem exists_bilinear_of_isFold {x : M}
    (hF : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).1) x ≠ 0)
    (h : PlaneMap.IsDefiniteFold F x ∨ PlaneMap.IsIndefiniteFold F x) :
    ∃ (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (κ : ℝ × ℝ × ℝ → M) (ψ : ℝ → ℝ),
      (∀ u, (B + B.flip) u = 0 → u = 0) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ ((F x).1, 0) ∧ κ ((F x).1, 0) = x ∧
      ∀ᶠ p in 𝓝 ((F x).1, (0 : ℝ × ℝ)), F (κ p) = (p.1, ψ p.1 + B p.2 p.2) := by
  rcases h with h | h
  · obtain ⟨r, hr, κ, ψ, h1, h2, -, h3⟩ := (PlaneMap.hasForm_sq_add_sq_iff_exists_graph hF).1 h
    refine ⟨r • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)), κ, ψ,
      fun u hu => ?_, h1, h2, h3.mono fun p hp => by rw [hp]; simp [sq, mul_add]⟩
    have e1 := DFunLike.congr_fun hu (1, 0)
    have e2 := DFunLike.congr_fun hu (0, 1)
    simp [← two_mul, hr] at e1 e2
    exact Prod.ext e1 e2
  · obtain ⟨κ, ψ, h1, h2, -, h3⟩ := (PlaneMap.hasForm_mul_iff_exists_graph one_ne_zero hF).1 h
    refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ), κ, ψ,
      fun u hu => ?_, h1, h2, h3.mono fun p hp => by rw [hp]; simp⟩
    have e1 := DFunLike.congr_fun hu (1, 0)
    have e2 := DFunLike.congr_fun hu (0, 1)
    simp at e1 e2
    exact Prod.ext e2 e1

/-- The first component of the map is regular. -/
theorem mfderiv_fst_ne_zero (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ P q)
    (hF : ∀ᶠ p in 𝓝 q, F (P p) = (p.1, g p)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).1) (P q) ≠ 0 := by
  intro h0
  have h1 : (fun y => (F y).1) =ᶠ[𝓝 (P q)] Prod.fst ∘ hP.localInverse := by
    have h3 : Tendsto hP.localInverse (𝓝 (P q)) (𝓝 q) := by
      have h := hP.localInverse_contMDiffAt.continuousAt.tendsto
      rwa [hP.localInverse_left_inv hP.localInverse_mem_target] at h
    filter_upwards [h3.eventually hF, hP.localInverse_eventuallyEq_right] with y hy1 hy2
    have hy3 : P (hP.localInverse y) = y := hy2
    rw [hy3] at hy1
    rw [hy1]
    rfl
  have h2 : (fun y => (F y).1) ∘ P =ᶠ[𝓝 q] Prod.fst := hF.mono fun p hp => by
    show (F (P p)).1 = p.1
    rw [hp]
  have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).1) (P q) := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ h1
    exact (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst).comp _
      (hP.localInverse_mdifferentiableAt (by simp))
  have h4 := h3.hasMFDerivAt.comp q (hP.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h0] at h4
  have h5 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ((fun y => (F y).1) ∘ P) q
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).hasMFDerivAt.congr_of_eventuallyEq h2
  have h6 := DFunLike.congr_fun (hasMFDerivAt_unique h4 h5) ((1, 0) : ℝ × ℝ × ℝ)
  exact zero_ne_one (α := ℝ) h6

/-- Two parametrizations near the same point differ by a local diffeomorphism. -/
theorem exists_change {κ : ℝ × ℝ × ℝ → M} {R : ℝ × ℝ × ℝ → ℝ × ℝ} {a : ℝ × ℝ × ℝ}
    (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ P q)
    (hF : ∀ᶠ p in 𝓝 q, F (P p) = (p.1, g p))
    (hκ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ a)
    (he : ∀ᶠ p in 𝓝 a, F (κ p) = R p) (ha : κ a = P q) :
    ∃ θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ θ ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ θ a ∧ θ a = q ∧
      ∀ᶠ p in 𝓝 a, P (θ p) = κ p ∧ ((θ p).1, g (θ p)) = R p := by
  have hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (hP.localInverse ∘ κ) a := by
    have h1 := hP.localInverse_isLocalDiffeomorphAt
    rw [← ha] at h1
    exact IsLocalDiffeomorphAt.comp (hf := hκ) (hg := h1)
  have hχa : (hP.localInverse ∘ κ) a = q := by
    rw [comp_apply, ha, hP.localInverse_left_inv hP.localInverse_mem_target]
  obtain ⟨θ, hθ, hθe⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := hP.localInverse ∘ κ) (p := a) (by
      obtain ⟨Ψ, h0, he⟩ := hχ
      filter_upwards [Ψ.open_source.mem_nhds h0] with p hp
      exact contMDiffAt_iff_contDiffAt.1 ((Ψ.contMDiffOn.contMDiffAt
        (Ψ.open_source.mem_nhds hp)).congr_of_eventuallyEq
          (he.eventuallyEq_of_mem (Ψ.open_source.mem_nhds hp))))
  refine ⟨θ, hθ, Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hχ hθe.symm,
    hθe.self_of_nhds.trans hχa, ?_⟩
  have h1 : Tendsto κ (𝓝 a) (𝓝 (P q)) := by
    have h := hκ.contMDiffAt.continuousAt.tendsto
    rwa [ha] at h
  have h2 : Tendsto (hP.localInverse ∘ κ) (𝓝 a) (𝓝 q) := by
    have h := hχ.contMDiffAt.continuousAt.tendsto
    rwa [hχa] at h
  filter_upwards [he, h1.eventually hP.localInverse_eventuallyEq_right, h2.eventually hF, hθe]
    with p hp1 hp2 hp3 hp5
  have hp4 : P ((hP.localInverse ∘ κ) p) = κ p := hp2
  rw [hp5]
  exact ⟨hp4, hp3.symm.trans (by rw [hp4, hp1])⟩

/-- **A fold point is a nondegenerate critical point.** -/
theorem not_isDegenerateJet_of_isFold
    (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ P q) (hg : ContDiff ℝ ∞ g)
    (hF : ∀ᶠ p in 𝓝 q, F (P p) = (p.1, g p))
    (h : PlaneMap.IsDefiniteFold F (P q) ∨ PlaneMap.IsIndefiniteFold F (P q)) (v : ℝ × ℝ) :
    ¬ IsDegenerateJet g q v := by
  obtain ⟨B, κ, ψ, hB, hκ, hκq, he⟩ := exists_bilinear_of_isFold (mfderiv_fst_ne_zero hP hF) h
  rw [show (F (P q)).1 = q.1 by rw [hF.self_of_nhds]] at hκ hκq he
  obtain ⟨θ, -, hθ, hθq, hθe⟩ := exists_change hP hF hκ he hκq
  replace hθe := hθe.mono fun p hp => Prod.ext_iff.1 hp.2
  have hφ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun w => (θ (q.1, w)).2) 0 := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hθ
    exact Manifold.isLocalDiffeomorphAt_snd_comp_prodMk_of_eventually hθ
      (hθe.mono fun p hp => hp.1)
  have hφ0 : (θ (q.1, (0 : ℝ × ℝ))).2 = q.2 := by rw [hθq]
  have hf : ContDiff ℝ ∞ fun w => g (q.1, w) := hg.comp (contDiff_const.prodMk contDiff_id)
  have he : (fun w => g (q.1, w)) ∘ (fun w => (θ (q.1, w)).2) =ᶠ[𝓝 0] fun w => ψ q.1 + B w w := by
    have h1 : Tendsto (fun w : ℝ × ℝ => (q.1, w)) (𝓝 0) (𝓝 (q.1, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [h1.eventually hθe] with w hw
    rw [← hw.2]
    exact congrArg g (Prod.ext hw.1.symm rfl)
  have hnd := (Manifold.isNondegenerateCriticalPoint_iff_comp_of_isLocalDiffeomorphAt
    (f := fun w => g (q.1, w)) hφ (Eventually.of_forall fun w => hf.contMDiff.contMDiffAt)).2 ?_
  · have h1 := Manifold.isNondegenerateCriticalPoint_iff_fderiv.1 hnd
    rintro ⟨hv, -, hv2⟩
    simp only [hφ0] at h1
    obtain ⟨u, hu⟩ := h1.2 v hv
    rw [fderiv_fderiv_slice hg, spaceD_dir_comm isOpen_univ hg.contDiffOn (mem_univ q), hv2] at hu
    exact hu rfl
  · have h1 : HasFDerivAt (fun w => ψ q.1 + B w w) ((B + B.flip) 0) 0 :=
      (SecondDerivative.hasFDerivAt_bilin_self B 0).const_add _
    rw [map_zero] at h1
    refine ⟨⟨(h1.congr_of_eventuallyEq he).differentiableAt, by rw [he.fderiv_eq, h1.fderiv]⟩,
      fun u hu => ?_⟩
    by_contra! h0
    refine hu (hB u (ContinuousLinearMap.ext fun v => ?_))
    rw [zero_apply, ← h0 v, (he.fderiv (𝕜 := ℝ)).fderiv_eq]
    have h2 : fderiv ℝ (fun w => ψ q.1 + B w w) = fderiv ℝ fun w => B w w :=
      funext fun w => fderiv_const_add _
    rw [h2, SecondDerivative.fderiv_fderiv_bilin_self]

/-- **The fold points are the nondegenerate critical points.** -/
theorem isFold_iff (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ P q) (hg : ContDiff ℝ ∞ g)
    (hF : ∀ᶠ p in 𝓝 q, F (P p) = (p.1, g p)) (h0 : spaceD g q = 0) :
    PlaneMap.IsDefiniteFold F (P q) ∨ PlaneMap.IsIndefiniteFold F (P q) ↔
      ∀ v, ¬ IsDegenerateJet g q v :=
  ⟨not_isDegenerateJet_of_isFold hP hg hF, isFold_of_nondegenerate hP hg hF h0⟩

end Published3.Links.FoldJets
