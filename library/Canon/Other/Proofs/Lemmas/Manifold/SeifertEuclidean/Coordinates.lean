import Canon.Other.Proofs.Lemmas.Manifold.SeifertEuclidean.Tube
import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A pair of functions cutting out the core of a solid torus in space

The core of an embedded solid torus in `ℝ³` is the zero set of a complex function that is `1` far
away and is the disc coordinate, up to a factor without zeros, near the core: the lines spanned by
`(w, c)`, `c = max 0 (1/2 - ‖w‖)`, in `ℂ × ℂ` form a bundle on all of space that is constant far
away, hence has a section without zeros, found by projecting along translations.

## Main results

* `Canon.SeifertEuclidean.exists_fixed_ne_zero`
* `Canon.SeifertEuclidean.exists_coordinates`
-/

noncomputable section

open Set Topology Filter Metric ComplexConjugate

namespace Canon.SeifertEuclidean

/-- The radial retraction of space onto the ball of radius `R`. -/
def retractBall (R : ℝ) (x : Space) : Space := (R / max R ‖x‖) • x

theorem continuous_retractBall {R : ℝ} (hR : 0 < R) : Continuous (retractBall R) :=
  (continuous_const.div (continuous_const.max continuous_norm) fun _ =>
    (hR.trans_le (le_max_left _ _)).ne').smul continuous_id

theorem retractBall_of_norm_le {R : ℝ} (hR : 0 < R) {x : Space} (h : ‖x‖ ≤ R) :
    retractBall R x = x := by
  rw [retractBall, max_eq_left h, div_self hR.ne', one_smul]

theorem norm_retractBall {R : ℝ} (hR : 0 < R) (x : Space) :
    ‖retractBall R x‖ = min R ‖x‖ := by
  rcases le_total ‖x‖ R with h | h
  · rw [retractBall_of_norm_le hR h, min_eq_right h]
  · rw [retractBall, norm_smul, max_eq_right h, min_eq_left h, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR.le (norm_nonneg _)), div_mul_cancel₀ _ (hR.trans_le h).ne']

theorem retractBall_retractBall {R : ℝ} (hR : 0 < R) (x : Space) :
    retractBall R (retractBall R x) = retractBall R x :=
  retractBall_of_norm_le hR ((norm_retractBall hR x).trans_le (min_le_left _ _))

/-- A continuous family of homogeneous idempotent maps that factors through a ball has a field of
fixed vectors without zeros that factors through the ball. -/
theorem exists_fixed_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {P : Space → V → V} (hP : Continuous fun q : Space × V => P q.1 q.2)
    (hsmul : ∀ x (a : ℝ) v, P x (a • v) = a • P x v) (hidem : ∀ x v, P x (P x v) = P x v)
    {R : ℝ} (hR : 0 < R) (hret : ∀ x, P (retractBall R x) = P x) {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hfix : P 0 v₀ = v₀) :
    ∃ s : C(Space, V), ∀ x, s x ≠ 0 ∧ P x (s x) = s x ∧ s (retractBall R x) = s x := by
  let f : ℝ × Space × V → V := fun q => P (q.1 • q.2.1) q.2.2
  have hf : Continuous f := hP.comp
    ((continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (closedBall (0 : Space) R ×ˢ sphere (0 : V) 1)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
  obtain ⟨δ, hδ, hstep⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  -- carry the vector along the radii, projecting at every small step
  let g : ℕ → Space → V := fun j => Nat.rec (fun _ => v₀)
    (fun i gi x => P (((i + 1 : ℕ) / N : ℝ) • retractBall R x) (gi x)) j
  have hgc : ∀ j, Continuous (g j) := fun j => by
    induction j with
    | zero => exact continuous_const
    | succ i ih =>
      exact hP.comp (((continuous_const (y := ((i + 1 : ℕ) / N : ℝ))).smul
        (continuous_retractBall hR)).prodMk ih)
  have hgood : ∀ (x : Space) (j : ℕ), j ≤ N →
      g j x ≠ 0 ∧ P ((j / N : ℝ) • retractBall R x) (g j x) = g j x := fun x j hj => by
    induction j with
    | zero => exact ⟨hv₀, by rw [Nat.cast_zero, zero_div, zero_smul]; exact hfix⟩
    | succ i ih =>
      obtain ⟨hne, hfixi⟩ := ih (Nat.le_of_succ_le hj)
      refine ⟨fun h0 => ?_, hidem _ _⟩
      set v := g i x
      have hvn : 0 < ‖v‖ := norm_pos_iff.2 hne
      have hv' : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
        simp [norm_smul, hvn.ne']
      have hx : retractBall R x ∈ closedBall (0 : Space) R :=
        mem_closedBall_zero_iff.2 ((norm_retractBall hR x).trans_le (min_le_left _ _))
      have hmem : ∀ m : ℕ, m ≤ N → (m / N : ℝ) ∈ Icc (0 : ℝ) 1 := fun m hm =>
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm) hN0.le⟩
      have h := hstep ((i / N : ℝ), retractBall R x, ‖v‖⁻¹ • v)
        ⟨hmem i (Nat.le_of_succ_le hj), hx, hv'⟩
        (((i + 1 : ℕ) / N : ℝ), retractBall R x, ‖v‖⁻¹ • v) ⟨hmem _ hj, hx, hv'⟩ (by
          simp only [Prod.dist_eq, dist_self]
          refine max_lt ?_ (by simpa using hδ)
          rw [Real.dist_eq, ← sub_div, Nat.cast_succ, abs_div, abs_of_pos hN0]
          simp only [sub_add_cancel_left, abs_neg, abs_one]
          rw [div_lt_iff₀ hN0, mul_comm]
          rwa [div_lt_iff₀ hδ] at hN)
      change P (((i + 1 : ℕ) / N : ℝ) • retractBall R x) v = 0 at h0
      simp only [f, hsmul, hfixi, h0, smul_zero, dist_zero_right] at h
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne'] at h
      exact lt_irrefl _ h
  refine ⟨⟨g N, hgc N⟩, fun x => ⟨(hgood x N le_rfl).1, ?_, ?_⟩⟩
  · have h := (hgood x N le_rfl).2
    rw [div_self hN0.ne', one_smul, hret] at h
    exact h
  · have : ∀ j, g j (retractBall R x) = g j x := fun j => by
      induction j with
      | zero => rfl
      | succ i ih =>
        show P _ (g i _) = P _ (g i x)
        rw [ih, retractBall_retractBall hR]
    exact this N

/-- The projection of `ℂ × ℂ` onto the line through a vector. -/
def lineProj (β v : ℂ × ℂ) : ℂ × ℂ :=
  ((conj β.1 * v.1 + conj β.2 * v.2) / (conj β.1 * β.1 + conj β.2 * β.2)) • β

theorem conj_dot_self_ne_zero {β : ℂ × ℂ} (h : β ≠ 0) :
    conj β.1 * β.1 + conj β.2 * β.2 ≠ 0 := fun h0 => by
  have h1 : Complex.normSq β.1 + Complex.normSq β.2 = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, h0,
      Complex.ofReal_zero]
  obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _)).1 h1
  exact h (Prod.ext (Complex.normSq_eq_zero.1 e1) (Complex.normSq_eq_zero.1 e2))

theorem lineProj_idem {β : ℂ × ℂ} (h : β ≠ 0) (v : ℂ × ℂ) :
    lineProj β (lineProj β v) = lineProj β v := by
  simp only [lineProj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 1
  field_simp [conj_dot_self_ne_zero h]

theorem lineProj_smul (β : ℂ × ℂ) (a : ℝ) (v : ℂ × ℂ) :
    lineProj β (a • v) = a • lineProj β v := by
  simp only [lineProj, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
    Prod.ext_iff, smul_eq_mul]
  constructor <;> ring

/-- Functions cutting out the core of an embedded solid torus: the first vanishes only on the
core and has a logarithm far away, and near the core their ratio is the disc coordinate divided
by `1/2 - ‖w‖`. -/
theorem exists_coordinates {φ : SolidTorus → Space} (hφ : IsEmbedding φ) :
    ∃ (s₁ s₂ : C(Space, ℂ)) (R : ℝ) (θ : C({x : Space // x ≠ 0}, ℂ)),
      (∀ x, x ∉ range (φ ∘ SolidTorus.core) → s₁ x ≠ 0) ∧
      (∀ x : {x : Space // x ≠ 0}, R ≤ ‖(x : Space)‖ → Complex.exp (θ x) = s₁ x) ∧
      ∀ t : SolidTorus, ‖(t.2 : ℂ)‖ < 1 / 2 → s₂ (φ t) ≠ 0 ∧
        s₁ (φ t) * ((1 / 2 - ‖(t.2 : ℂ)‖ : ℝ) : ℂ) = (t.2 : ℂ) * s₂ (φ t) := by
  classical
  set O := φ '' SolidTorus.openPart
  have hO : IsOpen O := isOpen_image_openPart hφ.continuous hφ.injective.injOn
  let height : Space → ℂ := fun x => ((max 0 (1 / 2 - ‖discCoord φ x‖) : ℝ) : ℂ)
  let b : Space → ℂ × ℂ := fun x => if x ∈ O then (discCoord φ x, height x) else (1, 0)
  have hcoord : ∀ t, discCoord φ (φ t) = (t.2 : ℂ) := fun t => by
    rw [discCoord, Function.leftInverse_invFun hφ.injective t]
  have hb : ∀ x, b x ≠ 0 := fun x h => by
    by_cases hx : x ∈ O
    · simp only [b, if_pos hx, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, height,
        Complex.ofReal_eq_zero] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1, norm_zero, sub_zero, max_eq_right (by norm_num)] at h2
      norm_num at h2
    · simp [b, if_neg hx] at h
  set K := φ '' {t | ‖(t.2 : ℂ)‖ ≤ 1 / 2}
  have hK : IsCompact K := (IsClosed.isCompact
    (isClosed_le (by fun_prop) continuous_const)).image hφ.continuous
  have hKO : K ⊆ O := image_mono fun t (ht : ‖(t.2 : ℂ)‖ ≤ 1 / 2) => by
    show ‖(t.2 : ℂ)‖ < 1
    linarith
  have hout : ∀ x, x ∉ K → ∀ v, lineProj (b x) v = (v.1, 0) := fun x hx v => by
    by_cases hxO : x ∈ O
    · obtain ⟨t, htO, rfl⟩ := hxO
      have ht : 1 / 2 < ‖(t.2 : ℂ)‖ := not_le.1 fun h => hx (mem_image_of_mem φ h)
      have hw : (t.2 : ℂ) ≠ 0 := fun h => by rw [h, norm_zero] at ht; norm_num at ht
      have hbx : b (φ t) = ((t.2 : ℂ), 0) := by
        simp only [b, if_pos (show φ t ∈ O from mem_image_of_mem φ htO), height, hcoord]
        rw [max_eq_left (by linarith), Complex.ofReal_zero]
      rw [hbx, lineProj]
      simp only [map_zero, zero_mul, add_zero, Prod.smul_mk, smul_eq_mul, mul_zero]
      refine Prod.ext ?_ rfl
      field_simp [(map_ne_zero (starRingEnd ℂ)).2 hw]
    · simp [b, if_neg hxO, lineProj]
  have hcont : Continuous fun q : Space × (ℂ × ℂ) => lineProj (b q.1) q.2 := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.1 ∈ O
    · have hd : ContinuousOn (discCoord φ) O := (continuous_subtype_val.comp_continuousOn
        (continuous_snd.comp_continuousOn (continuousOn_invFun hφ))).mono (image_subset_range _ _)
      have hbc : ContinuousOn b O := (hd.prodMk (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.sup (continuousOn_const.sub hd.norm)))).congr fun x hx => if_pos hx
      have hba : ContinuousAt (fun r : Space × (ℂ × ℂ) => b r.1) q :=
        ContinuousAt.comp (f := Prod.fst) (hbc.continuousAt (hO.mem_nhds hq)) continuousAt_fst
      have hc1 := Complex.continuous_conj.continuousAt.comp (continuous_fst.continuousAt.comp hba)
      have hc2 := Complex.continuous_conj.continuousAt.comp (continuous_snd.continuousAt.comp hba)
      exact (((hc1.mul (continuous_fst.comp continuous_snd).continuousAt).add
        (hc2.mul (continuous_snd.comp continuous_snd).continuousAt)).div
        ((hc1.mul (continuous_fst.continuousAt.comp hba)).add
          (hc2.mul (continuous_snd.continuousAt.comp hba)))
        (conj_dot_self_ne_zero (hb _))).smul hba
    · refine ContinuousAt.congr (f := fun r : Space × (ℂ × ℂ) => (r.2.1, (0 : ℂ))) ?_ ?_
      · exact ((continuous_fst.comp continuous_snd).prodMk continuous_const).continuousAt
      · filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
          (fun h => hq (hKO h))] with r hr
        exact (hout _ hr _).symm
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Space)
  set R := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  have hRK : ∀ x, R ≤ ‖x‖ → x ∉ K := fun x hx h => by
    have := mem_closedBall_zero_iff.1 (hR₀ h)
    linarith [le_max_left R₀ 0]
  have hret : ∀ x, lineProj (b (retractBall R x)) = lineProj (b x) := fun x => by
    rcases le_total ‖x‖ R with h | h
    · rw [retractBall_of_norm_le hR h]
    · funext v
      rw [hout _ (hRK _ h), hout _ (hRK _ (by rw [norm_retractBall hR, min_eq_left h]))]
  obtain ⟨s, hs⟩ := exists_fixed_ne_zero (P := fun x => lineProj (b x)) hcont
    (fun x => lineProj_smul _) (fun x => lineProj_idem (hb x)) hR hret (hb 0)
    (by simp only [lineProj, div_self (conj_dot_self_ne_zero (hb 0)), one_smul])
  have hs₁ : ∀ x, x ∉ range (φ ∘ SolidTorus.core) → (s x).1 ≠ 0 := fun x hx h0 => by
    obtain ⟨hne, hfix, -⟩ := hs x
    refine hne (Prod.ext h0 ?_)
    obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, μ • b x = s x := ⟨_, hfix⟩
    rw [← hμ] at h0 ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h0 ⊢
    rcases mul_eq_zero.1 h0 with h | h
    · rw [h, zero_mul]
    by_cases hxO : x ∈ O
    · obtain ⟨t, htO, rfl⟩ := hxO
      simp only [b, if_pos (show φ t ∈ O from mem_image_of_mem φ htO), hcoord] at h
      exact (hx ⟨t.1, congrArg φ (Prod.ext rfl (Subtype.ext (by simp [SolidTorus.core, h])))⟩).elim
    · simp [b, if_neg hxO]
  have : SimplyConnectedSpace (sphere (0 : Space) 1) := simplyConnectedSpace_sphere (by simp)
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace (sphere (0 : Space) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hcore : ∀ x, R ≤ ‖x‖ → x ∉ range (φ ∘ SolidTorus.core) := fun x hx ⟨z, hz⟩ =>
    hRK x hx ⟨_, by simp [SolidTorus.core], hz⟩
  obtain ⟨l, hlc, hl⟩ := exists_continuous_log
    (f := fun y : sphere (0 : Space) 1 => (s (R • (y : Space))).1) (by fun_prop) (fun y =>
      hs₁ _ (hcore _ (by simp [norm_smul, abs_of_pos hR, mem_sphere_zero_iff_norm.1 y.2])))
  refine ⟨⟨fun x => (s x).1, by fun_prop⟩, ⟨fun x => (s x).2, by fun_prop⟩, R,
    ⟨fun x => l ⟨‖(x : Space)‖⁻¹ • (x : Space),
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2)])⟩, hlc.comp
      (((continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.2 x.2).smul
        continuous_subtype_val).subtype_mk _)⟩, hs₁, fun x hx => ?_, fun t ht => ?_⟩
  · simp only [ContinuousMap.coe_mk, hl]
    rw [smul_smul, ← div_eq_mul_inv, ← (hs x).2.2, retractBall, max_eq_right hx]
  · obtain ⟨hne, hfix, -⟩ := hs (φ t)
    obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, μ • b (φ t) = s (φ t) := ⟨_, hfix⟩
    have hbx : b (φ t) = ((t.2 : ℂ), ((1 / 2 - ‖(t.2 : ℂ)‖ : ℝ) : ℂ)) := by
      have hmem : φ t ∈ O := mem_image_of_mem φ (show ‖(t.2 : ℂ)‖ < 1 by linarith)
      simp only [b, height, hcoord, if_pos hmem]
      rw [max_eq_right (by linarith)]
    have hμ0 : μ ≠ 0 := fun h => hne (by rw [← hμ, h, zero_smul])
    simp only [ContinuousMap.coe_mk, ← hμ, hbx, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨mul_ne_zero hμ0 (Complex.ofReal_ne_zero.2 (by linarith)), by ring⟩

end Canon.SeifertEuclidean

end
