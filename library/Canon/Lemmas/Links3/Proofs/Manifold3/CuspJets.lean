/-
Cusps of maps of 3-manifolds to the plane and births of critical points in families.
-/
import Canon.Lemmas.Links3.Analysis.WhitneyCusp
import Canon.Lemmas.Links3.Manifold3.PlaneMapForm
import Canon.Lemmas.Links3.Proofs.Manifold3.FoldJets

/-!
# Cusps as births of critical points in families

Let a map of a 3-manifold to the plane be `(t, w) ↦ (t, g (t, w))` in local coordinates.

## Main results

* `Published3.Links.CuspJets.isCusp_of_isBirthJet`: a birth of two critical points of the functions
  `w ↦ g (t, w)` is a cusp.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.BirthJet

noncomputable section

namespace Published3.Links.CuspJets

/-- The derivative of a family by those in time and in space. -/
theorem fderiv_eq_timeD_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ × E → ℝ)
    (q x : ℝ × E) : fderiv ℝ g q x = x.1 * timeD g q + spaceD g q x.2 := by
  have h1 : x = x.1 • ((1 : ℝ), (0 : E)) + (0, x.2) := by simp
  conv_lhs => rw [h1, map_add, map_smul, smul_eq_mul]
  rfl

/-- The second derivative of a derivative in space of a family along a curve of critical points
whose tangent at a degenerate one is the kernel vector. -/
theorem deriv_deriv_mul_timeD_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) {γ : ℝ → ℝ × E} (hγ : ContDiff ℝ ∞ γ) {v : E}
    (hv : spaceD (dir v g) (γ 0) = 0) (hγ1 : deriv γ 0 = (0, v))
    (h : ∀ᶠ t in 𝓝 0, dir v g (γ t) = 0) :
    deriv (deriv fun t => (γ t).1) 0 * timeD (dir v g) (γ 0) +
      dir v (dir v (dir v g)) (γ 0) = 0 := by
  have hH : ContDiff ℝ ∞ (dir v g) :=
    contDiffOn_univ.1 (contDiffOn_dir isOpen_univ hg.contDiffOn v)
  have hγ' : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hγd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t => (hγ.differentiable (by simp) t).hasDerivAt
  have h1 : ∀ᶠ t in 𝓝 0, fderiv ℝ (dir v g) (γ t) (deriv γ t) = 0 :=
    h.eventually_nhds.mono fun t ht =>
      ((hH.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t)).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ht)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (dir v g)) := hH.fderiv_right (by simp)
  have h3 := (((h2.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγd 0)).clm_apply
    (hγ'.differentiable (by simp) 0).hasDerivAt).unique
      ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq h1)
  have h4 : fderiv ℝ (fderiv ℝ (dir v g)) (γ 0) (0, v) (0, v) = dir v (dir v (dir v g)) (γ 0) := by
    have e := DFunLike.congr_fun ((h2.differentiable (by simp) (γ 0)).hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0 : ℝ), v) (γ 0))).fderiv ((0 : ℝ), v)
    rw [ContinuousLinearMap.comp_zero, zero_add] at e
    exact e.symm
  have h5 : deriv (fun t => (γ t).1) = fun t => (deriv γ t).1 := funext fun t =>
    ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t (hγd t)).deriv
  have h6 : deriv (fun t => (deriv γ t).1) 0 = (deriv (deriv γ) 0).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt 0
      (hγ'.differentiable (by simp) 0).hasDerivAt).deriv
  rw [h5, h6]
  rw [hγ1, h4, comp_apply, fderiv_eq_timeD_add, hv, zero_apply] at h3
  linear_combination h3

section Frame

variable {g : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}

/-- At a birth the second derivative does not vanish. -/
theorem exists_spaceD_dir_ne_zero (hg : ContDiff ℝ ∞ g) (h : IsBirthJet g q) :
    ∃ e, spaceD (dir e g) q e ≠ 0 := by
  by_contra! h0
  have hd : ∀ w, DifferentiableAt ℝ (dir w g) q := fun w =>
    (contDiffOn_univ.1 (contDiffOn_dir isOpen_univ hg.contDiffOn w)).differentiable (by simp) q
  have h1 : ∀ a b, spaceD (dir a g) q b = 0 := fun a b => by
    have h2 := h0 (a + b)
    rw [show dir (a + b) g = dir a g + dir b g from funext fun y => by simp [dir],
      spaceD_add (hd a) (hd b), add_apply, map_add, map_add, h0, h0,
      spaceD_dir_comm isOpen_univ hg.contDiffOn (mem_univ q) b a] at h2
    linarith
  obtain ⟨v, hv⟩ := h.1
  have h2 : ∀ w, w ≠ 0 → IsDegenerateJet g q w := fun w hw =>
    ⟨hw, hv.2.1, ContinuousLinearMap.ext (h1 w)⟩
  obtain ⟨a, ha⟩ := h.eq_smul isOpen_univ hg.contDiffOn (mem_univ q)
    (h2 (1, 0) (by simp)) (h2 (0, 1) (by simp))
  simpa using congrArg Prod.snd ha

/-- The family in a frame of the plane at the point `q`. -/
def frame (q : ℝ × ℝ × ℝ) (v e : ℝ × ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 + p.1.1, q.2 + (p.1.2 • v + p.2 • e))

/-- The frame is smooth. -/
theorem contDiff_frame (q : ℝ × ℝ × ℝ) (v e : ℝ × ℝ) : ContDiff ℝ ∞ (frame q v e) := by
  unfold frame
  fun_prop

/-- The derivative of a function in a frame. -/
theorem fderiv_comp_frame {H : ℝ × ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (v e : ℝ × ℝ)
    (p x : (ℝ × ℝ) × ℝ) : fderiv ℝ (fun p => H (frame q v e p)) p x =
      x.1.1 * timeD H (frame q v e p) + spaceD H (frame q v e p) (x.1.2 • v + x.2 • e) := by
  have h1 : HasFDerivAt (frame q v e)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ (ℝ × ℝ) ℝ)).prod
        ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ (ℝ × ℝ) ℝ)).smulRight v) +
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight e)) p := by
    refine HasFDerivAt.prodMk ?_ ?_
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.const_add q.1
    · exact ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ (ℝ × ℝ) ℝ)).smulRight v) +
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight e).hasFDerivAt.const_add q.2
  rw [HasFDerivAt.fderiv (f := fun p => H (frame q v e p))
    ((hH.differentiable (by simp) (frame q v e p)).hasFDerivAt.comp p h1),
    ContinuousLinearMap.comp_apply, fderiv_eq_timeD_add]
  rfl

end Frame

/-- A smooth map of a space to itself whose derivative at a point has no kernel is a local
diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {f' : E →L[ℝ] E} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hd : HasFDerivAt f f' x) (hk : ∀ v, f' v = 0 → v = 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi : Injective f'.toLinearMap := (injective_iff_map_eq_zero _).2 hk
  Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective hf hd
    ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : M → ℝ × ℝ}

/-- A map that is `(a + b u, c (u) + e (u) (Z³ + u Z) ± w² / 2)` in coordinates `(u, v, w)`, where
`Z` is a coordinate instead of `v`, has a cusp. -/
theorem isCusp_of_family {κ : ℝ × ℝ × ℝ → M}
    (hκ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ 0) {a b k : ℝ} (hb : b ≠ 0)
    (hk : |k| = 1) {c e : ℝ → ℝ} {Z : ℝ × ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (he : ContDiff ℝ ∞ e)
    (hZ : ContDiff ℝ ∞ Z) (he0 : e 0 ≠ 0) (hZ0 : Z 0 = 0) (hZ1 : fderiv ℝ Z 0 (0, 1) = 1)
    (h : ∀ᶠ p in 𝓝 0, F (κ p) = (a + b * p.1, c p.1 + e p.1 * (Z (p.1, p.2.1) ^ 3 +
      p.1 * Z (p.1, p.2.1)) + k * p.2.2 ^ 2 / 2)) :
    PlaneMap.IsCusp F (κ 0) := by
  have hk2 : k * k = 1 := by rw [← abs_mul_abs_self, hk, one_mul]
  obtain ⟨δ, hδ, hδe⟩ : ∃ δ : ℝ, δ * δ = 1 ∧ 0 < k * δ / (2 * e 0) := by
    have h1 : k / (2 * e 0) ≠ 0 := div_ne_zero (by rintro rfl; simp at hk) (by simpa using he0)
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨-1, by norm_num, by rw [mul_neg, mul_one, neg_div]; linarith⟩
    · exact ⟨1, by norm_num, by rwa [mul_one]⟩
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hδ
  -- the new coordinates
  have hr : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 0, 0 < k * δ / (2 * e p.1) ∧ e p.1 ≠ 0 := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => e p.1) 0 :=
      (he.continuous.comp continuous_fst).continuousAt
    have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => k * δ / (2 * e p.1)) 0 :=
      continuousAt_const.div (continuousAt_const.mul h1) (by simpa using he0)
    exact (h2.eventually_const_lt hδe).and (h1.eventually_ne he0)
  have hrs : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 0,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => √(k * δ / (2 * e p.1))) p := by
    filter_upwards [hr] with p hp
    exact (contDiffAt_const.div (contDiffAt_const.mul (he.comp contDiff_fst).contDiffAt)
      (by simpa using hp.2)).sqrt hp.1.ne'
  have hZs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => δ * Z (p.1, p.2.1) :=
    contDiff_const.mul (hZ.comp (by fun_prop))
  have hS : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun p : ℝ × ℝ × ℝ => (p.1, δ * Z (p.1, p.2.1), p.2.2 * √(k * δ / (2 * e p.1)))) 0 := by
    have e1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have e2 := e1.fun_mul (hrs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have e3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) _ 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
    have e4 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => δ * Z (p.1, p.2.1)) _ 0 :=
      (HasFDerivAt.comp (0 : ℝ × ℝ × ℝ) (hZ.differentiable (by simp) 0).hasFDerivAt e3).const_mul δ
    refine isLocalDiffeomorphAt_of_ker ?_
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).prodMk (e4.prodMk e2)) fun v hv => ?_
    · filter_upwards [hrs] with p hp
      exact contDiffAt_fst.prodMk (hZs.contDiffAt.prodMk ((by fun_prop : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ × ℝ => p.2.2) p).mul hp))
    · have f1 : v.1 = 0 := congrArg Prod.fst hv
      have f2 : δ * fderiv ℝ Z 0 (v.1, v.2.1) = 0 := congrArg (fun q => q.2.1) hv
      have f3 : (0 : ℝ) * _ + √(k * δ / (2 * e 0)) * v.2.2 = 0 := congrArg (fun q => q.2.2) hv
      have f4 : ((v.1, v.2.1) : ℝ × ℝ) = v.2.1 • (0, 1) := by simp [f1]
      rw [f4, map_smul, hZ1, smul_eq_mul, mul_one] at f2
      rw [zero_mul, zero_add] at f3
      exact Prod.ext f1 (Prod.ext ((mul_eq_zero.1 f2).resolve_left hδ0)
        ((mul_eq_zero.1 f3).resolve_left (Real.sqrt_pos.2 hδe).ne'))
  have hη : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ => (a + b * p.1, c p.1 + δ * e p.1 * p.2)) 0 := by
    have e1 : HasFDerivAt (fun p : ℝ × ℝ => a + b * p.1) _ 0 :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul b).const_add a
    have e2 : HasFDerivAt (fun p : ℝ × ℝ => c p.1) _ 0 :=
      (hc.differentiable (by simp) 0).hasFDerivAt.comp (0 : ℝ × ℝ) hasFDerivAt_fst
    have e3 : HasFDerivAt (fun p : ℝ × ℝ => δ * e p.1) _ 0 :=
      ((he.differentiable (by simp) 0).hasFDerivAt.comp (0 : ℝ × ℝ) hasFDerivAt_fst).const_mul δ
    refine isLocalDiffeomorphAt_of_ker (Eventually.of_forall fun p => ContDiff.contDiffAt ?_)
      (e1.prodMk (e2.add (e3.fun_mul hasFDerivAt_snd))) fun v hv => ?_
    · exact ContDiff.prodMk (by fun_prop) ((hc.comp contDiff_fst).add
        ((contDiff_const.mul (he.comp contDiff_fst)).mul contDiff_snd))
    · have f1 : v.1 = 0 := (mul_eq_zero.1 (congrArg Prod.fst hv)).resolve_left hb
      have f2 : fderiv ℝ c 0 v.1 + (δ * e 0 * v.2 + 0 * _) = 0 := congrArg Prod.snd hv
      rw [f1, map_zero, zero_mul, zero_add, add_zero] at f2
      exact Prod.ext f1 ((mul_eq_zero.1 f2).resolve_left (mul_ne_zero hδ0 he0))
  obtain ⟨κ', h1, h2, h3⟩ := PlaneMap.exists_parametrization (F := F)
    (R := fun p => (a + b * p.1, c p.1 + δ * e p.1 * (p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2)))
    hκ hS (by
      filter_upwards [h, hr] with p hp hp2
      rw [hp]
      refine Prod.ext rfl ?_
      simp only [mul_pow, Real.sq_sqrt hp2.1.le]
      have h4 := hp2.2
      field_simp
      linear_combination -(2 * e p.1 * Z (p.1, p.2.1) * p.1 + k * p.2.2 ^ 2 +
        2 * e p.1 * Z (p.1, p.2.1) ^ 3 * (1 + δ * δ)) * hδ)
  have hS0 : ((((0 : ℝ × ℝ × ℝ).1, δ * Z ((0 : ℝ × ℝ × ℝ).1, (0 : ℝ × ℝ × ℝ).2.1),
      (0 : ℝ × ℝ × ℝ).2.2 * √(k * δ / (2 * e (0 : ℝ × ℝ × ℝ).1))) : ℝ × ℝ × ℝ)) = 0 :=
    Prod.ext rfl (Prod.ext (mul_eq_zero_of_right δ hZ0) (zero_mul _))
  rw [hS0] at h1 h2 h3
  refine ⟨κ', _, h1, h2, hη, ?_, h3⟩
  rw [h.self_of_nhds]
  refine Prod.ext rfl ?_
  have h4 : Z ((0 : ℝ × ℝ × ℝ).1, (0 : ℝ × ℝ × ℝ).2.1) = 0 := hZ0
  rw [h4]
  simp

variable {P : ℝ × ℝ × ℝ → M} {g : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}

/-- **A birth is a cusp.** -/
theorem isCusp_of_isBirthJet (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ P q)
    (hg : ContDiff ℝ ∞ g) (hF : ∀ᶠ p in 𝓝 q, F (P p) = (p.1, g p)) (h : IsBirthJet g q) :
    PlaneMap.IsCusp F (P q) := by
  obtain ⟨v, hv⟩ := h.1
  have hT : timeD (dir v g) q ≠ 0 := fun h0 => h.2 ⟨v, hv, .inr h0⟩
  have hC : dir v (dir v (dir v g)) q ≠ 0 := fun h0 => h.2 ⟨v, hv, .inl h0⟩
  obtain ⟨e, he⟩ := exists_spaceD_dir_ne_zero hg h
  have hve : spaceD (dir e g) q v = 0 := by
    rw [spaceD_dir_comm isOpen_univ hg.contDiffOn (mem_univ q), hv.2.2, zero_apply]
  have hd : ∀ w, ContDiff ℝ ∞ (dir w g) := fun w =>
    contDiffOn_univ.1 (contDiffOn_dir isOpen_univ hg.contDiffOn w)
  have hJ0 : frame q v e 0 = q := by simp [frame]
  have hf : ContDiff ℝ ∞ fun p => g (frame q v e p) := hg.comp (contDiff_frame q v e)
  -- the second coordinate of the frame enters as a square
  have hfe : (fun p => fderiv ℝ (fun p => g (frame q v e p)) p (0, 1)) =
      fun p => dir e g (frame q v e p) := funext fun p => by
    rw [fderiv_comp_frame hg]
    simp [dir]
  obtain ⟨k, Y, hk, hY, hY0, hY1, hYc, hYe⟩ := ParametricMorse.exists_square hf (p₀ := 0) (y₀ := 0)
    (by
      rw [congrFun hfe (0, 0), show ((0, 0) : (ℝ × ℝ) × ℝ) = 0 from rfl, hJ0]
      exact DFunLike.congr_fun hv.2.1 e) (by
      rw [hfe, fderiv_comp_frame (hd e), show ((0, 0) : (ℝ × ℝ) × ℝ) = 0 from rfl, hJ0]
      simpa using he)
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ × ℝ → ℝ, S = fun p => Y (p, 0) := ⟨_, rfl⟩
  have hS : ContDiff ℝ ∞ S := hSdef ▸ hY.comp (by fun_prop)
  have hS0 : S 0 = 0 := by rw [hSdef]; exact hY0
  have hJS : frame q v e (0, S 0) = q := by rw [hS0]; exact hJ0
  have hSe : ∀ᶠ p in 𝓝 0, dir e g (frame q v e (p, S p)) = 0 := hYc.mono fun p hp => by
    rw [hSdef]
    exact (congrFun hfe (p, Y (p, 0))).symm.trans hp
  -- the critical points on the graph of `S`
  have hH : ContDiff ℝ ∞ fun p => dir v g (frame q v e (p, S p)) :=
    (hd v).comp ((contDiff_frame q v e).comp (contDiff_id.prodMk hS))
  have hHd : ∀ u, fderiv ℝ (fun p => dir v g (frame q v e (p, S p))) 0 u =
      u.1 * timeD (dir v g) q := fun u => by
    rw [ParametricMorse.fderiv_graph (Φ := fun p => dir v g (frame q v e p))
      ((hd v).comp (contDiff_frame q v e)) hS, fderiv_comp_frame (hd v), fderiv_comp_frame (hd v),
      hJS, hv.2.2]
    simp
  have hφ : ContDiff ℝ ∞ fun p => g (frame q v e (p, S p)) :=
    hf.comp (contDiff_id.prodMk hS)
  have hφd : ∀ᶠ p in 𝓝 0, fderiv ℝ (fun p => g (frame q v e (p, S p))) p (0, 1) =
      dir v g (frame q v e (p, S p)) := hSe.mono fun p hp => by
    rw [ParametricMorse.fderiv_graph hf hS, congrFun hfe (p, S p), hp, mul_zero, add_zero,
      fderiv_comp_frame hg]
    simp [dir]
  obtain ⟨σ, ε, δ, hε, -, -, hσ, hσ0, hσe⟩ := ParametricMorse.exists_contDiff_implicit
    (Φ := fun p : ℝ × ℝ => dir v g (frame q v e ((p.2, p.1), S (p.2, p.1))))
    (hH.comp (contDiff_snd.prodMk contDiff_fst)) (p₀ := 0) (y₀ := 0) (by
      show dir v g (frame q v e (0, S 0)) = 0
      rw [hJS]
      exact DFunLike.congr_fun hv.2.1 v) (by
      have e1 : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
      have e2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) (0 : ℝ)
        (hH.differentiable (by simp) 0).hasFDerivAt e1
      rw [hHd, one_mul] at e2
      exact e2.deriv.trans_ne hT) one_pos
  have hσt : Tendsto (fun y => (σ y, y)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (hσ.continuous.prodMk continuous_id) _ _ (by rw [hσ0]; rfl)
  have hcv : ∀ᶠ y in 𝓝 0, dir v g (frame q v e ((σ y, y), S (σ y, y))) = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with y hy using (hσe y hy).2.1
  have hce := hσt.eventually hSe
  -- their tangent is the kernel vector
  have hτ : ContDiff ℝ ∞ fun y => S (σ y, y) := hS.comp (hσ.prodMk contDiff_id)
  have hγ : ContDiff ℝ ∞ fun y => frame q v e ((σ y, y), S (σ y, y)) :=
    (contDiff_frame q v e).comp ((hσ.prodMk contDiff_id).prodMk hτ)
  have hγ0 : frame q v e ((σ 0, 0), S (σ 0, 0)) = q := by rw [hσ0]; exact hJS
  have hγd : HasDerivAt (fun y => frame q v e ((σ y, y), S (σ y, y)))
      (deriv σ 0, (1 : ℝ) • v + deriv (fun y => S (σ y, y)) 0 • e) 0 :=
    ((hσ.differentiable (by simp) 0).hasDerivAt.const_add q.1).prodMk
      ((((hasDerivAt_id (0 : ℝ)).smul_const v).add
        ((hτ.differentiable (by simp) 0).hasDerivAt.smul_const e)).const_add q.2)
  have hder : ∀ w, (∀ᶠ y in 𝓝 0, dir w g (frame q v e ((σ y, y), S (σ y, y))) = 0) →
      deriv σ 0 * timeD (dir w g) q + spaceD (dir w g) q
        ((1 : ℝ) • v + deriv (fun y => S (σ y, y)) 0 • e) = 0 := fun w hw => by
    have e1 := (HasFDerivAt.comp_hasDerivAt (f := fun y => frame q v e ((σ y, y), S (σ y, y)))
      (0 : ℝ) ((hd w).differentiable (by simp) _).hasFDerivAt hγd).unique
        ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hw)
    rwa [hγ0, fderiv_eq_timeD_add] at e1
  have hσ1 : deriv σ 0 = 0 := by
    have e1 := hder v hcv
    rw [hv.2.2, zero_apply, add_zero] at e1
    exact (mul_eq_zero.1 e1).resolve_right hT
  have hτ1 : deriv (fun y => S (σ y, y)) 0 = 0 := by
    have e1 := hder e hce
    rw [hσ1, zero_mul, zero_add, map_add, map_smul, map_smul, hve, smul_zero, zero_add] at e1
    exact (mul_eq_zero.1 e1).resolve_right he
  have hσ2 : deriv (deriv σ) 0 ≠ 0 := fun h0 => by
    rw [hσ1, hτ1, one_smul, zero_smul, add_zero] at hγd
    have e1 := deriv_deriv_mul_timeD_add hg hγ (v := v) (by rw [hγ0]; exact hv.2.2) hγd.deriv hcv
    rw [hγ0, show (fun t => (frame q v e ((σ t, t), S (σ t, t))).1) = fun t => q.1 + σ t from rfl,
      show deriv (fun t => q.1 + σ t) = deriv σ from funext fun t => deriv_const_add _, h0,
      zero_mul, zero_add] at e1
    exact hC e1
  obtain ⟨k', y, c, a, Z, hk', hy, hc, ha, hZ, hy0, hy1, ha0, hZ0, hZ1, hform⟩ :=
    exists_cusp_form_of_curve hφ hσ hσ0 hσ1 hσ2
      ((hσt.eventually hφd).mp (hcv.mono fun y h1 h2 => h2.trans h1)) (by
        rw [EventuallyEq.fderiv_eq hφd, hHd, one_mul]
        exact hT)
  -- the coordinates
  have hk0 : -k' / 6 ≠ 0 := div_ne_zero (neg_ne_zero.2 (by rintro rfl; simp at hk')) (by norm_num)
  have hX : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (((-k' / 6 * p.1, y p.2.1), p.2.2) : (ℝ × ℝ) × ℝ) :=
    ((contDiff_const.mul contDiff_fst).prodMk (hy.comp (by fun_prop))).prodMk (by fun_prop)
  have hX0 : (((-k' / 6 * (0 : ℝ × ℝ × ℝ).1, y (0 : ℝ × ℝ × ℝ).2.1), (0 : ℝ × ℝ × ℝ).2.2) :
      (ℝ × ℝ) × ℝ) = (0, 0) := by
    simp [hy0]
  have hα : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => frame q v e ((-k' / 6 * p.1, y p.2.1),
      Y ((-k' / 6 * p.1, y p.2.1), p.2.2)) :=
    (contDiff_frame q v e).comp (hX.fst.prodMk (hY.comp hX))
  have hα0 : frame q v e ((-k' / 6 * (0 : ℝ × ℝ × ℝ).1, y (0 : ℝ × ℝ × ℝ).2.1),
      Y ((-k' / 6 * (0 : ℝ × ℝ × ℝ).1, y (0 : ℝ × ℝ × ℝ).2.1), (0 : ℝ × ℝ × ℝ).2.2)) = q := by
    have hX1 : ((-k' / 6 * (0 : ℝ × ℝ × ℝ).1, y (0 : ℝ × ℝ × ℝ).2.1) : ℝ × ℝ) = 0 :=
      congrArg Prod.fst hX0
    rw [hX0, hY0, hX1]
    exact hJ0
  have hαd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun p : ℝ × ℝ × ℝ =>
      frame q v e ((-k' / 6 * p.1, y p.2.1), Y ((-k' / 6 * p.1, y p.2.1), p.2.2))) 0 := by
    have e1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => -k' / 6 * p.1) _ 0 :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).const_mul (-k' / 6)
    have e2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => y p.2.1) _ 0 :=
      HasFDerivAt.comp (0 : ℝ × ℝ × ℝ) (hy.differentiable (by simp) 0).hasDerivAt.hasFDerivAt
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have e3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => Y ((-k' / 6 * p.1, y p.2.1), p.2.2)) _ 0 :=
      HasFDerivAt.comp (0 : ℝ × ℝ × ℝ) (hY.differentiable (by simp) _).hasFDerivAt
        ((e1.prodMk e2).prodMk
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
    refine isLocalDiffeomorphAt_of_ker (Eventually.of_forall fun p => hα.contDiffAt)
      ((e1.const_add q.1).prodMk (((e2.smul_const v).add (e3.smul_const e)).const_add q.2))
      fun x hx => ?_
    have f1 : x.1 = 0 := (mul_eq_zero.1 (congrArg Prod.fst hx)).resolve_left hk0
    have f2 : (x.2.1 * deriv y 0) • v + fderiv ℝ Y ((0, 0), 0)
        ((-k' / 6 * x.1, x.2.1 * deriv y 0), x.2.2) • e = 0 := by
      have f := congrArg Prod.snd hx
      simpa [hy0] using f
    have f3 := congrArg (spaceD (dir e g) q) f2
    rw [map_add, map_smul, map_smul, hve, smul_zero, zero_add, map_zero] at f3
    have f4 := (mul_eq_zero.1 f3).resolve_right he
    rw [f4, zero_smul, add_zero] at f2
    have f5 := (mul_eq_zero.1 ((smul_eq_zero.1 f2).resolve_right hv.1)).resolve_right hy1.ne'
    rw [f1, f5, mul_zero, zero_mul, show (((0, 0), x.2.2) : (ℝ × ℝ) × ℝ) = x.2.2 • (0, 1) by simp,
      map_smul] at f4
    exact Prod.ext f1 (Prod.ext f5 ((mul_eq_zero.1 f4).resolve_right hY1.ne'))
  have hκ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (P ∘ fun p : ℝ × ℝ × ℝ =>
      frame q v e ((-k' / 6 * p.1, y p.2.1), Y ((-k' / 6 * p.1, y p.2.1), p.2.2))) 0 :=
    IsLocalDiffeomorphAt.comp (hf := hαd) (hg := by rwa [hα0])
  have hres := isCusp_of_family (F := F) hκ (a := q.1) hk0 hk hc ha hZ ha0 hZ0 hZ1 (by
    have t1 := hα.continuous.tendsto' 0 q hα0
    have t2 := hX.continuous.tendsto' 0 (0, 0) hX0
    have t3 : Tendsto (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto (by fun_prop) 0
    filter_upwards [t1.eventually hF, t2.eventually hYe, t3.eventually hform] with p h1 h2 h3
    rw [comp_apply, h1, h2]
    refine Prod.ext rfl ?_
    rw [hSdef] at h3
    exact congrArg (· + k * p.2.2 ^ 2 / 2) h3)
  rwa [comp_apply, hα0] at hres

/-- The singular points are the critical points of the family in space. -/
theorem eventually_mem_criticalSet_iff (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ P q)
    (hg : ContDiff ℝ ∞ g) (hF : ∀ᶠ p in 𝓝 q, F (P p) = (p.1, g p)) :
    ∀ᶠ p in 𝓝 q, P p ∈ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F ↔ spaceD g p = 0 := by
  filter_upwards [PlaneMap.eventually_mem_criticalSet_iff (G := fun p => (p.1, g p)) hP
    ((Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞).isLocalDiffeomorph _) rfl
    (contDiff_fst.prodMk hg) hF] with p hp
  have h1 : HasDerivAt (fun t => g (p.1, t, p.2.2)) (spaceD g p (1, 0)) p.2.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => (p.1, t, p.2.2)) p.2.1
      (hg.differentiable (by simp) p).hasFDerivAt ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
  have h2 : HasDerivAt (fun t => g (p.1, p.2.1, t)) (spaceD g p (0, 1)) p.2.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => (p.1, p.2.1, t)) p.2.2
      (hg.differentiable (by simp) p).hasFDerivAt ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
  rw [hp, PlaneMap.not_surjective_fderiv_iff (hg.differentiable (by simp) p) h1 h2]
  refine ⟨fun h => ContinuousLinearMap.ext fun w => ?_, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  rw [show w = w.1 • (1, 0) + w.2 • (0, 1) by simp, map_add, map_smul, map_smul, h.1, h.2]
  simp

end Published3.Links.CuspJets
