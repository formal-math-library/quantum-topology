/-
A four-chain in ℂ³ that turns real three-space about the origin.
-/
import Canon.Lemmas.SkeinCount.FlatModel
import Canon.Lemmas.SkeinCount.TransverseField
import Canon.Lemmas.SkeinCount.TurningSlab

/-!
# The turning chain

The points `e^{iπt} y + t (1 - t) v` of `ℂ³`, for `0 ≤ t ≤ 1` and `y ∈ ℝ³`, with a fixed `v ∈ ℝ³`.
They form a four-chain which turns about the origin from one copy of `ℝ³` to the other.  It leaves
`ℝ³` along the rays `±iξ` of the field `ξ(y) = y`, and comes back to it in the points
`t (1 - t) v`: if `v = 0`, over the zero of the field only.

## Main definition

* `SkeinsOnBranes.Flat.turningMap`: the chain.

## Main results

* `SkeinsOnBranes.Flat.exists_inward_turningMap`: the rays along which it starts.
* `SkeinsOnBranes.Flat.exists_covector_turningMap`: their covectors.
* `SkeinsOnBranes.Flat.turningMap_eq`: where it comes back to `ℝ³`.
* `SkeinsOnBranes.Flat.surjective_sumDeriv_turningMap`: there it is transverse to `ℝ³`.
* `SkeinsOnBranes.Flat.not_eventually_turningMap`: if `v` is not zero, it comes back as near to the
  boundary as one likes in points where the field is not zero.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes.Flat

variable (v : EuclideanSpace ℝ (Fin 3))

/-- The point `e^{iπt} y + t (1 - t) v` of `ℂ³`. -/
def turn (p : ℝ × EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  Complex.exp (p.1 * (Real.pi * Complex.I)) • real p.2 + (p.1 * (1 - p.1)) • real v

/-- Its derivative. -/
theorem exists_hasFDerivAt_turn (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ∃ D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℂ), HasFDerivAt (turn v) D p ∧
      ∀ q, D q = Complex.exp (p.1 * (Real.pi * Complex.I)) •
        (real q.2 + (q.1 * Real.pi) • mulI (real p.2)) + (q.1 * (1 - 2 * p.1)) • real v := by
  let L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ _)
  have h1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (q.1 * (Real.pi * Complex.I))) _ p :=
    ((L.hasFDerivAt (x := p)).mul_const (Real.pi * Complex.I)).cexp
  have h2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => real q.2) _ p :=
    (real.comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt
  have h0 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.1)
      (ContinuousLinearMap.fst ℝ ℝ _) p := hasFDerivAt_fst
  have h3 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.1 * (1 - q.1)) _ p :=
    h0.mul (h0.const_sub 1)
  have hL : ∀ q, L q = (q.1 : ℂ) := fun _ => rfl
  refine ⟨_, (h1.smul h2).add (h3.smul_const (real v)), fun q => ?_⟩
  funext k
  simp [mulI_apply, hL]
  ring

/-- The four-chain: `ℝ³` turns about the origin to itself. -/
def turningMap (w : Slab) : Fin 3 → ℂ := turn v (Slab.coords w)

/-- The turning is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ (turn v) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (q.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact ((h.mul contDiff_const).cexp.smul (real.contDiff.comp contDiff_snd)).add
    ((contDiff_fst.mul (contDiff_const.sub contDiff_fst)).smul contDiff_const)

/-- The four-chain is smooth. -/
theorem contMDiff_turningMap : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ (turningMap v) :=
  (contDiff_turn v).contMDiff.comp Slab.contMDiff_coords

/-- The differential of the four-chain. -/
theorem mfderiv_turningMap (w : Slab) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (turningMap v) w ν =
      Complex.exp ((Slab.coords w).1 * (Real.pi * Complex.I)) • (real (Slab.dCoords w ν).2 +
        ((Slab.dCoords w ν).1 * Real.pi) • mulI (real (Slab.coords w).2)) +
      ((Slab.dCoords w ν).1 * (1 - 2 * (Slab.coords w).1)) • real v := by
  obtain ⟨D, hD, h⟩ := exists_hasFDerivAt_turn v (Slab.coords w)
  exact (Slab.mfderiv_comp_coords hD ν).trans (h _)

/-- Its ends are two copies of `ℝ³`. -/
theorem turningMap_ends (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    turningMap v (Slab.ends m) = real (Sum.elim id id m) := by
  rcases m with y | y
  · rw [turningMap, Slab.coords_inl, turn]
    simp
  · rw [turningMap, Slab.coords_inr, turn]
    simp

/-- The four-chain is proper. -/
theorem isProperMap_turningMap : IsProperMap (turningMap v) := by
  have hb : Topology.IsClosedEmbedding real := real.toLinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 real_injective)
  have hc : Continuous fun p : Icc (0 : ℝ) 1 × (Fin 3 → ℂ) =>
      Complex.exp (-((p.1 : ℝ) * (Real.pi * Complex.I))) •
        (p.2 - ((p.1 : ℝ) * (1 - (p.1 : ℝ))) • real v) := by fun_prop
  refine isProperMap_iff_isCompact_preimage.2
    ⟨(contMDiff_turningMap v).continuous, fun K hK => ?_⟩
  have h1 := (hb.isCompact_preimage ((isCompact_univ.prod hK).image hc))
  refine ((isCompact_univ (X := Icc (0 : ℝ) 1)).prod h1 |>.image
    Slab.point.continuous).of_isClosed_subset
    (hK.isClosed.preimage (contMDiff_turningMap v).continuous) fun w hw => ?_
  refine ⟨Slab.point.symm w, ⟨mem_univ _, ((Slab.point.symm w).1, turningMap v w),
    ⟨mem_univ _, hw⟩, ?_⟩, Slab.point.apply_symm_apply w⟩
  show Complex.exp (-(((Slab.coords w).1 : ℝ) * (Real.pi * Complex.I))) •
    (Complex.exp ((Slab.coords w).1 * (Real.pi * Complex.I)) • real (Slab.coords w).2 +
      ((Slab.coords w).1 * (1 - (Slab.coords w).1)) • real v -
      ((Slab.coords w).1 * (1 - (Slab.coords w).1)) • real v) = _
  rw [add_sub_cancel_right, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_smul]
  rfl

/-- The chain starts along the rays `±iξ` of the field `ξ(y) = y`. -/
theorem exists_inward_turningMap (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin 4)) (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (Slab.ends m) ν) :
    ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin 3)), 0 < r ∧
      -(show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (turningMap v) (Slab.ends m) ν) =
        (Sum.elim (fun _ => 1) (fun _ => -1) m * r) • mulI (real (Sum.elim id id m)) +
          real w := by
  have hl : ∀ (y u : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      -(Complex.exp ((0 : ℝ) * (Real.pi * Complex.I)) • (real u + (s * Real.pi) • mulI (real y)) +
        (s * (1 - 2 * 0)) • real v) =
        (1 * (-s * Real.pi)) • mulI (real y) + real (-u - s • v) := fun y u s => by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, map_sub, map_neg, map_smul]
    module
  have hr : ∀ (y u : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      -(Complex.exp ((1 : ℝ) * (Real.pi * Complex.I)) •
        (real u + (s * Real.pi) • mulI (real (-y))) + (s * (1 - 2 * 1)) • real v) =
        (-1 * (s * Real.pi)) • mulI (real y) + real (u + s • v) := fun y u s => by
    rw [Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I, neg_one_smul, map_add, map_smul,
      map_neg, map_neg]
    module
  rcases m with y | y
  · have h := mfderiv_turningMap v (Slab.ends (Sum.inl y)) ν
    rw [Slab.coords_inl] at h
    exact ⟨-(Slab.dCoords (Slab.ends (Sum.inl y)) ν).1 * Real.pi, _,
      mul_pos (neg_pos.2 (Slab.dCoords_neg hν)) Real.pi_pos, (congrArg Neg.neg h).trans (hl y _ _)⟩
  · have h := mfderiv_turningMap v (Slab.ends (Sum.inr y)) ν
    rw [Slab.coords_inr] at h
    exact ⟨(Slab.dCoords (Slab.ends (Sum.inr y)) ν).1 * Real.pi, _,
      mul_pos (Slab.dCoords_pos hν) Real.pi_pos, (congrArg Neg.neg h).trans (hr y _ _)⟩

/-- For every form on `ℂ³` which vanishes on `ℝ³` and pairs real vectors with `i` times real vectors
by the inner product, the chain starts along the covectors of the field and its negative. -/
theorem exists_covector_turningMap {f : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (h0 : ∀ u w : EuclideanSpace ℝ (Fin 3), f ![real u, real w] = 0)
    (h1 : ∀ u w : EuclideanSpace ℝ (Fin 3), f ![real u, mulI (real w)] = inner ℝ w u)
    (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) (ν : EuclideanSpace ℝ (Fin 4))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (Slab.ends m) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : EuclideanSpace ℝ (Fin 3),
      f ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (Sum.elim id id m) w,
        -mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (turningMap v) (Slab.ends m) ν] =
      Sum.elim (fun _ => 1) (fun _ => -1) m * r * inner ℝ (Sum.elim id id m) w := by
  obtain ⟨r, u, hr, hu⟩ := exists_inward_turningMap v m ν hν
  have hd (w : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (Sum.elim id id m) w = real w := by
    rw [mfderiv_eq_fderiv, real.fderiv]
    rfl
  refine ⟨r, hr, fun w => ?_⟩
  have key (a b c : Fin 3 → ℂ) (t : ℝ) : f ![a, t • b + c] = t * f ![a, b] + f ![a, c] := by
    have h (z : Fin 3 → ℂ) : (![a, z] : Fin 2 → Fin 3 → ℂ) = Function.update ![a, 0] 1 z := by
      ext i; fin_cases i <;> rfl
    rw [h, f.map_update_add, f.map_update_smul, ← h, ← h, smul_eq_mul]
  refine (congrArg₂ (fun a b : Fin 3 → ℂ => f ![a, b]) (hd w) hu).trans ((key _ _ _ _).trans ?_)
  rw [h0, h1, add_zero]

/-- Off its ends the chain meets `ℝ³` in the points `t (1 - t) v` only. -/
theorem turningMap_eq {w : Slab} (hw : w ∉ range Slab.ends) {m : EuclideanSpace ℝ (Fin 3)}
    (h : turningMap v w = real m) :
    0 < Real.sin ((Slab.coords w).1 * Real.pi) ∧ (Slab.coords w).2 = 0 ∧
      m = ((Slab.coords w).1 * (1 - (Slab.coords w).1)) • v := by
  have ht := Slab.coords_mem_Ioo hw
  have hs : 0 < Real.sin ((Slab.coords w).1 * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 Real.pi_pos)
      ((mul_lt_iff_lt_one_left Real.pi_pos).2 ht.2)
  have hy : (Slab.coords w).2 = 0 := by
    ext k
    have hk := congrArg Complex.im (congrFun h k)
    rw [turningMap, turn, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im,
      Complex.smul_im, real_apply, real_apply, real_apply, Complex.ofReal_im, Complex.ofReal_im,
      smul_zero, add_zero, Complex.im_mul_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.exp_ofReal_mul_I_im] at hk
    exact (mul_eq_zero.1 hk).resolve_left hs.ne'
  refine ⟨hs, hy, real_injective ?_⟩
  rw [← h, turningMap, turn, hy, map_zero, smul_zero, zero_add, map_smul]

/-- There it is transverse to `ℝ³`. -/
theorem surjective_sumDeriv_turningMap {w : Slab} (hw : w ∉ range Slab.ends)
    {m : EuclideanSpace ℝ (Fin 3)} (h : turningMap v w = real m) : Function.Surjective
      (Manifold.sumDeriv (𝓡∂ 4) (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (turningMap v) real w m) := by
  obtain ⟨hs, hy, -⟩ := turningMap_eq v hw h
  intro (z : Fin 3 → ℂ)
  let θ : ℝ := (Slab.coords w).1 * Real.pi
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k => (z k).im / Real.sin θ
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k => (z k).re - Real.cos θ * x k
  obtain ⟨ν, hν⟩ := (Slab.bijective_mfderiv_coords w).2 (0, x)
  have hν' : Slab.dCoords w ν = (0, x) := hν
  have h1 := mfderiv_turningMap v w ν
  rw [hν', hy, map_zero, map_zero, smul_zero, add_zero, zero_mul, zero_smul, add_zero] at h1
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real m u = real u := by
    rw [mfderiv_eq_fderiv, real.fderiv]
    rfl
  refine ⟨(ν, u), (congrArg₂ (fun p q : Fin 3 → ℂ => p + q) h1 h2).trans ?_⟩
  funext k
  have hx : Real.sin θ * x k = (z k).im := mul_div_cancel₀ _ hs.ne'
  have hu : Real.cos θ * x k + u k = (z k).re := add_sub_cancel _ _
  have he : Complex.exp ((Slab.coords w).1 * (Real.pi * Complex.I)) =
      Real.cos θ + Real.sin θ * Complex.I := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]
  show Complex.exp ((Slab.coords w).1 * (Real.pi * Complex.I)) * real x k + real u k = z k
  rw [he, real_apply, real_apply, add_mul, add_right_comm, mul_right_comm, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, hu, hx, Complex.re_add_im]

/-- If `v` is not zero, the chain comes back to `ℝ³` outside the zero of the field, and this as near
to its boundary as one likes. -/
theorem not_eventually_turningMap {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ¬ ∀ᶠ w in 𝓝 (Slab.ends (Sum.inl 0)), w ∉ range Slab.ends →
      ∀ m : EuclideanSpace ℝ (Fin 3), turningMap v w = real m → m = 0 := by
  intro h
  let g : ℝ → Slab := fun s => Slab.point (projIcc 0 1 zero_le_one s, 0)
  have hg : Continuous g :=
    Slab.point.continuous.comp ((continuous_projIcc (h := zero_le_one)).prodMk continuous_const)
  have h0 : g 0 = Slab.ends (Sum.inl 0) :=
    congrArg (fun t => Slab.point (t, 0)) (projIcc_left zero_le_one)
  obtain ⟨s, hs, h1⟩ := ((hg.tendsto' 0 _ h0).eventually h |>.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT one_pos) |>.exists
  have hc : Slab.coords (g s) = (s, 0) := by
    show (((Slab.point.symm (Slab.point _)).1 : ℝ), (Slab.point.symm (Slab.point _)).2) = _
    rw [Slab.point.symm_apply_apply, projIcc_of_mem zero_le_one ⟨h1.1.le, h1.2.le⟩]
  have h2 := hs (fun ⟨m, hm⟩ => ?_) ((s * (1 - s)) • v) (by
    rw [turningMap, hc, turn, map_zero, smul_zero, zero_add, map_smul])
  · exact hv ((smul_eq_zero.1 h2).resolve_left (mul_pos h1.1 (sub_pos.2 h1.2)).ne')
  · rw [← hm] at hc
    rcases m with y | y
    · exact h1.1.ne (congrArg Prod.fst ((Slab.coords_inl y).symm.trans hc))
    · exact h1.2.ne' (congrArg Prod.fst ((Slab.coords_inr y).symm.trans hc))

/-- The form of `ℂ³` pairs real vectors with `i` times real vectors by the inner product. -/
theorem form_real_mulI (u w : EuclideanSpace ℝ (Fin 3)) :
    form ![real u, mulI (real w)] = inner ℝ w u := by
  rw [form_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [mulI_apply, real_apply]

/-- The field `ξ(y) = y` is smooth. -/
theorem contMDiff_radial : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (⟨p.2, p.2⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, ?_⟩
  have h : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p.2
        ⟨q.2, q.2⟩).2) = fun q => q.2 := by
    funext q
    simp
  rw [h]
  exact contMDiffAt_snd

/-- Its zero is transverse. -/
theorem transverse_radial : Manifold.Transverse (𝓡 3) (𝓡 3) (𝓡 3).tangent
    (fun m => (⟨m, m⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) fun m => ⟨m, 0⟩ :=
  Manifold.transverse_zeroSection_of_equiv fun a _ =>
    ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_id a⟩

end SkeinsOnBranes.Flat
