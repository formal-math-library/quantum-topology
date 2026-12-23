import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.MarkedCrossings
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PushOff

/-!
# Thin annuli along the framing

Small shifts of a framed component along its framing sweep out an embedded annulus, along which
the shifted curves are transverse to the framing.

## Main results

* `Canon.SpatialFramedLink.eventually_pushOff_injective`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.SpatialFramedLink

variable (F : SpatialFramedLink) (j : Fin F.numComponents)

lemma contDiff_uncurry_pushOff :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => F.pushOff j p.1 p.2 :=
  ((F.smooth j).comp contDiff_snd).add
    (contDiff_fst.smul ((F.isFraming j).smooth.comp contDiff_snd))

lemma periodic_pushOff (s : ℝ) : Periodic (F.pushOff j s) 1 := fun t => by
  simp [pushOff, F.periodic j t, (F.isFraming j).periodic t]

lemma linearIndependent_deriv_framing (t : ℝ) :
    LinearIndependent ℝ ![deriv (F.curve j) t, F.framing j t] :=
  (LinearIndependent.pair_iff' (F.deriv_ne_zero j t)).2
    fun c h => (F.isFraming j).ne_smul_deriv t c h.symm

/-- Small shifts along the framing have velocities independent of it. -/
lemma eventually_linearIndependent_pushOff : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t,
    LinearIndependent ℝ ![deriv (F.pushOff j s) t, F.framing j t] := by
  have hd : Continuous fun p : ℝ × ℝ => deriv (F.pushOff j p.1) p.2 :=
    (contDiff_deriv_snd (f := fun s t => F.pushOff j s t) (F.contDiff_uncurry_pushOff j)).continuous
  have hc : Continuous fun p : ℝ × ℝ => ![deriv (F.pushOff j p.1) p.2, F.framing j p.2] :=
    continuous_pi fun k => by
      fin_cases k
      · exact hd
      · exact (F.isFraming j).smooth.continuous.comp continuous_snd
  have h0 : F.pushOff j 0 = F.curve j := funext fun t => by simp [pushOff]
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (K := Icc (0 : ℝ) 1) (P := fun s t => LinearIndependent ℝ ![deriv (F.pushOff j s) t,
      F.framing j t]) fun t _ => hc.continuousAt.eventually
        (isOpen_setOfPred_linearIndependent.mem_nhds
          (by simpa [h0] using F.linearIndependent_deriv_framing j t))] with s hs t
  have hper : Periodic (deriv (F.pushOff j s)) 1 := fun u => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f u) (funext (F.periodic_pushOff j s))
  have hf := (F.isFraming j).periodic
  have h := hs (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rwa [Int.fract, show t - (⌊t⌋ : ℝ) = t - (⌊t⌋ : ℤ) * 1 by simp, hper.sub_int_mul_eq,
    hf.sub_int_mul_eq] at h

/-- The shifts along the framing embed a thin annulus. -/
lemma eventually_pushOff_injective : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ t u,
    F.pushOff j z.1 t = F.pushOff j z.2 u → z.1 = z.2 ∧ ∃ m : ℤ, u = t + m := by
  set P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => F.pushOff j p.1 p.2 with hPdef
  have hP : ContDiff ℝ ∞ P := F.contDiff_uncurry_pushOff j
  have hP0 : ∀ t, P (0, t) = F.curve j t := fun t => by simp [P, pushOff]
  have hinj : ∀ t, Injective (fderiv ℝ P (0, t)) := fun t => by
    have hd := (hP.differentiable (by simp) ((0 : ℝ), t)).hasFDerivAt
    have h1 : fderiv ℝ P (0, t) (0, 1) = deriv (F.curve j) t := by
      have h : HasDerivAt (fun u => P (0, u)) (fderiv ℝ P (0, t) (0, 1)) t :=
        hd.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
      rw [funext hP0] at h
      exact h.deriv.symm
    have h2 : fderiv ℝ P (0, t) (1, 0) = F.framing j t := by
      have h : HasDerivAt (fun s => P (s, t)) (fderiv ℝ P (0, t) (1, 0)) 0 :=
        hd.comp_hasDerivAt_of_eq (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)) rfl
      refine h.unique ?_
      simpa [P, pushOff] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (F.framing j t)).const_add (F.curve j t)
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ h => ?_
    rw [show ((a, b) : ℝ × ℝ) = b • ((0 : ℝ), (1 : ℝ)) + a • ((1 : ℝ), (0 : ℝ)) by simp, map_add,
      map_smul, map_smul, h1, h2] at h
    obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.1 (F.linearIndependent_deriv_framing j t) b a h
    rfl
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)
  have key : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ q ∈ K,
      P (z.1, q.1) = P (z.2, q.1 + q.2) → z.1 = z.2 ∧ q.2 = 0 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun ⟨t, h⟩ hq => ?_
    rcases eq_or_ne h 0 with rfl | hne
    · obtain ⟨N, hN, hNi⟩ := injOn_nhds_of_hasStrictFDerivAt
        (hP.contDiffAt.hasStrictFDerivAt (x := ((0 : ℝ), t)) (by simp)) (hinj t)
      have c₁ : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (0, t, 0), (z.1.1, z.2.1) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_mem hN
      have c₂ : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (0, t, 0), (z.1.2, z.2.1 + z.2.2) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_mem hN
      filter_upwards [c₁, c₂] with z h₁ h₂ e
      have := hNi h₁ h₂ e
      exact ⟨congrArg Prod.fst this, by simpa using (congrArg Prod.snd this).symm⟩
    · have hc : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ =>
          P (z.1.1, z.2.1) - P (z.1.2, z.2.1 + z.2.2) :=
        (hP.continuous.comp (by fun_prop)).sub (hP.continuous.comp (by fun_prop))
      have h0 : P ((0 : ℝ × ℝ).1, t) - P ((0 : ℝ × ℝ).2, t + h) ≠ 0 := by
        simp only [Prod.fst_zero, Prod.snd_zero, hP0, sub_ne_zero]
        intro e
        obtain ⟨k, hk⟩ := (F.eq_imp j j _ _ e).2
        obtain rfl : h = k := by linarith
        obtain ⟨-, h₁, h₂⟩ := hq
        refine hne (Int.cast_eq_zero.2 ?_)
        have : |(k : ℝ)| < 1 := lt_of_le_of_lt (abs_le.2 ⟨h₁, h₂⟩) (by norm_num)
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      filter_upwards [(hc.continuousAt (x := (0, t, h))).eventually_ne h0] with z hz e
      exact absurd (sub_eq_zero.2 e) hz
  filter_upwards [key] with z hz t u e
  set h : ℝ := u - t - round (u - t) with hh
  obtain ⟨h₁, h₂⟩ := hz (Int.fract t, h)
    ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, abs_le.1 (abs_sub_round (u - t))⟩ (by
      simp only [P]
      rw [show Int.fract t + h = u - ((⌊t⌋ + round (u - t) : ℤ) : ℝ) * 1 by
          simp only [h, ← Int.self_sub_floor, Int.cast_add, mul_one]; ring,
        (F.periodic_pushOff j z.2).sub_int_mul_eq,
        show Int.fract t = t - (⌊t⌋ : ℤ) * 1 by rw [mul_one, Int.self_sub_floor],
        (F.periodic_pushOff j z.1).sub_int_mul_eq]
      exact e)
  exact ⟨h₁, round (u - t), by rw [hh] at h₂; linarith⟩

end Canon.SpatialFramedLink

end
