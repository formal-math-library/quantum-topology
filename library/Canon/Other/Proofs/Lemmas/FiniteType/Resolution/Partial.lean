import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Basic

/-!
# Partial resolutions of singular knots

A singular knot can be pushed apart at one of its double points alone. Its alternating sum is then
the difference of those of the two singular knots with one double point less.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon

private abbrev Space := EuclideanSpace ℝ (Fin 3)

namespace SingularKnot

variable (S : SingularKnot)

/-- Branches separated at first order meet near a double point only at time zero. -/
lemma eventually_meet_eq {φ : ℝ → Space} (hφ : ContDiff ℝ ∞ φ) {a b : ℝ}
    (he : S.toFun a = S.toFun b)
    (hd : tripleProduct (deriv S.toFun a) (deriv S.toFun b) (φ a - φ b) ≠ 0) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, a, b), S.toFun z.2.1 + z.1 • φ z.2.1 =
      S.toFun z.2.2 + z.1 • φ z.2.2 → z = (0, a, b) := by
  set F : ℝ × ℝ × ℝ → Space := fun z =>
    S.toFun z.2.1 + z.1 • φ z.2.1 - (S.toFun z.2.2 + z.1 • φ z.2.2) with hF
  have hFs : ContDiff ℝ ∞ F :=
    ((S.smooth.comp (contDiff_fst.comp contDiff_snd)).add
      (contDiff_fst.smul (hφ.comp (contDiff_fst.comp contDiff_snd)))).sub
      ((S.smooth.comp (contDiff_snd.comp contDiff_snd)).add
        (contDiff_fst.smul (hφ.comp (contDiff_snd.comp contDiff_snd))))
  have hinj := eventually_injective_of_hasStrictFDerivAt
    (hFs.hasStrictFDerivAt (x := ((0 : ℝ), a, b)) (by simp)) (by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨x, y, z⟩ := v
      have hline : HasDerivAt (fun t : ℝ => F (t * x, a + t * y, b + t * z))
          (fderiv ℝ F (0, a, b) (x, y, z)) 0 := by
        have hc : HasDerivAt (fun t : ℝ => (t * x, a + t * y, b + t * z)) (x, y, z) 0 :=
          (hasDerivAt_mul_const x).prodMk (((hasDerivAt_mul_const y).const_add a).prodMk
            ((hasDerivAt_mul_const z).const_add b))
        exact ((hFs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc
          (by simp)
      have hcalc : HasDerivAt (fun t : ℝ => F (t * x, a + t * y, b + t * z))
          (y • deriv S.toFun a + x • φ a - (z • deriv S.toFun b + x • φ b)) 0 := by
        have hg : ∀ (g : ℝ → Space), ContDiff ℝ ∞ g → ∀ c w : ℝ,
            HasDerivAt (fun t : ℝ => g (c + t * w)) (w • deriv g c) 0 := fun g hg c w =>
          ((hg.differentiable (by simp) _).hasDerivAt).scomp_of_eq (0 : ℝ)
            (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add c) (by simp)
        have hsm : ∀ c w : ℝ, HasDerivAt (fun t : ℝ => (t * x) • φ (c + t * w)) (x • φ c) 0 :=
          fun c w => by
            simpa using (hasDerivAt_mul_const x).fun_smul (hg φ hφ c w)
        exact ((hg _ S.smooth a y).add (hsm a y)).sub ((hg _ S.smooth b z).add (hsm b z))
      rw [hline.unique hcalc] at hv
      have hsum : ∑ i, (![y, -z, x] : Fin 3 → ℝ) i •
          ![deriv S.toFun a, deriv S.toFun b, φ a - φ b] i = 0 := by
        rw [Fin.sum_univ_three, ← hv]
        simp [smul_sub, neg_smul]
        abel
      have h := Fintype.linearIndependent_iff.1 (linearIndependent_of_tripleProduct_ne_zero hd) _
        hsum
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp at h0 h1 h2
      simp [h0, h1, h2])
  have hg : ContinuousAt (fun z : ℝ × ℝ × ℝ => (z, ((0 : ℝ), a, b))) (0, a, b) := by fun_prop
  filter_upwards [hg.tendsto.eventually hinj] with z hz hze
  refine hz ?_
  simp [hF, hze, he]

/-- For small `s` and `r` the curves `S + s φ + r ψ` are regular and meet only where `S` does,
at the point `x₀` only when `s = 0` and elsewhere only when `r = 0`, if `φ` separates at `x₀`
alone and `ψ` at the other double points alone. -/
lemma eventually_meet {φ ψ : ℝ → Space} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφp : Periodic φ 1) (hψp : Periodic ψ 1) {x₀ : Space}
    (h₀ : ∀ t, S.toFun t = x₀ → ∀ᶠ u in 𝓝 t, ψ u = 0)
    (h₁ : ∀ t, S.toFun t ∈ S.doublePoints → S.toFun t ≠ x₀ → ∀ᶠ u in 𝓝 t, φ u = 0)
    (hd : ∀ a b, S.toFun a = S.toFun b → (a : UnitAddCircle) ≠ b →
      tripleProduct (deriv S.toFun a) (deriv S.toFun b)
        (φ a + ψ a - (φ b + ψ b)) ≠ 0) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      (∀ t t', S.toFun t + w.1 • φ t + w.2 • ψ t = S.toFun t' + w.1 • φ t' + w.2 • ψ t' →
        (t : UnitAddCircle) = t' ∨ S.toFun t = S.toFun t' ∧
          (S.toFun t = x₀ ∧ w.1 = 0 ∨ S.toFun t ≠ x₀ ∧ w.2 = 0)) ∧
      ∀ t, deriv (fun u => S.toFun u + w.1 • φ u + w.2 • ψ u) t ≠ 0 := by
  set H : (ℝ × ℝ) × ℝ → Space := fun z => S.toFun z.2 + z.1.1 • φ z.2 + z.1.2 • ψ z.2 with hH
  have hHs : ContDiff ℝ ∞ H :=
    ((S.smooth.comp contDiff_snd).add
      ((contDiff_fst.comp contDiff_fst).smul (hφ.comp contDiff_snd))).add
        ((contDiff_snd.comp contDiff_fst).smul (hψ.comp contDiff_snd))
  have hd' : ∀ w t, HasDerivAt (fun u => H (w, u)) (fderiv ℝ H (w, t) (0, 1)) t := fun w t =>
    (hHs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t w).prodMk (hasDerivAt_id t))
  have hzero : ∀ t, fderiv ℝ H (0, t) (0, 1) = deriv S.toFun t := fun t => by
    rw [← (hd' 0 t).deriv]
    simp [hH]
  have hP : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (0, p), H (z.1, z.2.1) = H (z.1, z.2.2) →
        (z.2.1 : UnitAddCircle) = z.2.2 ∨ S.toFun z.2.1 = S.toFun z.2.2 ∧
          (S.toFun z.2.1 = x₀ ∧ z.1.1 = 0 ∨ S.toFun z.2.1 ≠ x₀ ∧ z.1.2 = 0) := by
    rintro ⟨a, b⟩ -
    by_cases he : S.toFun a = S.toFun b
    · by_cases hab : (a : UnitAddCircle) = b
      · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hab)
        simp at hk
        have hinj := eventually_injective_of_hasStrictFDerivAt
          (f := fun z : (ℝ × ℝ) × ℝ => (z.1, H z))
          (hasStrictFDerivAt_fst.prodMk
            (hHs.hasStrictFDerivAt (x := ((0 : ℝ × ℝ), a)) (by simp))) (by
            refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
            obtain ⟨w, u⟩ := v
            simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
              Prod.mk_eq_zero] at hv
            obtain ⟨rfl, hv⟩ := hv
            rw [show ((0 : ℝ × ℝ), u) = u • ((0 : ℝ × ℝ), (1 : ℝ)) by simp, map_smul, hzero,
              smul_eq_zero] at hv
            rcases hv with rfl | hv
            · rfl
            · exact absurd hv (S.deriv_ne_zero a))
        have hg : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => ((z.1, z.2.1), (z.1, z.2.2 - k)))
            (𝓝 (0, a, b)) (𝓝 ((0, a), (0, a))) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp; linarith)
        filter_upwards [hg.eventually hinj] with z hz hze
        left
        have hp : H (z.1, z.2.2 - k) = H (z.1, z.2.2) := by
          have e1 := (S.periodic.int_mul k).sub_eq z.2.2
          have e2 := (hφp.int_mul k).sub_eq z.2.2
          have e3 := (hψp.int_mul k).sub_eq z.2.2
          simp only [mul_one] at e1 e2 e3
          simp [hH, e1, e2, e3]
        have h := congrArg Prod.snd (hz (Prod.ext rfl (hze.trans hp.symm)))
        simp only at h
        rw [h, AddCircle.coe_sub]
        simp [show ((k : ℝ) : UnitAddCircle) = 0 from
          (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨k, by simp⟩]
      · have hp : S.toFun a ∈ S.doublePoints := mem_doublePoints.2 ⟨a, b, hab, rfl, he.symm⟩
        have hdab := hd a b he hab
        by_cases hx : S.toFun a = x₀
        · have z1 := (h₀ a hx).self_of_nhds
          have z2 := (h₀ b (he ▸ hx)).self_of_nhds
          simp only [z1, z2, add_zero] at hdab
          have t1 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2)) (𝓝 (0, a, b))
              (𝓝 (0, a, b)) := Continuous.tendsto' (by fun_prop) _ _ rfl
          have t2 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => z.2.1) (𝓝 (0, a, b)) (𝓝 a) :=
            Continuous.tendsto' (by fun_prop) _ _ rfl
          have t3 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => z.2.2) (𝓝 (0, a, b)) (𝓝 b) :=
            Continuous.tendsto' (by fun_prop) _ _ rfl
          filter_upwards [t1.eventually (S.eventually_meet_eq hφ he hdab), t2.eventually (h₀ a hx),
            t3.eventually (h₀ b (he ▸ hx))] with z hz za zb hze
          have h := hz (by simpa [hH, za, zb] using hze)
          simp only [Prod.ext_iff] at h
          exact .inr ⟨by rw [h.2.1, h.2.2, he], .inl ⟨by rw [h.2.1, hx], h.1⟩⟩
        · have z1 := (h₁ a hp hx).self_of_nhds
          have z2 := (h₁ b (he ▸ hp) (he ▸ hx)).self_of_nhds
          simp only [z1, z2, zero_add] at hdab
          have t1 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.2, z.2)) (𝓝 (0, a, b))
              (𝓝 (0, a, b)) := Continuous.tendsto' (by fun_prop) _ _ rfl
          have t2 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => z.2.1) (𝓝 (0, a, b)) (𝓝 a) :=
            Continuous.tendsto' (by fun_prop) _ _ rfl
          have t3 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => z.2.2) (𝓝 (0, a, b)) (𝓝 b) :=
            Continuous.tendsto' (by fun_prop) _ _ rfl
          filter_upwards [t1.eventually (S.eventually_meet_eq hψ he hdab),
            t2.eventually (h₁ a hp hx), t3.eventually (h₁ b (he ▸ hp) (he ▸ hx))]
            with z hz za zb hze
          have h := hz (by simpa [hH, za, zb] using hze)
          simp only [Prod.ext_iff] at h
          exact .inr ⟨by rw [h.2.1, h.2.2, he], .inr ⟨by rw [h.2.1]; exact hx, h.1⟩⟩
    · have hc : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => H (z.1, z.2.1) - H (z.1, z.2.2) :=
        (hHs.continuous.comp (by fun_prop)).sub (hHs.continuous.comp (by fun_prop))
      filter_upwards [hc.continuousAt.eventually_ne
        (show H ((0 : ℝ × ℝ), a) - H (0, b) ≠ 0 by
          rw [sub_ne_zero]; simpa [hH] using he)]
        with z hz hze
      exact absurd (sub_eq_zero.2 hze) hz
  have hQ : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 (0, t), fderiv ℝ H z (0, 1) ≠ 0 := fun t _ =>
    (((hHs.continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousAt).eventually_ne (by rw [hzero]; exact S.deriv_ne_zero t)
  filter_upwards [(isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun (w : ℝ × ℝ) (p : ℝ × ℝ) => H (w, p.1) = H (w, p.2) →
        (p.1 : UnitAddCircle) = p.2 ∨ S.toFun p.1 = S.toFun p.2 ∧
          (S.toFun p.1 = x₀ ∧ w.1 = 0 ∨ S.toFun p.1 ≠ x₀ ∧ w.2 = 0)) hP,
    isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (w : ℝ × ℝ) (t : ℝ) => fderiv ℝ H (w, t) (0, 1) ≠ 0) hQ] with w hw hw'
  have hfr : ∀ {g : ℝ → Space}, Periodic g 1 → ∀ t, g (Int.fract t) = g t := fun hg t => by
    have h := (hg.int_mul ⌊t⌋).sub_eq t
    rw [mul_one] at h
    exact h
  have hwp : Periodic (fun u => H (w, u)) 1 := fun u => by
    simp [hH, S.periodic u, hφp u, hψp u]
  refine ⟨fun t t' he => ?_, fun t => ?_⟩
  · have hc : ∀ t : ℝ, ((Int.fract t : ℝ) : UnitAddCircle) = t := fun t => by
      rw [Int.fract, AddCircle.coe_sub]
      simp [show ((⌊t⌋ : ℝ) : UnitAddCircle) = 0 from
        (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨⌊t⌋, by simp⟩]
    have h := hw (Int.fract t, Int.fract t')
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        ⟨Int.fract_nonneg t', (Int.fract_lt_one t').le⟩⟩
      ((hfr hwp t).trans (he.trans (hfr hwp t').symm))
    simpa only [hc, hfr S.periodic] using h
  · change deriv (fun u => H (w, u)) t ≠ 0
    have h := hw' (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hder : Periodic (deriv fun u => H (w, u)) 1 := fun u => by
      rw [← deriv_comp_add_const, funext hwp]
    rw [← hfr hder t, (hd' w _).deriv]
    exact h

/-- A periodic smooth function that is one near the parameters of `x₀` and zero near those of the
other double points. -/
lemma exists_cutoff (x₀ : S.doublePoints) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Periodic χ 1 ∧
    (∀ t, S.toFun t = x₀ → ∀ᶠ u in 𝓝 t, χ u = 1) ∧
    ∀ t, S.toFun t ∈ S.doublePoints → S.toFun t ≠ x₀ → ∀ᶠ u in 𝓝 t, χ u = 0 := by
  classical
  choose a b hab ha hb using fun p : S.doublePoints => mem_doublePoints.1 p.2
  have himg : ∀ {x y : ℝ}, (x : UnitAddCircle) = y → S.toFun x = S.toFun y := by
    intro x y h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    simp at hk
    rw [← (show x + k = y by linarith)]
    simpa using (S.periodic.int_mul k x).symm
  have hloc : ∀ (p : S.doublePoints) x, S.toFun x = p →
      (x : UnitAddCircle) = a p ∨ (x : UnitAddCircle) = b p := fun p x hx => by
    rcases S.eq_or_eq x (a p) (b p) (hx.trans (ha p).symm) (hx.trans (hb p).symm) with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h (hab p)
  obtain ⟨f, hf, hfp, hval⟩ := exists_periodic_eq (Sum.elim a b)
    (by
      rintro (p | p) (q | q) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
        have e := himg h <;> simp only [ha, hb] at e <;> obtain rfl := Subtype.ext e
      · rfl
      · exact absurd h (hab p)
      · exact absurd h.symm (hab p)
      · rfl)
    (Sum.elim (fun p => if p = x₀ then (!₂[2, 0, 0] : Space) else !₂[-1, 0, 0])
      fun p => if p = x₀ then (!₂[2, 0, 0] : Space) else !₂[-1, 0, 0])
  have hat : ∀ (p : S.doublePoints) x, S.toFun x = p →
      f x 0 = if p = x₀ then 2 else -1 := fun p x hx => by
    rcases hloc p x hx with h | h
    · rw [hval (.inl p) x h]; simp only [Sum.elim_inl]; split_ifs <;> simp
    · rw [hval (.inr p) x h]; simp only [Sum.elim_inr]; split_ifs <;> simp
  have hf0 : ContDiff ℝ ∞ fun u => f u 0 := contDiff_euclidean.1 hf 0
  refine ⟨fun u => Real.smoothTransition (f u 0), Real.smoothTransition.contDiff.comp hf0,
    fun u => by simp [hfp u], fun t ht => ?_, fun t ht hne => ?_⟩
  · filter_upwards [hf0.continuous.continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds (show f t 0 ∈ Ioi (1 : ℝ) by rw [hat x₀ t ht]; simp))] with u hu
    exact Real.smoothTransition.one_of_one_le (le_of_lt hu)
  · filter_upwards [hf0.continuous.continuousAt.eventually_mem
      (isOpen_Iio.mem_nhds (show f t 0 ∈ Iio (0 : ℝ) by
        rw [hat ⟨_, ht⟩ t rfl, if_neg fun e => hne (congrArg Subtype.val e)]
        simp))] with u hu
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hu)

/-- Pushing a singular knot apart at the double point `x₀` to the side `σ` gives a singular knot
with the other double points, whose resolutions are those of the knot with the sign `σ` at `x₀`. -/
theorem exists_partialResolution (x₀ : S.doublePoints) (σ : ℤˣ) :
    ∃ (S' : SingularKnot) (h : S'.doublePoints = S.doublePoints.erase (x₀ : Space)),
      ∀ (ε : S.doublePoints → ℤˣ) (κ : KnotType), ε x₀ = σ → S.IsResolution ε κ →
        S'.IsResolution (fun p => ε ⟨p, Finset.mem_of_mem_erase (h.subset p.2)⟩) κ := by
  classical
  obtain ⟨χ, hχ, hχp, hχ₁, hχ₀⟩ := S.exists_cutoff x₀
  choose Φ hΦ hΦp hΦs using S.exists_separating
  set φ : ℝ → Space := fun t => χ t • Φ (fun _ => σ) t with hφdef
  set ψ : (S.doublePoints → ℤˣ) → ℝ → Space := fun ε t => (1 - χ t) • Φ ε t with hψdef
  have hφ : ContDiff ℝ ∞ φ := hχ.smul (hΦ _)
  have hψ : ∀ ε, ContDiff ℝ ∞ (ψ ε) := fun ε => (contDiff_const.sub hχ).smul (hΦ ε)
  have hφp : Periodic φ 1 := fun t => by simp [hφdef, hχp t, hΦp _ t]
  have hψp : ∀ ε, Periodic (ψ ε) 1 := fun ε t => by simp [hψdef, hχp t, hΦp ε t]
  have h₀ : ∀ ε t, S.toFun t = x₀ → ∀ᶠ u in 𝓝 t, ψ ε u = 0 := fun ε t ht =>
    (hχ₁ t ht).mono fun u hu => by simp [hψdef, hu]
  have h₁ : ∀ t, S.toFun t ∈ S.doublePoints → S.toFun t ≠ x₀ → ∀ᶠ u in 𝓝 t, φ u = 0 :=
    fun t ht hne => (hχ₀ t ht hne).mono fun u hu => by simp [hφdef, hu]
  -- at every double point the sum of the two displacements separates to the prescribed side
  have hsum : ∀ ε (p : S.doublePoints) a b, S.toFun a = p → S.toFun b = p →
      (a : UnitAddCircle) ≠ b → 0 < (((if p = x₀ then σ else ε p : ℤˣ) : ℤ) : ℝ) *
        tripleProduct (deriv S.toFun a) (deriv S.toFun b) (φ a + ψ ε a - (φ b + ψ ε b)) := by
    intro ε p a b hpa hpb hne
    by_cases hp : p = x₀
    · subst hp
      simpa [hφdef, hψdef, (hχ₁ a hpa).self_of_nhds, (hχ₁ b hpb).self_of_nhds] using
        hΦs (fun _ => σ) p a b hpa hpb hne
    · have hq : ∀ t, S.toFun t = p → χ t = 0 := fun t ht => (hχ₀ t (ht ▸ p.2)
        (fun e => hp (Subtype.ext (ht.symm.trans e)))).self_of_nhds
      simpa [hp, hφdef, hψdef, hq a hpa, hq b hpb] using hΦs ε p a b hpa hpb hne
  have hev : ∀ᶠ w : ℝ × ℝ in 𝓝 0, ∀ ε : S.doublePoints → ℤˣ,
      (∀ t t', S.toFun t + w.1 • φ t + w.2 • ψ ε t = S.toFun t' + w.1 • φ t' + w.2 • ψ ε t' →
        (t : UnitAddCircle) = t' ∨ S.toFun t = S.toFun t' ∧
          (S.toFun t = (x₀ : Space) ∧ w.1 = 0 ∨ S.toFun t ≠ (x₀ : Space) ∧ w.2 = 0)) ∧
      ∀ t, deriv (fun u => S.toFun u + w.1 • φ u + w.2 • ψ ε u) t ≠ 0 :=
    eventually_all.2 fun ε => S.eventually_meet hφ (hψ ε) hφp (hψp ε) (h₀ ε) h₁
      fun a b he hne h => by
        have := hsum ε ⟨_, mem_doublePoints.2 ⟨a, b, hne, rfl, he.symm⟩⟩ a b rfl he.symm hne
        simp [h] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set s := δ / 2
  have hs : 0 < s := by positivity
  have hmem : ∀ w : ℝ × ℝ, |w.1| ≤ s → |w.2| ≤ s → dist w 0 < δ := fun w h h' => by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor <;> linarith [show s = δ / 2 from rfl]
  set F : ℝ → Space := fun t => S.toFun t + s • φ t with hFdef
  have hmeet : ∀ t t', F t = F t' → (t : UnitAddCircle) = t' ∨
      S.toFun t = S.toFun t' ∧ S.toFun t ≠ (x₀ : Space) := fun t t' e => by
    refine ((hball (hmem (s, 0) (by simp [abs_of_pos hs]) (by simp [hs.le]))
      (fun _ => σ)).1 t t' (by simpa [hFdef] using e)).imp id fun h => ⟨h.1, ?_⟩
    exact h.2.elim (fun e => absurd e.2 hs.ne') And.left
  have hflat : ∀ a, S.toFun a ∈ S.doublePoints → S.toFun a ≠ (x₀ : Space) →
      F a = S.toFun a ∧ deriv F a = deriv S.toFun a := fun a ha hne =>
    ⟨by simp [hFdef, (h₁ a ha hne).self_of_nhds],
      Filter.EventuallyEq.deriv_eq ((h₁ a ha hne).mono fun u hu => by simp [hFdef, hu])⟩
  have hdbl : ∀ {a b}, F a = F b → (a : UnitAddCircle) ≠ b →
      S.toFun a = S.toFun b ∧ S.toFun a ∈ S.doublePoints.erase (x₀ : Space) ∧ F a = S.toFun a :=
    fun {a b} e hne => by
      obtain ⟨h, h'⟩ := (hmeet a b e).resolve_left hne
      have hm : S.toFun a ∈ S.doublePoints := mem_doublePoints.2 ⟨a, b, hne, rfl, h.symm⟩
      exact ⟨h, Finset.mem_erase.2 ⟨h', hm⟩, (hflat a hm h').1⟩
  let S' : SingularKnot :=
    { toFun := F
      smooth := S.smooth.add (hφ.const_smul s)
      periodic := fun t => by simp [hFdef, S.periodic t, hφp t]
      deriv_ne_zero := fun t => by
        simpa [hFdef] using (hball (hmem (s, 0) (by simp [abs_of_pos hs]) (by simp [hs.le]))
          (fun _ => σ)).2 t
      eq_or_eq := fun r u t h h' => by
        rcases hmeet r u h with e | ⟨e, -⟩
        · exact .inl e
        rcases hmeet r t h' with e' | ⟨e', -⟩
        · exact .inr (.inl e')
        · exact S.eq_or_eq r u t e e'
      transverse := fun a b e hne => by
        obtain ⟨h, hm, -⟩ := hdbl e hne
        obtain ⟨hne₀, hd⟩ := Finset.mem_erase.1 hm
        rw [(hflat a hd hne₀).2, (hflat b (h ▸ hd) (h ▸ hne₀)).2]
        exact S.transverse a b h hne
      finite_doublePoints := (S.doublePoints.erase (x₀ : Space)).finite_toSet.subset
        fun p ⟨a, b, hne, hpa, hpb⟩ => by
          obtain ⟨-, hm, he⟩ := hdbl (hpa.trans hpb.symm) hne
          rw [← hpa, he]
          exact hm }
  have hdp : S'.doublePoints = S.doublePoints.erase (x₀ : Space) := by
    ext p
    constructor
    · intro hp
      obtain ⟨a, b, hne, hpa, hpb⟩ := mem_doublePoints.1 hp
      obtain ⟨-, hm, he⟩ := hdbl (hpa.trans hpb.symm) hne
      rw [← hpa, show S'.toFun a = F a from rfl, he]
      exact hm
    · intro hp
      obtain ⟨hp₀, hp⟩ := Finset.mem_erase.1 hp
      obtain ⟨a, b, hne, hpa, hpb⟩ := mem_doublePoints.1 hp
      exact mem_doublePoints.2 ⟨a, b, hne,
        (hflat a (hpa ▸ hp) (hpa ▸ hp₀)).1.trans hpa, (hflat b (hpb ▸ hp) (hpb ▸ hp₀)).1.trans hpb⟩
  refine ⟨S', hdp, fun ε κ hεσ hκ => ?_⟩
  have hknot : ∀ w : ℝ × ℝ, 0 < w.1 → w.1 ≤ s → 0 < w.2 → w.2 ≤ s →
      ∃ K : Knot, K.curve = fun t => S.toFun t + w.1 • φ t + w.2 • ψ ε t := fun w a b c d => by
    obtain ⟨hi, hr⟩ := hball (hmem w (by rwa [abs_of_pos a]) (by rwa [abs_of_pos c])) ε
    refine ⟨Knot.ofCurve _ ((S.smooth.add (hφ.const_smul w.1)).add ((hψ ε).const_smul w.2))
      (fun t => by simp [S.periodic t, hφp t, hψp ε t]) hr fun t t' e => ?_, rfl⟩
    rcases hi t t' e with h | ⟨-, h | h⟩
    · exact h
    · exact absurd h.2 a.ne'
    · exact absurd h.2 c.ne'
  obtain ⟨K, hK⟩ := hknot (s, s) hs le_rfl hs le_rfl
  have hder : ∀ (v w : ℝ → Space) t,
      HasDerivAt (fun u : ℝ => v t + (s * u) • w t) (s • w t) 0 := fun v w t => by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul s).smul_const (w t)).const_add (v t)
  have hS : S.IsResolution ε K.type := by
    refine ⟨fun u t => S.toFun t + (s * u) • (φ t + ψ ε t), ⟨?_, by funext t; simp, fun u hu => ?_,
      fun p a b hpa hpb hne => ?_⟩, K, ?_, rfl⟩
    · exact (S.smooth.comp contDiff_snd).add ((contDiff_const.mul contDiff_fst).smul
        ((hφ.comp contDiff_snd).add ((hψ ε).comp contDiff_snd)))
    · have h1 := mul_pos hs hu.1
      have h2 := mul_le_of_le_one_right hs.le hu.2
      obtain ⟨K', hK'⟩ := hknot (s * u, s * u) h1 h2 h1 h2
      exact ⟨K', hK'.trans (funext fun t => by simp [add_assoc])⟩
    · simp only []
      rw [((hder S.toFun (fun t => φ t + ψ ε t) a).fun_sub
        (hder S.toFun (fun t => φ t + ψ ε t) b)).deriv, ← smul_sub, tripleProduct_smul,
        mul_left_comm]
      refine mul_pos hs ?_
      have h := hsum ε p a b hpa hpb hne
      split_ifs at h with hp
      · subst hp; rwa [hεσ]
      · exact h
    · rw [hK]; funext t; simp [add_assoc]
  rw [hκ.unique hS]
  refine ⟨fun u t => F t + (s * u) • ψ ε t, ⟨?_, by funext t; simp [S'], fun u hu => ?_,
    fun p a b hpa hpb hne => ?_⟩, K, ?_, rfl⟩
  · exact ((S.smooth.comp contDiff_snd).add ((hφ.const_smul s).comp contDiff_snd)).add
      ((contDiff_const.mul contDiff_fst).smul ((hψ ε).comp contDiff_snd))
  · obtain ⟨K', hK'⟩ := hknot (s, s * u) hs le_rfl (mul_pos hs hu.1)
      (mul_le_of_le_one_right hs.le hu.2)
    exact ⟨K', hK'⟩
  · obtain ⟨h, hm, hFa⟩ := hdbl (hpa.trans hpb.symm) hne
    obtain ⟨hne₀, hd⟩ := Finset.mem_erase.1 hm
    have hpS : S.toFun a = p := hFa.symm.trans hpa
    simp only []
    rw [((hder F (ψ ε) a).fun_sub (hder F (ψ ε) b)).deriv, ← smul_sub, tripleProduct_smul,
      mul_left_comm]
    refine mul_pos hs ?_
    have h' := hsum ε ⟨p, Finset.mem_of_mem_erase (hdp.subset p.2)⟩ a b hpS (h ▸ hpS) hne
    rw [if_neg fun e => hne₀ (hpS.trans (congrArg Subtype.val e)),
      (h₁ a hd hne₀).self_of_nhds, (h₁ b (h ▸ hd) (h ▸ hne₀)).self_of_nhds, zero_add,
      zero_add] at h'
    show 0 < ((ε ⟨p, _⟩ : ℤ) : ℝ) * tripleProduct (deriv F a) (deriv F b) (ψ ε a - ψ ε b)
    rw [(hflat a hd hne₀).2, (hflat b (h ▸ hd) (h ▸ hne₀)).2]
    exact h'
  · rw [hK]
    simp [hFdef]

end SingularKnot

end Canon
