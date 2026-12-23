import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.Topology.CircleLog

/-!
# Tubes adapted to a chart of the base

Near the image of its core a tube of a Seifert fibration can be reparametrised so that its
projection is the model projection, read in any given chart of the base centred there.  The change
of chart is a homeomorphism of plane discs fixing the centre; its winding number about the centre
is `± 1`, so, after a reflection of the tube, the quotient by the identity has a continuous root of
order `q`, which corrects the first coordinate of the tube.

* `Manifold3.exists_periodic_log`: the winding number `± 1` of an open embedding of the plane.
* `Manifold3.exists_tubeMap`: the lift of a map of the orbit space.
* `Manifold3.SeifertFibration.IsTube.exists_adapted`: the adapted tube.
* `Manifold3.SeifertFibration.exists_adapted_tube`: an adapted tube about the fibre over a point.
-/

open Set Topology Complex ComplexConjugate

namespace Manifold3

/-- Two continuous logarithms of one function on the plane differ by a constant. -/
theorem exists_int_of_exp_eq_exp {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, exp (f z) = exp (g z)) : ∃ n : ℤ, ∀ z, f z = g z + n * (2 * Real.pi * I) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h 0)
  have hg' : Continuous fun z => g z + n * (2 * Real.pi * I) := hg.add continuous_const
  have key := isCoveringMap_exp.eq_of_comp_eq hf hg' (funext fun z => Subtype.ext (by
    simp only [Function.comp_apply]
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])) 0 hn
  exact ⟨n, congrFun key⟩

/-- A nowhere vanishing function of the punctured plane, read through the exponential, has a
logarithm, whose increment over a turn is a multiple of `2πi`. -/
theorem exists_log_exp_comp {f : ℂ → ℂ} (hf : Continuous f) (h0 : ∀ z, f (exp z) ≠ 0) :
    ∃ (l : ℂ → ℂ) (k : ℤ), Continuous l ∧ (∀ z, exp (l z) = f (exp z)) ∧
      ∀ (z : ℂ) (n : ℤ), l (z + n * (2 * Real.pi * I)) = l z + (n * k : ℤ) * (2 * Real.pi * I) := by
  obtain ⟨l, hl, hlexp⟩ := CircleLog.exists_continuous_log _ (hf.comp continuous_exp) h0
  simp only [Function.comp_apply] at hlexp
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq_exp (f := fun z => l (z + 2 * Real.pi * I)) (g := l)
    (hl.comp (continuous_add_const _)) hl fun z => by
      rw [hlexp, hlexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨l, k, hl, hlexp, fun z n => ?_⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show z + ((n + 1 : ℤ) : ℂ) * (2 * Real.pi * I) =
      z + ((n : ℤ) : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I by push_cast; ring, hk, ih]
    push_cast
    ring
  | pred n ih =>
    have h := hk (z + ((-n - 1 : ℤ) : ℂ) * (2 * Real.pi * I))
    rw [show z + ((-n - 1 : ℤ) : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I =
      z + ((-n : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring, ih] at h
    rw [eq_sub_of_add_eq h.symm]
    push_cast
    ring

/-- An open embedding of the plane fixing the origin winds once about it, forwards or backwards. -/
theorem exists_periodic_log {G : ℂ → ℂ} (hG : IsOpenEmbedding G) (h0 : G 0 = 0) :
    ∃ (l : ℂ → ℂ) (k : ℤ), Continuous l ∧ (∀ z, exp (l z) = G (exp z)) ∧ (k = 1 ∨ k = -1) ∧
      ∀ z, l (z + 2 * Real.pi * I) = l z + k * (2 * Real.pi * I) := by
  have hne : ∀ v, v ≠ 0 → G v ≠ 0 := fun v hv he => hv (hG.injective (he.trans h0.symm))
  obtain ⟨l, k, hl, hlexp, hlk⟩ := exists_log_exp_comp hG.continuous fun z => hne _ (exp_ne_zero z)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hG.isOpen_range 0 ⟨0, h0⟩
  have hmem : ∀ v, discMap 0 δ v ∈ range G := fun v => hball (discMap_mem_ball 0 hδ v)
  choose P hP using hmem
  have hPc : Continuous P := hG.isEmbedding.continuous_iff.mpr
    ((isOpenEmbedding_discMap 0 hδ).continuous.congr fun v => (hP v).symm)
  have hP0 : ∀ v, v ≠ 0 → P v ≠ 0 := fun v hv he => by
    have h := hP v
    rw [he, h0] at h
    exact hv ((isOpenEmbedding_discMap 0 hδ).injective ((discMap_zero 0 δ).trans h)).symm
  obtain ⟨m, k', hm, hmexp, hmk⟩ := exists_log_exp_comp hPc fun z => hP0 _ (exp_ne_zero z)
  let r : ℂ → ℝ := fun v => Real.log (δ * (√(1 + ‖v‖ ^ 2))⁻¹)
  have hr : Continuous r := by
    refine Continuous.log (by fun_prop (disch := intro; positivity)) fun v => ?_
    positivity
  have hR : ∀ v, exp (r v : ℂ) * v = discMap 0 δ v := fun v => by
    have hp : (0 : ℝ) < δ * (√(1 + ‖v‖ ^ 2))⁻¹ := by positivity
    simp only [r, ← Complex.ofReal_exp, Real.exp_log hp, discMap, zero_add]
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq_exp (f := fun z => l (m z))
    (g := fun z => (r (exp z) : ℂ) + z) (hl.comp hm)
    ((continuous_ofReal.comp (hr.comp continuous_exp)).add continuous_id) fun z => by
      rw [hlexp, hmexp, hP, Complex.exp_add, hR]
  have hkey : k' * k = 1 := by
    have h1 := hn ((0 : ℂ) + ((1 : ℤ) : ℂ) * (2 * Real.pi * I))
    rw [hmk, hlk, hn 0, one_mul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] at h1
    have h2 : ((k' * k : ℤ) : ℂ) * (2 * Real.pi * I) = ((1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
      linear_combination h1
    exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero h2
  exact ⟨l, k, hl, hlexp, (Int.eq_one_or_neg_one_of_mul_eq_one' hkey).imp (·.2) (·.2),
    fun z => by simpa using hlk z 1⟩

/-- An open embedding of the plane fixing the origin with winding number one is the identity times
the `q`-th power of a continuous function on the punctured plane. -/
theorem exists_root {G l : ℂ → ℂ} (hl : Continuous l) (hlG : ∀ z, exp (l z) = G (exp z))
    (hl1 : ∀ z, l (z + 2 * Real.pi * I) = l z + 2 * Real.pi * I) {q : ℕ} (hq : q ≠ 0) :
    ∃ c : ℂ → ℂ, ContinuousOn c {0}ᶜ ∧ ∀ v, v ≠ 0 → c v ^ q * v = G v := by
  have hper : ∀ z w, exp z = exp w → l z - z = l w - w := fun z w h => by
    have hp : Function.Periodic (fun z => l z - z) (2 * Real.pi * I) := fun x => by
      simp only [hl1]; ring
    obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    exact hp.int_mul n w
  let f : {v : ℂ // v ≠ 0} → ℂ := fun v => exp ((l (log v) - log v) / q)
  have hf : ∀ z, f ⟨exp z, exp_ne_zero z⟩ = exp ((l z - z) / q) := fun z => by
    simp only [f]
    rw [hper (log (exp z)) z (by rw [exp_log (exp_ne_zero z)])]
  have hfc : Continuous f := by
    refine ((isCoveringMap_exp.isOpenMap).isQuotientMap isCoveringMap_exp.continuous
      fun v => ⟨log v, Subtype.ext (exp_log v.2)⟩).continuous_iff.mpr ?_
    exact (continuous_exp.comp ((hl.sub continuous_id).div_const _)).congr fun z => (hf z).symm
  refine ⟨fun v => exp ((l (log v) - log v) / q), continuousOn_iff_continuous_domRestrict.mpr hfc,
    fun v hv => ?_⟩
  rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq), exp_sub, hlG, exp_log hv,
    div_mul_cancel₀ _ hv]

/-- A map of the orbit space that fixes the orbit of the core and has a root lifts to the open
solid torus and commutes with the action. -/
theorem exists_tubeMap {p : ℤ} {q : ℕ} (hq : q ≠ 0) {G : ℂ → ℂ} (hG : IsOpenEmbedding G)
    (h0 : G 0 = 0) {c : ℂ → ℂ} (hc : ContinuousOn c {0}ᶜ)
    (hcq : ∀ v, v ≠ 0 → c v ^ q * v = G v) :
    ∃ Z : ℂ × Circle → ℂ × Circle, IsOpenEmbedding Z ∧
      (∀ a, tubeProj p q (Z a) = G (tubeProj p q a)) ∧
      ∀ θ a, Z (tubeAct p q θ a) = tubeAct p q θ (Z a) := by
  let F : ℂ × Circle → ℂ := fun a => a.1 * c (tubeProj p q a)
  let Z : ℂ × Circle → ℂ × Circle := fun a => (F a, a.2)
  have hproj : ∀ a, tubeProj p q (Z a) = G (tubeProj p q a) := fun a => by
    by_cases ha : a.1 = 0
    · rw [(tubeProj_eq_zero_iff hq).mpr ha, h0, (tubeProj_eq_zero_iff hq).mpr]
      simp [Z, F, ha]
    · rw [← hcq _ fun h => ha ((tubeProj_eq_zero_iff hq).mp h)]
      simp only [Z, F, tubeProj, mul_pow]
      ring
  have hFn : ∀ a, ‖F a‖ ^ q = ‖G (tubeProj p q a)‖ := fun a => by
    rw [← hproj, norm_tubeProj]
  have hZc : Continuous Z := by
    refine Continuous.prodMk (continuous_iff_continuousAt.mpr fun a => ?_) continuous_snd
    by_cases ha : a.1 = 0
    · have hF0 : F a = 0 := by simp [F, ha]
      rw [Metric.continuousAt_iff']
      intro ε hε
      rw [hF0]
      have hg : Filter.Tendsto (fun b => ‖G (tubeProj p q b)‖) (𝓝 a) (𝓝 0) := by
        have h := ((hG.continuous.comp (continuous_tubeProj (p := p) (q := q))).norm).tendsto a
        simpa [(tubeProj_eq_zero_iff (p := p) hq).mpr ha, h0] using h
      filter_upwards [(tendsto_order.mp hg).2 (ε ^ q) (by positivity)] with b hb
      rw [dist_zero_right]
      exact lt_of_pow_lt_pow_left₀ q hε.le (by rwa [hFn])
    · refine continuous_fst.continuousAt.mul ((hc.continuousAt ?_).comp
        continuous_tubeProj.continuousAt)
      exact isOpen_compl_singleton.mem_nhds fun h => ha ((tubeProj_eq_zero_iff hq).mp h)
  have hcne : ∀ v, v ≠ 0 → c v ≠ 0 := fun v hv h => hv (hG.injective (by
    rw [← hcq v hv, h, zero_pow hq, zero_mul, h0]))
  have hinj : Function.Injective Z := fun a b h => by
    have hv : tubeProj p q a = tubeProj p q b := hG.injective (by rw [← hproj, ← hproj, h])
    have h2 : a.2 = b.2 := (congrArg Prod.snd h : (Z a).2 = (Z b).2)
    refine Prod.ext ?_ h2
    by_cases ha : a.1 = 0
    · rw [ha, (tubeProj_eq_zero_iff (p := p) hq).mp (hv ▸ (tubeProj_eq_zero_iff hq).mpr ha)]
    · have h1 : a.1 * c (tubeProj p q a) = b.1 * c (tubeProj p q b) := congrArg Prod.fst h
      rw [← hv] at h1
      exact mul_right_cancel₀ (hcne _ fun h => ha ((tubeProj_eq_zero_iff hq).mp h)) h1
  refine ⟨Z, ?_, hproj, fun θ a => ?_⟩
  · let O := tubeProj p q ⁻¹' range G
    have hO : IsOpen O := hG.isOpen_range.preimage continuous_tubeProj
    let g : ℂ × Circle → O := fun a => ⟨Z a, ⟨_, (hproj a).symm⟩⟩
    have hgs : Function.Surjective g := by
      rintro ⟨b, v, hv⟩
      by_cases hv0 : v = 0
      · refine ⟨b, Subtype.ext (Prod.ext ?_ rfl)⟩
        have hb : b.1 = 0 := (tubeProj_eq_zero_iff (p := p) hq).mp (by rw [← hv, hv0, h0])
        simp [g, Z, F, hb]
      · refine ⟨(b.1 / c v, b.2), Subtype.ext (Prod.ext ?_ rfl)⟩
        have hw : tubeProj p q (b.1 / c v, b.2) = v := by
          have h1 : b.1 ^ q * ((b.2 ^ (-p) : Circle) : ℂ) = c v ^ q * v :=
            hv.symm.trans (hcq v hv0).symm
          simp only [tubeProj, div_pow]
          rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero q (hcne v hv0)), h1, mul_comm]
        simp only [g, Z, F, hw, div_mul_cancel₀ _ (hcne v hv0)]
    have hgp : IsProperMap g := by
      have := hO.locallyCompactSpace
      refine isProperMap_iff_isCompact_preimage.mpr ⟨hZc.subtype_mk _, fun K hK => ?_⟩
      have hK' : IsCompact (G ⁻¹' ((fun b : O => tubeProj p q b.1) '' K)) :=
        hG.isEmbedding.isInducing.isCompact_preimage'
          (hK.image (continuous_tubeProj.comp continuous_subtype_val))
          (by rintro _ ⟨b, -, rfl⟩; exact b.2)
      refine ((isProperMap_tubeProj (p := p) hq).isCompact_preimage hK').of_isClosed_subset
        (hK.isClosed.preimage (hZc.subtype_mk _)) fun a ha => ⟨g a, ha, hproj a⟩
    have hgi : Function.Injective g := fun a b h => hinj (congrArg Subtype.val h)
    refine hO.isOpenEmbedding_subtypeVal.comp
      (IsOpenEmbedding.of_continuous_injective_isOpenMap hgp.continuous hgi fun U hU => ?_)
    rw [← compl_compl U, image_compl_eq ⟨hgi, hgs⟩]
    exact (hgp.isClosedMap _ hU.isClosed_compl).isOpen_compl
  · refine Prod.ext ?_ rfl
    simp only [Z, F, tubeProj_tubeAct]
    simp only [tubeAct, mul_assoc]

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {p : ℤ} {q : ℕ}
  {φ : ℂ × Circle → M}

/-- The projection commutes with a reflection of the disc. -/
theorem tubeProj_conj (a : ℂ × Circle) :
    tubeProj (-p) q (conj a.1, a.2) = conj (tubeProj p q a) := by
  simp only [tubeProj, map_mul, map_pow, ← Circle.coe_inv_eq_conj, ← zpow_neg]

/-- A tube followed by a reflection of the disc has type `(-p, q)`. -/
theorem SeifertFibration.IsTube.conj (h : S.IsTube p q φ) :
    S.IsTube (-p) q fun a => φ (starRingEnd ℂ a.1, a.2) := by
  let e : ℂ × Circle ≃ₜ ℂ × Circle :=
    Complex.conjCLE.toHomeomorph.prodCongr (Homeomorph.refl Circle)
  refine ⟨h.isOpenEmbedding.comp e.isOpenEmbedding, h.isCoprime.neg_left, h.ne_zero, fun a x => ?_⟩
  have key : ∀ θ, tubeAct p q θ (starRingEnd ℂ a.1, a.2) =
      (starRingEnd ℂ (tubeAct (-p) q θ a).1, (tubeAct (-p) q θ a).2) := fun θ => by
    simp only [tubeAct, map_mul, ← Circle.coe_inv_eq_conj, zpow_neg, inv_inv]
  simp only [h.rel_iff, key]

/-- Near its core a tube can be reparametrised so that its projection is the model projection in a
given chart of the base centred there, scaled into a disc. -/
theorem SeifertFibration.IsTube.exists_adapted (hφ : S.IsTube p q φ) {j : ℂ → Quotient S.fibres}
    (hj : IsOpenEmbedding j) (hj0 : j 0 = S.fibreMk (φ (0, 1))) :
    ∃ (p' : ℤ) (φ' : ℂ × Circle → M) (ρ : ℝ), 0 < ρ ∧ S.IsTube p' q φ' ∧
      ∀ a, S.fibreMk (φ' a) = j (discMap 0 ρ (tubeProj p' q a)) := by
  obtain ⟨c, hc, hcφ, -⟩ := hφ.exists_chart
  have hc0 : c 0 = j 0 := by
    rw [hj0, ← hcφ, (tubeProj_eq_zero_iff (p := p) hφ.ne_zero).mpr rfl]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hc.isOpen_range.preimage hj.continuous) 0 ⟨0, hc0⟩
  choose G hG using fun v => show j (discMap 0 ρ v) ∈ range c from hball (discMap_mem_ball 0 hρ v)
  have hGo : IsOpenEmbedding G := IsOpenEmbedding.of_comp _ hc
    (by
      rw [show c ∘ G = j ∘ discMap 0 ρ from funext hG]
      exact hj.comp (isOpenEmbedding_discMap 0 hρ))
  have hG0 : G 0 = 0 := hc.injective (by rw [hG, discMap_zero, hc0])
  obtain ⟨l, k, hl, hlG, hk, hlk⟩ := exists_periodic_log hGo hG0
  rcases hk with rfl | rfl
  · obtain ⟨r, hr, hrq⟩ := exists_root hl hlG (by simpa using hlk) hφ.ne_zero
    obtain ⟨Z, hZ, hZp, hZa⟩ := exists_tubeMap (p := p) hφ.ne_zero hGo hG0 hr hrq
    refine ⟨p, φ ∘ Z, ρ, hρ, ⟨hφ.isOpenEmbedding.comp hZ, hφ.isCoprime, hφ.ne_zero,
      fun a x => ?_⟩, fun a => ?_⟩
    · simp only [Function.comp_apply, hφ.rel_iff, hZa]
    · rw [Function.comp_apply, ← hcφ, hZp, hG]
  · obtain ⟨r, hr, hrq⟩ := exists_root (G := fun v => starRingEnd ℂ (G v))
      (l := fun z => starRingEnd ℂ (l z)) (continuous_conj.comp hl)
      (fun z => by rw [Complex.exp_conj, hlG])
      (fun z => by simp only [hlk, map_add, map_mul, map_ofNat, map_intCast, Complex.conj_I,
        Complex.conj_ofReal]; push_cast; ring) hφ.ne_zero
    obtain ⟨Z, hZ, hZp, hZa⟩ := exists_tubeMap (p := -p) hφ.ne_zero
      (Complex.conjCLE.toHomeomorph.isOpenEmbedding.comp hGo) (by simp [hG0]) hr hrq
    refine ⟨-p, (fun a => φ (starRingEnd ℂ a.1, a.2)) ∘ Z, ρ, hρ,
      ⟨hφ.conj.isOpenEmbedding.comp hZ, hφ.conj.isCoprime, hφ.ne_zero, fun a x => ?_⟩, fun a => ?_⟩
    · simp only [Function.comp_apply, hZa]
      exact hφ.conj.rel_iff (Z a) x
    · have h := tubeProj_conj (p := -p) (q := q) (Z a)
      rw [neg_neg] at h
      rw [Function.comp_apply, ← hcφ, h, hZp, ← hG]
      simp

/-- Around the fibre over the centre of a chart of the base there is a tube whose projection is
the model projection in the chart, scaled into a disc. -/
theorem SeifertFibration.exists_adapted_tube (S : SeifertFibration M)
    (hM : TopManifold.boundary 3 M = ∅) {j : ℂ → Quotient S.fibres} (hj : IsOpenEmbedding j) :
    ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (ρ : ℝ), 0 < ρ ∧ S.IsTube p q φ ∧
      ∀ a, S.fibreMk (φ a) = j (discMap 0 ρ (tubeProj p q a)) := by
  obtain ⟨p, q, φ, c, hφ, -, hcφ, -, -, hc0⟩ :=
    S.exists_tube_chart hM (j 0) (U := univ) Filter.univ_mem
  obtain ⟨p', φ', ρ, h⟩ := hφ.exists_adapted hj (by
    rw [← hcφ, (tubeProj_eq_zero_iff (p := p) hφ.ne_zero).mpr rfl, hc0])
  exact ⟨p', q, φ', ρ, h⟩

end Manifold3
