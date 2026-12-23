import Canon.Bridge.Proofs.Waldhausen.BandMoves
import Canon.Lemmas.Surface.CrossOnce

/-!
# Bands whose cores cross once

The cores of two bands of a closed regular level `h = 0` of a three-manifold cross once when they
have one common point and their velocities there are linearly independent.  `Surface.CrossOnce` is
the topological notion: the two curves are the axes in some plane chart of the surface.  The first
is the second together with the linear independence.

## Main results

* `Published3.Links.Band.crossesOnce_iff`
-/

open Set Metric Filter Topology WaldhausenSphere
open scoped Manifold ContDiff

namespace Published3.Links.Band

/-- The direction from a point of the circle to a nearby one is small. -/
theorem eventually_abs_arg_lt {z : ℂ} (hz : ‖z‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, |(y / z).arg| < ε := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  have h1 : ContinuousAt (fun y : ℂ => |(y / z).arg|) z := by
    refine continuous_abs.continuousAt.comp (ContinuousAt.comp (g := Complex.arg) ?_
      (continuous_id.div_const z).continuousAt)
    simpa [hz0] using Complex.continuousAt_arg (x := 1) (by simp)
  exact h1.eventually (gt_mem_nhds (by simpa [hz0] using hε))

/-- A point of the circle is a turn of another one by the direction between them. -/
theorem mul_exp_arg {z y : ℂ} (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) :
    z * Complex.exp ((y / z).arg * Complex.I) = y := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  have h1 := Complex.norm_mul_exp_arg_mul_I (y / z)
  rw [norm_div, hz, hy, div_one, Complex.ofReal_one, one_mul] at h1
  rw [h1, mul_div_cancel₀ _ hz0]

/-- The smooth criterion for two curves that cross once, in the complex plane. -/
theorem crossOnce_of_linearIndependent {S T : Set ℂ} {z : ℂ} (hST : S ∩ T = {z}) {f g : ℝ → ℂ}
    {u v : ℂ} (hf : HasStrictDerivAt f u 0) (hg : HasStrictDerivAt g v 0) (hf0 : f 0 = z)
    (hg0 : g 0 = z) (huv : LinearIndependent ℝ ![u, v])
    (hS : ∀ ε > 0, ∀ᶠ y in 𝓝 z, y ∈ S ↔ y ∈ f '' Ioo (-ε) ε)
    (hT : ∀ ε > 0, ∀ᶠ y in 𝓝 z, y ∈ T ↔ y ∈ g '' Ioo (-ε) ε) : Surface.CrossOnce S T := by
  let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have hread : ∀ {C : Set ℂ} {c : ℝ → ℂ}, (∀ ε > 0, ∀ᶠ y in 𝓝 z, y ∈ C ↔ y ∈ c '' Ioo (-ε) ε) →
      ∀ ε > 0, ∀ᶠ q in 𝓝 (e z), q ∈ e '' C ↔ q ∈ (e ∘ c) '' Ioo (-ε) ε := fun {C c} hC ε hε => by
    filter_upwards [(e.symm.continuous.tendsto' (e z) z (e.symm_apply_apply z)).eventually
      (hC ε hε)] with q hq
    rw [image_comp, ← e.apply_symm_apply q, e.injective.mem_set_image, e.injective.mem_set_image]
    exact hq
  rw [← Surface.crossOnce_image_homeomorph e.toHomeomorph]
  refine Surface.crossOnce_of_transverse (x := e z) ?_
    (e.toContinuousLinearMap.hasStrictFDerivAt.comp_hasStrictDerivAt 0 hf)
    (e.toContinuousLinearMap.hasStrictFDerivAt.comp_hasStrictDerivAt 0 hg) (congrArg e hf0)
    (congrArg e hg0) (fun hdet => ?_) (hread hS) (hread hT)
  · exact (image_inter e.injective).symm.trans ((congrArg _ hST).trans image_singleton)
  · rw [LinearIndependent.pair_iff] at huv
    have hdet' : u.re * v.im - u.im * v.re = 0 := hdet
    have h1 := huv v.im (-u.im) (Complex.ext (by simp; linarith) (by simp; ring))
    have h2 := huv v.re (-u.re) (Complex.ext (by simp; ring) (by simp; linarith))
    have h3 := huv 1 0 (by
      rw [one_smul, zero_smul, add_zero]
      exact Complex.ext (neg_eq_zero.1 h2.2) (neg_eq_zero.1 h1.2))
    exact one_ne_zero h3.1

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- The loop of a band runs through the points of its core. -/
theorem mem_range_loop_iff (a : Band h) (x : {x // h x = 0}) :
    x ∈ range a.loop ↔ x.1 ∈ a.core := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), rfl⟩
  · rintro ⟨z, hz, hx⟩
    exact ⟨⟨z, hz⟩, Subtype.ext hx⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
  (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsCompact {x | h x = 0})

include hh hreg hS

/-- Near a common point of two cores the curve of the one band, read in the annulus of the other,
is smooth, and its derivative is carried to the velocity. -/
theorem exists_read (a b : Band h) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (heq : a.toFun z = b.toFun w) :
    ∃ (c : ℝ → ℂ) (v : ℂ), HasStrictDerivAt c v 0 ∧ c 0 = z ∧
      (∀ᶠ t : ℝ in 𝓝 0, a.toFun (c t) = b.toFun (w * Complex.exp (t * Complex.I))) ∧
      b.velocity w = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun z v := by
  set A : Set ℂ := {v | ‖v‖ ∈ Ioo (1 / 2 : ℝ) 2}
  obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse z (Band.norm_mem hz)
  have hPz : P (a.toFun z) = z := hPa.self_of_nhds
  let c : ℝ → N := fun t => b.toFun (w * Complex.exp (t * Complex.I))
  have hc0 : c 0 = a.toFun z := by simp [c, heq]
  have hnorm : ∀ t : ℝ, ‖w * Complex.exp (t * Complex.I)‖ = 1 := fun t => by
    rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c 0 :=
    (b.contMDiffAt (Band.norm_mem (hnorm 0))).comp (0 : ℝ) ((contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)).contMDiff.contMDiffAt)
  have hPc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (P ∘ c) 0 :=
    (show ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (c 0) by rw [hc0]; exact hP).comp (0 : ℝ) hcs
  have hread : ∀ᶠ t in 𝓝 (0 : ℝ), a.toFun (P (c t)) = c t := by
    have hE := a.isOpenEmbedding_restrict hh hreg hS
    obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hPa
    have hopen := hE.isOpenMap _ (hVo.preimage (continuous_subtype_val (p := fun v => v ∈ A)))
    have hmem : ∀ t : ℝ, h (c t) = 0 := fun t => b.map_eq_zero _ (Band.norm_mem (hnorm t))
    have hcc : ContinuousAt (fun t : ℝ => (⟨c t, hmem t⟩ : {x // h x = 0})) 0 :=
      IsInducing.subtypeVal.continuousAt_iff.2 hcs.continuousAt
    filter_upwards [hcc.eventually_mem (hopen.mem_nhds
      ⟨⟨z, Band.norm_mem hz⟩, hzV, Subtype.ext hc0.symm⟩)] with t ⟨⟨v, hvA⟩, hvV, hvt⟩
    have hv : a.toFun v = c t := congrArg Subtype.val hvt
    rw [← hv, show P (a.toFun v) = v from hV hvV]
  have h0 : (P ∘ c) 0 = z := by simp [hc0, hPz]
  have hd : HasStrictDerivAt (P ∘ c) (deriv (P ∘ c) 0) 0 :=
    (contMDiffAt_iff_contDiffAt.1 hPc).hasStrictDerivAt (by simp)
  refine ⟨P ∘ c, _, hd, h0, hread, ?_⟩
  rw [← b.hasMFDerivAt_curve hw]
  have h2 := (h0.symm ▸ ((a.contMDiffAt (Band.norm_mem hz)).mdifferentiableAt
    (by simp)).hasMFDerivAt).comp (0 : ℝ) hd.hasDerivAt.hasFDerivAt.hasMFDerivAt
  have h3 := (h2.congr_of_eventuallyEq (hread.mono fun t ht => ht.symm)).mfderiv
  have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ) = _ := DFunLike.congr_fun h3 (1 : ℝ)
  rw [h4]
  have key : ∀ y v : ℂ, y = z → mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun y
      (ContinuousLinearMap.toSpanSingleton ℝ v 1) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun z v := by
    rintro _ v rfl
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact key _ _ h0

/-- Cores with one common point and linearly independent velocities there are the axes in some
plane chart of the surface. -/
theorem crossOnce_of_crossesOnce {a b : Band h} (hab : a.CrossesOnce b) :
    Surface.CrossOnce (range a.loop) (range b.loop) := by
  obtain ⟨z, w, hz, hw, heq, hint, hli⟩ := hab
  obtain ⟨c, v, hc, hc0, hread, hvel⟩ := exists_read hh hreg hS a b hz hw heq
  set A : Set ℂ := {v | ‖v‖ ∈ Ioo (1 / 2 : ℝ) 2}
  have hA : IsOpen A := isOpen_Ioo.preimage continuous_norm
  have hzA : z ∈ A := Band.norm_mem hz
  let E : A → {x // h x = 0} := fun y => ⟨a.toFun y, a.map_eq_zero y y.2⟩
  have hE : IsOpenEmbedding E := a.isOpenEmbedding_restrict hh hreg hS
  -- the two cores in the annulus of the first band
  set S : Set ℂ := sphere 0 1
  set T : Set ℂ := {y | y ∈ A ∧ a.toFun y ∈ b.core}
  have hST : S ∩ T = {z} := by
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨mem_sphere_zero_iff_norm.2 hz, hzA,
      w, mem_sphere_zero_iff_norm.2 hw, heq.symm⟩)
    rintro y ⟨hyS, hyA, hy⟩
    exact a.injOn hyA hzA (mem_singleton_iff.1 (hint ▸ ⟨mem_image_of_mem _ hyS, hy⟩))
  have hsub : range a.loop ∩ range b.loop ⊆ range E := by
    rintro _ ⟨⟨y, rfl⟩, -⟩
    exact ⟨⟨y, Band.norm_mem (Circle.norm_coe y)⟩, rfl⟩
  rw [← Surface.crossOnce_preimage_iff hE hsub]
  have e1 : E ⁻¹' range a.loop = Subtype.val ⁻¹' S := by
    ext y
    rw [mem_preimage, mem_range_loop_iff]
    refine ⟨fun ⟨y', hy', h'⟩ => ?_, fun hy => mem_image_of_mem _ hy⟩
    rwa [mem_preimage, ← a.injOn (Band.norm_mem (mem_sphere_zero_iff_norm.1 hy')) y.2 h']
  have e2 : E ⁻¹' range b.loop = Subtype.val ⁻¹' T := by
    ext y
    rw [mem_preimage, mem_range_loop_iff]
    exact ⟨fun hy => ⟨y.2, hy⟩, fun hy => hy.2⟩
  rw [e1, e2, Surface.crossOnce_preimage_iff hA.isOpenEmbedding_subtypeVal
    (by rw [hST, Subtype.range_coe]; exact singleton_subset_iff.2 hzA)]
  -- a time for which the second curve is read in the annulus
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hread.and (hc.hasDerivAt.continuousAt.eventually_mem (hA.mem_nhds (hc0.symm ▸ hzA))))
  replace hball : ∀ t : ℝ, |t| < r →
      a.toFun (c t) = b.toFun (w * Complex.exp (t * Complex.I)) ∧ c t ∈ A := fun t ht =>
    hball (by simpa [Real.dist_eq] using ht)
  let g : ℝ → ℂ := fun t => if |t| < r then c t else 10
  have hg : HasStrictDerivAt g v 0 := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hr))]
      with t ht
    simp [g, ht]
  have hf : HasStrictDerivAt (fun s : ℝ => z * Complex.exp (s * Complex.I)) (Complex.I * z) 0 := by
    have h1 := ((Complex.ofRealCLM.hasStrictDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
    simpa [mul_comm] using h1.const_mul z
  have huv : LinearIndependent ℝ ![Complex.I * z, v] := by
    let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun z
    refine LinearIndependent.of_comp D.toLinearMap ?_
    convert hli using 1
    refine funext fun i => ?_
    fin_cases i
    · rfl
    · exact hvel.symm
  refine crossOnce_of_linearIndependent hST hf hg (by simp) (by simp [g, hr, hc0]) huv
    (fun ε hε => ?_) fun ε hε => ?_
  · filter_upwards [eventually_abs_arg_lt hz hε] with y hy
    constructor
    · exact fun hyS => ⟨(y / z).arg, abs_lt.1 hy, mul_exp_arg hz (mem_sphere_zero_iff_norm.1 hyS)⟩
    · rintro ⟨t, -, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, hz, Complex.norm_exp_ofReal_mul_I, one_mul])
  · -- near the crossing point the points of the second curve have parameters near `w`
    have hρ : 0 < min ε r := lt_min hε hr
    obtain ⟨W, hW, hWo, hwW⟩ := _root_.mem_nhds_iff.1 (eventually_abs_arg_lt hw hρ)
    obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1
      ((b.isOpenEmbedding_restrict hh hreg hS).isOpenMap _
        (hWo.preimage (continuous_subtype_val (p := fun v => v ∈ A))))
    have hzO : a.toFun z ∈ O := by
      have h1 : (⟨a.toFun z, a.map_eq_zero z hzA⟩ : {x // h x = 0}) ∈ Subtype.val ⁻¹' O :=
        hOW ▸ ⟨⟨w, Band.norm_mem hw⟩, hwW, Subtype.ext heq.symm⟩
      exact h1
    have h10 : z ≠ 10 := by
      rintro rfl
      norm_num at hz
    filter_upwards [hA.mem_nhds hzA, (a.contMDiffAt hzA).continuousAt.eventually_mem
      (hO.mem_nhds hzO), eventually_ne_nhds h10] with y hyA hyO hy10
    constructor
    · rintro ⟨-, w', hw', hy⟩
      have h1 : (⟨a.toFun y, a.map_eq_zero y hyA⟩ : {x // h x = 0}) ∈ Subtype.val ⁻¹' O := hyO
      rw [hOW] at h1
      obtain ⟨w'', hw'', hy'⟩ := h1
      have hw1 := mem_sphere_zero_iff_norm.1 hw'
      obtain rfl : w''.1 = w' :=
        b.injOn w''.2 (Band.norm_mem hw1) ((congrArg Subtype.val hy').trans hy.symm)
      have ht := hW hw''
      have htr : |(w''.1 / w).arg| < r := lt_of_lt_of_le ht (min_le_right _ _)
      refine ⟨(w''.1 / w).arg, abs_lt.1 (lt_of_lt_of_le ht (min_le_left _ _)), ?_⟩
      have h2 := hball _ htr
      rw [mul_exp_arg hw hw1, hy] at h2
      exact (if_pos htr).trans (a.injOn h2.2 hyA h2.1)
    · rintro ⟨t, -, rfl⟩
      by_cases ht : |t| < r
      · have h2 := hball t ht
        rw [show g t = c t from if_pos ht]
        exact ⟨h2.2, _, mem_sphere_zero_iff_norm.2 (by
          rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, one_mul]), h2.1.symm⟩
      · exact absurd (if_neg ht) hy10

/-- **Bands whose cores cross once** are those whose cores cross once in the surface and are not
tangent at the crossing point. -/
theorem crossesOnce_iff (a b : Band h) :
    a.CrossesOnce b ↔ Surface.CrossOnce (range a.loop) (range b.loop) ∧
      ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → a.toFun z = b.toFun w →
        LinearIndependent ℝ ![a.velocity z, b.velocity w] := by
  constructor
  · refine fun hab => ⟨crossOnce_of_crossesOnce hh hreg hS hab, fun z' w' hz' hw' h' => ?_⟩
    obtain ⟨z, w, hz, hw, heq, hint, hli⟩ := hab
    have h1 : a.toFun z' = a.toFun z := by
      have : a.toFun z' ∈ a.core ∩ b.core := ⟨⟨z', mem_sphere_zero_iff_norm.2 hz', rfl⟩,
        w', mem_sphere_zero_iff_norm.2 hw', h'.symm⟩
      exact mem_singleton_iff.1 (hint ▸ this)
    obtain rfl := a.injOn (Band.norm_mem hz') (Band.norm_mem hz) h1
    obtain rfl := b.injOn (Band.norm_mem hw') (Band.norm_mem hw) (h'.symm.trans heq)
    exact hli
  · rintro ⟨⟨φ, -, hφ, -, -⟩, hli⟩
    obtain ⟨⟨z, hz⟩, w, hw⟩ : φ (0, 0) ∈ range a.loop ∩ range b.loop := hφ ▸ mem_singleton _
    have heq : a.toFun z = b.toFun w := congrArg Subtype.val (hz.trans hw.symm)
    refine ⟨z, w, Circle.norm_coe z, Circle.norm_coe w, heq, ?_,
      hli z w (Circle.norm_coe z) (Circle.norm_coe w) heq⟩
    refine subset_antisymm (fun x hx => ?_) (singleton_subset_iff.2
      ⟨⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), rfl⟩,
        w, mem_sphere_zero_iff_norm.2 (Circle.norm_coe w), heq.symm⟩)
    have h1 : (⟨x, a.core_subset hx.1⟩ : {x // h x = 0}) ∈ range a.loop ∩ range b.loop :=
      ⟨(mem_range_loop_iff a _).2 hx.1, (mem_range_loop_iff b _).2 hx.2⟩
    rw [hφ, ← hz] at h1
    exact congrArg Subtype.val (mem_singleton_iff.1 h1)

end Published3.Links.Band
