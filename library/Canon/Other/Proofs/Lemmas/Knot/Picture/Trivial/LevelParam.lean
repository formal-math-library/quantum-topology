import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Tangent

/-!
# The slices of a cobordism near a regular point

At a point at which the time is not stationary on the surface, also at an end of the slab, the time
and one parameter are coordinates on the surface: the slices near the point are one moving regular
curve.

## Main results

* `LinkCobordism.exists_levelParam`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁) {p : SpaceTime}

/-- In a chart the two last coordinates of a tangent vector vanish. -/
private lemma tangentSpan_coord_eq_zero
    {φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4))} (hp : p ∈ T.carrier)
    (hpφ : p ∈ φ.source) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hmem : ∀ x ∈ φ.source, x ∈ T.carrier ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0) {v : SpaceTime}
    (hv : v ∈ tangentSpan T.carrier p) :
    fderiv ℝ φ p v 2 = 0 ∧ fderiv ℝ φ p v 3 = 0 := by
  have hD : HasFDerivAt φ (fderiv ℝ φ p) p :=
    ((hφ.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hpφ)).hasFDerivAt
  have hzero : ∀ k : Fin 4, (k = 2 ∨ k = 3) → fderiv ℝ φ p v k = 0 := fun k hk => by
    have hev : ∀ᶠ x in 𝓝[T.carrier] p, φ x k = φ p k := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hpφ)] with x hx hxs
      obtain ⟨-, h2, h3⟩ := (hmem x hxs).1 hx
      obtain ⟨-, h2', h3'⟩ := (hmem p hpφ).1 hp
      rcases hk with rfl | rfl
      · rw [h2, h2']
      · rw [h3, h3']
    simpa using tangentSpan_le_ker ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hD) hev hv
  exact ⟨hzero 2 (.inl rfl), hzero 3 (.inr rfl)⟩

/-- Near a regular point the slices at the times of the slab are one regular curve depending
smoothly on the time: nearby points of the surface are on it and regular, and its velocity spans
the horizontal tangent vectors. -/
theorem exists_levelParam (hp : p ∈ T.carrier)
    (hreg : ¬ T.IsCriticalPoint p) :
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), (∀ᶠ z in 𝓝 (p.2, (0 : ℝ)), ContDiffAt ℝ ∞ f z) ∧
      f (p.2, 0) = p.1 ∧
      partialParam f (p.2, 0) ≠ 0 ∧
      (∀ᶠ z in 𝓝 (p.2, (0 : ℝ)), z.1 ∈ Icc (0 : ℝ) 1 → (f z, z.1) ∈ T.carrier) ∧
      (∀ η > 0, ∀ᶠ y in 𝓝[T.carrier] p, ∃ s, |s| < η ∧ f (y.2, s) = y.1) ∧
      ∀ᶠ z in 𝓝 (p.2, (0 : ℝ)), z.1 ∈ Icc (0 : ℝ) 1 → ¬ T.IsCriticalPoint (f z, z.1) ∧
        ∀ v ∈ tangentSpan T.carrier (f z, z.1), v.2 = 0 → ∃ c : ℝ, v.1 = c • partialParam f z := by
  obtain ⟨φ, hpφ, hφ, hφ', hslab, hmem⟩ := T.exists_chart p hp
  obtain ⟨h0, h2, h3⟩ := (hmem p hpφ).1 hp
  -- the time increases along one of the two first coordinates
  have hD : HasFDerivAt φ (fderiv ℝ φ p) p :=
    ((hφ.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hpφ)).hasFDerivAt
  have hD' : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ p)) (φ p) :=
    ((hφ'.differentiableOn (by simp)).differentiableAt
      (φ.open_target.mem_nhds (φ.map_source hpφ))).hasFDerivAt
  set D := fderiv ℝ φ p
  set D' := fderiv ℝ φ.symm (φ p)
  have hinv : ∀ v, D' (D v) = v := by
    have := ((hD'.comp p hD).congr_of_eventuallyEq (eventually_of_mem
      (φ.open_source.mem_nhds hpφ) fun x hx => (φ.left_inv hx).symm)).unique (hasFDerivAt_id p)
    exact fun v => DFunLike.congr_fun this v
  have hexp : ∀ u : EuclideanSpace ℝ (Fin 4), u 2 = 0 → u 3 = 0 →
      (D' u).2 = u 0 * (D' (EuclideanSpace.single 0 1)).2 +
        u 1 * (D' (EuclideanSpace.single 1 1)).2 := fun u hu2 hu3 => by
    have hu : u = u 0 • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
        u 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [hu2, hu3]
    conv_lhs => rw [hu]
    simp
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, ∀ v, D v k = 0 → D v 2 = 0 → D v 3 = 0 → v.2 = 0 → v = 0 := by
    simp only [IsCriticalPoint, hp, true_and, not_forall] at hreg
    obtain ⟨w, hw, hw2⟩ := hreg
    obtain ⟨e2, e3⟩ := T.tangentSpan_coord_eq_zero hp hpφ hφ hmem hw
    rw [← hinv w, hexp (D w) e2 e3] at hw2
    have hkey : ∀ {v : SpaceTime}, D v = 0 → v = 0 := fun {v} h => by
      rw [← hinv v, h, map_zero]
    by_cases hj : (D' (EuclideanSpace.single 0 1)).2 = 0
    · refine ⟨0, fun v k0 k2 k3 kt => hkey ?_⟩
      rw [← hinv v, hexp (D v) k2 k3, k0, zero_mul, zero_add] at kt
      have hne : (D' (EuclideanSpace.single 1 1)).2 ≠ 0 := fun h => hw2 (by simp [hj, h])
      have k1 := (mul_eq_zero.1 kt).resolve_right hne
      ext i; fin_cases i <;> simp [k0, k1, k2, k3]
    · refine ⟨1, fun v k1 k2 k3 kt => hkey ?_⟩
      rw [← hinv v, hexp (D v) k2 k3, k1, zero_mul, add_zero] at kt
      have k0 := (mul_eq_zero.1 kt).resolve_right hj
      ext i; fin_cases i <;> simp [k0, k1, k2, k3]
  -- the coordinates
  let K : SpaceTime → (ℝ × ℝ) × (ℝ × ℝ) := fun y => ((φ y k - φ p k, y.2), (φ y 2, φ y 3))
  have hK : ContDiffOn ℝ ∞ K φ.source :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hφ).sub
      contDiffOn_const).prodMk contDiff_snd.contDiffOn).prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp_contDiffOn hφ).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp_contDiffOn hφ))
  have hKd : HasFDerivAt K (((((EuclideanSpace.proj (𝕜 := ℝ) k).comp D)).prod
      (ContinuousLinearMap.snd ℝ _ ℝ)).prod (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp
      D).prod ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp D))) p :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hD).sub_const (φ p k)).prodMk
      hasFDerivAt_snd).prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp p hD).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp p hD))
  have hinj : Injective (fderiv ℝ K p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hKd.fderiv] at hv
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp, comp_apply,
      Prod.mk_eq_zero] at hv
    exact hk v hv.1.1 hv.2.1 hv.2.2 hv.1.2
  obtain ⟨ψ, hpψ, hψsub, hψK, hψs, hψs'⟩ := exists_smoothChart φ.open_source hK hpφ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ K p).toLinearMap) (by simp)).1 hinj⟩
  have hψp : ψ p = ((0, p.2), (0, 0)) := by simp [hψK hpψ, K, h2, h3]
  let emb : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun z => ((z.2, z.1), (0, 0))
  have hemb : emb (p.2, 0) = ψ p := hψp.symm
  have htgt : ψ.target ∈ 𝓝 (emb (p.2, 0)) :=
    hemb ▸ ψ.open_target.mem_nhds (ψ.map_source hpψ)
  have hembs : ContDiff ℝ ∞ emb :=
    (contDiff_snd.prodMk contDiff_fst).prodMk contDiff_const
  have hback : ψ.symm (emb (p.2, 0)) = p := by rw [hemb, ψ.left_inv hpψ]
  have hsymm : ContDiffAt ℝ ∞ (fun z => ψ.symm (emb z)) (p.2, 0) :=
    (hψs'.contDiffAt htgt).comp _ hembs.contDiffAt
  have hgood : ∀ᶠ z in 𝓝 (p.2, (0 : ℝ)), emb z ∈ ψ.target ∧
      (ψ.symm (emb z)).2 = z.1 ∧ (z.1 ∈ Icc (0 : ℝ) 1 → ψ.symm (emb z) ∈ T.carrier) := by
    filter_upwards [hembs.continuous.continuousAt.preimage_mem_nhds htgt] with z hz
    have hy := ψ.map_target hz
    have he := ψ.right_inv hz
    rw [hψK hy] at he
    simp only [K, emb, Prod.mk.injEq] at he
    exact ⟨hz, he.1.2, fun hzs => (hmem _ (hψsub hy)).2
      ⟨(hslab _ (hψsub hy)).1 (he.1.2.symm ▸ hzs), he.2.1, he.2.2⟩⟩
  refine ⟨fun z => (ψ.symm (emb z)).1, hgood.mono fun z hz =>
    (((hψs'.contDiffAt (ψ.open_target.mem_nhds hz.1)).comp z hembs.contDiffAt)).fst,
    by simp only [hback], fun h => ?_,
    hgood.mono fun z hz hzI => ?_, fun η hη => ?_,
    (hgood.eventually_nhds.and ((hsymm.of_le (m := 1) (by exact_mod_cast le_top)).eventually
      (by simp))).mono fun z hz hzI => ?_⟩
  · have hd : HasFDerivAt (fun z => ψ.symm (emb z))
        (fderiv ℝ (fun z => ψ.symm (emb z)) (p.2, 0)) (p.2, 0) :=
      (hsymm.differentiableAt (by simp)).hasFDerivAt
    set v := fderiv ℝ (fun z => ψ.symm (emb z)) (p.2, 0) (0, 1) with hv
    have hid : HasFDerivAt emb ((((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ))).prod 0) (p.2, 0) :=
      (hasFDerivAt_snd.prodMk hasFDerivAt_fst).prodMk (hasFDerivAt_const _ _)
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ p) (ψ.symm (emb (p.2, 0))) := by
      rw [hback]
      exact ((hψs.differentiableOn (by simp)).differentiableAt
        (ψ.open_source.mem_nhds hpψ)).hasFDerivAt
    have he := ((hψd.comp (p.2, (0 : ℝ)) hd).congr_of_eventuallyEq (hgood.mono fun z hz =>
      (ψ.right_inv hz.1).symm)).unique hid
    have hv2 : v.2 = 0 := by
      have h₁ := (hasFDerivAt_snd.comp _ hd).congr_of_eventuallyEq
        (hgood.mono fun z hz => hz.2.1.symm)
      simpa [hv] using DFunLike.congr_fun (h₁.unique hasFDerivAt_fst) (0, 1)
    have hv1 : v.1 = 0 := by
      have e : fderiv ℝ (fun z => (ψ.symm (emb z)).1) (p.2, 0) = _ :=
        (hasFDerivAt_fst.comp _ hd).fderiv
      rw [partialParam, e] at h
      exact h
    have := DFunLike.congr_fun he (0, 1)
    simp [← hv, (Prod.ext hv1 hv2 : v = 0), Prod.ext_iff] at this
  · have : ((ψ.symm (emb z)).1, z.1) = ψ.symm (emb z) := Prod.ext rfl hz.2.1.symm
    rw [this]
    exact hz.2.2 hzI
  · have hsmall : ∀ᶠ y in 𝓝[T.carrier] p, |(ψ y).1.1| < η := by
      have hc : ContinuousAt (fun y => |(ψ y).1.1|) p :=
        (((ψ.continuousAt hpψ).fst).fst).abs
      exact mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds (by simpa [hψp] using hη)))
    filter_upwards [hsmall, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ψ.open_source.mem_nhds hpψ)] with y hy hyS hyψ
    refine ⟨(ψ y).1.1, hy, ?_⟩
    obtain ⟨-, e2, e3⟩ := (hmem y (hψsub hyψ)).1 hyS
    have : emb (y.2, (ψ y).1.1) = ψ y := by
      simp only [emb, hψK hyψ, K, e2, e3]
    simp only [this, ψ.left_inv hyψ]
  · obtain ⟨hz, hzs⟩ := hz
    obtain ⟨hzt, hz2, hzS⟩ := hz.self_of_nhds
    replace hzS := hzS hzI
    have hy := ψ.map_target hzt
    have hd : HasFDerivAt (fun z => ψ.symm (emb z))
        (fderiv ℝ (fun z => ψ.symm (emb z)) z) z :=
      (hzs.differentiableAt (by simp)).hasFDerivAt
    set A := fderiv ℝ (fun z => ψ.symm (emb z)) z
    set y := ψ.symm (emb z)
    have hyz : (y.1, z.1) = y := Prod.ext rfl hz2.symm
    rw [show ((fun z => (ψ.symm (emb z)).1) z, z.1) = y from hyz]
    -- the differential of the coordinates inverts that of the curve
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
      ((hψs.differentiableOn (by simp)).differentiableAt
        (ψ.open_source.mem_nhds hy)).hasFDerivAt
    have hid : HasFDerivAt emb ((((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ))).prod 0) z :=
      (hasFDerivAt_snd.prodMk hasFDerivAt_fst).prodMk (hasFDerivAt_const _ _)
    have he := ((hψd.comp z hd).congr_of_eventuallyEq (hz.mono fun u hu =>
      (ψ.right_inv hu.1).symm)).unique hid
    have hinjψ : ∀ v, fderiv ℝ ψ y v = 0 → v = 0 := fun v hv => by
      have hsd : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm (ψ y)) (ψ y) :=
        ((hψs'.differentiableOn (by simp)).differentiableAt
          (ψ.open_target.mem_nhds (ψ.map_source hy))).hasFDerivAt
      have := DFunLike.congr_fun (((hsd.comp y hψd).congr_of_eventuallyEq (eventually_of_mem
        (ψ.open_source.mem_nhds hy) fun u hu => (ψ.left_inv hu).symm)).unique
          (hasFDerivAt_id y)) v
      simpa [hv] using this.symm
    have hA2 : ∀ u, (A u).2 = u.1 := fun u => by
      have h := (((hasFDerivAt_snd (p := y)).comp z hd).congr_of_eventuallyEq
        (hz.mono fun w hw => hw.2.1.symm)).unique hasFDerivAt_fst
      simpa using DFunLike.congr_fun h u
    have hmemA : A (1, 0) ∈ tangentSpan T.carrier y := by
      have hl : HasDerivAt (fun u : ℝ => z + u • ((1, 0) : ℝ × ℝ)) (1, 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1, 0) : ℝ × ℝ)).const_add z
      have hlim : Tendsto (fun u : ℝ => z + u • ((1, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 z) := by
        simpa using hl.continuousAt.tendsto
      obtain ⟨d, hd0, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
        (hlim.eventually (hz.mono fun w hw => hw.2.2))
      -- at an end of the slab the curve runs to one side only
      set I : Set ℝ := Icc (-z.1) (1 - z.1) ∩ Metric.closedBall 0 d
      have h0I : (0 : ℝ) ∈ I :=
        ⟨⟨by linarith [hzI.1], by linarith [hzI.2]⟩, Metric.mem_closedBall_self hd0.le⟩
      have h := mem_tangentSpan_of_hasDerivWithinAt
        (γ := fun u : ℝ => ψ.symm (emb (z + u • ((1, 0) : ℝ × ℝ)))) (A := I) (a := 0)
        (S := T.carrier) ((hd.comp_hasDerivAt_of_eq 0 hl (by simp)).hasDerivWithinAt) ?_
        fun u hu => hball hu.2 (by
          show (z + u • ((1, 0) : ℝ × ℝ)).1 ∈ Icc (0 : ℝ) 1
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
          exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩)
      · simpa [tangentSpan, y, Prod.mk_zero_zero] using h
      · have hsplit : I = Icc (max (-z.1) (-d)) (min (1 - z.1) d) := by
          simp [I, Real.closedBall_eq_Icc, Icc_inter_Icc]
        rw [hsplit] at h0I ⊢
        refine (uniqueDiffOn_Icc (lt_of_le_of_ne (h0I.1.trans h0I.2) fun e => ?_) 0 h0I).accPt
        rcases max_choice (-z.1) (-d) with a | a <;> rcases min_choice (1 - z.1) d with b | b <;>
          rw [a, b] at e <;> linarith [hzI.1, hzI.2]
    refine ⟨fun hc => by simpa [hA2] using hc.2 _ hmemA, fun v hv hv2 => ?_⟩
    obtain ⟨e2, e3⟩ := T.tangentSpan_coord_eq_zero hzS (hψsub hy) hφ hmem hv
    have hKy : HasFDerivAt ψ (((((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ φ y))).prod
        (ContinuousLinearMap.snd ℝ _ ℝ)).prod (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp
        (fderiv ℝ φ y)).prod ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp (fderiv ℝ φ y))))
        y := by
      have hφy : HasFDerivAt φ (fderiv ℝ φ y) y := ((hφ.differentiableOn (by simp)).differentiableAt
        (φ.open_source.mem_nhds (hψsub hy))).hasFDerivAt
      exact (((((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp y hφy).sub_const (φ p k)).prodMk
        hasFDerivAt_snd).prodMk
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp y hφy).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp y hφy))).congr_of_eventuallyEq
        (eventually_of_mem (ψ.open_source.mem_nhds hy) fun u hu => hψK hu)
    set c := fderiv ℝ φ y v k
    refine ⟨c, ?_⟩
    have hv' : v = A (0, c) := by
      refine sub_eq_zero.1 (hinjψ _ ?_)
      rw [map_sub, show fderiv ℝ ψ y (A (0, c)) = _ from DFunLike.congr_fun he (0, c),
        hψd.unique hKy]
      simp [c, e2, e3, hv2]
    rw [hv', show ((0 : ℝ), c) = c • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, Prod.smul_fst,
      partialParam]
    have hf : fderiv ℝ (fun z => (ψ.symm (emb z)).1) z = _ :=
      ((hasFDerivAt_fst (p := y)).comp z hd).fderiv
    rw [hf]
    rfl

end Canon.LinkCobordism
