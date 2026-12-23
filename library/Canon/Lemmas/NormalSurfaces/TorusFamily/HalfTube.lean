/-
Half tubes at the boundary of a Seifert fibred space.
-/
import Canon.Lemmas.Manifold3.SeifertVolume.Tubes
import Canon.Lemmas.Topology.TrivialPullback
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Half tubes at boundary fibres

A fibre in the boundary of a Seifert fibred space is regular: it has an open neighbourhood which
is a union of fibres and is the closed upper half plane times the circle, fibred by the circles.

Route: in a fibred solid torus of type `(p, q)` around the fibre the projection onto the disc of
orbits is read along `ζ ↦ exp (i q ζ) v₀` on a small half disc about `0`, whose lift
`ζ ↦ (exp (i ζ) a₁, a₂)` meets each orbit there once.

## Main results

* `NormalSurfaces.TorusFamily.exists_halfTube`: the half tube.
-/

noncomputable section

open Set Topology Metric Manifold3
open scoped Real

namespace NormalSurfaces.TorusFamily

/-- Scaling the plane onto a disc keeps the sign of the imaginary part. -/
theorem univBall_im_nonneg_iff {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    (0 ≤ (OpenPartialHomeomorph.univBall (0 : ℂ) δ z).im ↔ 0 ≤ z.im) ∧
      ((OpenPartialHomeomorph.univBall (0 : ℂ) δ z).im = 0 ↔ z.im = 0) := by
  have h : OpenPartialHomeomorph.univBall (0 : ℂ) δ z = (δ * (√(1 + ‖z‖ ^ 2))⁻¹) • z := by
    rw [OpenPartialHomeomorph.univBall, dif_pos hδ, mul_smul]
    change OpenPartialHomeomorph.unitBallBall (0 : ℂ) δ hδ
      (OpenPartialHomeomorph.univUnitBall z) = _
    simp [OpenPartialHomeomorph.univUnitBall_apply]
  have hc : 0 < δ * (√(1 + ‖z‖ ^ 2))⁻¹ :=
    mul_pos hδ (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  rw [h, Complex.smul_im, smul_eq_mul]
  exact ⟨mul_nonneg_iff_of_pos_left hc, mul_eq_zero.trans (or_iff_right hc.ne')⟩

variable {M : Type*} [TopologicalSpace M]

private theorem norm_univBall_lt {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ‖OpenPartialHomeomorph.univBall (0 : ℂ) δ z‖ < δ := by
  have h := (OpenPartialHomeomorph.univBall (0 : ℂ) δ).map_source
    (show z ∈ _ by simp [OpenPartialHomeomorph.univBall_source])
  rwa [OpenPartialHomeomorph.univBall_target (0 : ℂ) hδ, mem_ball_zero_iff] at h

/-- Near the origin `ζ ↦ exp (i q ζ) v₀` maps the half plane onto an open part of the disc. -/
private theorem exists_isOpenEmbedding_halfDisc {q : ℕ} {v₀ : ℂ} (hv : ‖v₀‖ = 1) (hq : 0 < q)
    {δ : ℝ} (hδ : 0 < δ) (hδq : δ ≤ π / q) :
    ∃ f : {z : ℂ // 0 ≤ z.im} → closedBall (0 : ℂ) 1, (∀ z, (f z : ℂ) =
      Complex.exp (Complex.I * (q * OpenPartialHomeomorph.univBall (0 : ℂ) δ z)) * v₀) ∧
        IsOpenEmbedding f := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  let g : ℂ → ℂ := fun ζ => Complex.exp (Complex.I * (q * ζ)) * v₀
  have hgc : Continuous g := by fun_prop
  have hgn : ∀ ζ, ‖g ζ‖ = Real.exp (-(q * ζ.im)) := fun ζ => by
    simp [g, hv, Complex.norm_exp]
  set φ := OpenPartialHomeomorph.univBall (0 : ℂ) δ with hφ
  have hφo : IsOpenEmbedding φ :=
    φ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hφδ : ∀ z, ‖φ z‖ < δ := norm_univBall_lt hδ
  have hgo : IsOpenMap (g ∘ φ) :=
    ((Homeomorph.mulRight₀ v₀ (norm_ne_zero_iff.1 (by simp [hv]))).isOpenMap.comp
      (Complex.isOpenMap_exp.comp ((Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero).isOpenMap.comp
        (Homeomorph.mulLeft₀ (q : ℂ) hq').isOpenMap))).comp hφo.isOpenMap
  have hgle : ∀ z : ℂ, ‖g (φ z)‖ ≤ 1 ↔ 0 ≤ z.im := fun z => by
    rw [hgn, Real.exp_le_one_iff, neg_nonpos, mul_nonneg_iff_of_pos_left hqR,
      (univBall_im_nonneg_iff hδ z).1]
  let f : {z : ℂ // 0 ≤ z.im} → closedBall (0 : ℂ) 1 := fun z =>
    ⟨g (φ z), mem_closedBall_zero_iff.2 ((hgle z).2 z.2)⟩
  refine ⟨f, fun _ => rfl, .of_continuous_injective_isOpenMap
    ((hgc.comp (hφo.continuous.comp continuous_subtype_val)).subtype_mk _) (fun z z' h => ?_) ?_⟩
  · have h1 : Complex.exp (Complex.I * (q * φ z)) = Complex.exp (Complex.I * (q * φ z')) :=
      mul_right_cancel₀ (norm_ne_zero_iff.1 (by simp [hv])) (congrArg Subtype.val h :)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have hb : ∀ w, |(q : ℝ) * (φ w).re| < π := fun w => by
      rw [abs_mul, Nat.abs_cast, mul_comm, ← lt_div_iff₀ hqR]
      exact (Complex.abs_re_le_norm _).trans_lt ((hφδ w).trans_le hδq)
    have hk' : (q : ℝ) * (φ z).re = q * (φ z').re + k * (2 * π) := by
      simpa using congrArg Complex.im hk
    have h2 := abs_lt.1 (hb z)
    have h3 := abs_lt.1 (hb z')
    have hk0 : k = 0 := by
      have h4 : |(k : ℝ) * (2 * π)| < 1 * (2 * π) := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
        mul_lt_mul_iff_of_pos_right (by positivity)] at h4
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    exact Subtype.ext (hφo.injective
      (mul_left_cancel₀ hq' (mul_left_cancel₀ Complex.I_ne_zero hk)))
  · intro V hV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have hi : f '' (Subtype.val ⁻¹' W) = Subtype.val ⁻¹' ((g ∘ φ) '' W) := by
      ext y
      refine ⟨?_, fun ⟨z, hz, hzy⟩ => ?_⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
      · have hy := mem_closedBall_zero_iff.1 y.2
        rw [← hzy] at hy
        exact ⟨⟨z, (hgle z).1 hy⟩, hz, Subtype.ext hzy⟩
    rw [hi]
    exact (hgo W hW).preimage continuous_subtype_val

/-- An open embedding into a part of a space, with values in an open set inside the part, is an
open embedding into the space. -/
private theorem isOpenEmbedding_coe_of_range_subset {Q : Type*} [TopologicalSpace Q] {N U : Set M}
    (hU : IsOpen U) (hUN : U ⊆ N) {ψ : Q → N} (hψ : IsOpenEmbedding ψ)
    (hψU : ∀ b, (ψ b : M) ∈ U) :
    IsOpenEmbedding fun b => (ψ b : M) := by
  refine .of_continuous_injective_isOpenMap (continuous_subtype_val.comp hψ.continuous)
    (Subtype.val_injective.comp hψ.injective) fun V hV => ?_
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (hψ.isOpenMap V hV)
  have hi : (fun b => (ψ b : M)) '' V = O ∩ U := by
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨hOV.symm.le ⟨b, hb, rfl⟩, hψU b⟩
    · rintro ⟨hyO, hyU⟩
      obtain ⟨b, hb, hby⟩ := hOV.le (show (⟨y, hUN hyU⟩ : N) ∈ Subtype.val ⁻¹' O from hyO)
      exact ⟨b, hb, congrArg Subtype.val hby⟩
  rw [hi]
  exact hO.inter hU

/-- A boundary point of a Seifert fibred space lies on the middle circle of a half tube: an open
embedding of the closed half plane times the circle onto a union of fibres, whose fibres are the
circles and whose edge lies in the boundary. -/
theorem exists_halfTube (S : SeifertFibration M) {x : M} (hx : x ∈ TopManifold.boundary 3 M) :
    ∃ ψ : {z : ℂ // 0 ≤ z.im} × Circle → M, IsOpenEmbedding ψ ∧
      (∃ θ, ψ (⟨0, le_rfl⟩, θ) = x) ∧
      (∀ a b, S.fibres.r (ψ a) (ψ b) ↔ a.1 = b.1) ∧
      (∀ a y, S.fibres.r (ψ a) y → y ∈ range ψ) ∧
      ∀ a, ψ a ∈ TopManifold.boundary 3 M ↔ a.1.1.im = 0 := by
  have : T2Space M := S.isOrientableManifold.t2Space
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds_nat x
  obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  have hxU : x ∈ U := hcU (S.fibres.refl x)
  have : CompactSpace N := e.symm.compactSpace
  set x₀ : N := ⟨x, hUN hxU⟩
  have hfib : ∀ y : N, modelProj p q e y = modelProj p q e x₀ → (y : M) ∈ U := fun y hy =>
    hcU (S.fibreMk_eq_iff.1 ((modelProj_eq_iff hpq hq he).1 hy))
  have hK : IsCompact (modelProj p q e '' {y | (y : M) ∉ U}) :=
    ((hU.preimage continuous_subtype_val).isClosed_compl.isCompact).image continuous_modelProj
  set a := e x₀ with ha
  have ha1 : ‖(a.1 : ℂ)‖ = 1 := (mem_boundary_iff_norm_fst hU hUN (y := x₀) hxU).1 hx
  set v₀ := modelProj p q e x₀ with hv₀
  have hv : ‖v₀‖ = 1 := by rw [hv₀, norm_modelProj, ← ha, ha1, one_pow]
  let g : ℂ → ℂ := fun ζ => Complex.exp (Complex.I * (q * ζ)) * v₀
  have hgc : Continuous g := by fun_prop
  have hg0 : g 0 = v₀ := by simp [g]
  obtain ⟨δ₀, hδ₀, hδK⟩ := Metric.isOpen_iff.1 (hK.isClosed.isOpen_compl.preimage hgc) 0 (by
    rw [mem_preimage, hg0]
    rintro ⟨y, hy, hyx⟩
    exact hy (hfib y hyx))
  set δ := min δ₀ (π / q)
  have hδ : 0 < δ :=
    lt_min hδ₀ (div_pos Real.pi_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)))
  set φ := OpenPartialHomeomorph.univBall (0 : ℂ) δ
  have hφo : IsOpenEmbedding φ :=
    φ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hφδ : ∀ z, ‖φ z‖ < δ := norm_univBall_lt hδ
  obtain ⟨f, hfg, hf⟩ := exists_isOpenEmbedding_halfDisc hv (Nat.pos_of_ne_zero hq) hδ
    (min_le_right δ₀ _)
  -- the lift to the solid torus
  let η : {z : ℂ // 0 ≤ z.im} → closedBall (0 : ℂ) 1 × Circle := fun z =>
    (⟨Complex.exp (Complex.I * φ z) * a.1, by
      rw [mem_closedBall_zero_iff, norm_mul, ha1, mul_one, Complex.norm_exp]
      simpa using (univBall_im_nonneg_iff hδ z).1.2 z.2⟩, a.2)
  let ψ : {z : ℂ // 0 ≤ z.im} × Circle → N := fun b => e.symm (solidTorusAct p q b.2 (η b.1))
  have hη : Continuous η :=
    (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const
  have hψc : Continuous ψ := e.symm.continuous.comp ((continuous_solidTorusAct p q).comp
    (continuous_snd.prodMk (hη.comp continuous_fst)))
  let pr : N → closedBall (0 : ℂ) 1 := fun y => ⟨modelProj p q e y, mem_closedBall_zero_iff.2 (by
    rw [norm_modelProj]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 (e y).1.2))⟩
  have hrel : ∀ (z : {z : ℂ // 0 ≤ z.im}) (θ : Circle),
      S.fibres.r (ψ (z, 1) : M) (ψ (z, θ) : M) :=
    fun z θ => (he _ _).2 ⟨θ, by simp [ψ, solidTorusAct_one]⟩
  have hpr : ∀ b, pr (ψ b) = f b.1 := fun b => Subtype.ext <| by
    have h1 : modelProj p q e (ψ (b.1, 1)) = g (φ b.1) := by
      simp [ψ, solidTorusAct_one, modelProj, tubeProj, η, g, hv₀, ← ha, mul_pow,
        ← Complex.exp_nat_mul]
      ring_nf
    rw [hfg]
    exact (((modelProj_eq_iff hpq hq he).2 (S.fibreMk_eq_iff.2 (hrel b.1 b.2))).symm.trans
      h1 :)
  have hinj : ∀ z, Function.Injective fun θ => ψ (z, θ) := fun z θ θ' h =>
    solidTorusAct_injective (by exact hpq)
      (mul_ne_zero (Complex.exp_ne_zero _) (norm_ne_zero_iff.1 (by simp [ha1])))
      (e.symm.injective h)
  have hsurj : ∀ z y, pr y = f z → ∃ θ, ψ (z, θ) = y := fun z y hy => by
    have h1 := (modelProj_eq_iff hpq hq he).1
      (congrArg Subtype.val (hy.trans (hpr (z, 1)).symm) :)
    obtain ⟨θ, hθ⟩ := (he _ _).1 (S.fibreMk_eq_iff.1 h1.symm)
    refine ⟨θ, e.injective ?_⟩
    rw [hθ]
    simp [ψ, solidTorusAct_one]
  have : LocallyCompactSpace {z : ℂ // 0 ≤ z.im} :=
    (isClosed_le continuous_const Complex.continuous_im).locallyCompactSpace
  obtain ⟨hψ, hrange⟩ := isOpenEmbedding_of_comp_eq (F := Circle)
    (continuous_modelProj.subtype_mk _ : Continuous pr) hf hψc hpr hinj hsurj
  have hψU : ∀ b, (ψ b : M) ∈ U := fun b => by
    by_contra hb
    refine hδK (mem_ball_zero_iff.2 ((hφδ b.1).trans_le (min_le_left _ _))) ⟨ψ b, hb, ?_⟩
    exact ((congrArg Subtype.val (hpr b)).trans (hfg _) :)
  refine ⟨fun b => ψ b, isOpenEmbedding_coe_of_range_subset hU hUN hψ hψU,
    ?_, fun b b' => ?_, fun b y hy => ?_, fun b => ?_⟩
  · obtain ⟨θ, hθ⟩ := hsurj ⟨0, le_rfl⟩ x₀ (Subtype.ext (by simp [pr, hfg, hv₀]))
    exact ⟨θ, congrArg Subtype.val hθ⟩
  · refine ⟨fun h => ?_, ?_⟩
    · refine hf.injective ?_
      rw [← hpr, ← hpr]
      exact Subtype.ext ((modelProj_eq_iff hpq hq he).2 (S.fibreMk_eq_iff.2 h))
    · intro h
      obtain ⟨⟨z, θ⟩, ⟨z', θ'⟩⟩ := b, b'
      obtain rfl : z = z' := h
      exact S.fibres.trans (S.fibres.symm (hrel z θ)) (hrel z θ')
  · have hyN : y ∈ N := hsat _ (ψ b).2 _ hy
    have h1 : pr ⟨y, hyN⟩ = f b.1 := by
      rw [← hpr b]
      exact Subtype.ext ((modelProj_eq_iff hpq hq he).2 (S.fibreMk_eq_iff.2 (S.fibres.symm hy)))
    obtain ⟨θ, hθ⟩ := hsurj b.1 _ h1
    exact ⟨(b.1, θ), congrArg Subtype.val hθ⟩
  · rw [mem_boundary_iff_norm_fst hU hUN (hψU b)]
    rw [show ‖((e (ψ b)).1 : ℂ)‖ = Real.exp (-(φ b.1.1).im) by
      simp [ψ, η, solidTorusAct_fst, ha1, Complex.norm_exp, Circle.norm_coe],
      Real.exp_eq_one_iff, neg_eq_zero]
    exact (univBall_im_nonneg_iff hδ b.1.1).2

end NormalSurfaces.TorusFamily
