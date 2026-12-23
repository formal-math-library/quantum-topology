/-
Positive push-offs of a Seifert surface of the 3-sphere, their existence and their class.
-/
import Canon.Lemmas.Knot.SeifertMatrixPushOff
import Canon.Lemmas.StandardForms.Blanchfield.PushOffNormal
import Canon.StandardForms.Blanchfield

/-!
# Positive push-offs

Every Seifert surface of a knot of the 3-sphere has a positive push-off, and in a rotated
stereographic chart every positive push-off is homotopic, in the complement of the surface, to
the push-off by a small multiple of the positive normal of the surface of `ℝ³`.

## Main results

* `StandardForms.Blanchfield.exists_isPositivePushOff`: existence.
* `StandardForms.Blanchfield.eventually_pushOff_homotopic`: comparison with the chart.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Filter Knot

noncomputable section

namespace StandardForms.Blanchfield

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)]
  {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {S : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)] in
/-- The norm of a unit vector moved along an orthogonal unit vector. -/
theorem norm_add_smul_of_orthogonal {x m : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1)
    (hxm : ⟪m, x⟫ = 0) (δ : ℝ) : ‖x + δ • m‖ = √(1 + δ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (x + δ • m)), norm_add_sq_real, inner_smul_right,
    real_inner_comm, hxm, hx, norm_smul, hm, mul_one, Real.norm_eq_abs, sq_abs]
  simp

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)] in
/-- **Slopes near zero.**  If the derivative of `P` at the points `y x` carries the vectors `m x`
to vectors with positive inner product with `n x`, then the slopes of `δ ↦ P (y x + δ m x)` do so
uniformly on a compact space of parameters, and stay bounded, for small `δ > 0`. -/
theorem exists_pos_slope_bounds {X E G : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {P : E → G} {y m : X → E} {n : X → G} {Q : E → Prop} (hy : Continuous y) (hm : Continuous m)
    (hn : Continuous n) (hm1 : ∀ x, ‖m x‖ = 1) (hd : ∀ x, ContDiffAt ℝ 1 P (y x))
    (hQ : ∀ x, ∀ᶠ z in 𝓝 (y x), Q z) (hpos : ∀ x, 0 < ⟪n x, fderiv ℝ P (y x) (m x)⟫) :
    ∃ η a b : ℝ, 0 < η ∧ 0 < a ∧ 0 < b ∧ ∀ δ ∈ Ioo 0 η, ∀ x,
      a ≤ ⟪n x, δ⁻¹ • (P (y x + δ • m x) - P (y x))⟫ ∧
        ‖δ⁻¹ • (P (y x + δ • m x) - P (y x))‖ ≤ b ∧ Q (y x + δ • m x) := by
  have hN : Continuous fun x => fderiv ℝ P (y x) (m x) :=
    Continuous.clm_apply (continuous_iff_continuousAt.2 fun x =>
      (((hd x).fderiv_right (m := 0) (by norm_num)).continuousAt).comp (f := y) hy.continuousAt) hm
  obtain ⟨a', ha', hle⟩ := isCompact_univ.exists_forall_le'
    (hn.inner (𝕜 := ℝ) hN).continuousOn fun x _ => hpos x
  obtain ⟨b', hb'⟩ := isCompact_univ.exists_bound_of_continuousOn hN.continuousOn
  set b := max b' 0 + 1 with hb
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set X), 0 < δ →
      a' / 2 ≤ ⟪n x, δ⁻¹ • (P (y x + δ • m x) - P (y x))⟫ ∧
        ‖δ⁻¹ • (P (y x + δ • m x) - P (y x))‖ ≤ b ∧ Q (y x + δ • m x) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x₀ _ => ?_
    set l : Filter (ℝ × X) := 𝓝 (0, x₀) ⊓ 𝓟 {c | 0 < c.1}
    have hD := (hd x₀).hasStrictFDerivAt (by norm_num)
    set D := fderiv ℝ P (y x₀) with hDdef
    have hz : Tendsto (fun c : ℝ × X => y c.2 + c.1 • m c.2) (𝓝 (0, x₀)) (𝓝 (y x₀)) := by
      have hc : Continuous fun c : ℝ × X => y c.2 + c.1 • m c.2 :=
        (hy.comp continuous_snd).add (continuous_fst.smul (hm.comp continuous_snd))
      simpa using hc.tendsto ((0 : ℝ), x₀)
    have hl : Tendsto (fun c : ℝ × X => (y c.2 + c.1 • m c.2, y c.2)) (𝓝 (0, x₀))
        (𝓝 (y x₀, y x₀)) := hz.prodMk_nhds ((hy.comp continuous_snd).tendsto ((0 : ℝ), x₀))
    let v : ℝ × X → G := fun c => c.1⁻¹ • (P (y c.2 + c.1 • m c.2) - P (y c.2))
    have h1 : Tendsto (fun c : ℝ × X => D (m c.2)) l (𝓝 (fderiv ℝ P (y x₀) (m x₀))) :=
      ((D.continuous.comp (hm.comp continuous_snd)).tendsto ((0 : ℝ), x₀)).mono_left inf_le_left
    have h2 : Tendsto (fun c => v c - D (m c.2)) l (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun e he => ?_
      have h3 := (hD.isLittleO.comp_tendsto hl).def (half_pos he)
      rw [eventually_inf_principal]
      filter_upwards [h3] with c hc hc0
      have hc' : 0 < c.1 := hc0
      simp only [Function.comp_apply, add_sub_cancel_left, map_smul, norm_smul, hm1, mul_one,
        Real.norm_of_nonneg hc'.le] at hc
      have h5 : v c - D (m c.2) =
          c.1⁻¹ • (P (y c.2 + c.1 • m c.2) - P (y c.2) - c.1 • D (m c.2)) := by
        simp only [v, smul_sub, smul_smul, inv_mul_cancel₀ hc'.ne', one_smul]
      rw [dist_zero_right, h5, norm_smul, norm_inv, Real.norm_of_nonneg hc'.le]
      calc c.1⁻¹ * _ ≤ c.1⁻¹ * (e / 2 * c.1) :=
            mul_le_mul_of_nonneg_left hc (inv_nonneg.2 hc'.le)
        _ = e / 2 := by field_simp
        _ < e := half_lt_self he
    have hv : Tendsto v l (𝓝 (fderiv ℝ P (y x₀) (m x₀))) := by
      simpa using h2.add h1
    have hnt : Tendsto (fun c : ℝ × X => n c.2) l (𝓝 (n x₀)) :=
      ((hn.comp continuous_snd).tendsto ((0 : ℝ), x₀)).mono_left inf_le_left
    have he1 := (hnt.inner (𝕜 := ℝ) hv).eventually_const_le (u := a' / 2)
      (by linarith [hle x₀ (mem_univ x₀)])
    have he2 := hv.norm.eventually_le_const (u := b)
      (by rw [hb]; linarith [hb' x₀ (mem_univ x₀), le_max_left b' 0])
    filter_upwards [eventually_inf_principal.1 he1, eventually_inf_principal.1 he2,
      hz.eventually (hQ x₀)] with c hc1 hc2 hc3 hc0
    exact ⟨hc1 hc0, hc2 hc0, hc3⟩
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨η, a' / 2, b, hη, half_pos ha', by positivity, fun δ hδ x => hη'
    (by rw [dist_zero_right, Real.norm_of_nonneg hδ.1.le]; exact hδ.2) x (mem_univ x) hδ.1⟩

/-- **A small transverse displacement in the chart.**  Let `μ` be a unit vector field along the
surface of the sphere that the inverse of the chart carries to vectors on the side of the unit
normal `ν` of the surface of the chart.  For small positive amounts the displacement along `μ`, seen
in the chart, lies in a fixed cone about `ν`, so every point between it and the push-off along `ν`
is off the surface. -/
theorem exists_pos_segment_notMem {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1))
    (hS : ∀ x, x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F)
    (hcpt : IsCompact S) (hint : ∀ p ∈ S \ C, IsSurfaceAt S p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt S C p) (hν : Continuous ν) (hunit : ∀ p ∈ S, ‖ν p‖ = 1)
    (hperp : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ S) → HasDerivWithinAt γ w (Set.Ici 0) 0 → ⟪ν (γ 0), w⟫ = 0)
    (μ : C(F, EuclideanSpace ℝ (Fin 4)))
    (hμ : ∀ x : F, ‖μ x‖ = 1 ∧
      ⟪μ x, ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ = 0)
    (hpos : ∀ x : S, 0 < ⟪ν x, fderiv ℝ (fun z => stereoProj (‖z‖⁻¹ • R.symm z))
      (R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4)))
      (μ ⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x), (hS x).1 x.2⟩)⟫) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ ∈ Ioo 0 η, ∀ x : S, ∃ G : EuclideanSpace ℝ (Fin 3),
      R (stereoInv G : EuclideanSpace ℝ (Fin 4)) = (√(1 + δ ^ 2))⁻¹ •
          ((R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4))) +
            δ • μ ⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x), (hS x).1 x.2⟩) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          (1 - t) • ((x : EuclideanSpace ℝ (Fin 3)) + δ • ν x) + t • G ∉ S := by
  set P : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) :=
    fun z => stereoProj (‖z‖⁻¹ • R.symm z) with hPdef
  let q : S → F := fun x => ⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x), (hS x).1 x.2⟩
  let y : S → EuclideanSpace ℝ (Fin 4) := fun x =>
    R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4))
  let z : ℝ × S → EuclideanSpace ℝ (Fin 4) := fun a => y a.2 + a.1 • μ (q a.2)
  have hspec := fun x : S => radial_chart_spec R
    (show ‖y x‖ = 1 by simp [y, norm_eq_of_mem_sphere]) (hR _ (q x).2)
  have hPy : ∀ x : S, P (y x) = x := fun x => by
    show stereoProj (‖y x‖⁻¹ • R.symm (y x)) = x
    simp [y, norm_eq_of_mem_sphere, stereoProj_stereoInv]
  have := isCompact_iff_compactSpace.1 hcpt
  have hy : Continuous y :=
    R.continuous.comp (continuous_subtype_val.comp (continuous_stereoInv.comp
      continuous_subtype_val))
  have hq : Continuous q :=
    ((Manifold.sphereDiffeomorph (n := 3) R).continuous.comp
      (continuous_stereoInv.comp continuous_subtype_val)).subtype_mk _
  obtain ⟨η₀, a, b, hη₀, ha0, hb0, hη⟩ := exists_pos_slope_bounds (P := P) (y := y)
    (m := fun x => μ (q x)) (n := fun x : S => ν x)
    (Q := fun u => R (stereoInv (P u) : EuclideanSpace ℝ (Fin 4)) = ‖u‖⁻¹ • u)
    hy (μ.continuous.comp hq) (hν.comp continuous_subtype_val) (fun x => (hμ _).1)
    (fun x => (hspec x).2.1) (fun x => (hspec x).2.2.1) hpos
  set κ := min a 1 / (b + 1) with hκ
  have hκ0 : 0 < κ := div_pos (lt_min ha0 one_pos) (by linarith)
  obtain ⟨d, hd, hcone⟩ := exists_pos_forall_add_notMem_of_cone hcpt hint hedge
    hν.continuousOn hperp hκ0
  refine ⟨min η₀ (d / (b + 1)), lt_min hη₀ (div_pos hd (by linarith)), fun δ hδ x => ?_⟩
  obtain ⟨hδ0, hδη⟩ := hδ
  obtain ⟨h1, h2, h3⟩ := hη δ ⟨hδ0, hδη.trans_le (min_le_left _ _)⟩ x
  simp only [hPy] at h1 h2
  refine ⟨P (z (δ, x)), ?_, fun t ht => ?_⟩
  · rw [h3, norm_add_smul_of_orthogonal (by simp [y, norm_eq_of_mem_sphere]) (hμ _).1]
    · exact (hμ (q x)).2
  set v := δ⁻¹ • (P (z (δ, x)) - (x : EuclideanSpace ℝ (Fin 3))) with hv
  set w := (1 - t) • ν x + t • v with hw
  have hPz : P (z (δ, x)) = x + δ • v := by
    rw [hv, smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul, add_sub_cancel]
  have hsum : (1 - t) • ((x : EuclideanSpace ℝ (Fin 3)) + δ • ν x) + t • P (z (δ, x)) =
      x + δ • w := by
    rw [hPz, hw]
    module
  rw [hsum]
  have hin : min a 1 ≤ ⟪ν x, w⟫ := by
    rw [hw, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hunit _ x.2, one_pow]
    nlinarith [ht.1, ht.2, min_le_left a 1, min_le_right a 1, mul_le_mul_of_nonneg_left
      ((min_le_left a 1).trans h1) ht.1]
  have hwn : ‖w‖ ≤ b + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hunit _ x.2, mul_one, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    have h5 : t * ‖v‖ ≤ b := (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans h2
    linarith [ht.1]
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => by
    rw [h0, inner_zero_right] at hin
    exact absurd hin (not_le.2 (lt_min ha0 one_pos))
  refine hcone x x.2 (δ • w) (smul_ne_zero hδ0.ne' (norm_pos_iff.1 hw0)) ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg hδ0.le]
    calc δ * ‖w‖ ≤ δ * (b + 1) := mul_le_mul_of_nonneg_left hwn hδ0.le
      _ < d / (b + 1) * (b + 1) :=
          mul_lt_mul_of_pos_right (hδη.trans_le (min_le_right _ _)) (by linarith)
      _ = d := by field_simp
  · rw [norm_smul, Real.norm_of_nonneg hδ0.le, inner_smul_right]
    calc κ * (δ * ‖w‖) ≤ κ * (δ * (b + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwn hδ0.le) hκ0.le
      _ = δ * min a 1 := by rw [hκ]; field_simp
      _ ≤ δ * ⟪ν x, w⟫ := mul_le_mul_of_nonneg_left hin hδ0.le

/-- **A push-off along a transverse field.**  If the displacements of the surface of the sphere
along the unit vector field `μ` are off the surface for small positive amounts, one of them is a map
into the complement. -/
theorem exists_pushOff_of_segment
    (hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1))
    (hS : ∀ x, x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F)
    (μ : C(F, EuclideanSpace ℝ (Fin 4)))
    (hμ : ∀ x : F, ‖μ x‖ = 1 ∧
      ⟪μ x, ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ = 0)
    (hseg : ∃ η : ℝ, 0 < η ∧ ∀ δ ∈ Ioo 0 η, ∀ x : S, ∃ G : EuclideanSpace ℝ (Fin 3),
      R (stereoInv G : EuclideanSpace ℝ (Fin 4)) = (√(1 + δ ^ 2))⁻¹ •
          ((R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4))) +
            δ • μ ⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x), (hS x).1 x.2⟩) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          (1 - t) • ((x : EuclideanSpace ℝ (Fin 3)) + δ • ν x) + t • G ∉ S) :
    ∃ (f : C(F, ↥Fᶜ)) (ε : ℝ), 0 < ε ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ x y : F, (√(1 + δ ^ 2))⁻¹ •
        (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) + δ • μ x) ≠
          ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ x : F, ((f x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        (√(1 + ε ^ 2))⁻¹ • (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) + ε • μ x) := by
  obtain ⟨η, hη, hseg⟩ := hseg
  let v : F → EuclideanSpace ℝ (Fin 4) := fun x => (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hoff : ∀ δ : ℝ, 0 < δ → δ ≤ η / 2 → ∀ x y : F,
      (√(1 + δ ^ 2))⁻¹ • (v x + δ • μ x) ≠ v y := by
    intro δ hδ0 hδ x y hxy
    have hx1 : ‖v x‖ = 1 := norm_eq_of_mem_sphere _
    have hspec := (radial_chart_spec R hx1 (hR _ x.2)).1
    let x' : S :=
      ⟨stereoProj (‖v x‖⁻¹ • R.symm (v x)), by
        have h1 : Manifold.sphereDiffeomorph (n := 3) R
            (stereoInv (stereoProj (‖v x‖⁻¹ • R.symm (v x)))) =
            (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
          Subtype.ext ((Manifold.coe_sphereDiffeomorph (n := 3) R _).trans hspec)
        rw [hS, h1]
        exact x.2⟩
    obtain ⟨G, hGR, hG⟩ := hseg δ ⟨hδ0, hδ.trans_lt (half_lt_self hη)⟩ x'
    have hqx : (⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv (x' : EuclideanSpace ℝ (Fin 3))),
        (hS x').1 x'.2⟩ : F) = x :=
      Subtype.ext (Subtype.ext ((Manifold.coe_sphereDiffeomorph (n := 3) R _).trans hspec))
    refine hG 1 ⟨zero_le_one, le_rfl⟩ ?_
    rw [sub_self, zero_smul, zero_add, one_smul, hS]
    have h2 : Manifold.sphereDiffeomorph (n := 3) R (stereoInv G) =
        (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
      refine Subtype.ext ?_
      rw [Manifold.coe_sphereDiffeomorph, hGR]
      refine Eq.trans ?_ hxy
      rw [show (R (stereoInv (x' : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4))) = v x
        from hspec]
      exact congrArg (fun m => (√(1 + δ ^ 2))⁻¹ • (v x + δ • μ m)) hqx
    rw [h2]
    exact y.2
  have hsph : ∀ x : F, ‖(√(1 + (η / 2) ^ 2))⁻¹ • (v x + (η / 2) • μ x)‖ = 1 := fun x => by
    rw [norm_smul, norm_add_smul_of_orthogonal (norm_eq_of_mem_sphere _) (hμ x).1 (hμ x).2,
      norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ (by positivity)]
  let f : C(F, ↥Fᶜ) := ⟨fun x => ⟨⟨(√(1 + (η / 2) ^ 2))⁻¹ • (v x + (η / 2) • μ x),
      mem_sphere_zero_iff_norm.2 (hsph x)⟩,
      fun hx => hoff _ (half_pos hη) le_rfl x ⟨_, hx⟩ rfl⟩,
    Continuous.subtype_mk (Continuous.subtype_mk
      (((continuous_subtype_val.comp continuous_subtype_val).add
        (μ.continuous.const_smul (η / 2))).const_smul (√(1 + (η / 2) ^ 2))⁻¹) _) _⟩
  exact ⟨f, η / 2, half_pos hη, hoff, fun x => rfl⟩

/-- **Every push-off is the small push-off of the chart.**  If the segments between the
displacements along `μ` and the push-offs along the normal `ν` of the surface of the chart are off
the surface for small positive amounts, the map `x ↦ x + ε ν x`, carried to the sphere, is for small
`ε > 0` homotopic in the complement of the surface to any displacement `f` along `μ` that can be
shrunk. -/
theorem eventually_homotopic_of_segment
    (hS : ∀ x, x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F)
    (hν : Continuous ν) (μ : C(F, EuclideanSpace ℝ (Fin 4)))
    (hμ : ∀ x : F, ‖μ x‖ = 1 ∧
      ⟪μ x, ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ = 0)
    (hseg : ∃ η : ℝ, 0 < η ∧ ∀ δ ∈ Ioo 0 η, ∀ x : S, ∃ G : EuclideanSpace ℝ (Fin 3),
      R (stereoInv G : EuclideanSpace ℝ (Fin 4)) = (√(1 + δ ^ 2))⁻¹ •
          ((R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4))) +
            δ • μ ⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x), (hS x).1 x.2⟩) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          (1 - t) • ((x : EuclideanSpace ℝ (Fin 3)) + δ • ν x) + t • G ∉ S)
    {f : C(F, ↥Fᶜ)} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hoff : ∀ δ : ℝ, 0 < δ → δ ≤ ε₀ → ∀ x y : F, (√(1 + δ ^ 2))⁻¹ •
      (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) + δ • μ x) ≠
        ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
    (hfε : ∀ x : F, ((f x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      (√(1 + ε₀ ^ 2))⁻¹ •
        (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) + ε₀ • μ x))
    (j : C(S, F))
    (hj : ∀ x : S, (j x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Manifold.sphereDiffeomorph (n := 3) R (stereoInv x)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ g : C(S, ↥Fᶜ),
      (∀ x : S, (g x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        Manifold.sphereDiffeomorph (n := 3) R
          (stereoInv ((x : EuclideanSpace ℝ (Fin 3)) + ε • ν x))) ∧
      ContinuousMap.Homotopic g (f.comp j) := by
  obtain ⟨η, hη, hseg⟩ := hseg
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη hε₀)] with δ hδ
  have hδη : δ ∈ Ioo 0 η := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  choose G hGR hG using hseg δ hδη
  have hjq : ∀ x : S, j x =
      ⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x), (hS x).1 x.2⟩ := fun x =>
    Subtype.ext (hj x)
  have hjv : ∀ x : S, ((j x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 4)) := fun x => by
    rw [hj, Manifold.coe_sphereDiffeomorph]
  have hνc : Continuous fun x : S => ν x := hν.comp continuous_subtype_val
  have hμj : Continuous fun x : S => μ (j x) := μ.continuous.comp j.continuous
  -- the end of the segment is continuous
  have hGc : Continuous G := by
    have hG' : G = fun x => stereoProj (R.symm ((√(1 + δ ^ 2))⁻¹ •
        (((j x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) +
          δ • μ (j x)))) := funext fun x => by
      rw [hjv, hjq, ← hGR x, LinearIsometryEquiv.symm_apply_apply, stereoProj_stereoInv]
    rw [hG']
    refine contDiffOn_stereoProj.continuousOn.comp_continuous
      (R.symm.continuous.comp ((((continuous_subtype_val.comp continuous_subtype_val).comp
        j.continuous).add (hμj.const_smul δ)).const_smul (√(1 + δ ^ 2))⁻¹)) fun x => ?_
    rw [hjv, hjq, ← hGR x, LinearIsometryEquiv.symm_apply_apply]
    exact stereoInv_apply_three_ne_one _
  -- the segment in the chart
  have hmem : ∀ (x : S) (t : unitInterval),
      Manifold.sphereDiffeomorph (n := 3) R (stereoInv ((1 - (t : ℝ)) •
        ((x : EuclideanSpace ℝ (Fin 3)) + δ • ν x) + (t : ℝ) • G x)) ∈ Fᶜ :=
    fun x t hx => hG x t t.2 ((hS _).2 hx)
  let M : C(unitInterval × S, ↥Fᶜ) := ⟨fun c => ⟨_, hmem c.2 c.1⟩,
    (((Manifold.sphereDiffeomorph (n := 3) R).continuous.comp (continuous_stereoInv.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (((continuous_subtype_val.comp continuous_snd)).add
          ((hνc.comp continuous_snd).const_smul δ))).add
        ((continuous_subtype_val.comp continuous_fst).smul (hGc.comp continuous_snd)))))).subtype_mk
      _⟩
  -- the shrinking of the push-off
  let r : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * δ + (t : ℝ) * ε₀
  have hr : Continuous r := by fun_prop
  have hr0 : ∀ t, 0 < r t ∧ r t ≤ ε₀ := fun t => by
    have h1 := t.2.1
    have h2 := t.2.2
    have h3 := hδ.2.trans_le (min_le_right _ _)
    exact ⟨by nlinarith [hδ.1], by nlinarith⟩
  have hsph : ∀ (x : S) (t : unitInterval), ‖(√(1 + r t ^ 2))⁻¹ •
      (((j x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) +
        r t • μ (j x))‖ = 1 := fun x t => by
    rw [norm_smul, norm_add_smul_of_orthogonal (norm_eq_of_mem_sphere _) (hμ _).1 (hμ _).2,
      norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ (by positivity)]
  let T : C(unitInterval × S, ↥Fᶜ) := ⟨fun c => ⟨⟨_, mem_sphere_zero_iff_norm.2 (hsph c.2 c.1)⟩,
      fun hc => hoff (r c.1) (hr0 c.1).1 (hr0 c.1).2 (j c.2) ⟨_, hc⟩ rfl⟩,
    (((((continuous_const.add ((hr.comp continuous_fst).pow 2)).sqrt).inv₀ fun c => by
        show √(1 + r c.1 ^ 2) ≠ 0
        positivity).smul
      ((((continuous_subtype_val.comp continuous_subtype_val).comp
        (j.continuous.comp continuous_snd))).add
        ((hr.comp continuous_fst).smul (hμj.comp continuous_snd)))).subtype_mk _).subtype_mk _⟩
  refine ⟨M.comp ((ContinuousMap.const S (0 : unitInterval)).prodMk (.id S)), fun x => ?_,
    ContinuousMap.Homotopic.trans
      (g := M.comp ((ContinuousMap.const S (1 : unitInterval)).prodMk (.id S)))
      ⟨⟨M, fun x => rfl, fun x => rfl⟩⟩
      ⟨⟨T, fun x => ?_, fun x => ?_⟩⟩⟩
  · simp [M]
  · refine Subtype.ext (Subtype.ext ?_)
    show (√(1 + r 0 ^ 2))⁻¹ • (((j x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) + r 0 • μ (j x)) =
      ((Manifold.sphereDiffeomorph (n := 3) R (stereoInv ((1 - ((1 : unitInterval) : ℝ)) •
        ((x : EuclideanSpace ℝ (Fin 3)) + δ • ν x) + ((1 : unitInterval) : ℝ) • G x)) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
    simp [r, hGR, hjq]
  · refine Subtype.ext (Subtype.ext ?_)
    simp [T, r, hfε]

/-- The segments of the positive field of a Seifert surface of a knot. -/
private theorem exists_pos_segment_of_knot
    (hdet : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1))
    (hk : ∀ s, Manifold.sphereDiffeomorph (n := 3) R (stereoInv (k 0 s)) = K 0 s)
    (hS : ∀ x, x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F)
    (h : IsSeifertMatrix.IsOrientedSurface k S ν) (μ : C(F, EuclideanSpace ℝ (Fin 4)))
    (hμ : ∀ x : F, ‖μ x‖ = 1 ∧
      ⟪μ x, ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ = 0)
    (ho : ∀ (x : F) (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 4)),
      γ 0 = ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) →
      (∀ s, 0 ≤ s → ∃ y : F,
        γ s = ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) →
      HasDerivWithinAt γ w (Set.Ici 0) 0 →
        ⟪μ x, w⟫ = 0 ∧
          ∀ s, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = K 0 s →
            0 ≤ (Matrix.of ![(γ 0).ofLp, w.ofLp, (μ x).ofLp,
              (deriv (fun u => (K 0 u : EuclideanSpace ℝ (Fin 4))) s).ofLp]).det) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ ∈ Ioo 0 η, ∀ x : S, ∃ G : EuclideanSpace ℝ (Fin 3),
      R (stereoInv G : EuclideanSpace ℝ (Fin 4)) = (√(1 + δ ^ 2))⁻¹ •
          ((R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4))) +
            δ • μ ⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x), (hS x).1 x.2⟩) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          (1 - t) • ((x : EuclideanSpace ℝ (Fin 3)) + δ • ν x) + t • G ∉ S :=
  exists_pos_segment_notMem R hR hS
    (isCompact_iff_compactSpace.2 (have ⟨_, hType⟩ := h.1; hType.compactSpace)) h.2.1 h.2.2.1
    h.2.2.2.1.continuous h.2.2.2.2.1 (fun γ w hγ hw => (h.2.2.2.2.2 γ w hγ hw).1) μ hμ
    fun x => inner_normal_chart_pos R hdet hR hk hS h μ hμ ho x _ fun _ => rfl

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)] in
/-- **Every Seifert surface has a positive push-off.** -/
theorem exists_isPositivePushOff (hF : IsSeifertSurface K F) :
    ∃ f : C(F, ↥Fᶜ), IsPositivePushOff K F f := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨q₀, hq₀⟩ : ∃ q, q ∉ F := by
    by_contra hall
    push Not at hall
    exact hF.ne_univ (eq_univ_of_forall hall)
  obtain ⟨R, hdet, hRq⟩ := exists_rotation_pole q₀
  have hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1) :=
    fun x hx h => hq₀ (by rwa [Subtype.ext (h.trans hRq)] at hx)
  obtain ⟨k, ν, hk, h, -⟩ := exists_orientedSurface_preimage hF hg R hR
  obtain ⟨μ, hμ, ho⟩ := exists_positive_field
    (S := (fun z => Manifold.sphereDiffeomorph (n := 3) R (stereoInv z)) ⁻¹' F)
    R hdet hR hk (fun _ => Iff.rfl) h
  obtain ⟨f, ε, hε, hoff, hfε⟩ := exists_pushOff_of_segment
    (S := (fun z => Manifold.sphereDiffeomorph (n := 3) R (stereoInv z)) ⁻¹' F) R hR
    (fun _ => Iff.rfl) μ hμ (exists_pos_segment_of_knot R hdet hR hk (fun _ => Iff.rfl) h μ hμ ho)
  exact ⟨f, hF, μ, ε, hε, hμ, ho, hoff, hfε⟩

/-- **Every positive push-off is the small push-off of the chart.**  For small `ε > 0` the map
`x ↦ x + ε ν x` of the surface of the chart, carried to the sphere, is homotopic in the complement
of the surface to any positive push-off. -/
theorem eventually_pushOff_homotopic
    (hdet : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1))
    (hk : ∀ s, Manifold.sphereDiffeomorph (n := 3) R (stereoInv (k 0 s)) = K 0 s)
    (hS : ∀ x, x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F)
    (h : IsSeifertMatrix.IsOrientedSurface k S ν) {f : C(F, ↥Fᶜ)} (hf : IsPositivePushOff K F f)
    (j : C(S, F))
    (hj : ∀ x : S, (j x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Manifold.sphereDiffeomorph (n := 3) R (stereoInv x)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ g : C(S, ↥Fᶜ),
      (∀ x : S, (g x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        Manifold.sphereDiffeomorph (n := 3) R
          (stereoInv ((x : EuclideanSpace ℝ (Fin 3)) + ε • ν x))) ∧
      ContinuousMap.Homotopic g (f.comp j) := by
  obtain ⟨-, μ, ε₀, hε₀, hμ, ho, hoff, hfε⟩ := hf
  exact eventually_homotopic_of_segment R hS h.2.2.2.1.continuous μ hμ
    (exists_pos_segment_of_knot R hdet hR hk hS h μ hμ ho) hε₀ hoff hfε j hj

end StandardForms.Blanchfield
