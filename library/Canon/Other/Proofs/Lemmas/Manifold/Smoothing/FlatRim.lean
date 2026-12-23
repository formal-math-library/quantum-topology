import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphGerm
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AnnulusMotion
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LoopImage
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.WallDisc
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.WallTwist
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A spanning disc with flat rim

The rim of the spanning disc of a vertical cylinder is a circle in the wall winding once around
it; a diffeomorphism of space that keeps the vertical cylinders makes it the middle circle and the
disc horizontal next to it.

## Main results

* `Canon.Smoothing.exists_flatDisc`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate Real

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The wall over the punctured plane: the inverse of `x ↦ exp t • z`. -/
private def wallPoint (w : ℂ) : ℂ × ℝ :=
  (‖w‖⁻¹ • w, Real.log ‖w‖)

private lemma norm_wallPoint {w : ℂ} (hw : w ≠ 0) : ‖(wallPoint w).1‖ = 1 := by
  rw [wallPoint, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

private lemma norm_exp_smul {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) : ‖Real.exp t • z‖ = Real.exp t := by
  rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma wallPoint_exp_smul {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) :
    wallPoint (Real.exp t • z) = (z, t) := by
  rw [wallPoint, norm_exp_smul hz, inv_smul_smul₀ (Real.exp_pos _).ne', Real.log_exp]

private lemma contDiffAt_wallPoint {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ wallPoint w := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) w := contDiffAt_id.norm ℝ hw
  exact ((hn.inv (norm_ne_zero_iff.2 hw)).smul contDiffAt_id).prodMk
    (hn.log (norm_ne_zero_iff.2 hw))

private lemma mem_annulus_iff {w : ℂ} (hw : w ≠ 0) :
    ‖w‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1) ↔ |(wallPoint w).2| < 1 := by
  rw [wallPoint, abs_lt, Real.lt_log_iff_exp_lt (norm_pos_iff.2 hw),
    Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw), mem_Ioo]

/-- The differential of a diffeomorphism is injective. -/
private lemma injective_fderiv_diffeomorph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : E ≃ₘ[ℝ] F) (x : E) :
    Injective (fderiv ℝ ψ x) := by
  have h := ((ψ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  rw [← mfderiv_eq_fderiv]
  exact h

/-- A tangent vector of the wall at which the differential does not vanish gives one of the plane,
through the coordinate `wallPoint`. -/
private lemma fderiv_comp_wallPoint_ne_zero {g : ℂ × ℝ → ℝ} {w : ℂ} (hw : w ≠ 0)
    (hg : DifferentiableAt ℝ g (wallPoint w)) {a b : ℝ}
    (hab : fderiv ℝ g (wallPoint w) (a • (Complex.I * (wallPoint w).1), b) ≠ 0) :
    fderiv ℝ (g ∘ wallPoint) w ≠ 0 := by
  intro h0
  set z := (wallPoint w).1 with hz
  set t := (wallPoint w).2 with ht
  have hz1 : ‖z‖ = 1 := norm_wallPoint hw
  let γ : ℝ → ℂ × ℝ := fun s => (Complex.exp ((s * a : ℝ) * Complex.I) * z, t + s * b)
  have hγ : HasDerivAt γ (a • (Complex.I * z), b) 0 := by
    refine HasDerivAt.prodMk ?_ ?_
    · have h1 : HasDerivAt (fun s : ℝ => ((s * a : ℝ) : ℂ) * Complex.I) ((a : ℂ) * Complex.I)
          0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).ofReal_comp).mul_const Complex.I
      refine (h1.cexp.mul_const z).congr_deriv ?_
      rw [Complex.real_smul]
      simp
      ring
    · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add t
  let c : ℝ → ℂ := fun s => Real.exp (γ s).2 • (γ s).1
  have hγ1 : ∀ s, ‖(γ s).1‖ = 1 := fun s => by
    simp only [γ, norm_mul, Complex.norm_exp_ofReal_mul_I, hz1, one_mul]
  have hc0 : c 0 = w := by
    simp only [c, γ, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, add_zero]
    show Real.exp (Real.log ‖w‖) • (‖w‖⁻¹ • w) = w
    rw [Real.exp_log (norm_pos_iff.2 hw), smul_inv_smul₀ (norm_ne_zero_iff.2 hw)]
  have hcd : DifferentiableAt ℝ c 0 :=
    (hγ.differentiableAt.snd.exp).smul hγ.differentiableAt.fst
  have hcomp : (g ∘ wallPoint) ∘ c = g ∘ γ := funext fun s => congrArg g (by
    show wallPoint (Real.exp (γ s).2 • (γ s).1) = γ s
    rw [wallPoint_exp_smul (hγ1 s)])
  have hgw : DifferentiableAt ℝ (g ∘ wallPoint) w :=
    hg.comp w ((contDiffAt_wallPoint hw).differentiableAt (by simp))
  have hd1 : HasDerivAt (g ∘ γ) (0 : ℝ) 0 := by
    have := hgw.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcd.hasDerivAt hc0.symm
    rw [h0, hcomp] at this
    exact this
  have hγ0 : γ 0 = wallPoint w := by simp [γ, z, t]
  exact hab ((hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm).unique hd1)

/-- A loop of the punctured plane whose circle of values is the image of a non-null map of a
circle bounds no disc that misses the origin. -/
private lemma not_exists_disc_of_not_nullhomotopic {ψ : ℂ ≃ₘ[ℝ] ℂ}
    {δ : C(sphere (0 : ℂ) 1, {w : ℂ // w ≠ 0})} (hδ : ¬ δ.Nullhomotopic)
    (hrange : ∀ z, (δ z : ℂ) ∈ ψ '' sphere 0 1) :
    ¬ ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, F z ≠ 0) ∧
      ∀ t, F (circleMap 0 1 (2 * π * t)) = ψ (circleMap 0 1 (2 * π * t)) := by
  rintro ⟨F, hF, hF0, hFc⟩
  have hk : ∀ z, ψ.symm (δ z) ∈ sphere (0 : ℂ) 1 := fun z => by
    obtain ⟨u, hu, he⟩ := hrange z
    rwa [← he, ψ.symm_apply_apply]
  have hkc : Continuous fun z => ψ.symm (δ z : ℂ) :=
    ψ.symm.continuous.comp (continuous_subtype_val.comp δ.continuous)
  have hm : ∀ q : unitInterval × sphere (0 : ℂ) 1,
      (1 - (q.1 : ℝ)) • ψ.symm (δ q.2) ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 (hk q.2), mul_one,
      Real.norm_of_nonneg (by linarith [q.1.2.2])]
    linarith [q.1.2.1]
  refine hδ ⟨⟨F 0, hF0 0 (mem_closedBall_self zero_le_one)⟩, ⟨{
    toFun := fun q => ⟨F ((1 - (q.1 : ℝ)) • ψ.symm (δ q.2)), hF0 _ (hm q)⟩
    continuous_toFun := (hF.comp_continuous
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hkc.comp continuous_snd)) hm).subtype_mk _
    map_zero_left := fun z => Subtype.ext ?_
    map_one_left := fun z => Subtype.ext ?_ }⟩⟩
  · simp only [Icc.coe_zero, sub_zero, one_smul]
    obtain ⟨θ, hθ⟩ : ψ.symm (δ z : ℂ) ∈ range (circleMap (0 : ℂ) 1) := by
      rw [range_circleMap, abs_one]
      exact hk z
    have hθ' : circleMap (0 : ℂ) 1 (2 * π * (θ / (2 * π))) = ψ.symm (δ z) := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact hθ
    rw [← hθ', hFc, hθ', ψ.apply_symm_apply]
  · simp

/-- An open embedding of `ℂ × ℝ` in space, regular outside the cylinder of radius one half, has
after a diffeomorphism which keeps the vertical cylinders a smooth disc inside the wall of radius
one that is horizontal near its rim. -/
theorem exists_flatDisc {h : ℂ × ℝ → E3} (hh : IsOpenEmbedding h)
    (hreg : ∀ x : ℂ × ℝ, 1 / 2 ≤ ‖x.1‖ → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ h x) :
    ∃ (Θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (O : Set E3) (G : E3 → ℝ)
      (φ : closedBall (0 : ℂ) 1 → E3) (δ : ℝ), 0 < δ ∧
      (∀ x, ‖(Θ x).1‖ = ‖x.1‖) ∧ (∀ x : ℂ × ℝ, 6 / 5 ≤ ‖x.1‖ → Θ x = x) ∧
      (∀ z : ℂ, |(Θ (z, 0)).2| < 1) ∧
      IsOpen O ∧ ContDiffOn ℝ ∞ G O ∧ Continuous φ ∧ Injective φ ∧
      range φ = {y | y ∈ O ∧ G y = 0 ∧ y ∈ h '' {x | ‖x.1‖ ≤ 1 ∧ |x.2| < 1}} ∧
      (∀ p, φ p ∈ h '' {x : ℂ × ℝ | ‖x.1‖ < 1} ↔ ‖(p : ℂ)‖ < 1) ∧
      (∀ y ∈ range φ, fderiv ℝ G y ≠ 0) ∧
      ∀ z : ℂ, |‖z‖ - 1| < δ →
        h (Θ (z, 0)) ∈ O ∧ G (h (Θ (z, 0))) = 0 ∧ 0 < fderiv ℝ (G ∘ h ∘ Θ) (z, 0) (0, 1) := by
  obtain ⟨O, G, φ, hO, hG, hφc, hφi, hφr, hφin, hdG, htan, δ, hδ, hδrim⟩ := exists_wallDisc hh hreg
  -- the rim in the punctured plane
  set N : Set ℂ := {w | ‖w‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1) ∧ h (wallPoint w) ∈ O}
  have hN0 : ∀ w : ℂ, ‖w‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1) → w ≠ 0 := fun w hw h0 => by
    linarith [hw.1, Real.exp_pos (-1), (by rw [h0, norm_zero] : ‖w‖ = 0)]
  have hAo : IsOpen {w : ℂ | ‖w‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1)} :=
    isOpen_Ioo.preimage continuous_norm
  have hN : IsOpen N := by
    refine ContinuousOn.isOpen_inter_preimage (f := fun w => h (wallPoint w)) ?_ hAo hO
    exact fun w hw => (hh.continuous.continuousAt.comp
      (contDiffAt_wallPoint (hN0 w hw)).continuousAt).continuousWithinAt
  set Z := range fun z => (δ z : ℂ)
  have hZc : IsCompact Z := isCompact_range (continuous_subtype_val.comp δ.continuous)
  have hZconn : IsConnected Z := by
    have : ConnectedSpace (sphere (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one)
    exact isConnected_range (continuous_subtype_val.comp δ.continuous)
  have hrimpt : ∀ p : closedBall (0 : ℂ) 1, ‖(p : ℂ)‖ = 1 → ∀ x, h x = φ p →
      ‖x.1‖ = 1 ∧ |x.2| < 1 := fun p hp x hx => by
    obtain ⟨-, -, x', hx', hx''⟩ := hφr.subset ⟨p, rfl⟩
    obtain rfl := hh.injective (hx''.trans hx.symm)
    refine ⟨le_antisymm hx'.1 (not_lt.1 fun hlt => ?_), hx'.2⟩
    exact ((hφin p).1 ⟨x', hlt, hx''⟩).ne hp
  have hδ' : ∀ z : sphere (0 : ℂ) 1, ∃ x, h x = φ ⟨z, sphere_subset_closedBall z.2⟩ ∧
      ‖x.1‖ = 1 ∧ |x.2| < 1 ∧
      wallPoint (δ z) = x ∧ ‖(δ z : ℂ)‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1) := fun z => by
    obtain ⟨x, hx, hδx⟩ := hδrim z
    obtain ⟨h1, h2⟩ := hrimpt _ (mem_sphere_zero_iff_norm.1 z.2) x hx
    have hw : wallPoint (δ z) = x := by rw [hδx, wallPoint_exp_smul h1]
    exact ⟨x, hx, h1, h2, hw, (mem_annulus_iff (δ z).2).2 (by rw [hw]; exact h2)⟩
  have hZN : Z ⊆ N := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx, -, -, hw, hA⟩ := hδ' z
    exact ⟨hA, by rw [hw, hx]; exact (hφr.subset ⟨_, rfl⟩).1⟩
  have hmem : ∀ w ∈ N, w ∈ Z ↔ G (h (wallPoint w)) = 0 := by
    intro w hw
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx, -, -, hwp, -⟩ := hδ' z
      show G (h (wallPoint (δ z : ℂ))) = 0
      rw [hwp, hx]
      exact (hφr.subset ⟨_, rfl⟩).2.1
    · intro h0
      have hw0 := hN0 w hw.1
      have h1 := norm_wallPoint hw0
      obtain ⟨p, hp⟩ := hφr.superset
        ⟨hw.2, h0, wallPoint w, ⟨h1.le, (mem_annulus_iff hw0).1 hw.1⟩, rfl⟩
      have hp1 : ‖(p : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 p.2)
        (not_lt.1 fun hlt => by
          obtain ⟨x, hx, hx'⟩ := (hφin p).2 hlt
          obtain rfl := hh.injective (hx'.trans hp)
          exact (show ‖(wallPoint w).1‖ < 1 from hx).ne h1)
      obtain ⟨x, hx, hx1, -, hwp, -⟩ := hδ' ⟨(p : ℂ), mem_sphere_zero_iff_norm.2 hp1⟩
      obtain rfl := hh.injective (hx.trans hp)
      refine ⟨⟨(p : ℂ), mem_sphere_zero_iff_norm.2 hp1⟩, ?_⟩
      set u : {w : ℂ // w ≠ 0} := δ ⟨(p : ℂ), mem_sphere_zero_iff_norm.2 hp1⟩
      have e : Real.exp (wallPoint u).2 • (wallPoint u).1 =
          Real.exp (wallPoint w).2 • (wallPoint w).1
        :=
        by rw [hwp]
      simp only [wallPoint, Real.exp_log (norm_pos_iff.2 u.2), Real.exp_log (norm_pos_iff.2 hw0),
        smul_inv_smul₀ (norm_ne_zero_iff.2 u.2), smul_inv_smul₀ (norm_ne_zero_iff.2 hw0)] at e
      exact e
  have hsm : ∀ w ∈ N, ContDiffAt ℝ ∞ (G ∘ h) (wallPoint w) := fun w hw =>
    ((hG.contDiffAt (hO.mem_nhds hw.2))).comp _
      (hreg _ (by rw [norm_wallPoint (hN0 w hw.1)]; norm_num)).contMDiffAt.contDiffAt
  obtain ⟨n, ψ, hψd, hψU⟩ := Alexander.exists_circles (h := fun w => G (h (wallPoint w))) hN hZc
    hZN (fun w hw => ((hsm w hw).comp w
      (contDiffAt_wallPoint (hN0 w hw.1))).contDiffWithinAt) hmem (fun w hwZ => by
    obtain ⟨z, rfl⟩ := hwZ
    obtain ⟨x, hx, hx1, -, hwp, -⟩ := hδ' z
    obtain ⟨a, b, hab⟩ := htan x (hx ▸ mem_range_self _) hx1
    exact fderiv_comp_wallPoint_ne_zero (g := G ∘ h) (δ z).2
      ((hsm _ (hZN ⟨z, rfl⟩)).differentiableAt (by simp)) (a := a) (b := b) (by rwa [hwp]))
  -- there is one circle
  obtain ⟨i, hi⟩ : ∃ i, ψ i '' sphere 0 1 = Z := by
    obtain ⟨w, hw⟩ := hZconn.nonempty
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hψU.superset hw)
    refine ⟨i, Subset.antisymm (hψU ▸ subset_iUnion_of_subset i subset_rfl) fun v hv => ?_⟩
    by_contra hvi
    have hcl : ∀ j, IsClosed (ψ j '' sphere (0 : ℂ) 1) := fun j =>
      ((isCompact_sphere 0 1).image (ψ j).continuous).isClosed
    obtain ⟨u, -, hu1, hu2⟩ := isPreconnected_closed_iff.1 hZconn.isPreconnected _ _ (hcl i)
      (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hcl j)
      (fun u hu => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hψU.superset hu)
        by_cases hji : j = i
        · exact .inl (hji ▸ hj)
        · exact .inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩))
      ⟨w, hw, hi⟩ ⟨v, hv, by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hψU.superset hv)
        exact mem_iUnion.2 ⟨⟨j, fun e => hvi (e ▸ hj)⟩, hj⟩⟩
    obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.1 hu2
    exact disjoint_left.1 (hψd hji) hj hu1
  have hloop := PlaneCurves.isLoop_circle.comp_immersion (ψ i).contDiff (ψ i).injective
    (injective_fderiv_diffeomorph (ψ i))
  have hcirc : range ((ψ i) ∘ fun t => circleMap (0 : ℂ) 1 (2 * π * t)) = Z := by
    have h2 : Surjective fun t : ℝ => 2 * π * t := fun x => ⟨x / (2 * π), by field_simp⟩
    rw [range_comp, show range (fun t => circleMap (0 : ℂ) 1 (2 * π * t)) = sphere 0 1 from
      (h2.range_comp (circleMap 0 1)).trans (by rw [range_circleMap, abs_one]), hi]
  obtain ⟨T, ⟨K, -, hKA, hfix⟩, hT⟩ := hloop.exists_motion_annulus (Real.exp_pos (-1))
    (Real.exp_lt_one_iff.2 (by norm_num)) (Real.one_lt_exp_iff.2 one_pos)
    (fun t => (hZN (hcirc.subset ⟨t, rfl⟩)).1)
    (not_exists_disc_of_not_nullhomotopic hδ fun z => hi.symm.subset ⟨z, rfl⟩)
  obtain ⟨Θ₀, hΘ1, hΘfar, hΘslab, hΘwall⟩ := exists_wallTwist T hKA hfix
  rw [hcirc] at hT
  -- the rim is the middle circle
  have hrim : ∀ z : ℂ, ‖z‖ = 1 → h (Θ₀ (z, 0)) ∈ range φ := fun z hz => by
    obtain ⟨u, hu⟩ := hT.subset (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz))
    obtain ⟨x, hx, hx1, -, hwp, -⟩ := hδ' u
    rw [← hΘwall z hz] at hu
    simp only at hu
    rw [hu, wallPoint_exp_smul (by rw [hΘ1]; exact hz)] at hwp
    rw [show Θ₀ (z, 0) = x from hwp, hx]
    exact mem_range_self _
  set V₀ : Set (ℂ × ℝ) := {x | 1 / 2 < ‖x.1‖} ∩ (fun x => h (Θ₀ x)) ⁻¹' O
  have hV₀ : IsOpen V₀ := (isOpen_lt continuous_const continuous_fst.norm).inter
    (hO.preimage (hh.continuous.comp Θ₀.continuous))
  set g : ℂ × ℝ → ℝ := G ∘ h ∘ Θ₀ with hg_def
  have hh0 : ∀ x : ℂ × ℝ, 1 / 2 < ‖x.1‖ →
      ContDiffAt ℝ ∞ h (Θ₀ x) := fun x hx =>
    (hreg _ (by rw [hΘ1]; linarith)).contMDiffAt.contDiffAt
  have hg : ∀ x ∈ V₀, ContDiffAt ℝ ∞ g x := fun x hx =>
    (hG.contDiffAt (hO.mem_nhds hx.2)).comp x
      ((hh0 x hx.1).comp x Θ₀.contDiff.contDiffAt)
  have hcircV : ∀ z : ℂ, ‖z‖ = 1 → ((z, 0) : ℂ × ℝ) ∈ V₀ ∧ g (z, 0) = 0 := fun z hz =>
    ⟨⟨show 1 / 2 < ‖z‖ by rw [hz]; norm_num, (hφr.subset (hrim z hz)).1⟩,
      (hφr.subset (hrim z hz)).2.1⟩
  -- the differential along the circle and across it
  have hvert : ∀ z : ℂ, ‖z‖ = 1 → fderiv ℝ g (z, 0) (0, 1) ≠ 0 := by
    intro z hz hzero
    obtain ⟨hzV, -⟩ := hcircV z hz
    set x : ℂ × ℝ := (z, 0) with hx
    set y := Θ₀ x with hy
    have hy1 : ‖y.1‖ = 1 := by rw [hy, hΘ1]; exact hz
    obtain ⟨a, b, hab⟩ := htan y (hrim z hz) hy1
    set v : ℂ × ℝ := (a • (Complex.I * y.1), b) with hv
    obtain ⟨u, hu⟩ : ∃ u : ℂ × ℝ, fderiv ℝ Θ₀ x u = v := by
      obtain ⟨u, hu⟩ := ((Θ₀.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
        (by simp)).surjective v
      rw [← mfderiv_eq_fderiv]
      exact ⟨u, hu⟩
    have hΘd : DifferentiableAt ℝ Θ₀ x := Θ₀.contDiff.differentiable (by simp) x
    -- `u` is tangent to the wall
    have htanu : (conj z * u.1).re = 0 := by
      have hq : ∀ x' : ℂ × ℝ, HasFDerivAt (fun y : ℂ × ℝ => ‖y.1‖ ^ 2) _ x' := fun x' =>
        (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.norm_sq
      have h1 : fderiv ℝ ((fun y : ℂ × ℝ => ‖y.1‖ ^ 2) ∘ (Θ₀ : ℂ × ℝ → ℂ × ℝ)) x = _ :=
        ((hq y).comp x hΘd.hasFDerivAt).fderiv
      rw [show (fun y : ℂ × ℝ => ‖y.1‖ ^ 2) ∘ Θ₀ = fun y : ℂ × ℝ => ‖y.1‖ ^ 2 from
        funext fun y => by simp [hΘ1], (hq x).fderiv] at h1
      have h2 := DFunLike.congr_fun h1 u
      have h3 : fderiv ℝ Θ₀ (z, 0) u = (a • (Complex.I * y.1), b) := hu
      simp [hx, h3, Complex.inner] at h2
      simp
      linarith
    have hu1 : u.1 = (conj z * u.1).im • (Complex.I * z) := by
      have hm : z * conj z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
      have hc : conj z * u.1 = ((conj z * u.1).im : ℂ) * Complex.I :=
        Complex.ext (by simp [htanu]) (by simp)
      calc u.1 = z * (conj z * u.1) := by rw [← mul_assoc, hm, one_mul]
        _ = z * (((conj z * u.1).im : ℂ) * Complex.I) := by rw [← hc]
        _ = _ := by rw [Complex.real_smul]; ring
    -- along the circle the function is zero
    have hrot : fderiv ℝ g x (Complex.I * z, 0) = 0 := by
      let γ : ℝ → ℂ × ℝ := fun s => (Complex.exp ((s : ℂ) * Complex.I) * z, 0)
      have hγ : HasDerivAt γ (Complex.I * z, 0) 0 := by
        refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
        refine (h1.cexp.mul_const z).congr_deriv ?_
        simp
      have h1 : HasDerivAt (g ∘ γ) (fderiv ℝ g x (Complex.I * z, 0)) 0 :=
        ((hg x hzV).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ
          (by simp [γ, hx])
      rw [show g ∘ γ = fun _ => (0 : ℝ) from funext fun s => (hcircV _ (by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hz, one_mul])).2] at h1
      exact h1.unique (hasDerivAt_const _ _)
    have h0 : fderiv ℝ g x u = 0 := by
      have hu' : u = (conj z * u.1).im • ((Complex.I * z, 0) : ℂ × ℝ) + u.2 • ((0, 1) : ℂ × ℝ) := by
        refine Prod.ext ?_ ?_
        · simpa using hu1
        · simp
      rw [hu', map_add, map_smul, map_smul, hrot, hzero, smul_zero, smul_zero, add_zero]
    refine hab ?_
    have hGh : DifferentiableAt ℝ (G ∘ h) y :=
      ((hG.contDiffAt (hO.mem_nhds hzV.2)).comp y (hh0 x hzV.1)).differentiableAt (by simp)
    have hc : fderiv ℝ g x = (fderiv ℝ (G ∘ h) y).comp (fderiv ℝ Θ₀ x) := fderiv_comp x hGh hΘd
    rw [← h0, hc, ContinuousLinearMap.comp_apply, hu]
  have hdc : ContinuousOn (fun x => fderiv ℝ g x (0, 1)) V₀ :=
    (ContDiffOn.continuousOn_fderiv_of_isOpen (fun x hx => (hg x hx).contDiffWithinAt) hV₀
      (by simp)).clm_apply continuousOn_const
  obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → 0 < ε * fderiv ℝ g (z, 0) (0, 1) := by
    have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
      (isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one).isPreconnected
    have hc : ContinuousOn (fun z : ℂ => fderiv ℝ g (z, 0) (0, 1)) (sphere 0 1) :=
      hdc.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz => (hcircV z (mem_sphere_zero_iff_norm.1 hz)).1
    rcases (hvert 1 norm_one).lt_or_gt with hlt | hgt
    · refine ⟨-1, .inr rfl, fun z hz => ?_⟩
      by_contra hle
      obtain ⟨u, hu, hu0⟩ := hconn.intermediate_value (a := 1) (b := z) (by simp)
        (mem_sphere_zero_iff_norm.2 hz) hc ⟨hlt.le, by linarith⟩
      exact hvert u (mem_sphere_zero_iff_norm.1 hu) hu0
    · refine ⟨1, .inl rfl, fun z hz => ?_⟩
      by_contra hle
      obtain ⟨u, hu, hu0⟩ := hconn.intermediate_value (a := z) (b := 1)
        (mem_sphere_zero_iff_norm.2 hz) (by simp) hc ⟨by linarith, hgt.le⟩
      exact hvert u (mem_sphere_zero_iff_norm.1 hu) hu0
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  -- make the disc horizontal near the rim
  set Q : Set (ℂ × ℝ) := sphere (0 : ℂ) 1 ×ˢ {0}
  have hQ : ∀ y ∈ Q, y = (y.1, 0) ∧ ‖y.1‖ = 1 := fun y hy =>
    ⟨Prod.ext rfl hy.2, mem_sphere_zero_iff_norm.1 hy.1⟩
  set fam : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q => (q.2.1, (1 - q.1) * q.2.2 + q.1 * (ε * g q.2))
  have hfam : ContDiffOn ℝ ∞ fam (univ ×ˢ V₀) := fun q hq =>
    ((contDiffAt_fst.comp q contDiffAt_snd).prodMk
      (((contDiffAt_const.sub contDiffAt_fst).mul (contDiffAt_snd.comp q contDiffAt_snd)).add
        (contDiffAt_fst.mul (contDiffAt_const.mul
          ((hg q.2 hq.2).comp q contDiffAt_snd))))).contDiffWithinAt
  obtain ⟨H, hH⟩ := exists_diffeomorph_germ ((isCompact_sphere 0 1).prod isCompact_singleton) hV₀
    (fun y hy => (hQ y hy).1 ▸ (hcircV _ (hQ y hy).2).1) hfam
    (fun s _ y hy => by
      obtain ⟨hy0, hy1⟩ := hQ y hy
      rw [hy0]
      simp [fam, (hcircV _ hy1).2])
    (fun s hs y hy => by
      obtain ⟨hy0, hy1⟩ := hQ y hy
      have hgd := ((hg y (hy0 ▸ (hcircV _ hy1).1)).differentiableAt (by simp)).hasFDerivAt
      have hd : HasFDerivAt (fun x => fam (s, x)) ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
          ((1 - s) • ContinuousLinearMap.snd ℝ ℂ ℝ + s • (ε • fderiv ℝ g y))) y :=
        hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul (1 - s)).add
          ((hgd.const_mul ε).const_mul s))
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
      have hv1' : v.1 = 0 := hv1
      have hv' : v = v.2 • ((0, 1) : ℂ × ℝ) := Prod.ext (by simp [hv1']) (by simp)
      have hp := hpos y.1 hy1
      rw [← hy0] at hp
      have hc : 0 < (1 - s) + s * (ε * fderiv ℝ g y (0, 1)) := by
        rcases hs.2.lt_or_eq with hs1 | rfl
        · nlinarith [hs.1, hp]
        · linarith
      have h2 : v.2 * ((1 - s) + s * (ε * fderiv ℝ g y (0, 1))) = 0 := by
        have e : fderiv ℝ g y v = v.2 * fderiv ℝ g y (0, 1) := by
          conv_lhs => rw [hv', map_smul, smul_eq_mul]
        have hv3 : (1 - s) * v.2 + s * (ε * fderiv ℝ g y v) = 0 := hv2
        rw [e] at hv3
        linarith
      rw [hv', (mul_eq_zero.1 h2).resolve_right hc.ne', zero_smul])
    (Eventually.of_forall fun y => by simp [fam])
  obtain ⟨U, hU, hQU, hUH⟩ := eventually_nhdsSet_iff_exists.1 hH
  have hHfix : ∀ z : ℂ, ‖z‖ = 1 → H (z, 0) = (z, 0) := fun z hz => by
    rw [hUH _ (hQU ⟨mem_sphere_zero_iff_norm.2 hz, mem_singleton 0⟩)]
    simp [fam, (hcircV z hz).2]
  set f : ℂ → ℝ := fun z => (H.symm (z, 0)).2
  set U' : Set ℂ := {z | H.symm (z, 0) ∈ U ∩ V₀ ∧ |f z| < 1 / 2 ∧ ‖z‖ < 6 / 5}
  have hfc : Continuous fun z : ℂ => H.symm (z, 0) :=
    H.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hU' : IsOpen U' := ((hU.inter hV₀).preimage hfc).inter
    ((isOpen_lt (continuous_snd.comp hfc).abs continuous_const).inter
      (isOpen_lt continuous_norm continuous_const))
  have hf1 : ∀ z : ℂ, ‖z‖ = 1 → H.symm (z, 0) = (z, 0) := fun z hz => by
    conv_lhs => rw [← hHfix z hz]
    exact H.symm_apply_apply _
  have hSU' : sphere (0 : ℂ) 1 ⊆ U' := fun z hz => by
    have hz' := mem_sphere_zero_iff_norm.1 hz
    refine ⟨?_, ?_, by rw [hz']; norm_num⟩
    · rw [hf1 z hz']
      exact ⟨hQU ⟨hz, mem_singleton 0⟩, (hcircV z hz').1⟩
    · simp [f, hf1 z hz']
  obtain ⟨χ, hχ, hχ1, -, hχU⟩ := exists_contDiff_bump (isCompact_sphere (0 : ℂ) 1) hU' hSU'
  set σ : ℂ → ℝ := fun z => Real.smoothTransition (χ z) * f z
  have hσ : ContDiff ℝ ∞ σ := (Real.smoothTransition.contDiff.comp hχ).mul
    (contDiff_snd.comp (H.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)))
  have hσout : ∀ z, z ∉ U' → σ z = 0 := fun z hz => by
    simp [σ, image_eq_zero_of_notMem_tsupport fun h => hz (hχU h)]
  have hσsmall : ∀ z, |σ z| < 1 := fun z => by
    by_cases hz : z ∈ U'
    · show |_ * f z| < 1
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      nlinarith [hz.2.1, abs_nonneg (f z), Real.smoothTransition.le_one (χ z),
        Real.smoothTransition.nonneg (χ z)]
    · rw [hσout z hz, abs_zero]
      exact one_pos
  let S : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun x => (x.1, x.2 + σ x.1), fun x => (x.1, x.2 - σ x.1), fun x => by simp,
      fun x => by simp⟩, (contDiff_fst.prodMk (contDiff_snd.add (hσ.comp contDiff_fst))).contMDiff,
      (contDiff_fst.prodMk (contDiff_snd.sub (hσ.comp contDiff_fst))).contMDiff⟩
  have hS0 : ∀ z : ℂ, S (z, 0) = (z, σ z) := fun z => Prod.ext rfl (zero_add _)
  -- near the circle the new disc is horizontal
  set U'' : Set ℂ := interior {z | χ z = 1} ∩ U'
  have hflat : ∀ z ∈ U'', S (z, 0) ∈ V₀ ∧ g (S (z, 0)) = 0 := fun z hz => by
    have hy := hUH _ hz.2.1.1
    rw [H.apply_symm_apply] at hy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hy
    have hzy : S (z, 0) = H.symm (z, 0) := by
      rw [hS0]
      refine Prod.ext h1 ?_
      show Real.smoothTransition (χ z) * f z = f z
      rw [show χ z = 1 from interior_subset (s := {z | χ z = 1}) hz.1, Real.smoothTransition.one,
        one_mul]
    rw [hzy]
    refine ⟨hz.2.1.2, ?_⟩
    simp only [one_mul, sub_self, zero_mul, zero_add] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left hε0
  set g' : ℂ × ℝ → ℝ := fun x => ε * g (S x) with hg'
  have hg'd : ∀ z ∈ U'', fderiv ℝ g' (z, 0) (0, 1) = ε * fderiv ℝ g (S (z, 0)) (0, 1) :=
    fun z hz => by
    have hgd := (hg _ (hflat z hz).1).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => ((z, t) : ℂ × ℝ)) (0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have hline' : HasDerivAt (fun t : ℝ => S (z, t)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) z).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).add_const (σ z))
    have h1 := (hgd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline' rfl).const_mul ε
    have hgS : DifferentiableAt ℝ g' (z, 0) :=
      (hgd.comp _ (S.contDiff.differentiable (by simp) _)).const_mul ε
    exact (hgS.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline rfl).unique h1
  set U₃ : Set ℂ := {z | z ∈ U'' ∧ 0 < ε * fderiv ℝ g (S (z, 0)) (0, 1)}
  have hU₃ : IsOpen U₃ :=
    (continuousOn_const.mul (hdc.comp (S.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn fun z hz => (hflat z hz).1)
        ).isOpen_inter_preimage (isOpen_interior.inter hU') isOpen_Ioi
  have hsph : sphere (0 : ℂ) 1 ⊆ U₃ := fun z hz => by
    have hz' := mem_sphere_zero_iff_norm.1 hz
    refine ⟨⟨mem_interior_iff_mem_nhds.2 (hχ1.filter_mono (nhds_le_nhdsSet hz)), hSU' hz⟩, ?_⟩
    rw [hS0, show σ z = 0 by simp [σ, f, hf1 z hz']]
    exact hpos z hz'
  obtain ⟨r, hr, hrU⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hU₃ hsph
  refine ⟨S.trans Θ₀, O, fun y => ε * G y, φ, min r (1 / 2), lt_min hr (by norm_num),
    fun x => (hΘ1 _).trans rfl, fun x hx => ?_, fun z => ?_, hO, contDiffOn_const.mul hG, hφc, hφi,
    ?_, hφin, fun y hy hd => ?_, fun z hz => ?_⟩
  · show Θ₀ (x.1, x.2 + σ x.1) = x
    rw [hσout x.1 fun hU => by linarith [hU.2.2], add_zero]
    exact hΘfar x hx
  · show |(Θ₀ (z, 0 + σ z)).2| < 1
    exact hΘslab _ (by simpa using hσsmall z)
  · rw [hφr]
    simp [hε0]
  · refine hdG y hy ?_
    have hGd : DifferentiableAt ℝ G y :=
      (hG.contDiffAt (hO.mem_nhds (hφr.subset hy).1)).differentiableAt (by simp)
    rw [fderiv_const_mul hGd] at hd
    exact (smul_eq_zero.1 hd).resolve_left hε0
  · have hz' : z ∈ U₃ := hrU (mem_thickening_iff.2 ⟨‖z‖⁻¹ • z, ?_, ?_⟩)
    · obtain ⟨hin, hg0⟩ := hflat z hz'.1
      refine ⟨hin.2, ?_, ?_⟩
      · show ε * g (S (z, 0)) = 0
        rw [hg0, mul_zero]
      · show 0 < fderiv ℝ g' (z, 0) (0, 1)
        rw [hg'd z hz'.1]
        exact hz'.2
    all_goals
      have hz0 : 0 < ‖z‖ := by
        linarith [(abs_lt.1 (hz.trans_le (min_le_right _ _))).1]
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']
    · rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, show |1 - ‖z‖⁻¹| * ‖z‖ = |‖z‖ - 1| by
          rw [← abs_of_pos hz0, ← abs_mul, abs_of_pos hz0, sub_mul, one_mul,
            inv_mul_cancel₀ hz0.ne']]
      exact hz.trans_le (min_le_left _ _)

end Canon.Smoothing

end
