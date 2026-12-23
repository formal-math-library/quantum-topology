/-
Coupons of ribbon graphs over a surface turned upright.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Collar
import Canon.RibbonGraph.Boundary

/-!
# Upright coupons

A diagram given by bands over a surface `M` is changed by an isotopy of `M × ℝ`, supported between
the faces, so that all its coupons become upright and nearly level: the height grows along them from
the bottom side to the top side, and its other partial derivative is as small as one likes in
comparison.

A coupon is first shrunk about its centre. A small isotopy near the centre, a shear in coordinates,
carries the height to a linear form for which the centre of the coupon is upright and level; so a
small coupon is upright and nearly level afterwards.

## Main results

* `Links5.SurfaceSkein.exists_upright_squares`: finitely many disjoint squares.
* `Links5.SurfaceSkein.exists_upright`: the coupons of a diagram.

This file contains auxiliary lemmas only.
-/

open CategoryTheory Set Filter Function
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (IsIsotopicToIdIn SkeinObject SkeinDiagram)
open RibbonGraphB (unitSquare)

/-- For two independent vectors of space there is a linear form which is zero on the first and one
on the second, and agrees with the height on a vector of height one. -/
theorem exists_height {v₁ v₂ : (ℝ × ℝ) × ℝ} (h : LinearIndependent ℝ ![v₁, v₂]) :
    ∃ (m : (ℝ × ℝ) × ℝ →L[ℝ] ℝ) (w : (ℝ × ℝ) × ℝ), w.2 = 1 ∧ m w = 1 ∧ m v₁ = 0 ∧ m v₂ = 1 := by
  obtain ⟨w, hw, hwS⟩ : ∃ w : (ℝ × ℝ) × ℝ, w.2 = 1 ∧ w ∉ Submodule.span ℝ (range ![v₁, v₂]) := by
    by_cases he : ((0, 0), 1) ∈ Submodule.span ℝ (range ![v₁, v₂])
    · obtain ⟨u, hu⟩ : ∃ u, u ∉ Submodule.span ℝ (range ![v₁, v₂]) := by
        by_contra! hall
        have h1 := finrank_span_eq_card h
        rw [(Submodule.eq_top_iff'.2 hall), finrank_top] at h1
        simp at h1
      refine ⟨u + (1 - u.2) • ((0, 0), 1), by simp, fun hs => hu ?_⟩
      exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ he)).1 hs
    · exact ⟨_, rfl, he⟩
  have h3 : LinearIndependent ℝ (Fin.snoc ![v₁, v₂] w : Fin 3 → (ℝ × ℝ) × ℝ) :=
    linearIndependent_finSnoc.2 ⟨h, hwS⟩
  let b := basisOfLinearIndependentOfCardEqFinrank h3 (by simp)
  have hb : ∀ i, b i = (Fin.snoc ![v₁, v₂] w : Fin 3 → (ℝ × ℝ) × ℝ) i := fun i => by simp [b]
  have hc : ∀ i, b.constr ℝ ![(0 : ℝ), 1, 1] ((Fin.snoc ![v₁, v₂] w : Fin 3 → (ℝ × ℝ) × ℝ) i) =
      ![(0 : ℝ), 1, 1] i := fun i => by rw [← hb, b.constr_basis]
  exact ⟨(b.constr ℝ ![(0 : ℝ), 1, 1]).toContinuousLinearMap, w, hw, hc 2, hc 0, hc 1⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- A smooth family of embeddings of a compact set of parameters into `M × ℝ` is followed by an
isotopy. -/
theorem exists_isIsotopicToIdIn_of_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {F : ℝ × P → M × ℝ} {N K : Set P} (hN : IsOpen N)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × P) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ F (Icc (0 : ℝ) 1 ×ˢ N))
    (hK : IsCompact K) (hKN : K ⊆ N) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (t, x)) K)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      Injective (mfderiv 𝓘(ℝ, P) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (fun x => F (t, x)) x))
    {W : Set (M × ℝ)} (hW : IsOpen W) (hFW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, F (t, x) ∈ W) :
    ∃ h, IsIsotopicToIdIn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) W h ∧ ∀ x ∈ K, h (F (0, x)) = F (1, x) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hF
  have key : ∀ (J : ModelWithCorners ℝ ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ))
      (cs : ChartedSpace ((ℝ × ℝ) × ℝ) (M × ℝ)) (hm : IsManifold J ∞ (M × ℝ)),
      J = 𝓘(ℝ, (ℝ × ℝ) × ℝ) →
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, P)) J ∞ F (Icc (0 : ℝ) 1 ×ˢ N) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, P) J (fun x => F (t, x)) x)) →
      ∃ h, IsIsotopicToIdIn J W h ∧ ∀ x ∈ K, h (F (0, x)) = F (1, x) := by
    rintro _ cs hm rfl hF himm
    exact HandleCalculus.Isotopy.exists_isIsotopicToIdIn_of_family hN hF hK hKN hinj himm hW hFW
  exact key _ (inferInstanceAs (ChartedSpace (ModelProd (ℝ × ℝ) ℝ) (M × ℝ)))
    (inferInstanceAs (IsManifold (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ (M × ℝ)))
    modelWithCornersSelf_prod.symm hF himm

/-- The centre of the square. -/
private def centre : ℝ × ℝ := (1 / 2, 1 / 2)

/-- The points of the square move inside it when they are drawn towards the centre. -/
private theorem centre_add_smul_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) : centre + s • (p - centre) ∈ unitSquare :=
  ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).add_smul_sub_mem
    (by constructor <;> norm_num [centre]) hp hs

/-- A square is shrunk about its centre by an isotopy. -/
private theorem exists_shrink {κ : ℝ × ℝ → M × ℝ}
    (hκ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ κ)
    (himm : ∀ p ∈ unitSquare, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) κ p))
    (hinj : InjOn κ unitSquare) {W : Set (M × ℝ)} (hW : IsOpen W) (hκW : MapsTo κ unitSquare W)
    {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    ∃ h, IsIsotopicToIdIn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) W h ∧
      ∀ p ∈ unitSquare, h (κ p) = κ (centre + μ • (p - centre)) := by
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t * (1 - μ) ∈ Ioc (0 : ℝ) 1 := fun t ht =>
    ⟨by nlinarith [ht.1, ht.2, hμ.1, hμ.2], by nlinarith [ht.1, ht.2, hμ.1, hμ.2]⟩
  obtain ⟨h, hh, hF⟩ := exists_isIsotopicToIdIn_of_family
    (F := fun q : ℝ × ℝ × ℝ => κ (centre + (1 - q.1 * (1 - μ)) • (q.2 - centre)))
    (K := unitSquare) isOpen_univ (hκ.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      centre + (1 - q.1 * (1 - μ)) • (q.2 - centre)).contMDiff).contMDiffOn
    (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
    (fun t ht p hp q hq e => by
      have h1 := hinj (centre_add_smul_mem (Ioc_subset_Icc_self (hs t ht)) hp)
        (centre_add_smul_mem (Ioc_subset_Icc_self (hs t ht)) hq) e
      exact sub_left_injective (smul_right_injective _ (hs t ht).1.ne' (add_left_cancel h1)))
    (fun t ht p hp => by
      have hd : HasFDerivAt (fun p : ℝ × ℝ => centre + (1 - t * (1 - μ)) • (p - centre))
          ((1 - t * (1 - μ)) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
        (((hasFDerivAt_id p).sub_const centre).const_smul (1 - t * (1 - μ))).const_add centre
      have hc := ((hκ.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hd.hasMFDerivAt).mfderiv
      refine fun v w e => smul_right_injective _ (hs t ht).1.ne'
        (himm _ (centre_add_smul_mem (Ioc_subset_Icc_self (hs t ht)) hp) ?_)
      exact (congrArg (fun L => L v) hc).symm.trans (e.trans (congrArg (fun L => L w) hc)))
    hW fun t ht p hp => hκW (centre_add_smul_mem (Ioc_subset_Icc_self (hs t ht)) hp)
  refine ⟨h, hh, fun p hp => ?_⟩
  simpa using hF p hp

/-- The coordinates of `M × ℝ` given by a chart of the surface. -/
private def coordinates (z : M) : OpenPartialHomeomorph (M × ℝ) ((ℝ × ℝ) × ℝ) :=
  (chartAt (ℝ × ℝ) z).prod (OpenPartialHomeomorph.refl ℝ)

omit [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- A point lies where its coordinates are defined. -/
private theorem mem_coordinates_source (z : M × ℝ) : z ∈ (coordinates z.1).source :=
  ⟨mem_chart_source _ _, trivial⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- The inverse of the coordinates is smooth. -/
private theorem contMDiffOn_coordinates_symm (z : M) : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ)
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ (coordinates z).symm (coordinates z).target :=
  (contMDiffOn_chart_symm.comp contDiff_fst.contMDiff.contMDiffOn fun _ hx => hx.1).prodMk
    contDiff_snd.contMDiff.contMDiffOn

omit [T2Space M] [SigmaCompactSpace M] in
/-- The coordinates are differentiable in both directions. -/
private theorem mdifferentiable_coordinates (z : M) :
    (coordinates z).MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) :=
  ⟨((contMDiffOn_chart.comp contMDiffOn_fst fun _ hx => hx.1).prodMk_space
    contMDiffOn_snd).mdifferentiableOn (n := ∞) (by simp),
    (contMDiffOn_coordinates_symm z).mdifferentiableOn (by simp)⟩

/-- Near a point an isotopy replaces the height by a linear form of the coordinates. -/
private theorem exists_turn (z : M × ℝ) {W : Set (M × ℝ)} (hW : IsOpen W) (hz : z ∈ W)
    {m : (ℝ × ℝ) × ℝ →L[ℝ] ℝ} {w : (ℝ × ℝ) × ℝ} (hw : w.2 = 1) (hm : m w = 1) :
    ∃ (h : M × ℝ → M × ℝ) (c : ℝ), IsIsotopicToIdIn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) W h ∧
      ∀ᶠ y in 𝓝 z, (h y).2 = c + m (coordinates z.1 y) := by
  set φ := coordinates z.1
  have hzφ : z ∈ φ.source := mem_coordinates_source z
  -- shears join the identity to a map that carries the height to the linear form
  let L : ℝ → (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ := fun t =>
    ContinuousLinearMap.id ℝ _ + t • (m - ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight w
  have hL : ∀ t x, L t x = x + t • (m x - x.2) • w := fun t x => rfl
  have hLinj : ∀ t, Injective (L t) := fun t => (injective_iff_map_eq_zero _).2 fun x hx => by
    rw [hL] at hx
    have h1 := congrArg (fun y => m y - y.2) hx
    simp [hw, hm] at h1
    simpa [h1] using hx
  let G : ℝ × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q => φ z + L q.1 q.2
  have hG : ContDiff ℝ ∞ G := by
    show ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) × ℝ => φ z + (q.2 + q.1 • (m q.2 - q.2.2) • w)
    fun_prop
  obtain ⟨_, N, -, hN, hI, h0, hNG⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    ((φ.isOpen_inter_preimage_symm hW).preimage hG.continuous) (s := Icc (0 : ℝ) 1) (t := {0}) (by
      rintro ⟨t, _⟩ ⟨-, rfl⟩
      show φ z + L t 0 ∈ φ.target ∩ φ.symm ⁻¹' W
      rw [map_zero, add_zero]
      exact ⟨φ.map_source hzφ, by rwa [mem_preimage, φ.left_inv hzφ]⟩)
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hN.mem_nhds (h0 (mem_singleton _)))
  have hNO : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, G (t, x) ∈ φ.target ∩ φ.symm ⁻¹' W := fun t ht x hx =>
    hNG (show (t, x) ∈ _ ×ˢ N from ⟨hI ht, hx⟩)
  obtain ⟨h, hh, hF⟩ := exists_isIsotopicToIdIn_of_family (F := φ.symm ∘ G) hN
    ((contMDiffOn_coordinates_symm z.1).comp hG.contMDiff.contMDiffOn
      fun q hq => (hNO q.1 hq.1 q.2 hq.2).1)
    (isCompact_closedBall _ _) hrN (fun t ht x hx y hy e =>
      hLinj t (add_left_cancel (φ.symm.injOn (hNO t ht x (hrN hx)).1 (hNO t ht y (hrN hy)).1 e)))
    (fun t ht x hx => by
      have hx' := (hNO t ht x (hrN hx)).1
      have hmd := (mdifferentiable_coordinates z.1).symm
      have hc := ((hmd.mdifferentiableAt hx').hasMFDerivAt.comp x
        ((L t).hasFDerivAt.const_add (φ z)).hasMFDerivAt).mfderiv
      refine fun u v e => hLinj t (hmd.mfderiv_injective hx' ?_)
      exact (congrArg (fun L => L u) hc).symm.trans (e.trans (congrArg (fun L => L v) hc)))
    hW fun t ht x hx => (hNO t ht x (hrN hx)).2
  refine ⟨h, z.2 - m (φ z), hh, ?_⟩
  have hc : ContinuousAt (fun y => φ y - φ z) z := (φ.continuousAt hzφ).sub continuousAt_const
  filter_upwards [φ.open_source.mem_nhds hzφ, hc.preimage_mem_nhds
    (by rw [sub_self]; exact Metric.closedBall_mem_nhds _ hr)] with y hy hyr
  have h0 : (φ.symm ∘ G) (0, φ y - φ z) = y := by
    show φ.symm (φ z + L 0 (φ y - φ z)) = y
    rw [hL, zero_smul, add_zero, add_sub_cancel, φ.left_inv hy]
  have h1 := congrArg Prod.snd (hF _ hyr)
  rw [h0] at h1
  refine h1.trans ?_
  show (φ z + L 1 (φ y - φ z)).2 = z.2 - m (φ z) + m (φ y)
  have h2 : (φ z).2 = z.2 := rfl
  rw [hL, map_sub]
  simp [hw, h2]
  ring

/-- An isotopy near a square makes it upright and nearly level. -/
theorem exists_upright_square {κ : ℝ × ℝ → M × ℝ}
    (hκ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ κ)
    (himm : ∀ p ∈ unitSquare, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) κ p))
    (hinj : InjOn κ unitSquare) {W : Set (M × ℝ)} (hW : IsOpen W) (hκW : MapsTo κ unitSquare W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h, IsIsotopicToIdIn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) W h ∧ ∃ ε > 0, ∀ q ∈ unitSquare,
      |fderiv ℝ (fun p => (h (κ p)).2) q (1, 0)| ≤ δ * ε ∧
        ε ≤ fderiv ℝ (fun p => (h (κ p)).2) q (0, 1) := by
  have hc : centre ∈ unitSquare := by constructor <;> norm_num [centre]
  -- the square in coordinates about the image of its centre
  obtain ⟨u', hu, hu'⟩ : ∃ u' : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ,
      HasFDerivAt (coordinates (κ centre).1 ∘ κ) u' centre ∧ Injective u' :=
    ⟨_, (((mdifferentiable_coordinates _).mdifferentiableAt
      (mem_coordinates_source _)).hasMFDerivAt.comp centre
        (hκ.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt,
      ((mdifferentiable_coordinates _).mfderiv_injective (mem_coordinates_source _)).comp
        (himm _ hc)⟩
  obtain ⟨m, w, hw, hm, h₁, h₂⟩ := exists_height (v₁ := u' (1, 0)) (v₂ := u' (0, 1)) (by
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    rw [← map_smul, ← map_smul, ← map_add] at e
    simpa using hu' (e.trans (map_zero u').symm))
  obtain ⟨h, c, hh, hturn⟩ := exists_turn (κ centre) hW (hκW hc) hw hm
  have hsm : ∀ g : M × ℝ → M × ℝ, IsIsotopicToIdIn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) W g →
      ContDiff ℝ ∞ fun p => (g (κ p)).2 := fun g hg =>
    (contMDiff_snd.comp (hg.contMDiff.comp hκ)).contDiff
  set H : ℝ × ℝ → ℝ := fun p => (h (κ p)).2
  have hd : fderiv ℝ H centre = m.comp u' :=
    (((m.hasFDerivAt.comp centre hu).const_add c).congr_of_eventuallyEq
      (hκ.continuous.continuousAt.eventually hturn)).fderiv
  have hcont : ∀ v, Continuous fun p => fderiv ℝ H p v := fun v =>
    ((hsm h hh).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 ((isOpen_lt (hcont (1, 0)).abs
    (continuous_const (y := δ / 2))).inter
      (isOpen_lt (continuous_const (y := 1 / 2)) (hcont (0, 1)))) centre (by
    rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, hd]
    simpa [h₁, h₂] using ⟨hδ, by norm_num⟩)
  set μ := min 1 ρ
  have hμ : 0 < μ := lt_min one_pos hρ
  obtain ⟨g, hg, hgκ⟩ := exists_shrink hκ himm hinj hW hκW ⟨hμ, min_le_left 1 ρ⟩
  refine ⟨h ∘ g, hh.comp hg, μ / 2, half_pos hμ, fun q hq => ?_⟩
  have hq' : centre + μ • (q - centre) ∈ Metric.ball centre ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le]
    have h3 : ‖q - centre‖ ≤ 1 / 2 := by
      obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hq
      refine max_le (abs_le.2 ?_) (abs_le.2 ?_) <;> norm_num [centre] <;> constructor <;> linarith
    nlinarith [min_le_right 1 ρ]
  have hfd : fderiv ℝ (fun p => ((h ∘ g) (κ p)).2) q =
      μ • fderiv ℝ H (centre + μ • (q - centre)) := by
    have hd₁ := (((hsm h hh).differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := centre + μ • (q - centre))).comp q
        ((((hasFDerivAt_id q).sub_const centre).const_smul μ).const_add centre)
    have hd₂ :=
      ((hsm _ (hh.comp hg)).differentiable (by simp)).differentiableAt.hasFDerivAt (x := q)
    have hu := ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
    refine (hu.eq hd₂.hasFDerivWithinAt (hd₁.hasFDerivWithinAt.congr (fun p hp => ?_) ?_)).trans ?_
    · exact congrArg (fun y => (h y).2) (hgκ p hp)
    · exact congrArg (fun y => (h y).2) (hgκ q hq)
    · exact ContinuousLinearMap.ext fun v => map_smul (fderiv ℝ H _) μ v
  obtain ⟨h3, h4⟩ := hball hq'
  simp only [mem_ofPred_eq] at h3 h4
  rw [hfd]
  simp only [smul_apply, smul_eq_mul, abs_mul, abs_of_pos hμ]
  constructor <;> nlinarith

/-- Finitely many disjoint squares are made upright and nearly level by one isotopy. -/
theorem exists_upright_squares {n : ℕ} {κ : Fin n → ℝ × ℝ → M × ℝ}
    (hκ : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ (κ c))
    (himm : ∀ c, ∀ p ∈ unitSquare,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (κ c) p))
    (hinj : InjOn (fun p : Fin n × (ℝ × ℝ) => κ p.1 p.2) {p | p.2 ∈ unitSquare})
    {W : Set (M × ℝ)} (hW : IsOpen W) (hκW : ∀ c, MapsTo (κ c) unitSquare W) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ h, IsIsotopicToIdIn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) W h ∧ ∀ c, ∃ ε > 0, ∀ q ∈ unitSquare,
      |fderiv ℝ (fun p => (h (κ c p)).2) q (1, 0)| ≤ δ * ε ∧
        ε ≤ fderiv ℝ (fun p => (h (κ c p)).2) q (0, 1) := by
  classical
  have hK : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  suffices key : ∀ s : Finset (Fin n), ∃ h, IsIsotopicToIdIn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) W h ∧
      (∀ c ∈ s, ∃ ε > 0, ∀ q ∈ unitSquare,
        |fderiv ℝ (fun p => (h (κ c p)).2) q (1, 0)| ≤ δ * ε ∧
          ε ≤ fderiv ℝ (fun p => (h (κ c p)).2) q (0, 1)) ∧
      ∀ c ∉ s, ∀ q ∈ unitSquare, ∀ᶠ y in 𝓝 (κ c q), h y = y by
    obtain ⟨h, hh, hs, -⟩ := key Finset.univ
    exact ⟨h, hh, fun c => hs c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, .id, by simp, fun _ _ _ _ => Eventually.of_forall fun _ => rfl⟩
  | insert c s hc ih =>
    obtain ⟨h, hh, hs, hid⟩ := ih
    have hhc := hh.contMDiff.continuous
    -- the other squares are left where they are
    have hclosed : IsClosed (⋃ d ∈ ({c}ᶜ : Set (Fin n)), (h ∘ κ d) '' unitSquare) :=
      (toFinite _).isClosed_biUnion fun d _ => (hK.image (hhc.comp (hκ d).continuous)).isClosed
    obtain ⟨g, hg, ε, hε, hgε⟩ := exists_upright_square (hκ c) (himm c)
      (fun p hp q hq e => congrArg Prod.snd (hinj (x₁ := (c, p)) hp (x₂ := (c, q)) hq e))
      (hW.inter hclosed.isOpen_compl) (fun q hq => ⟨hκW c hq, fun hm => by
        obtain ⟨d, hd, p, hp, e⟩ := mem_iUnion₂.1 hm
        have e' := hh.bijective.1 (e.trans (hid c hc q hq).self_of_nhds.symm)
        exact hd (congrArg Prod.fst (hinj (x₁ := (d, p)) hp (x₂ := (c, q)) hq e'))⟩) hδ
    have hother : ∀ d ≠ c, ∀ q ∈ unitSquare, ∀ᶠ y in 𝓝 (κ d q), g (h y) = h y := fun d hd q hq =>
      hhc.continuousAt.eventually (hg.eventually_eq_self fun hm =>
        hm.2 (mem_iUnion₂.2 ⟨d, hd, q, hq, rfl⟩))
    refine ⟨g ∘ h, (hg.mono inter_subset_left).comp hh, fun d hd => ?_, fun d hd q hq => ?_⟩
    · rcases eq_or_ne d c with rfl | hdc
      · refine ⟨ε, hε, fun q hq => ?_⟩
        have he : (fun p => ((g ∘ h) (κ d p)).2) =ᶠ[𝓝 q] fun p => (g (κ d p)).2 :=
          ((hκ d).continuous.continuousAt.eventually (hid d hc q hq)).mono fun p hp =>
            congrArg (fun y => (g y).2) hp
        rw [he.fderiv_eq]
        exact hgε q hq
      · obtain ⟨ε', hε', hq'⟩ := hs d (Finset.mem_of_mem_insert_of_ne hd hdc)
        refine ⟨ε', hε', fun q hq => ?_⟩
        have he : (fun p => ((g ∘ h) (κ d p)).2) =ᶠ[𝓝 q] fun p => (h (κ d p)).2 :=
          ((hκ d).continuous.continuousAt.eventually (hother d hdc q hq)).mono fun p hp =>
            congrArg Prod.snd hp
        rw [he.fderiv_eq]
        exact hq' q hq
    · rw [Finset.mem_insert, not_or] at hd
      filter_upwards [hother d hd.1 q hq, hid d hd.2 q hq] with y h1 h2
      exact h1.trans h2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}

/-- **The coupons of a diagram given by bands can be turned upright and nearly level** by an
isotopy supported between the faces. -/
theorem exists_upright (T : SkeinDiagram X Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : M × ℝ → M × ℝ,
      IsIsotopicToIdIn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (univ ×ˢ Ioo (0 : ℝ) 1) h ∧
      ∀ c, ∃ ε > 0, ∀ q ∈ unitSquare,
        |fderiv ℝ (fun p => (h (T.graph.coupon c p)).2) q (1, 0)| ≤ δ * ε ∧
          ε ≤ fderiv ℝ (fun p => (h (T.graph.coupon c p)).2) q (0, 1) := by
  have hI : Icc (0 : ℝ × ℝ) 1 = unitSquare := Icc_prod_eq 0 1
  obtain ⟨η, hη⟩ := T.collar
  refine exists_upright_squares T.graph.smooth_coupon (fun c p hp => T.graph.immersed_coupon c p
    (hI ▸ hp)) (hI ▸ T.graph.injOn_coupon) (isOpen_univ.prod isOpen_Ioo) (fun c p hp => ?_) hδ
  have h := SkeinDiagram.IsCollarWidth.coupon_mem (T := T) hη c (hI ▸ hp)
  exact ⟨trivial, hη.1.trans h.1, h.2.trans (sub_lt_self 1 hη.1)⟩

end Links5.SurfaceSkein

end
