import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.PushedSlab
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Switch
import Canon.Other.Proofs.Lemmas.Topology.Plane.StarPush.Turn

/-!
# Drops of the pushed piece

Near the knot the pushed edge runs straight along the rays. A field that keeps the circles about
the knot, raises the height at unit speed and turns on each ray to the side that the sign of a
slab asks for continues over the slab as one that raises the pulled height times the sign on the
pushed edge. Its flow drops the levels of the slab. So some middle level of a window has none of
given discs in the pushed edge.

## Main results

* `Canon.Sutured.IsWindowPush.exists_collarField`, `Canon.Sutured.IsWindowPush.exists_levelDrop`
* `Canon.Sutured.IsWindowPush.exists_forall_notMem_levelDiscs`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured.IsWindowPush

open ThinPosition StarPush SlitPush

variable {K : Knot} {W : Window K} {P : Piece SphereThree} {U : Set SphereThree}
  {points : Finset ℂ} {m ρ e : ℝ} {Φ : ℂ → ℂ}

/-- The coordinate in the normal disc of the tube of a window. -/
def discCoord (W : Window K) (x : SphereThree) : ℂ := (invFun W.tube x).2

theorem discCoord_tube (θ : Circle) (w : ℂ) : discCoord W (W.tube (θ, w)) = w :=
  congrArg Prod.snd (leftInverse_invFun W.seifert.1.isOpenEmbedding.injective _)

theorem contMDiffAt_discCoord {x : SphereThree} (hx : x ∈ range W.tube) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (discCoord W) x :=
  ((PropertyR.contMDiffOn_invFun_range W.seifert.1.isLocalDiffeomorph
    W.seifert.1.isOpenEmbedding.injective).contMDiffAt
      (W.seifert.1.isOpenEmbedding.isOpen_range.mem_nhds hx)).snd

/-- The derivative of the height and the disc coordinate in the tube. -/
private theorem mfderiv_coords {x : SphereThree} (hx : x ∈ range W.tube)
    (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (fun y => (levelHeight y, discCoord W y)) x v =
      (mvfderiv (𝓡 3) levelHeight x v, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (discCoord W) x v) := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) levelHeight x :=
    (PropertyR.SurgerySphere.contMDiff_sphereHeight _).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (discCoord W) x :=
    (contMDiffAt_discCoord hx).mdifferentiableAt (by simp)
  have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (fun y => (levelHeight y, discCoord W y)) x
      ((mvfderiv (𝓡 3) levelHeight x).prod (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (discCoord W) x)) :=
    ⟨h1.continuousAt.prodMk h2.continuousAt, h1.hasMFDerivAt.2.prodMk h2.hasMFDerivAt.2⟩
  exact DFunLike.congr_fun h.mfderiv v

/-- A vector with coordinates in the tube moves the disc coordinate by that in the disc. -/
private theorem mfderiv_discCoord_eq {s : ℝ} {w : ℂ} {v : ℝ × ℂ}
    {V : TangentSpace (𝓡 3) (W.tube (Circle.exp s, w))}
    (hV : ∀ G : SphereThree → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (W.tube (Circle.exp s, w)) →
      mvfderiv (𝓡 3) G (W.tube (Circle.exp s, w)) V =
        fderiv ℝ (fun p : ℝ × ℂ => G (W.tube (Circle.exp p.1, p.2))) (s, w) v) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (discCoord W) (W.tube (Circle.exp s, w)) V = v.2 := by
  have hd := ((contMDiffAt_discCoord (W := W) (mem_range_self (Circle.exp s, w))).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have key : ∀ L : ℂ →L[ℝ] ℝ,
      L (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (discCoord W) (W.tube (Circle.exp s, w)) V) = L v.2 := fun L => by
    have h1 :=
      hV (fun y => L (discCoord W y)) (L.hasFDerivAt.hasMFDerivAt.comp _ hd).mdifferentiableAt
    simp only [discCoord_tube] at h1
    rw [show fderiv ℝ (fun p : ℝ × ℂ => L p.2) (s, w) = L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) from
      (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).fderiv] at h1
    exact (DFunLike.congr_fun (L.hasFDerivAt.hasMFDerivAt.comp _ hd).mfderiv V).symm.trans h1
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)

/-- About the knot where the height crosses, a field raises the height at unit speed and moves
the disc coordinate `w` by `b w` times `i w`. -/
theorem exists_turningField {a b : ℝ} (hcross : ∀ u, tubeHeight W.tube (u, 0) ∈ Icc a b →
    fderiv ℝ (tubeHeight W.tube) (u, 0) (1, 0) ≠ 0) {β : ℂ → ℝ} (hβ : ContDiff ℝ ∞ β) :
    ∃ (O : Set SphereThree) (X : (x : SphereThree) → TangentSpace (𝓡 3) x), IsOpen O ∧
      K.1.sphereImage ∩ levelHeight ⁻¹' Icc a b ⊆ O ∧ O ⊆ range W.tube ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) SphereThree)) O ∧
      ∀ x ∈ O, mvfderiv (𝓡 3) levelHeight x (X x) = 1 ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (discCoord W) x (X x) =
          β (discCoord W x) • (Complex.I * discCoord W x) := by
  set F : SphereThree → ℝ × ℂ := fun y => (levelHeight y, discCoord W y)
  have hF : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ F (range W.tube) := fun x hx =>
    ((PropertyR.SurgerySphere.contMDiff_sphereHeight x).prodMk_space
      (contMDiffAt_discCoord hx)).contMDiffWithinAt
  set C := K.1.sphereImage ∩ levelHeight ⁻¹' Icc a b
  have hC : IsCompact C := (Link.isClosed_sphereImage K.1).isCompact.inter_right
    (isClosed_Icc.preimage PropertyR.SurgerySphere.contMDiff_sphereHeight.continuous)
  have hCr : C ⊆ range W.tube := fun x hx => by
    obtain ⟨θ, rfl⟩ := W.seifert.1.range_core.symm.subset hx.1
    exact mem_range_self _
  have hsur : ∀ x ∈ C, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) F x) := by
    rintro x ⟨hxK, hxz⟩
    obtain ⟨θ, rfl⟩ := W.seifert.1.range_core.symm.subset hxK
    obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
    have hs := hcross s hxz
    rintro ⟨c, d⟩
    set L := fderiv ℝ (tubeHeight W.tube) (s, (0 : ℂ))
    obtain ⟨V, hV⟩ := exists_vector_tube W.seifert.1.isLocalDiffeomorph (s, (0 : ℂ))
      (((c - L (0, d)) / L (1, 0)) • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), d))
    refine ⟨V, (mfderiv_coords (mem_range_self _) V).trans (Prod.ext ?_ ?_)⟩
    · refine (hV levelHeight
        ((PropertyR.SurgerySphere.contMDiff_sphereHeight _).mdifferentiableAt (by simp))).trans ?_
      show L _ = c
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hs, sub_add_cancel]
    · refine (mfderiv_discCoord_eq hV).trans ?_
      simp
      rfl
  obtain ⟨X₁, -, O₁, hX₁, -, -, hO₁, hCO₁, hOr₁, he₁⟩ := exists_field_mfderiv_eq
    W.seifert.1.isOpenEmbedding.isOpen_range hF hC hCr hsur ((1 : ℝ), (0 : ℂ))
  obtain ⟨X₂, -, O₂, hX₂, -, -, hO₂, hCO₂, -, he₂⟩ := exists_field_mfderiv_eq
    W.seifert.1.isOpenEmbedding.isOpen_range hF hC hCr hsur ((0 : ℝ), (1 : ℂ))
  obtain ⟨X₃, -, O₃, hX₃, -, -, hO₃, hCO₃, -, he₃⟩ := exists_field_mfderiv_eq
    W.seifert.1.isOpenEmbedding.isOpen_range hF hC hCr hsur ((0 : ℝ), Complex.I)
  refine ⟨O₁ ∩ O₂ ∩ O₃, fun x => X₁ x + (-(β (discCoord W x) * (discCoord W x).im)) • X₂ x +
    (β (discCoord W x) * (discCoord W x).re) • X₃ x, (hO₁.inter hO₂).inter hO₃,
    fun x hx => ⟨⟨hCO₁ hx, hCO₂ hx⟩, hCO₃ hx⟩, fun x hx => hOr₁ hx.1.1, ?_, fun x hx => ?_⟩
  · have hcoef : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun x => f (discCoord W x)) (O₁ ∩ O₂ ∩ O₃) := fun hf x hx =>
      (hf.contMDiff.contMDiffAt.comp x (contMDiffAt_discCoord (hOr₁ hx.1.1))).contMDiffWithinAt
    exact (hX₁.contMDiffOn.add_section
      ((hcoef (hβ.mul Complex.imCLM.contDiff).neg).smul_section hX₂.contMDiffOn)).add_section
        ((hcoef (hβ.mul Complex.reCLM.contDiff)).smul_section hX₃.contMDiffOn)
  have hr := hOr₁ hx.1.1
  set c := discCoord W x
  have h1 := (mfderiv_coords hr (X₁ x)).symm.trans (he₁ x hx.1.1)
  have h2 := (mfderiv_coords hr (X₂ x)).symm.trans (he₂ x hx.1.2)
  have h3 := (mfderiv_coords hr (X₃ x)).symm.trans (he₃ x hx.2)
  constructor
  · have e₁ : mvfderiv (𝓡 3) levelHeight x (X₁ x) = 1 := congrArg Prod.fst h1
    have e₂ : mvfderiv (𝓡 3) levelHeight x (X₂ x) = 0 := congrArg Prod.fst h2
    have e₃ : mvfderiv (𝓡 3) levelHeight x (X₃ x) = 0 := congrArg Prod.fst h3
    rw [map_add, map_add, map_smul, map_smul, e₁, e₂, e₃, smul_zero, smul_zero, add_zero, add_zero]
  · have e₁ : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (discCoord W) x (X₁ x) = (0 : ℂ) := congrArg Prod.snd h1
    have e₂ : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (discCoord W) x (X₂ x) = (1 : ℂ) := congrArg Prod.snd h2
    have e₃ : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (discCoord W) x (X₃ x) = Complex.I := congrArg Prod.snd h3
    rw [map_add, map_add, map_smul, map_smul, e₁, e₂, e₃]
    show (0 : ℂ) + (-(β c * c.im)) • (1 : ℂ) + (β c * c.re) • Complex.I = β c • (Complex.I * c)
    apply Complex.ext <;> simp

variable (h : IsWindowPush W P U points m ρ e Φ)
include h

/-- About the knot a field raises the height at unit speed, keeps the circles about it and raises
the pulled height times the sign on the pushed edge. -/
theorem exists_collarField {σ a b : ℝ} (hσ : σ ≠ 0)
    (hcross : ∀ u, tubeHeight W.tube (u, 0) ∈ Icc a b →
      fderiv ℝ (tubeHeight W.tube) (u, 0) (1, 0) ≠ 0) :
    ∃ (r : ℝ) (O : Set SphereThree) (X : (x : SphereThree) → TangentSpace (𝓡 3) x),
      0 < r ∧ IsOpen O ∧ W.tube '' (univ ×ˢ closedBall 0 r) ∩ levelHeight ⁻¹' Icc a b ⊆ O ∧
      O ⊆ range W.tube ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) SphereThree)) O ∧
      ∀ x ∈ O, mvfderiv (𝓡 3) levelHeight x (X x) = 1 ∧
        mvfderiv (𝓡 3) (fun y => ‖discCoord W y‖ ^ 2) x (X x) = 0 ∧
        (x ∉ K.1.sphereImage → pullHeight W P Φ x = 0 →
          0 < σ * mvfderiv (𝓡 3) (pullHeight W P Φ) x (X x)) := by
  have h0 : ∀ p ∈ points, p ≠ 0 := fun p hp => (h.norm_points p hp).1
  obtain ⟨β, hβ, hsign⟩ := exists_contDiff_sign_rays
    (finite_setOf_starFunction_eq_zero h.pos_slope h0).toFinset
    fun u => σ * fderiv ℝ (starFunction m points) u (Complex.I * u)
  obtain ⟨O, X, hO, hKO, hOr, hX, hXe⟩ := exists_turningField hcross hβ
  set Oρ := O ∩ W.tube '' (univ ×ˢ ball 0 ρ)
  have hOρ : IsOpen Oρ :=
    hO.inter (W.seifert.1.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball))
  obtain ⟨r, hr, hrO⟩ : ∃ r > 0, ∀ w : ℂ, ‖w‖ ≤ r → ∀ θ,
      levelHeight (W.tube (θ, w)) ∈ Icc a b → W.tube (θ, w) ∈ Oρ := by
    have hA : IsClosed (levelHeight ⁻¹' Icc a b ∩ Oρᶜ) :=
      (isClosed_Icc.preimage PropertyR.SurgerySphere.contMDiff_sphereHeight.continuous).inter
        hOρ.isClosed_compl
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_setOf_forall_tube_notMem W hA) 0
      fun θ h' => h'.2 ⟨hKO ⟨tube_mem_knot_iff.2 rfl, h'.1⟩,
        ⟨(θ, 0), ⟨mem_univ _, mem_ball_self h.pos_radius⟩, rfl⟩⟩
    refine ⟨r / 2, half_pos hr, fun w hw θ hz => by_contra fun hn => ?_⟩
    exact hsub (mem_ball_zero_iff.2 (hw.trans_lt (half_lt_self hr))) θ ⟨hz, hn⟩
  refine ⟨r, Oρ, X, hr, hOρ, ?_, fun x hx => hOr hx.1, hX.mono inter_subset_left, ?_⟩
  · rintro _ ⟨⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩, hz⟩
    exact hrO w (mem_closedBall_zero_iff.1 hw) θ hz
  rintro x ⟨hxO, ⟨⟨θ, w⟩, ⟨-, hwρ⟩, rfl⟩⟩
  rw [mem_ball_zero_iff] at hwρ
  obtain ⟨hz, hc⟩ := hXe _ hxO
  rw [discCoord_tube] at hc
  refine ⟨hz, ?_, fun hxK hg => ?_⟩
  · have hd := (contMDiffAt_discCoord (W := W) (hOr hxO)).mdifferentiableAt (by simp)
    have e := DFunLike.congr_fun ((((hasStrictFDerivAt_norm_sq (discCoord W (W.tube (θ, w))))
      ).hasFDerivAt.hasMFDerivAt).comp _ hd.hasMFDerivAt).mfderiv (X (W.tube (θ, w)))
    refine e.trans ?_
    show (2 • innerSL ℝ (discCoord W (W.tube (θ, w))))
      (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (discCoord W) (W.tube (θ, w)) (X (W.tube (θ, w)))) = 0
    refine (congrArg _ hc).trans ?_
    rw [discCoord_tube]
    simp [Complex.mul_re, Complex.mul_im, mul_comm, mul_left_comm]
  have hw : w ≠ 0 := fun e' => hxK (tube_mem_knot_iff.2 e')
  rw [pullHeight_tube hw] at hg
  have hk0 := ((h.height_sign θ w hw hwρ).2).1 hg
  obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
  set k : ℂ → ℝ := fun z => P.height (W.tube (Circle.exp s, Φ z))
  set f : ℝ × ℂ → ℝ := fun q => pullHeight W P Φ (W.tube (Circle.exp q.1, q.2))
  -- the unit of the ray
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨u, hu⟩ : ∃ u : Circle, ‖w‖ • (u : ℂ) = w :=
    ⟨⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw)⟩,
      by show ‖w‖ • (‖w‖⁻¹ • w) = w; rw [smul_inv_smul₀ hn.ne']⟩
  have hu0 : starFunction m points u = 0 := by
    rw [← starFunction_mul m points hn, ← Complex.real_smul, hu, hk0]
  -- the pulled height turns there as the star function does
  obtain ⟨v, hv, hv'⟩ := h.crossing (Circle.exp s) w hw hwρ hk0
  have hpd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (pullHeight W P Φ) (W.tube (Circle.exp s, w)) :=
    (h.contMDiffOn_pullHeight.contMDiffAt
      ((Link.isClosed_sphereImage K.1).isOpen_compl.mem_nhds hxK)).mdifferentiableAt (by simp)
  have hfd : DifferentiableAt ℝ f (s, w) := by
    have h1 := hpd.comp (s, w)
      ((W.contMDiff_tube.comp contMDiff_unrollTube).mdifferentiableAt (by simp) :
        MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q : ℝ × ℂ => W.tube (Circle.exp q.1, q.2)) (s, w))
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  have hkf : k =ᶠ[𝓝 w] fun z => f (s, z) :=
    (eventually_ne_nhds hw).mono fun z hz => (pullHeight_tube hz).symm
  have hdk : ∀ z : ℂ, fderiv ℝ k w z = fderiv ℝ f (s, w) (0, z) := fun z => by
    have h1 : HasFDerivAt (fun z => f (s, z))
        ((fderiv ℝ f (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w :=
      hfd.hasFDerivAt.comp w (hasFDerivAt_prodMk_right s w)
    rw [hkf.fderiv_eq, h1.fderiv]
    rfl
  have hθ : fderiv ℝ f (s, w) (1, 0) = 0 := by
    have h1 := hfd.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, w)) s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s w))
    exact h1.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq <|
      Eventually.of_forall fun t => (pullHeight_tube hw).trans
        (((h.height_sign _ w hw hwρ).2).2 hk0))
  have hkw : fderiv ℝ k w w = 0 := by
    have h1 : HasFDerivAt k (fderiv ℝ k w) w :=
      ((hkf.differentiableAt_iff).2 (hfd.comp w (hasFDerivAt_prodMk_right s w).differentiableAt)
        ).hasFDerivAt
    have h2 := h1.comp_hasDerivAt_of_eq (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).smul_const w) (by simp)
    have h3 : (k ∘ fun t : ℝ => t • w) =ᶠ[𝓝 1] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ),
        (continuous_id.smul continuous_const).norm.continuousAt.eventually_lt_const
          (show ‖(1 : ℝ) • w‖ < ρ by simpa using hwρ)] with t ht htρ
      refine ((h.height_sign _ _ (smul_ne_zero ht.ne' hw) htρ).2).2 ?_
      rw [Complex.real_smul, starFunction_mul m points ht, hk0]
    simpa using h2.unique ((hasDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq h3)
  have hturn := fderiv_starFunction_turn (k := k) h0 hw hkw hv hv'
  -- the speed of turning is the same along the ray
  have hscale : fderiv ℝ (starFunction m points) w (Complex.I * w) =
      fderiv ℝ (starFunction m points) u (Complex.I * u) := by
    conv_lhs => rw [← hu, mul_smul_comm]
    exact fderiv_starFunction_mul h0 (Circle.coe_ne_zero u) hn _
  rw [hscale] at hturn
  have hfu : σ * fderiv ℝ (starFunction m points) u (Complex.I * u) ≠ 0 :=
    mul_ne_zero hσ fun e' => by simp [e'] at hturn
  have hβs := hsign u ((Set.Finite.mem_toFinset _).2 hu0) hfu ‖w‖
    ⟨hn, hwρ.trans_le h.radius_le⟩
  rw [← Complex.real_smul, hu] at hβs
  -- the speed of the field
  obtain ⟨c, hcV⟩ := exists_coord_tube W.seifert.1.isLocalDiffeomorph (s, w) (X _)
  have hc2 : c.2 = β w • (Complex.I * w) := (mfderiv_discCoord_eq hcV).symm.trans hc
  rw [hcV _ hpd, show c = c.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), c.2) by simp, map_add, map_smul]
  show 0 < σ * (c.1 • fderiv ℝ f (s, w) (1, 0) + fderiv ℝ f (s, w) (0, c.2))
  rw [hθ, smul_zero, zero_add, ← hdk, hc2, map_smul, smul_eq_mul]
  set D := fderiv ℝ (starFunction m points) u (Complex.I * u)
  nlinarith [mul_pos hβs hturn, mul_self_nonneg D]

variable {n : ℕ} {t : ℕ → ℝ}

/-- **A drop of a level in a slab.** What it moves from the side where the pulled height times the
sign is not positive it moves to where that is negative. -/
theorem exists_levelDrop {σ a b : ℝ} (hσ : W.Allows σ a b) (hab : a ≤ b)
    (hslab : IsMonotoneSlab levelHeight P.height σ a b) :
    ∃ d : LevelDrop K {x | pullHeight W P Φ x = 0} a b, ∀ x ∉ K.1.sphereImage,
      σ * pullHeight W P Φ x ≤ 0 → d.toDiffeomorph x = x ∨
        σ * pullHeight W P Φ (d.toDiffeomorph x) < 0 := by
  have hσ0 : σ ≠ 0 := fun h0 => by simpa [h0] using hσ.1
  obtain ⟨ha, -⟩ := hσ.2.1 (left_mem_Icc.2 hab)
  obtain ⟨-, hb⟩ := hσ.2.1 (right_mem_Icc.2 hab)
  have hlo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < W.low + 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < W.low + 1 by linarith [W.neg_one_lt_low]))
  have hhi : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 - W.high :=
    nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 - W.high by linarith [W.high_lt_one]))
  obtain ⟨δ, ⟨⟨hδs, hδc⟩, hδl, hδh⟩, hδ : 0 < δ⟩ :=
    ((((h.eventually_isMonotoneSlab_pullHeight hσ hab hslab).and W.eventually_core_crosses).and
      (hlo.and hhi)).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨r, O, X, hr, hO, hrO, -, hX, hXO⟩ := h.exists_collarField (a := a - δ) (b := b + δ) hσ0
    fun u hu => hδc u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hemb := W.seifert.1.isOpenEmbedding
  set C := W.tube '' (univ ×ˢ closedBall 0 r)
  have hC : IsClosed C :=
    ((isCompact_univ.prod (isCompact_closedBall 0 r)).image hemb.continuous).isClosed
  have hKC : K.1.sphereImage ⊆ C := fun x hx => by
    obtain ⟨θ, rfl⟩ := W.seifert.1.range_core.symm.subset hx
    exact ⟨(θ, 0), ⟨mem_univ _, mem_closedBall_self hr.le⟩, rfl⟩
  obtain ⟨v, hv, hvz, hvg, hvC⟩ := hδs.exists_field
    PropertyR.SurgerySphere.contMDiff_sphereHeight
    (fun x hx => PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero fun hx' => by
      nlinarith [hx.1, hx.2])
    hC (h.contMDiffOn_pullHeight.mono (compl_subset_compl.2 hKC)) hO hrO hX
    (fun x hx _ => (hXO x hx).1)
    fun x hx hxC hg _ => (hXO x hx).2.2 (fun hK => hxC (hKC hK)) hg
  set B := W.tube '' (univ ×ˢ ball 0 r)
  have hBr : B ⊆ range W.tube := image_subset_range _ _
  refine exists_levelDrop_of_field (g := pullHeight W P Φ) (W := B) (a := a - δ) (b := b + δ)
    (q := fun x => ‖discCoord W x‖ ^ 2) hv hvz (hemb.isOpenMap _ (isOpen_univ.prod isOpen_ball))
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx hz => ?_)
    h.contMDiffOn_pullHeight (fun x hxK hg hz => ?_) hσ0
    (fun x hx => ⟨hx, fun hK => by simp [pullHeight_of_mem hK] at hx⟩) (by linarith) hab
    (by linarith)
  · obtain ⟨θ, rfl⟩ := W.seifert.1.range_core.symm.subset hx
    exact ⟨(θ, 0), ⟨mem_univ _, mem_ball_self hr⟩, rfl⟩
  · exact ((contDiff_norm_sq ℝ).contMDiff.contMDiffAt.comp x
      (contMDiffAt_discCoord (hBr hx))).contMDiffWithinAt
  · obtain ⟨⟨θ, w⟩, -, rfl⟩ := hx
    rw [discCoord_tube, tube_mem_knot_iff, sq_eq_zero_iff, norm_eq_zero]
  · have hxC : x ∈ C := image_mono (prod_mono subset_rfl ball_subset_closedBall) hx
    rw [hvC x hxC hz]
    exact (hXO x (hrO ⟨hxC, hz⟩)).2.1
  · by_cases hxC : x ∈ C
    · rw [hvC x hxC hz]
      exact (hXO x (hrO ⟨hxC, hz⟩)).2.2 hxK hg
    · exact hvg x hxC hg hz

/-- **Some middle level has no disc in the pushed edge.** -/
theorem exists_forall_notMem_levelDiscs (hch : IsLevelChain W P n t) (hK : IsThin K)
    (hunk : ¬ IsUnknotInSphere K.1.sphereImage) (hpoints : (points : Set ℂ) ⊆ W.tips)
    (𝒟 : LevelDiscs K {x | pullHeight W P Φ x = 0}) :
    ∃ i ≤ n, ∀ D, D ∉ 𝒟.discs (t i) := by
  obtain ⟨p, hp⟩ := h.nonempty
  refine hch.exists_forall_not_mem_levelDiscs hK hunk 𝒟 (g := pullHeight W P Φ) subset_rfl
    (hpoints hp) (fun θ s hs => ?_) (fun i hi => ?_) ?_ ?_
  · rw [pullHeight_tube (smul_ne_zero hs.1.ne' (h.norm_points p hp).1)]
    exact h.pos_segment θ p hp s hs
  · obtain ⟨σ, hσ, hslab⟩ := hch.slab i hi
    have h1 := hch.mem_Ioo hi.le
    have h2 := hch.mem_Ioo (show i + 1 ≤ n by omega)
    obtain ⟨d, -⟩ := h.exists_levelDrop ⟨hσ, Icc_subset_Icc (W.low_lt_bottom.trans h1.1).le
      (h2.2.trans W.top_lt_high).le, .inl h2.2.le, .inl h1.1.le⟩ (hch.lt_succ i hi).le hslab
    exact ⟨d⟩
  · have h0 := hch.mem_Ioo (Nat.zero_le n)
    obtain ⟨d, hd⟩ := h.exists_levelDrop ⟨one_pow 2, Icc_subset_Icc le_rfl
      (h0.2.trans W.top_lt_high).le, .inl h0.2.le, .inr rfl⟩
      (W.low_lt_bottom.trans h0.1).le hch.slab_low
    refine ⟨d, fun x (hx : pullHeight W P Φ x = 0) => ?_⟩
    rcases hd x (fun hK' => by simp [pullHeight_of_mem hK'] at hx) (by simp [hx]) with e' | e'
    · rw [e', hx]
    · linarith
  · have hn := hch.mem_Ioo le_rfl
    obtain ⟨d, hd⟩ := h.exists_levelDrop ⟨neg_one_sq, Icc_subset_Icc
      (W.low_lt_bottom.trans hn.1).le le_rfl, .inr rfl, .inl hn.1.le⟩
      (hn.2.trans W.top_lt_high).le hch.slab_high
    refine ⟨d, fun x hxK hx => ?_⟩
    rcases hd x hxK (by linarith) with e' | e'
    · rwa [e']
    · linarith

end Canon.Sutured.IsWindowPush

end
