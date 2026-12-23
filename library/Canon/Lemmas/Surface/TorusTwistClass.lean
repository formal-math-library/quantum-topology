/-
Dehn twists of the torus about the circle `Circle × {1}`: the action on the classes of loops.
-/
import Canon.Lemmas.Topology.AnnulusInTorus
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.TorusCover
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Surface.MappingClassExamples

/-!
# Twists of the torus along an oriented annulus

Let `e` be a smooth injective map of the closed annulus `Circle × [0, 1]` into the torus
`Circle × Circle` which preserves orientation and carries the core circle `Circle × {1 / 2}`
onto the circle `Circle × {1}`; the annulus has the product of the counterclockwise orientation
of the circle and the increasing orientation of the segment, the torus its product orientation.
Let `f` be a self-map of the torus which is the identity outside the image of `e` and, read
through `e`, the twist of the annulus by `n` turns.  Then `f` carries a loop of class `(a, b)`
to a loop of class `(a + n * b, b)`: on the classes of loops it acts by the matrix with rows
`(1, n)` and `(0, 1)`, whatever the annulus.

The topological part of the computation is `Torus.loopClass_comp_of_twist`, which gives the
class `(a + n * δ * ε * b, b)` with two signs: the degree `δ` of the core circle onto
`Circle × {1}`, and the side `ε` of this circle on which the upper half of the annulus lies.
This file shows that the two signs agree when the annulus is positively oriented: in the chart
of the annulus by the plane the differential of `e` at a point of the core is triangular, with
diagonal entries of the signs `δ` and `ε`, and its determinant is positive.

## Main results

* `Torus.exists_hasDerivAt_mul_pos`: the sign lemma, at a point of the core.
* `Torus.loopClass_comp_of_oriented_twist`: the action on the classes of loops.
* `Torus.modHom_eq_of_oriented_twist`, `Torus.modHom_eq_twistMatrix_of_oriented_twist`: a
  mapping class of the torus represented by such a twist is the class of the matrix with rows
  `(1, n)` and `(0, 1)`; for one turn, of the matrix `Torus.twistMatrix`.
-/

open Set Topology unitInterval Module
open scoped Manifold ContDiff
open Surface Surface.AnnulusTwist

noncomputable section

namespace Manifold

section Lift

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H₁ : Type*} [TopologicalSpace H₁]
  {H₂ : Type*} [TopologicalSpace H₂]
  {H₃ : Type*} [TopologicalSpace H₃]
  {IM : ModelWithCorners 𝕜 E H₁} {JN : ModelWithCorners 𝕜 F H₂}
  {KP : ModelWithCorners 𝕜 F' H₃}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₃ P] {n : WithTop ℕ∞}

end Lift

section Plane

/-- A map of the plane which is differentiable as a map of the product of two lines is
differentiable. -/
theorem differentiableAt_of_mdifferentiableAt_plane {G : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (h : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) G p) :
    DifferentiableAt ℝ G p := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact mdifferentiableAt_iff_differentiableAt.1 h

/-- A continuous linear self-map of the plane in terms of its four entries. -/
theorem plane_linear_eq (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    D = ((D (1, 0)).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (D (0, 1)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((D (1, 0)).2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (D (0, 1)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  ext <;> simp [mul_comm]

/-- A map of the plane which preserves the orientation of the plane at a point has there a
derivative with positive determinant: the product of the diagonal entries exceeds the product of
the other two. -/
theorem Orientation.det_pos_of_preservesAt_plane
    {L : Orientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ)}
    {w : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))} (hL : ∀ q, L.toFun q = w)
    {G : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} {D : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hG : HasFDerivAt G D p)
    (h : L.PreservesAt L G p) :
    0 < (D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2 := by
  have hdet : LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      (D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2 := by
    conv_lhs => rw [plane_linear_eq D]
    exact det_plane_linear _ _ _ _
  rw [← hdet]
  rcases lt_trichotomy (LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) 0 with hlt | heq | hgt
  · exact absurd (Orientation.preservesAt_neg_plane_of_det_neg (hL p) (hL (G p)) hG hlt) h.not_neg
  · exfalso
    obtain ⟨A, hA, -⟩ := h
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero heq).ne'
    have h1 := hA v
    rw [(hasMFDerivAt_plane hG).mfderiv] at h1
    have h2 : A v = 0 := h1.trans (LinearMap.mem_ker.1 hv)
    exact hv0 (A.map_eq_zero_iff.1 h2)
  · exact hgt

end Plane

end Manifold

namespace Torus

open Manifold

variable {e : Circle × Icc (0 : ℝ) 1 → Circle × Circle}

/-- The chart of the annulus `Circle × [0, 1]` by the plane. -/
def annulusCover : ℝ × ℝ → Circle × Icc (0 : ℝ) 1 :=
  Prod.map Circle.exp (Set.projIcc (0 : ℝ) 1 zero_le_one)

/-- The projection of the real line onto `[0, 1]` fixes the middle point. -/
theorem projIcc_half : Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2) = half :=
  Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩

/-- The chart of the annulus on the line of height `1 / 2`, which covers the core circle. -/
theorem annulusCover_half (x : ℝ) : annulusCover (x, 1 / 2) = (Circle.exp x, half) :=
  Prod.ext rfl projIcc_half

/-- The chart of the annulus carries `(0, 1 / 2)` to the point `(1, 1 / 2)` of the core. -/
theorem annulusCover_zero_half : annulusCover (0, 1 / 2) = (1, half) := by
  rw [annulusCover_half, Circle.exp_zero]

/-- The chart of the annulus on the vertical line through the origin. -/
theorem annulusCover_zero (t : ℝ) :
    annulusCover (0, t) = (1, Set.projIcc (0 : ℝ) 1 zero_le_one t) :=
  Prod.ext Circle.exp_zero rfl

/-- The chart of the annulus by the plane is continuously differentiable at the point
`(0, 1 / 2)`. -/
theorem contMDiffAt_annulusCover :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) 1 annulusCover (0, 1 / 2) :=
  ContMDiffAt.prodMap (contMDiff_circleExp.contMDiffAt)
    ((contMDiffOn_projIcc (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩).contMDiffAt
      (Icc_mem_nhds (by norm_num) (by norm_num)))

/-- The chart of the annulus by the plane preserves orientation at the point `(0, 1 / 2)`, for
the product of the counterclockwise orientation of the circle and the increasing orientation of
the segment. -/
theorem preservesAt_annulusCover :
    (lineOrientation.prod lineOrientation).PreservesAt
      (circleOrientation.prod (Orientation.icc 0 1)) annulusCover (0, 1 / 2) :=
  Orientation.PreservesAt.prodMap (preserves_circleExp 0)
    (Orientation.preservesAt_projIcc (by norm_num) (by norm_num))
    (mdifferentiableAt_circleExp 0)
    (((contMDiffOn_projIcc (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩).contMDiffAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).mdifferentiableAt one_ne_zero)

/-- The sign of an oriented annulus around the circle `Circle × {1}` of the torus.  Let `e` map
the core circle of the annulus into `Circle × {1}`, be differentiable and preserve orientation
at the point `(1, 1/2)` of the core.  Let `X` lift the first coordinate of `e` along the core
and `V` lift the second coordinate of `e` along the segment through this point.  Then `X` and
`V` are differentiable at the point and the product of their derivatives is positive. -/
theorem exists_hasDerivAt_mul_pos
    (hsm : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) 1 e (1, half))
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).PreservesAt torusOrientation e (1, half))
    (hcore : ∀ z, (e (z, half)).2 = 1)
    {X V : ℝ → ℝ} (hXc : ContinuousAt X 0)
    (hX : ∀ x, Circle.exp (X x) = (e (Circle.exp x, half)).1)
    (hVc : ContinuousAt V (1 / 2))
    (hV : ∀ t, Circle.exp (V t) = (e (1, Set.projIcc (0 : ℝ) 1 zero_le_one t)).2) :
    ∃ a d : ℝ, HasDerivAt X a 0 ∧ HasDerivAt V d (1 / 2) ∧ 0 < a * d := by
  have hj₁ := isLocalDiffeomorph_circleExp (n := 1) (X 0)
  have hj₂ := isLocalDiffeomorph_circleExp (n := 1) (V (1 / 2))
  let G : ℝ × ℝ → ℝ × ℝ := fun q =>
    (hj₁.localInverse (e (annulusCover q)).1, hj₂.localInverse (e (annulusCover q)).2)
  have hec : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) 1 (e ∘ annulusCover)
      (0, 1 / 2) :=
    ContMDiffAt.comp _ (by rw [annulusCover_zero_half]; exact hsm) contMDiffAt_annulusCover
  have hexp0 : Circle.exp (X 0) = (e (annulusCover (0, 1 / 2))).1 := by
    rw [annulusCover_zero_half, hX 0, Circle.exp_zero]
  have hexp1 : Circle.exp (V (1 / 2)) = (e (annulusCover (0, 1 / 2))).2 := by
    rw [annulusCover_zero_half, hV, projIcc_half]
  have hG₁ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
      (fun q => hj₁.localInverse (e (annulusCover q)).1) (0, 1 / 2) :=
    ContMDiffAt.comp (f := fun q => (e (annulusCover q)).1) _
      (by rw [← hexp0]; exact hj₁.localInverse_contMDiffAt) (contMDiffAt_fst.comp _ hec)
  have hG₂ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
      (fun q => hj₂.localInverse (e (annulusCover q)).2) (0, 1 / 2) :=
    ContMDiffAt.comp (f := fun q => (e (annulusCover q)).2) _
      (by rw [← hexp1]; exact hj₂.localInverse_contMDiffAt) (contMDiffAt_snd.comp _ hec)
  have hGd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) G (0, 1 / 2) :=
    (hG₁.prodMk hG₂).mdifferentiableAt one_ne_zero
  have hGD : HasFDerivAt G (fderiv ℝ G (0, 1 / 2)) (0, 1 / 2) :=
    (differentiableAt_of_mdifferentiableAt_plane hGd).hasFDerivAt
  -- the covering of the torus composed with `G` is `e` in the chart of the annulus
  have hev : (Prod.map Circle.exp Circle.exp ∘ G) =ᶠ[𝓝 (0, 1 / 2)] e ∘ annulusCover := by
    have hcont : ContinuousAt (e ∘ annulusCover) (0, 1 / 2) := hec.continuousAt
    have h1 : ∀ᶠ q in 𝓝 ((0, 1 / 2) : ℝ × ℝ), (e (annulusCover q)).1 ∈ hj₁.localInverse.source :=
      (continuousAt_fst.comp hcont).preimage_mem_nhds
        (hj₁.localInverse.open_source.mem_nhds (by
          change (e (annulusCover (0, 1 / 2))).1 ∈ _
          rw [← hexp0]
          exact hj₁.localInverse_mem_source))
    have h2 : ∀ᶠ q in 𝓝 ((0, 1 / 2) : ℝ × ℝ), (e (annulusCover q)).2 ∈ hj₂.localInverse.source :=
      (continuousAt_snd.comp hcont).preimage_mem_nhds
        (hj₂.localInverse.open_source.mem_nhds (by
          change (e (annulusCover (0, 1 / 2))).2 ∈ _
          rw [← hexp1]
          exact hj₂.localInverse_mem_source))
    filter_upwards [h1, h2] with q hq1 hq2
    exact Prod.ext (hj₁.localInverse_right_inv hq1) (hj₂.localInverse_right_inv hq2)
  -- so `G` preserves the orientation of the plane at the point
  have hpe : (lineOrientation.prod lineOrientation).PreservesAt torusOrientation
      (e ∘ annulusCover) (0, 1 / 2) :=
    Orientation.PreservesAt.comp (by rw [annulusCover_zero_half]; exact hor)
      preservesAt_annulusCover
      (by rw [annulusCover_zero_half]; exact hsm.mdifferentiableAt one_ne_zero)
      (contMDiffAt_annulusCover.mdifferentiableAt one_ne_zero)
  have hpG : (lineOrientation.prod lineOrientation).PreservesAt
      (lineOrientation.prod lineOrientation) G (0, 1 / 2) :=
    Orientation.PreservesAt.of_comp_left (g := Prod.map Circle.exp Circle.exp)
      (preserves_torusCover (G (0, 1 / 2))) (hpe.congr_of_eventuallyEq hev.symm)
      (mdifferentiableAt_torusCover (G (0, 1 / 2))) hGd
  have hdet := Orientation.det_pos_of_preservesAt_plane
    (w := _root_.Orientation.prod
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (fun _ => rfl) hGD hpG
  -- the derivatives along the core and along the segment
  have hκ₁ : HasDerivAt (fun x : ℝ => ((x, 1 / 2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ))
  have hκ₂ : HasDerivAt (fun t : ℝ => ((0, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) (1 / 2) :=
    (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (1 / 2 : ℝ))
  have hGκ₁ : HasDerivAt (fun x : ℝ => G (x, 1 / 2)) (fderiv ℝ G (0, 1 / 2) (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by exact hGD) hκ₁
  have hGκ₂ : HasDerivAt (fun t : ℝ => G (0, t)) (fderiv ℝ G (0, 1 / 2) (0, 1)) (1 / 2) :=
    HasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) (by exact hGD) hκ₂
  have ha : HasDerivAt (fun x : ℝ => (G (x, 1 / 2)).1) (fderiv ℝ G (0, 1 / 2) (1, 0)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hGκ₁
  have hc : HasDerivAt (fun x : ℝ => (G (x, 1 / 2)).2) (fderiv ℝ G (0, 1 / 2) (1, 0)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hGκ₁
  have hd : HasDerivAt (fun t : ℝ => (G (0, t)).2) (fderiv ℝ G (0, 1 / 2) (0, 1)).2 (1 / 2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) hGκ₂
  have hc0 : (fderiv ℝ G (0, 1 / 2) (1, 0)).2 = 0 := by
    have hconst : (fun x : ℝ => (G (x, 1 / 2)).2) = fun _ => hj₂.localInverse 1 := by
      funext x
      change hj₂.localInverse (e (annulusCover (x, 1 / 2))).2 = _
      rw [annulusCover_half, hcore]
    rw [hconst] at hc
    exact hc.unique (hasDerivAt_const (0 : ℝ) _)
  have hXe : X =ᶠ[𝓝 0] fun x : ℝ => (G (x, 1 / 2)).1 := by
    have ht : ∀ᶠ x in 𝓝 (0 : ℝ), X x ∈ hj₁.localInverse.target :=
      hXc (hj₁.localInverse.open_target.mem_nhds hj₁.localInverse_mem_target)
    filter_upwards [ht] with x hx
    change X x = hj₁.localInverse (e (annulusCover (x, 1 / 2))).1
    rw [annulusCover_half, ← hX, hj₁.localInverse_left_inv hx]
  have hVe : V =ᶠ[𝓝 (1 / 2)] fun t : ℝ => (G (0, t)).2 := by
    have ht : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), V t ∈ hj₂.localInverse.target :=
      hVc (hj₂.localInverse.open_target.mem_nhds hj₂.localInverse_mem_target)
    filter_upwards [ht] with t ht
    change V t = hj₂.localInverse (e (annulusCover (0, t))).2
    rw [annulusCover_zero, ← hV, hj₂.localInverse_left_inv ht]
  refine ⟨_, _, ha.congr_of_eventuallyEq hXe, hd.congr_of_eventuallyEq hVe, ?_⟩
  rw [hc0, mul_zero, sub_zero] at hdet
  exact hdet

/-- A smooth map of the annulus into the torus whose differential is bijective at every point
maps the open middle third of the annulus onto an open set. -/
theorem isOpen_image_middle (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) e p)) :
    IsOpen (e '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  have hint : ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint p :=
    ((Surface.EssentialCurve.annulus_mem_interior_diff_empty_iff p).2
      ⟨by linarith [hp.1], by linarith [hp.2]⟩).1
  obtain ⟨Φ, hΦ, hEq⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hint
    (Filter.Eventually.of_forall fun y => hsm y) (hbij p)
  have hM : IsOpen {p : Circle × Icc (0 : ℝ) 1 | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3} :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hopen := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Φ.open_source.inter hM) inter_subset_left
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨p, ⟨hΦ, hp⟩, (hEq hΦ).symm⟩) ?_
  rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
  exact ⟨q, hq2, hEq hq1⟩

/-- A continuous real function on the segment which does not vanish and is positive at `0` is
positive at `1`. -/
theorem pos_of_path {φ : I → ℝ} (hφ : Continuous φ) (h0 : ∀ s, φ s ≠ 0) (hpos : 0 < φ 0) :
    0 < φ 1 := by
  by_contra h
  have h1 : φ 1 < 0 := lt_of_le_of_ne (not_lt.1 h) (h0 1)
  obtain ⟨s, hs⟩ := intermediate_value_univ (1 : I) 0 hφ
    (show (0 : ℝ) ∈ Icc (φ 1) (φ 0) from ⟨h1.le, hpos.le⟩)
  exact h0 s hs

/-- A point of the segment between two heights above the middle is not the middle. -/
theorem seg_ne_half_of_gt {a b : Icc (0 : ℝ) 1} (ha : 1 / 2 < (a : ℝ)) (hb : 1 / 2 < (b : ℝ))
    (s : I) : seg a b s ≠ half := by
  intro hs
  have h6 : (1 - (s : ℝ)) * a + s * b = 1 / 2 := congrArg (fun u : Icc (0 : ℝ) 1 => (u : ℝ)) hs
  rcases lt_or_eq_of_le s.2.2 with hlt | heq
  · have h1 := mul_pos (sub_pos.2 hlt) (sub_pos.2 ha)
    have h2 := mul_nonneg s.2.1 (sub_pos.2 hb).le
    nlinarith
  · rw [heq] at h6
    linarith

/-- A point of the segment between two heights below the middle is not the middle. -/
theorem seg_ne_half_of_lt {a b : Icc (0 : ℝ) 1} (ha : (a : ℝ) < 1 / 2) (hb : (b : ℝ) < 1 / 2)
    (s : I) : seg a b s ≠ half := by
  intro hs
  have h6 : (1 - (s : ℝ)) * a + s * b = 1 / 2 := congrArg (fun u : Icc (0 : ℝ) 1 => (u : ℝ)) hs
  rcases lt_or_eq_of_le s.2.2 with hlt | heq
  · have h1 := mul_pos (sub_pos.2 hlt) (sub_pos.2 ha)
    have h2 := mul_nonneg s.2.1 (sub_pos.2 hb).le
    nlinarith
  · rw [heq] at h6
    linarith

/-- Let `Y` be a real function on the annulus which vanishes only on the core circle.  If
`c * Y` is positive at a point `(1, t₁)`, it is positive at every point `p` on the same side of
the core. -/
theorem mul_pos_of_seg {Y : C(Circle × Icc (0 : ℝ) 1, ℝ)} (hY : ∀ p, Y p = 0 → p.2 = half)
    {c : ℝ} (hc : c ≠ 0) {t₁ : Icc (0 : ℝ) 1} (p : Circle × Icc (0 : ℝ) 1)
    (hseg : ∀ s : I, seg t₁ p.2 s ≠ half) (h1 : 0 < c * Y (1, t₁)) : 0 < c * Y p := by
  have hp2 : p.2 ≠ half := by simpa using hseg 1
  have hne : ∀ q : Circle × Icc (0 : ℝ) 1, q.2 ≠ half → c * Y q ≠ 0 := fun q hq =>
    mul_ne_zero hc fun h => hq (hY q h)
  have step1 : 0 < c * Y (1, p.2) := by
    have := pos_of_path (φ := fun s => c * Y (1, seg t₁ p.2 s))
      (continuous_const.mul (Y.continuous.comp (continuous_const.prodMk
        (Continuous.seg continuous_const continuous_const continuous_id))))
      (fun s => hne _ (hseg s)) (by simpa using h1)
    simpa using this
  obtain ⟨x, hx⟩ := Circle.exp_surjective p.1
  have := pos_of_path (φ := fun s => c * Y (Circle.exp ((s : ℝ) * x), p.2))
    (by fun_prop) (fun s => hne _ hp2) (by simpa using step1)
  simpa [hx] using this

/-- **The action of a twist of the torus on the classes of loops.**  Let `e` be a smooth
injective map of the annulus `Circle × [0, 1]` into the torus which preserves orientation and
carries the core circle onto the circle `Circle × {1}`.  A continuous self-map `f` of the torus
which is the twist by `n` turns in this annulus and the identity outside carries a loop of class
`(a, b)` to a loop of class `(a + n * b, b)`. -/
theorem loopClass_comp_of_oriented_twist
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e) (hinj : Function.Injective e)
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).Preserves torusOrientation e)
    (hc : e '' {p | (p.2 : ℝ) = 1 / 2} = range loopFst)
    {f : C(Circle × Circle, Circle × Circle)} {n : ℤ}
    (hf : ∀ p, f (e p) = e (twist n p)) (hf' : ∀ x, x ∉ range e → f x = x)
    (γ : C(Circle, Circle × Circle)) :
    loopClass (f.comp γ) = ![loopClass γ 0 + n * loopClass γ 1, loopClass γ 1] := by
  let eC : C(Circle × Icc (0 : ℝ) 1, Circle × Circle) := ⟨e, hsm.continuous⟩
  have hcore : ∀ p, (eC p).2 = 1 ↔ p.2 = half := by
    intro p
    constructor
    · intro h
      have h1 : e p ∈ range loopFst := ⟨(e p).1, Prod.ext rfl h.symm⟩
      rw [← hc] at h1
      obtain ⟨q, hq, hqp⟩ := h1
      have := hinj hqp
      subst this
      exact Subtype.ext hq
    · intro h
      have h1 : e p ∈ e '' {p | (p.2 : ℝ) = 1 / 2} := ⟨p, by rw [mem_ofPred_eq, h]; rfl, rfl⟩
      rw [hc] at h1
      obtain ⟨z, hz⟩ := h1
      change (e p).2 = 1
      rw [← hz]
      rfl
  have hsurj : ∀ x : Circle × Circle, x.2 = 1 → x ∈ range eC := by
    intro x hx
    have h1 : x ∈ range loopFst := ⟨x.1, Prod.ext rfl hx.symm⟩
    rw [← hc] at h1
    exact image_subset_range _ _ h1
  have hopen : IsOpen (eC '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}) :=
    isOpen_image_middle (e := e) hsm fun p => by
      obtain ⟨A, hA, -⟩ := hor p
      have : ⇑(mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) e p) = ⇑A :=
        funext fun v => (hA v).symm
      rw [this]
      exact A.bijective
  obtain ⟨Y, hY', hY0⟩ := exists_lift_of_core ⟨fun p => (eC p).2, by fun_prop⟩
    (fun z => (hcore (z, half)).2 rfl)
  have hY : ∀ p, Circle.exp (Y p) = (eC p).2 := hY'
  have hYne : ∀ p, Y p = 0 → p.2 = half := fun p hp =>
    (hcore p).1 (by rw [← hY p, hp, Circle.exp_zero])
  let g₁ : C(Circle × Icc (0 : ℝ) 1, Circle) := ⟨fun p => (eC p).1, by fun_prop⟩
  obtain ⟨X, hX⟩ := Circle.exists_lift (slice g₁ half)
  obtain ⟨a, d, ha, hd, had⟩ := exists_hasDerivAt_mul_pos (e := e)
    ((hsm (1, half)).of_le (by simp)) (hor (1, half)) (fun z => (hcore (z, half)).2 rfl)
    X.continuous.continuousAt (fun x => hX x)
    (V := fun t => Y (1, Set.projIcc (0 : ℝ) 1 zero_le_one t))
    (Continuous.continuousAt (by fun_prop)) (fun t => hY _)
  -- the core map is a homeomorphism of the circle, so its degree is `1` or `-1`
  have hσinj : Function.Injective (slice g₁ half) := by
    intro z z' h
    have h2 : e (z, half) = e (z', half) :=
      Prod.ext h (((hcore (z, half)).2 rfl).trans ((hcore (z', half)).2 rfl).symm)
    exact (Prod.ext_iff.1 (hinj h2)).1
  have hσsurj : Function.Surjective (slice g₁ half) := by
    intro w
    obtain ⟨p, hp⟩ := hsurj (w, 1) rfl
    have hp2 : p.2 = half := (hcore p).1 (by rw [hp])
    refine ⟨p.1, ?_⟩
    change (e (p.1, half)).1 = w
    rw [← hp2]
    exact congrArg Prod.fst hp
  have hδ1 : Circle.degree (slice g₁ half) = 1 ∨ Circle.degree (slice g₁ half) = -1 :=
    Circle.degree_homeomorph ((slice g₁ half).continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ ⟨hσinj, hσsurj⟩))
  set δ : ℤ := Circle.degree (slice g₁ half) with hδ
  -- the lift of the core map is strictly monotone, in the direction of the degree
  have hXinj : Function.Injective X := by
    intro x x' h
    have h1 : slice g₁ half (Circle.exp x) = slice g₁ half (Circle.exp x') := by
      rw [← hX, ← hX, h]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hσinj h1)
    have h2 := Circle.lift_add_int_mul X.continuous hX x' k
    rw [← hk, h] at h2
    have h3 : (k : ℝ) * δ = 0 := by
      have : (k : ℝ) * δ * (2 * Real.pi) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne'
    have hk0 : k = 0 := by
      have h4 : k * δ = 0 := by exact_mod_cast h3
      rcases hδ1 with h | h <;> rw [h] at h4 <;> simpa using h4
    rw [hk, hk0]
    simp
  have h2π := Circle.lift_add_two_pi X.continuous hX 0
  have hδd : 0 < (δ : ℝ) * d := by
    rcases X.continuous.strictMono_of_inj hXinj with hmono | hanti
    · have h1 : 0 ≤ a := by
        rw [← ha.deriv]
        exact hmono.monotone.deriv_nonneg
      have h3 : X 0 < X (0 + 2 * Real.pi) := hmono (by linarith [Real.two_pi_pos])
      have h4 : (0 : ℝ) < δ := by
        by_contra hcon
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) Real.two_pi_pos.le
        linarith
      have hδ' : δ = 1 := by
        rcases hδ1 with h | h
        · exact h
        · rw [h] at h4
          norm_num at h4
      have ha' : 0 < a := lt_of_le_of_ne h1 fun h => by
        rw [← h, zero_mul] at had
        exact lt_irrefl _ had
      rw [hδ']
      simpa using (pos_iff_pos_of_mul_pos had).1 ha'
    · have h1 : a ≤ 0 := by
        rw [← ha.deriv]
        exact hanti.antitone.deriv_nonpos
      have h3 : X (0 + 2 * Real.pi) < X 0 := hanti (by linarith [Real.two_pi_pos])
      have h4 : (δ : ℝ) < 0 := by
        by_contra hcon
        have := mul_nonneg (not_lt.1 hcon) Real.two_pi_pos.le
        linarith
      have hδ' : δ = -1 := by
        rcases hδ1 with h | h
        · rw [h] at h4
          norm_num at h4
        · exact h
      have ha' : a < 0 := lt_of_le_of_ne h1 fun h => by
        rw [h, zero_mul] at had
        exact lt_irrefl _ had
      have hd' : d < 0 := by
        by_contra hcon
        have := mul_nonpos_of_nonpos_of_nonneg h1 (not_lt.1 hcon)
        linarith
      rw [hδ']
      push_cast
      linarith
  -- the sign of `Y` on the two sides of the core, near the point `(1, 1/2)`
  have hV0 : Y (1, Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2)) = 0 := by rw [projIcc_half, hY0]
  have hev : ∀ᶠ t in 𝓝[≠] (1 / 2 : ℝ), 0 < (δ : ℝ) *
      slope (fun t => Y (1, Set.projIcc (0 : ℝ) 1 zero_le_one t)) (1 / 2) t :=
    ((hasDerivAt_iff_tendsto_slope.1 hd).const_mul (δ : ℝ)).eventually (lt_mem_nhds hδd)
  have hδ0 : (δ : ℝ) ≠ 0 := by
    rcases hδ1 with h | h <;> rw [h] <;> norm_num
  have hpos : ∀ p : Circle × Icc (0 : ℝ) 1, 1 / 2 < (p.2 : ℝ) → 0 < (δ : ℝ) * Y p := by
    obtain ⟨t, ht, htI⟩ := ((hev.filter_mono (nhdsGT_le_nhdsNE _)).and
      (Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num))).exists
    rw [slope_def_field, hV0, sub_zero] at ht
    have ht1 : 0 < (δ : ℝ) * Y (1, ⟨t, htI.1.le.trans' (by norm_num), htI.2.le⟩) := by
      rw [Set.projIcc_of_mem _ ⟨htI.1.le.trans' (by norm_num), htI.2.le⟩] at ht
      have h5 := mul_pos ht (sub_pos.2 htI.1)
      rwa [mul_assoc, div_mul_cancel₀ _ (sub_pos.2 htI.1).ne'] at h5
    intro p hp
    exact mul_pos_of_seg hYne hδ0 p (seg_ne_half_of_gt htI.1 hp) ht1
  have hneg : ∀ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) < 1 / 2 → (δ : ℝ) * Y p < 0 := by
    obtain ⟨t, ht, htI⟩ := ((hev.filter_mono (nhdsLT_le_nhdsNE _)).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    rw [slope_def_field, hV0, sub_zero] at ht
    have ht1 : 0 < -(δ : ℝ) * Y (1, ⟨t, htI.1.le, htI.2.le.trans (by norm_num)⟩) := by
      rw [Set.projIcc_of_mem _ ⟨htI.1.le, htI.2.le.trans (by norm_num)⟩] at ht
      have h5 := mul_pos ht (sub_pos.2 htI.2)
      have h7 : (δ : ℝ) * (Y (1, ⟨t, htI.1.le, htI.2.le.trans (by norm_num)⟩) / (t - 1 / 2)) *
          (1 / 2 - t) = -(δ : ℝ) * Y (1, ⟨t, htI.1.le, htI.2.le.trans (by norm_num)⟩) := by
        have hne : t - 1 / 2 ≠ 0 := by linarith [htI.2]
        calc (δ : ℝ) * (Y (1, ⟨t, htI.1.le, htI.2.le.trans (by norm_num)⟩) / (t - 1 / 2)) *
              (1 / 2 - t)
            = -((δ : ℝ) * (Y (1, ⟨t, htI.1.le, htI.2.le.trans (by norm_num)⟩) / (t - 1 / 2) *
              (t - 1 / 2))) := by ring
          _ = -(δ : ℝ) * Y (1, ⟨t, htI.1.le, htI.2.le.trans (by norm_num)⟩) := by
            rw [div_mul_cancel₀ _ hne]
            ring
      rwa [h7] at h5
    intro p hp
    have := mul_pos_of_seg hYne (neg_ne_zero.2 hδ0) p (seg_ne_half_of_lt htI.2 hp) ht1
    linarith
  have key := loopClass_comp_of_twist (e := eC) (Y := Y) (ε := δ) hinj hopen hcore hsurj hf hf'
    hY hY0 hδ1 hpos hneg γ
  rw [key]
  have hδδ : δ * δ = 1 := by
    rcases hδ1 with h | h <;> rw [h] <;> norm_num
  congr 1
  have : n * Circle.degree (slice ⟨fun p => (eC p).1, by fun_prop⟩ half) * δ * loopClass γ 1 =
      n * (δ * δ) * loopClass γ 1 := by
    rw [hδ]
    ring
  rw [this, hδδ, mul_one]

/-- **The matrix of a twist of the torus.**  If a diffeomorphism of the torus in the mapping
class of the matrix `A` is the twist by `n` turns in a smoothly and injectively embedded,
positively oriented annulus whose core circle is `Circle × {1}`, and the identity outside the
annulus, then `A` has rows `(1, n)` and `(0, 1)`. -/
theorem modHom_eq_of_oriented_twist
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e) (hinj : Function.Injective e)
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).Preserves torusOrientation e)
    (hc : e '' {p | (p.2 : ℝ) = 1 / 2} = range loopFst)
    {f : Surface.diffeoGroup torusOrientation (∅ : Set (Circle × Circle))} {n : ℤ}
    (hf : ∀ p, (f : Circle × Circle ≃ₜ Circle × Circle) (e p) = e (twist n p))
    (hf' : ∀ x, x ∉ range e → (f : Circle × Circle ≃ₜ Circle × Circle) x = x)
    {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : (QuotientGroup.mk f : Surface.Mod torusOrientation (∅ : Set (Circle × Circle))) =
      modHom torusOrientation A) :
    A.1 = !![1, n; 0, 1] := by
  have hhom := homotopic_of_mk_eq_modHom torusOrientation hA
  have key : ∀ γ : C(Circle, Circle × Circle),
      A.1.mulVec (loopClass γ) = ![loopClass γ 0 + n * loopClass γ 1, loopClass γ 1] := by
    intro γ
    rw [← loopClass_comp_of_homotopic hhom γ]
    exact loopClass_comp_of_oriented_twist hsm hinj hor hc
      (f := ((f : Circle × Circle ≃ₜ Circle × Circle) : C(Circle × Circle, Circle × Circle)))
      hf hf' γ
  have h1 := key loopFst
  have h2 := key loopSnd
  rw [loopClass_loopFst] at h1
  rw [loopClass_loopSnd] at h2
  have h100 := congrFun h1 0
  have h110 := congrFun h1 1
  have h201 := congrFun h2 0
  have h211 := congrFun h2 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h100 h110 h201 h211
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h100, h110, h201, h211]

/-- **The matrix of the Dehn twist of the torus about `Circle × {1}`.**  If a diffeomorphism of
the torus in the mapping class of the matrix `A` is the twist by one turn in a smoothly and
injectively embedded, positively oriented annulus whose core circle is `Circle × {1}`, and the
identity outside the annulus, then `A` is the matrix with rows `(1, 1)` and `(0, 1)`. -/
theorem modHom_eq_twistMatrix_of_oriented_twist
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e) (hinj : Function.Injective e)
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).Preserves torusOrientation e)
    (hc : e '' {p | (p.2 : ℝ) = 1 / 2} = range loopFst)
    {f : Surface.diffeoGroup torusOrientation (∅ : Set (Circle × Circle))}
    (hf : ∀ p, (f : Circle × Circle ≃ₜ Circle × Circle) (e p) = e (twist 1 p))
    (hf' : ∀ x, x ∉ range e → (f : Circle × Circle ≃ₜ Circle × Circle) x = x)
    {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : (QuotientGroup.mk f : Surface.Mod torusOrientation (∅ : Set (Circle × Circle))) =
      modHom torusOrientation A) :
    A = twistMatrix := by
  refine Subtype.ext ?_
  have h := modHom_eq_of_oriented_twist (n := 1) hsm hinj hor hc
    (fun p => by rw [hf p, Int.cast_one]) hf' hA
  rw [h]
  simp [twistMatrix]

end Torus
