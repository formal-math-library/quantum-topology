/-
The inverses of the coordinates in a smooth family of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SmoothFamily
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Inverse coordinates in a smooth family

In a smooth family of pointed curves the inverse of the coordinate at each point is defined near
zero for the nearby parameters and is smooth in parameter and value; so the points move smoothly.
Along a smooth path this holds with the time as the parameter.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.eventually_coordInv`: smooth inverses.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.contMDiff_point`: smooth points.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.eventually_coordInv`: smooth inverses.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.contMDiff_point`: smooth points.
-/

noncomputable section

open BordismB Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- The coordinates at the points preserve the orientation. -/
theorem preservesAt_coord (c : PointedCurve S m) {i : PointIndex S m} {y : S.surface.carrier}
    (hy : y ∈ c.coordDomain i) :
    S.surface.orientation.PreservesAt planeOrientation (c.coord i) y :=
  c.complexStructure.preservesAt_of_mem_maximalAtlas (c.insertion.2 i).1 hy
    (((c.contMDiffOn_coord i).contMDiffAt
      ((c.insertion.coord i).open_source.mem_nhds hy)).mdifferentiableAt (by simp))

/-- A point is the value at zero of the inverse of its coordinate. -/
theorem coordInv_zero (c : PointedCurve S m) (i : PointIndex S m) :
    c.coordInv i 0 = c.point i :=
  (congrArg (c.insertion.coord i).symm (c.insertion.2 i).2.2).symm.trans
    ((c.insertion.coord i).left_inv (c.insertion.2 i).2.1)

/-- The inverse of a coordinate undoes it. -/
theorem coordInv_coord (c : PointedCurve S m) {i : PointIndex S m} {y : S.surface.carrier}
    (hy : y ∈ c.coordDomain i) : c.coordInv i (c.coord i y) = y :=
  (c.insertion.coord i).left_inv hy

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The inverses of the coordinates of a smooth family are smooth near zero.** -/
theorem IsSmoothFamily.eventually_coordInv {c : P → PointedCurve S m} (hc : IsSmoothFamily c)
    (t : P) (i : PointIndex S m) :
    ∀ᶠ a : P × ℂ in 𝓝 (t, 0), a.2 ∈ ((c a.1).insertion.coord i).target ∧
      ContMDiffAt 𝓘(ℝ, P × ℂ) (𝓡 2) ∞ (fun b : P × ℂ => (c b.1).coordInv i b.2) a := by
  obtain ⟨U, hU, hdom, hcoord⟩ := hc.2 t i
  obtain ⟨U', hU'U, hU'o, hU'c⟩ := mem_nhds_iff.1 hU
  set y₀ := (c t).point i
  let φ := extChartAt (𝓡 2) y₀
  let j : P × EuclideanSpace ℝ (Fin 2) → P × S.surface.carrier := fun a => (a.1, φ.symm a.2)
  have hj : ContMDiffOn 𝓘(ℝ, P × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, P).prod (𝓡 2)) ∞ j
      (univ ×ˢ φ.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm y₀).comp contDiff_snd.contMDiff.contMDiffOn fun a ha => ha.2)
  set O := (univ ×ˢ φ.target) ∩ j ⁻¹' U'
  have hO : IsOpen O :=
    hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_target y₀)) hU'o
  have hy₀ : φ.symm (φ y₀) = y₀ := φ.left_inv (mem_extChartAt_source y₀)
  have hmem : (t, φ y₀) ∈ O :=
    ⟨⟨trivial, mem_extChartAt_target y₀⟩, show (t, φ.symm (φ y₀)) ∈ U' by rwa [hy₀]⟩
  let g : P × EuclideanSpace ℝ (Fin 2) → ℂ := fun a => (c a.1).coord i (φ.symm a.2)
  have hg : ContDiffOn ℝ ∞ g O :=
    contMDiffOn_iff_contDiffOn.1 (hcoord.comp (hj.mono inter_subset_left) fun a ha => hU'U ha.2)
  have hgd := ((hg.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ g (t, φ y₀)
  have hpart : HasFDerivAt (fun x => g (t, x))
      (D.comp (ContinuousLinearMap.inr ℝ P (EuclideanSpace ℝ (Fin 2)))) (φ y₀) :=
    hgd.comp (φ y₀) (hasFDerivAt_prodMk_right t (φ y₀))
  have hbij : Function.Bijective fun v => D (0, v) := by
    have h := bijective_coordinateDifferential_of_preservesAt
      ((c t).preservesAt_coord (y := y₀) (hdom _ (hU'U hU'c)))
    have hev : (c t).coord i =ᶠ[𝓝 y₀] (fun x => g (t, x)) ∘ φ := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) y₀] with y hy
      exact congrArg ((c t).coord i) (φ.left_inv hy).symm
    have he : coordinateDifferential ((c t).coord i) y₀ =
        D.comp (ContinuousLinearMap.inr ℝ P (EuclideanSpace ℝ (Fin 2))) := by
      rw [coordinateDifferential, hev.mfderiv_eq,
        mfderiv_comp y₀ hpart.hasMFDerivAt.mdifferentiableAt
          (mdifferentiableAt_extChartAt (mem_chart_source _ y₀)), hpart.hasMFDerivAt.mfderiv,
        mfderiv_extChartAt_self]
      rfl
    rw [he] at h
    exact h
  let G : P × EuclideanSpace ℝ (Fin 2) → P × ℂ := fun a => (a.1, g a)
  have hGd : HasFDerivAt G ((ContinuousLinearMap.fst ℝ P _).prod D) (t, φ y₀) :=
    hasFDerivAt_fst.prodMk hgd
  have hGb : Function.Bijective ((ContinuousLinearMap.fst ℝ P _).prod D) := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      have h1 : a.1 = b.1 := h1
      refine Prod.ext h1 (sub_eq_zero.1 (hbij.1 ?_))
      show D (0, a.2 - b.2) = D (0, 0)
      rw [show ((0 : P), a.2 - b.2) = a - b from Prod.ext (sub_eq_zero.2 h1).symm rfl,
        Prod.mk_zero_zero, map_zero, map_sub]
      exact sub_eq_zero.2 h2
    · obtain ⟨v, hv⟩ := hbij.2 (b.2 - D (b.1, 0))
      refine ⟨(b.1, v), Prod.ext rfl ?_⟩
      show D (b.1, v) = b.2
      rw [show (b.1, v) = (b.1, (0 : EuclideanSpace ℝ (Fin 2))) + (0, v) by simp, map_add,
        show D (0, v) = _ from hv, add_sub_cancel]
  have hloc := isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (eventually_of_mem (hO.mem_nhds hmem) fun a ha =>
      contDiffAt_fst.prodMk (hg.contDiffAt (hO.mem_nhds ha))) hGd hGb
  have hG0 : G (t, φ y₀) = (t, 0) := by
    show (t, (c t).coord i (φ.symm (φ y₀))) = _
    rw [hy₀]
    exact congrArg (Prod.mk t) ((c t).insertion.2 i).2.2
  let H : P × ℂ → P × EuclideanSpace ℝ (Fin 2) := hloc.localInverse
  have hgood : ∀ᶠ a in 𝓝 (t, (0 : ℂ)), a ∈ hloc.localInverse.source ∧ H a ∈ O := by
    rw [← hG0]
    refine (hloc.localInverse_open_source.eventually_mem hloc.localInverse_mem_source).and
      (hloc.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds ?_)
    rw [hloc.localInverse_left_inv hloc.localInverse_mem_target]
    exact hO.mem_nhds hmem
  filter_upwards [hgood.eventually_nhds] with a ha
  have key : ∀ b, b ∈ hloc.localInverse.source ∧ H b ∈ O →
      b.2 ∈ ((c b.1).insertion.coord i).target ∧ (c b.1).coordInv i b.2 = φ.symm (H b).2 := by
    intro b ⟨hb, hbO⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hloc.localInverse_right_inv hb)
    have h1 : (H b).1 = b.1 := h1
    have h2 : (c b.1).coord i (φ.symm (H b).2) = b.2 := h1 ▸ h2
    have hd : φ.symm (H b).2 ∈ (c b.1).coordDomain i := h1 ▸ hdom _ (hU'U hbO.2)
    refine ⟨h2 ▸ ((c b.1).insertion.coord i).map_source hd, ?_⟩
    rw [← h2]
    exact (c b.1).coordInv_coord hd
  refine ⟨(key a ha.self_of_nhds).1, ?_⟩
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (ha.mono fun b hb => (key b hb).2)
  refine ((contMDiffOn_extChartAt_symm y₀).contMDiffAt
    ((isOpen_extChartAt_target y₀).mem_nhds ha.self_of_nhds.2.1.2)).comp a
    (contDiff_snd.contMDiff.contMDiffAt.comp a ?_)
  exact (hloc.contmdiffOn_localInverse).contMDiffAt
    (hloc.localInverse_open_source.mem_nhds ha.self_of_nhds.1)

/-- **The points of a smooth family move smoothly.** -/
theorem IsSmoothFamily.contMDiff_point {c : P → PointedCurve S m} (hc : IsSmoothFamily c)
    (i : PointIndex S m) : ContMDiff 𝓘(ℝ, P) (𝓡 2) ∞ fun t => (c t).point i := fun t => by
  have h := (hc.eventually_coordInv t i).self_of_nhds.2.comp t
    (f := fun s : P => (s, (0 : ℂ))) (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => ((c s).coordInv_zero i).symm)

/-- The inverses of the coordinates of a smooth path are smooth near zero. -/
theorem IsSmoothPath.eventually_coordInv {c : ℝ → PointedCurve S m} (hc : IsSmoothPath c) (t : ℝ)
    (i : PointIndex S m) :
    ∀ᶠ a : ℝ × ℂ in 𝓝 (t, 0), a.2 ∈ ((c a.1).insertion.coord i).target ∧
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 2) ∞ (fun b : ℝ × ℂ => (c b.1).coordInv i b.2) a :=
  (isSmoothFamily_iff_isSmoothPath.2 hc).eventually_coordInv t i

/-- The points of a smooth path move smoothly. -/
theorem IsSmoothPath.contMDiff_point {c : ℝ → PointedCurve S m} (hc : IsSmoothPath c)
    (i : PointIndex S m) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => (c t).point i :=
  (isSmoothFamily_iff_isSmoothPath.2 hc).contMDiff_point i

end FarTopology.ConformalBlocks.PointedCurve

end
