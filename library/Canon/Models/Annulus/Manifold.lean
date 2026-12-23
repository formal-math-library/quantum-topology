import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# A smooth model of the annulus

We equip the circle `ℝ/ℤ` and the annulus `ℝ/ℤ × [0, 1]` with smooth structures, modelled on the
line and on the half-plane respectively. Tests and examples concerning surfaces and cobordisms of
dimension one use them as concrete models. Our charts have very simple transition maps: locally
these are translations for the circle, and affine maps whose linear part is `±1` for the annulus.
Both atlases are therefore oriented.

## Main definitions

* `L a x`: the real number in `[a, a + 1)` that represents `x : ℝ/ℤ`.
* `Circ` and `Ann`: the two spaces; their charts are `cchart` and `achart`.
* `incl s`, `endpt b`, `loopFun b`: the circle at a fixed height, the endpoints `0` and `1` of the
  interval, and a periodic parametrisation of each circle in the boundary.
* `incl2 b`: two circles, included as one end of a pair of annuli.
* `annMap k m`: the map to the circle given by `(θ, s) ↦ k θ + m s`.
* `prdDiffeo`: a diffeomorphism between the annulus and the product of circle and interval.

## Main results

* `boundary_ann`, `boundary_twoAnn`: the boundary is made up of the two end circles.
* `det_tangentCoordChange_circ`, `det_tangentCoordChange_ann`: orientedness of the atlases.
* `incl_affine`, `loop_affine`, `param_affine`: the standard parametrisations and their
  derivatives.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Models.Annulus

scoped instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### Lifting points of the circle to the line -/

/-- The circle, as the quotient `ℝ/ℤ`. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- The unique lift of a point `x` of the circle to the interval `[a, a + 1)`. -/
def L (a : ℝ) (x : Circ) : ℝ :=
  (AddCircle.equivIco 1 a x : ℝ)

theorem L_mem (cut : ℝ) (p : Circ) : L cut p ∈ Ico cut (cut + 1) :=
  (AddCircle.equivIco 1 cut p).2

theorem coe_L (cut : ℝ) (p : Circ) :
    ((L cut p : ℝ) : Circ) = p :=
  Equiv.symm_apply_apply (AddCircle.equivIco 1 cut) p

theorem L_coe_eq (cut u : ℝ) :
    L cut u = u - toIcoDiv one_pos cut u := by
  calc L cut u = u - toIcoDiv one_pos cut u • (1 : ℝ) :=
        (self_sub_toIcoDiv_zsmul one_pos cut u).symm
    _ = u - toIcoDiv one_pos cut u := by rw [zsmul_one]

/-- The lift to `[a, a + 1)` is a translation near every real number not congruent to `a`. -/
theorem L_eventually {a r₀ : ℝ}
    (hne : (r₀ : Circ) ≠ a) :
    ∃ shift : ℝ, ∀ᶠ u : ℝ in 𝓝 r₀, L a (u : Circ) = u - shift := by
  have hconst := eventuallyEq_toIcoDiv_nhds one_pos a
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.2 hne)
  refine ⟨toIcoDiv one_pos a r₀, ?_⟩
  filter_upwards [hconst] with u hu
  rw [L_coe_eq, hu]

private theorem L_coe_of_mem {a r : ℝ} (hmem : r ∈ Ico a (a + 1)) : L a (r : Circ) = r := by
  exact AddCircle.equivIco_coe_of_mem hmem

private theorem lt_L {a : ℝ} {x : Circ} (hne : x ≠ a) : a < L a x := by
  refine lt_of_le_of_ne (L_mem a x).1 fun heq ↦ hne ?_
  calc x = ((L a x : ℝ) : Circ) := (coe_L a x).symm
    _ = a := by rw [← heq]

private theorem coe_ne_of_mem_Ioo {a r : ℝ}
    (hmem : r ∈ Ioo a (a + 1)) : (r : Circ) ≠ a := by
  intro heq
  have hcut : L a (a : Circ) = a := L_coe_of_mem ⟨le_rfl, lt_add_one a⟩
  have hlift : L a (r : Circ) = r := L_coe_of_mem (Ioo_subset_Ico_self hmem)
  rw [heq, hcut] at hlift
  exact hmem.1.ne hlift

private theorem continuousAt_L {a : ℝ} {x : Circ} (hne : x ≠ a) : ContinuousAt (L a) x := by
  have hequiv := AddCircle.continuousAt_equivIco 1 a hne
  exact continuous_subtype_val.continuousAt.comp hequiv

/-- A lift of the antipode of `p`, which is where we cut the circle to get a chart around `p`. -/
def base (p : Circ) : ℝ :=
  L 0 p + 1 / 2

theorem ne_base (p : Circ) : p ≠ ((base p : ℝ) : Circ) := by
  intro heq
  have hmem : base p ∈ Ioo (L 0 p) (L 0 p + 1) := by
    unfold base
    exact ⟨by linarith, by linarith⟩
  exact coe_ne_of_mem_Ioo hmem (heq.symm.trans (coe_L 0 p).symm)

/-! ### The smooth structure of the circle -/

/-- The chart defined on the complement of the point `cut` of the circle. -/
def cchart (cut : ℝ) :
    OpenPartialHomeomorph Circ (EuclideanSpace ℝ (Fin 1)) where
  toFun p := WithLp.toLp 2 fun _ ↦ L cut p
  invFun u := ((u 0 : ℝ) : Circ)
  source := {(cut : Circ)}ᶜ
  target := {u | u 0 ∈ Ioo cut (cut + 1)}
  map_source' p hp := ⟨lt_L hp, (L_mem cut p).2⟩
  map_target' _ hu := coe_ne_of_mem_Ioo hu
  left_inv' p _ := coe_L cut p
  right_inv' u hu := by
    refine PiLp.ext fun j ↦ ?_
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact L_coe_of_mem (Ioo_subset_Ico_self hu)
  open_source := isOpen_compl_singleton
  open_target := by
    have hcoord : Continuous fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 :=
      PiLp.continuous_apply 2 _ 0
    exact isOpen_Ioo.preimage hcoord
  continuousOn_toFun := by
    intro p hp
    have hpi : ContinuousAt (fun q : Circ ↦ fun _ : Fin 1 ↦ L cut q) p :=
      continuousAt_pi.2 fun _ ↦ continuousAt_L hp
    exact ((PiLp.continuous_toLp 2 _).continuousAt.comp hpi).continuousWithinAt
  continuousOn_invFun := by
    have hcoord : Continuous fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 :=
      PiLp.continuous_apply 2 _ 0
    exact ((AddCircle.continuous_mk' 1).comp hcoord).continuousOn

scoped instance circCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circ where
  atlas := range cchart
  chartAt p := cchart (base p)
  mem_chart_source p := ne_base p
  chart_mem_atlas p := mem_range_self (base p)

/-- The transition maps between charts of the circle are locally translations. -/
private theorem ctrans_eventuallyEq (cut cut' : ℝ)
    {v : EuclideanSpace ℝ (Fin 1)} (hne : ((v 0 : ℝ) : Circ) ≠ cut') :
    ∃ d, (fun u ↦ cchart cut' ((cchart cut).symm u)) =ᶠ[𝓝 v] fun u ↦ u + d := by
  obtain ⟨shift, hshift⟩ := L_eventually hne
  have hcoord : Continuous fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 :=
    PiLp.continuous_apply 2 _ 0
  refine ⟨WithLp.toLp 2 (fun _ ↦ -shift), ?_⟩
  filter_upwards [hcoord.continuousAt.eventually hshift] with u hu
  refine PiLp.ext fun j ↦ ?_
  obtain rfl : j = 0 := Subsingleton.elim j 0
  exact Eq.trans hu (sub_eq_add_neg _ _)

scoped instance circManifold :
    IsManifold (𝓡 1) ∞ Circ := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨cut, rfl⟩ ⟨cut', rfl⟩ u ⟨hu, -⟩
  simp only [OpenPartialHomeomorph.trans_source] at hu
  obtain ⟨d, hd⟩ := ctrans_eventuallyEq cut cut' (v := u) hu.2
  have hsmooth : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 1) ↦ w + d := by fun_prop
  exact (hsmooth.contDiffAt.congr_of_eventuallyEq hd).contDiffWithinAt

theorem isPreconnected_univ_circ : IsPreconnected (univ : Set Circ) :=
  have hsurj : Function.Surjective fun u : ℝ ↦ (u : Circ) := fun p ↦ ⟨L 0 p, coe_L 0 p⟩
  have hrange : IsPreconnected (range fun u : ℝ ↦ (u : Circ)) :=
    isPreconnected_range (AddCircle.continuous_mk' 1)
  hsurj.range_eq ▸ hrange

theorem det_tangentCoordChange_circ (p q : Circ) :
    LinearMap.det (tangentCoordChange (𝓡 1) p q q : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 1)) = 1 := by
  have hq : ((L (base p) q : ℝ) : Circ) ≠ base q :=
    fun heq ↦ ne_base q ((coe_L (base p) q).symm.trans heq)
  obtain ⟨d, hd⟩ :=
    ctrans_eventuallyEq (base p) (base q) (v := extChartAt (𝓡 1) p q) hq
  have hderiv : HasFDerivAt (cchart (base q) ∘ (cchart (base p)).symm)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (extChartAt (𝓡 1) p q) := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hd
    exact (hasFDerivAt_id _).add_const d
  have hid : tangentCoordChange (𝓡 1) p q q = ContinuousLinearMap.id ℝ _ :=
    hderiv.hasFDerivWithinAt.fderivWithin ((𝓡 1).uniqueDiffOn _ (mem_range_self _))
  rw [hid, ContinuousLinearMap.coe_id]
  exact LinearMap.det_id

theorem coe_zero_circ :
    ((0 : ℝ) : Circ) = 0 := rfl

theorem intCast_circ (n : ℤ) : ((n : ℝ) : Circ) = 0 := by
  refine (AddCircle.coe_eq_zero_iff 1).2 ⟨n, ?_⟩
  simp

/-- A homeomorphism from the circle `ℝ/ℤ` to the unit sphere in the Euclidean plane. -/
def circHomeo :
    Circ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans <|
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z ↦ by
      have hnorm : z ∈ Metric.sphere (0 : ℂ) 1 ↔ ‖z‖ = 1 := mem_sphere_zero_iff_norm
      refine hnorm.trans ?_
      simp

/-! ### Smoothness and derivatives from formulas in coordinates -/

section Written

variable {V K N V' K' N' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [TopologicalSpace K'] [TopologicalSpace N'] [ChartedSpace K' N']
  {I : ModelWithCorners ℝ V K} {I' : ModelWithCorners ℝ V' K'}
  {f : N → N'} {x : N}

theorem contMDiffAt_of_written (hcont : ContinuousAt f x)
    {g : V → V'} (hsmooth : ContDiff ℝ ∞ g)
    (hloc : writtenInExtChartAt I I' x f =ᶠ[𝓝[range I] extChartAt I x x] g) :
    ContMDiffAt I I' ∞ f x := by
  have hmem := extChartAt_target_subset_range (I := I) x (mem_extChartAt_target x)
  have hval := hloc.eq_of_nhdsWithin hmem
  refine contMDiffAt_iff.2 ⟨hcont, ?_⟩
  exact hsmooth.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq hloc hval

/-- If `f` is given near `x` by an affine formula in coordinates, then `f` is smooth at `x` and
its derivative there is the linear part of the formula. -/
theorem mfderiv_of_written (hcont : ContinuousAt f x)
    (A : V →L[ℝ] V') (d : V')
    (hloc : writtenInExtChartAt I I' x f =ᶠ[𝓝[range I] extChartAt I x x] fun u ↦ A u + d) :
    ContMDiffAt I I' ∞ f x ∧ mfderiv I I' f x = A := by
  refine ⟨contMDiffAt_of_written hcont (A.contDiff.add contDiff_const) hloc, ?_⟩
  have hmem := extChartAt_target_subset_range (I := I) x (mem_extChartAt_target x)
  have hderiv : HasMFDerivAt I I' f x A :=
    ⟨hcont,
      (A.hasFDerivWithinAt.add_const d).congr_of_eventuallyEq hloc (hloc.eq_of_nhdsWithin hmem)⟩
  exact hderiv.mfderiv

end Written

theorem contDiff_coord :
    ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 :=
  ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))

theorem param_affine (s : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun u : ℝ ↦ (u : Circ)) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun u : ℝ ↦ (u : Circ)) s =
        ContinuousLinearMap.toSpanSingleton ℝ
          (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) := by
  obtain ⟨shift, hshift⟩ := L_eventually (r₀ := s) (ne_base (s : Circ))
  have hcont : ContinuousAt (fun u : ℝ ↦ (u : Circ)) s :=
    (AddCircle.continuous_mk' 1).continuousAt
  refine mfderiv_of_written hcont _ (WithLp.toLp 2 (fun _ ↦ -shift)) ?_
  filter_upwards [nhdsWithin_le_nhds hshift] with u hu
  refine PiLp.ext fun j ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_one]
  exact Eq.trans hu (sub_eq_add_neg _ _)

/-! ### Ingredients for the charts of the annulus -/

/-- The annulus, as the product of the circle `ℝ/ℤ` and the interval `[0, 1]`. -/
abbrev Ann := Circ × unitInterval

/-- The distance to one end of the interval: to `0` if `side = false`, to `1` if `side = true`. -/
def fs (side : Bool) (y : ℝ) : ℝ :=
  if side then 1 - y else y

/-- The angular coordinate that goes with the height `fs side`; its sign is reversed whenever the
height is, so that the orientation is preserved. -/
def fl (side : Bool) (y : ℝ) : ℝ :=
  if side then -y else y

@[simp] theorem fs_false (y : ℝ) : fs false y = y := by simp [fs]

@[simp] theorem fs_true (y : ℝ) : fs true y = 1 - y := by simp [fs]

@[simp] theorem fl_false (y : ℝ) : fl false y = y := by simp [fl]

@[simp] theorem fl_true (y : ℝ) : fl true y = -y := by simp [fl]

@[simp] theorem fs_fs (side : Bool) (y : ℝ) : fs side (fs side y) = y := by
  cases side
  · simp only [fs_false]
  · rw [fs_true, fs_true, sub_sub_cancel]

@[simp] theorem fl_fl (side : Bool) (y : ℝ) : fl side (fl side y) = y := by
  cases side
  · simp only [fl_false]
  · rw [fl_true, fl_true, neg_neg]

theorem fs_mem {b : Bool} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : fs b s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hlow, hupp⟩ := hs
  cases b
  · rw [fs_false]
    exact ⟨hlow, hupp⟩
  · rw [fs_true]
    exact ⟨by linarith, by linarith⟩

private theorem contDiff_fs (side : Bool) :
    ContDiff ℝ ∞ (fs side) := by
  cases side
  · have hfun : fs false = id := funext fs_false
    rw [hfun]
    exact contDiff_id
  · have hfun : fs true = fun y ↦ 1 - y := funext fs_true
    rw [hfun]
    fun_prop

private theorem contDiff_fl (side : Bool) :
    ContDiff ℝ ∞ (fl side) := by
  cases side
  · have hfun : fl false = id := funext fl_false
    rw [hfun]
    exact contDiff_id
  · have hfun : fl true = fun y ↦ -y := funext fl_true
    rw [hfun]
    fun_prop

theorem continuous_fl (side : Bool) : Continuous (fl side) :=
  ContDiff.continuous (contDiff_fl side)

/-- The vector of the Euclidean plane with coordinates `y` and `z`. -/
def vec (y z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y, z]

@[simp] theorem vec_zero (y z : ℝ) : vec y z 0 = y := by
  simp [vec]

@[simp] theorem vec_one (y z : ℝ) : vec y z 1 = z := by
  simp [vec]

private theorem contDiff_vec : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ vec z.1 z.2 := by
  refine (contDiff_piLp 2).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simpa using contDiff_fst
  · simpa using contDiff_snd

/-- The chart of the annulus in the collar of the end `e`, where the circle is cut open at `cut`. Its
first coordinate is the distance to the end `e`. Its second coordinate is the angle, which runs
through `(1, 2)` once its sign has been corrected by `fl e`. -/
def achart (cut : ℝ) (e : Bool) :
    OpenPartialHomeomorph Ann (EuclideanHalfSpace 2) where
  toFun x :=
    ⟨vec (fs e x.2) (fl e (L cut x.1 + 1 - cut)), (fs_mem x.2.2).1⟩
  invFun u :=
    (((fl e (u.1 1) - 1 + cut : ℝ) : Circ), projIcc 0 1 zero_le_one (fs e (u.1 0)))
  source := {x | x.1 ≠ cut ∧ fs e x.2 < 1}
  target := {u | u.1 0 < 1 ∧ fl e (u.1 1) ∈ Ioo 1 2}
  map_source' := by
    intro x hx
    have hlow := lt_L hx.1
    have hupp := (L_mem cut x.1).2
    refine ⟨hx.2, ?_⟩
    change fl e (vec (fs e x.2) (fl e (L cut x.1 + 1 - cut)) 1) ∈ Ioo (1 : ℝ) 2
    rw [vec_one, fl_fl]
    exact ⟨by linarith, by linarith⟩
  map_target' := by
    rintro u ⟨hheight, hlow, hupp⟩
    refine ⟨coe_ne_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_⟩
    rw [projIcc_of_mem _ (fs_mem ⟨u.2, hheight.le⟩), fs_fs]
    exact hheight
  left_inv' x _ := by
    have hcancel : L cut x.1 + 1 - cut - 1 + cut = L cut x.1 := by ring
    refine Prod.ext ?_ ?_
    · simp only [vec_one, fl_fl]
      rw [hcancel, coe_L]
    · simp only [vec_zero, fs_fs]
      exact projIcc_val _ x.2
  right_inv' := by
    rintro u ⟨hheight, hlow, hupp⟩
    have hlift : L cut ((fl e (u.1 1) - 1 + cut : ℝ) : Circ) = fl e (u.1 1) - 1 + cut :=
      L_coe_of_mem ⟨by linarith, by linarith⟩
    have hcancel : fl e (u.1 1) - 1 + cut + 1 - cut = fl e (u.1 1) := by ring
    refine Subtype.ext ?_
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [vec_zero, projIcc_of_mem _ (fs_mem ⟨u.2, hheight.le⟩), fs_fs]
    · rw [vec_one, hlift, hcancel, fl_fl]
  open_source := by
    have hheight : Continuous fun x : Ann ↦ fs e x.2 :=
      (contDiff_fs e).continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact (isOpen_ne.preimage continuous_fst).inter (isOpen_lt hheight continuous_const)
  open_target := by
    have hcoord : ∀ j : Fin 2, Continuous fun u : EuclideanHalfSpace 2 ↦ u.1 j := fun j ↦
      Continuous.comp (PiLp.continuous_apply 2 _ j) continuous_subtype_val
    exact (isOpen_lt (hcoord 0) continuous_const).inter
      (isOpen_Ioo.preimage ((continuous_fl e).comp (hcoord 1)))
  continuousOn_toFun := by
    intro x hx
    have hheight : Continuous fun q : Ann ↦ fs e q.2 :=
      (contDiff_fs e).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hlift : ContinuousAt (fun q : Ann ↦ L cut q.1) x :=
      (continuousAt_L hx.1).comp continuous_fst.continuousAt
    have haffine : Continuous fun r : ℝ ↦ r + 1 - cut := by fun_prop
    have hangle := ((continuous_fl e).comp haffine).continuousAt.comp hlift
    have hvec := contDiff_vec.continuous.continuousAt.comp (hheight.continuousAt.prodMk hangle)
    have hind : IsInducing
        (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
    refine (hind.continuousAt_iff.2 ?_).continuousWithinAt
    exact hvec
  continuousOn_invFun := by
    have hcoord : ∀ j : Fin 2, Continuous fun u : EuclideanHalfSpace 2 ↦ u.1 j := fun j ↦
      Continuous.comp (PiLp.continuous_apply 2 _ j) continuous_subtype_val
    have hangle : Continuous fun u : EuclideanHalfSpace 2 ↦ fl e (u.1 1) - 1 + cut :=
      (((continuous_fl e).comp (hcoord 1)).sub continuous_const).add continuous_const
    have hheight : Continuous fun u : EuclideanHalfSpace 2 ↦ fs e (u.1 0) :=
      (contDiff_fs e).continuous.comp (hcoord 0)
    exact (((AddCircle.continuous_mk' (1 : ℝ)).comp hangle).prodMk
      (continuous_projIcc.comp hheight)).continuousOn

/-- The end to which the chart around `x` is attached: the top one from height `1 / 2` on. -/
def side (x : Ann) : Bool :=
  decide ((1 / 2 : ℝ) ≤ x.2)

private theorem fs_side_lt (x : Ann) :
    fs (side x) x.2 < 1 := by
  rcases lt_or_ge (x.2 : ℝ) (1 / 2) with hhalf | hhalf
  · have hbot : side x = false := decide_eq_false (not_le.2 hhalf)
    rw [hbot, fs_false]
    linarith
  · have htop : side x = true := decide_eq_true hhalf
    rw [htop, fs_true]
    linarith

scoped instance annCharted :
    ChartedSpace (EuclideanHalfSpace 2) Ann where
  atlas := range fun c : ℝ × Bool ↦ achart c.1 c.2
  chartAt x := achart (base x.1) (side x)
  chart_mem_atlas x := ⟨⟨base x.1, side x⟩, rfl⟩
  mem_chart_source x := ⟨ne_base x.1, fs_side_lt x⟩

theorem range_eq_halfSpace : range (𝓡∂ 2) =
    {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0} := by
  exact range_modelWithCornersEuclideanHalfSpace 2

theorem symm_val {w : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 ≤ w 0) : ((𝓡∂ 2).symm w).1 = w := by
  have hrange : w ∈ range (𝓡∂ 2) := by
    rw [range_eq_halfSpace]
    exact hpos
  exact (𝓡∂ 2).right_inv hrange

/-- The derivative of a transition map from the collar `e` to the collar `e'`. It is the identity
if the two collars agree, and minus the identity if they don't. -/
private def collarFlip (e e' : Bool) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (if e = e' then (1 : ℝ) else -1) • ContinuousLinearMap.id ℝ _

/-- The affine map whose linear part is `collarFlip e e'` and whose constant term is `d`. -/
private def aff (e e' : Bool) (d u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  collarFlip e e' u + d

private theorem contDiff_aff (e e' : Bool) (d : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (aff e e' d) := by
  exact ContDiff.add (collarFlip e e').contDiff contDiff_const

private theorem det_collarFlip (e e' : Bool) :
    LinearMap.det (collarFlip e e' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) = 1 := by
  unfold collarFlip
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, ContinuousLinearMap.coe_id,
    LinearMap.det_id, finrank_euclideanSpace_fin]
  split_ifs <;> norm_num

/-- Around every point where it is defined, a transition map of the annulus agrees with an affine
map. -/
private theorem trans_eventuallyEq
    (cut cut' : ℝ) (e e' : Bool) {v : EuclideanSpace ℝ (Fin 2)} (hheight : v 0 < 1)
    (hangle : ((fl e (v 1) - 1 + cut : ℝ) : Circ) ≠ cut') :
    ∃ d, (fun u ↦ ((achart cut' e') ((achart cut e).symm ((𝓡∂ 2).symm u))).1)
      =ᶠ[𝓝[{u | 0 ≤ u 0}] v] aff e e' d := by
  have hcoord (j : Fin 2) : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u j :=
    PiLp.continuous_apply 2 _ j
  have hlift : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ fl e (u 1) - 1 + cut :=
    (((continuous_fl e).comp (hcoord 1)).sub continuous_const).add continuous_const
  have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 2) | u 0 < 1} :=
    isOpen_lt (hcoord 0) continuous_const
  have hnear : ∀ᶠ u : EuclideanSpace ℝ (Fin 2) in 𝓝 v, u 0 < 1 := hopen.mem_nhds hheight
  obtain ⟨shift, hshift⟩ := L_eventually hangle
  refine ⟨vec (fs e' (fs e 0)) (fl e' (cut - shift - cut')), ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear,
    nhdsWithin_le_nhds (hlift.continuousAt.eventually hshift)] with u hpos hlt hu
  change vec (fs e' (projIcc 0 1 zero_le_one (fs e (((𝓡∂ 2).symm u).1 0)) : ℝ))
    (fl e' (L cut' ((fl e (((𝓡∂ 2).symm u).1 1) - 1 + cut : ℝ) : Circ) + 1 - cut')) = _
  rw [symm_val hpos, projIcc_of_mem _ (fs_mem ⟨hpos, hlt.le⟩), hu]
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  all_goals cases e <;> cases e' <;> simp [aff, collarFlip] <;> ring

scoped instance annManifold :
    IsManifold (𝓡∂ 2) ∞ Ann := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨cut, e⟩, rfl⟩ ⟨⟨cut', e'⟩, rfl⟩ u ⟨hdom, hrange⟩
  rw [OpenPartialHomeomorph.trans_source] at hdom
  obtain ⟨htarget, hsource⟩ := hdom
  have hval : ((𝓡∂ 2).symm u).1 = u := (𝓡∂ 2).right_inv hrange
  have hheight : u 0 < 1 := by
    rw [← hval]
    exact htarget.1
  have hangle : ((fl e (u 1) - 1 + cut : ℝ) : Circ) ≠ cut' := by
    rw [← hval]
    exact hsource.1
  obtain ⟨d, hd⟩ := trans_eventuallyEq cut cut' e e' (v := u) hheight hangle
  rw [range_eq_halfSpace] at hrange
  have haff : ContDiffWithinAt ℝ ∞ (aff e e' d)
      {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 0} u :=
    (contDiff_aff e e' d).contDiffAt.contDiffWithinAt
  have hsmooth := haff.congr_of_eventuallyEq hd (hd.eq_of_nhdsWithin hrange)
  refine hsmooth.mono fun w hw ↦ ?_
  have hmem := hw.2
  rwa [range_eq_halfSpace] at hmem

theorem extChart_mem {p q : Ann}
    (hq : q ∈ (chartAt (EuclideanHalfSpace 2) p).source) :
    (extChartAt (𝓡∂ 2) p q) 0 < 1 ∧ 0 ≤ (extChartAt (𝓡∂ 2) p q) 0 ∧
      ((fl (side p) ((extChartAt (𝓡∂ 2) p q) 1) - 1 + base p.1 : ℝ) : Circ) ≠ base q.1 := by
  have hcancel : L (base p.1) q.1 + 1 - base p.1 - 1 + base p.1 = L (base p.1) q.1 := by ring
  refine ⟨hq.2, (fs_mem q.2.2).1, ?_⟩
  change ((fl (side p) (fl (side p) (L (base p.1) q.1 + 1 - base p.1)) - 1 + base p.1 : ℝ) :
    Circ) ≠ base q.1
  rw [fl_fl, hcancel, coe_L]
  exact ne_base q.1

theorem det_tangentCoordChange_ann (p : Ann) :
    ∀ᶠ q in 𝓝 p, LinearMap.det (tangentCoordChange (𝓡∂ 2) p q q :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2)) = 1 := by
  have hsource := chart_source_mem_nhds (EuclideanHalfSpace 2) p
  filter_upwards [hsource] with q hq
  obtain ⟨hheight, -, hangle⟩ := extChart_mem hq
  obtain ⟨d, hd⟩ :=
    trans_eventuallyEq (base p.1) (base q.1) (side p) (side q) hheight hangle
  rw [← range_eq_halfSpace] at hd
  have hrange : extChartAt (𝓡∂ 2) p q ∈ range (𝓡∂ 2) := mem_range_self _
  have haff : HasFDerivWithinAt (aff (side p) (side q) d) (collarFlip (side p) (side q))
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p q) :=
    (collarFlip (side p) (side q)).hasFDerivWithinAt.add_const d
  have hchange : tangentCoordChange (𝓡∂ 2) p q q = collarFlip (side p) (side q) :=
    (haff.congr_of_eventuallyEq hd (hd.eq_of_nhdsWithin hrange)).fderivWithin
      ((𝓡∂ 2).uniqueDiffOn _ hrange)
  rw [hchange, det_collarFlip]

theorem boundary_ann :
    (𝓡∂ 2).boundary Ann = {x | (x.2 : ℝ) = 0 ∨ (x.2 : ℝ) = 1} := by
  ext x
  change (𝓡∂ 2).IsBoundaryPoint x ↔ ((x.2 : ℝ) = 0 ∨ (x.2 : ℝ) = 1)
  rw [ModelWithCorners.isBoundaryPoint_iff]
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = fs (side x) x.2 ↔ _
  rcases lt_or_ge (x.2 : ℝ) (1 / 2) with hhalf | hhalf
  · have hbot : side x = false := decide_eq_false (not_le.2 hhalf)
    rw [hbot, fs_false]
    refine ⟨fun heq ↦ Or.inl heq.symm, ?_⟩
    rintro (heq | heq) <;> linarith
  · have htop : side x = true := decide_eq_true hhalf
    rw [htop, fs_true]
    refine ⟨fun heq ↦ Or.inr (by linarith), ?_⟩
    rintro (heq | heq) <;> linarith

/-! ### The ends of the annulus -/

/-- The inclusion of the circle into the annulus at a constant height. -/
def incl (height : unitInterval) (p : Circ) : Ann :=
  (p, height)

/-- The end `e` as a point of the interval, namely `0` for `false` and `1` for `true`. -/
def endpt (e : Bool) : unitInterval :=
  if e then 1 else 0

theorem side_endpt (e : Bool) (p : Circ) :
    side (p, endpt e) = e := by
  cases e <;> norm_num [side, endpt]

theorem fs_endpt (e : Bool) :
    fs e (endpt e) = 0 := by
  cases e <;> simp [endpt]

theorem incl_affine (e : Bool) (p : Circ) :
    ContMDiffAt (𝓡 1) (𝓡∂ 2) ∞ (incl (endpt e)) p ∧
      mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt e)) p = (ContinuousLinearMap.toSpanSingleton ℝ
        (vec 0 (fl e 1))).comp (EuclideanSpace.proj (0 : Fin 1)) := by
  have hsource : p ∈ (cchart (base p)).source := ne_base p
  have htarget : (cchart (base p)).target ∈ 𝓝 (extChartAt (𝓡 1) p p) :=
    (cchart (base p)).open_target.mem_nhds ((cchart (base p)).map_source hsource)
  have hcont : Continuous (incl (endpt e)) := continuous_id.prodMk continuous_const
  refine mfderiv_of_written hcont.continuousAt _ (vec 0 (fl e (1 - base p))) ?_
  filter_upwards [nhdsWithin_le_nhds htarget] with u hu
  have hlift : L (base p) ((u 0 : ℝ) : Circ) = u 0 := L_coe_of_mem (Ioo_subset_Ico_self hu)
  change vec (fs (side (((u 0 : ℝ) : Circ), endpt e)) (endpt e))
    (fl (side (((u 0 : ℝ) : Circ), endpt e)) (L (base p) ((u 0 : ℝ) : Circ) + 1 - base p)) = _
  rw [hlift, side_endpt, fs_endpt]
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  all_goals cases e <;> simp <;> ring

/-- The parametrisation, of period `1`, of the boundary circle at the end `e`. -/
def loopFun (e : Bool) (r : ℝ) : Ann :=
  incl (endpt e) (r : Circ)

theorem loop_affine (e : Bool) (r : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (loopFun e) r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (loopFun e) r =
        ContinuousLinearMap.toSpanSingleton ℝ (vec 0 (fl e 1)) := by
  obtain ⟨hparam, hparam'⟩ := param_affine r
  obtain ⟨hincl, hincl'⟩ := incl_affine e (r : Circ)
  refine ⟨hincl.comp r hparam, ?_⟩
  have houter := hincl.mdifferentiableAt (by simp)
  have hinner := hparam.mdifferentiableAt (by simp)
  refine (mfderiv_comp (g := incl (endpt e)) r houter hinner).trans ?_
  rw [hincl', hparam']
  exact ContinuousLinearMap.ext_ring <| by
    change ((1 : ℝ) • WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) 0 • vec 0 (fl e 1) =
      (1 : ℝ) • vec 0 (fl e 1)
    simp

theorem endpt_ne (p q : Circ) :
    incl (endpt false) p ≠ incl (endpt true) q := by
  intro heq
  have hval := congrArg (fun x : Ann ↦ (x.2 : ℝ)) heq
  simp [incl, endpt] at hval

theorem boundary_ann_eq : (𝓡∂ 2).boundary Ann =
    range (incl (endpt false)) ∪ range (incl (endpt true)) := by
  ext ⟨p, height⟩
  rw [boundary_ann]
  simp [incl, endpt, eq_comm]

/-! ### Maps from the annulus to the circle -/

/-- The map sending `(θ, s)` to `j θ + n s`. Its degree on every circle of constant height
is `j`. -/
def annMap (j n : ℤ) :
    C(Ann, Circle) where
  toFun x := AddCircle.toCircle (j • x.1 + ((n * (x.2 : ℝ) : ℝ) : Circ))
  continuous_toFun := by
    have hheight : Continuous fun x : Ann ↦ (x.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hshift : Continuous fun x : Ann ↦ ((n * (x.2 : ℝ) : ℝ) : Circ) :=
      (AddCircle.continuous_mk' (1 : ℝ)).comp (hheight.const_mul (n : ℝ))
    exact AddCircle.continuous_toCircle.comp ((continuous_fst.zsmul j).add hshift)

theorem annMap_apply (j n : ℤ) (x : Ann) : annMap j n x =
    AddCircle.toCircle (j • x.1 + ((n * (x.2 : ℝ) : ℝ) : Circ)) :=
  rfl

theorem annMap_zero (j n : ℤ) (p : Circ) :
    annMap j n (p, 0) = AddCircle.toCircle (j • p) := by
  calc annMap j n (p, 0) =
        AddCircle.toCircle (j • p + ((n * ((0 : unitInterval) : ℝ) : ℝ) : Circ)) :=
        annMap_apply j n (p, 0)
    _ = AddCircle.toCircle (j • p + (0 : Circ)) := by
        rw [Icc.coe_zero, mul_zero, coe_zero_circ]
    _ = AddCircle.toCircle (j • p) := by rw [add_zero]

theorem annMap_one (j n : ℤ) (p : Circ) :
    annMap j n (p, 1) = AddCircle.toCircle (j • p) := by
  calc annMap j n (p, 1) =
        AddCircle.toCircle (j • p + ((n * ((1 : unitInterval) : ℝ) : ℝ) : Circ)) :=
        annMap_apply j n (p, 1)
    _ = AddCircle.toCircle (j • p + (0 : Circ)) := by
        rw [Icc.coe_one, mul_one, intCast_circ]
    _ = AddCircle.toCircle (j • p) := by rw [add_zero]

/-! ### Comparison with the product manifold -/

/-- The product of the circle and the interval, with the smooth structure of a product. -/
abbrev CircProd : Type :=
  Circ × Icc (0 : ℝ) 1

private theorem contMDiff_toAnn :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ fun x : CircProd ↦ (x : Ann) := by
  intro x
  have hcoord : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦
      vec (fs (side x) z.1) (fl (side x) (z.2 + 1 - base x.1)) := by
    have hfirst : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ fs (side x) z.1 :=
      (contDiff_fs (side x)).comp contDiff_fst
    have haffine : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ z.2 + 1 - base x.1 := by fun_prop
    have hsecond : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ fl (side x) (z.2 + 1 - base x.1) :=
      (contDiff_fl (side x)).comp haffine
    exact contDiff_vec.comp (hfirst.prodMk hsecond)
  have hheight : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (fun q : CircProd ↦ (q.2 : ℝ)) x :=
    ContMDiff.contMDiffAt (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have hchart : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (extChartAt (𝓡 1) x.1) x.1 := contMDiffAt_extChartAt
  have hangle : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun q : CircProd ↦ L (base x.1) q.1) x :=
    contDiff_coord.contMDiff.contMDiffAt.comp x (hchart.comp x contMDiffAt_fst)
  refine contMDiffAt_iff_target.2 (And.intro continuousAt_id ?_)
  exact hcoord.contMDiff.contMDiffAt.comp x (hheight.prodMk_space hangle)

private theorem contMDiff_height :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun x : Ann ↦ (x.2 : ℝ) := by
  intro x
  have hproj : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 :=
    ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have hfirst : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) ↦ fs (side x) (u 0) :=
    (contDiff_fs (side x)).comp hproj
  have hinv : ∀ q : Ann, (q.2 : ℝ) = fs (side x) (fs (side x) q.2) :=
    fun q ↦ (fs_fs (side x) q.2).symm
  exact (hfirst.contMDiff.contMDiffAt.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq
    (Eventually.of_forall hinv)

private theorem contMDiff_angle :
    ContMDiff (𝓡∂ 2) (𝓡 1) ∞ fun x : Ann ↦ x.1 := by
  intro x
  refine contMDiffAt_iff_target.mpr (And.intro continuous_fst.continuousAt ?_)
  -- In coordinates the angle is an affine function of the second coordinate.
  have hcoord : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 fun _ ↦ fl (side x) (u 1) - 1 + base x.1 : EuclideanSpace ℝ (Fin 1)) := by
    refine (contDiff_piLp 2).2 fun _ ↦ ?_
    exact (((contDiff_fl _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub
      contDiff_const).add contDiff_const
  refine (hcoord.contMDiff.contMDiffAt.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq
    (.of_forall fun q ↦ PiLp.ext fun i ↦ ?_)
  show L (base x.1) q.1 =
    fl (side x) (fl (side x) (L (base x.1) q.1 + 1 - base x.1)) - 1 + base x.1
  rw [fl_fl]
  ring

/-- The annulus with its own charts is diffeomorphic, through the identity map, to the product of
the circle and the interval. -/
def prdDiffeo :
    CircProd ≃ₘ⟮ModelWithCorners.prod (𝓡 1) (𝓡∂ 1), 𝓡∂ 2⟯ Ann where
  toEquiv := Equiv.refl _
  contMDiff_toFun := contMDiff_toAnn
  contMDiff_invFun :=
    contMDiff_angle.prodMk <| (contMDiffOn_projIcc.comp_contMDiff contMDiff_height
      fun x ↦ x.2.2).congr fun x ↦ (projIcc_val zero_le_one x.2).symm

/-! ### Sums of two manifolds -/

section Sum

variable {V K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
variable {A B : Type} [TopologicalSpace A] [ChartedSpace K A]
variable [TopologicalSpace B] [ChartedSpace K B]

/-- The inclusion of the first summand, as a partial diffeomorphism. Its inverse takes the
constant value `m` on the second summand. -/
def sumInlPD (m : A) :
    PartialDiffeomorph J J A (A ⊕ B) ∞ where
  toFun := Sum.inl
  invFun := Sum.elim id (Function.const B m)
  source := univ
  target := range Sum.inl
  map_source' z _ := ⟨z, rfl⟩
  map_target' _ _ := trivial
  left_inv' _ _ := rfl
  right_inv' _ := fun ⟨_, hz⟩ ↦ hz ▸ rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inl
  contMDiffOn_toFun := ContMDiff.contMDiffOn ContMDiff.inl
  contMDiffOn_invFun :=
    (ContMDiff.sumElim contMDiff_id contMDiff_const).contMDiffOn

/-- The inclusion of the second summand, as a partial diffeomorphism. Its inverse takes the
constant value `n` on the first summand. -/
def sumInrPD (n : B) :
    PartialDiffeomorph J J B (A ⊕ B) ∞ where
  toFun := Sum.inr
  invFun := Sum.elim (Function.const A n) id
  source := univ
  target := range Sum.inr
  map_source' z _ := ⟨z, rfl⟩
  map_target' _ _ := trivial
  left_inv' _ _ := rfl
  right_inv' _ := fun ⟨_, hz⟩ ↦ hz ▸ rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inr
  contMDiffOn_toFun := ContMDiff.contMDiffOn ContMDiff.inr
  contMDiffOn_invFun :=
    (ContMDiff.sumElim contMDiff_const contMDiff_id).contMDiffOn

theorem tangentCoordChange_sum_inl [IsManifold J 1 A] [IsManifold J 1 B] (m z : A) :
    tangentCoordChange J (Sum.inl m : A ⊕ B) (Sum.inl z) (Sum.inl z) =
      tangentCoordChange J m z z := by
  have hK := nonempty_of_chartedSpace (H := K) z
  simp only [tangentCoordChange_def, extChartAt, ChartedSpace.sum_chartAt_inl,
    Function.comp_def]
  congr 1
  all_goals simp [Function.Injective.extend_apply Sum.inl_injective]

theorem tangentCoordChange_sum_inr [IsManifold J 1 A] [IsManifold J 1 B] (n z : B) :
    tangentCoordChange J (Sum.inr n : A ⊕ B) (Sum.inr z) (Sum.inr z) =
      tangentCoordChange J n z z := by
  have hK := nonempty_of_chartedSpace (H := K) z
  simp only [tangentCoordChange_def, extChartAt, ChartedSpace.sum_chartAt_inr,
    Function.comp_def]
  congr 1
  all_goals simp [Function.Injective.extend_apply Sum.inr_injective]

end Sum

/-- The disjoint union of two copies of the circle. -/
abbrev Circ2 := Circ ⊕ Circ

/-- The map placing each of two circles at the end `e` of its own annulus. -/
def incl2 (e : Bool) : Circ2 → Ann ⊕ Ann :=
  Sum.map (incl (endpt e)) (incl (endpt e))

theorem contMDiff_incl2 (e : Bool) :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (incl2 e) := by
  have hincl : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (incl (endpt e)) := fun p ↦ (incl_affine e p).1
  exact hincl.sumMap hincl

theorem isClosedEmbedding_incl2 (e : Bool) :
    IsClosedEmbedding (incl2 e) := by
  have hincl : Function.Injective (incl (endpt e)) := fun _ _ heq ↦ congrArg Prod.fst heq
  exact (contMDiff_incl2 e).continuous.isClosedEmbedding (Sum.map_injective.2 ⟨hincl, hincl⟩)

theorem mfderiv_incl2 (e : Bool) (z : Circ2) : mfderiv (𝓡 1) (𝓡∂ 2) (incl2 e) z =
    mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt e)) (Sum.elim id id z) := by
  -- Differentiate the inclusion of a summand followed by `incl2 e` in two ways.
  have hpair (w : Circ2) := ((contMDiff_incl2 e w).mdifferentiableAt (by simp)).hasMFDerivAt
  have hsingle (p : Circ) := ((incl_affine e p).1.mdifferentiableAt (by simp)).hasMFDerivAt
  cases z with
  | inl p =>
    have hleft := (hpair (Sum.inl p)).comp p (hasMFDerivAt_inl (I := 𝓡 1) (M' := Circ))
    have hright := (hasMFDerivAt_inl (I := 𝓡∂ 2) (M' := Ann)).comp p (hsingle p)
    have hderiv := hasMFDerivAt_unique hleft hright
    exact hderiv
  | inr p =>
    have hleft := (hpair (Sum.inr p)).comp p (hasMFDerivAt_inr (I := 𝓡 1) (M := Circ))
    have hright := (hasMFDerivAt_inr (I := 𝓡∂ 2) (M := Ann)).comp p (hsingle p)
    have hderiv := hasMFDerivAt_unique hleft hright
    exact hderiv

theorem boundary_twoAnn : (𝓡∂ 2).boundary (Ann ⊕ Ann) =
    range (incl2 false) ∪ range (incl2 true) := by
  unfold incl2
  rw [ModelWithCorners.boundary_disjointUnion]
  ext (x | x) <;> simp [boundary_ann_eq]

theorem existsUnique_basepoint_circ2 (z : Circ2) : ∃! w,
    w ∈ ({Sum.inl 0, Sum.inr 0} : Set Circ2) ∧ w ∈ connectedComponent z := by
  have hcirc : PreconnectedSpace Circ := ⟨isPreconnected_univ_circ⟩
  -- The component of a point is the summand containing it.
  have hleft (p : Circ) : connectedComponent (Sum.inl p : Circ2) = range Sum.inl := by
    apply Subset.antisymm
    · exact isClopen_range_inl.connectedComponent_subset ⟨p, rfl⟩
    · exact (isPreconnected_range continuous_inl).subset_connectedComponent ⟨p, rfl⟩
  have hright (p : Circ) : connectedComponent (Sum.inr p : Circ2) = range Sum.inr := by
    apply Subset.antisymm
    · exact isClopen_range_inr.connectedComponent_subset ⟨p, rfl⟩
    · exact (isPreconnected_range continuous_inr).subset_connectedComponent ⟨p, rfl⟩
  cases z with
  | inl p => exact ⟨.inl 0, by simp [hleft], by simp [hleft]⟩
  | inr p => exact ⟨.inr 0, by simp [hright], by simp [hright]⟩

end Canon.Models.Annulus
