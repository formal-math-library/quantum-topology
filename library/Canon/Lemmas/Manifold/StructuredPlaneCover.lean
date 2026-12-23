/-
Open embeddings of the plane into itself, as endomorphisms of the plane over the point and of the
plane over the line, for the tests of the covers of the sites of submersions.
-/
import Canon.Lemmas.Manifold.StructuredPlane
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Open embeddings of the plane into itself

For the site of ordinary smooth manifolds this file provides open embeddings of the plane
`planeMan` into itself with prescribed images, and the endomorphisms of the objects
`planeOverPoint` of `manSite.FEmb 2` and `planeOverLine` of `manSite.FEmb 1` that they give:

* `isOpenEmbedding_of_inverse`: a smooth map of the plane to itself with a smooth inverse on an
  open set containing its values is an open embedding onto this set;
* `expShear`, which maps the plane onto one side of the graph of a smooth function of one
  coordinate (`isOpenEmbedding_expShear`), with the special cases `planeRightOf`, `planeLeftOf`,
  `planeAbove` (open half planes) and `planeBelowParabola`;
* `logisticShear`, which maps the plane onto the strip between two parallel lines
  (`isOpenEmbedding_logisticShear`);
* `planeShear`, the shear of the plane along the graph of a smooth function of one coordinate
  (`isOpenEmbedding_planeShear`);
* `planeEmb`, the endomorphism of the plane over the point given by an open embedding of the
  plane into itself;
* `connectedSpace_left_of_iso_prod_snd`: the total space of a map of manifolds which is
  isomorphic to the projection of a product of a euclidean space and a cartesian space onto the
  second factor is connected;
* `not_isPreconnected_of_planeCoord_zero`: a subset of the plane with points on both sides of
  the `y`-axis and none on it is not connected;
* `planeOverLineEmb`: the endomorphism of the object `planeOverLine` of `manSite.FEmb 1` given by
  a map of the plane that keeps the first coordinate and acts on the second by a smooth function,
  a base change along the map `lineMap` of the line (`isPullback_planeToLine_one`); with the
  special cases `stripExp` and `stripLogistic` over the open embeddings `lineExp` and
  `lineLogistic` of the line onto half lines and onto an interval.
-/

open CategoryTheory Limits Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite.Sanity

open SmallSmoothManifoldCat.Sanity

/-- If `a` and `b` are smooth on a set `T` of the plane, so is the map `w ↦ planePoint (a w) (b w)`
to the plane. -/
theorem contMDiffOn_planePoint_comp {a b : planeMan → ℝ} {T : Set planeMan}
    (ha : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ a T) (hb : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ b T) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fun w => planePoint (a w) (b w)) T := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)).coprod
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 1 1))
  have e : (fun w => (WithLp.toLp 2 ![a w, b w] : EuclideanSpace ℝ (Fin 2))) =
      L ∘ fun w => (a w, b w) := by
    funext w
    ext i
    fin_cases i <;> simp [L]
  have h : ContMDiffOn (𝓡 2) (𝓡 2) ∞
      (fun w => (WithLp.toLp 2 ![a w, b w] : EuclideanSpace ℝ (Fin 2))) T := by
    rw [e]
    exact L.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk_space ha hb)
  exact planeDiffeo.symm.contMDiff.comp_contMDiffOn h

/-- A smooth map of the plane to itself that has a smooth inverse on an open set containing its
values is an open embedding onto this set. -/
theorem isOpenEmbedding_of_inverse (f : planeMan ⟶ planeMan) (g : planeMan → planeMan)
    {T : Set planeMan} (hT : IsOpen T) (hfT : ∀ z, f z ∈ T)
    (hg : ContMDiffOn (𝓡 2) (𝓡 2) ∞ g T) (hgf : ∀ z, g (f z) = z) (hfg : ∀ w ∈ T, f (g w) = w) :
    Manifold.IsSmoothOpenEmbedding f ∧ Set.range f = T := by
  let Φ : PartialDiffeomorph (𝓡 2) (𝓡 2) planeMan planeMan ∞ :=
    { toFun := f
      invFun := g
      source := univ
      target := T
      map_source' := fun z _ => hfT z
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => hgf z
      right_inv' := fun w hw => hfg w hw
      open_source := isOpen_univ
      open_target := hT
      contMDiffOn_toFun := (ContMDiffMap.contMDiff f).contMDiffOn
      contMDiffOn_invFun := hg }
  have hloc : _root_.IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f := fun x => ⟨Φ, mem_univ x, fun _ _ => rfl⟩
  have hinj : Function.Injective f := fun z w h => by rw [← hgf z, ← hgf w, h]
  refine ⟨⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (ContMDiffMap.contMDiff f).continuous hinj hloc.isLocalHomeomorph.isOpenMap, hloc⟩, ?_⟩
  ext w
  exact ⟨fun ⟨z, hz⟩ => hz ▸ hfT z, fun hw => ⟨g w, hfg w hw⟩⟩

/-- The point of the plane whose `i`-th coordinate is `t` and whose other coordinate is `u`. -/
def planeMk (i : Fin 2) (t u : ℝ) : planeMan := if i = 0 then planePoint t u else planePoint u t

/-- The `i`-th coordinate of the point `planeMk i t u` is `t`. -/
@[simp]
theorem planeCoord_planeMk_self (i : Fin 2) (t u : ℝ) : planeCoord i (planeMk i t u) = t := by
  fin_cases i <;> simp [planeMk]

/-- The coordinate other than the `i`-th of the point `planeMk i t u` is `u`. -/
@[simp]
theorem planeCoord_planeMk_swap (i : Fin 2) (t u : ℝ) :
    planeCoord (Equiv.swap 0 1 i) (planeMk i t u) = u := by
  fin_cases i <;> simp [planeMk]

/-- A point of the plane is `planeMk i` of its `i`-th coordinate and its other coordinate. -/
theorem planeMk_planeCoord (i : Fin 2) (z : planeMan) :
    planeMk i (planeCoord i z) (planeCoord (Equiv.swap 0 1 i) z) = z := by
  fin_cases i <;> simp [planeMk, planePoint_planeCoord]

/-- If `a` and `b` are smooth functions on the plane, so is the map `w ↦ planeMk i (a w) (b w)` to
the plane. -/
theorem contMDiff_planeMk_comp (i : Fin 2) {a b : planeMan → ℝ}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun w => planeMk i (a w) (b w) := by
  fin_cases i
  · exact contMDiff_planePoint_comp ha hb
  · exact contMDiff_planePoint_comp hb ha

/-- If `a` and `b` are smooth on a set `T` of the plane, so is the map `w ↦ planeMk i (a w) (b w)`
to the plane. -/
theorem contMDiffOn_planeMk_comp (i : Fin 2) {a b : planeMan → ℝ} {T : Set planeMan}
    (ha : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ a T) (hb : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ b T) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fun w => planeMk i (a w) (b w)) T := by
  fin_cases i
  · exact contMDiffOn_planePoint_comp ha hb
  · exact contMDiffOn_planePoint_comp hb ha

/-- A smooth function of the two coordinates `(zᵢ, z_{1-i})` of the plane is smooth. -/
theorem contMDiff_comp_planeCoord (i : Fin 2) {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      fun z : planeMan => G (planeCoord i z, planeCoord (Equiv.swap 0 1 i) z) :=
  hG.contMDiff.comp ((contMDiff_planeCoord i).prodMk_space (contMDiff_planeCoord _))

/-- A function `G` of the two coordinates `(zᵢ, z_{1-i})` of the plane is smooth on a set `T` if `G`
is smooth at the pair of coordinates of every point of `T`. -/
theorem contMDiffOn_comp_planeCoord (i : Fin 2) {G : ℝ × ℝ → ℝ} {T : Set planeMan}
    (hG : ∀ z ∈ T, ContDiffAt ℝ ∞ G (planeCoord i z, planeCoord (Equiv.swap 0 1 i) z)) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun z : planeMan => G (planeCoord i z, planeCoord (Equiv.swap 0 1 i) z)) T := fun z hz =>
  ((hG z hz).contMDiffAt.comp z
    ((contMDiff_planeCoord i).prodMk_space (contMDiff_planeCoord _)).contMDiffAt).contMDiffWithinAt

/-- The map of the plane to itself that replaces the `i`-th coordinate `zᵢ` by
`c (z_{1-i}) + s exp zᵢ`: for `i = 0` it is `(x, y) ↦ (c y + s eˣ, y)`. -/
def expShear (i : Fin 2) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (s : ℝ) : planeMan ⟶ planeMan :=
  (⟨fun z => planeMk i (c (planeCoord (Equiv.swap 0 1 i) z) + s * Real.exp (planeCoord i z))
      (planeCoord (Equiv.swap 0 1 i) z),
    contMDiff_planeMk_comp i
      (contMDiff_comp_planeCoord i (G := fun p => c p.2 + s * Real.exp p.1)
        ((hc.comp contDiff_snd).add (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst))))
      (contMDiff_planeCoord _)⟩ : C^∞⟮𝓡 2, planeMan; 𝓡 2, planeMan⟯)

/-- The `i`-th coordinate of `expShear i c hc s z` is `c (z_{1-i}) + s * exp zᵢ`. -/
theorem planeCoord_expShear_self (i : Fin 2) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (s : ℝ)
    (z : planeMan) : planeCoord i (expShear i c hc s z) =
      c (planeCoord (Equiv.swap 0 1 i) z) + s * Real.exp (planeCoord i z) :=
  planeCoord_planeMk_self _ _ _

/-- The map `expShear i c hc s` keeps the coordinate other than the `i`-th. -/
theorem planeCoord_expShear_swap (i : Fin 2) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (s : ℝ)
    (z : planeMan) : planeCoord (Equiv.swap 0 1 i) (expShear i c hc s z) =
      planeCoord (Equiv.swap 0 1 i) z :=
  planeCoord_planeMk_swap _ _ _

/-- The map `expShear i c hc s`, for `s ≠ 0`, is an open embedding of the plane onto the side of
the graph `zᵢ = c (z_{1-i})` on which `s (zᵢ - c (z_{1-i}))` is positive. -/
theorem isOpenEmbedding_expShear (i : Fin 2) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) {s : ℝ}
    (hs : s ≠ 0) :
    Manifold.IsSmoothOpenEmbedding (expShear i c hc s) ∧
      Set.range (expShear i c hc s) =
        {w : planeMan | 0 < (planeCoord i w - c (planeCoord (Equiv.swap 0 1 i) w)) / s} := by
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 - c p.2) / s :=
    (contDiff_fst.sub (hc.comp contDiff_snd)).div_const s
  refine isOpenEmbedding_of_inverse (expShear i c hc s)
    (fun w => planeMk i (Real.log ((planeCoord i w - c (planeCoord (Equiv.swap 0 1 i) w)) / s))
      (planeCoord (Equiv.swap 0 1 i) w)) ?_ ?_ ?_ ?_ ?_
  · exact isOpen_lt continuous_const
      ((contMDiff_comp_planeCoord i hH).continuous)
  · intro z
    change 0 < (planeCoord i (expShear i c hc s z) -
      c (planeCoord (Equiv.swap 0 1 i) (expShear i c hc s z))) / s
    rw [planeCoord_expShear_self, planeCoord_expShear_swap, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hs]
    exact Real.exp_pos _
  · refine contMDiffOn_planeMk_comp i (contMDiffOn_comp_planeCoord i
      (G := fun p => Real.log ((p.1 - c p.2) / s)) fun z hz => ?_)
      (contMDiff_planeCoord _).contMDiffOn
    exact hH.contDiffAt.log (ne_of_gt hz)
  · intro z
    rw [planeCoord_expShear_self, planeCoord_expShear_swap, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hs, Real.log_exp, planeMk_planeCoord]
  · intro w hw
    have hw' : 0 < (planeCoord i w - c (planeCoord (Equiv.swap 0 1 i) w)) / s := hw
    change planeMk i (c (planeCoord (Equiv.swap 0 1 i) (planeMk i _ _)) +
      s * Real.exp (planeCoord i (planeMk i _ _)))
      (planeCoord (Equiv.swap 0 1 i) (planeMk i _ _)) = w
    rw [planeCoord_planeMk_self, planeCoord_planeMk_swap, Real.exp_log hw',
      mul_div_cancel₀ _ hs, add_sub_cancel, planeMk_planeCoord]

/-- The shear of the plane that replaces the `i`-th coordinate `zᵢ` by `zᵢ - c (z_{1-i})`: for
`i = 1` it is `(x, y) ↦ (x, y - c x)`, which maps the graph of `c` to the `x`-axis. -/
def planeShear (i : Fin 2) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) : planeMan ⟶ planeMan :=
  (⟨fun z => planeMk i (planeCoord i z - c (planeCoord (Equiv.swap 0 1 i) z))
      (planeCoord (Equiv.swap 0 1 i) z),
    contMDiff_planeMk_comp i
      (contMDiff_comp_planeCoord i (G := fun p => p.1 - c p.2)
        (contDiff_fst.sub (hc.comp contDiff_snd)))
      (contMDiff_planeCoord _)⟩ : C^∞⟮𝓡 2, planeMan; 𝓡 2, planeMan⟯)

/-- The `i`-th coordinate of `planeShear i c hc z` is `zᵢ - c (z_{1-i})`. -/
theorem planeCoord_planeShear_self (i : Fin 2) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (z : planeMan) : planeCoord i (planeShear i c hc z) =
      planeCoord i z - c (planeCoord (Equiv.swap 0 1 i) z) :=
  planeCoord_planeMk_self _ _ _

/-- The shear `planeShear i c hc` keeps the coordinate other than the `i`-th. -/
theorem planeCoord_planeShear_swap (i : Fin 2) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (z : planeMan) : planeCoord (Equiv.swap 0 1 i) (planeShear i c hc z) =
      planeCoord (Equiv.swap 0 1 i) z :=
  planeCoord_planeMk_swap _ _ _

/-- A shear of the plane is an open embedding: its inverse is the shear by the opposite
function. -/
theorem isOpenEmbedding_planeShear (i : Fin 2) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    Manifold.IsSmoothOpenEmbedding (planeShear i c hc) := by
  refine (isOpenEmbedding_of_inverse (planeShear i c hc) (planeShear i (fun t => -c t) hc.neg)
    isOpen_univ (fun _ => mem_univ _) (ContMDiffMap.contMDiff _).contMDiffOn ?_ ?_).1
  · intro z
    change planeMk i (planeCoord i (planeShear i c hc z) -
      -c (planeCoord (Equiv.swap 0 1 i) (planeShear i c hc z)))
      (planeCoord (Equiv.swap 0 1 i) (planeShear i c hc z)) = z
    rw [planeCoord_planeShear_self, planeCoord_planeShear_swap, sub_neg_eq_add, sub_add_cancel,
      planeMk_planeCoord]
  · intro w _
    change planeMk i (planeCoord i (planeShear i (fun t => -c t) hc.neg w) -
      c (planeCoord (Equiv.swap 0 1 i) (planeShear i (fun t => -c t) hc.neg w)))
      (planeCoord (Equiv.swap 0 1 i) (planeShear i (fun t => -c t) hc.neg w)) = w
    rw [planeCoord_planeShear_self, planeCoord_planeShear_swap, sub_neg_eq_add,
      add_sub_cancel_right, planeMk_planeCoord]

/-- The map of the plane to itself that replaces the `i`-th coordinate `zᵢ` by
`(1 + exp zᵢ)⁻¹`. -/
def logisticShear (i : Fin 2) : planeMan ⟶ planeMan :=
  (⟨fun z => planeMk i ((1 + Real.exp (planeCoord i z))⁻¹) (planeCoord (Equiv.swap 0 1 i) z),
    contMDiff_planeMk_comp i
      (contMDiff_comp_planeCoord i (G := fun p => (1 + Real.exp p.1)⁻¹)
        ((contDiff_const.add (Real.contDiff_exp.comp contDiff_fst)).inv fun _ =>
          ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))))
      (contMDiff_planeCoord _)⟩ : C^∞⟮𝓡 2, planeMan; 𝓡 2, planeMan⟯)

/-- The `i`-th coordinate of `logisticShear i z` is `(1 + exp zᵢ)⁻¹`. -/
theorem planeCoord_logisticShear_self (i : Fin 2) (z : planeMan) :
    planeCoord i (logisticShear i z) = (1 + Real.exp (planeCoord i z))⁻¹ :=
  planeCoord_planeMk_self _ _ _

/-- The map `logisticShear i` keeps the coordinate other than the `i`-th. -/
theorem planeCoord_logisticShear_swap (i : Fin 2) (z : planeMan) :
    planeCoord (Equiv.swap 0 1 i) (logisticShear i z) = planeCoord (Equiv.swap 0 1 i) z :=
  planeCoord_planeMk_swap _ _ _

/-- The map `logisticShear i` is an open embedding of the plane onto the strip `0 < zᵢ < 1`. -/
theorem isOpenEmbedding_logisticShear (i : Fin 2) :
    Manifold.IsSmoothOpenEmbedding (logisticShear i) ∧
      Set.range (logisticShear i) = {w : planeMan | 0 < planeCoord i w ∧ planeCoord i w < 1} := by
  refine isOpenEmbedding_of_inverse (logisticShear i)
    (fun w => planeMk i (Real.log (1 - planeCoord i w) - Real.log (planeCoord i w))
      (planeCoord (Equiv.swap 0 1 i) w)) ?_ ?_ ?_ ?_ ?_
  · exact (isOpen_lt continuous_const (continuous_planeCoord i)).inter
      (isOpen_lt (continuous_planeCoord i) continuous_const)
  · intro z
    change 0 < planeCoord i (logisticShear i z) ∧ planeCoord i (logisticShear i z) < 1
    rw [planeCoord_logisticShear_self]
    have h := Real.exp_pos (planeCoord i z)
    exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  · refine contMDiffOn_planeMk_comp i (contMDiffOn_comp_planeCoord i
      (G := fun p => Real.log (1 - p.1) - Real.log p.1) fun z hz => ?_)
      (contMDiff_planeCoord _).contMDiffOn
    exact ((contDiffAt_const.sub contDiffAt_fst).log (ne_of_gt (sub_pos.2 hz.2))).sub
      (contDiffAt_fst.log (ne_of_gt hz.1))
  · intro z
    rw [planeCoord_logisticShear_self, planeCoord_logisticShear_swap]
    have h := Real.exp_pos (planeCoord i z)
    have h1 : 1 - (1 + Real.exp (planeCoord i z))⁻¹ =
        Real.exp (planeCoord i z) * (1 + Real.exp (planeCoord i z))⁻¹ := by
      field_simp
      ring
    rw [h1, Real.log_mul (ne_of_gt h) (ne_of_gt (inv_pos.2 (by linarith))), Real.log_exp,
      add_sub_cancel_right, planeMk_planeCoord]
  · intro w hw
    obtain ⟨h0, h1⟩ : 0 < planeCoord i w ∧ planeCoord i w < 1 := hw
    change planeMk i ((1 + Real.exp (planeCoord i (planeMk i _ _)))⁻¹)
      (planeCoord (Equiv.swap 0 1 i) (planeMk i _ _)) = w
    rw [planeCoord_planeMk_self, planeCoord_planeMk_swap, Real.exp_sub,
      Real.exp_log (sub_pos.2 h1), Real.exp_log h0]
    have h2 : (1 + (1 - planeCoord i w) / planeCoord i w)⁻¹ = planeCoord i w := by
      field_simp
      ring
    rw [h2, planeMk_planeCoord]

/-- The endomorphism of the plane over the point given by an open embedding of the plane into
itself. -/
def planeEmb (f : planeMan ⟶ planeMan) (hf : Manifold.IsSmoothOpenEmbedding f) :
    planeOverPoint ⟶ planeOverPoint :=
  ⟨ObjectProperty.homMk (Arrow.homMk f (𝟙 point) (isTerminalPoint.hom_ext _ _)),
    pullbackOpenEmbedding_of_isPullback (IsPullback.id_horiz planeToPoint)
      (Eq.subst (motive := fun g : (planeMan : manSite.C) ⟶ (planeMan : manSite.C) =>
          StructuredManifoldSite.IsOpenEmbedding (S := manSite) g)
        ((Category.comp_id _).symm.trans
          ((IsPullback.id_horiz planeToPoint).lift_fst f planeToPoint
            (isTerminalPoint.hom_ext _ _))).symm
        ((manSite_isOpenEmbedding_iff f).2 hf))⟩

/-- The map of total spaces of the endomorphism `planeEmb f hf` of the plane over the point is the
map `f`. -/
theorem planeEmb_left (f : planeMan ⟶ planeMan) (hf : Manifold.IsSmoothOpenEmbedding f) :
    manSite.reduction.map (planeEmb f hf).hom.hom.left = f := rfl

/-- The map of bases of the endomorphism `planeEmb f hf` of the plane over the point is the identity
of the point. -/
theorem planeEmb_right (f : planeMan ⟶ planeMan) (hf : Manifold.IsSmoothOpenEmbedding f) :
    (planeEmb f hf).hom.hom.right = 𝟙 point := rfl

/-- An isomorphism of smooth manifolds is a homeomorphism. -/
def homeomorphOfIso {A B : SmallSmoothManifoldCat} (e : A ≅ B) : A ≃ₜ B where
  toFun := e.hom
  invFun := e.inv
  left_inv x := congrArg (fun f : A ⟶ A => f x) e.hom_inv_id
  right_inv y := congrArg (fun f : B ⟶ B => f y) e.inv_hom_id
  continuous_toFun := (ContMDiffMap.contMDiff e.hom).continuous
  continuous_invFun := (ContMDiffMap.contMDiff e.inv).continuous

/-- A manifold diffeomorphic to a euclidean space is connected. -/
theorem connectedSpace_of_isDiffeomorphicEuclidean {D : SmallSmoothManifoldCat} {n : ℕ}
    (h : D.IsDiffeomorphicEuclidean n) : ConnectedSpace D :=
  let ⟨φ⟩ := h
  φ.symm.toHomeomorph.surjective.connectedSpace φ.symm.toHomeomorph.continuous

/-- The product of two connected manifolds is connected. -/
theorem connectedSpace_prod (D U : SmallSmoothManifoldCat) [ConnectedSpace D] [ConnectedSpace U] :
    ConnectedSpace (D ⨯ U : SmallSmoothManifoldCat) :=
  let e := (homeomorphOfIso (limit.isoLimitCone ⟨prodFan D U, prodFanIsLimit D U⟩)).trans
    (prodDiffeo D U).toHomeomorph
  e.symm.surjective.connectedSpace e.symm.continuous

/-- The total space of a map of manifolds isomorphic to the projection of a product of a euclidean
space and a cartesian space onto the second factor is connected. -/
theorem connectedSpace_left_of_iso_prod_snd {p : Arrow SmallSmoothManifoldCat}
    {D U : SmallSmoothManifoldCat} {d : ℕ} (hD : D.IsDiffeomorphicEuclidean d)
    (hU : (∃ n, U.IsDiffeomorphicEuclidean n)) (e : p ≅ Arrow.mk (prod.snd : D ⨯ U ⟶ U)) : ConnectedSpace p.left := by
  have := connectedSpace_of_isDiffeomorphicEuclidean hD
  have : ConnectedSpace U := let ⟨_, h⟩ := hU; connectedSpace_of_isDiffeomorphicEuclidean h
  have : ConnectedSpace (Arrow.leftFunc.obj (Arrow.mk (prod.snd : D ⨯ U ⟶ U)) :
      SmallSmoothManifoldCat) := connectedSpace_prod D U
  let φ := homeomorphOfIso (Arrow.leftFunc.mapIso e)
  exact φ.symm.surjective.connectedSpace φ.symm.continuous

/-- The open embedding `(x, y) ↦ (a + eˣ, y)` of the plane onto the half plane `a < x`. -/
def planeRightOf (a : ℝ) : planeMan ⟶ planeMan := expShear 0 (fun _ => a) contDiff_const 1

/-- The open embedding `(x, y) ↦ (a - eˣ, y)` of the plane onto the half plane `x < a`. -/
def planeLeftOf (a : ℝ) : planeMan ⟶ planeMan := expShear 0 (fun _ => a) contDiff_const (-1)

/-- The open embedding `(x, y) ↦ (x, a + eʸ)` of the plane onto the half plane `a < y`. -/
def planeAbove (a : ℝ) : planeMan ⟶ planeMan := expShear 1 (fun _ => a) contDiff_const 1

/-- The open embedding `(x, y) ↦ (x, x² - eʸ)` of the plane onto the region `y < x²` below the
parabola. -/
def planeBelowParabola : planeMan ⟶ planeMan :=
  expShear 1 (fun x => x ^ 2) (contDiff_id.pow 2) (-1)

/-- The map `planeRightOf a` of the plane to itself is an open embedding. -/
theorem isOpenEmbedding_planeRightOf (a : ℝ) :
    Manifold.IsSmoothOpenEmbedding (planeRightOf a) :=
  (isOpenEmbedding_expShear 0 _ _ one_ne_zero).1

/-- The image of `planeRightOf a` is the half plane `a < x`. -/
theorem range_planeRightOf (a : ℝ) :
    Set.range (planeRightOf a) = {w : planeMan | a < planeCoord 0 w} := by
  rw [planeRightOf, (isOpenEmbedding_expShear 0 _ _ one_ne_zero).2]
  ext w
  simp only [div_one, sub_pos, mem_ofPred_eq]

/-- The map `planeLeftOf a` of the plane to itself is an open embedding. -/
theorem isOpenEmbedding_planeLeftOf (a : ℝ) :
    Manifold.IsSmoothOpenEmbedding (planeLeftOf a) :=
  (isOpenEmbedding_expShear 0 _ _ (neg_ne_zero.2 one_ne_zero)).1

/-- The image of `planeLeftOf a` is the half plane `x < a`. -/
theorem range_planeLeftOf (a : ℝ) :
    Set.range (planeLeftOf a) = {w : planeMan | planeCoord 0 w < a} := by
  rw [planeLeftOf, (isOpenEmbedding_expShear 0 _ _ (neg_ne_zero.2 one_ne_zero)).2]
  ext w
  simp only [div_neg, div_one, neg_sub, sub_pos, mem_ofPred_eq]

/-- The map `planeAbove a` of the plane to itself is an open embedding. -/
theorem isOpenEmbedding_planeAbove (a : ℝ) :
    Manifold.IsSmoothOpenEmbedding (planeAbove a) :=
  (isOpenEmbedding_expShear 1 _ _ one_ne_zero).1

/-- The image of `planeAbove a` is the half plane `a < y`. -/
theorem range_planeAbove (a : ℝ) :
    Set.range (planeAbove a) = {w : planeMan | a < planeCoord 1 w} := by
  rw [planeAbove, (isOpenEmbedding_expShear 1 _ _ one_ne_zero).2]
  ext w
  simp only [div_one, sub_pos, mem_ofPred_eq]

/-- The map `planeBelowParabola` of the plane to itself is an open embedding. -/
theorem isOpenEmbedding_planeBelowParabola :
    Manifold.IsSmoothOpenEmbedding planeBelowParabola :=
  (isOpenEmbedding_expShear 1 _ _ (neg_ne_zero.2 one_ne_zero)).1

/-- The image of `planeBelowParabola` is the region `y < x ^ 2` below the parabola. -/
theorem range_planeBelowParabola :
    Set.range planeBelowParabola = {w : planeMan | planeCoord 1 w < planeCoord 0 w ^ 2} := by
  rw [planeBelowParabola, (isOpenEmbedding_expShear 1 _ _ (neg_ne_zero.2 one_ne_zero)).2]
  ext w
  simp only [div_neg, div_one, neg_sub, sub_pos, mem_ofPred_eq, Equiv.swap_apply_right]

/-- A subset of the plane that has points on both sides of the `y`-axis and none on it is not
connected. -/
theorem not_isPreconnected_of_planeCoord_zero {T : Set planeMan}
    (hneg : ∃ w ∈ T, planeCoord 0 w < 0) (hpos : ∃ w ∈ T, 0 < planeCoord 0 w)
    (h0 : ∀ w ∈ T, planeCoord 0 w ≠ 0) : ¬ IsPreconnected T := by
  intro hT
  obtain ⟨w₁, hw₁, h₁⟩ := hneg
  obtain ⟨w₂, hw₂, h₂⟩ := hpos
  have hc := hT.image (planeCoord 0) (continuous_planeCoord 0).continuousOn
  obtain ⟨w, hw, hw0⟩ := hc.Icc_subset (mem_image_of_mem _ hw₁) (mem_image_of_mem _ hw₂)
    (show (0 : ℝ) ∈ Icc (planeCoord 0 w₁) (planeCoord 0 w₂) from ⟨h₁.le, h₂.le⟩)
  exact h0 w hw hw0

/-- An intersection over a set of at most three indices, index by index. -/
theorem biInter_finset_fin_three {α : Type} (J : Finset (Fin 3)) (A : Fin 3 → Set α) :
    (⋂ i ∈ J, A i) = {z | (0 ∈ J → z ∈ A 0) ∧ (1 ∈ J → z ∈ A 1) ∧ (2 ∈ J → z ∈ A 2)} := by
  ext z
  simp only [mem_iInter, Fin.forall_fin_succ, mem_ofPred_eq, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]

/-! ### The plane over the line: base changes along maps of the line -/

/-- The map of the line to itself given by a smooth function of the coordinate. -/
def lineMap (E : ℝ → ℝ) (hE : ContDiff ℝ ∞ E) : line ⟶ line :=
  (⟨fun u => linePoint (E (lineCoord u)),
    contMDiff_linePoint.comp (hE.contMDiff.comp contMDiff_lineCoord)⟩ :
    C^∞⟮𝓡 line.dim, line; 𝓡 line.dim, line⟯)

/-- The coordinate of `lineMap E hE u` is the value of `E` at the coordinate of `u`. -/
@[simp]
theorem lineCoord_lineMap (E : ℝ → ℝ) (hE : ContDiff ℝ ∞ E) (u : line) :
    lineCoord (lineMap E hE u) = E (lineCoord u) :=
  lineCoord_linePoint _

/-- A smooth map of the line to itself that has a smooth inverse on an open set containing its
values is an open embedding onto this set. -/
theorem isOpenEmbedding_lineMap_of_inverse (E : ℝ → ℝ) (hE : ContDiff ℝ ∞ E) (G : ℝ → ℝ)
    {T : Set ℝ} (hT : IsOpen T) (hET : ∀ t, E t ∈ T) (hG : ContDiffOn ℝ ∞ G T)
    (hGE : ∀ t, G (E t) = t) (hEG : ∀ w ∈ T, E (G w) = w) :
    Manifold.IsSmoothOpenEmbedding (lineMap E hE) ∧
      Set.range (lineMap E hE) = {u : line | lineCoord u ∈ T} := by
  have hTo : IsOpen {u : line | lineCoord u ∈ T} := hT.preimage contMDiff_lineCoord.continuous
  let Φ : PartialDiffeomorph (𝓡 line.dim) (𝓡 line.dim) line line ∞ :=
    { toFun := lineMap E hE
      invFun := fun u => linePoint (G (lineCoord u))
      source := univ
      target := {u : line | lineCoord u ∈ T}
      map_source' := fun u _ => by
        change lineCoord (lineMap E hE u) ∈ T
        rw [lineCoord_lineMap]
        exact hET _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun u _ => by
        rw [lineCoord_lineMap, hGE, linePoint_lineCoord]
      right_inv' := fun u hu => by
        change linePoint (E (lineCoord (linePoint (G (lineCoord u))))) = u
        rw [lineCoord_linePoint, hEG _ hu, linePoint_lineCoord]
      open_source := isOpen_univ
      open_target := hTo
      contMDiffOn_toFun := (ContMDiffMap.contMDiff (lineMap E hE)).contMDiffOn
      contMDiffOn_invFun := contMDiff_linePoint.comp_contMDiffOn
        (hG.contMDiffOn.comp contMDiff_lineCoord.contMDiffOn fun _ hu => hu) }
  have hloc : _root_.IsLocalDiffeomorph (𝓡 line.dim) (𝓡 line.dim) ∞ (lineMap E hE) :=
    fun x => ⟨Φ, mem_univ x, fun _ _ => rfl⟩
  have hinj : Function.Injective (lineMap E hE) := fun u v h => by
    have h' := congrArg (fun w => G (lineCoord w)) h
    simp only [lineCoord_lineMap, hGE] at h'
    rw [← linePoint_lineCoord u, ← linePoint_lineCoord v, h']
  refine ⟨⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (ContMDiffMap.contMDiff (lineMap E hE)).continuous hinj hloc.isLocalHomeomorph.isOpenMap,
    hloc⟩, ?_⟩
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    change lineCoord (lineMap E hE v) ∈ T
    rw [lineCoord_lineMap]
    exact hET _
  · intro hu
    refine ⟨linePoint (G (lineCoord u)), ?_⟩
    change linePoint (E (lineCoord (linePoint (G (lineCoord u))))) = u
    rw [lineCoord_linePoint, hEG _ hu, linePoint_lineCoord]

/-- A map of the plane to itself that keeps the first coordinate and acts on the second
coordinate by a smooth function is the base change of the plane over the line along the map of
the line given by this function. -/
theorem isPullback_planeToLine_one (f : planeMan ⟶ planeMan) (E : ℝ → ℝ) (hE : ContDiff ℝ ∞ E)
    (h0 : ∀ z, planeCoord 0 (f z) = planeCoord 0 z)
    (h1 : ∀ z, planeCoord 1 (f z) = E (planeCoord 1 z)) :
    IsPullback f (planeToLine 1) (planeToLine 1) (lineMap E hE) := by
  have w : f ≫ planeToLine 1 = planeToLine 1 ≫ lineMap E hE := by
    refine ContMDiffMap.ext fun z => ?_
    change linePoint (planeCoord 1 (f z)) = linePoint (E (lineCoord (planeToLine 1 z)))
    rw [h1, lineCoord_planeToLine]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => (⟨fun x => planePoint (planeCoord 0 (s.fst x)) (lineCoord (s.snd x)),
      contMDiff_planePoint_comp ((contMDiff_planeCoord 0).comp (ContMDiffMap.contMDiff s.fst))
        (contMDiff_lineCoord.comp (ContMDiffMap.contMDiff s.snd))⟩ :
      C^∞⟮𝓡 s.pt.dim, s.pt; 𝓡 2, planeMan⟯)) ?_ ?_ ?_⟩⟩
  · intro s
    refine ContMDiffMap.ext fun x => ?_
    have hc := congrArg (fun g : s.pt ⟶ line => lineCoord (g x)) s.condition
    change lineCoord (planeToLine 1 (s.fst x)) = lineCoord (lineMap E hE (s.snd x)) at hc
    rw [lineCoord_planeToLine, lineCoord_lineMap] at hc
    change f (planePoint (planeCoord 0 (s.fst x)) (lineCoord (s.snd x))) = s.fst x
    rw [← planePoint_planeCoord (f _), h0, h1, planeCoord_planePoint_zero,
      planeCoord_planePoint_one, ← hc, planePoint_planeCoord]
  · intro s
    refine ContMDiffMap.ext fun x => ?_
    change linePoint (planeCoord 1 (planePoint (planeCoord 0 (s.fst x)) (lineCoord (s.snd x)))) =
      s.snd x
    rw [planeCoord_planePoint_one, linePoint_lineCoord]
  · intro s m hm1 hm2
    refine ContMDiffMap.ext fun x => ?_
    have e1 := congrArg (fun g : s.pt ⟶ planeMan => planeCoord 0 (g x)) hm1
    have e2 := congrArg (fun g : s.pt ⟶ line => lineCoord (g x)) hm2
    change planeCoord 0 (f (m x)) = planeCoord 0 (s.fst x) at e1
    change lineCoord (planeToLine 1 (m x)) = lineCoord (s.snd x) at e2
    rw [h0] at e1
    rw [lineCoord_planeToLine] at e2
    change m x = planePoint (planeCoord 0 (s.fst x)) (lineCoord (s.snd x))
    rw [← e1, ← e2, planePoint_planeCoord]

/-- The endomorphism of the plane over the line given by a map of the plane to itself that keeps
the first coordinate and acts on the second coordinate by a smooth function: the base change
along the map of the line given by this function. -/
def planeOverLineEmb (f : planeMan ⟶ planeMan) (E : ℝ → ℝ) (hE : ContDiff ℝ ∞ E)
    (h0 : ∀ z, planeCoord 0 (f z) = planeCoord 0 z)
    (h1 : ∀ z, planeCoord 1 (f z) = E (planeCoord 1 z)) : planeOverLine ⟶ planeOverLine :=
  ⟨ObjectProperty.homMk (Arrow.homMk f (lineMap E hE)
      (isPullback_planeToLine_one f E hE h0 h1).w),
    pullbackOpenEmbedding_of_isPullback (isPullback_planeToLine_one f E hE h0 h1)
      (Eq.subst (motive := fun g : (planeMan : manSite.C) ⟶ (planeMan : manSite.C) =>
          StructuredManifoldSite.IsOpenEmbedding (S := manSite) g)
        ((isPullback_planeToLine_one f E hE h0 h1).hom_ext
          (((isPullback_planeToLine_one f E hE h0 h1).lift_fst f (planeToLine 1)
            (isPullback_planeToLine_one f E hE h0 h1).w).trans (Category.id_comp f).symm)
          (((isPullback_planeToLine_one f E hE h0 h1).lift_snd f (planeToLine 1)
            (isPullback_planeToLine_one f E hE h0 h1).w).trans
              (Category.id_comp (planeToLine 1)).symm)).symm
        ((manSite_isOpenEmbedding_iff (𝟙 planeMan)).2 (isOpenEmbedding_id planeMan)))⟩

/-- The map of total spaces of the endomorphism `planeOverLineEmb f E hE h0 h1` of the plane over
the line is `f`. -/
theorem planeOverLineEmb_left (f : planeMan ⟶ planeMan) (E : ℝ → ℝ) (hE : ContDiff ℝ ∞ E)
    (h0 : ∀ z, planeCoord 0 (f z) = planeCoord 0 z)
    (h1 : ∀ z, planeCoord 1 (f z) = E (planeCoord 1 z)) :
    manSite.reduction.map (planeOverLineEmb f E hE h0 h1).hom.hom.left = f := rfl

/-- The map of bases of the endomorphism `planeOverLineEmb f E hE h0 h1` of the plane over the line
is `lineMap E hE`. -/
theorem planeOverLineEmb_right (f : planeMan ⟶ planeMan) (E : ℝ → ℝ) (hE : ContDiff ℝ ∞ E)
    (h0 : ∀ z, planeCoord 0 (f z) = planeCoord 0 z)
    (h1 : ∀ z, planeCoord 1 (f z) = E (planeCoord 1 z)) :
    (planeOverLineEmb f E hE h0 h1).hom.hom.right = lineMap E hE := rfl

/-- The open embedding of the line with the coordinate map `t ↦ a + s exp t`, for `s ≠ 0`: onto
the half line `a < t` for `s > 0` and onto the half line `t < a` for `s < 0`. -/
def lineExp (a s : ℝ) : line ⟶ line :=
  lineMap (fun t => a + s * Real.exp t) (contDiff_const.add (contDiff_const.mul Real.contDiff_exp))

/-- For `s ≠ 0`, the map `lineExp a s` is an open embedding of the line onto the set of the points
whose coordinate `t` satisfies `0 < (t - a) / s`. -/
theorem isOpenEmbedding_lineExp (a : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Manifold.IsSmoothOpenEmbedding (lineExp a s) ∧
      Set.range (lineExp a s) = {u : line | 0 < (lineCoord u - a) / s} := by
  refine isOpenEmbedding_lineMap_of_inverse _ _ (fun w => Real.log ((w - a) / s))
    (T := {w : ℝ | 0 < (w - a) / s}) ?_ ?_ ?_ ?_ ?_
  · exact isOpen_lt continuous_const ((continuous_id.sub continuous_const).div_const s)
  · intro t
    change 0 < (a + s * Real.exp t - a) / s
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs]
    exact Real.exp_pos t
  · intro w hw
    exact ((contDiffAt_id.sub contDiffAt_const).div_const s).log (ne_of_gt hw)
      |>.contDiffWithinAt
  · intro t
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs, Real.log_exp]
  · intro w hw
    rw [Real.exp_log hw, mul_div_cancel₀ _ hs, add_sub_cancel]

/-- The open embedding of the line onto the interval `0 < t < 1`, with the coordinate map
`t ↦ (1 + exp t)⁻¹`. -/
def lineLogistic : line ⟶ line :=
  lineMap (fun t => (1 + Real.exp t)⁻¹) ((contDiff_const.add Real.contDiff_exp).inv fun _ =>
    ne_of_gt (add_pos zero_lt_one (Real.exp_pos _)))

/-- The map `lineLogistic` is an open embedding of the line onto the interval `0 < t < 1`. -/
theorem isOpenEmbedding_lineLogistic :
    Manifold.IsSmoothOpenEmbedding lineLogistic ∧
      Set.range lineLogistic = {u : line | 0 < lineCoord u ∧ lineCoord u < 1} := by
  refine isOpenEmbedding_lineMap_of_inverse _ _ (fun w => Real.log (1 - w) - Real.log w)
    (T := {w : ℝ | 0 < w ∧ w < 1}) ?_ ?_ ?_ ?_ ?_
  · exact (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)
  · intro t
    have h := Real.exp_pos t
    exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  · intro w hw
    exact (((contDiffAt_const.sub contDiffAt_id).log (ne_of_gt (sub_pos.2 hw.2))).sub
      (contDiffAt_id.log (ne_of_gt hw.1))).contDiffWithinAt
  · intro t
    have h := Real.exp_pos t
    have h1 : 1 - (1 + Real.exp t)⁻¹ = Real.exp t * (1 + Real.exp t)⁻¹ := by
      field_simp
      ring
    change Real.log (1 - (1 + Real.exp t)⁻¹) - Real.log ((1 + Real.exp t)⁻¹) = t
    rw [h1, Real.log_mul (ne_of_gt h) (ne_of_gt (inv_pos.2 (by linarith))), Real.log_exp,
      add_sub_cancel_right]
  · intro w hw
    obtain ⟨h0, h1⟩ := hw
    rw [Real.exp_sub, Real.exp_log (sub_pos.2 h1), Real.exp_log h0]
    field_simp
    ring

/-- The endomorphism `(x, y) ↦ (x, a + s exp y)` of the plane over the line, over the map
`lineExp a s` of the line. -/
def stripExp (a s : ℝ) : planeOverLine ⟶ planeOverLine :=
  planeOverLineEmb (expShear 1 (fun _ => a) contDiff_const s) (fun t => a + s * Real.exp t)
    (contDiff_const.add (contDiff_const.mul Real.contDiff_exp))
    (fun z => planeCoord_expShear_swap 1 _ _ s z) (fun z => planeCoord_expShear_self 1 _ _ s z)

/-- The endomorphism `(x, y) ↦ (x, (1 + exp y)⁻¹)` of the plane over the line, over the map
`lineLogistic` of the line. -/
def stripLogistic : planeOverLine ⟶ planeOverLine :=
  planeOverLineEmb (logisticShear 1) (fun t => (1 + Real.exp t)⁻¹)
    ((contDiff_const.add Real.contDiff_exp).inv fun _ =>
      ne_of_gt (add_pos zero_lt_one (Real.exp_pos _)))
    (fun z => planeCoord_logisticShear_swap 1 z) (fun z => planeCoord_logisticShear_self 1 z)

/-- The map of total spaces of `stripExp a s` is `expShear 1` of the constant function `a` and of
`s`, the map `(x, y) ↦ (x, a + s * exp y)`. -/
theorem stripExp_left (a s : ℝ) :
    manSite.reduction.map (stripExp a s).hom.hom.left = expShear 1 (fun _ => a) contDiff_const s :=
  rfl

/-- The map of bases of `stripExp a s` is `lineExp a s`. -/
theorem stripExp_right (a s : ℝ) : (stripExp a s).hom.hom.right = lineExp a s := rfl

/-- The map of total spaces of `stripLogistic` is `logisticShear 1`. -/
theorem stripLogistic_left :
    manSite.reduction.map stripLogistic.hom.hom.left = logisticShear 1 := rfl

/-- The map of bases of `stripLogistic` is `lineLogistic`. -/
theorem stripLogistic_right : stripLogistic.hom.hom.right = lineLogistic := rfl

end StructuredManifoldSite.Sanity
