/-
The plane over the point and over the line, as objects of the sites of submersions with fibres of
dimension two and one over cartesian spaces, for the site of ordinary smooth manifolds.
-/
import Canon.Lemmas.Manifold.StructuredSquare
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The plane over the point and over the line

For the site of ordinary smooth manifolds (`StructuredManifoldSite.Sanity.manSite`, where the
reduction is the identity) this file provides the plane `planeMan` with its global chart
`planeDiffeo`, and

* the object `planeOverPoint` of `manSite.FEmb 2` given by the map of the plane to the point, with
  its automorphism `planeSwap` exchanging the two coordinates;
* the object `planeOverLine` of `manSite.FEmb 1` given by the second coordinate, a map
  `planeToLine 1` of the plane to the line, whose fibres are the horizontal lines;
* the calculus of the coordinate functions of the plane which is used to cut it:
  `contMDiff_planeLevels` and `exists_mfderiv_planeLevels_eq` (a family of coordinates, each
  shifted by a constant, is a smooth map whose differential is onto at every point when the
  coordinates are distinct), `exists_pos_and_neg_of_mfderiv` (two smooth functions vanishing at a
  point `x`, the first with a positive and the second with a negative derivative along one
  tangent vector at `x`, take a positive and a negative value at a common point),
  `mfderiv_eq_of_hasFDerivAt` and `mfderiv_planeToLine_eq_zero_iff` (differentials and vertical
  tangent vectors read in the global chart);
* the functions `sqSubExp` and `expAddSqMulExp` on the plane with their derivatives.
-/

open CategoryTheory Limits Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite.Sanity

open SmallSmoothManifoldCat.Sanity

/-- The point is diffeomorphic to the euclidean space of dimension `0`. -/
theorem point_isDiffeomorphicEuclidean_zero : point.IsDiffeomorphicEuclidean 0 :=
  ⟨{ toEquiv := Equiv.ofUnique _ _
     contMDiff_toFun := contMDiff_of_subsingleton
     contMDiff_invFun := contMDiff_of_subsingleton }⟩

/-- An injection of the euclidean plane into the line, which names its points. -/
def planeInj (z : EuclideanSpace ℝ (Fin 2)) : ℝ := nonempty_prod_embedding.some (z 0, z 1)

theorem planeInj_injective : Function.Injective planeInj := by
  intro z w h
  have h' := nonempty_prod_embedding.some.injective h
  simp only [Prod.mk.injEq] at h'
  ext i
  fin_cases i
  exacts [h'.1, h'.2]

/-- The plane, as a small smooth manifold. -/
abbrev planeMan : SmallSmoothManifoldCat :=
  ofEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 (ContinuousLinearEquiv.refl ℝ _) _
    planeInj_injective

/-- The global chart of the plane. -/
def planeDiffeo : Diffeomorph (𝓡 2) (𝓡 2) planeMan (EuclideanSpace ℝ (Fin 2)) ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

/-- The map of the plane to the point. -/
def planeToPoint : planeMan ⟶ point := ContMDiffMap.const default

/-- The plane is its product with the point. -/
def planeProdPoint : planeMan ≅ planeMan ⨯ point where
  hom := prod.lift (𝟙 _) planeToPoint
  inv := prod.fst
  hom_inv_id := prod.lift_fst _ _
  inv_hom_id := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
    (isTerminalPoint.hom_ext _ _)

theorem isSubmersion_planeToPoint :
    StructuredManifoldSite.IsSubmersion (S := manSite) 2 planeToPoint := by
  have hid : ∀ M : SmallSmoothManifoldCat,
      StructuredManifoldSite.IsOpenEmbedding (S := manSite) (𝟙 M) := fun M =>
    (manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_id M)
  refine manSite.topology.superset_covering ?_ (manSite.topology.top_mem _)
  intro W g _
  refine ⟨_, g, 𝟙 _, ⟨hid _, planeMan, point, 𝟙 _, planeProdPoint,
    ⟨planeDiffeo⟩, ⟨0, point_isDiffeomorphicEuclidean_zero⟩, hid _,
    isTerminalPoint.hom_ext _ _⟩, Category.comp_id g⟩

/-- The plane over the point: a submersion with fibres of dimension two. -/
def planeOverPoint : manSite.FEmb 2 :=
  ⟨⟨Arrow.mk planeToPoint, isSubmersion_planeToPoint, ⟨0, point_isDiffeomorphicEuclidean_zero⟩⟩⟩

/-- The components of the differential of a map to a finite power of the line are the
differentials of its components. -/
theorem mfderiv_pi_apply {M : SmallSmoothManifoldCat} {ι : Type} [Fintype ι] {h : M → (ι → ℝ)}
    (hh : ContMDiff (𝓡 M.dim) 𝓘(ℝ, ι → ℝ) ∞ h) (z : M) (v : TangentSpace (𝓡 M.dim) z) (i : ι) :
    mfderiv (𝓡 M.dim) 𝓘(ℝ, ι → ℝ) h z v i = mfderiv (𝓡 M.dim) 𝓘(ℝ, ℝ) (fun z => h z i) z v := by
  have hd := (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasMFDerivAt.comp z
    (hh.mdifferentiableAt (by simp)).hasMFDerivAt
  have e : (fun z => h z i) = ⇑(ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) ∘ h := rfl
  rw [e, hd.mfderiv]
  rfl

/-- The `i`-th coordinate of a point of the plane. -/
def planeCoord (i : Fin 2) (z : planeMan) : ℝ := planeDiffeo z i

/-- The point of the plane with the coordinates `(a, b)`. -/
def planePoint (a b : ℝ) : planeMan := planeDiffeo.symm (WithLp.toLp 2 ![a, b])

@[simp]
theorem planeCoord_planePoint_zero (a b : ℝ) : planeCoord 0 (planePoint a b) = a := by
  simp [planeCoord, planePoint]

@[simp]
theorem planeCoord_planePoint_one (a b : ℝ) : planeCoord 1 (planePoint a b) = b := by
  simp [planeCoord, planePoint]

theorem planePoint_planeCoord (z : planeMan) :
    planePoint (planeCoord 0 z) (planeCoord 1 z) = z := by
  unfold planePoint planeCoord
  have : (WithLp.toLp 2 ![planeDiffeo z 0, planeDiffeo z 1] : EuclideanSpace ℝ (Fin 2)) =
      planeDiffeo z := by
    ext i
    fin_cases i <;> simp
  rw [this, Diffeomorph.symm_apply_apply]

theorem contMDiff_planeCoord (i : Fin 2) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (planeCoord i) :=
  (ContinuousLinearMap.contMDiff
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).comp planeDiffeo.contMDiff

theorem continuous_planeCoord (i : Fin 2) : Continuous (planeCoord i) :=
  (contMDiff_planeCoord i).continuous

theorem contMDiff_planeCoord_sub (i : Fin 2) (a : ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun z => planeCoord i z - a) :=
  (contDiff_id.sub contDiff_const).contMDiff.comp (contMDiff_planeCoord i)

/-- The family of the coordinates `k i` of the plane, the `i`-th shifted by `c i`. -/
def planeLevels {ι : Type} (k : ι → Fin 2) (c : ι → ℝ) (z : planeMan) : ι → ℝ :=
  fun i => planeCoord (k i) z - c i

theorem contMDiff_planeLevels {ι : Type} [Fintype ι] (k : ι → Fin 2) (c : ι → ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ι → ℝ) ∞ (planeLevels k c) :=
  contMDiff_pi_space.2 fun i =>
    (contDiff_id.sub contDiff_const).contMDiff.comp (contMDiff_planeCoord (k i))

/-- The differential of a family of distinct coordinates of the plane, shifted by constants, is
onto at every point. -/
theorem exists_mfderiv_planeLevels_eq {ι : Type} [Fintype ι] {k : ι → Fin 2}
    (hk : Function.Injective k) (c : ι → ℝ) (x : planeMan) (w : ι → ℝ) :
    ∃ v : TangentSpace (𝓡 2) x, mfderiv (𝓡 2) 𝓘(ℝ, ι → ℝ) (planeLevels k c) x v = w := by
  classical
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => (EuclideanSpace.proj (k i) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  let A : EuclideanSpace ℝ (Fin 2) → (ι → ℝ) := fun y i => y (k i) - c i
  have hA : ∀ y, HasFDerivAt A L y := fun y => by
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => L y - c) L y :=
      L.hasFDerivAt.sub_const c
    exact h
  let e := (planeDiffeo.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) planeDiffeo x :=
    planeDiffeo.contMDiff.mdifferentiableAt (by simp)
  let u : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun j => if h : ∃ i, k i = j then w h.choose else 0
  have hu : L u = w := by
    funext i
    have hex : ∃ i', k i' = k i := ⟨i, rfl⟩
    have : hex.choose = i := hk hex.choose_spec
    change (if h : ∃ i', k i' = k i then w h.choose else 0) = w i
    rw [dif_pos hex, this]
  refine ⟨e.symm u, ?_⟩
  have hcomp : planeLevels k c = A ∘ planeDiffeo := rfl
  rw [hcomp, ((hA (planeDiffeo x)).hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv]
  change L (mfderiv (𝓡 2) (𝓡 2) planeDiffeo x (e.symm u)) = w
  have : mfderiv (𝓡 2) (𝓡 2) planeDiffeo x (e.symm u) = u := e.apply_symm_apply u
  rw [this, hu]

/-- The differential of a coordinate of the plane, shifted by a constant, is onto at every
point. -/
theorem exists_mfderiv_planeCoord_sub_eq (i : Fin 2) (a : ℝ) (x : planeMan) (w : ℝ) :
    ∃ v : TangentSpace (𝓡 2) x,
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z => planeCoord i z - a) x v = w := by
  obtain ⟨v, hv⟩ := exists_mfderiv_planeLevels_eq (ι := Unit) (k := fun _ => i)
    (fun _ _ _ => rfl) (fun _ => a) x (fun _ => w)
  refine ⟨v, ?_⟩
  exact (mfderiv_pi_apply (M := planeMan)
    (contMDiff_planeLevels (fun _ : Unit => i) (fun _ => a)) x v ()).symm.trans (congrFun hv ())

/-- The differential of a function on the plane, read in the global chart. -/
theorem mfderiv_eq_fderiv_comp_planeDiffeo_symm {g : planeMan → ℝ}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g) (x : planeMan) (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g x v =
      fderiv ℝ (g ∘ planeDiffeo.symm) (planeDiffeo x) (mfderiv (𝓡 2) (𝓡 2) planeDiffeo x v) := by
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) planeDiffeo x :=
    planeDiffeo.contMDiff.mdifferentiableAt (by simp)
  have hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (g ∘ planeDiffeo.symm) :=
    hg.comp planeDiffeo.symm.contMDiff
  have hgd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (g ∘ planeDiffeo.symm) (planeDiffeo x) :=
    hgs.mdifferentiableAt (by simp)
  have e : g = (g ∘ planeDiffeo.symm) ∘ planeDiffeo := by
    funext z
    simp
  have h := mfderiv_comp_apply x hgd hd v
  rw [← e] at h
  rw [h, mfderiv_eq_fderiv]
  rfl

/-- Two smooth functions on the plane which vanish at `x`, the first with a positive and the
second with a negative derivative along one tangent vector at `x`, take a positive and a
negative value at a common point. -/
theorem exists_pos_and_neg_of_mfderiv {g₀ g₁ : planeMan → ℝ}
    (h₀ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g₀) (h₁ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g₁) {x : planeMan}
    (hx₀ : g₀ x = 0) (hx₁ : g₁ x = 0) (v : TangentSpace (𝓡 2) x)
    (hv₀ : (0 : ℝ) < (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g₀ x v : ℝ))
    (hv₁ : @LT.lt ℝ _ (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g₁ x v) 0) :
    ∃ y : planeMan, 0 < g₀ y ∧ g₁ y < 0 := by
  set p := planeDiffeo x with hp
  set u : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) planeDiffeo x v with hu
  have key : ∀ {g : planeMan → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g → g x = 0 →
      Tendsto (fun t : ℝ => t⁻¹ * g (planeDiffeo.symm (p + t • u))) (𝓝[>] 0)
        (𝓝 (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g x v : ℝ)) := by
    intro g hg hgx
    have hgs : ContDiff ℝ ∞ (g ∘ planeDiffeo.symm) :=
      (hg.comp planeDiffeo.symm.contMDiff).contDiff
    have hF : HasFDerivAt (g ∘ planeDiffeo.symm) (fderiv ℝ (g ∘ planeDiffeo.symm) p) p :=
      (hgs.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => p + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
    have hF' : HasFDerivAt (g ∘ planeDiffeo.symm) (fderiv ℝ (g ∘ planeDiffeo.symm) p)
        ((fun t : ℝ => p + t • u) 0) := by
      simpa using hF
    have hD := (hF'.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero_right
    rw [mfderiv_eq_fderiv_comp_planeDiffeo_symm hg x v]
    refine hD.congr fun t => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [hp, Diffeomorph.symm_apply_apply, hgx, sub_zero]
  have e₀ := (key h₀ hx₀).eventually (lt_mem_nhds hv₀)
  have e₁ := (key h₁ hx₁).eventually (gt_mem_nhds hv₁)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ht₀, ht₁, ht⟩ := (e₀.and (e₁.and hpos)).exists
  refine ⟨planeDiffeo.symm (p + t • u), ?_, ?_⟩
  · have := mul_pos ht ht₀
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at this
  · have := mul_neg_of_pos_of_neg ht ht₁
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at this

/-- The global chart of the line. -/
def lineDiffeo : Diffeomorph (𝓡 line.dim) (𝓡 1) line (EuclideanSpace ℝ (Fin 1)) ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

/-- The coordinate of a point of the line. -/
def lineCoord (u : line) : ℝ := lineDiffeo u 0

/-- The point of the line with the coordinate `t`. -/
def linePoint (t : ℝ) : line := lineDiffeo.symm (EuclideanSpace.single 0 t)

@[simp]
theorem lineCoord_linePoint (t : ℝ) : lineCoord (linePoint t) = t := by
  simp [lineCoord, linePoint]

@[simp]
theorem linePoint_lineCoord (u : line) : linePoint (lineCoord u) = u := by
  unfold linePoint lineCoord
  have : (EuclideanSpace.single 0 (lineDiffeo u 0) : EuclideanSpace ℝ (Fin 1)) = lineDiffeo u := by
    ext i
    fin_cases i
    simp
  rw [this, Diffeomorph.symm_apply_apply]

theorem contMDiff_lineCoord : ContMDiff (𝓡 line.dim) 𝓘(ℝ, ℝ) ∞ lineCoord :=
  (ContinuousLinearMap.contMDiff
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).comp lineDiffeo.contMDiff

theorem contMDiff_linePoint : ContMDiff 𝓘(ℝ, ℝ) (𝓡 line.dim) ∞ linePoint := by
  have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞
      (fun t : ℝ => (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1))) := by
    have e : (fun t : ℝ => (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1))) =
        fun t : ℝ => t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
      funext t
      ext i
      fin_cases i
      simp
    rw [e]
    exact (contDiff_id.smul contDiff_const).contMDiff
  exact lineDiffeo.symm.contMDiff.comp h

/-- The map of the plane to the line given by the `i`-th coordinate. -/
def planeToLine (i : Fin 2) : planeMan ⟶ line :=
  (⟨fun z => linePoint (planeCoord i z), contMDiff_linePoint.comp (contMDiff_planeCoord i)⟩ :
    C^∞⟮𝓡 2, planeMan; 𝓡 line.dim, line⟯)

@[simp]
theorem lineCoord_planeToLine (i : Fin 2) (z : planeMan) :
    lineCoord (planeToLine i z) = planeCoord i z :=
  lineCoord_linePoint _

theorem contMDiff_planePoint_comp {M : SmallSmoothManifoldCat} {a b : M → ℝ}
    (ha : ContMDiff (𝓡 M.dim) 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff (𝓡 M.dim) 𝓘(ℝ, ℝ) ∞ b) :
    ContMDiff (𝓡 M.dim) (𝓡 2) ∞ fun w => planePoint (a w) (b w) := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)).coprod
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 1 1))
  have e : (fun w => (WithLp.toLp 2 ![a w, b w] : EuclideanSpace ℝ (Fin 2))) =
      L ∘ fun w => (a w, b w) := by
    funext w
    ext i
    fin_cases i <;> simp [L]
  have h : ContMDiff (𝓡 M.dim) (𝓡 2) ∞
      (fun w => (WithLp.toLp 2 ![a w, b w] : EuclideanSpace ℝ (Fin 2))) := by
    rw [e]
    exact L.contMDiff.comp (ContMDiff.prodMk_space ha hb)
  exact planeDiffeo.symm.contMDiff.comp h

/-- The map of the product of the line with itself to the plane. -/
def lineProdToPlane : (line ⨯ line : SmallSmoothManifoldCat) ⟶ planeMan :=
  (⟨fun w => planePoint (lineCoord ((prod.fst : line ⨯ line ⟶ line) w))
      (lineCoord ((prod.snd : line ⨯ line ⟶ line) w)),
    contMDiff_planePoint_comp (contMDiff_lineCoord.comp (ContMDiffMap.contMDiff _))
      (contMDiff_lineCoord.comp (ContMDiffMap.contMDiff _))⟩ :
    C^∞⟮𝓡 (line ⨯ line : SmallSmoothManifoldCat).dim, (line ⨯ line : SmallSmoothManifoldCat);
      𝓡 2, planeMan⟯)

/-- The plane is the product of the line with itself. -/
def planeProdLine : planeMan ≅ line ⨯ line where
  hom := prod.lift (planeToLine 0) (planeToLine 1)
  inv := lineProdToPlane
  hom_inv_id := by
    refine ContMDiffMap.ext fun z => ?_
    have h0 := congrArg (fun f : planeMan ⟶ line => f z)
      (prod.lift_fst (planeToLine 0) (planeToLine 1))
    have h1 := congrArg (fun f : planeMan ⟶ line => f z)
      (prod.lift_snd (planeToLine 0) (planeToLine 1))
    change planePoint (lineCoord ((prod.fst : line ⨯ line ⟶ line)
      (prod.lift (planeToLine 0) (planeToLine 1) z))) (lineCoord ((prod.snd : line ⨯ line ⟶ line)
      (prod.lift (planeToLine 0) (planeToLine 1) z))) = z
    change (prod.fst : line ⨯ line ⟶ line) (prod.lift (planeToLine 0) (planeToLine 1) z) =
      planeToLine 0 z at h0
    change (prod.snd : line ⨯ line ⟶ line) (prod.lift (planeToLine 0) (planeToLine 1) z) =
      planeToLine 1 z at h1
    rw [h0, h1, lineCoord_planeToLine, lineCoord_planeToLine, planePoint_planeCoord]
  inv_hom_id := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, Category.id_comp]
      refine ContMDiffMap.ext fun w => ?_
      change linePoint (planeCoord 0 (planePoint _ _)) = _
      rw [planeCoord_planePoint_zero, linePoint_lineCoord]
    · rw [Category.assoc, prod.lift_snd, Category.id_comp]
      refine ContMDiffMap.ext fun w => ?_
      change linePoint (planeCoord 1 (planePoint _ _)) = _
      rw [planeCoord_planePoint_one, linePoint_lineCoord]

theorem isSubmersion_planeToLine :
    StructuredManifoldSite.IsSubmersion (S := manSite) 1 (planeToLine 1) := by
  have hid : ∀ M : SmallSmoothManifoldCat,
      StructuredManifoldSite.IsOpenEmbedding (S := manSite) (𝟙 M) := fun M =>
    (manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_id M)
  refine manSite.topology.superset_covering ?_ (manSite.topology.top_mem _)
  intro W g _
  have key : (𝟙 planeMan ≫ planeToLine 1 : planeMan ⟶ line) =
      planeProdLine.hom ≫ (prod.snd : line ⨯ line ⟶ line) ≫ 𝟙 line := by
    rw [Category.id_comp, Category.comp_id]
    exact (prod.lift_snd _ _).symm
  exact ⟨_, g, 𝟙 _, ⟨hid _, line, line, 𝟙 _, planeProdLine,
    line_isDiffeomorphicEuclidean, ⟨1, line_isDiffeomorphicEuclidean⟩, hid _, key⟩,
    Category.comp_id g⟩

/-- The plane over the line, by the second coordinate: a submersion with fibres of dimension
one, the horizontal lines. -/
def planeOverLine : manSite.FEmb 1 :=
  ⟨⟨Arrow.mk (planeToLine 1), isSubmersion_planeToLine, ⟨1, line_isDiffeomorphicEuclidean⟩⟩⟩

/-- Every vector of the euclidean plane is the image of a tangent vector of the plane under the
differential of the global chart. -/
theorem exists_mfderiv_planeDiffeo_eq (x : planeMan) (u : EuclideanSpace ℝ (Fin 2)) :
    ∃ v : TangentSpace (𝓡 2) x, mfderiv (𝓡 2) (𝓡 2) planeDiffeo x v = u :=
  ⟨((planeDiffeo.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).symm u,
    ((planeDiffeo.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply
      u⟩

/-- The differential of a smooth function on the plane, from its derivative in the global
chart. -/
theorem mfderiv_eq_of_hasFDerivAt {g : planeMan → ℝ} (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g)
    {x : planeMan} {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hL : HasFDerivAt (g ∘ planeDiffeo.symm) L (planeDiffeo x)) (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g x v = L (mfderiv (𝓡 2) (𝓡 2) planeDiffeo x v) := by
  rw [mfderiv_eq_fderiv_comp_planeDiffeo_symm hg x v, hL.fderiv]

/-- The differential of a coordinate of the plane is the coordinate of the differential of the
global chart. -/
theorem mfderiv_planeCoord (i : Fin 2) (x : planeMan) (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (planeCoord i) x v =
      EuclideanSpace.proj (𝕜 := ℝ) i (mfderiv (𝓡 2) (𝓡 2) planeDiffeo x v) := by
  have hL : HasFDerivAt (planeCoord i ∘ planeDiffeo.symm)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (planeDiffeo x) := by
    have e : planeCoord i ∘ planeDiffeo.symm =
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      funext y
      simp [planeCoord]
    rw [e]
    exact ContinuousLinearMap.hasFDerivAt _
  exact mfderiv_eq_of_hasFDerivAt (contMDiff_planeCoord i) hL v

/-- A tangent vector of the plane is killed by the differential of the map to the line given by
the `i`-th coordinate exactly when the `i`-th coordinate of its image in the global chart
vanishes. -/
theorem mfderiv_planeToLine_eq_zero_iff (i : Fin 2) (x : planeMan) (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) (𝓡 line.dim) (planeToLine i) x v = 0 ↔
      EuclideanSpace.proj (𝕜 := ℝ) i (mfderiv (𝓡 2) (𝓡 2) planeDiffeo x v) = 0 := by
  have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (planeCoord i) x :=
    (contMDiff_planeCoord i).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (𝓡 2) (𝓡 line.dim) (planeToLine i) x :=
    (ContMDiffMap.contMDiff (planeToLine i)).mdifferentiableAt (by simp)
  rw [← mfderiv_planeCoord]
  constructor
  · intro h
    have e : planeCoord i = lineCoord ∘ planeToLine i := by
      funext z
      exact (lineCoord_planeToLine i z).symm
    have hl : MDifferentiableAt (𝓡 line.dim) 𝓘(ℝ, ℝ) lineCoord (planeToLine i x) :=
      contMDiff_lineCoord.mdifferentiableAt (by simp)
    rw [e, mfderiv_comp_apply x hl hp v, h]
    exact map_zero _
  · intro h
    have e : ⇑(planeToLine i) = linePoint ∘ planeCoord i := rfl
    have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 line.dim) linePoint (planeCoord i x) :=
      contMDiff_linePoint.mdifferentiableAt (by simp)
    rw [e, mfderiv_comp_apply x hl hc v, h]
    exact map_zero _

/-- The differential of a function on the euclidean plane which vanishes on a line kills the
direction of the line. -/
theorem eq_zero_of_hasFDerivAt_of_forall_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {p e : EuclideanSpace ℝ (Fin 2)}
    (hL : HasFDerivAt f L p) (hf : ∀ s : ℝ, f (p + s • e) = 0) : L e = 0 := by
  have hline : HasDerivAt (fun s : ℝ => p + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hL' : HasFDerivAt f L ((fun s : ℝ => p + s • e) 0) := by
    simpa using hL
  have hD : HasDerivAt (fun s : ℝ => f (p + s • e)) (L e) 0 := hL'.comp_hasDerivAt (0 : ℝ) hline
  have h0 : HasDerivAt (fun s : ℝ => f (p + s • e)) 0 0 := by
    have e0 : (fun s : ℝ => f (p + s • e)) = fun _ => (0 : ℝ) := funext hf
    rw [e0]
    exact hasDerivAt_const _ _
  exact hD.unique h0

/-- The map of the plane exchanging the two coordinates. -/
def planeSwapHom : planeMan ⟶ planeMan :=
  (⟨fun z => planePoint (planeCoord 1 z) (planeCoord 0 z),
    contMDiff_planePoint_comp (contMDiff_planeCoord 1) (contMDiff_planeCoord 0)⟩ :
    C^∞⟮𝓡 2, planeMan; 𝓡 2, planeMan⟯)

theorem planeCoord_planeSwapHom (i : Fin 2) (z : planeMan) :
    planeCoord i (planeSwapHom z) = planeCoord (Equiv.swap 0 1 i) z := by
  fin_cases i
  · exact (planeCoord_planePoint_zero _ _).trans (by simp)
  · exact (planeCoord_planePoint_one _ _).trans (by simp)

theorem planeSwapHom_comp_self : planeSwapHom ≫ planeSwapHom = 𝟙 planeMan := by
  refine ContMDiffMap.ext fun z => ?_
  change planePoint (planeCoord 1 (planeSwapHom z)) (planeCoord 0 (planeSwapHom z)) = z
  rw [planeCoord_planeSwapHom, planeCoord_planeSwapHom, Equiv.swap_apply_right,
    Equiv.swap_apply_left, planePoint_planeCoord]

theorem isOpenEmbedding_planeSwapHom :
    StructuredManifoldSite.IsOpenEmbedding (S := manSite) planeSwapHom :=
  haveI : IsIso (C := manSite.C) planeSwapHom :=
    ⟨planeSwapHom, planeSwapHom_comp_self, planeSwapHom_comp_self⟩
  isOpenEmbedding_of_isIso (S := manSite) planeSwapHom

/-- The automorphism of the plane over the point exchanging the two coordinates. -/
def planeSwap : planeOverPoint ⟶ planeOverPoint :=
  ⟨ObjectProperty.homMk (Arrow.homMk planeSwapHom (𝟙 point) (isTerminalPoint.hom_ext _ _)),
    pullbackOpenEmbedding_of_isPullback (IsPullback.id_horiz planeToPoint)
      (Eq.subst (motive := fun f : (planeMan : manSite.C) ⟶ (planeMan : manSite.C) =>
          StructuredManifoldSite.IsOpenEmbedding (S := manSite) f)
        ((Category.comp_id _).symm.trans
          ((IsPullback.id_horiz planeToPoint).lift_fst planeSwapHom planeToPoint
            (isTerminalPoint.hom_ext _ _))).symm
        isOpenEmbedding_planeSwapHom)⟩

theorem planeSwap_left : manSite.reduction.map planeSwap.hom.hom.left = planeSwapHom := rfl

/-- A point of the plane lies over the point `u` of the line, for the map given by the `i`-th
coordinate, exactly when its `i`-th coordinate is the coordinate of `u`. -/
theorem planeToLine_eq_iff (i : Fin 2) (x : planeMan) (u : line) :
    planeToLine i x = u ↔ planeCoord i x = lineCoord u := by
  constructor
  · rintro rfl
    exact (lineCoord_planeToLine i x).symm
  · intro h
    rw [← linePoint_lineCoord u, ← h]
    rfl

/-- A smooth function on the plane is differentiable in the global chart. -/
theorem hasFDerivAt_comp_planeDiffeo_symm {g : planeMan → ℝ}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g) (x : planeMan) :
    HasFDerivAt (g ∘ planeDiffeo.symm) (fderiv ℝ (g ∘ planeDiffeo.symm) (planeDiffeo x))
      (planeDiffeo x) :=
  ((hg.comp planeDiffeo.symm.contMDiff).contDiff.differentiable
    (by simp)).differentiableAt.hasFDerivAt

/-- The derivative, in the global chart, of a coordinate of the plane shifted by a constant. -/
theorem hasFDerivAt_planeCoord_sub (i : Fin 2) (a : ℝ) (x : planeMan) :
    HasFDerivAt ((fun z => planeCoord i z - a) ∘ planeDiffeo.symm)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (planeDiffeo x) := by
  have e : (fun z => planeCoord i z - a) ∘ planeDiffeo.symm =
      fun y : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.proj (𝕜 := ℝ) i y - a := by
    funext y
    simp [planeCoord]
  rw [e]
  exact (ContinuousLinearMap.hasFDerivAt _).sub_const a

theorem hasFDerivAt_proj (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.proj (𝕜 := ℝ) i y)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
  ContinuousLinearMap.hasFDerivAt _

/-- The function `x ^ 2 - exp y` on the plane. -/
def sqSubExp (z : planeMan) : ℝ := planeCoord 0 z ^ 2 - Real.exp (planeCoord 1 z)

theorem contMDiff_sqSubExp : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ sqSubExp :=
  ((contDiff_fst.pow 2).sub (Real.contDiff_exp.comp contDiff_snd)).contMDiff.comp
    (ContMDiff.prodMk_space (contMDiff_planeCoord 0) (contMDiff_planeCoord 1))

/-- The derivative of `x ^ 2 - exp y` in the global chart of the plane. -/
theorem hasFDerivAt_sqSubExp (x : planeMan) :
    HasFDerivAt (sqSubExp ∘ planeDiffeo.symm)
      ((2 * planeCoord 0 x) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
        Real.exp (planeCoord 1 x) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (planeDiffeo x) := by
  have e : sqSubExp ∘ planeDiffeo.symm = fun y : EuclideanSpace ℝ (Fin 2) =>
      EuclideanSpace.proj (𝕜 := ℝ) 0 y ^ 2 - Real.exp (EuclideanSpace.proj (𝕜 := ℝ) 1 y) := by
    funext y
    simp [sqSubExp, planeCoord]
  have eL : (2 * planeCoord 0 x) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
      Real.exp (planeCoord 1 x) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
      (2 • EuclideanSpace.proj (𝕜 := ℝ) 0 (planeDiffeo x) ^ (2 - 1)) •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
      Real.exp (EuclideanSpace.proj (𝕜 := ℝ) 1 (planeDiffeo x)) •
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    simp [planeCoord]
  rw [e, eL]
  exact HasFDerivAt.sub (HasFDerivAt.pow (hasFDerivAt_proj 0 _) 2)
    (HasFDerivAt.exp (hasFDerivAt_proj 1 _))

/-- The function `exp (-x) + y ^ 2 * exp x` on the plane. -/
def expAddSqMulExp (z : planeMan) : ℝ :=
  Real.exp (-planeCoord 0 z) + planeCoord 1 z ^ 2 * Real.exp (planeCoord 0 z)

theorem expAddSqMulExp_pos (z : planeMan) : 0 < expAddSqMulExp z :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

theorem contMDiff_expAddSqMulExp : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ expAddSqMulExp :=
  (((Real.contDiff_exp.comp contDiff_fst.neg).add
    ((contDiff_snd.pow 2).mul (Real.contDiff_exp.comp contDiff_fst))).contMDiff.comp
      (ContMDiff.prodMk_space (contMDiff_planeCoord 0) (contMDiff_planeCoord 1)) :)

/-- The derivative of `exp (-x) + y ^ 2 * exp x` in the global chart of the plane. -/
theorem hasFDerivAt_expAddSqMulExp (x : planeMan) :
    HasFDerivAt (expAddSqMulExp ∘ planeDiffeo.symm)
      ((-Real.exp (-planeCoord 0 x) + planeCoord 1 x ^ 2 * Real.exp (planeCoord 0 x)) •
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (2 * planeCoord 1 x * Real.exp (planeCoord 0 x)) •
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (planeDiffeo x) := by
  have e : expAddSqMulExp ∘ planeDiffeo.symm = fun y : EuclideanSpace ℝ (Fin 2) =>
      Real.exp (-EuclideanSpace.proj (𝕜 := ℝ) 0 y) +
        EuclideanSpace.proj (𝕜 := ℝ) 1 y ^ 2 * Real.exp (EuclideanSpace.proj (𝕜 := ℝ) 0 y) := by
    funext y
    simp [expAddSqMulExp, planeCoord]
  rw [e]
  refine (HasFDerivAt.add (HasFDerivAt.exp (HasFDerivAt.neg (hasFDerivAt_proj 0 _)))
    (HasFDerivAt.mul (HasFDerivAt.pow (hasFDerivAt_proj 1 _) 2)
      (HasFDerivAt.exp (hasFDerivAt_proj 0 _)))).congr_fderiv ?_
  ext y
  simp [planeCoord]
  ring

end StructuredManifoldSite.Sanity
