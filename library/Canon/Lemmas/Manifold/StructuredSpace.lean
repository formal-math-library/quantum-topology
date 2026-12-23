/-
The three-space over the point, as an object of the site of submersions with fibres of dimension
three over cartesian spaces, for the site of ordinary smooth manifolds.
-/
import Canon.Lemmas.Manifold.StructuredPlane

/-!
# The three-space over the point

For the site of ordinary smooth manifolds (`StructuredManifoldSite.Sanity.manSite`) this file
provides the euclidean three-space `spaceMan` with its global chart `spaceDiffeo`, its coordinates
`spaceCoord` and its points `spacePoint`, and

* the object `spaceOverPoint` of `manSite.FEmb 3` given by the map of the three-space to the
  point;
* for a smooth function `c` of one variable, the functions `spaceHeight c i`, the coordinates of
  the three-space with the third one measured from the graph `z = c y`, and for a set `s` of
  coordinates the map `spaceLevels c s` formed by those in `s`: it is smooth
  (`contMDiff_spaceLevels`) and its differential is onto at every point
  (`exists_mfderiv_spaceLevels_eq`).
-/

open CategoryTheory Limits Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite.Sanity

open SmallSmoothManifoldCat.Sanity

/-- An injection of the euclidean three-space into the line, which names its points. -/
def spaceInj (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  nonempty_prod_embedding.some (nonempty_prod_embedding.some (z 0, z 1), z 2)

/-- The map `spaceInj` of the euclidean three-space to the line is injective. -/
theorem spaceInj_injective : Function.Injective spaceInj := by
  intro z w h
  have h' := nonempty_prod_embedding.some.injective h
  simp only [Prod.mk.injEq] at h'
  have h'' := nonempty_prod_embedding.some.injective h'.1
  simp only [Prod.mk.injEq] at h''
  ext i
  fin_cases i
  exacts [h''.1, h''.2, h'.2]

/-- The three-space, as a small smooth manifold. -/
abbrev spaceMan : SmallSmoothManifoldCat :=
  ofEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 3 (ContinuousLinearEquiv.refl ℝ _) _
    spaceInj_injective

/-- The global chart of the three-space. -/
def spaceDiffeo : Diffeomorph (𝓡 3) (𝓡 3) spaceMan (EuclideanSpace ℝ (Fin 3)) ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

/-- The map of the three-space to the point. -/
def spaceToPoint : spaceMan ⟶ point := ContMDiffMap.const default

/-- The three-space is its product with the point. -/
def spaceProdPoint : spaceMan ≅ spaceMan ⨯ point where
  hom := prod.lift (𝟙 _) spaceToPoint
  inv := prod.fst
  hom_inv_id := prod.lift_fst _ _
  inv_hom_id := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
    (isTerminalPoint.hom_ext _ _)

/-- The map of the three-space to the point is a submersion with fibres of dimension three for the
site of smooth manifolds. -/
theorem isSubmersion_spaceToPoint :
    StructuredManifoldSite.IsSubmersion (S := manSite) 3 spaceToPoint := by
  have hid : ∀ M : SmallSmoothManifoldCat,
      StructuredManifoldSite.IsOpenEmbedding (S := manSite) (𝟙 M) := fun M =>
    (manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_id M)
  refine manSite.topology.superset_covering ?_ (manSite.topology.top_mem _)
  intro W g _
  refine ⟨_, g, 𝟙 _, ⟨hid _, spaceMan, point, 𝟙 _, spaceProdPoint,
    ⟨spaceDiffeo⟩, ⟨0, point_isDiffeomorphicEuclidean_zero⟩, hid _,
    isTerminalPoint.hom_ext _ _⟩, Category.comp_id g⟩

/-- The three-space over the point: a submersion with fibres of dimension three. -/
def spaceOverPoint : manSite.FEmb 3 :=
  ⟨⟨Arrow.mk spaceToPoint, isSubmersion_spaceToPoint, ⟨0, point_isDiffeomorphicEuclidean_zero⟩⟩⟩

/-- The `i`-th coordinate of a point of the three-space. -/
def spaceCoord (i : Fin 3) (z : spaceMan) : ℝ := spaceDiffeo z i

/-- The point of the three-space with the coordinates `(a, b, c)`. -/
def spacePoint (a b c : ℝ) : spaceMan := spaceDiffeo.symm (WithLp.toLp 2 ![a, b, c])

/-- The first coordinate of the point `spacePoint a b c` is `a`. -/
@[simp]
theorem spaceCoord_spacePoint_zero (a b c : ℝ) : spaceCoord 0 (spacePoint a b c) = a := by
  simp [spaceCoord, spacePoint]

/-- The second coordinate of the point `spacePoint a b c` is `b`. -/
@[simp]
theorem spaceCoord_spacePoint_one (a b c : ℝ) : spaceCoord 1 (spacePoint a b c) = b := by
  simp [spaceCoord, spacePoint]

/-- The third coordinate of the point `spacePoint a b c` is `c`. -/
@[simp]
theorem spaceCoord_spacePoint_two (a b c : ℝ) : spaceCoord 2 (spacePoint a b c) = c := by
  simp [spaceCoord, spacePoint]

/-- Each coordinate of the three-space is a smooth function. -/
theorem contMDiff_spaceCoord (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (spaceCoord i) :=
  (ContinuousLinearMap.contMDiff
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).comp spaceDiffeo.contMDiff

/-- Each coordinate of the three-space is a continuous function. -/
theorem continuous_spaceCoord (i : Fin 3) : Continuous (spaceCoord i) :=
  (contMDiff_spaceCoord i).continuous

/-- A curve in the three-space with continuous coordinates is continuous. -/
theorem continuous_spacePoint_comp {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : Continuous fun t => spacePoint (a t) (b t) (c t) := by
  have h : Continuous fun t => (WithLp.toLp 2 ![a t, b t, c t] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [ha, hb, hc]
  exact spaceDiffeo.symm.continuous.comp h

/-- The `i`-th coordinate of the three-space, the third one measured from the graph `z = c y`. -/
def spaceHeight (c : ℝ → ℝ) (i : Fin 3) (z : spaceMan) : ℝ :=
  spaceCoord i z - if i = 2 then c (spaceCoord 1 z) else 0

/-- For `i ≠ 2`, the function `spaceHeight c i` is the coordinate `spaceCoord i`. -/
theorem spaceHeight_of_ne (c : ℝ → ℝ) {i : Fin 3} (h : i ≠ 2) (z : spaceMan) :
    spaceHeight c i z = spaceCoord i z := by
  rw [spaceHeight, if_neg h, sub_zero]

/-- The function `spaceHeight c 2` is the third coordinate minus the value of `c` at the second
coordinate. -/
theorem spaceHeight_two (c : ℝ → ℝ) (z : spaceMan) :
    spaceHeight c 2 z = spaceCoord 2 z - c (spaceCoord 1 z) := by
  rw [spaceHeight, if_pos rfl]

/-- The coordinates of the three-space in the directions of `s`, the third one measured from the
graph `z = c y`. -/
def spaceLevels (c : ℝ → ℝ) (s : Finset (Fin 3)) (z : spaceMan) : ↥s → ℝ :=
  fun i => spaceHeight c i z

/-- For a smooth function `c`, each function `spaceHeight c i` on the three-space is smooth. -/
theorem contMDiff_spaceHeight {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (spaceHeight c i) := by
  by_cases h : i = 2
  · subst h
    have e : spaceHeight c 2 = fun z => spaceCoord 2 z - c (spaceCoord 1 z) :=
      funext (spaceHeight_two c)
    rw [e]
    exact (contDiff_fst.sub (hc.comp contDiff_snd)).contMDiff.comp
      (ContMDiff.prodMk_space (contMDiff_spaceCoord 2) (contMDiff_spaceCoord 1))
  · have e : spaceHeight c i = spaceCoord i := funext (spaceHeight_of_ne c h)
    rw [e]
    exact contMDiff_spaceCoord i

/-- For a smooth function `c`, the map `spaceLevels c s` on the three-space is smooth. -/
theorem contMDiff_spaceLevels {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (s : Finset (Fin 3)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ↥s → ℝ) ∞ (spaceLevels c s) :=
  contMDiff_pi_space.2 fun i => contMDiff_spaceHeight hc i

/-- The differential of the coordinates of the three-space in the directions of `s`, the third
one measured from a graph `z = c y`, is onto at every point. -/
theorem exists_mfderiv_spaceLevels_eq {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (s : Finset (Fin 3))
    (x : spaceMan) (w : ↥s → ℝ) :
    ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ↥s → ℝ) (spaceLevels c s) x v = w := by
  classical
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun j => EuclideanSpace.proj j
  let A : EuclideanSpace ℝ (Fin 3) → (↥s → ℝ) :=
    fun y i => y i - if (i : Fin 3) = 2 then c (y 1) else 0
  let L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] (↥s → ℝ) := fun y =>
    ContinuousLinearMap.pi fun i : ↥s =>
      pr i - if (i : Fin 3) = 2 then (deriv c (y 1)) • pr 1 else 0
  have hA : ∀ y, HasFDerivAt A (L y) y := fun y => by
    refine hasFDerivAt_pi.2 fun i => ?_
    by_cases h : (i : Fin 3) = 2
    · simp only [if_pos h]
      have hc' : HasDerivAt c (deriv c (y 1)) (pr 1 y) :=
        (hc.differentiable (by simp)).differentiableAt.hasDerivAt
      exact (pr i).hasFDerivAt.sub (hc'.comp_hasFDerivAt y (pr 1).hasFDerivAt)
    · simp only [if_neg h, sub_zero]
      exact (pr i).hasFDerivAt
  let e := (spaceDiffeo.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) spaceDiffeo x :=
    spaceDiffeo.contMDiff.mdifferentiableAt (by simp)
  let w' : Fin 3 → ℝ := fun j => if h : j ∈ s then w ⟨j, h⟩ else 0
  let u : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![w' 0, w' 1, w' 2 + deriv c (spaceDiffeo x 1) * w' 1]
  have hu : L (spaceDiffeo x) u = w := by
    funext i
    obtain ⟨j, hj⟩ := i
    have hw : w' j = w ⟨j, hj⟩ := dif_pos hj
    rw [← hw]
    fin_cases j <;> simp [L, pr, u]
  refine ⟨e.symm u, ?_⟩
  have hcomp : spaceLevels c s = A ∘ spaceDiffeo := rfl
  rw [hcomp, ((hA (spaceDiffeo x)).hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv]
  change L (spaceDiffeo x) (mfderiv (𝓡 3) (𝓡 3) spaceDiffeo x (e.symm u)) = w
  have : mfderiv (𝓡 3) (𝓡 3) spaceDiffeo x (e.symm u) = u := e.apply_symm_apply u
  rw [this, hu]

/-- The differential of a coordinate of the three-space, the third one measured from a graph
`z = c y`, is onto at every point. -/
theorem exists_mfderiv_spaceHeight_eq {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (i : Fin 3)
    (x : spaceMan) (w : ℝ) :
    ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (spaceHeight c i) x v = w := by
  obtain ⟨v, hv⟩ := exists_mfderiv_spaceLevels_eq hc {i} x fun _ => w
  exact ⟨v, (mfderiv_pi_apply (M := spaceMan) (contMDiff_spaceLevels hc {i}) x v
    ⟨i, Finset.mem_singleton_self i⟩).symm.trans (congrFun hv _)⟩

end StructuredManifoldSite.Sanity
