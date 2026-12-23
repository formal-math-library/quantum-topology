/-
The fibre of a differentiable local trivialisation of an oriented manifold is orientable.
-/
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.CollaredDomain
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The orientation of the fibre of a trivialisation

Let `f : N → B` be a map of manifolds (boundary and corners allowed) and `e : f⁻¹(U) ≅ U × F` a
local trivialisation which is continuously differentiable in both directions, over a non-empty
base set `U`.  An orientation of `N` induces an orientation of the fibre `F`: it is carried to
the open subset `U × F` of `B × F` by the inverse of `e`, and on the slice `{b} × F` over a point
`b` of `U` every tangent space is the product of the tangent space of `B` at `b`, oriented once
and for all, with a tangent space of `F`, which thereby gets an orientation.

## Main results

* `Orientation.prod_left_cancel`, `Orientation.exists_prod_eq`: for a fixed orientation of
  the first factor, the product orientation is a bijection from the orientations of the second
  factor onto the orientations of the product.
* `Manifold.exists_orientation_slice`: an orientation of an open subset of `S × F` containing
  the slice `{b} × F`, and an orientation of the tangent space of `S` at `b`, give the
  orientation of `F` whose product with the latter is the given orientation along the slice.
* `Manifold.nonempty_orientation_fibre_of_trivialization`: the fibre of a continuously
  differentiable local trivialisation of an oriented manifold is orientable.
* `Manifold3.nonempty_orientation_fibre`: the fibre of a smooth local trivialisation of a map
  from an oriented 3-manifold to the circle is an orientable surface.
-/

open scoped Manifold Topology ContDiff

open Module

namespace Orientation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- Two orientations of the second factor with the same product with an orientation of the
first factor are equal. -/
theorem prod_left_cancel (oE : Orientation R E (Fin (finrank R E)))
    {o o' : Orientation R F (Fin (finrank R F))}
    (h : Orientation.prod oE o = Orientation.prod oE o') : o = o' := by
  rcases Orientation.eq_or_eq_neg o o' (Fintype.card_fin _) with h1 | h1
  · exact h1
  · exfalso
    rw [h1, prod_neg_right] at h
    exact Module.Ray.ne_neg_self _ h.symm

/-- Every orientation of a product is the product of a given orientation of the first factor
with an orientation of the second factor. -/
theorem exists_prod_eq (oE : Orientation R E (Fin (finrank R E)))
    (Ω : Orientation R (E × F) (Fin (finrank R (E × F)))) :
    ∃ oF : Orientation R F (Fin (finrank R F)), Orientation.prod oE oF = Ω := by
  rcases Orientation.eq_or_eq_neg Ω (Orientation.prod oE (finBasis R F).orientation)
    (Fintype.card_fin _) with h | h
  · exact ⟨_, h.symm⟩
  · exact ⟨-(finBasis R F).orientation, by rw [prod_neg_right, h]⟩

end Orientation

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J 1 F]

/-- **The orientation of a slice.**  Let `W` be an open subset of the product `S × F` of two
manifolds that contains the slice `{b} × F`, let `o` be an orientation of `W` and `w` an
orientation of the model vector space of `S`, which is the tangent space of `S` at `b`.  There
is an orientation of `F` whose product with `w`, first factor first, is the value of `o` at
every point `(b, y)` of the slice. -/
theorem exists_orientation_slice (W : TopologicalSpace.Opens (S × F))
    (o : Orientation (I.prod J) W) (b : S) (hb : ∀ y : F, (b, y) ∈ W)
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ oF : Orientation J F, ∀ y : F,
      o.toFun ⟨(b, y), hb y⟩ = _root_.Orientation.prod w
        (show _root_.Orientation ℝ E' (Fin (finrank ℝ E')) from oF.toFun y) := by
  choose τ hτ using fun y : F =>
    _root_.Orientation.exists_prod_eq (F := E') w (o.toFun ⟨(b, y), hb y⟩)
  refine ⟨⟨τ, fun y₀ => ?_⟩, fun y => (hτ y).symm⟩
  have hc : Continuous fun y : F => (⟨(b, y), hb y⟩ : W) :=
    Continuous.subtype_mk (by fun_prop) _
  have h1 := hc.continuousAt.eventually (o.locally_const ⟨(b, y₀), hb y₀⟩)
  have h2 : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H' y₀).source :=
    (chartAt H' y₀).open_source.mem_nhds (mem_chart_source H' y₀)
  filter_upwards [h1, h2] with y hy hy2
  obtain ⟨A, hA, hAo⟩ := hy
  have hy2' : y ∈ (extChartAt J y₀).source := by rwa [extChartAt_source]
  have hcc : ∀ v : E × E', tangentCoordChange (I.prod J) (⟨(b, y), hb y⟩ : W) ⟨(b, y₀), hb y₀⟩
      ⟨(b, y), hb y⟩ v = (v.1, tangentCoordChange J y y₀ y v.2) := by
    intro v
    rw [tangentCoordChange_opens]
    rw [tangentCoordChange_prod (p := (b, y)) (q := (b, y₀)) (z := (b, y))
      ⟨mem_extChartAt_source b, mem_extChartAt_source b⟩ ⟨mem_extChartAt_source y, hy2'⟩]
    exact Prod.ext (tangentCoordChange_self (mem_extChartAt_source b)) rfl
  let A₂ : E' ≃ₗ[ℝ] E' := tangentCoordChangeEquiv (I := J) hy2
  have hAo' : _root_.Orientation.map (Fin (finrank ℝ (E × E')))
      (show (E × E') ≃ₗ[ℝ] (E × E') from A) (_root_.Orientation.prod w (τ y)) =
      _root_.Orientation.prod w (τ y₀) := by
    rw [hτ y, hτ y₀]
    exact hAo
  have hA' : (show (E × E') ≃ₗ[ℝ] (E × E') from A) = (LinearEquiv.refl ℝ E).prodCongr A₂ :=
    LinearEquiv.ext fun v => (hA v).trans (hcc v)
  rw [hA', _root_.Orientation.map_prodCongr_prod, Orientation.map_refl_apply] at hAo'
  exact ⟨A₂, fun v => rfl, _root_.Orientation.prod_left_cancel (F := E') w hAo'⟩

end Manifold

namespace Manifold

open Bundle

universe u u'

variable {E₁ H₁ E₂ H₂ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [TopologicalSpace H₁] {I : ModelWithCorners ℝ E₁ H₁}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H₁ B] [IsManifold I 1 B]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
  {J : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₂ F] [IsManifold J 1 F]
  {E₃ H₃ : Type u'} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {K : ModelWithCorners ℝ E₃ H₃}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₃ N] [IsManifold K 1 N]

/-- **The fibre of a differentiable trivialisation of an oriented manifold is orientable.**  Let
`f : N → B` be a map from an oriented manifold `N` to a manifold `B`, and `e : f⁻¹(U) ≅ U × F` a
local trivialisation with non-empty base set `U` whose fibre `F` is a manifold, such that `e`
and its inverse are continuously differentiable.  Then `F` is orientable.  Boundaries and
corners are allowed in all three manifolds, and no relation between the dimensions is asked:
the differential of the inverse of `e` is invertible at every point of `U × F`. -/
theorem nonempty_orientation_fibre_of_trivialization (o : Orientation K N) {f : N → B}
    (e : Trivialization F f) (hb : e.baseSet.Nonempty)
    (he : ContMDiffOn K (I.prod J) 1 e e.source)
    (he' : ContMDiffOn (I.prod J) K 1 e.toOpenPartialHomeomorph.symm e.target) :
    Nonempty (Orientation J F) := by
  obtain ⟨b, hb⟩ := hb
  let W : TopologicalSpace.Opens (B × F) := ⟨e.target, e.open_target⟩
  let g : W → N := fun w => e.toOpenPartialHomeomorph.symm w.1
  have hg : ContMDiff (I.prod J) K 1 g := he'.comp_contMDiff contMDiff_subtype_val fun w => w.2
  have hg' : ∀ w, Function.Bijective (mfderiv (I.prod J) K g w) := by
    intro w
    have hgw : g w ∈ e.source := e.toOpenPartialHomeomorph.map_target w.2
    have h1 : MDifferentiableAt K (I.prod J) e (g w) :=
      ((he (g w) hgw).contMDiffAt (e.open_source.mem_nhds hgw)).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt (I.prod J) K e.toOpenPartialHomeomorph.symm w.1 :=
      ((he' w.1 w.2).contMDiffAt (e.open_target.mem_nhds w.2)).mdifferentiableAt one_ne_zero
    have h3 : Function.Bijective (mfderiv (I.prod J) K e.toOpenPartialHomeomorph.symm w.1) := by
      refine bijective_mfderiv_of_inverse (g := e) h2 h1 ?_ ?_
      · filter_upwards [e.open_target.mem_nhds w.2] with z hz
        exact e.toOpenPartialHomeomorph.right_inv hz
      · filter_upwards [e.open_source.mem_nhds hgw] with z hz
        exact e.toOpenPartialHomeomorph.left_inv hz
    have h4 : mfderiv (I.prod J) K g w =
        (mfderiv (I.prod J) K e.toOpenPartialHomeomorph.symm w.1).comp
          (mfderiv (I.prod J) (I.prod J) (Subtype.val : W → B × F) w) :=
      mfderiv_comp w h2 ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rw [h4, mfderiv_opens_subtype_val]
    exact h3
  obtain ⟨oF, -⟩ := exists_orientation_slice W (o.comap g hg hg') b
    (fun y => (e.mem_target).2 hb) (finBasis ℝ E₁).orientation
  exact ⟨oF⟩

end Manifold

namespace Manifold3

open Bundle

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- **The fibre of a smooth trivialisation of an oriented 3-manifold over the circle is
orientable.**  Let `e : f⁻¹(U) ≅ U × F` be a local trivialisation, smooth in both directions, of
a map `f` from an oriented 3-manifold `N` to the circle, with non-empty base set `U` and fibre a
smooth surface `F` with boundary.  Then `F` is orientable: the orientation of `N`, carried to
`U × F`, and an orientation of the circle leave an orientation of the second factor. -/
theorem nonempty_orientation_fibre [IsManifold (𝓡∂ 3) ∞ N] (o : Manifold.Orientation (𝓡∂ 3) N)
    (f : C(N, Circle)) {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (e : Trivialization F f) (hb : e.baseSet.Nonempty)
    (he : ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ e e.source)
    (he' : ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ e.toOpenPartialHomeomorph.symm e.target) :
    Nonempty (Manifold.Orientation (𝓡∂ 2) F) :=
  Manifold.nonempty_orientation_fibre_of_trivialization o e hb (he.of_le (by simp))
    (he'.of_le (by simp))

end Manifold3
