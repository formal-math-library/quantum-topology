/-
Transport of orientations of manifolds along maps with bijective differential: pull-back and
descent.
-/
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Transport of orientations along local diffeomorphisms

Let `f : M → M'` be a `C¹` map between manifolds, possibly over different models, whose
differential is bijective at every point.

* Pull-back.  For an orientation `o'` of `M'`, the orientations `(df_x)⁻¹ (o' (f x))` of the
  tangent spaces of `M` are locally constant in charts
  (`Manifold.Orientation.eventually_map_tangentCoordChange_congr_symm`), so they form an
  orientation of `M`, the only one that `f` carries to `o'`
  (`Manifold.Orientation.Preserves.eq_left`).
* Descent.  If `f` is moreover open and surjective, an orientation `o` of `M` such that the
  differentials of `f` at any two points of a fibre carry `o` to the same orientation induces an
  orientation `o.descend f …` of `M'`, the only one to which `f` carries `o`
  (`Manifold.Orientation.preserves_descend`, `Manifold.Orientation.eq_descend_of_preserves`).
  The hypothesis holds when the transition germs of `f` preserve `o`
  (`Manifold.Orientation.carriesOrientation_mfderiv_of_eventually_comp_eq`); for a surjective
  local diffeomorphism this is `Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph`.
  This is how a manifold glued from oriented pieces is oriented.

Both rest on `Manifold.Orientation.eventually_exists_congr_eq_of_contMDiffAt`: read in fixed
charts, the differential of a `C¹` map carries a given orientation to a given orientation on an
open set of points.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Transport of orientations around a commuting square of linear equivalences
`C ∘ B = D ∘ A`, with a renaming of the index type along an equality. -/
theorem Orientation.reindex_map_map_eq {V₁ V₂ V₃ V₄ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃] [AddCommGroup V₄]
    [Module ℝ V₄] {n₁ n₂ : ℕ} (h : n₁ = n₂) (A : V₁ ≃ₗ[ℝ] V₂) (B : V₁ ≃ₗ[ℝ] V₃)
    (C : V₃ ≃ₗ[ℝ] V₄) (D : V₂ ≃ₗ[ℝ] V₄) (hcomm : ∀ v, C (B v) = D (A v))
    (p : _root_.Orientation ℝ V₁ (Fin n₁)) :
    _root_.Orientation.reindex ℝ V₄ (finCongr h)
        (_root_.Orientation.map (Fin n₁) C (_root_.Orientation.map (Fin n₁) B p)) =
      _root_.Orientation.map (Fin n₂) D
        (_root_.Orientation.reindex ℝ V₂ (finCongr h) (_root_.Orientation.map (Fin n₁) A p)) := by
  have hBC : B.trans C = A.trans D := LinearEquiv.ext hcomm
  rw [← Orientation.reindex_map_apply, ← Orientation.map_trans_apply,
    ← Orientation.map_trans_apply, hBC]

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- If the differential of a `C¹` map `f` at `x₀` carries an orientation `w` of the model vector
space to `w'`, then so does, for every `x` near `x₀`, the differential of `f` at `x` read in the
preferred charts at `x₀` and `f x₀`. -/
theorem Orientation.eventually_exists_congr_eq_of_contMDiffAt [FiniteDimensional ℝ E]
    {f : M → M'} {x₀ : M} (hf : ContMDiffAt I I' 1 f x₀)
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))}
    (h : CarriesOrientation w w' (mfderiv I I' f x₀)) :
    ∀ᶠ x in 𝓝 x₀, ∃ C : E ≃ₗ[ℝ] E',
      (∀ v, C v = tangentCoordChange I' (f x) (f x₀) (f x)
        (mfderiv I I' f x (tangentCoordChange I x₀ x x v))) ∧
      _root_.Orientation.congr C w = w' := by
  have hL : ContinuousAt (inTangentCoordinates I I' id f (mfderiv I I' f) x₀) x₀ :=
    (hf.mfderiv_const (m := 0) le_rfl).continuousAt
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hfx₀ : f x₀ ∈ (chartAt H' (f x₀)).source := mem_chart_source H' (f x₀)
  have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds hx₀
  have h2 : ∀ᶠ x in 𝓝 x₀, f x ∈ (chartAt H' (f x₀)).source :=
    hf.continuousAt.eventually ((chartAt H' (f x₀)).open_source.mem_nhds hfx₀)
  have h0 : inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x₀ = mfderiv I I' f x₀ := by
    ext v
    rw [inTangentCoordinates_eq (I := I) (I' := I') id f (mfderiv I I' f) hx₀ hfx₀]
    change tangentCoordChange I' (f x₀) (f x₀) (f x₀)
      (mfderiv I I' f x₀ (tangentCoordChange I x₀ x₀ x₀ v)) = _
    rw [tangentCoordChange_self (mem_extChartAt_source (I := I) x₀)]
    exact tangentCoordChange_self (mem_extChartAt_source (I := I') (f x₀))
  have h3 : ∀ᶠ x in 𝓝 x₀, CarriesOrientation w w'
      (inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x) := by
    refine hL.eventually ?_
    rw [h0]
    exact CarriesOrientation.eventually h
  filter_upwards [h3, h1, h2] with x hx hx1 hx2
  obtain ⟨C, hC, hCw⟩ := hx
  refine ⟨C, fun v => ?_, hCw⟩
  rw [hC, inTangentCoordinates_eq (I := I) (I' := I') id f (mfderiv I I' f) hx1 hx2]
  rfl

/-- Local constancy of a pulled-back orientation.  Let `f : M → M'` be `C¹` at `x₀` and let
`e x` be, for every `x`, the differential of `f` at `x` as a linear equivalence.  For an
orientation `o'` of `M'`, the orientations `(e x)⁻¹ (o' (f x))` of the tangent spaces of `M`
are, near `x₀`, carried to the one at `x₀` by the coordinate change to the chart at `x₀`. -/
theorem Orientation.eventually_map_tangentCoordChange_congr_symm [FiniteDimensional ℝ E]
    (o' : Orientation I' M') {f : M → M'} {x₀ : M} (hf : ContMDiffAt I I' 1 f x₀)
    (e : ∀ x, TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (f x))
    (he : ∀ x v, e x v = mfderiv I I' f x v) :
    ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) A
          ((_root_.Orientation.congr (e x)).symm (o'.toFun (f x))) =
        (_root_.Orientation.congr (e x₀)).symm (o'.toFun (f x₀)) := by
  have hcar : CarriesOrientation (E := E) (E' := E')
      ((_root_.Orientation.congr (e x₀)).symm (o'.toFun (f x₀))) (o'.toFun (f x₀))
      (mfderiv I I' f x₀) :=
    ⟨e x₀, he x₀, (_root_.Orientation.congr (e x₀)).apply_symm_apply _⟩
  have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  filter_upwards [Orientation.eventually_exists_congr_eq_of_contMDiffAt hf hcar,
    hf.continuousAt.eventually (o'.locally_const (f x₀)), h1] with x hx hD hx1
  obtain ⟨C, hC, hCw⟩ := hx
  obtain ⟨D, hD, hDo⟩ := hD
  have hB : ∀ v : E, (e x).trans (D.trans C.symm) v = tangentCoordChange I x x₀ x v := by
    intro v
    refine (LinearEquiv.symm_apply_eq C).2 ?_
    refine Eq.trans ?_ (hC _).symm
    refine (hD _).trans (congrArg (tangentCoordChange I' (f x) (f x₀) (f x)) ?_)
    exact (he x v).trans (congrArg (mfderiv I I' f x)
      ((tangentCoordChangeEquiv (I := I) hx1).symm_apply_apply v).symm)
  refine ⟨(e x).trans (D.trans C.symm), hB, ?_⟩
  refine (_root_.Orientation.congr C).injective ?_
  refine Eq.trans ?_ hCw.symm
  have hp : _root_.Orientation.congr (e x)
      ((_root_.Orientation.congr (e x)).symm (o'.toFun (f x))) = o'.toFun (f x) :=
    (_root_.Orientation.congr (e x)).apply_symm_apply _
  refine Eq.trans ?_ hDo
  refine Eq.trans ?_ (congrArg (_root_.Orientation.map (Fin (finrank ℝ E')) D) hp)
  exact Orientation.reindex_map_map_eq C.finrank_eq (e x) ((e x).trans (D.trans C.symm)) C D
    (fun v => C.apply_symm_apply _) _

/-- Local constancy of a pushed-forward orientation.  Let `f : M → M'` be `C¹` at `x₀` and send
neighbourhoods of `x₀` to neighbourhoods of `f x₀`, let `o` be an orientation of `M`, and let
`τ` assign an orientation to every tangent space of `M'` in such a way that for `x` near `x₀` the
differential of `f` at `x` is an isomorphism carrying `o` at `x` to `τ` at `f x`.  Then near
`f x₀` the orientations `τ y` are carried to `τ (f x₀)` by the coordinate change to the chart at
`f x₀`. -/
theorem Orientation.eventually_map_tangentCoordChange_of_congr [FiniteDimensional ℝ E]
    (o : Orientation I M) {f : M → M'} {x₀ : M} (hf : ContMDiffAt I I' 1 f x₀)
    (hopen : ∀ U ∈ 𝓝 x₀, f '' U ∈ 𝓝 (f x₀))
    (τ : ∀ y : M', _root_.Orientation ℝ (TangentSpace I' y) (Fin (finrank ℝ E')))
    (hτ : ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (f x),
      (∀ v, A v = mfderiv I I' f x v) ∧ _root_.Orientation.congr A (o.toFun x) = τ (f x)) :
    ∀ᶠ y in 𝓝 (f x₀), ∃ B : TangentSpace I' y ≃ₗ[ℝ] TangentSpace I' (f x₀),
      (∀ v, B v = tangentCoordChange I' y (f x₀) y v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E')) B (τ y) = τ (f x₀) := by
  have hcar : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (τ (f x₀))
      (mfderiv I I' f x₀) := hτ.self_of_nhds
  have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  have hU := hopen _ ((Orientation.eventually_exists_congr_eq_of_contMDiffAt hf hcar).and
    ((o.locally_const x₀).and (hτ.and h1)))
  filter_upwards [hU] with y hy
  obtain ⟨x, ⟨⟨C, hC, hCw⟩, ⟨G, hG, hGo⟩, ⟨A, hA, hAτ⟩, hx1⟩, rfl⟩ := hy
  have hB : ∀ v : E', A.symm.trans (G.trans C) v = tangentCoordChange I' (f x) (f x₀) (f x) v := by
    intro v
    refine (hC _).trans (congrArg (tangentCoordChange I' (f x) (f x₀) (f x)) ?_)
    refine Eq.trans (congrArg (mfderiv I I' f x) ?_) ((hA _).symm.trans (A.apply_symm_apply v))
    exact (congrArg (tangentCoordChange I x₀ x x) (hG _)).trans
      ((tangentCoordChangeEquiv (I := I) hx1).symm_apply_apply _)
  refine ⟨A.symm.trans (G.trans C), hB, ?_⟩
  refine Eq.trans (congrArg (_root_.Orientation.map (Fin (finrank ℝ E')) _) hAτ.symm) ?_
  refine Eq.trans ?_ hCw
  refine Eq.trans ?_ (congrArg (_root_.Orientation.congr C) hGo)
  exact (Orientation.reindex_map_map_eq C.finrank_eq A G C (A.symm.trans (G.trans C))
    (fun v => congrArg (fun t => C (G t)) (A.symm_apply_apply v).symm) (o.toFun x)).symm

/-- The orientation induced on the target of a surjective local diffeomorphism.  Let `q : M → M'`
be a surjective open `C¹` map with bijective differentials, and let `o` be an orientation of `M`
such that at any two points with the same image the differentials of `q` carry `o` to the same
orientation.  Then `o.descend q …` is the orientation of `M'` whose value at `y` is the image of
`o` at a point of the fibre over `y` under the differential of `q`. -/
def Orientation.descend [FiniteDimensional ℝ E] (o : Orientation I M) (q : M → M')
    (hq : ContMDiff I I' 1 q) (hopen : IsOpenMap q) (hsurj : Function.Surjective q)
    (hbij : ∀ x, Function.Bijective (mfderiv I I' q x))
    (hinv : ∀ x y, q x = q y → ∀ w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E')),
      CarriesOrientation (E := E) (E' := E') (o.toFun x) w' (mfderiv I I' q x) →
        CarriesOrientation (E := E) (E' := E') (o.toFun y) w' (mfderiv I I' q y)) :
    Orientation I' M' where
  toFun y := _root_.Orientation.congr
    (LinearEquiv.ofBijective (mfderiv I I' q (Function.surjInv hsurj y)).toLinearMap (hbij _))
    (o.toFun (Function.surjInv hsurj y))
  locally_const y₀ := by
    obtain ⟨x₀, rfl⟩ := hsurj y₀
    refine Orientation.eventually_map_tangentCoordChange_of_congr o (hq x₀)
      (fun U hU => hopen.image_mem_nhds hU) _ (Filter.Eventually.of_forall fun x => ?_)
    exact hinv _ x (Function.surjInv_eq hsurj (q x)) _ ⟨_, fun v => rfl, rfl⟩

/-- The submersion onto the target carries `o` to the descended orientation. -/
theorem Orientation.preserves_descend [FiniteDimensional ℝ E] (o : Orientation I M) (q : M → M')
    (hq : ContMDiff I I' 1 q) (hopen : IsOpenMap q) (hsurj : Function.Surjective q)
    (hbij : ∀ x, Function.Bijective (mfderiv I I' q x))
    (hinv : ∀ x y, q x = q y → ∀ w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E')),
      CarriesOrientation (E := E) (E' := E') (o.toFun x) w' (mfderiv I I' q x) →
        CarriesOrientation (E := E) (E' := E') (o.toFun y) w' (mfderiv I I' q y)) :
    o.Preserves (o.descend q hq hopen hsurj hbij hinv) q := fun x =>
  hinv _ x (Function.surjInv_eq hsurj (q x)) _ ⟨_, fun _ => rfl, rfl⟩

/-- Two orientations of the target to which a surjective map carries one orientation of the
source are equal. -/
theorem Orientation.Preserves.eq_of_surjective {o : Orientation I M} {o' o'' : Orientation I' M'}
    {q : M → M'} (h : o.Preserves o' q) (h' : o.Preserves o'' q)
    (hsurj : Function.Surjective q) : o' = o'' := by
  refine Orientation.ext fun y => ?_
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨A, hA, hAo⟩ := h x
  obtain ⟨A', hA', hA'o⟩ := h' x
  have hAA' : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  subst hAA'
  exact hAo.symm.trans hA'o

/-- The descended orientation is the only orientation of the target to which the map carries
the given orientation of the source. -/
theorem Orientation.eq_descend_of_preserves [FiniteDimensional ℝ E] {o : Orientation I M}
    {q : M → M'} (hq : ContMDiff I I' 1 q) (hopen : IsOpenMap q)
    (hsurj : Function.Surjective q) (hbij : ∀ x, Function.Bijective (mfderiv I I' q x))
    (hinv : ∀ x y, q x = q y → ∀ w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E')),
      CarriesOrientation (E := E) (E' := E') (o.toFun x) w' (mfderiv I I' q x) →
        CarriesOrientation (E := E) (E' := E') (o.toFun y) w' (mfderiv I I' q y))
    {o' : Orientation I' M'} (h : o.Preserves o' q) :
    o' = o.descend q hq hopen hsurj hbij hinv :=
  h.eq_of_surjective (o.preserves_descend q hq hopen hsurj hbij hinv) hsurj

/-- Two orientations of the source that a map carries to one orientation of the target are
equal. -/
theorem Orientation.Preserves.eq_left {o₁ o₂ : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} (h₁ : o₁.Preserves o' f) (h₂ : o₂.Preserves o' f) : o₁ = o₂ := by
  refine Orientation.ext fun x => ?_
  obtain ⟨A, hA, hAo⟩ := h₁ x
  obtain ⟨A', hA', hA'o⟩ := h₂ x
  have hAA' : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  subst hAA'
  exact (_root_.Orientation.congr A).injective (hAo.trans hA'o.symm)

omit [IsManifold I' 1 M'] in
/-- Invariance under a transition.  Let `φ` be a self-map of `M` with `q ∘ φ = q` near `x` that
preserves the orientation `o` at `x`.  If the differential of `q` at `x` carries `o` to an
orientation `w'`, then so does the differential of `q` at `φ x`. -/
theorem Orientation.carriesOrientation_mfderiv_of_eventually_comp_eq {o : Orientation I M}
    {q : M → M'} {φ : M → M} {x : M} (hφq : ∀ᶠ z in 𝓝 x, q (φ z) = q z)
    (hφd : MDifferentiableAt I I φ x) (hqd : MDifferentiableAt I I' q (φ x))
    (hφo : o.PreservesAt o φ x) {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))}
    (h : CarriesOrientation (E := E) (E' := E') (o.toFun x) w' (mfderiv I I' q x)) :
    CarriesOrientation (E := E) (E' := E') (o.toFun (φ x)) w' (mfderiv I I' q (φ x)) := by
  obtain ⟨A, hA, hAw⟩ := h
  obtain ⟨P, hP, hPo⟩ := hφo
  have hd : mfderiv I I' q x = (mfderiv I I' q (φ x)).comp (mfderiv I I φ x) := by
    have h1 : mfderiv I I' (q ∘ φ) x = mfderiv I I' q x :=
      Filter.EventuallyEq.mfderiv_eq hφq
    rw [← h1]
    exact mfderiv_comp x hqd hφd
  refine ⟨P.symm.trans A, fun v => ?_, ?_⟩
  · refine (hA _).trans ?_
    rw [hd]
    refine congrArg (mfderiv I I' q (φ x)) ?_
    exact (hP _).symm.trans (P.apply_symm_apply v)
  · refine Eq.trans ?_ hAw
    refine Eq.trans (congrArg (_root_.Orientation.congr (P.symm.trans A)) hPo.symm) ?_
    refine Eq.trans (_root_.Orientation.congr_trans_apply P (P.symm.trans A) (o.toFun x)).symm ?_
    have hPA : P.trans (P.symm.trans A) = A :=
      LinearEquiv.ext fun v => congrArg A (P.symm_apply_apply v)
    rw [hPA]
    rfl

omit [IsManifold I 1 M] [IsManifold I' 1 M'] in
/-- The differential of a local diffeomorphism of class `C^n`, `n ≠ 0`, is bijective. -/
theorem _root_.IsLocalDiffeomorphAt.bijective_mfderiv {n : WithTop ℕ∞} {f : M → M'} {x : M}
    (hf : IsLocalDiffeomorphAt I I' n f x) (hn : n ≠ 0) :
    Function.Bijective (mfderiv I I' f x) :=
  (hf.mfderivToContinuousLinearEquiv hn).bijective

/-- Descent of an orientation along a surjective local diffeomorphism `q : M → M'`.  If for any
two points `x`, `y` with `q x = q y` there is a map `φ`, differentiable at `x`, with `φ x = y`
and `q ∘ φ = q` near `x`, that preserves the orientation `o` of `M` at `x`, then there is exactly
one orientation of `M'` to which `q` carries `o`. -/
theorem Orientation.existsUnique_preserves_of_isLocalDiffeomorph [FiniteDimensional ℝ E]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (o : Orientation I M) {q : M → M'}
    (hq : IsLocalDiffeomorph I I' n q) (hsurj : Function.Surjective q)
    (htrans : ∀ x y, q x = q y → ∃ φ : M → M, φ x = y ∧ (∀ᶠ z in 𝓝 x, q (φ z) = q z) ∧
      MDifferentiableAt I I φ x ∧ o.PreservesAt o φ x) :
    ∃! o' : Orientation I' M', o.Preserves o' q := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hq1 : ContMDiff I I' 1 q := hq.contMDiff.of_le hn
  have hbij : ∀ x, Function.Bijective (mfderiv I I' q x) := fun x =>
    (hq x).bijective_mfderiv hn0
  have hinv : ∀ x y, q x = q y → ∀ w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E')),
      CarriesOrientation (E := E) (E' := E') (o.toFun x) w' (mfderiv I I' q x) →
        CarriesOrientation (E := E) (E' := E') (o.toFun y) w' (mfderiv I I' q y) := by
    intro x y hxy w' h
    obtain ⟨φ, rfl, hφq, hφd, hφo⟩ := htrans x y hxy
    exact Orientation.carriesOrientation_mfderiv_of_eventually_comp_eq hφq hφd
      ((hq1 (φ x)).mdifferentiableAt one_ne_zero) hφo h
  exact ⟨o.descend q hq1 hq.isOpenMap hsurj hbij hinv,
    o.preserves_descend q hq1 hq.isOpenMap hsurj hbij hinv,
    fun o' h => Orientation.eq_descend_of_preserves hq1 hq.isOpenMap hsurj hbij hinv h⟩

end Manifold
