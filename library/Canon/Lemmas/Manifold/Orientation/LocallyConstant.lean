/-
Maps that carry one orientation to another: the condition is open, hence it propagates over
connected sets.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Orientation preservation is locally constant

For a `C¹` map `f` between oriented manifolds, the condition that the differential of `f` at `x`
is a linear isomorphism carrying the orientation at `x` to the orientation at `f x` (the
condition of `Manifold.Orientation.Preserves` at the single point `x`) is open in `x`.  Where the
differential is bijective, the failure of the condition is the same condition for the reversed
orientation of the target, so it is open as well.  Hence on a preconnected open set on which `f`
is `C¹` with bijective differential the condition holds everywhere as soon as it holds at one
point.

## Main results

* `Manifold.CarriesOrientation`: a continuous linear map between the model vector spaces is a
  linear isomorphism carrying a given orientation to a given orientation.
* `Manifold.CarriesOrientation.eventually`: this is an open condition on the linear map.
* `Manifold.Orientation.eventually_carriesOrientation_mfderiv`: the pointwise condition is open
  along a `C¹` map.
* `Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected`: propagation over a
  preconnected open set.
* `Manifold.Orientation.carriesOrientation_mfderiv_of_eq_id`: a map fixing a point with identity
  differential there satisfies the condition at that point.
-/

open scoped Manifold Topology ContDiff
open Module

namespace Manifold

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Transporting an orientation along a linear equivalence commutes with reindexing it. -/
theorem Orientation.reindex_map_apply {ι ι' : Type*} {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] (e : V₁ ≃ₗ[ℝ] V₂) (g : ι ≃ ι')
    (x : _root_.Orientation ℝ V₁ ι) :
    _root_.Orientation.reindex ℝ V₂ g (_root_.Orientation.map ι e x) =
      _root_.Orientation.map ι' e (_root_.Orientation.reindex ℝ V₁ g x) := by
  induction x using Module.Ray.ind with
  | h v hv => rfl

/-- The continuous linear map `L : E → E'` is a linear isomorphism that carries the orientation
`w` of `E` to the orientation `w'` of `E'`.  This is the condition imposed on the differential at
each point by `Manifold.Orientation.Preserves`. -/
def CarriesOrientation (w : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))) (L : E →L[ℝ] E') : Prop :=
  ∃ A : E ≃ₗ[ℝ] E', (∀ v, A v = L v) ∧
    _root_.Orientation.reindex ℝ E' (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A w) = w'

/-- The identity carries every orientation to itself. -/
theorem CarriesOrientation.id (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    CarriesOrientation w w (ContinuousLinearMap.id ℝ E) := by
  refine ⟨LinearEquiv.refl ℝ E, fun v => rfl, ?_⟩
  rw [_root_.Orientation.map_refl]
  exact Orientation.reindex_finCongr_self _ _

/-- Carrying a given orientation to a given orientation is an open condition on a continuous
linear map between finite-dimensional spaces: nearby maps are again isomorphisms, and the
determinant of the comparison with the given map stays positive. -/
theorem CarriesOrientation.eventually [FiniteDimensional ℝ E]
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L₀ : E →L[ℝ] E'}
    (h : CarriesOrientation w w' L₀) : ∀ᶠ L in 𝓝 L₀, CarriesOrientation w w' L := by
  obtain ⟨A₀, hA₀, h₀⟩ := h
  have : FiniteDimensional ℝ E' := A₀.finiteDimensional
  let S : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (A₀.symm : E' →ₗ[ℝ] E)
  have hcont : Continuous fun L : E →L[ℝ] E' => (S.comp L).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp continuous_id)
  have h1 : S.comp L₀ = ContinuousLinearMap.id ℝ E := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, S,
      LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe]
    rw [← hA₀ v, LinearEquiv.symm_apply_apply]
  have h2 : (0 : ℝ) < (S.comp L₀).det := by
    rw [h1]
    simp [ContinuousLinearMap.det]
  have h3 : ∀ᶠ L in 𝓝 L₀, (0 : ℝ) < (S.comp L).det :=
    hcont.continuousAt.eventually (lt_mem_nhds h2)
  filter_upwards [h3] with L hL
  have hL' : LinearMap.det ((S.comp L : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 := ne_of_gt hL
  let B : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero _ hL'
  have hB : ∀ v, B v = A₀.symm (L v) := fun v => rfl
  have hBdet : 0 < LinearMap.det (B : E →ₗ[ℝ] E) := hL
  have hBw : _root_.Orientation.map (Fin (finrank ℝ E)) B w = w :=
    (_root_.Orientation.map_eq_iff_det_pos w B (by simp)).2 hBdet
  refine ⟨B.trans A₀, fun v => ?_, ?_⟩
  · simp [hB]
  · rw [Orientation.map_trans_apply, hBw]
    exact h₀

/-- A bijective continuous linear map carries a given orientation either to a given orientation
of the target or to the opposite one. -/
theorem carriesOrientation_or_neg [FiniteDimensional ℝ E]
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))) {L : E →L[ℝ] E'}
    (hL : Function.Bijective L) : CarriesOrientation w w' L ∨ CarriesOrientation w (-w') L := by
  let A : E ≃ₗ[ℝ] E' := LinearEquiv.ofBijective (L : E →ₗ[ℝ] E') hL
  have : FiniteDimensional ℝ E' := A.finiteDimensional
  rcases _root_.Orientation.eq_or_eq_neg
    (_root_.Orientation.reindex ℝ E' (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A w)) w' (by simp) with h | h
  · exact Or.inl ⟨A, fun v => rfl, h⟩
  · exact Or.inr ⟨A, fun v => rfl, h⟩

/-- No linear map carries an orientation both to an orientation and to its opposite. -/
theorem CarriesOrientation.not_neg {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L : E →L[ℝ] E'}
    (h : CarriesOrientation w w' L) : ¬ CarriesOrientation w (-w') L := by
  obtain ⟨A, hA, h1⟩ := h
  rintro ⟨A', hA', h2⟩
  have hAA' : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  subst hAA'
  exact Module.Ray.ne_neg_self w' (h1.symm.trans h2)

/-- Change of coordinates: if `D` carries `w₀` to `w₀'`, the automorphisms `B` and `B'` carry `w₁`
to `w₀` and `w₁'` to `w₀'`, and `D ∘ B = B' ∘ L`, then `L` carries `w₁` to `w₁'`. -/
theorem CarriesOrientation.of_conj {w₁ w₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w₁' w₀' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} (B : E ≃ₗ[ℝ] E) (B' : E' ≃ₗ[ℝ] E')
    (hB : _root_.Orientation.map (Fin (finrank ℝ E)) B w₁ = w₀)
    (hB' : _root_.Orientation.map (Fin (finrank ℝ E')) B' w₁' = w₀') {D L : E →L[ℝ] E'}
    (hD : CarriesOrientation w₀ w₀' D) (hDL : ∀ v, D (B v) = B' (L v)) :
    CarriesOrientation w₁ w₁' L := by
  obtain ⟨AD, hAD, hADo⟩ := hD
  refine ⟨B.trans (AD.trans B'.symm), fun v => ?_, ?_⟩
  · simp only [LinearEquiv.trans_apply]
    rw [hAD, hDL, LinearEquiv.symm_apply_apply]
  · rw [Orientation.map_trans_apply, Orientation.map_trans_apply, hB,
      Orientation.reindex_map_apply]
    have h9 : _root_.Orientation.reindex ℝ E' (finCongr AD.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) AD w₀) = w₀' := hADo
    rw [h9, ← hB', ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]

end Linear

section Mfld

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A map preserves orientation exactly when its differential at every point is a linear
isomorphism carrying the orientation there to the orientation at the image point. -/
theorem Orientation.preserves_iff_carriesOrientation (o : Orientation I M)
    (o' : Orientation I' M') (f : M → M') :
    o.Preserves o' f ↔ ∀ x, CarriesOrientation (E := E) (E' := E') (o.toFun x) (o'.toFun (f x))
      (mfderiv I I' f x) :=
  Iff.rfl

/-- If `f` is `C¹` at `x₀` and its differential at `x₀` carries the orientation of `M` at `x₀` to
the orientation of `M'` at `f x₀`, then the same holds at every point near `x₀`. -/
theorem Orientation.eventually_carriesOrientation_mfderiv [FiniteDimensional ℝ E]
    {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'} {x₀ : M}
    (hf : ContMDiffAt I I' 1 f x₀)
    (h : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f x₀))
      (mfderiv I I' f x₀)) :
    ∀ᶠ x in 𝓝 x₀, CarriesOrientation (E := E) (E' := E') (o.toFun x) (o'.toFun (f x))
      (mfderiv I I' f x) := by
  have hD : ContinuousAt (inTangentCoordinates I I' id f (fun x => mfderiv I I' f x) x₀) x₀ :=
    (hf.mfderiv_const (m := 0) le_rfl).continuousAt
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hfx₀ : f x₀ ∈ (chartAt H' (f x₀)).source := mem_chart_source H' (f x₀)
  have hD₀ : inTangentCoordinates I I' id f (fun x => mfderiv I I' f x) x₀ x₀ =
      mfderiv I I' f x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') id f
      (fun x => mfderiv I I' f x) (x₀ := x₀) (x := x₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v :=
      tangentCoordChange_self (by rw [extChartAt_source]; exact hx₀)
    have h2 : ∀ u, tangentCoordChange I' (f x₀) (f x₀) (f x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' f x₀) h1)
  have h3 : ∀ᶠ x in 𝓝 x₀, CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f x₀))
      (inTangentCoordinates I I' id f (fun x => mfderiv I I' f x) x₀ x) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h4 : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds hx₀
  have h5 : ∀ᶠ x in 𝓝 x₀, f x ∈ (chartAt H' (f x₀)).source :=
    hf.continuousAt.eventually ((chartAt H' (f x₀)).open_source.mem_nhds hfx₀)
  have h6 := o.locally_const x₀
  have h7 := hf.continuousAt.eventually (o'.locally_const (f x₀))
  filter_upwards [h3, h4, h5, h6, h7] with x hx3 hx4 hx5 hx6 hx7
  obtain ⟨B, hB, hBo⟩ := hx6
  obtain ⟨B', hB', hB'o⟩ := hx7
  have hxx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hx4' : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hx4
  have hDx : ∀ v, inTangentCoordinates I I' id f (fun x => mfderiv I I' f x) x₀ x (B v) =
      B' (mfderiv I I' f x v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') id f
      (fun x => mfderiv I I' f x) (x₀ := x₀) (x := x) hx4 hx5
    have h8 : tangentCoordChange I x₀ x x (tangentCoordChange I x x₀ x v) = v :=
      (tangentCoordChange_comp (I := I) (w := x) (x := x₀) (y := x) (z := x) (v := v)
        ⟨⟨hxx, hx4'⟩, hxx⟩).trans (tangentCoordChange_self hxx)
    have h9 : inTangentCoordinates I I' id f (fun x => mfderiv I I' f x) x₀ x (B v) =
        tangentCoordChange I' (f x) (f x₀) (f x)
          (mfderiv I I' f x (tangentCoordChange I x₀ x x (B v))) :=
      congrArg (fun L : E →L[ℝ] E' => L (B v)) key
    rw [h9, hB v, hB' (mfderiv I I' f x v)]
    exact congrArg (fun u => tangentCoordChange I' (f x) (f x₀) (f x) (mfderiv I I' f x u)) h8
  exact CarriesOrientation.of_conj (E := E) (E' := E') B B' hBo hB'o hx3 hDx

/-- On a preconnected open set on which `f` is `C¹` with bijective differential, the differential
of `f` carries the orientation of `M` to that of `M'` at every point as soon as it does so at one
point. -/
theorem Orientation.carriesOrientation_mfderiv_of_isPreconnected [FiniteDimensional ℝ E]
    {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'} {U : Set M} (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : ContMDiffOn I I' 1 f U)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv I I' f x)) {x₀ : M} (hx₀ : x₀ ∈ U)
    (h₀ : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f x₀))
      (mfderiv I I' f x₀)) {x : M} (hx : x ∈ U) :
    CarriesOrientation (E := E) (E' := E') (o.toFun x) (o'.toFun (f x)) (mfderiv I I' f x) := by
  have hopen : ∀ o'' : Orientation I' M', IsOpen {y | y ∈ U ∧
      CarriesOrientation (E := E) (E' := E') (o.toFun y) (o''.toFun (f y))
        (mfderiv I I' f y)} := by
    intro o''
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyU, hy⟩
    have h1 := Orientation.eventually_carriesOrientation_mfderiv (o := o) (o' := o'')
      (hf.contMDiffAt (hU.mem_nhds hyU)) hy
    filter_upwards [h1, hU.mem_nhds hyU] with z hz hzU
    exact ⟨hzU, hz⟩
  have hor : ∀ y ∈ U, CarriesOrientation (E := E) (E' := E') (o.toFun y) (o'.toFun (f y))
      (mfderiv I I' f y) ∨ CarriesOrientation (E := E) (E' := E') (o.toFun y)
        ((-o').toFun (f y)) (mfderiv I I' f y) := fun y hy =>
    carriesOrientation_or_neg (E := E) (E' := E') (o.toFun y) (o'.toFun (f y)) (hbij y hy)
  by_contra hcon
  have hneg := (hor x hx).resolve_left hcon
  have hcover : U ⊆ {y | y ∈ U ∧ CarriesOrientation (E := E) (E' := E') (o.toFun y)
      (o'.toFun (f y)) (mfderiv I I' f y)} ∪ {y | y ∈ U ∧ CarriesOrientation (E := E) (E' := E')
        (o.toFun y) ((-o').toFun (f y)) (mfderiv I I' f y)} := by
    intro y hy
    rcases hor y hy with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  obtain ⟨z, -, ⟨-, hz1⟩, ⟨-, hz2⟩⟩ := hc _ _ (hopen o') (hopen (-o')) hcover
    ⟨x₀, hx₀, hx₀, h₀⟩ ⟨x, hx, hx, hneg⟩
  exact CarriesOrientation.not_neg (E := E) (E' := E') hz1 hz2

/-- A self-map of an oriented manifold that fixes the point `x₀` and whose differential at `x₀`
is the identity carries the orientation at `x₀` to the orientation at its image. -/
theorem Orientation.carriesOrientation_mfderiv_of_eq_id (o : Orientation I M) {f : M → M}
    {x₀ : M} (hfx : f x₀ = x₀) (hd : ∀ v : E, mfderiv I I f x₀ v = v) :
    CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f x₀)) (mfderiv I I f x₀) := by
  have h1 : (o.toFun (f x₀) : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o.toFun x₀ := by
    have φ : ∀ z z' : M, z = z' →
        (o.toFun z : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o.toFun z' := by
      rintro z _ rfl
      rfl
    exact φ _ _ hfx
  have h2 : (mfderiv I I f x₀ : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext hd
  rw [h1, h2]
  exact CarriesOrientation.id (E := E) (o.toFun x₀)

end Mfld

end Manifold
