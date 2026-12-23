/-
Orientation along families of maps.
-/
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Orientation along families of maps

* `Manifold.Orientation.PreservesAt.eventually_param`: for a family of maps `f t` which is jointly
  `C¹`, preserving orientation at a fixed point `x₀` is an open condition on the parameter `t`.
* `Manifold.Orientation.PreservesAt.of_family`: a jointly `C¹` family of maps whose differentials at
  a fixed point `x₀` are all bijective preserves orientation at `x₀` for every value of the
  parameter as soon as it does so for one value.
-/

open scoped Manifold Topology ContDiff
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For a family of maps `f t` which is jointly `C¹`, preserving orientation at a fixed point `x₀`
is an open condition on the parameter `t`. -/
theorem Orientation.PreservesAt.eventually_param [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (h : o.PreservesAt o' (f t₀) x₀) : ∀ᶠ t in 𝓝 t₀, o.PreservesAt o' (f t) x₀ := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have h3 : ∀ᶠ t in 𝓝 t₀, CarriesOrientation (E := E) (E' := E') (o.toFun x₀)
      (o'.toFun (f t₀ x₀)) (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
      B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
    (by rw [_root_.Orientation.map_refl]; rfl) hB'o ht3 hDx

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have hopen : ∀ o'' : Orientation I' M', IsOpen {s : ℝ | o.PreservesAt o'' (f s) x₀} := by
    intro o''
    rw [isOpen_iff_mem_nhds]
    intro s hs
    exact Orientation.PreservesAt.eventually_param (hf s) hs
  by_contra hcon
  have hneg : o.PreservesAt (-o') (f t) x₀ :=
    (Orientation.preservesAt_or_neg o o' (hbij t)).resolve_left hcon
  have hcover : (Set.univ : Set ℝ) ⊆ {s | o.PreservesAt o' (f s) x₀} ∪
      {s | o.PreservesAt (-o') (f s) x₀} := fun s _ =>
    Orientation.preservesAt_or_neg o o' (hbij s)
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_univ _ _ (hopen o') (hopen (-o')) hcover
    ⟨t₀, trivial, h₀⟩ ⟨t, trivial, hneg⟩
  exact hz1.not_neg hz2

end Manifold
