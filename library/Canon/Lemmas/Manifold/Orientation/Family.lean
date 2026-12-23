/-
Smooth families of maps that preserve orientation.
-/
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Orientation in a smooth family of maps

The times at which a member of a smooth family of local diffeomorphisms preserves orientation at a
point form an open and closed set.

## Main results

* `Manifold.Orientation.preserves_of_family`: the maps of a smooth family preserve orientation
  when the first one does.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- If, at the time `t₀`, a member of a smooth family of maps carries the orientation at `p` to
the one at its image, then so do the members at all nearby times. -/
theorem Orientation.eventually_carriesOrientation_family (o o' : Orientation I M)
    {F : ℝ → M → M} (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry F)) (p : M) {t₀ : ℝ}
    (h : CarriesOrientation (E := E) (E' := E) (o.toFun p) (o'.toFun (F t₀ p))
      (mfderiv I I (F t₀) p)) :
    ∀ᶠ t in 𝓝 t₀, CarriesOrientation (E := E) (E' := E) (o.toFun p) (o'.toFun (F t p))
      (mfderiv I I (F t) p) := by
  have hD : ContinuousAt (inTangentCoordinates I I (fun _ : ℝ => p) (fun t => F t p)
      (fun t => mfderiv I I (F t) p) t₀) t₀ :=
    (ContMDiffAt.mfderiv (n := ∞) (m := 0) F (fun _ => p) hF.contMDiffAt contMDiffAt_const
      (by simp)).continuousAt
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  have hcont : ContinuousAt (fun t => F t p) t₀ :=
    (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hself : ∀ v, tangentCoordChange I p p p v = v := fun v =>
    tangentCoordChange_self (by rw [extChartAt_source]; exact hp)
  have key : ∀ t, F t p ∈ (chartAt H (F t₀ p)).source → ∀ v,
      inTangentCoordinates I I (fun _ : ℝ => p) (fun t => F t p)
        (fun t => mfderiv I I (F t) p) t₀ t v =
      tangentCoordChange I (F t p) (F t₀ p) (F t p) (mfderiv I I (F t) p v) := fun t ht v => by
    have := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => p) (fun t => F t p)
      (fun t => mfderiv I I (F t) p) (x₀ := t₀) (x := t) hp ht
    exact (congrArg (fun L : E →L[ℝ] E => L v) this).trans
      (congrArg (fun w => tangentCoordChange I (F t p) (F t₀ p) (F t p) (mfderiv I I (F t) p w))
        (hself v))
  have h0 : inTangentCoordinates I I (fun _ : ℝ => p) (fun t => F t p)
      (fun t => mfderiv I I (F t) p) t₀ t₀ = mfderiv I I (F t₀) p := by
    refine ContinuousLinearMap.ext fun v => (key t₀ (mem_chart_source H _) v).trans ?_
    exact tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source H _)
  have h3 : ∀ᶠ t in 𝓝 t₀, CarriesOrientation (E := E) (E' := E) (o.toFun p) (o'.toFun (F t₀ p))
      (inTangentCoordinates I I (fun _ : ℝ => p) (fun t => F t p)
        (fun t => mfderiv I I (F t) p) t₀ t) := by
    refine hD.eventually ?_
    rw [h0]
    exact CarriesOrientation.eventually h
  have h4 : ∀ᶠ t in 𝓝 t₀, F t p ∈ (chartAt H (F t₀ p)).source :=
    hcont.eventually ((chartAt H (F t₀ p)).open_source.mem_nhds (mem_chart_source H _))
  filter_upwards [h3, h4, hcont.eventually (o'.locally_const (F t₀ p))] with t ht3 ht4 ht5
  obtain ⟨B, hB, hBo⟩ := ht5
  have hDL : ∀ v, inTangentCoordinates I I (fun _ : ℝ => p) (fun t => F t p)
      (fun t => mfderiv I I (F t) p) t₀ t v = B (mfderiv I I (F t) p v) := fun v =>
    (key t ht4 v).trans (hB _).symm
  exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B
    (DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _)
    hBo ht3 hDL

/-- The maps of a smooth family with bijective differentials preserve orientation if the first
one does. -/
theorem Orientation.preserves_of_family (o : Orientation I M) {F : ℝ → M → M}
    (hF : ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry F))
    (hbij : ∀ t p, Function.Bijective (mfderiv I I (F t) p)) (h0 : o.Preserves o (F 0)) (t : ℝ) :
    o.Preserves o (F t) := by
  intro p
  let S : Set ℝ := {t | CarriesOrientation (E := E) (E' := E) (o.toFun p) (o.toFun (F t p))
    (mfderiv I I (F t) p)}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun t₀ ht =>
    Orientation.eventually_carriesOrientation_family o o hF p ht
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t₀ ht
    have h1 := (carriesOrientation_or_neg (E := E) (E' := E) (o.toFun p) (o.toFun (F t₀ p))
      (hbij t₀ p)).resolve_left ht
    filter_upwards [Orientation.eventually_carriesOrientation_family o (-o) hF p h1] with t h2 h3
    exact CarriesOrientation.not_neg (E := E) (E' := E) h3 h2
  have : t ∈ S := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0 p⟩).ge (mem_univ t)
  exact this

end Manifold
