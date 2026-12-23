/-
Families of diffeomorphisms from the identity preserve orientations.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Virtual.ThickenedBoundary
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Smooth families of diffeomorphisms and orientations

## Main results

* `Manifold.Orientation.preserves_of_diffeomorph_family`
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

private theorem orientation_map_symm_eq {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (e : V ≃ₗ[ℝ] V) {a b : _root_.Orientation ℝ V ι} (h : _root_.Orientation.map ι e a = b) :
    _root_.Orientation.map ι e.symm b = a := by
  rw [← h]
  exact (_root_.Orientation.map ι e).symm_apply_apply a

/-- Linear maps which differ by equivalences that keep the orientations carry the same ones. -/
private theorem carriesOrientation_iff {L₀ L : E →L[ℝ] E'}
    {a : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))}
    {b b' : _root_.Orientation ℝ E' (Fin (Module.finrank ℝ E'))}
    (A : E ≃ₗ[ℝ] E) (B : E' ≃ₗ[ℝ] E') (hA : _root_.Orientation.map _ A a = a)
    (hB : _root_.Orientation.map _ B b = b') (hL : ∀ v, L₀ (A v) = B (L v)) :
    CarriesOrientation (E := E) (E' := E') a b L ↔
      CarriesOrientation (E := E) (E' := E') a b' L₀ := by
  have hL' : ∀ v, L (A.symm v) = B.symm (L₀ v) := fun v => by
    rw [LinearEquiv.eq_symm_apply, ← hL, A.apply_symm_apply]
  constructor
  · intro h
    exact CarriesOrientation.of_conj (E := E) (E' := E') A.symm B.symm
      (orientation_map_symm_eq A hA) (orientation_map_symm_eq B hB) h hL'
  · intro h
    exact CarriesOrientation.of_conj (E := E) (E' := E') A B hA hB h hL

/-- Near a bijective member, a continuous family of linear maps differs from that member by
equivalences that keep the orientations. -/
private theorem eventually_exists_equiv [FiniteDimensional ℝ E] {D : ℝ → E →L[ℝ] E'} {t₀ : ℝ}
    (hD : ContinuousAt D t₀) (hb : Function.Bijective (D t₀)) :
    ∀ᶠ t in 𝓝 t₀, ∃ A : E ≃ₗ[ℝ] E,
      (∀ a : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)),
        _root_.Orientation.map _ A a = a) ∧ ∀ v, D t₀ (A v) = D t v := by
  obtain ⟨e, he⟩ : ∃ e : E ≃L[ℝ] E', ∀ v, e v = D t₀ v :=
    ⟨(LinearEquiv.ofBijective (D t₀ : E →ₗ[ℝ] E') hb).toContinuousLinearEquiv, fun _ => rfl⟩
  have hC : Continuous fun B : E →L[ℝ] E' => (e.symm : E' →L[ℝ] E).comp B :=
    ((ContinuousLinearMap.compL ℝ E E' E) (e.symm : E' →L[ℝ] E)).continuous
  have hG : Continuous fun B : E →L[ℝ] E' => ((e.symm : E' →L[ℝ] E).comp B).det :=
    ContinuousLinearMap.continuous_det.comp hC
  have hc : ContinuousAt (fun t => ((e.symm : E' →L[ℝ] E).comp (D t)).det) t₀ :=
    ContinuousAt.comp (f := D)
      (g := fun B : E →L[ℝ] E' => ((e.symm : E' →L[ℝ] E).comp B).det) hG.continuousAt hD
  have hid : (e.symm : E' →L[ℝ] E).comp (D t₀) = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => by
      change e.symm (D t₀ v) = v
      rw [← he, e.symm_apply_apply]
  have h1 : 0 < ((e.symm : E' →L[ℝ] E).comp (D t₀)).det := by
    rw [hid]
    change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
    rw [LinearMap.det_id]
    exact one_pos
  filter_upwards [hc.eventually (lt_mem_nhds h1)] with t ht
  obtain ⟨A, hA⟩ : ∃ A : E ≃ₗ[ℝ] E, ∀ v, A v = e.symm (D t v) :=
    ⟨LinearMap.equivOfDetNeZero
      (((e.symm : E' →L[ℝ] E).comp (D t) : E →L[ℝ] E) : E →ₗ[ℝ] E) (ne_of_gt ht), fun _ => rfl⟩
  have hAl : (A : E →ₗ[ℝ] E) =
      (((e.symm : E' →L[ℝ] E).comp (D t) : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    LinearMap.ext fun v => hA v
  refine ⟨A, fun a => ?_, fun v => ?_⟩
  · refine (_root_.Orientation.map_eq_iff_det_pos a A (Fintype.card_fin _)).2 ?_
    rw [hAl]
    exact ht
  · rw [hA, ← he, e.apply_symm_apply]

/-- For a family of maps `f t` which is jointly `C¹`, preserving orientation at a fixed point `x₀`
is locally constant in the parameter where the differential is bijective. -/
private theorem eventually_preservesAt_iff [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hbij : Function.Bijective (mfderiv I I' (f t₀) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f t₀) x₀) := by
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
  have hb : Function.Bijective (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀) :=
    (congrArg (fun L : E →L[ℝ] E' => Function.Bijective L) hD₀).mpr hbij
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [eventually_exists_equiv hD hb, h5, h7] with t ht3 ht5 ht7
  obtain ⟨A, hA, hAD⟩ := ht3
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v : E, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t v =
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
    rw [h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  exact carriesOrientation_iff (E := E) (E' := E') (L₀ := mfderiv I I' (f t₀) x₀)
    (L := mfderiv I I' (f t) x₀) A B' (hA (o.toFun x₀)) hB'o
    (fun v => (congrArg (fun L : E →L[ℝ] E' => L (A v)) hD₀).symm.trans
      ((hAD v).trans (hDx v)))

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have hl : IsLocallyConstant fun t => o.PreservesAt o' (f t) x₀ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
      (eventually_preservesAt_iff (hf s) (hbij s)).mono fun _ h => propext h
  exact (hl.apply_eq_of_preconnectedSpace t₀ t).mp h₀

end Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The diffeomorphisms of a smooth family of diffeomorphisms of a manifold that starts at the
identity preserve every orientation of the manifold. -/
theorem Orientation.preserves_of_diffeomorph_family (o : Orientation I M)
    (ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl I M ∞) (t : ℝ) : o.Preserves o (ψ t) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  intro p
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine Orientation.PreservesAt.of_family (f := fun s => ψ s) (t₀ := 0)
    (fun s => ?_) (fun s => ?_) ?_ t
  · exact (hψ.of_le (by simp)).contMDiffAt
  · exact (((ψ s).isLocalDiffeomorph p).mfderivToContinuousLinearEquiv hn0).bijective
  · rw [h0]
    exact Orientation.preserves_diffeomorph_refl _ p

end Manifold
