/-
The surface of a closure of a sutured manifold is a closed surface of the genus of the closure.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology.Basic
import Canon.Lemmas.Manifold.AngularFibre
import Canon.Lemmas.Manifold.OrientedLevel
import Canon.Lemmas.Sutured.ClosureSurface

/-!
# The genus of a closure

The surface `R̄` of a closure of a balanced sutured manifold is a regular fibre of a function to the
circle, so it is a closed oriented surface, and it is connected.  Its genus is the number that its
Euler characteristic gives.

## Main results

* `Sutured.SuturedManifold.Closure.isOfType_surface_iff`: the genus.
-/

open Set Function Topology Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold.Closure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {γ : SuturedManifold o}
  {oY : Manifold.Orientation I Y} {g : ℕ}

/-- The regular fibre over `1` of a function to the circle on an oriented 3-manifold is, if compact
and connected, a closed surface of some genus. -/
private theorem exists_isOfType_fibre [T2Space Y] [BoundarylessManifold I Y] (oY : Manifold.Orientation I Y)
    {θ : Y → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hn : ∀ y, ‖θ y‖ = 1)
    (hr : ∀ y, θ y = 1 → angularForm I θ y ≠ 0) {R : Set Y} (hR : ∀ y, θ y = 1 ↔ y ∈ R)
    (hc : IsCompact R) (hconn : IsConnected R) : ∃ h, Surface.IsOfType R h 0 0 := by
  let U : TopologicalSpace.Opens Y :=
    ⟨{y | 0 < (θ y).re}, isOpen_lt continuous_const (Complex.continuous_re.comp hθ.continuous)⟩
  have hval : ContMDiff I I ∞ (Subtype.val : U → Y) := contMDiff_subtype_val
  have him : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => (θ y).im := Complex.imCLM.contMDiff.comp hθ
  have hone : ∀ x : U, (θ x).im = 0 ↔ θ x = 1 := fun x => by
    refine ⟨fun h => Complex.ext ?_ h, fun h => by simp [h]⟩
    have hx : 0 < (θ x).re := x.2
    rw [← abs_of_pos hx, Complex.abs_re_eq_norm.2 h, hn, Complex.one_re]
  obtain ⟨F, _, _, _, oF, ι, hι, hrange, -, -⟩ := exists_orientedLevel (k := 2)
    (oY.restrictOpens U) (him.comp hval) (fun x _ => BoundarylessManifold.isInteriorPoint)
    (fun x hx => by
      rw [mfderiv_comp x ((him _).mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp)),
        mfderiv_opens_subtype_val]
      exact mfderiv_im_ne_zero (hθ.mdifferentiableAt (by simp)) ((hone x).1 hx)
        (hr x ((hone x).1 hx))) (by simp)
  have e : F ≃ₜ R := (IsEmbedding.subtypeVal.comp hι).toHomeomorph.trans <| Homeomorph.setCongr <| by
    ext y
    rw [range_comp, hrange, mem_image, ← hR]
    refine ⟨?_, fun h => ⟨⟨y, ?_⟩, (hone _).2 h, rfl⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hone x).1 hx
    · show 0 < (θ y).re
      simp [h]
  have := isCompact_iff_compactSpace.1 hc
  have := isConnected_iff_connectedSpace.1 hconn
  have := e.symm.compactSpace
  have := e.symm.t2Space
  have : ConnectedSpace F := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨x⟩ : Nonempty F := inferInstance
  obtain ⟨h, hh⟩ := FurtherTheory.OddTheory.exists_isOfType_connectedComponent
    { carrier := F, orientation := oF } x
  exact ⟨h, (hh.of_homeomorph ((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ x)).trans
    (Homeomorph.Set.univ F))).of_homeomorph e⟩

/-- **The surface `R̄` has the genus of the closure**: for a closure of a balanced sutured manifold
on a manifold without boundary, `R̄` is a closed connected orientable surface of genus `h` if and
only if `h` is `C.genus`. -/
theorem isOfType_surface_iff [T2Space Y] [BoundarylessManifold I Y] (C : γ.Closure oY g)
    (hγ : γ.IsBalanced) {h : ℕ} : Surface.IsOfType C.surface h 0 0 ↔ C.genus = h := by
  have key : ∀ {h : ℕ}, Surface.IsOfType C.surface h 0 0 → C.genus = h := fun {h} hh => by
    have := hh.compactSpace
    rw [genus, hh.eulerCharacteristic_eq_of_compact.2]
    push_cast
    omega
  refine ⟨key, fun e => ?_⟩
  let C₀ : γ.Closure oY := { C with
    le_genus := by simp
    exists_nonseparating := by simp
    balanced := by simp
    closed := by simp }
  obtain ⟨h', hh⟩ := exists_isOfType_fibre oY C.contMDiff_dual C.norm_dual C.dual_regular
    C.dual_eq_one C₀.isCompact_surface (C₀.isConnected_surface hγ.2.2)
  obtain rfl : h = h' := by exact_mod_cast e.symm.trans (key hh)
  exact hh

end Sutured.SuturedManifold.Closure
