/-
The class of a loop around a hole is not a scalar.
-/
import Canon.Lemmas.SharedLemmasB.UnmarkedSkeins
import Canon.Lemmas.Checks.MullerSkein.TorusBracelets
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Surface.SmoothMulticurveExamples

/-!
# A loop around a hole

The open half-plane without the point `(2, 0)` is a surface without boundary, and the round circle
about this point is a simple loop in it.  In the skein algebra of this surface, which has no marked
points, the class of the loop is not a scalar: it belongs with the unit to the basis of the
multicurves.

## Main definitions and results

* `Published3.RoundLoop.plane`, `Published3.RoundLoop.core`: the surface and the circle.
* `Published3.RoundLoop.exists_isBandOver`: a tangle over the loop.
* `Published3.RoundLoop.mk_ne_algebraMap`: its class is not a scalar.
-/

open Set Skein Skein.MullerSkein Skein.SurfaceDiagram
open scoped Manifold ContDiff

noncomputable section

namespace Published3.RoundLoop

/-- The open half-plane without the point `(2, 0)`. -/
def plane : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  interiorSubset (𝓡∂ 2) (EuclideanHalfSpace 2) ⊓ PuncturedPlane.surface

instance : T2Space plane :=
  have := PuncturedPlane.t2Space_halfSpace
  inferInstance

instance : BoundarylessManifold (𝓡∂ 2) plane :=
  ⟨fun x => (isInteriorPoint_opens_iff x).2 x.2.1⟩

/-- The orientation of the surface as a part of the half-plane. -/
def orientation : Manifold.Orientation (𝓡∂ 2) plane :=
  halfPlaneOrientation.restrictOpens plane

/-- The round circle about the hole. -/
def core : Set plane :=
  Subtype.val ⁻¹' Circle.circle 0

theorem circle_subset : Circle.circle 0 ⊆ (plane : Set (EuclideanHalfSpace 2)) := fun x hx =>
  ⟨by
    obtain ⟨γ, -, -, -, -, hint, hr⟩ := Surface.isSmoothSimpleClosedCurve_circle 0
    obtain ⟨t, rfl⟩ := hr ▸ hx
    exact hint t, PuncturedPlane.circle_subset_surface hx⟩

/-- A tangle stands vertically over the loop. -/
theorem exists_isBandOver : ∃ (T : MarkedTangle (𝓡∂ 2) (∅ : Set plane)) (γ : ℝ → plane),
    γ '' Icc 0 1 = core ∧ IsQuantumBracelet.IsBandOver T γ (fun _ => 0) 1 := by
  obtain ⟨γ, hγ, hper, hinj, heq, hint, hr⟩ :=
    Surface.isSmoothSimpleClosedCurve_preimage_circle circle_subset
  have hb := isBandFamily_verticalBand_const (I := 𝓡∂ 2) (n := 1) (γ := fun _ => γ)
    (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ) (fun _ => hper)
    (fun _ t h0 => one_ne_zero (α := ℝ) (hinj t (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) (by rw [h0]; rfl)))
    (fun _ => heq) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hint)
  refine ⟨linkTangle ∅ Unit hb, γ, ?_, one_pos,
    fun _ ht _ ht' e => eq_or_ends_of_exists_int heq ht ht' e,
    bandSet_verticalBand_eq_image one_pos hper (fun _ => rfl),
    Or.inl (isTangleParam_of_isBandFamily hb _)⟩
  rw [core, ← hr]
  refine subset_antisymm (image_subset_range _ _) ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  rw [← Int.self_sub_floor]
  have h := Function.Periodic.sub_int_mul_eq (f := γ) (c := 1) hper (x := t) ⌊t⌋
  rwa [mul_one] at h

/-- Over a ring which is not zero the class of a tangle over the loop is not a scalar. -/
theorem mk_ne_algebraMap (o : Manifold.Orientation (𝓡∂ 2) plane) {R : Type*} [CommRing R]
    [Nontrivial R] (q : Rˣ) {T : MarkedTangle (𝓡∂ 2) (∅ : Set plane)} {γ : ℝ → plane}
    {η : ℝ → ℝ} {r : ℝ} (hT : IsQuantumBracelet.IsBandOver T γ η r) (hγ : γ '' Icc 0 1 = core)
    (c : R) : mk o ∅ R q T ≠ algebraMap R _ c := by
  obtain ⟨B, hB⟩ := Checks.MullerSkein.exists_algHom_skeinModule
    (by simp) o (∅ : Set plane) R q
  obtain ⟨e, he⟩ := SharedLemmasB.UnmarkedSkeins.exists_linearEquiv_mullerSkein o R q
  have hBe : ∀ x, B x = e x := fun x => by
    induction x using SkeinModule.induction_on with
    | hmk K => rw [hB, he K (RibbonCurl.ofLink ∅ Unit K) rfl]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hsmul a x hx => rw [map_smul, map_smul, hx]
  have hinj : Function.Injective B := fun x y h => e.injective (by rw [← hBe, ← hBe, h])
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R q
  have hcore : Surface.IsSmoothMulticurve core := (Surface.isSmoothSimpleClosedCurve_preimage_circle circle_subset).isSmoothMulticurve
    (Surface.not_boundsSmoothDisk_preimage_circle circle_subset fun x h0 h1 =>
      PuncturedPlane.apply_one_ne_zero ⟨x.1, x.2.2⟩ h0 h1)
  have h0 := hb _ (∅ : Set plane) ⟨Surface.isSmoothMulticurve_empty, rfl⟩
  have h1 := hb _ core ⟨hcore, rfl⟩
  have hone : curveClass o R q (∅ : Set plane) = 1 := by
    rw [curveClass_of_forall_isInteriorPoint o R q (C := (∅ : Set plane)) (fun _ h => h.elim),
      Set.empty_prod, FramedLink.ofSet_empty]
    rfl
  intro h
  rw [Checks.MullerSkein.mk_eq_of_isBandOver hB hT, hγ, ← AlgHom.commutes B] at h
  have h' := hinj h
  rw [Algebra.algebraMap_eq_smul_one, ← hone, ← h0, ← h1] at h'
  have hne : Surface.SmoothMulticurveClass.mk core hcore ≠
      Surface.SmoothMulticurveClass.mk ∅ Surface.isSmoothMulticurve_empty := fun heq => by
    have h2 := (Surface.SmoothMulticurveClass.mk_empty_eq_mk_iff _ hcore).1 heq.symm
    exact Set.eq_empty_iff_forall_notMem.1 h2 ⟨_, circle_subset (Circle.loop_one_mem_circle 0)⟩
      (Circle.loop_one_mem_circle 0)
  have h3 := congrArg (fun v => b.repr v (Surface.SmoothMulticurveClass.mk core hcore)) h'
  simp [hne.symm] at h3

end Published3.RoundLoop
