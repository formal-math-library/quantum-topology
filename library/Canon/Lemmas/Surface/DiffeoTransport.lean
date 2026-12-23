/-
Transport of orientation-preserving diffeomorphisms along a diffeomorphism between manifolds
over different models.
-/
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Conjugation by a diffeomorphism

Let `Φ : M → N` be a diffeomorphism between smooth manifolds, possibly modelled on different
spaces.  Conjugation `f ↦ Φ⁻¹ ∘ f ∘ Φ` is a homomorphism from the self-homeomorphisms of `N` to
those of `M`.  When `Φ` preserves orientations and `M` has no boundary, it carries
orientation-preserving diffeomorphisms of `N` to orientation-preserving diffeomorphisms of `M`;
and two self-maps of `N` are homotopic as soon as their conjugates are.

## Main definitions and results

* `Surface.conjHomeo e`: conjugation by a homeomorphism `e : M ≃ₜ N`, as a homomorphism of
  groups of self-homeomorphisms.
* `Surface.conjHomeo_mem_diffeoGroup`: conjugation by an orientation-preserving diffeomorphism
  carries `Surface.diffeoGroup o' ∅` into `Surface.diffeoGroup o ∅`.
* `Surface.homotopic_of_conjHomeo`: homotopies descend along conjugation.
* `Surface.fixedPoints_conjHomeo`: the fixed points of the conjugate are the preimages of the
  fixed points.
-/

open scoped Manifold ContDiff

namespace Surface

section Homeomorph

variable {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]

/-- Conjugation by a homeomorphism `e : M ≃ₜ N`: the self-homeomorphism `f` of `N` goes to the
self-homeomorphism `e⁻¹ ∘ f ∘ e` of `M`. -/
def conjHomeo (e : M ≃ₜ N) : (N ≃ₜ N) →* (M ≃ₜ M) where
  toFun f := (e.trans f).trans e.symm
  map_one' := by
    ext x
    simp
  map_mul' f g := by
    ext x
    simp

/-- The conjugate `e⁻¹ ∘ f ∘ e`, evaluated at a point. -/
theorem conjHomeo_apply (e : M ≃ₜ N) (f : N ≃ₜ N) (x : M) :
    conjHomeo e f x = e.symm (f (e x)) :=
  rfl

/-- The inverse of the conjugate `e⁻¹ ∘ f ∘ e`, evaluated at a point. -/
theorem conjHomeo_symm_apply (e : M ≃ₜ N) (f : N ≃ₜ N) (x : M) :
    (conjHomeo e f).symm x = e.symm (f.symm (e x)) :=
  rfl

/-- Conjugation by a homeomorphism is injective. -/
theorem conjHomeo_injective (e : M ≃ₜ N) : Function.Injective (conjHomeo e) := by
  intro f g h
  ext y
  have h1 := congrArg (fun k : M ≃ₜ M => e (k (e.symm y))) h
  simpa [conjHomeo_apply] using h1

/-- The fixed points of the conjugate `e⁻¹ ∘ f ∘ e` are the preimages under `e` of the fixed
points of `f`. -/
theorem fixedPoints_conjHomeo (e : M ≃ₜ N) (f : N ≃ₜ N) :
    Function.fixedPoints (conjHomeo e f) = e.symm '' Function.fixedPoints f := by
  ext x
  constructor
  · intro hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    have h1 : e.symm (f (e x)) = x := hx
    exact e.symm.injective (h1.trans (e.symm_apply_apply x).symm)
  · rintro ⟨y, hy, rfl⟩
    change e.symm (f (e (e.symm y))) = e.symm y
    rw [e.apply_symm_apply, hy]

/-- The conjugate `e⁻¹ ∘ f ∘ e` has as many fixed points as `f`. -/
theorem ncard_fixedPoints_conjHomeo (e : M ≃ₜ N) (f : N ≃ₜ N) :
    (Function.fixedPoints (conjHomeo e f)).ncard = (Function.fixedPoints f).ncard := by
  rw [fixedPoints_conjHomeo, Set.ncard_image_of_injective _ e.symm.injective]

/-- Homotopies descend along conjugation: if the conjugates of `f` and `g` by a homeomorphism
are homotopic, then so are `f` and `g`. -/
theorem homotopic_of_conjHomeo (e : M ≃ₜ N) {f g : N ≃ₜ N}
    (h : (conjHomeo e f : C(M, M)).Homotopic (conjHomeo e g : C(M, M))) :
    (f : C(N, N)).Homotopic (g : C(N, N)) := by
  have key : ∀ k : N ≃ₜ N, (k : C(N, N)) =
      ((e : C(M, N)).comp (conjHomeo e k : C(M, M))).comp (e.symm : C(N, M)) := by
    intro k
    ext y
    simp [conjHomeo_apply]
  rw [key f, key g]
  exact ((ContinuousMap.Homotopic.refl (e : C(M, N))).comp h).comp
    (ContinuousMap.Homotopic.refl (e.symm : C(N, M)))

end Homeomorph

section Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N}

/-- The inverse of an orientation-preserving diffeomorphism preserves orientation. -/
theorem preserves_diffeomorph_symm (Φ : M ≃ₘ^∞⟮I, I'⟯ N) (hΦ : o.Preserves o' Φ) :
    o'.Preserves o Φ.symm := by
  intro y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  have hid : o.PreservesAt o (Φ.symm ∘ Φ) x := by
    have h : (Φ.symm ∘ Φ : M → M) = id := funext Φ.symm_apply_apply
    rw [h]
    exact Manifold.Orientation.preservesAt_id o x
  exact Manifold.Orientation.PreservesAt.of_comp_right (hΦ x) hid
    ((Φ.symm.contMDiff.mdifferentiable (by simp)) (Φ x))
    ((Φ.contMDiff.mdifferentiable (by simp)) x)

/-- Conjugation by an orientation-preserving diffeomorphism `Φ : M → N` carries the
orientation-preserving diffeomorphisms of `N` to orientation-preserving diffeomorphisms of `M`,
when `M` has no boundary and no points are marked. -/
theorem conjHomeo_mem_diffeoGroup [BoundarylessManifold I M] (Φ : M ≃ₘ^∞⟮I, I'⟯ N)
    (hΦ : o.Preserves o' Φ) {f : N ≃ₜ N} (hf : f ∈ diffeoGroup o' (∅ : Set N)) :
    conjHomeo Φ.toHomeomorph f ∈ diffeoGroup o (∅ : Set M) := by
  have hfs : ContMDiff I' I' ∞ f := contMDiff_of_mem_diffeoGroup hf
  have hfi : ContMDiff I' I' ∞ f.symm := contMDiff_symm_of_mem_diffeoGroup hf
  have hfo : o'.Preserves o' f := hf.1.1.2.2
  have hΦs := preserves_diffeomorph_symm Φ hΦ
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, Set.image_empty _⟩
  · exact Φ.symm.contMDiff.comp (hfs.comp Φ.contMDiff)
  · exact Φ.symm.contMDiff.comp (hfi.comp Φ.contMDiff)
  · intro x
    have h1 : o.PreservesAt o' (f ∘ Φ) x :=
      Manifold.Orientation.PreservesAt.comp (hfo (Φ x)) (hΦ x)
        ((hfs.mdifferentiable (by simp)) (Φ x)) ((Φ.contMDiff.mdifferentiable (by simp)) x)
    exact Manifold.Orientation.PreservesAt.comp (g := Φ.symm) (f := f ∘ Φ) (hΦs (f (Φ x))) h1
      ((Φ.symm.contMDiff.mdifferentiable (by simp)) (f (Φ x)))
      (((hfs.comp Φ.contMDiff).mdifferentiable (by simp)) x)
  · intro x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (Set.notMem_empty x)

end Diffeomorph

end Surface
