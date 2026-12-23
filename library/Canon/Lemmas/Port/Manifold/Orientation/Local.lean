import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Local diffeomorphisms and orientations

A map preserves orientations at a point if its differential there does. For a map with bijective
differentials this is a clopen condition, so it need only be checked at one point of each
connected set, or on a dense set.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology ContDiff

namespace Port

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {o'' : ManifoldOrientation K P}
  {f f' : M → N} {g : N → P} {x : M} {n : ℕ∞ω}

/-- The differential of `f` at `x` carries the orientation at `x` to the one at `f x`. -/
def PreservesOrientationAt (o : ManifoldOrientation I M) (o' : ManifoldOrientation J N)
    (f : M → N) (x : M) : Prop :=
  PreservesOrientation (differential I J f x).toLinearMap (o.orient x) (o'.orient (f x))

theorem preservesOrientationAt_neg_neg_iff :
    PreservesOrientationAt (-o) (-o') f x ↔ PreservesOrientationAt o o' f x :=
  preservesOrientation_neg_iff

theorem preservesOrientationAt_neg_left_iff :
    PreservesOrientationAt (-o) o' f x ↔ PreservesOrientationAt o (-o') f x := by
  simpa using (preservesOrientationAt_neg_neg_iff (o := o) (o' := -o') (f := f) (x := x))

theorem preservesOrientationAt_id (x : M) : PreservesOrientationAt o o id x :=
  isOrientationPreserving_id o x

theorem PreservesOrientationAt.congr (h : PreservesOrientationAt o o' f x)
    (he : f' =ᶠ[𝓝 x] f) : PreservesOrientationAt o o' f' x := by
  unfold PreservesOrientationAt differential
  rw [he.mfderiv_eq, he.self_of_nhds]
  exact h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [IsManifold I 1 M]
  [IsManifold J 1 N] [IsManifold K 1 P] in
theorem differential_comp (hg : MDifferentiableAt J K g (f x))
    (hf : MDifferentiableAt I J f x) :
    differential I K (g ∘ f) x = (differential J K g (f x)).comp (differential I J f x) :=
  mfderiv_comp x hg hf

theorem PreservesOrientationAt.comp (hg : PreservesOrientationAt o' o'' g (f x))
    (hf : PreservesOrientationAt o o' f x) (hgd : MDifferentiableAt J K g (f x))
    (hfd : MDifferentiableAt I J f x) : PreservesOrientationAt o o'' (g ∘ f) x := by
  unfold PreservesOrientationAt
  rw [differential_comp hgd hfd]
  exact PreservesOrientation.comp hf hg

theorem PreservesOrientationAt.of_comp_right (hf : PreservesOrientationAt o o' f x)
    (hgf : PreservesOrientationAt o o'' (g ∘ f) x) (hgd : MDifferentiableAt J K g (f x))
    (hfd : MDifferentiableAt I J f x) : PreservesOrientationAt o' o'' g (f x) := by
  refine PreservesOrientation.of_comp_right hf ?_
  unfold PreservesOrientationAt at hgf
  rw [differential_comp hgd hfd] at hgf
  exact hgf

theorem PreservesOrientationAt.of_comp_left (hg : PreservesOrientationAt o' o'' g (f x))
    (hgf : PreservesOrientationAt o o'' (g ∘ f) x) (hgd : MDifferentiableAt J K g (f x))
    (hfd : MDifferentiableAt I J f x) : PreservesOrientationAt o o' f x := by
  refine PreservesOrientation.of_comp_left hg ?_
  unfold PreservesOrientationAt at hgf
  rw [differential_comp hgd hfd] at hgf
  exact hgf

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold J 1 N] in
theorem bijective_differential (hf : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0) :
    Function.Bijective (differential I J f x) := by
  have h : differential I J f x =
      ((hf.mfderivToContinuousLinearEquiv hn : TangentSpace I x ≃L[ℝ] TangentSpace J (f x)) :
        TangentSpace I x →L[ℝ] TangentSpace J (f x)) :=
    (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hf hn).symm
  rw [h]
  exact (hf.mfderivToContinuousLinearEquiv hn).bijective

theorem preservesOrientationAt_or_neg (hb : Function.Bijective (differential I J f x)) :
    PreservesOrientationAt o o' f x ∨ PreservesOrientationAt o (-o') f x :=
  preservesOrientation_or_neg hb _ _

theorem PreservesOrientationAt.not_neg (h : PreservesOrientationAt o o' f x) :
    ¬PreservesOrientationAt o (-o') f x :=
  PreservesOrientation.not_neg h

/-- Preserving orientations is an open condition. -/
theorem PreservesOrientationAt.eventually (h : PreservesOrientationAt o o' f x)
    (hf : ContMDiffAt I J 1 f x) : ∀ᶠ y in 𝓝 x, PreservesOrientationAt o o' f y := by
  filter_upwards [eventually_preserves_mfderiv hf h, o.eventually_preserves' x,
    hf.continuousAt.eventually (o'.eventually_preserves (f x))] with y hA hx hC
  have h₂ : PreservesOrientation ((differential I J f y).toLinearMap ∘ₗ
      (tangentCoordChange I x y y).toLinearMap) (o.orient x) (o'.orient (f y)) :=
    hC.of_comp_left hA
  exact hx.of_comp_right h₂

/-- For a map with bijective differentials on an open set, orientations are preserved on all of a
preconnected subset as soon as they are at one of its points. -/
theorem PreservesOrientationAt.of_isPreconnected {s : Set M} (hs : IsPreconnected s)
    (hf : ∀ y ∈ s, ContMDiffAt I J 1 f y)
    (hb : ∀ y ∈ s, Function.Bijective (differential I J f y))
    (hx : x ∈ s) (h : PreservesOrientationAt o o' f x) {y : M} (hy : y ∈ s) :
    PreservesOrientationAt o o' f y := by
  by_contra hcon
  set u := interior {z | PreservesOrientationAt o o' f z}
  set v := interior {z | PreservesOrientationAt o (-o') f z}
  have hu : ∀ z ∈ s, PreservesOrientationAt o o' f z → z ∈ u := fun z hz h' =>
    mem_interior_iff_mem_nhds.2 (h'.eventually (hf z hz))
  have hv : ∀ z ∈ s, PreservesOrientationAt o (-o') f z → z ∈ v := fun z hz h' =>
    mem_interior_iff_mem_nhds.2 (h'.eventually (hf z hz))
  obtain ⟨z, -, hzu, hzv⟩ := hs u v isOpen_interior isOpen_interior
    (fun z hz => (preservesOrientationAt_or_neg (hb z hz)).imp (hu z hz) (hv z hz))
    ⟨x, hx, hu x hx h⟩
    ⟨y, hy, hv y hy ((preservesOrientationAt_or_neg (hb y hy)).resolve_left hcon)⟩
  exact PreservesOrientationAt.not_neg
    (show z ∈ {w | PreservesOrientationAt o o' f w} from interior_subset hzu)
    (show z ∈ {w | PreservesOrientationAt o (-o') f w} from interior_subset hzv)

/-- A map preserves orientations at a point if it does so at points arbitrarily close to it. -/
theorem PreservesOrientationAt.of_frequently (hf : ContMDiffAt I J 1 f x)
    (hb : Function.Bijective (differential I J f x))
    (h : ∃ᶠ y in 𝓝 x, PreservesOrientationAt o o' f y) : PreservesOrientationAt o o' f x := by
  refine (preservesOrientationAt_or_neg hb).resolve_right fun hcon => h ?_
  exact (hcon.eventually hf).mono fun y hy hy' => hy'.not_neg hy

/-- A map with bijective differentials which preserves orientations on a dense set preserves
them everywhere. -/
theorem isOrientationPreserving_of_dense {s : Set M} (hs : Dense s) (hf : ContMDiff I J 1 f)
    (hb : ∀ y, Function.Bijective (differential I J f y))
    (h : ∀ y ∈ s, PreservesOrientationAt o o' f y) : IsOrientationPreserving o o' f := fun y =>
  PreservesOrientationAt.of_frequently (hf y) (hb y)
    ((mem_closure_iff_frequently.1 (hs y)).mono h)

end Port
