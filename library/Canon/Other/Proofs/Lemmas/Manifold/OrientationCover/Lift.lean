import Canon.Other.Proofs.Lemmas.Manifold.OrientationCover

/-!
# Lifts to the orientation cover

A map with bijective differentials from an oriented manifold lifts to the orientation cover of
its target as the one map over it that preserves orientations.

## Main definitions

* `OrientationCover.lift o f hb`: the lift;
* `OrientationCover.map f hb`: the map of covers over a map with bijective differentials.

## Main results

* `OrientationCover.isOrientationPreserving_lift`, `OrientationCover.eq_lift`;
* `OrientationCover.isLocalDiffeomorphAt_lift`;
* `OrientationCover.lift_neg`: the opposite orientation gives the other sheet.
-/

noncomputable section

open Module Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon.OrientationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {o : ManifoldOrientation J N} {f : N → M} {n : ℕ∞ω}

/-- The point of the cover over the image of a point, with the orientation that the differential
carries there. -/
def lift (o : ManifoldOrientation J N) (f : N → M)
    (hb : ∀ x, Bijective (differential J I f x)) (x : N) : OrientationCover I M :=
  ⟨f x, pushOrientation (LinearEquiv.ofBijective (differential J I f x).toLinearMap (hb x))
    (o.orient x)⟩

variable {hb : ∀ x, Bijective (differential J I f x)}

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem base_lift (x : N) : (lift o f hb x).base = f x := rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem preservesOrientation_orient_lift (x : N) :
    PreservesOrientation (differential J I f x).toLinearMap (o.orient x)
      (lift o f hb x).orient :=
  preservesOrientation_push (LinearEquiv.ofBijective _ (hb x)) _

omit [IsManifold I 1 M] in
theorem eq_lift_of_preservesOrientation {q : OrientationCover I M} {x : N} (hq : q.base = f x)
    (h : PreservesOrientation (differential J I f x).toLinearMap (o.orient x) q.orient) :
    q = lift o f hb x :=
  OrientationCover.ext hq (h.unique (preservesOrientation_orient_lift x))

omit [IsManifold I 1 M] in
theorem lift_neg (x : N) : lift (-o) f hb x = flip (lift o f hb x) := by
  symm
  refine eq_lift_of_preservesOrientation (o := -o) rfl ?_
  show PreservesOrientation _ (-o.orient x) (-(lift o f hb x).orient)
  exact preservesOrientation_neg_iff.2 (preservesOrientation_orient_lift x)

omit [IsManifold I 1 M] in
theorem eq_lift_or_eq_flip_lift {q : OrientationCover I M} {x : N} (hq : q.base = f x) :
    q = lift o f hb x ∨ q = flip (lift o f hb x) :=
  eq_or_eq_flip hq

theorem continuous_lift (hf : ContMDiff J I 1 f) : Continuous (lift o f hb) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hfx := hf.continuous.continuousAt (x := x)
  refine (((continuousOn_sheet (lift o f hb x)).continuousAt
    ((chartAt H (f x)).open_source.mem_nhds (mem_chart_source H (f x)))).comp (f := f) hfx).congr ?_
  filter_upwards [eventually_preserves_mfderiv (hf x)
    (preservesOrientation_orient_lift (hb := hb) x),
    o.eventually_preserves' x,
    hfx.preimage_mem_nhds ((chartAt H (f x)).open_source.mem_nhds (mem_chart_source H (f x)))]
    with y hA hx hy
  refine OrientationCover.ext rfl ((preservesOrientation_sheet hy).unique ?_)
  have h₂ : PreservesOrientation (tangentCoordChange I (f y) (f x) (f y)).toLinearMap
      (lift o f hb y).orient (lift o f hb x).orient :=
    (hx.comp (preservesOrientation_orient_lift (hb := hb) y)).of_comp_right hA
  exact h₂.symm fun v => tangentCoordChange_symm (mem_chart_source H (f y)) hy v

theorem isLocalDiffeomorphAt_lift [IsManifold I n M] (hn : n ≠ 0) (hf : ContMDiff J I n f) {x : N}
    (h : IsLocalDiffeomorphAt J I n f x) : IsLocalDiffeomorphAt J I n (lift o f hb) x :=
  (isLocalDiffeomorph_base (lift o f hb x)).of_comp
    (continuous_lift (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn))).continuousAt h

theorem contMDiff_lift [IsManifold I n M] (hn : n ≠ 0) (hf : ContMDiff J I n f) :
    ContMDiff J I n (lift o f hb) := fun x =>
  contMDiffAt_of_base
    (continuous_lift (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn))).continuousAt (hf x)

theorem preservesOrientationAt_lift (hf : ContMDiff J I 1 f) (x : N) :
    PreservesOrientationAt o orientation (lift o f hb) x := by
  refine PreservesOrientation.of_comp_left (preservesOrientation_base (lift o f hb x)) ?_
  rw [← ContinuousLinearMap.toLinearMap_comp, ← differential_comp
    ((isLocalDiffeomorph_base (n := 1) (lift o f hb x)).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_lift one_ne_zero hf x).mdifferentiableAt (by simp))]
  exact preservesOrientation_orient_lift x

theorem isOrientationPreserving_lift (hf : ContMDiff J I 1 f) :
    IsOrientationPreserving o orientation (lift o f hb) :=
  preservesOrientationAt_lift hf

/-- The lift is the only map over `f` that preserves orientations. -/
theorem eq_lift {g : N → OrientationCover I M} {x : N} (hg : base ∘ g = f)
    (hd : MDifferentiableAt J I g x) (h : PreservesOrientationAt o orientation g x) :
    g x = lift o f hb x := by
  refine eq_lift_of_preservesOrientation (congrFun hg x) ?_
  subst hg
  rw [differential_comp
    ((isLocalDiffeomorph_base (n := 1) (g x)).contMDiffAt.mdifferentiableAt (by simp)) hd]
  exact PreservesOrientation.comp h (preservesOrientation_base (g x))

/-- The projection lifts to the identity. -/
theorem lift_base (q : OrientationCover I M) :
    lift orientation base bijective_differential_base q = q :=
  (eq_lift (g := id) rfl mdifferentiableAt_id (isOrientationPreserving_id _ q)).symm

/-- Composed with an orientation-preserving map, a lift is the lift of the composite. -/
theorem lift_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]
    {o' : ManifoldOrientation K P} {h : P → N} {hb' : ∀ y, Bijective (differential K I (f ∘ h) y)}
    {y : P} (hf : ContMDiff J I 1 f) (hd : MDifferentiableAt K J h y)
    (ho : PreservesOrientationAt o' o h y) :
    lift o f hb (h y) = lift o' (f ∘ h) hb' y :=
  eq_lift (g := lift o f hb ∘ h) rfl
    (((contMDiff_lift one_ne_zero hf (h y)).mdifferentiableAt (by simp)).comp y hd)
    ((preservesOrientationAt_lift hf (h y)).comp ho
      ((contMDiff_lift one_ne_zero hf (h y)).mdifferentiableAt (by simp)) hd)

omit [IsManifold I 1 M] in
theorem lift_ne_flip_lift (x : N) : lift o f hb x ≠ flip (lift o f hb x) :=
  (flip_ne _).symm

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem injective_lift (hf : Injective f) : Injective (lift o f hb) := fun _ _ h =>
  hf (congrArg base h)

omit [IsManifold I 1 M] in
theorem disjoint_range_lift_flip (hf : Injective f) :
    Disjoint (range (lift o f hb)) (range fun x => flip (lift o f hb x)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  obtain rfl : y = x := hf (congrArg base h)
  exact lift_ne_flip_lift _ h.symm

section Map

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M'] {g : M → M'}
  {hg : ∀ y, Bijective (differential I I g y)}

omit [IsManifold I 1 M'] in
theorem bijective_differential_comp_base (hd : MDifferentiable I I g)
    (hg : ∀ y, Bijective (differential I I g y)) (q : OrientationCover I M) :
    Bijective (differential I I (g ∘ base) q) := by
  rw [differential_comp (hd _)
    ((isLocalDiffeomorph_base (n := 1) q).contMDiffAt.mdifferentiableAt (by simp))]
  exact (hg _).comp (bijective_differential_base q)

/-- The map of orientation covers over a map with bijective differentials. -/
def map (g : M → M') (hd : MDifferentiable I I g) (hg : ∀ y, Bijective (differential I I g y)) :
    OrientationCover I M → OrientationCover I M' :=
  lift orientation (g ∘ base) (bijective_differential_comp_base hd hg)

variable {hd : MDifferentiable I I g}

omit [IsManifold I 1 M'] in
@[simp]
theorem base_map (q : OrientationCover I M) : (map g hd hg q).base = g q.base := rfl

theorem map_flip (hgs : ContMDiff I I 1 g) (q : OrientationCover I M) :
    map g hd hg (flip q) = flip (map g hd hg q) := by
  have hs : ContMDiff I I 1 (g ∘ base (I := I) (M := M)) :=
    hgs.comp fun p => (isLocalDiffeomorph_base p).contMDiffAt
  have hfl : MDifferentiableAt I I (flip : OrientationCover I M → _) q :=
    (contMDiff_flip (n := 1) q).mdifferentiableAt (by simp)
  refine ((lift_neg (hb := bijective_differential_comp_base hd hg) q).symm.trans ?_).symm
  exact (lift_comp (h := flip) (f := g ∘ base) (o := orientation) (o' := -orientation)
    (hb' := bijective_differential_comp_base hd hg) hs hfl
    (preservesOrientationAt_neg_left_iff.2 (isOrientationReversing_flip q))).symm

end Map

end Canon.OrientationCover
