import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Differentials of smooth families and orientations

Along a smooth family of maps the differential at a fixed point, read in fixed charts, varies
continuously, so preserving orientation is an open condition on the parameter. As applications, a
family of diffeomorphisms over the line preserves orientation at every time once it does at one,
and a Lie group has an orientation that left translations preserve.
-/

noncomputable section

open Module Filter
open scoped Manifold Topology ContDiff

namespace Port

variable {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {K : ModelWithCorners ℝ E' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H'' A] [IsManifold K 1 A]

/-- If one member of a smooth family preserves given orientations at a point, then so do the
nearby members, read in the chart at the image point. -/
theorem eventually_preserves_family {f : A × M → N} {a₀ : A} {x : M}
    (hf : ContMDiffAt (K.prod I) J 1 f (a₀, x)) {p : Orientation ℝ E (Fin (finrank ℝ E))}
    {q : Orientation ℝ F (Fin (finrank ℝ F))}
    (h : PreservesOrientation (differential I J (fun z => f (a₀, z)) x).toLinearMap p q) :
    ∀ᶠ a in 𝓝 a₀, PreservesOrientation
      ((tangentCoordChange J (f (a, x)) (f (a₀, x)) (f (a, x))).comp
        (differential I J (fun z => f (a, z)) x)).toLinearMap p q := by
  have hc : ContinuousAt (inTangentCoordinates I J (fun _ => x) (fun a => f (a, x))
      (fun a => mfderiv I J (fun z => f (a, z)) x) a₀) a₀ :=
    (ContMDiffAt.mfderiv (m := 0) (fun a z => f (a, z)) (fun _ => x) hf contMDiffAt_const
      (by simp)).continuousAt
  have he : ∀ᶠ a in 𝓝 a₀, inTangentCoordinates I J (fun _ => x) (fun a => f (a, x))
      (fun a => mfderiv I J (fun z => f (a, z)) x) a₀ a =
        (tangentCoordChange J (f (a, x)) (f (a₀, x)) (f (a, x))).comp
          (differential I J (fun z => f (a, z)) x) := by
    have hcx : ContinuousAt (fun a => f (a, x)) a₀ :=
      hf.continuousAt.comp' (f := fun a => (a, x)) (by fun_prop)
    filter_upwards [hcx.preimage_mem_nhds
      ((chartAt H' (f (a₀, x))).open_source.mem_nhds (mem_chart_source H' _))] with a ha
    refine (inTangentCoordinates_eq (I := I) (I' := J) (fun _ => x) (fun a => f (a, x)) _
      (mem_chart_source H x) ha).trans ?_
    ext v
    show tangentCoordChange J _ _ _ (differential I J _ x (tangentCoordChange I x x x v)) = _
    rw [tangentCoordChange_self (I := I) (mem_extChartAt_source x)]
    rfl
  have h0 : inTangentCoordinates I J (fun _ => x) (fun a => f (a, x))
      (fun a => mfderiv I J (fun z => f (a, z)) x) a₀ a₀ ∈
        {L : E →L[ℝ] F | PreservesOrientation L.toLinearMap p q} := by
    rw [he.self_of_nhds]
    show PreservesOrientation _ p q
    convert h using 1
    ext v
    show tangentCoordChange J _ _ _ _ = _
    rw [tangentCoordChange_self (I := J) (mem_extChartAt_source _)]
  filter_upwards [he, hc.preimage_mem_nhds ((isOpen_setOf_preservesOrientation p q).mem_nhds h0)]
    with a ha ha'
  rwa [← ha]

/-- In a family over the line with bijective differentials, a member at time `1` preserves
orientations if the member at time `0` does. -/
theorem preservesOrientation_family {f : ℝ × M → N} {x : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) J 1 f (t, x))
    (hbij : ∀ t, Function.Bijective (differential I J (fun z => f (t, z)) x))
    (p : Orientation ℝ E (Fin (finrank ℝ E))) (o : ManifoldOrientation J N)
    (h : PreservesOrientation (differential I J (fun z => f (0, z)) x).toLinearMap p
      (o.orient (f (0, x)))) :
    PreservesOrientation (differential I J (fun z => f (1, z)) x).toLinearMap p
      (o.orient (f (1, x))) := by
  set S := {t : ℝ | PreservesOrientation (differential I J (fun z => f (t, z)) x).toLinearMap p
    (o.orient (f (t, x)))}
  have key : ∀ (o' : ManifoldOrientation J N), IsOpen {t : ℝ | PreservesOrientation
      (differential I J (fun z => f (t, z)) x).toLinearMap p (o'.orient (f (t, x)))} := by
    refine fun o' => isOpen_iff_eventually.2 fun t₀ ht₀ => ?_
    have hcx : ContinuousAt (fun a => f (a, x)) t₀ :=
      (hf t₀).continuousAt.comp' (f := fun a => (a, x)) (by fun_prop)
    filter_upwards [eventually_preserves_family (hf t₀) ht₀,
      hcx.eventually (o'.eventually_preserves (f (t₀, x)))] with t ht ht'
    exact ht'.of_comp_left ht
  have hS : IsClopen S := by
    refine ⟨?_, key o⟩
    rw [← isOpen_compl_iff]
    convert key (-o) using 1
    ext t
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ManifoldOrientation.neg_orient, S]
    exact ⟨fun ht => (preservesOrientation_or_neg (hbij t) p _).resolve_left ht,
      fun ht h' => h'.not_neg ht⟩
  exact (hS.eq_univ ⟨0, h⟩).ge (Set.mem_univ 1)

omit [IsManifold I 1 M] in
/-- A differentiable map with a differentiable left inverse has bijective differential, the
dimension being the same at both ends. -/
theorem bijective_differential_of_leftInverse {f g : M → M} {x : M} (hf : MDifferentiableAt I I f x)
    (hg : MDifferentiableAt I I g (f x)) (h : Function.LeftInverse g f) :
    Function.Bijective (differential I I f x) := by
  have hc := mfderiv_comp x hg hf
  rw [h.id, mfderiv_id] at hc
  have hs : ∀ v, differential I I g (f x) (differential I I f x v) = v := fun v =>
    (congrArg (fun L : E →L[ℝ] E => L v) hc).symm
  have hinj : Function.Injective (differential I I f x) :=
    fun v w hvw => by rw [← hs v, hvw, hs]
  exact ⟨hinj,
    (LinearMap.injective_iff_surjective (f := (differential I I f x).toLinearMap)).1 hinj⟩

end Port
