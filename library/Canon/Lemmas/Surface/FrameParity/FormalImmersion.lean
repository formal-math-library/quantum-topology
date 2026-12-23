/-
Formal immersions of a surface in three-space and their spin structures.
-/
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Lemmas.Surface.FrameParity.LoopSign

/-!
# Formal immersions of a surface in three-space

A formal immersion of a surface in `ℝ³` consists of a linear injection of every tangent space in
`ℝ³`, which depends continuously on the tangent vector, and of a transverse field.  It need not be
the differential of a map.  Like an immersion it orients the surface and gives it a spin structure.

## Main definitions and results

* `Surface.FormalImmersion I S`: the formal immersions, with `ofImmersion`.
* `Surface.FormalImmersion.isOrientable`: the surface is orientable.
* `Surface.FormalImmersion.spin`: the spin structure, with `spin_apply`.
-/

open Set Filter Module Matrix FundamentalGroup Skein.FrameSign Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- A formal immersion of the surface `S` in `ℝ³` with a transverse field. -/
structure FormalImmersion where
  /-- The map on the tangent spaces. -/
  map : ∀ x : S, TangentSpace I x →ₗ[ℝ] (Fin 3 → ℝ)
  /-- The transverse field. -/
  normal : S → Fin 3 → ℝ
  continuous_map : Continuous fun v : TangentBundle I S => map v.1 v.2
  continuous_normal : Continuous normal
  injective : ∀ x, Function.Injective (map x)
  notMem_range : ∀ x, normal x ∉ range (map x)

namespace FormalImmersion

variable {I S}

/-- An immersion with a transverse field is a formal immersion. -/
def ofImmersion {j N : S → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) :
    FormalImmersion I S where
  map := immersionDeriv I j
  normal x := WithLp.ofLp (N x)
  continuous_map := (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).continuous.comp
      (hj.continuous_tangentMap (by simp))))
  continuous_normal := (PiLp.continuous_ofLp 2 _).comp hN
  injective x := injective_immersionDeriv (hinj x)
  notMem_range x := notMem_range_immersionDeriv (htr x)

variable (T : FormalImmersion I S)

/-- The pull-back of a formal immersion along a smooth map with injective differentials. -/
def comap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
    [ChartedSpace H' S'] [IsManifold J ∞ S'] {f : S' → S} (hf : ContMDiff J I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv J I f x)) : FormalImmersion J S' where
  map x := (T.map (f x)).comp (mfderiv J I f x).toLinearMap
  normal x := T.normal (f x)
  continuous_map := T.continuous_map.comp (hf.continuous_tangentMap (by simp))
  continuous_normal := T.continuous_normal.comp hf.continuous
  injective x := (T.injective (f x)).comp (hinj x)
  notMem_range x := fun ⟨v, hv⟩ => T.notMem_range (f x) ⟨_, hv⟩

/-- The frame of a tangent vector: that of its image and of the transverse field. -/
def frame (v : TangentBundle I S) : Frame :=
  flagFrame (T.map v.1 v.2) (T.normal v.1)

/-- The frames of the nonzero tangent vectors depend continuously on the vector. -/
def frameMap : C(PuncturedTangentBundle I S, Frame) where
  toFun v := T.frame v.1
  continuous_toFun := by
    rw [← continuousOn_univ]
    exact continuousOn_flagFrame_comp (T.continuous_map.comp continuous_subtype_val).continuousOn
      ((T.continuous_normal.comp
        (FiberBundle.continuous_proj E (TangentSpace I : S → Type _))).comp
          continuous_subtype_val).continuousOn fun v _ => by
        rw [crossProduct_ne_zero_iff_linearIndependent]
        exact linearIndependent_apply_pair (T.injective v.1.1) (T.notMem_range v.1.1) v.2

variable [Fact (finrank ℝ E = 2)]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

include T in
/-- A surface with a formal immersion is orientable: a pair of tangent vectors is positive when
with the transverse field it makes a positive frame. -/
theorem isOrientable : IsOrientableB I S := by
  have h2 : finrank ℝ E = 2 := Fact.out
  let b : Basis (Fin (finrank ℝ E + 1)) ℝ (Fin 3 → ℝ) :=
    (Pi.basisFun ℝ (Fin 3)).reindex (finCongr (by omega))
  let η : ∀ x : S, TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ := fun x =>
    (b.det.curryLeft (T.normal x)).compLinearMap (T.map x)
  have hη : ∀ x, η x ≠ 0 := fun x h0 => by
    let e : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
    have hli : LinearIndependent ℝ
        (Fin.cons (T.normal x) fun i => T.map x (e i) : Fin (finrank ℝ E + 1) → Fin 3 → ℝ) := by
      rw [linearIndependent_finCons]
      refine ⟨e.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (T.injective x)), fun h => ?_⟩
      refine T.notMem_range x (Submodule.span_le.2 ?_ h : _ ∈ LinearMap.range (T.map x))
      rintro _ ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    have h1 : b.det (Fin.cons (T.normal x) fun i => T.map x (e i)) ≠ 0 :=
      ((b.is_basis_iff_det).1 ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp [h2])⟩).ne_zero
    exact h1 (congrArg (fun f => f e) h0)
  have hsec : ∀ (x₀ : S) (v : E),
      ContinuousAt (fun x => T.map x (tangentCoordChange I x₀ x x v)) x₀ := fun x₀ v => by
    have h : ContMDiffOn I I.tangent ∞
        (fun x => (⟨x, tangentCoordChange I x₀ x x v⟩ : TangentBundle I S))
        (chartAt H x₀).source := by
      refine ((trivializationAt E (TangentSpace I) x₀).contMDiffOn_section_baseSet_iff).2 ?_
      refine (contMDiffOn_const (c := v)).congr fun x hx => ?_
      have hs : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hx
      exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source x⟩, hs⟩).trans
        (tangentCoordChange_self hs)
    exact T.continuous_map.continuousAt.comp
      (h.continuousOn.continuousAt (chart_source_mem_nhds H x₀))
  exact ⟨⟨fun x => rayOfNeZero ℝ (η x) (hη x),
    eventually_map_tangentCoordChange_rayOfNeZero η hη fun x₀ v =>
      b.continuous_det.continuousAt.comp (continuousAt_pi.2 fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · exact T.continuous_normal.continuousAt
        · exact hsec x₀ (v i))⟩⟩

/-- The spin structure of a formal immersion. -/
def spin [ConnectedSpace S] (v₀ : PuncturedTangentBundle I S) : SpinStructureB I S v₀ where
  toMonoidHom := spinPullback T.frameMap v₀
  map_fibreCircle v e h g hg := by
    rw [spinPullback_eq_loopSign _ hg]
    have h1 := seg_flagFrame_turn (linearIndependent_apply_triple (T.injective v.1.1)
      (T.notMem_range v.1.1) h) 0
    rw [zero_add] at h1
    refine (segValue_congr fun θ _ => ?_).trans h1
    show flagFrame (T.map v.1.1 (((Circle.exp θ : Circle) : ℂ).re • v.1.2 +
      ((Circle.exp θ : Circle) : ℂ).im • e)) _ = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, map_add,
      map_smul, map_smul]
    rfl
  isOrientable := T.isOrientable

/-- The value of the spin structure on the elements that represent a free loop of nonzero tangent
vectors is the sign of the loop of their frames. -/
theorem spin_apply [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    {c : C(Circle, PuncturedTangentBundle I S)} (hg : RepresentsLoop g c) :
    (T.spin v₀).toMonoidHom g = loopSign (T.frameMap.comp c) :=
  spinPullback_eq_loopSign _ hg

end FormalImmersion

end Surface
