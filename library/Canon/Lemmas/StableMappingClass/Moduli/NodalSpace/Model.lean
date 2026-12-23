/-
The node as a local model of complex curves.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.StructureGroupoid

/-!
# The local model of a complex curve with nodes

A complex curve whose only singularities are nodes looks near every point like an open part of the
node `{(x, y) ∈ ℂ² | x y = 0}`: near a node like a neighbourhood of the origin, near another point
like a piece of one of the two axes.  A map between open parts of the node is holomorphic if near
every point it is the restriction of a holomorphic map of `ℂ²`.

## Main definitions

* `StableMappingClass.NodalSpace.Node`: the node in `ℂ²`.
* `StableMappingClass.NodalSpace.IsHolomorphicAt`: holomorphic maps between parts of the node.
* `StableMappingClass.NodalSpace.nodeGroupoid`: the changes of charts of a complex curve with nodes.

## Main results

* `StableMappingClass.NodalSpace.isHolomorphicAt_iff`: a map is holomorphic exactly when its
  restrictions to the two axes are.
-/

open Filter Set Topology

noncomputable section

namespace StableMappingClass.NodalSpace

/-- The **node**: the points `(x, y)` of `ℂ²` with `x y = 0`. -/
abbrev Node : Type := {p : ℂ × ℂ // p.1 * p.2 = 0}

/-- The coordinate `x`, for `i = false`, or `y`, for `i = true`. -/
def coord (i : Bool) (p : Node) : ℂ :=
  bif i then p.1.2 else p.1.1

/-- The axis with coordinate `x`, for `i = false`, or `y`, for `i = true`. -/
def axis (i : Bool) (z : ℂ) : Node :=
  ⟨bif i then (0, z) else (z, 0), by cases i <;> simp⟩

variable {i j : Bool} {z w : ℂ} {p : Node}

/-- The coordinate on an axis. -/
@[simp] theorem coord_axis (i : Bool) (z : ℂ) : coord i (axis i z) = z := by
  cases i <;> rfl

/-- The other coordinate is zero on an axis. -/
@[simp] theorem coord_not_axis (i : Bool) (z : ℂ) : coord (!i) (axis i z) = 0 := by
  cases i <;> rfl

/-- The coordinates are continuous. -/
theorem continuous_coord (i : Bool) : Continuous (coord i) := by
  cases i
  exacts [continuous_fst.comp continuous_subtype_val, continuous_snd.comp continuous_subtype_val]

/-- The axes are embedded holomorphically in `ℂ²`. -/
theorem analyticAt_axis (i : Bool) (z : ℂ) : AnalyticAt ℂ (fun z => (axis i z : ℂ × ℂ)) z := by
  cases i
  exacts [analyticAt_id.prod analyticAt_const, analyticAt_const.prod analyticAt_id]

/-- The axes are continuous. -/
theorem continuous_axis (i : Bool) : Continuous (axis i) :=
  continuous_induced_rng.2 <| continuous_iff_continuousAt.2 fun z =>
    (analyticAt_axis i z).continuousAt

/-- A point with one coordinate zero lies on the other axis. -/
theorem axis_coord (h : coord (!i) p = 0) : axis i (coord i p) = p := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  cases i <;> exact Subtype.ext (Prod.ext (by simp_all [axis, coord]) (by simp_all [axis, coord]))

/-- One of the coordinates is zero. -/
theorem exists_coord_eq_zero (p : Node) : ∃ i, coord (!i) p = 0 :=
  (mul_eq_zero.1 p.2).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩

/-- A coordinate that is not zero shows the axis. -/
theorem coord_not_eq_zero (h : coord i p ≠ 0) : coord (!i) p = 0 := by
  cases i
  exacts [(mul_eq_zero.1 p.2).resolve_left h, (mul_eq_zero.1 p.2).resolve_right h]

/-- A coordinate on the other axis is zero. -/
theorem coord_axis_of_ne (h : i ≠ j) (z : ℂ) : coord i (axis j z) = 0 := by
  obtain rfl : i = !j := by cases i <;> cases j <;> simp_all
  exact coord_not_axis j z

/-- The map `f` between parts of the node is **holomorphic** near `p`: near `p` it is the
restriction of a holomorphic map of `ℂ²`. -/
def IsHolomorphicAt (f : Node → Node) (p : Node) : Prop :=
  ∃ F : ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ F p ∧ ∀ᶠ q in 𝓝 p, (f q : ℂ × ℂ) = F q

/-- Holomorphic maps are continuous. -/
theorem IsHolomorphicAt.continuousAt {f : Node → Node} (h : IsHolomorphicAt f p) :
    ContinuousAt f p := by
  obtain ⟨F, hF, hf⟩ := h
  refine IsInducing.subtypeVal.continuousAt_iff.2
    (ContinuousAt.congr ?_ (hf.mono fun q hq => hq.symm))
  exact ContinuousAt.comp (f := Subtype.val) hF.continuousAt continuous_subtype_val.continuousAt

/-- Composites of holomorphic maps are holomorphic. -/
theorem IsHolomorphicAt.comp {f g : Node → Node} (hg : IsHolomorphicAt g (f p))
    (hf : IsHolomorphicAt f p) : IsHolomorphicAt (g ∘ f) p := by
  have hc := hf.continuousAt
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨G, hG, hgG⟩ := hg
  rw [hfF.self_of_nhds] at hG
  refine ⟨G ∘ F, hG.comp hF, ?_⟩
  filter_upwards [hfF, hc.eventually hgG] with q h1 h2
  rw [Function.comp_apply, Function.comp_apply, h2, h1]

/-- **A map is holomorphic exactly when its restrictions to the two axes are.** -/
theorem isHolomorphicAt_iff {f : Node → Node} : IsHolomorphicAt f p ↔
    ∀ i, coord (!i) p = 0 → AnalyticAt ℂ (fun z => (f (axis i z) : ℂ × ℂ)) (coord i p) := by
  constructor
  · rintro ⟨F, hF, hf⟩ i hi
    have h1 : AnalyticAt ℂ (fun z => F (axis i z : ℂ × ℂ)) (coord i p) :=
      AnalyticAt.fun_comp (by rwa [axis_coord hi]) (analyticAt_axis i _)
    refine h1.congr ?_
    have h2 : Tendsto (axis i) (𝓝 (coord i p)) (𝓝 p) := by
      simpa only [axis_coord hi] using (continuous_axis i).tendsto (coord i p)
    exact (h2.eventually hf).mono fun z hz => hz.symm
  · intro h
    by_cases hp : ∃ i, coord i p ≠ 0
    · obtain ⟨i, hi⟩ := hp
      have h1 := h i (coord_not_eq_zero hi)
      refine ⟨fun q => f (axis i (bif i then q.2 else q.1)), ?_, ?_⟩
      · cases i
        exacts [AnalyticAt.comp (g := fun z => (f (axis false z) : ℂ × ℂ)) (f := Prod.fst) h1
            analyticAt_fst,
          AnalyticAt.comp (g := fun z => (f (axis true z) : ℂ × ℂ)) (f := Prod.snd) h1
            analyticAt_snd]
      · filter_upwards [(continuous_coord i).continuousAt.eventually_ne hi] with q hq
        rw [show (bif i then (q : ℂ × ℂ).2 else (q : ℂ × ℂ).1) = coord i q from rfl,
          axis_coord (coord_not_eq_zero hq)]
    · push Not at hp
      have h0 := h false (hp _)
      have h1 := h true (hp _)
      rw [hp] at h0 h1
      refine ⟨fun q => f (axis false q.1) + f (axis true q.2) - f (axis true 0), ?_,
        Eventually.of_forall fun q => ?_⟩
      · have hp0 : (p : ℂ × ℂ) = (0, 0) := Prod.ext (hp false) (hp true)
        rw [hp0]
        exact ((AnalyticAt.comp (g := fun z => (f (axis false z) : ℂ × ℂ)) (f := Prod.fst)
            (x := ((0 : ℂ), (0 : ℂ))) h0 analyticAt_fst).add
          (AnalyticAt.comp (g := fun z => (f (axis true z) : ℂ × ℂ)) (f := Prod.snd)
            (x := ((0 : ℂ), (0 : ℂ))) h1 analyticAt_snd)).sub analyticAt_const
      · have he : axis false 0 = axis true 0 := rfl
        show (f q : ℂ × ℂ) = f (axis false q.1.1) + f (axis true q.1.2) - f (axis true 0)
        rcases mul_eq_zero.1 q.2 with hq | hq
        · rw [hq, he, add_sub_cancel_left]
          exact congrArg (fun r => (f r : ℂ × ℂ)) (axis_coord (i := true) hq).symm
        · rw [hq, add_sub_cancel_right]
          exact congrArg (fun r => (f r : ℂ × ℂ)) (axis_coord (i := false) hq).symm

/-- The **changes of charts of a complex curve with nodes**: the homeomorphisms between open parts
of the node that are holomorphic in both directions. -/
def nodeGroupoid : StructureGroupoid Node :=
  Pregroupoid.groupoid
    { property := fun f s => ∀ p ∈ s, IsHolomorphicAt f p
      comp := fun hf hg _ _ _ p hp => (hg _ hp.2).comp (hf p hp.1)
      id_mem := fun p _ => ⟨id, analyticAt_id, Eventually.of_forall fun _ => rfl⟩
      locality := fun _ h p hp =>
        let ⟨_, _, hpv, hv⟩ := h p hp
        hv p ⟨hp, hpv⟩
      congr := fun hu h hf p hp =>
        let ⟨F, hF, hfF⟩ := hf p hp
        ⟨F, hF, by
          filter_upwards [hfF, hu.mem_nhds hp] with q h1 h2
          rw [h q h2, h1]⟩ }

/-- A change of charts is holomorphic in both directions. -/
theorem mem_nodeGroupoid_iff {e : OpenPartialHomeomorph Node Node} : e ∈ nodeGroupoid ↔
    (∀ p ∈ e.source, IsHolomorphicAt e p) ∧ ∀ p ∈ e.target, IsHolomorphicAt e.symm p :=
  Iff.rfl

end StableMappingClass.NodalSpace
