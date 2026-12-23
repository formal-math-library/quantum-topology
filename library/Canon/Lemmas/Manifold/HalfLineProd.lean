import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Lemmas.Manifold.HalfLine

/-!
# Product maps induced by real functions

The half line `EuclideanHalfSpace 1`, a closed interval `Set.Icc a b` and the real line are
one-dimensional manifolds with a global real coordinate (`Manifold.IsRealCoord`).  A real
function `φ` which maps the range of one coordinate into the range of another induces a map
between these manifolds, and maps `(t, y) ↦ (φ t, y)` between their products with a fixed
manifold `N`.

## Main results

* `Manifold.isRealCoord_halfLine`, `Manifold.isRealCoord_Icc`, `Manifold.isRealCoord_real`: the
  three examples.
* `Manifold.IsRealCoord.isLocalDiffeomorphAt_prod`: the product map is a local diffeomorphism
  at the points where `φ` has a smooth inverse.
-/

open scoped ContDiff Topology Manifold
open Set

noncomputable section

namespace Manifold

section RealCoord

variable {ET : Type} [NormedAddCommGroup ET] [NormedSpace ℝ ET] {HT : Type} [TopologicalSpace HT]
  (IT : ModelWithCorners ℝ ET HT) {T : Type} [TopologicalSpace T] [ChartedSpace HT T]

/-- A real coordinate on a one-dimensional manifold `T` (possibly with boundary): a smooth
injective map `coord : T → ℝ` with image `J` and a continuous section `mk : ℝ → T`, such that a
map into `T` is smooth as soon as it is continuous and its coordinate is smooth. -/
structure IsRealCoord (coord : T → ℝ) (mk : ℝ → T) (J : Set ℝ) : Prop where
  /-- The coordinate takes its values in `J`. -/
  coord_mem : ∀ p, coord p ∈ J
  /-- The section is a left inverse of the coordinate. -/
  mk_coord : ∀ p, mk (coord p) = p
  /-- On `J`, the section is a right inverse of the coordinate. -/
  coord_mk : ∀ t ∈ J, coord (mk t) = t
  /-- The section is continuous. -/
  continuous_mk : Continuous mk
  /-- The coordinate is smooth. -/
  contMDiff_coord : ContMDiff IT 𝓘(ℝ) ∞ coord
  /-- A continuous map into `T` with smooth coordinate is smooth. -/
  contMDiffAt_of_coord : ∀ {EZ : Type} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] {HZ : Type}
    [TopologicalSpace HZ] (IZ : ModelWithCorners ℝ EZ HZ) {Z : Type} [TopologicalSpace Z]
    [ChartedSpace HZ Z] (f : Z → T) (z : Z), ContinuousAt f z →
    ContMDiffAt IZ 𝓘(ℝ) ∞ (fun w => coord (f w)) z → ContMDiffAt IZ IT ∞ f z

/-- The coordinate of the half line `EuclideanHalfSpace 1` is a real coordinate with image
`[0, ∞)`. -/
theorem isRealCoord_halfLine : IsRealCoord (𝓡∂ 1) halfLineCoord halfLineMk (Ici 0) where
  coord_mem := halfLineCoord_nonneg
  mk_coord := halfLineMk_coord
  coord_mk _ ht := halfLineCoord_mk_of_nonneg ht
  continuous_mk := continuous_halfLineMk
  contMDiff_coord := contMDiff_halfLineCoord
  contMDiffAt_of_coord := by
    intro EZ _ _ HZ _ IZ Z _ _ f z _ hf
    exact contMDiffAt_iff_halfLineCoord_comp.2 hf

/-- The inclusion of a closed interval into the line is a real coordinate. -/
theorem isRealCoord_Icc {a b : ℝ} [h : Fact (a < b)] :
    IsRealCoord (𝓡∂ 1) (Subtype.val : Icc a b → ℝ) (projIcc a b h.out.le) (Icc a b) where
  coord_mem p := p.2
  mk_coord p := projIcc_val h.out.le p
  coord_mk t ht := by simp [projIcc_of_mem h.out.le ht]
  continuous_mk := continuous_projIcc
  contMDiff_coord := contMDiff_subtypeVal_Icc
  contMDiffAt_of_coord := by
    intro EZ _ _ HZ _ IZ Z _ _ f z hc hf
    exact (ContMDiffAt.iff_comp_isImmersionAtOfComplement
      (isImmersionOfComplement_subtypeVal_Icc (f z))).2 ⟨hc, hf⟩

/-- The identity is a real coordinate on the line. -/
theorem isRealCoord_real : IsRealCoord 𝓘(ℝ) (id : ℝ → ℝ) id univ where
  coord_mem _ := mem_univ _
  mk_coord _ := rfl
  coord_mk _ _ := rfl
  continuous_mk := continuous_id
  contMDiff_coord := contMDiff_id
  contMDiffAt_of_coord := by
    intro EZ _ _ HZ _ IZ Z _ _ f z _ hf
    exact hf

end RealCoord

section Prod

variable {ET : Type} [NormedAddCommGroup ET] [NormedSpace ℝ ET] {HT : Type} [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} {T : Type} [TopologicalSpace T] [ChartedSpace HT T]
  {ET' : Type} [NormedAddCommGroup ET'] [NormedSpace ℝ ET'] {HT' : Type} [TopologicalSpace HT']
  {IT' : ModelWithCorners ℝ ET' HT'} {T' : Type} [TopologicalSpace T'] [ChartedSpace HT' T']
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  {x : T → ℝ} {m : ℝ → T} {J : Set ℝ} {x' : T' → ℝ} {m' : ℝ → T'} {J' : Set ℝ}

/-- Smoothness of the first component of a product map induced by a real function. -/
theorem IsRealCoord.contMDiffOn_mk_comp (hT : IsRealCoord IT x m J)
    (hT' : IsRealCoord IT' x' m' J') {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hφJ : ∀ t ∈ U, t ∈ J → φ t ∈ J') :
    ContMDiffOn (IT.prod I) IT' ∞ (fun p : T × N => m' (φ (x p.1))) {p | x p.1 ∈ U} := by
  intro p hp
  have hp' : x p.1 ∈ U := hp
  have hopen : IsOpen {p : T × N | x p.1 ∈ U} :=
    hU.preimage (hT.contMDiff_coord.continuous.comp continuous_fst)
  have hφat : ContDiffAt ℝ ∞ φ (x p.1) := hφ.contDiffAt (hU.mem_nhds hp')
  have hxfst : ContMDiffAt (IT.prod I) 𝓘(ℝ) ∞ (fun q : T × N => x q.1) p :=
    hT.contMDiff_coord.contMDiffAt.comp p contMDiffAt_fst
  have hcomp : ContMDiffAt (IT.prod I) 𝓘(ℝ) ∞ (fun q : T × N => φ (x q.1)) p :=
    hφat.contMDiffAt.comp p hxfst
  refine (hT'.contMDiffAt_of_coord (IT.prod I) _ p ?_ ?_).contMDiffWithinAt
  · exact hT'.continuous_mk.continuousAt.comp hcomp.continuousAt
  · refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact hT'.coord_mk _ (hφJ _ hq (hT.coord_mem _))

/-- The partial diffeomorphism `(t, y) ↦ (φ t, y)` between products of one-dimensional manifolds
with a manifold `N`, read in real coordinates, induced by a real function `φ` with smooth
inverse `ψ` between open sets `U` and `V` of the line. -/
def IsRealCoord.prodPartialDiffeomorph (hT : IsRealCoord IT x m J)
    (hT' : IsRealCoord IT' x' m' J') {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    {φ ψ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ V)
    (hφm : ∀ t ∈ U, t ∈ J → φ t ∈ V ∧ φ t ∈ J') (hψm : ∀ s ∈ V, s ∈ J' → ψ s ∈ U ∧ ψ s ∈ J)
    (hψφ : ∀ t ∈ U, t ∈ J → ψ (φ t) = t) (hφψ : ∀ s ∈ V, s ∈ J' → φ (ψ s) = s) :
    PartialDiffeomorph (IT.prod I) (IT'.prod I) (T × N) (T' × N) ∞ where
  toFun p := (m' (φ (x p.1)), p.2)
  invFun q := (m (ψ (x' q.1)), q.2)
  source := {p | x p.1 ∈ U}
  target := {q | x' q.1 ∈ V}
  map_source' p hp := by
    have h := hφm _ hp (hT.coord_mem _)
    show x' (m' (φ (x p.1))) ∈ V
    rw [hT'.coord_mk _ h.2]
    exact h.1
  map_target' q hq := by
    have h := hψm _ hq (hT'.coord_mem _)
    show x (m (ψ (x' q.1))) ∈ U
    rw [hT.coord_mk _ h.2]
    exact h.1
  left_inv' p hp := by
    have h := hφm _ hp (hT.coord_mem _)
    show (m (ψ (x' (m' (φ (x p.1))))), p.2) = p
    rw [hT'.coord_mk _ h.2, hψφ _ hp (hT.coord_mem _), hT.mk_coord]
  right_inv' q hq := by
    have h := hψm _ hq (hT'.coord_mem _)
    show (m' (φ (x (m (ψ (x' q.1))))), q.2) = q
    rw [hT.coord_mk _ h.2, hφψ _ hq (hT'.coord_mem _), hT'.mk_coord]
  open_source := hU.preimage (hT.contMDiff_coord.continuous.comp continuous_fst)
  open_target := hV.preimage (hT'.contMDiff_coord.continuous.comp continuous_fst)
  contMDiffOn_toFun :=
    (hT.contMDiffOn_mk_comp hT' hU hφ fun t ht htJ => (hφm t ht htJ).2).prodMk
      contMDiffOn_snd
  contMDiffOn_invFun :=
    (hT'.contMDiffOn_mk_comp hT hV hψ fun s hs hsJ => (hψm s hs hsJ).2).prodMk
      contMDiffOn_snd

/-- A product map `(t, y) ↦ (φ t, y)`, read in real coordinates, is a local diffeomorphism at
every point whose coordinate lies in an open set `U` on which `φ` has a smooth inverse `ψ`,
provided `φ` and `ψ` respect the ranges of the coordinates. -/
theorem IsRealCoord.isLocalDiffeomorphAt_prod (hT : IsRealCoord IT x m J)
    (hT' : IsRealCoord IT' x' m' J') {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    {φ ψ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ V)
    (hφm : ∀ t ∈ U, t ∈ J → φ t ∈ V ∧ φ t ∈ J') (hψm : ∀ s ∈ V, s ∈ J' → ψ s ∈ U ∧ ψ s ∈ J)
    (hψφ : ∀ t ∈ U, t ∈ J → ψ (φ t) = t) (hφψ : ∀ s ∈ V, s ∈ J' → φ (ψ s) = s)
    {p : T × N} (hp : x p.1 ∈ U) :
    IsLocalDiffeomorphAt (IT.prod I) (IT'.prod I) ∞
      (fun p : T × N => (m' (φ (x p.1)), p.2)) p :=
  PartialDiffeomorph.isLocalDiffeomorphAt _ _ _
    (hT.prodPartialDiffeomorph (I := I) (N := N) hT' hU hV hφ hψ hφm hψm hψφ hφψ) hp

end Prod

end Manifold
