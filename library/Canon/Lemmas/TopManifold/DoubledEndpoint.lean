/-
The closed interval with a doubled end point.
-/
import Canon.Lemmas.TopManifold.NonManifolds
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The closed interval with a doubled end point

The closed unit interval with its end point `0` doubled, `DoubledPoint unitInterval 0`, is the
union of two copies of `[0, 1]` glued along `(0, 1]`.  It is a compact, second countable and
contractible space with charts in the half-line at all its points, and it is not Hausdorff.  It
shows that a compact manifold with boundary with the homology of a point need not be Hausdorff
when the Hausdorff property is not asked for.

## Main definitions

* `DoubledPoint.copyChart`, `DoubledPoint.chartedSpace`: a space with a doubled point has the
  charts of the space, read in either copy.
* `TopManifold.DoubledEndpoint`: the closed unit interval with the end point `0` doubled.

## Main results

* `DoubledPoint.isOpenQuotientMap_mk`: a space with a doubled point is an open quotient of two
  copies of the space.
* `DoubledPoint.contractibleSpace_of_homotopy`: a contraction of the space to a point other than
  the doubled one, under which no other point passes through the doubled point, contracts the
  space with a doubled point.
* `TopManifold.DoubledEndpoint.not_t2Space`: the interval with a doubled end point is not
  Hausdorff.
* The instances `SecondCountableTopology` and `ContractibleSpace` of the interval with a doubled
  end point.
-/

open Set Topology

namespace DoubledPoint

variable {T : Type*} [TopologicalSpace T] {N : T}

/-- A space with a doubled point is an open quotient of two copies of the space. -/
theorem isOpenQuotientMap_mk [T1Space T] :
    IsOpenQuotientMap (Quotient.mk (doubledPointSetoid T N)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  have h : Quotient.mk (doubledPointSetoid T N) '' U =
      ⋃ k : Bool, copy N k '' ((fun x => (x, k)) ⁻¹' U) := by
    ext p
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact mem_iUnion.2 ⟨a.2, a.1, ha, rfl⟩
    · intro hp
      obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hp
      exact ⟨(x, k), hx, rfl⟩
  rw [h]
  exact isOpen_iUnion fun k =>
    (isOpenEmbedding_copy k).isOpenMap _ (hU.preimage (Continuous.prodMk_left k))

section Charts

variable {H : Type*} [TopologicalSpace H] [T1Space T] [ChartedSpace H T]

/-- The chart of the space with a doubled point at the point `x` of the copy of index `k`: the
chart of the space at `x`, read in that copy. -/
noncomputable def copyChart (N : T) (k : Bool) (x : T) :
    OpenPartialHomeomorph (DoubledPoint T N) H :=
  (@IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ (copy N k) (isOpenEmbedding_copy k)
    ⟨x⟩).symm.trans (chartAt H x)

/-- The point `copy N k x` of the space with a doubled point lies in the source of the chart
`copyChart N k x`. -/
theorem mem_copyChart_source (k : Bool) (x : T) :
    copy N k x ∈ (copyChart (H := H) N k x).source := by
  have : Nonempty T := ⟨x⟩
  rw [copyChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]
  refine ⟨mem_range_self x, ?_⟩
  rw [mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  exact mem_chart_source H x

/-- The charts of a space with a doubled point: the charts of the space, read in either copy. -/
noncomputable instance chartedSpace : ChartedSpace H (DoubledPoint T N) where
  atlas := {e | ∃ (k : Bool) (x : T), e = copyChart N k x}
  chartAt p := copyChart N (exists_copy_eq p).choose (exists_copy_eq p).choose_spec.choose
  mem_chart_source p := by
    have h := mem_copyChart_source (H := H) (N := N) (exists_copy_eq p).choose
      (exists_copy_eq p).choose_spec.choose
    rwa [(exists_copy_eq p).choose_spec.choose_spec] at h
  chart_mem_atlas p := ⟨_, _, rfl⟩

end Charts

/-- A contraction of a space to a point other than `N`, under which no point other than `N`
passes through `N`, contracts the space with the point `N` doubled: each copy of the space is
contracted in itself. -/
theorem contractibleSpace_of_homotopy [T1Space T] {c : T} (hc : c ≠ N)
    (F : (ContinuousMap.id T).Homotopy (ContinuousMap.const T c))
    (hF : ∀ s x, F (s, x) = N → x = N) : ContractibleSpace (DoubledPoint T N) := by
  -- the contraction of each copy descends to the space with a doubled point
  let Φ : unitInterval × DoubledPoint T N → DoubledPoint T N := fun q =>
    Quotient.liftOn (s := doubledPointSetoid T N) q.2 (fun a => copy N a.2 (F (q.1, a.1))) (by
      rintro ⟨x, k⟩ ⟨y, l⟩ ⟨h1, h2⟩
      obtain rfl : x = y := h1
      exact copy_eq_copy_iff.2 ⟨rfl, h2.imp_right fun hx hFx => hx (hF q.1 x hFx)⟩)
  have hΦ : ∀ s k x, Φ (s, copy N k x) = copy N k (F (s, x)) := fun s k x => rfl
  have hq : IsOpenQuotientMap
      (Prod.map id (Quotient.mk (doubledPointSetoid T N)) :
        unitInterval × T × Bool → unitInterval × DoubledPoint T N) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk
  have hcont : Continuous Φ := by
    refine hq.continuous_comp_iff.1 ?_
    exact continuous_quotient_mk'.comp
      ((F.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  refine (contractible_iff_id_nullhomotopic _).2 ⟨copy N false c, ⟨
    { toFun := Φ
      continuous_toFun := hcont
      map_zero_left := fun p => ?_
      map_one_left := fun p => ?_ }⟩⟩
  · obtain ⟨k, x, rfl⟩ := exists_copy_eq p
    rw [hΦ, F.apply_zero]
    rfl
  · obtain ⟨k, x, rfl⟩ := exists_copy_eq p
    rw [hΦ, F.apply_one]
    exact copy_eq_copy_iff.2 ⟨rfl, Or.inr hc⟩

end DoubledPoint

namespace TopManifold

/-- The closed unit interval with its end point `0` doubled: two copies of `[0, 1]` glued along
`(0, 1]`. -/
abbrev DoubledEndpoint : Type :=
  DoubledPoint unitInterval 0

namespace DoubledEndpoint

/-- The closed unit interval with a doubled end point is second countable. -/
instance : SecondCountableTopology DoubledEndpoint :=
  DoubledPoint.secondCountableTopology

/-- **The interval with a doubled end point is not Hausdorff**: the end point is not isolated in
the interval, so its two copies cannot be separated. -/
theorem not_t2Space : ¬ T2Space DoubledEndpoint :=
  DoubledPoint.not_t2Space fun h => by
    have h1 : (1 : unitInterval) ∈ ({0} : Set unitInterval) :=
      (IsClopen.eq_univ ⟨isClosed_singleton, h⟩ (singleton_nonempty 0)).symm ▸ mem_univ 1
    exact one_ne_zero (Subtype.ext_iff.1 h1)

/-- For `s` and `x` in the unit interval the number `x + s * (1 - x)` lies in the unit interval. -/
theorem add_mul_one_sub_mem (s x : unitInterval) : (x : ℝ) + s * (1 - x) ∈ unitInterval := by
  have h1 := mul_nonneg s.2.1 (sub_nonneg.2 x.2.2)
  have h2 := mul_le_of_le_one_left (sub_nonneg.2 x.2.2) s.2.2
  exact ⟨by linarith [x.2.1], by linarith⟩

/-- The contraction of the interval onto its end point `1`, which takes `x` to `x + s (1 - x)`
at the time `s`. -/
def slide : (ContinuousMap.id unitInterval).Homotopy (ContinuousMap.const unitInterval 1) where
  toFun p := ⟨p.2 + p.1 * (1 - p.2), add_mul_one_sub_mem p.1 p.2⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (f := fun p : unitInterval × unitInterval => (p.2 : ℝ) + p.1 * (1 - p.2))
      (by fun_prop) fun p => add_mul_one_sub_mem p.1 p.2
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)

/-- The closed unit interval with a doubled end point is contractible. -/
instance : ContractibleSpace DoubledEndpoint :=
  DoubledPoint.contractibleSpace_of_homotopy one_ne_zero slide fun s x h => by
    have h0 : ((slide (s, x) : unitInterval) : ℝ) = 0 := congrArg Subtype.val h
    change (x : ℝ) + s * (1 - x) = 0 at h0
    have h1 := mul_nonneg s.2.1 (sub_nonneg.2 x.2.2)
    have hx : (x : ℝ) = 0 := le_antisymm (by linarith) x.2.1
    exact Subtype.ext hx

end DoubledEndpoint

end TopManifold
