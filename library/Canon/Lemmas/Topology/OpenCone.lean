/-
The open cone of a topological space.
-/
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# The open cone of a topological space

The open cone `C(X)` of a space `X` is `[0, ∞) × X` with `{0} × X` collapsed to a point; a point
is added before the collapse, so that the cone of the empty space is a point.

## Main definitions

* `Topology.OpenCone X`: the open cone, a quotient of `PUnit ⊕ ℝ≥0 × X` with the quotient
  topology.
* `Topology.OpenCone.apex`, `Topology.OpenCone.mk t x`: the cone point and the point at radius `t`
  over `x`.
* `Topology.OpenCone.radius`: the radius, a continuous map to `ℝ≥0`.

## Main results

* `Topology.OpenCone.instT2Space`: the cone of a Hausdorff space is Hausdorff.
* `Topology.OpenCone.isCompact_radius_le`: over a compact space the closed balls of the radius
  are compact, so the cone is locally compact, `σ`-compact and paracompact.
* `Topology.OpenCone.homeomorphNNReal`: the cone of a point is the half-line.
-/

open scoped NNReal

universe u

namespace Topology

/-- The relation on `PUnit ⊕ ℝ≥0 × X` whose quotient is the open cone: two points are related
when they are equal or both have radius `0`, the added point having radius `0`. -/
def openConeSetoid (X : Type u) : Setoid (PUnit.{u + 1} ⊕ ℝ≥0 × X) where
  r a b := a = b ∨
    (Sum.elim (fun _ => (0 : ℝ≥0)) Prod.fst a = 0 ∧ Sum.elim (fun _ => (0 : ℝ≥0)) Prod.fst b = 0)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩
      trans := fun h h' => by
        rcases h with rfl | ⟨ha, hb⟩
        · exact h'
        · rcases h' with rfl | ⟨_, hc⟩
          · exact Or.inr ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hc⟩ }

/-- The open cone `C(X)` of `X`: the disjoint union of a point and `[0, ∞) × X`, with the point
and all of `{0} × X` identified to one point. -/
def OpenCone (X : Type u) : Type u :=
  Quotient (openConeSetoid X)

namespace OpenCone

variable {X : Type u}

/-- The topology of the open cone of `X`: the quotient topology of the disjoint union of a point and
`[0, ∞) × X`. -/
instance [TopologicalSpace X] : TopologicalSpace (OpenCone X) :=
  inferInstanceAs (TopologicalSpace (Quotient (openConeSetoid X)))

/-- The cone point. -/
def apex : OpenCone X :=
  Quotient.mk (openConeSetoid X) (Sum.inl PUnit.unit)

/-- The point of the cone at radius `t` over `x`. -/
def mk (t : ℝ≥0) (x : X) : OpenCone X :=
  Quotient.mk (openConeSetoid X) (Sum.inr (t, x))

/-- The radius of a point of the cone. -/
def radius : OpenCone X → ℝ≥0 :=
  Quotient.lift (Sum.elim (fun _ => (0 : ℝ≥0)) Prod.fst) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · rw [ha, hb]

/-- The radius of the cone point is `0`. -/
@[simp]
theorem radius_apex : radius (apex : OpenCone X) = 0 :=
  rfl

/-- The radius of the point of the cone at radius `t` over `x` is `t`. -/
@[simp]
theorem radius_mk (t : ℝ≥0) (x : X) : radius (mk t x) = t :=
  rfl

/-- Two points `mk t x` and `mk s y` of the cone are equal exactly when `t = s` and `x = y`, or `t`
and `s` are both `0`. -/
theorem mk_eq_mk_iff {t s : ℝ≥0} {x y : X} :
    mk t x = mk s y ↔ (t = s ∧ x = y) ∨ (t = 0 ∧ s = 0) := by
  refine Quotient.eq.trans ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact Or.inl (Prod.ext_iff.1 (Sum.inr.inj h))
    · exact Or.inr h
  · rcases h with ⟨rfl, rfl⟩ | h
    · exact Or.inl rfl
    · exact Or.inr h

/-- The point `mk t x` of the cone is the cone point exactly when `t = 0`. -/
theorem mk_eq_apex_iff {t : ℝ≥0} {x : X} : mk t x = apex ↔ t = 0 := by
  refine Quotient.eq.trans ⟨fun h => ?_, fun h => Or.inr ⟨h, rfl⟩⟩
  rcases h with h | h
  · exact absurd h (by simp)
  · exact h.1

/-- The point of the cone at radius `0` over any `x` is the cone point. -/
@[simp]
theorem mk_zero (x : X) : mk 0 x = apex :=
  mk_eq_apex_iff.2 rfl

/-- Every point of the cone is the cone point or a point `mk t x` at a positive radius `t`. -/
theorem eq_apex_or_eq_mk (c : OpenCone X) : c = apex ∨ ∃ t x, 0 < t ∧ c = mk t x := by
  induction c using Quotient.inductionOn with
  | _ z =>
    rcases z with _ | ⟨t, x⟩
    · exact Or.inl rfl
    · rcases eq_or_ne t 0 with rfl | ht
      · exact Or.inl (mk_zero x)
      · exact Or.inr ⟨t, x, pos_iff_ne_zero.2 ht, rfl⟩

/-- A point of the cone has radius `0` exactly when it is the cone point. -/
theorem radius_eq_zero_iff {c : OpenCone X} : radius c = 0 ↔ c = apex := by
  refine ⟨fun h => ?_, fun h => h ▸ radius_apex⟩
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, ht, rfl⟩
  · rfl
  · exact absurd h ht.ne'

/-- The cone of the empty space is a point. -/
instance [IsEmpty X] : Unique (OpenCone X) where
  default := apex
  uniq c := (eq_apex_or_eq_mk c).elim id fun ⟨_, x, _⟩ => isEmptyElim x

section Topology

variable [TopologicalSpace X]

/-- The quotient map from the disjoint union of a point and `[0, ∞) × X` onto the cone is
continuous. -/
theorem continuous_quotientMk :
    Continuous (Quotient.mk (openConeSetoid X) : PUnit.{u + 1} ⊕ ℝ≥0 × X → OpenCone X) :=
  continuous_quotient_mk'

/-- The map `(t, x) ↦ mk t x` from `[0, ∞) × X` to the cone is continuous. -/
theorem continuous_mk : Continuous fun p : ℝ≥0 × X => mk p.1 p.2 :=
  continuous_quotientMk.comp continuous_inr

/-- The radius is a continuous function on the cone. -/
theorem continuous_radius : Continuous (radius : OpenCone X → ℝ≥0) :=
  Continuous.quotient_lift (continuous_sumElim.2 ⟨continuous_const, continuous_fst⟩) _

/-- A map out of the cone is continuous as soon as it is continuous on `[0, ∞) × X`. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : OpenCone X → Y} :
    Continuous f ↔ Continuous fun p : ℝ≥0 × X => f (mk p.1 p.2) := by
  refine ⟨fun h => h.comp continuous_mk, fun h => ?_⟩
  refine isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, h⟩)
  exact continuous_of_discreteTopology

/-- A set of the cone is closed as soon as its trace on `[0, ∞) × X` is closed. -/
theorem isClosed_iff {s : Set (OpenCone X)} :
    IsClosed s ↔ IsClosed {p : ℝ≥0 × X | mk p.1 p.2 ∈ s} := by
  refine ⟨fun h => h.preimage continuous_mk, fun h => ?_⟩
  refine isQuotientMap_quotient_mk'.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, h⟩)
  exact isClosed_discrete _

/-- A set of the cone is open as soon as its trace on `[0, ∞) × X` is open. -/
theorem isOpen_iff {s : Set (OpenCone X)} :
    IsOpen s ↔ IsOpen {p : ℝ≥0 × X | mk p.1 p.2 ∈ s} := by
  refine ⟨fun h => h.preimage continuous_mk, fun h => ?_⟩
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, h⟩)
  exact isOpen_discrete _

/-- The part of the cone over an open set `U` of `X`, away from the cone point, is open. -/
theorem isOpen_sector {U : Set X} (hU : IsOpen U) :
    IsOpen {c : OpenCone X | ∃ t x, 0 < t ∧ x ∈ U ∧ c = mk t x} := by
  refine isOpen_iff.2 ?_
  convert (isOpen_Ioi (a := (0 : ℝ≥0))).prod hU using 1
  ext ⟨s, y⟩
  constructor
  · rintro ⟨t, x, ht, hx, h⟩
    rcases mk_eq_mk_iff.1 h with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨ht, hx⟩
    · exact absurd ht (lt_irrefl _)
  · rintro ⟨hs, hy⟩
    exact ⟨s, y, hs, hy, rfl⟩

/-- The open cone of a Hausdorff space is a Hausdorff space. -/
instance [T2Space X] : T2Space (OpenCone X) := by
  refine ⟨fun a b hab => ?_⟩
  by_cases hr : radius a = radius b
  · rcases eq_apex_or_eq_mk a with rfl | ⟨t, x, ht, rfl⟩
    · exact absurd (radius_eq_zero_iff.1 (hr.symm.trans radius_apex)).symm hab
    rcases eq_apex_or_eq_mk b with rfl | ⟨s, y, hs, rfl⟩
    · exact absurd (radius_eq_zero_iff.1 (hr.trans radius_apex)) hab
    obtain rfl : t = s := hr
    have hxy : x ≠ y := fun h => hab (h ▸ rfl)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
    refine ⟨_, _, isOpen_sector hU, isOpen_sector hV, ⟨t, x, ht, hxU, rfl⟩, ⟨t, y, ht, hyV, rfl⟩,
      Set.disjoint_left.2 ?_⟩
    rintro c ⟨t₁, x₁, ht₁, hx₁, rfl⟩ ⟨t₂, x₂, ht₂, hx₂, h⟩
    rcases mk_eq_mk_iff.1 h with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact Set.disjoint_left.1 hUV hx₁ hx₂
    · exact lt_irrefl _ ht₁
  · obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hr
    exact ⟨radius ⁻¹' U, radius ⁻¹' V, hU.preimage continuous_radius,
      hV.preimage continuous_radius, haU, hbV, hUV.preimage _⟩

/-- Over a compact space, the points of the cone of radius at most `R` form a compact set. -/
theorem isCompact_radius_le [CompactSpace X] (R : ℝ≥0) :
    IsCompact {c : OpenCone X | radius c ≤ R} := by
  have h : {c : OpenCone X | radius c ≤ R} =
      insert apex ((fun p : ℝ≥0 × X => mk p.1 p.2) '' (Set.Iic R ×ˢ Set.univ)) := by
    ext c
    constructor
    · intro hc
      rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨(t, x), ⟨hc, Set.mem_univ _⟩, rfl⟩
    · rintro (rfl | ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩)
      · exact (zero_le : (0 : ℝ≥0) ≤ R)
      · exact ht
  rw [h]
  have hI : IsCompact (Set.Iic R) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  exact ((hI.prod isCompact_univ).image continuous_mk).insert _

/-- The open cone of a compact space is weakly locally compact. -/
instance [CompactSpace X] : WeaklyLocallyCompactSpace (OpenCone X) :=
  ⟨fun c => ⟨{d | radius d ≤ radius c + 1}, isCompact_radius_le (radius c + 1),
    Filter.mem_of_superset
      (((isOpen_Iio (a := radius c + 1)).preimage continuous_radius).mem_nhds
        (show radius c < radius c + 1 from lt_add_one (radius c)))
      fun d (h : radius d < radius c + 1) => h.le⟩⟩

/-- The open cone of a compact space is σ-compact. -/
instance [CompactSpace X] : SigmaCompactSpace (OpenCone X) :=
  ⟨⟨fun n : ℕ => {c | radius c ≤ n}, fun n => isCompact_radius_le n,
    Set.eq_univ_of_forall fun c => Set.mem_iUnion.2 <| by
      obtain ⟨n, hn⟩ := exists_nat_ge (radius c : ℝ)
      exact ⟨n, by exact_mod_cast hn⟩⟩⟩

/-- The cone of a compact Hausdorff space is paracompact. -/
example [CompactSpace X] [T2Space X] : ParacompactSpace (OpenCone X) :=
  inferInstance

/-- The cone of a one-point space is the half-line `[0, ∞)`, by the radius. -/
def homeomorphNNReal [Unique X] : OpenCone X ≃ₜ ℝ≥0 where
  toFun := radius
  invFun t := mk t default
  left_inv c := by
    rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
    · exact mk_zero _
    · exact congrArg (mk t) (Subsingleton.elim _ _)
  right_inv _ := rfl
  continuous_toFun := continuous_radius
  continuous_invFun := continuous_mk.comp (continuous_id.prodMk continuous_const)

end Topology

end OpenCone

end Topology
