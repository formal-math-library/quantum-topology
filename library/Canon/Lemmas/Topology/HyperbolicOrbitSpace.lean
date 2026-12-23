import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Separation.Hausdorff

/-!
# The orbit space of a hyperbolic map of the punctured plane

The powers of `(x, y) ↦ (2x, y/2)` act freely on the plane without its origin, and every point has
a neighbourhood that meets none of its translates.  So the orbit space is locally the plane; but
the orbits of `(1, 0)` and `(0, 1)` have no disjoint neighbourhoods.

## Main declarations

* `HyperbolicOrbitSpace`: the orbit space.
* `HyperbolicOrbitSpace.not_t2Space`: it is not Hausdorff.
* `HyperbolicOrbitSpace.exists_isSlice`: every point of the punctured plane lies in an open set
  on which the projection is injective.
-/

open Topology Filter TopologicalSpace

noncomputable section

/-- The plane on which the hyperbolic map acts. -/
abbrev HyperbolicPlane : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- The linear map `(x, y) ↦ (2 ^ k * x, 2 ^ (-k) * y)`. -/
def hyperbolicMap (k : ℤ) : HyperbolicPlane →L[ℝ] HyperbolicPlane :=
  (2 : ℝ) ^ k • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    (2 : ℝ) ^ (-k) • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)

namespace hyperbolicMap

theorem apply_zero (k : ℤ) (v : HyperbolicPlane) : hyperbolicMap k v 0 = (2 : ℝ) ^ k * v 0 := by
  simp [hyperbolicMap]

theorem apply_one (k : ℤ) (v : HyperbolicPlane) :
    hyperbolicMap k v 1 = (2 : ℝ) ^ (-k) * v 1 := by
  simp [hyperbolicMap]

theorem zero (v : HyperbolicPlane) : hyperbolicMap 0 v = v := by
  ext i
  fin_cases i
  · simp [apply_zero]
  · simp [apply_one]

theorem add (j k : ℤ) (v : HyperbolicPlane) :
    hyperbolicMap (j + k) v = hyperbolicMap j (hyperbolicMap k v) := by
  ext i
  fin_cases i
  · simp [apply_zero, zpow_add₀, mul_assoc]
  · simp [apply_one, zpow_add₀, mul_assoc, mul_left_comm]

theorem neg_apply (k : ℤ) (v : HyperbolicPlane) : hyperbolicMap (-k) (hyperbolicMap k v) = v := by
  rw [← add, neg_add_cancel, zero]

theorem injective (k : ℤ) : Function.Injective (hyperbolicMap k) :=
  Function.LeftInverse.injective (neg_apply k)

theorem ne_zero (k : ℤ) {v : HyperbolicPlane} (hv : v ≠ 0) : hyperbolicMap k v ≠ 0 :=
  fun h => hv (injective k (h.trans (map_zero _).symm))

end hyperbolicMap

/-- Two points of the punctured plane are related when a power of the hyperbolic map carries the
first to the second. -/
def hyperbolicSetoid : Setoid {v : HyperbolicPlane // v ≠ 0} where
  r v w := ∃ k, hyperbolicMap k v.1 = w.1
  iseqv :=
    { refl := fun v => ⟨0, hyperbolicMap.zero _⟩
      symm := fun ⟨k, h⟩ => ⟨-k, h ▸ hyperbolicMap.neg_apply k _⟩
      trans := fun ⟨j, h⟩ ⟨k, h'⟩ => ⟨k + j, by rw [hyperbolicMap.add, h, h']⟩ }

/-- The orbit space of the punctured plane under the powers of `(x, y) ↦ (2x, y/2)`. -/
def HyperbolicOrbitSpace : Type :=
  Quotient hyperbolicSetoid

instance : TopologicalSpace HyperbolicOrbitSpace :=
  inferInstanceAs (TopologicalSpace (Quotient hyperbolicSetoid))

namespace HyperbolicOrbitSpace

/-- The projection of the punctured plane. -/
def proj (v : {v : HyperbolicPlane // v ≠ 0}) : HyperbolicOrbitSpace :=
  Quotient.mk hyperbolicSetoid v

theorem proj_eq_proj_iff {v w : {v : HyperbolicPlane // v ≠ 0}} :
    proj v = proj w ↔ ∃ k, hyperbolicMap k v.1 = w.1 :=
  Quotient.eq (r := hyperbolicSetoid)

theorem surjective_proj : Function.Surjective proj :=
  Quotient.mk_surjective

theorem continuous_proj : Continuous proj :=
  continuous_quotient_mk'

/-- The projection is open: the translates of an open set are open. -/
theorem isOpenMap_proj : IsOpenMap proj := by
  intro s hs
  have hc : ∀ k, Continuous fun v : {v : HyperbolicPlane // v ≠ 0} =>
      (⟨hyperbolicMap k v.1, hyperbolicMap.ne_zero k v.2⟩ : {v : HyperbolicPlane // v ≠ 0}) :=
    fun k =>
    ((hyperbolicMap k).continuous.comp continuous_subtype_val).subtype_mk _
  have h : proj ⁻¹' (proj '' s) = ⋃ k, (fun v : {v : HyperbolicPlane // v ≠ 0} =>
      (⟨hyperbolicMap k v.1, hyperbolicMap.ne_zero k v.2⟩ :
        {v : HyperbolicPlane // v ≠ 0})) ⁻¹' s := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, hwv⟩
      obtain ⟨k, hk⟩ := proj_eq_proj_iff.1 hwv.symm
      refine ⟨k, ?_⟩
      rwa [show (⟨hyperbolicMap k v.1, _⟩ : {v : HyperbolicPlane // v ≠ 0}) = w from Subtype.ext hk]
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, (proj_eq_proj_iff.2 ⟨k, rfl⟩).symm⟩
  show IsOpen (proj ⁻¹' (proj '' s))
  rw [h]
  exact isOpen_iUnion fun k => hs.preimage (hc k)

/-- The orbits of `(1, 0)` and `(0, 1)` are limits of one sequence of orbits. -/
theorem not_t2Space : ¬ T2Space HyperbolicOrbitSpace := by
  intro _
  let a (t : ℝ) : {v : HyperbolicPlane // v ≠ 0} :=
    ⟨EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1, fun h => by
      simpa using congrArg (fun v : HyperbolicPlane => v 0) h⟩
  let b (t : ℝ) : {v : HyperbolicPlane // v ≠ 0} :=
    ⟨t • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, fun h => by
      simpa using congrArg (fun v : HyperbolicPlane => v 1) h⟩
  have ha : Continuous a := (by fun_prop : Continuous fun t => (a t).1).subtype_mk _
  have hb : Continuous b := (by fun_prop : Continuous fun t => (b t).1).subtype_mk _
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hab : ∀ n : ℕ, proj (a ((2 : ℝ)⁻¹ ^ n)) = proj (b ((2 : ℝ)⁻¹ ^ n)) := fun n =>
    proj_eq_proj_iff.2 ⟨-(n : ℤ), by
      ext i
      fin_cases i
      · simp [hyperbolicMap.apply_zero, a, b, zpow_neg]
      · simp [hyperbolicMap.apply_one, a, b]⟩
  have heq : proj (a 0) = proj (b 0) := by
    refine tendsto_nhds_unique (((continuous_proj.comp ha).tendsto 0).comp ht) ?_
    exact (((continuous_proj.comp hb).tendsto 0).comp ht).congr fun n => (hab n).symm
  obtain ⟨k, hk⟩ := proj_eq_proj_iff.1 heq
  simpa [hyperbolicMap.apply_one, a, b] using congrArg (fun v : HyperbolicPlane => v 1) hk

/-- An open set of the plane that misses the origin and meets none of its translates. -/
def IsSlice (U : Opens HyperbolicPlane) : Prop :=
  (0 : HyperbolicPlane) ∉ U ∧ ∀ v ∈ U, ∀ k, hyperbolicMap k v ∈ U → k = 0

theorem IsSlice.mono {U V : Opens HyperbolicPlane} (h : IsSlice V) (hUV : U ≤ V) : IsSlice U :=
  ⟨fun h0 => h.1 (hUV h0), fun v hv k hk => h.2 v (hUV hv) k (hUV hk)⟩

/-- Every point of the punctured plane lies in a slice. -/
theorem exists_isSlice {v : HyperbolicPlane} (hv : v ≠ 0) : ∃ U, IsSlice U ∧ v ∈ U := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (by ext i; exact h i)
  refine ⟨⟨{w | w i / v i ∈ Set.Ioo (2 / 3 : ℝ) (4 / 3)},
    isOpen_Ioo.preimage ((EuclideanSpace.proj i).continuous.div_const _)⟩, ⟨?_, ?_⟩, ?_⟩
  · show ¬ (0 : HyperbolicPlane) i / v i ∈ Set.Ioo (2 / 3 : ℝ) (4 / 3)
    simp [show (0 : ℝ) ≤ 2 / 3 by norm_num]
  · intro w hw k hk
    obtain ⟨e, he, hek⟩ : ∃ e : ℤ,
        (∀ x : HyperbolicPlane, hyperbolicMap k x i = (2 : ℝ) ^ e * x i) ∧
        (e = 0 → k = 0) := by
      fin_cases i
      · exact ⟨k, hyperbolicMap.apply_zero k, id⟩
      · exact ⟨-k, hyperbolicMap.apply_one k, neg_eq_zero.1⟩
    obtain ⟨hw₁, hw₂⟩ := hw
    obtain ⟨hk₁, hk₂⟩ := hk
    rw [he, mul_div_assoc] at hk₁ hk₂
    have hp : (0 : ℝ) < 2 ^ e := by positivity
    apply hek
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 : ℝ) ^ e ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_neg, zpow_one] at this
      nlinarith
    · have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_one] at this
      nlinarith
  · show v i / v i ∈ Set.Ioo (2 / 3 : ℝ) (4 / 3)
    rw [div_self hi]
    constructor <;> norm_num

/-- A slice as a part of the orbit space. -/
def sliceMap {U : Opens HyperbolicPlane} (hU : IsSlice U) (v : U) : HyperbolicOrbitSpace :=
  proj ⟨v.1, fun h => hU.1 (h ▸ v.2)⟩

/-- A slice is carried homeomorphically onto an open subset of the orbit space. -/
theorem isOpenEmbedding_sliceMap {U : Opens HyperbolicPlane} (hU : IsSlice U) :
    IsOpenEmbedding (sliceMap hU) := by
  let j (v : U) : {v : HyperbolicPlane // v ≠ 0} := ⟨v.1, fun h => hU.1 (h ▸ v.2)⟩
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      U.2.isOpenEmbedding_subtypeVal
  refine .of_continuous_injective_isOpenMap (continuous_proj.comp hj.continuous) ?_
    (isOpenMap_proj.comp hj.isOpenMap)
  intro v w h
  obtain ⟨k, hk⟩ := proj_eq_proj_iff.1 h
  obtain rfl := hU.2 v.1 v.2 k (hk ▸ w.2)
  exact Subtype.ext ((hyperbolicMap.zero _).symm.trans hk)

end HyperbolicOrbitSpace

end
