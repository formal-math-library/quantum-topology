/-
The deleted space of a bundle of vector spaces, and the trivial line bundle.
-/
import Canon.Lemmas.RelativeCohomology.StepGenerator
import Mathlib.Topology.VectorBundle.Constructions

/-!
# The deleted space of a bundle, and the trivial line bundle

For a bundle of vector spaces `E` over `B`, the deleted space `E₀` is the set of the nonzero
vectors of the total space; each fibre pair `(E_b, E_b ∖ 0)` maps into the pair `(E, E₀)`.

For the trivial line bundle `B × ℝ^1` the coordinate of the fibre is a function on the total
space without zero on the deleted space; its step class restricts on every fibre pair to the step
class of `ℝ^1`, which is not zero, and it generates `H^1(E, E₀)` freely when `B` is
path-connected.  Over a base of two points there is a class that is not zero on one fibre and
zero on the other.

## Main definitions

* `Bundle.deletedSpace`: the nonzero vectors of the total space.
* `Bundle.fiberInclusion`, `Bundle.projection`: the inclusion of a fibre and the projection of
  the bundle, as continuous maps.
* `Bundle.trivialLineClass`: the step class of the fibre coordinate of the trivial line bundle.
* `Bundle.twoLinesClass`: a class of the trivial line bundle over two points that is zero on one
  fibre only.
-/

universe u v w

open AlgebraicTopology

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The empty set is open in its union with any subset. -/
theorem isOpen_preimage_val_empty_union_left (T : Set X) :
    IsOpen (Subtype.val ⁻¹' (∅ : Set X) : Set ↥((∅ : Set X) ∪ T)) := by
  rw [Set.preimage_empty]
  exact isOpen_empty

/-- A subset is open in its union with the empty set. -/
theorem isOpen_preimage_val_empty_union_right (T : Set X) :
    IsOpen (Subtype.val ⁻¹' T : Set ↥((∅ : Set X) ∪ T)) := by
  have h : (Subtype.val ⁻¹' T : Set ↥((∅ : Set X) ∪ T)) = Set.univ :=
    Set.eq_univ_of_forall fun x => x.2.elim (fun hx => absurd hx (Set.notMem_empty _)) id
  rw [h]
  exact isOpen_univ

/-- The identity maps a subset into its union with another subset. -/
theorem mapsTo_id_union_right (S T : Set X) :
    Set.MapsTo (ContinuousMap.id X) T (S ∪ T) := fun _ hx => Or.inr hx

/-- The step class of the coordinate of `ℝ^1` is not zero, over a ring that is not zero: it takes
the value `1` on the path from `-1` to `1`. -/
theorem relativeCohomology.stepClass_apply_zero_ne_zero (R : Type w) [CommRing R] [Nontrivial R] :
    relativeCohomology.stepClass R (continuous_apply (0 : Fin 1))
      apply_zero_ne_zero_of_mem_compl ≠ 0 := by
  intro h
  have hx : (fun _ : Fin 1 => (-1 : ℝ)) 0 < 0 := by norm_num
  have hy : 0 < (fun _ : Fin 1 => (1 : ℝ)) 0 := one_pos
  have γ : Path (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) :=
    ⟨⟨fun t _ => 2 * (t : ℝ) - 1, by fun_prop⟩, by ext; norm_num, by ext; norm_num⟩
  have h1 := relativeCohomology.evalPath_stepClass R (continuous_apply (0 : Fin 1))
    apply_zero_ne_zero_of_mem_compl (mem_compl_zero_of_apply_zero_ne_zero (ne_of_lt hx))
    (mem_compl_zero_of_apply_zero_ne_zero (ne_of_gt hy)) γ
  rw [h, map_zero] at h1
  norm_num at h1

end AlgebraicTopology

namespace Bundle

section Deleted

variable {B : Type u} (F : Type v) (E : B → Type u)

/-- The **deleted space** `E₀` of a bundle of vector spaces: the set of the nonzero vectors of
the total space, the complement of the zero section. -/
def deletedSpace [∀ b, Zero (E b)] : Set (TotalSpace F E) :=
  {x | x.2 ≠ 0}

variable [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The inclusion of the fibre over `b` into the total space of a fibre bundle. -/
def fiberInclusion (b : B) : C(E b, TotalSpace F E) :=
  ⟨fun x => ⟨b, x⟩, FiberBundle.continuous_totalSpaceMk F E b⟩

/-- The projection of a fibre bundle, as a continuous map. -/
def projection : C(TotalSpace F E, B) :=
  ⟨TotalSpace.proj, FiberBundle.continuous_proj F E⟩

/-- The inclusion of a fibre maps the nonzero vectors of the fibre into the deleted space: it is
a map of pairs `(E_b, E_b ∖ 0) → (E, E₀)`. -/
theorem mapsTo_fiberInclusion [∀ b, Zero (E b)] (b : B) :
    Set.MapsTo (fiberInclusion F E b) ({0}ᶜ : Set (E b)) (deletedSpace F E) :=
  fun _ hx => hx

end Deleted

/-! ### The trivial line bundle -/

section TrivialLine

variable (B : Type) [TopologicalSpace B]

/-- The total space of the trivial line bundle read in the product `B × ℝ`: a vector `v` over
`b` goes to `(b, v 0)`. -/
def trivialLineChart : C(TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)), B × ℝ) :=
  ⟨fun p => (p.1, p.2 0),
    (continuous_fst.comp (Trivial.homeomorphProd B (Fin 1 → ℝ)).continuous).prodMk
      ((continuous_apply 0).comp
        (continuous_snd.comp (Trivial.homeomorphProd B (Fin 1 → ℝ)).continuous))⟩

/-- The inverse reading: `(b, t)` goes to the vector with coordinate `t` over `b`. -/
def trivialLineChartSymm : C(B × ℝ, TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) :=
  ⟨fun q => ⟨q.1, fun _ => q.2⟩,
    (Trivial.homeomorphProd B (Fin 1 → ℝ)).symm.continuous.comp
      (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))⟩

/-- The chart maps the deleted space into the points with second component other than zero. -/
theorem mapsTo_trivialLineChart :
    Set.MapsTo (trivialLineChart B) (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)))
      ((Prod.snd : B × ℝ → ℝ) ⁻¹' ({0}ᶜ : Set ℝ)) :=
  fun p hp h0 => hp (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)

/-- The inverse chart maps the points with second component other than zero into the deleted
space. -/
theorem mapsTo_trivialLineChartSymm :
    Set.MapsTo (trivialLineChartSymm B) ((Prod.snd : B × ℝ → ℝ) ⁻¹' ({0}ᶜ : Set ℝ))
      (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) :=
  fun _ hq h0 => hq (congrFun h0 0)

/-- The inverse chart after the chart is the identity. -/
theorem trivialLineChartSymm_comp :
    (trivialLineChartSymm B).comp (trivialLineChart B) = ContinuousMap.id _ :=
  ContinuousMap.ext fun p => by
    obtain ⟨b, v⟩ := p
    change (⟨b, fun _ => v 0⟩ : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) = ⟨b, v⟩
    congr 1
    exact funext fun i => by rw [Subsingleton.elim i 0]

/-- The chart after the inverse chart is the identity. -/
theorem trivialLineChart_comp :
    (trivialLineChart B).comp (trivialLineChartSymm B) = ContinuousMap.id _ :=
  ContinuousMap.ext fun _ => rfl

/-- The fibre coordinate of the trivial line bundle is continuous. -/
theorem continuous_trivialLineCoordinate :
    Continuous fun p : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) => p.2 0 :=
  continuous_snd.comp (trivialLineChart B).continuous

/-- The fibre coordinate of the trivial line bundle has no zero on the deleted space. -/
theorem trivialLineCoordinate_ne_zero :
    ∀ p ∈ deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)),
      (fun p : TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) => p.2 0) p ≠ 0 :=
  fun _ hp => mapsTo_trivialLineChart B hp

variable (R : Type w) [CommRing R]

/-- The class of `H^1(E, E₀; R)` of the trivial line bundle `E = B × ℝ^1`: the step class of the
fibre coordinate, the class of the coboundary of the cochain with value `1` at the vectors with
positive coordinate and `0` at the others. -/
noncomputable def trivialLineClass :
    relativeCohomology R (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) R
      (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) 1 :=
  relativeCohomology.stepClass R (continuous_trivialLineCoordinate B)
    (trivialLineCoordinate_ne_zero B)

/-- The class of the trivial line bundle restricts, on every fibre pair, to the step class of the
coordinate of `ℝ^1`. -/
theorem map_fiberInclusion_trivialLineClass (b : B) :
    relativeCohomology.map R R 1 (fiberInclusion (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) b)
        (mapsTo_fiberInclusion (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) b) (trivialLineClass B R) =
      relativeCohomology.stepClass R (continuous_apply (0 : Fin 1))
        apply_zero_ne_zero_of_mem_compl :=
  relativeCohomology.map_stepClass R _ _ _ _ _ _

/-- The class of the trivial line bundle is the step class of the second projection of `B × ℝ`,
read through the chart. -/
theorem map_trivialLineChart_stepClass :
    relativeCohomology.map R R 1 (trivialLineChart B) (mapsTo_trivialLineChart B)
        (relativeCohomology.stepClass R continuous_snd
          (ne_zero_of_mem_preimage_compl_zero (Prod.snd : B × ℝ → ℝ))) =
      trivialLineClass B R :=
  relativeCohomology.map_stepClass R _ _ _ _ _ _

/-- **The trivial line bundle over a path-connected base.**  Every class of `H^1(E, E₀; R)` is a
multiple of the class of the trivial line bundle, with a unique multiplier. -/
theorem existsUnique_eq_smul_trivialLineClass [PathConnectedSpace B]
    (c : relativeCohomology R (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) R
      (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) 1) :
    ∃! r : R, c = r • trivialLineClass B R := by
  rw [← map_trivialLineChart_stepClass]
  exact relativeCohomology.existsUnique_eq_smul_map_of_bijective R _
    (relativeCohomology.bijective_map_of_inverse R R 1 (trivialLineChart B)
      (trivialLineChartSymm B) (mapsTo_trivialLineChart B) (mapsTo_trivialLineChartSymm B)
      (trivialLineChartSymm_comp B) (trivialLineChart_comp B))
    (relativeCohomology.existsUnique_eq_smul_stepClass_snd R B) c

end TrivialLine

/-! ### Two lines -/

section TwoLines

/-- A function on the total space of the trivial line bundle over two points: the coordinate on
the line over `false`, the exponential of the coordinate on the line over `true`. -/
noncomputable def twoLinesFunction
    (p : TotalSpace (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))) : ℝ :=
  if p.1 then Real.exp (p.2 0) else p.2 0

/-- The function on the two lines is continuous. -/
theorem continuous_twoLinesFunction : Continuous twoLinesFunction := by
  have h : Continuous fun q : Bool × ℝ => if q.1 then Real.exp q.2 else q.2 :=
    continuous_prod_of_discrete_left.2 fun b => by
      cases b
      · exact continuous_id
      · exact Real.continuous_exp
  exact h.comp (trivialLineChart Bool).continuous

/-- The function on the two lines has no zero on the deleted space. -/
theorem twoLinesFunction_ne_zero :
    ∀ p ∈ deletedSpace (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)), twoLinesFunction p ≠ 0 := by
  intro p hp
  rw [twoLinesFunction]
  split_ifs
  · exact (Real.exp_pos _).ne'
  · exact trivialLineCoordinate_ne_zero Bool p hp

variable (R : Type w) [CommRing R]

/-- A class of `H^1(E, E₀; R)` of the trivial line bundle over two points: the step class of the
function on the two lines. -/
noncomputable def twoLinesClass :
    relativeCohomology R (TotalSpace (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))) R
      (deletedSpace (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))) 1 :=
  relativeCohomology.stepClass R continuous_twoLinesFunction twoLinesFunction_ne_zero

/-- On the fibre over `false` the class of the two lines restricts to the step class of the
coordinate of `ℝ^1`. -/
theorem map_fiberInclusion_false_twoLinesClass :
    relativeCohomology.map R R 1 (fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) false)
        (mapsTo_fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) false)
        (twoLinesClass R) =
      relativeCohomology.stepClass R (continuous_apply (0 : Fin 1))
        apply_zero_ne_zero_of_mem_compl :=
  relativeCohomology.map_stepClass R _ _ _ _ _ _

/-- On the fibre over `true` the class of the two lines restricts to zero. -/
theorem map_fiberInclusion_true_twoLinesClass :
    relativeCohomology.map R R 1 (fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) true)
        (mapsTo_fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) true)
        (twoLinesClass R) = 0 := by
  have hc : Continuous (twoLinesFunction ∘
      fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) true) :=
    continuous_twoLinesFunction.comp (fiberInclusion _ _ true).continuous
  have hS : ∀ v ∈ ({0}ᶜ : Set (Fin 1 → ℝ)),
      (twoLinesFunction ∘ fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) true) v ≠ 0 :=
    fun v _ => (Real.exp_pos (v 0)).ne'
  rw [twoLinesClass, relativeCohomology.map_stepClass R _ _ _ _ hc hS]
  exact relativeCohomology.stepClass_eq_zero_of_pos R hc hS fun v => Real.exp_pos (v 0)

end TwoLines

end Bundle
