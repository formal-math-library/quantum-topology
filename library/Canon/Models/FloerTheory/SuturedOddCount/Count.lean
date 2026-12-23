/-
Lemmas only: an odd count modulo two, and homology smaller than the complex.
-/
import Canon.Models.FloerTheory.SuturedOddCount.Bigon
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Sutured.Floer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# An odd count of disks

At the complex structure the pushed diagram has exactly one counted disk from one corner of a
bigon to the other.  So the differential modulo two is not zero and the homology modulo two is
smaller than the complex.

## Main results

* `FloerTheory.SuturedOddCount.mem_outerRegions_iff`: the outer regions.
* `FloerTheory.SuturedOddCount.diskCount_eq_one`: the odd count.
* `FloerTheory.SuturedOddCount.exists_finrank_homologyModTwo_lt`: a diagram, data and a path with
  homology modulo two of dimension less than the number of generators.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open Sutured Sutured.Shell FloerTheory.SuturedShellCount

noncomputable section

namespace FloerTheory.SuturedOddCount

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

instance : Nonempty diagram.Surface := inferInstanceAs (Nonempty Equator)

theorem continuous_gap : Continuous gap := by
  have hu : Continuous fun v : Equator => logRadius (v : ℂ) :=
    continuousOn_logRadius.comp_continuous continuous_subtype_val fun v => Equator.ne_zero v
  have hc : Continuous fun v : Equator => cosArg (v : ℂ) :=
    continuousOn_cosArg.comp_continuous continuous_subtype_val fun v => Equator.ne_zero v
  exact (hu.sub continuous_const).mul ((hu.sub continuous_const).add (hc.pow 2))

theorem gap_eq_zero_iff {p : Equator} :
    gap p = 0 ↔ p ∈ range (equatorCircle 0 1) ∪ range upperCircle := by
  rw [gap, mul_eq_zero, mem_union, mem_range_equatorCircle, mem_range_upperCircle]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- **The outer regions** are the points with positive gap. -/
theorem mem_outerRegions_iff {w : Equator} : w ∈ diagram.outerRegions ↔ 0 < gap w := by
  have hl : Manifold3.circleSet diagram.lower = range (equatorCircle 0 1) :=
    circleSet_equatorCircle 0 1
  have hu : Manifold3.circleSet diagram.upper = range upperCircle := by
    rw [upper_eq]
    exact iUnion_const (ι := Fin 1) _
  have hU : ((Manifold3.circleSet diagram.lower ∪ Manifold3.circleSet diagram.upper) :
      Set Equator) = range (equatorCircle 0 1) ∪ range upperCircle :=
    congrArg₂ (fun A B : Set Equator => A ∪ B) hl hu
  suffices key : ∀ Z : Set Equator, Z = range (equatorCircle 0 1) ∪ range upperCircle →
      (w ∉ Z ∧ (closure (equator '' connectedComponentIn Zᶜ w) ∩
        (𝓡∂ 3).boundary Shell).Nonempty ↔ 0 < gap w) from key _ hU
  intro Z hZ
  subst hZ
  set U := (range (equatorCircle 0 1) ∪ range upperCircle)ᶜ with hUdef
  have hmem : ∀ v, v ∈ U ↔ gap v ≠ 0 := fun v => gap_eq_zero_iff.not.symm
  constructor
  · rintro ⟨hoff, _, hq, hqb⟩
    by_contra hle
    have hneg : gap w < 0 := lt_of_le_of_ne (not_lt.1 hle) ((hmem w).1 hoff)
    have hC : ∀ v ∈ connectedComponentIn U w, gap v < 0 := fun v hv => by
      by_contra hlt
      obtain ⟨v', hv', h0⟩ := isPreconnected_connectedComponentIn.intermediate_value₂
        (mem_connectedComponentIn hoff) hv continuous_gap.continuousOn continuousOn_const
        hneg.le (not_lt.1 hlt)
      exact (hmem v').1 (connectedComponentIn_subset _ _ hv') h0
    set K : Set Equator := (Subtype.val : Equator → ℂ) ⁻¹'
      (closedBall (0 : ℂ) (Real.exp 2) \ ball 0 (Real.exp (-2))) with hK
    have hKc : IsCompact K := by
      refine (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff ?_).2
        ((isCompact_closedBall _ _).diff isOpen_ball)
      rintro v ⟨-, hv⟩
      exact ⟨⟨v, fun h0 => hv (by rw [show v = 0 from h0]; exact mem_ball_self (Real.exp_pos _))⟩,
        rfl⟩
    have hCK : connectedComponentIn U w ⊆ K := fun v hv => by
      have hg := hC v hv
      have hc : cosArg (v : ℂ) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_cosArg_le (v : ℂ), abs_nonneg (cosArg (v : ℂ))]
      have hb : |logRadius (v : ℂ)| ≤ 2 := by
        rw [gap] at hg
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (cosArg (v : ℂ))]
      have hn : 0 < ‖(v : ℂ)‖ := norm_pos_iff.2 (Equator.ne_zero v)
      rw [logRadius, abs_le] at hb
      simp only [hK, mem_preimage, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
      exact ⟨(Real.log_le_iff_le_exp hn).1 hb.2, (Real.le_log_iff_exp_le hn).1 hb.1⟩
    obtain ⟨v, -, rfl⟩ := closure_minimal (image_mono hCK)
      (hKc.image isEmbedding_equator.continuous).isClosed hq
    exact disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (M := Shell))
      (equator_mem_interior v) hqb
  · intro h
    obtain ⟨u, hu, hre⟩ := exists_eq_equatorRay w
    refine ⟨(hmem w).2 h.ne', component_meets_boundary hu ?_⟩
    have hray : ∀ t, gap (equatorRay u t) =
        (t - 1) * (t - 3 / 2 + (u : ℂ).re ^ 2) := fun t => by
      rw [gap, logRadius_equatorRay, cosArg_equatorRay]
    rw [gap, ← hre] at h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl fun t ht => (hmem _).2 (by
        rw [hray]; exact (mul_pos (by linarith) (by linarith)).ne')
    · exact Or.inr fun t ht => (hmem _).2 (by
        rw [hray]; exact (mul_pos_of_neg_of_neg (by linarith) (by linarith)).ne')

theorem coordTuple_mem_inter {s : ℝ} (hs : s = 1 ∨ s = -1) :
    coordTuple (((s * (π / 2) : ℝ) : ℂ) * I) ∈
      torus (range ∘ diagram.lower) ∩ torus (range ∘ diagram.upper) := by
  rw [range_circles.1, range_circles.2]
  rcases hs with rfl | rfl
  exacts [fromPoint_toPoint_mem.2, fromPoint_toPoint_mem.1]

/-- The generator at the first corner. -/
def fromGenerator : diagram.Generator := ⟨fromPoint, coordTuple_mem_inter (Or.inr rfl)⟩

/-- The generator at the second corner. -/
def toGenerator : diagram.Generator := ⟨toPoint, coordTuple_mem_inter (Or.inl rfl)⟩

variable (T : SurfaceFloerData (range ∘ diagram.lower) (range ∘ diagram.upper))

/-- The complex structure is a path of every choice of data. -/
theorem complexStructurePath_mem_paths :
    complexStructurePath (d := diagram.size) diagram.SymProduct ∈ T.paths := by
  obtain ⟨F, ⟨⟨hfin, hdis, hV, hdiag, hB, htor, hg⟩, -⟩⟩ := T.exists_isNearlySymmetric
  have hI := ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag T.metric
  exact ⟨⟨hI, fun _ _ => ⟨⟨hfin, hdis, hV, hdiag, hB, htor, hg⟩, hI⟩⟩, fun _ => rfl⟩

variable (J : T.Path) (hJ : J.1 = complexStructurePath (d := diagram.size) diagram.SymProduct)

include hJ in
/-- **The odd count.** -/
theorem diskCount_eq_one :
    diskCount SymmetricProductSpace.mk (range ∘ diagram.lower) (range ∘ diagram.upper) J.1
      (fromGenerator : diagram.SymProduct) toGenerator
      (diagram.IsCounted fromGenerator toGenerator) = 1 := by
  rw [hJ]
  have key : ∀ (a b : Fin 1 → Set Equator), a = lowerFamily → b = upperFamily →
      ∀ P : WhitneyClass (torus a) (torus b) fromPoint toPoint → Prop,
      (∀ φ, P φ ↔ (∀ μ : ℤ,
          HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 1) ∧
        ∀ p : Equator, 0 < gap p → ∀ n : ℤ,
          HasClassMultiplicity SymmetricProductSpace.mk a b p φ n ↔ n = 0) →
      diskCount SymmetricProductSpace.mk a b StandardDisk.smulI fromPoint toPoint P = 1 := by
    intro a b ha hb P hP
    subst ha hb
    classical
    unfold HeegaardFloer.diskCount
    have hlens : P lensClass := (hP _).2 ⟨hasClassMaslovIndex_lensClass_iff,
      fun p hp => hasClassMultiplicity_lensClass_iff hp⟩
    refine (finsum_eq_single _ lensClass fun φ hφ => ?_).trans ?_
    · split_ifs with h
      · by_contra hne
        exact hφ (eq_lensClass_of_holomorphic
          (Set.nonempty_of_ncard_ne_zero fun h0 => hne ((congrArg Nat.cast h0).trans Nat.cast_zero))
          fun p hp => (((hP φ).1 h.2).2 p hp 0).2 rfl)
      · rfl
    · rw [if_pos ⟨(hasClassMaslovIndex_lensClass_iff 1).2 rfl, hlens⟩]
      exact (congrArg Nat.cast ncard_unparametrizedModuli_lensClass).trans Nat.cast_one
  exact key _ _ range_circles.1 range_circles.2 _ fun φ => and_congr Iff.rfl
    (forall_congr' fun p => imp_congr mem_outerRegions_iff Iff.rfl)

omit hJ in
/-- An entry one makes the homology smaller than the complex. -/
theorem finrank_homologyModTwo_lt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} (D : BalancedDiagram γ)
    [Nonempty D.Surface] (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path)
    {x y : D.Generator} (h : diskCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J.1 (x : D.SymProduct) y (D.IsCounted x y) = 1) :
    Module.finrank (ZMod 2) (D.homologyModTwo T J) < Nat.card D.Generator := by
  classical
  have : Finite D.Generator := by
    have := D.t2Space_surface
    exact (FloerAnalysis.finite_generators D.isCurveFamily_lower D.isCurveFamily_upper
      D.transverse).to_subtype
  have := Fintype.ofFinite D.Generator
  unfold BalancedDiagram.homologyModTwo differentialHomology
  set δ := Finsupp.linearCombination (ZMod 2) fun x : D.Generator =>
    ∑ᶠ y : D.Generator, Finsupp.single y (diskCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J.1 (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y))
  have hne : LinearMap.ker δ ≠ ⊤ := fun htop => by
    have h0 : δ (Finsupp.single x 1) = 0 := LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
    rw [Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype] at h0
    have hy := DFunLike.congr_fun h0 y
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single y (fun z _ hz => by simp [hz])
      (by simp), Finsupp.single_eq_same, h] at hy
    exact one_ne_zero hy
  refine lt_of_le_of_lt (Submodule.finrank_quotient_le _) ?_
  refine (Submodule.finrank_lt hne).trans_eq ?_
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

/-- **Homology modulo two smaller than the complex**: the differential is not zero. -/
theorem exists_finrank_homologyModTwo_lt :
    ∃ (T : SurfaceFloerData (range ∘ diagram.lower) (range ∘ diagram.upper)) (J : T.Path),
      diskCount SymmetricProductSpace.mk (range ∘ diagram.lower) (range ∘ diagram.upper) J.1
        (fromGenerator : diagram.SymProduct) toGenerator
        (diagram.IsCounted fromGenerator toGenerator) = 1 ∧
      Module.finrank (ZMod 2) (diagram.homologyModTwo T J) < Nat.card diagram.Generator := by
  obtain ⟨T⟩ := diagram.nonempty_surfaceFloerData
  let J : T.Path := ⟨_, complexStructurePath_mem_paths T⟩
  exact ⟨T, J, diskCount_eq_one T J rfl,
    finrank_homologyModTwo_lt diagram T J (diskCount_eq_one T J rfl)⟩

end FloerTheory.SuturedOddCount
