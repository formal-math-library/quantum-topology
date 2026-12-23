/-
The plumbing of `T² × D²` and `D² × S²` is spin.
-/
import Canon.TopManifold.Spin
import Canon.Lemmas.RelativeCohomology.CupCover
import Canon.Lemmas.SingularCohomology.ClosedMayerVietoris
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Lemmas.SingularCohomology.TwoCocycleExact
import Canon.Lemmas.TopManifold.PlumbingBoundary

/-!
# The plumbing is spin

Modulo two a class of degree two of the plumbing is pulled back from the torus plus pulled back
from the sphere.  On the torus such a class is exact near the holed torus and on a disc, and on
the sphere off either pole, so it has representatives that vanish on the boundary and whose squares
vanish relative to it; the two cross terms cancel.

## Main results

* `TopManifold.Plumbing.isSpinFourManifold`: the plumbing is spin.
-/

open Set Metric Topology AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace TopManifold.Plumbing

/-- The second cohomology modulo two. -/
abbrev modTwoH2 (X : Type) [TopologicalSpace X] := singularCohomologyB (ZMod 2) X (ZMod 2) 2

/-- The pullback on it. -/
abbrev modTwoPull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    modTwoH2 Y →ₗ[ZMod 2] modTwoH2 X :=
  singularCohomologyB.map (ZMod 2) (ZMod 2) 2 f

/-- A constant map kills the second cohomology. -/
theorem modTwoPull_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y : Y)
    (c : modTwoH2 Y) : modTwoPull (ContinuousMap.const X y) c = 0 := by
  have : Subsingleton (modTwoH2 PUnit.{1}) :=
    subsingleton_singularCohomology_of_subsingleton (ZMod 2) (ZMod 2) (X := PUnit.{1}) two_ne_zero
  show singularCohomologyB.map (ZMod 2) (ZMod 2) 2 ((ContinuousMap.const PUnit.{1} y).comp
    (ContinuousMap.const X PUnit.unit)) c = 0
  rw [← singularCohomologyB.map_map, Subsingleton.elim (singularCohomologyB.map (ZMod 2) (ZMod 2) 2
    (ContinuousMap.const PUnit.{1} y) c) 0, map_zero]

/-- A space homotopy equivalent to the circle has no second cohomology modulo two. -/
theorem subsingleton_modTwoH2_of_homotopyEquiv {X : Type} [TopologicalSpace X]
    (e : ContinuousMap.HomotopyEquiv X Circle) : Subsingleton (modTwoH2 X) := by
  have h2 : Subsingleton ((singularChainsOver (ZMod 2) Circle).homology 2) :=
    have := subsingleton_singularHomology_sphere (M := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
      (k := 2) (d := 1) two_ne_zero (by omega)
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) 2
      (Circle.homeomorphEuclideanSphere).toHomotopyEquiv).toEquiv.subsingleton
  have : Module.Projective (ZMod 2) ((singularChainsOver (ZMod 2) Circle).homology 1) :=
    Module.Projective.of_free
  have hC : Subsingleton (modTwoH2 Circle) := by
    refine subsingleton_of_forall_eq 0 fun c => ?_
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    obtain ⟨ψ, hψ⟩ := exists_singularCoboundary_eq_of_homology_two (ZMod 2) Circle (ZMod 2) h2
      (mem_singularCocycles.1 φ.2)
    exact singularCohomologyB.mk_eq_zero_iff.2 ⟨ψ, hψ⟩
  exact (singularCohomologyB.equivOfHomotopyEquiv (ZMod 2) (ZMod 2) 2 e).symm.toEquiv.subsingleton

/-- A class is zero if it is zero on two open sets with contractible intersection. -/
theorem modTwoH2_eq_zero_of_cover {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) [ContractibleSpace ↥(U ∩ V)] (c : modTwoH2 X)
    (hcU : modTwoPull (subsetInclusion U) c = 0) (hcV : modTwoPull (subsetInclusion V) c = 0) :
    c = 0 := by
  have : Subsingleton (singularCohomologyB (ZMod 2) ↥(U ∩ V) (ZMod 2) 1) :=
    subsingleton_singularCohomology_of_contractibleSpace (R := ZMod 2) (A := ZMod 2)
      (X := ↥(U ∩ V)) one_ne_zero
  exact singularCohomologyB.eq_zero_of_openCover hU hV hUV
    (fun g => ⟨0, 0, Subsingleton.elim _ _⟩) c hcU hcV

/-- The part of the torus near the holed torus. -/
def holedNhd : Set Torus := {t | torusHeight t < 1 / 2}

/-- The disc of the torus over which the sphere is plumbed. -/
def discNhd : Set Torus := {t | 0 < (t.1 : ℂ).re ∧ 0 < (t.2 : ℂ).re}

/-- The two cover the torus. -/
theorem holedNhd_union_discNhd : holedNhd ∪ discNhd = univ := by
  refine eq_univ_iff_forall.2 fun t => ?_
  rcases lt_or_ge (torusHeight t) (1 / 2) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by linarith [(le_min_iff.1 h).1], by linarith [(le_min_iff.1 h).2]⟩

/-- The neighbourhood of the holed torus is open. -/
theorem isOpen_holedNhd : IsOpen holedNhd :=
  isOpen_lt continuous_torusHeight continuous_const

/-- The disc is open. -/
theorem isOpen_discNhd : IsOpen discNhd :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun t : Torus => (t.1 : ℂ).re)).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous fun t : Torus => (t.2 : ℂ).re))

/-- The disc is contractible. -/
theorem contractibleSpace_discNhd : ContractibleSpace discNhd := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨(1, 1), by simp [discNhd]⟩, ⟨⟨⟨fun q =>
    ⟨(circleShift q.1 q.2.1.1, circleShift q.1 q.2.1.2),
      lt_of_lt_of_le q.2.2.1 (re_le_re_circleShift q.1.2.1 q.1.2.2 _),
      lt_of_lt_of_le q.2.2.2 (re_le_re_circleShift q.1.2.1 q.1.2.2 _)⟩, ?_⟩,
    fun t => Subtype.ext (Prod.ext (circleShift_zero _) (circleShift_zero _)),
    fun t => Subtype.ext (Prod.ext (circleShift_one _) (circleShift_one _))⟩⟩⟩
  exact ((continuous_circleShift (by fun_prop) (by fun_prop) fun q =>
    (show (-1 : ℝ) < 0 by norm_num).trans q.2.2.1).prodMk
    (continuous_circleShift (by fun_prop) (by fun_prop) fun q =>
      (show (-1 : ℝ) < 0 by norm_num).trans q.2.2.2)).subtype_mk _

/-- The point `-1` is to the left. -/
theorem re_circleNegOne_lt : (circleNegOne : ℂ).re < 1 / 2 := by
  rw [re_circleNegOne]; norm_num

/-- The part of the neighbourhood where the first coordinate is to the left. -/
def leftPart : Set holedNhd := {t | (t.1.1 : ℂ).re < 1 / 2}

/-- The part of the neighbourhood where the second coordinate is to the left. -/
def lowerPart : Set holedNhd := {t | (t.1.2 : ℂ).re < 1 / 2}

/-- Moving to the left stays in the neighbourhood. -/
theorem mem_holedNhd_of_le (t : holedNhd) {s : Torus} (h1 : (s.1 : ℂ).re ≤ (t.1.1 : ℂ).re)
    (h2 : (s.2 : ℂ).re ≤ (t.1.2 : ℂ).re) : s ∈ holedNhd :=
  lt_of_le_of_lt (min_le_min h1 h2) t.2

/-- The first part retracts on a circle. -/
def leftPartEquiv : ContinuousMap.HomotopyEquiv leftPart Circle where
  toFun := ⟨fun t => t.1.1.2, by fun_prop⟩
  invFun := ⟨fun z => ⟨⟨(circleNegOne, z), lt_of_le_of_lt (min_le_left _ _) re_circleNegOne_lt⟩,
    re_circleNegOne_lt⟩, ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _⟩
  left_inv := .symm ⟨⟨⟨fun q => ⟨⟨(circleShiftNeg q.1 q.2.1.1.1, q.2.1.1.2),
        mem_holedNhd_of_le q.2.1 (re_circleShiftNeg_le q.1.2.1 q.1.2.2 _) le_rfl⟩,
      lt_of_le_of_lt (re_circleShiftNeg_le q.1.2.1 q.1.2.2 _) q.2.2⟩,
      (((continuous_circleShiftNeg (by fun_prop) (by fun_prop) fun q =>
        (show _ < (1 / 2 : ℝ) from q.2.2).trans (by norm_num)).prodMk
        (by fun_prop)).subtype_mk _).subtype_mk _⟩,
    fun t => Subtype.ext (Subtype.ext (Prod.ext (circleShiftNeg_zero _) rfl)),
    fun t => Subtype.ext (Subtype.ext (Prod.ext (circleShiftNeg_one _) rfl))⟩⟩
  right_inv := .refl _

/-- The second part retracts on a circle. -/
def lowerPartEquiv : ContinuousMap.HomotopyEquiv lowerPart Circle where
  toFun := ⟨fun t => t.1.1.1, by fun_prop⟩
  invFun := ⟨fun z => ⟨⟨(z, circleNegOne), lt_of_le_of_lt (min_le_right _ _) re_circleNegOne_lt⟩,
    re_circleNegOne_lt⟩, ((continuous_id.prodMk continuous_const).subtype_mk _).subtype_mk _⟩
  left_inv := .symm ⟨⟨⟨fun q => ⟨⟨(q.2.1.1.1, circleShiftNeg q.1 q.2.1.1.2),
        mem_holedNhd_of_le q.2.1 le_rfl (re_circleShiftNeg_le q.1.2.1 q.1.2.2 _)⟩,
      lt_of_le_of_lt (re_circleShiftNeg_le q.1.2.1 q.1.2.2 _) q.2.2⟩,
      ((Continuous.prodMk (by fun_prop) (continuous_circleShiftNeg (by fun_prop) (by fun_prop)
        fun q => (show _ < (1 / 2 : ℝ) from q.2.2).trans (by norm_num))).subtype_mk _).subtype_mk
        _⟩,
    fun t => Subtype.ext (Subtype.ext (Prod.ext rfl (circleShiftNeg_zero _))),
    fun t => Subtype.ext (Subtype.ext (Prod.ext rfl (circleShiftNeg_one _)))⟩⟩
  right_inv := .refl _

/-- Near the holed torus there is no second cohomology. -/
theorem subsingleton_modTwoH2_holedNhd : Subsingleton (modTwoH2 holedNhd) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have h1 := subsingleton_modTwoH2_of_homotopyEquiv leftPartEquiv
  have h2 := subsingleton_modTwoH2_of_homotopyEquiv lowerPartEquiv
  have hre : ∀ (τ : I) (z : Circle), (z : ℂ).re < 1 / 2 → (circleShiftNeg τ z : ℂ).re < 1 / 2 :=
    fun τ z hz => lt_of_le_of_lt (re_circleShiftNeg_le τ.2.1 τ.2.2 _) hz
  have : ContractibleSpace ↥(leftPart ∩ lowerPart) := by
    refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨⟨(circleNegOne, circleNegOne),
      lt_of_le_of_lt (min_le_left _ _) re_circleNegOne_lt⟩, re_circleNegOne_lt,
      re_circleNegOne_lt⟩, ⟨⟨⟨fun q =>
      ⟨⟨(circleShiftNeg q.1 q.2.1.1.1, circleShiftNeg q.1 q.2.1.1.2),
        mem_holedNhd_of_le q.2.1 (re_circleShiftNeg_le q.1.2.1 q.1.2.2 _)
          (re_circleShiftNeg_le q.1.2.1 q.1.2.2 _)⟩,
        hre q.1 _ q.2.2.1, hre q.1 _ q.2.2.2⟩,
      (((continuous_circleShiftNeg (by fun_prop) (by fun_prop) fun q =>
        (show _ < (1 / 2 : ℝ) from q.2.2.1).trans (by norm_num)).prodMk
        (continuous_circleShiftNeg (by fun_prop) (by fun_prop) fun q =>
          (show _ < (1 / 2 : ℝ) from q.2.2.2).trans (by norm_num))).subtype_mk _).subtype_mk _⟩,
      fun t => Subtype.ext (Subtype.ext (Prod.ext (circleShiftNeg_zero _) (circleShiftNeg_zero _))),
      fun t => Subtype.ext (Subtype.ext (Prod.ext (circleShiftNeg_one _) (circleShiftNeg_one _)))⟩⟩⟩
  refine modTwoH2_eq_zero_of_cover (U := leftPart) (V := lowerPart)
    (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)
    (eq_univ_iff_forall.2 fun t => ?_) c (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rcases min_lt_iff.1 (show min (t.1.1 : ℂ).re (t.1.2 : ℂ).re < 1 / 2 from t.2) with h | h
  exacts [Or.inl h, Or.inr h]

/-- Every class is exact near the holed torus and on the disc. -/
theorem torus_exact (c : modTwoH2 Torus) :
    modTwoPull (subsetInclusion holedNhd) c = 0 ∧ modTwoPull (subsetInclusion discNhd) c = 0 := by
  have h1 := subsingleton_modTwoH2_holedNhd
  have := contractibleSpace_discNhd
  have h2 : Subsingleton (modTwoH2 discNhd) :=
    subsingleton_singularCohomology_of_contractibleSpace (R := ZMod 2) (A := ZMod 2) (X := discNhd)
      two_ne_zero
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The sphere off a point has no second cohomology. -/
theorem sphere_exact (v : Sphere) (c : modTwoH2 Sphere) :
    modTwoPull (subsetInclusion ({v}ᶜ : Set Sphere)) c = 0 := by
  have := Metric.contractibleSpace_sphere_compl_singleton v
  have h : Subsingleton (modTwoH2 ({v}ᶜ : Set Sphere)) :=
    subsingleton_singularCohomology_of_contractibleSpace (R := ZMod 2) (A := ZMod 2)
      (X := ({v}ᶜ : Set Sphere)) two_ne_zero
  exact Subsingleton.elim _ _

/-- A class that is zero on a subset has a primitive there, also after pulling back. -/
theorem exists_primitive {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X, Y))
    {U : Set Y} (u : singularCocyclesB (ZMod 2) Y (ZMod 2) 2)
    (hu : modTwoPull (subsetInclusion U) (Submodule.Quotient.mk u) = 0) :
    ∃ ζ, singularCoboundary (ZMod 2) ↥(p ⁻¹' U) (ZMod 2) 1 ζ =
      singularCochainMap (ZMod 2) (ZMod 2) 2 ((ContinuousMap.id X).restrict (p ⁻¹' U))
        (singularCocycleMap (ZMod 2) (ZMod 2) 2 p u).1 := by
  obtain ⟨η, hη⟩ := singularCohomologyB.mk_eq_zero_iff.1 hu
  refine ⟨singularCochainMap (ZMod 2) (ZMod 2) 1 (p.restrictPreimage U) η, ?_⟩
  rw [← singularCochainMap_singularCoboundary, hη]
  rfl

/-- A cocycle that is exact on two open sets covering the space, the first of which contains `S`,
is cohomologous to a cocycle relative to `S` whose square is a relative coboundary. -/
theorem exists_relative_square_mem {X : Type} [TopologicalSpace X] {S U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) (hSU : S ⊆ U)
    {u : singularCochain X (ZMod 2) 2} (hu : u ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 2)
    {ζ : singularCochain U (ZMod 2) 1} (hζ : singularCoboundary (ZMod 2) U (ZMod 2) 1 ζ =
      singularCochainMap (ZMod 2) (ZMod 2) 2 ((ContinuousMap.id X).restrict U) u)
    {ξ : singularCochain V (ZMod 2) 1} (hξ : singularCoboundary (ZMod 2) V (ZMod 2) 1 ξ =
      singularCochainMap (ZMod 2) (ZMod 2) 2 ((ContinuousMap.id X).restrict V) u) :
    ∃ η ∈ relativeCocycles (ZMod 2) X (ZMod 2) S 2,
      u - η ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) (∅ : Set X) 2 ∧
        cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 η η ∈
          relativeCoboundaries (ZMod 2) X (ZMod 2) S 4 := by
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  obtain ⟨η, hη, hd⟩ := exists_relativeCocycle_sub_mem_of_restrict_eq hu hζ
  obtain ⟨η', hη', hd'⟩ := exists_relativeCocycle_sub_mem_of_restrict_eq hu hξ
  have hS : η ∈ relativeCocycles (ZMod 2) X (ZMod 2) S 2 :=
    ⟨relativeCochains_le_of_subset hSU 2 hη.1, hη.2⟩
  refine ⟨η, hS, hd, ?_⟩
  obtain ⟨χ, hχ, θ, hθU, hθ⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (cochainCup_mem_relativeCochains_inf m hη.1 hη'.1)
    (mem_singularCocycles.1 (cochainCup_mem_singularCocycles m hη.2 hη'.2))
  have hχ0 : χ = 0 := funext fun s =>
    mem_relativeCochains_iff_forall.1 hχ.1 s fun t => hcov ▸ Set.mem_univ _
  have h1 : cochainCup m 2 2 η η' ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S 4 := by
    refine mem_relativeCoboundaries_iff.2
      ⟨-θ, neg_mem (relativeCochains_le_of_subset hSU _ hθU.1), ?_⟩
    rw [hχ0, zero_sub] at hθ
    have hθ' : singularCoboundaryTo (ZMod 2) X (ZMod 2) 4 θ = -cochainCup m 2 2 η η' := hθ
    rw [map_neg, hθ']
    exact neg_neg _
  obtain ⟨θ', hθ', h⟩ := exists_coboundaryTo_eq_cochainCup_right m hS
    (Submodule.sub_mem _ hd' hd)
  have h2 : cochainCup m 2 2 η (u - η' - (u - η)) ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S 4 := mem_relativeCoboundaries_iff.2 ⟨θ', hθ'.1, h⟩
  rw [cochainCup_eq_cochainCupAux] at h1 h2 ⊢
  rw [show u - η' - (u - η) = η - η' by abel, map_sub] at h2
  convert Submodule.add_mem _ h1 h2 using 1
  abel

/-- Changing a relative cocycle by an absolute coboundary does not change the square. -/
theorem square_sub_square_mem {X : Type} [TopologicalSpace X] {S : Set X}
    {φ ψ : singularCochain X (ZMod 2) 2} (hφ : φ ∈ relativeCocycles (ZMod 2) X (ZMod 2) S 2)
    (hψ : ψ ∈ relativeCocycles (ZMod 2) X (ZMod 2) S 2)
    (h : φ - ψ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) (∅ : Set X) 2) :
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ φ -
        cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 ψ ψ ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S 4 := by
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  obtain ⟨θ, hθ, e⟩ := exists_coboundaryTo_eq_cochainCup_right m hφ h
  obtain ⟨θ', hθ', e'⟩ := exists_coboundaryTo_eq_cochainCup_left m h hψ
  have h1 : cochainCup m 2 2 φ (φ - ψ) ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S 4 :=
    mem_relativeCoboundaries_iff.2 ⟨θ, hθ.1, e⟩
  have h2 : cochainCup m 2 2 (φ - ψ) ψ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S 4 :=
    mem_relativeCoboundaries_iff.2 ⟨θ', hθ'.2, e'⟩
  rw [cochainCup_eq_cochainCupAux] at h1 h2 ⊢
  convert Submodule.add_mem _ h1 h2 using 1
  rw [map_sub, map_sub, LinearMap.sub_apply]
  abel

/-- **A class of degree two is pulled back from the torus plus from the sphere.** -/
theorem exists_pullback_eq (c : modTwoH2 plumbing) :
    c = modTwoPull torusProj (modTwoPull torusSlice c) +
      modTwoPull sphereProj (modTwoPull sphereSlice c) := by
  refine sub_eq_zero.1 ?_
  set d := c - (modTwoPull torusProj (modTwoPull torusSlice c) +
    modTwoPull sphereProj (modTwoPull sphereSlice c)) with hd
  have hT : modTwoPull torusSlice d = 0 := by
    rw [hd, map_sub, map_add]
    simp only [singularCohomologyB.map_map]
    rw [show (torusSlice.comp torusProj).comp torusSlice = torusSlice from rfl,
      show (sphereSlice.comp sphereProj).comp torusSlice =
        ContinuousMap.const Torus (sphereSlice north) from rfl,
      show singularCohomologyB.map (ZMod 2) (ZMod 2) 2
        (ContinuousMap.const Torus (sphereSlice north)) c = 0 from modTwoPull_const _ c,
      add_zero, sub_self]
  have hS : modTwoPull sphereSlice d = 0 := by
    rw [hd, map_sub, map_add]
    simp only [singularCohomologyB.map_map]
    rw [show (sphereSlice.comp sphereProj).comp sphereSlice = sphereSlice from rfl,
      show (torusSlice.comp torusProj).comp sphereSlice =
        ContinuousMap.const Sphere (torusSlice corner) from rfl,
      show singularCohomologyB.map (ZMod 2) (ZMod 2) 2
        (ContinuousMap.const Sphere (torusSlice corner)) c = 0 from modTwoPull_const _ c,
      zero_add, sub_self]
  have := contractibleSpace_inter
  refine modTwoH2_eq_zero_of_cover isOpen_torusPart isOpen_spherePart torusPart_union_spherePart d
    ?_ ?_
  · refine (singularCohomologyB.bijective_map_of_homotopyEquiv torusPartEquiv.symm _ rfl 2).1 ?_
    rw [map_zero, singularCohomologyB.map_map]
    exact hT
  · refine (singularCohomologyB.bijective_map_of_homotopyEquiv spherePartEquiv.symm _ rfl 2).1 ?_
    rw [map_zero, singularCohomologyB.map_map]
    exact hS

/-- **Every square of a relative class vanishes.** -/
theorem cup_self_mem {φ : singularCochain plumbing (ZMod 2) 2}
    (hφ : φ ∈ relativeCocycles (ZMod 2) plumbing (ZMod 2) (boundary 4 plumbing) 2) :
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ φ ∈
      relativeCoboundaries (ZMod 2) plumbing (ZMod 2) (boundary 4 plumbing) 4 := by
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  rw [boundary_eq] at hφ ⊢
  let u := singularCocycleMap (ZMod 2) (ZMod 2) 2 torusSlice ⟨φ, hφ.2⟩
  let w := singularCocycleMap (ZMod 2) (ZMod 2) 2 sphereSlice ⟨φ, hφ.2⟩
  obtain ⟨ζ, hζ⟩ := exists_primitive torusProj u (torus_exact _).1
  obtain ⟨ξ, hξ⟩ := exists_primitive torusProj u (torus_exact _).2
  obtain ⟨η, hη, hηd, hηη⟩ := exists_relative_square_mem (S := {x : plumbing | height x.1 = 0})
    (isOpen_holedNhd.preimage torusProj.continuous) (isOpen_discNhd.preimage torusProj.continuous)
    (by rw [← preimage_union, holedNhd_union_discNhd, preimage_univ])
    (fun x hx => show torusHeight x.1.1 < 1 / 2 by
      rcases height_eq_zero_iff.1 hx with ⟨h, -⟩ | ⟨-, h⟩ <;> linarith)
    (singularCocycleMap (ZMod 2) (ZMod 2) 2 torusProj u).2 hζ hξ
  obtain ⟨ζ', hζ'⟩ := exists_primitive sphereProj w (sphere_exact north _)
  obtain ⟨ξ', hξ'⟩ := exists_primitive sphereProj w (sphere_exact (-north) _)
  obtain ⟨θ, hθ, hθd, hθθ⟩ := exists_relative_square_mem (S := {x : plumbing | height x.1 = 0})
    (isOpen_compl_singleton.preimage sphereProj.continuous)
    (isOpen_compl_singleton.preimage sphereProj.continuous)
    (eq_univ_iff_forall.2 fun x => by
      by_cases h : sphereProj x = north
      · exact Or.inr fun h' => (ne_neg_of_mem_unit_sphere ℝ north) (h.symm.trans h')
      · exact Or.inl h)
    (fun x hx h => by
      have hle : sphereHeight x.1.2 ≤ 0 := by
        rcases height_eq_zero_iff.1 hx with ⟨-, h⟩ | ⟨h, -⟩
        exacts [h, h.le]
      rw [show x.1.2 = north from h, sphereHeight_north] at hle
      linarith)
    (singularCocycleMap (ZMod 2) (ZMod 2) 2 sphereProj w).2 hζ' hξ'
  have hdiff : φ - (η + θ) ∈
      relativeCoboundaries (ZMod 2) plumbing (ZMod 2) (∅ : Set plumbing) 2 := by
    have hc := exists_pullback_eq (Submodule.Quotient.mk ⟨φ, hφ.2⟩)
    rw [show modTwoPull torusSlice _ =
        Submodule.Quotient.mk u from singularCohomologyB.map_mk _ _ _ _ _,
      show modTwoPull sphereSlice _ =
          Submodule.Quotient.mk w from singularCohomologyB.map_mk _ _ _ _ _,
      singularCohomologyB.map_mk, singularCohomologyB.map_mk] at hc
    replace hc := hc.trans (Submodule.Quotient.mk_add _).symm
    obtain ⟨γ, hγ⟩ := singularCohomologyB.mk_eq_zero_iff.1
      ((Submodule.Quotient.mk_sub _).trans (sub_eq_zero.2 hc))
    have h0 : φ - ((singularCocycleMap (ZMod 2) (ZMod 2) 2 torusProj u).1 +
        (singularCocycleMap (ZMod 2) (ZMod 2) 2 sphereProj w).1) ∈
        relativeCoboundaries (ZMod 2) plumbing (ZMod 2) (∅ : Set plumbing) 2 :=
      mem_relativeCoboundaries_succ_iff.2 ⟨γ, mem_relativeCochains_empty _, hγ⟩
    convert Submodule.add_mem _ h0 (Submodule.add_mem _ hηd hθd) using 1
    abel
  have h1 := square_sub_square_mem hφ (Submodule.add_mem _ hη hθ) hdiff
  have h2 := cochainCup_sub_mem_relativeCoboundaries m hη hθ
  have hflip : m.flip = m := by
    ext
    rfl
  rw [hflip, show ((-1 : ℤ) ^ (2 * 2)) = 1 from rfl, one_smul] at h2
  rw [cochainCup_eq_cochainCupAux] at h1 h2 hηη hθθ ⊢
  convert Submodule.add_mem _ h1 (Submodule.add_mem _ hηη (Submodule.add_mem _ hθθ h2)) using 1
  simp only [map_add, LinearMap.add_apply]
  funext s
  simp only [Pi.add_apply, Pi.sub_apply]
  have h : ∀ f a b c d : ZMod 2, f = f - (a + c + (d + b)) + (a + (b + (d - c))) := by decide
  exact h _ _ _ _ _

/-- **The plumbing is a spin 4-manifold.** -/
theorem isSpinFourManifold : IsSpinFourManifold plumbing :=
  ⟨isTopologicalManifold, inferInstance, nonempty_orientation, fun _ hφ => cup_self_mem hφ⟩

end TopManifold.Plumbing
