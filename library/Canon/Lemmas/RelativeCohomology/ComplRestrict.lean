import Canon.Lemmas.Algebra.DirectLimitTop
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularCohomology.Relative
import Mathlib.Topology.Sets.Compacts

/-!
# Cohomology relative to the complements of compact sets

For subsets `K ⊆ L` of a space `X` the pair `(X, X − L)` is contained in the pair `(X, X − K)`,
and this inclusion induces a homomorphism `H^q(X, X − K; A) → H^q(X, X − L; A)`.  Over the
compact subsets of `X` these homomorphisms form a directed system.  This file treats the direct
limit of the system in two cases: in degree `0`, on a space that is path-connected and not
compact, all its terms vanish; in degree `1`, on the real line, the coboundary of a step
function gives a class that survives in the limit.

## Main definitions and statements

* `AlgebraicTopology.relativeCohomology.complRestrict`: the homomorphism
  `H^q(X, X − K; A) → H^q(X, X − L; A)` for `K ⊆ L`.
* `AlgebraicTopology.relativeCohomology.directedSystem_complRestrict`: these form a directed
  system over the compact subsets.
* `AlgebraicTopology.relativeCohomology.subsingleton_directLimit_complRestrict_zero`: the direct
  limit vanishes in degree `0` on a path-connected space that is not compact.
* `AlgebraicTopology.relativeCohomology.not_subsingleton_directLimit_complRestrict_one_real`:
  the direct limit does not vanish in degree `1` on the real line.
-/

universe u v w

open TopologicalSpace

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The relative cohomology of a pair is an abelian group.  The instance for quotients of
modules is not found for a family of pairs, such as the pairs `(X, X − K)` for the compact
subsets `K`; this one is. -/
noncomputable instance relativeCohomology.instAddCommGroup (S : Set X) (n : ℕ) :
    AddCommGroup (relativeCohomology R X A S n) :=
  Submodule.Quotient.addCommGroup _

/-- For `K ⊆ L` the relative cocycles of `(X, X − K)` are relative cocycles of `(X, X − L)`. -/
theorem relativeCocycles_compl_le {K L : Set X} (h : K ⊆ L) (q : ℕ) :
    relativeCocycles R X A Kᶜ q ≤ relativeCocycles R X A Lᶜ q :=
  inf_le_inf_right _ (relativeCochains_le_of_subset (Set.compl_subset_compl.2 h) q)

/-- For `K ⊆ L` the identity of `X` maps the complement of `L` into the complement of `K`. -/
theorem mapsTo_id_compl_of_subset {K L : Set X} (h : K ⊆ L) :
    Set.MapsTo (ContinuousMap.id X) Lᶜ Kᶜ :=
  fun _ hx hK => hx (h hK)

namespace relativeCohomology

/-- The homomorphism `H^q(X, X − K; A) → H^q(X, X − L; A)` for subsets `K ⊆ L` of `X`: the one
induced by the inclusion of the pair `(X, X − L)` into the pair `(X, X − K)`, that is, by the
identity of `X` as a map of pairs. -/
noncomputable def complRestrict (q : ℕ) {K L : Set X} (h : K ⊆ L) :
    relativeCohomology R X A Kᶜ q →ₗ[R] relativeCohomology R X A Lᶜ q :=
  relativeCohomology.map R A q (ContinuousMap.id X) (mapsTo_id_compl_of_subset h)

/-- The homomorphism `H^q(X, X − K; A) → H^q(X, X − L; A)` sends the class of a relative cocycle
to the class of the same cochain. -/
theorem complRestrict_mk (q : ℕ) {K L : Set X} (h : K ⊆ L)
    (φ : relativeCocycles R X A Kᶜ q) :
    complRestrict R A q h (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk
        ⟨(φ : singularCochain X A q), relativeCocycles_compl_le R A h q φ.2⟩ := by
  rw [complRestrict, relativeCohomology.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap R A q (ContinuousMap.id X) (φ : singularCochain X A q) = φ
  rw [singularCochainMap_id, LinearMap.id_apply]

/-- Over the compact subsets of `X`, ordered by inclusion, the modules `H^q(X, X − K; A)` and
the homomorphisms between them form a directed system. -/
instance directedSystem_complRestrict (q : ℕ) :
    DirectedSystem (fun K : Compacts X => relativeCohomology R X A (↑K)ᶜ q)
      fun _ _ h => ⇑(complRestrict R A q (SetLike.coe_subset_coe.2 h)) where
  map_self K c := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [complRestrict_mk]
  map_map K L M hKL hLM c := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [complRestrict_mk, complRestrict_mk, complRestrict_mk]

end relativeCohomology

/-! ### Degree zero -/

/-- The relative cohomology in degree `0` of a path-connected space modulo a non-empty subset
vanishes: a relative `0`-cocycle is constant, and zero at a point of the subset. -/
theorem relativeCohomology.subsingleton_zero_of_nonempty [PathConnectedSpace X] {S : Set X}
    (hS : S.Nonempty) : Subsingleton (relativeCohomology R X A S 0) := by
  obtain ⟨x₀, hx₀⟩ := hS
  refine relativeCohomology.subsingleton_of_forall fun χ hχ => ?_
  have h0 : χ = 0 := by
    funext σ
    obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
    rw [(mem_singularCocycles_zero_iff (R := R)).1 hχ.2 a x₀ (PathConnectedSpace.joined a x₀)]
    exact relativeCochains_zero_vertexAt hχ.1 hx₀
  rw [h0]
  exact Submodule.zero_mem _

/-- On a path-connected space that is not compact, the direct limit over the compact subsets
`K` of the groups `H^0(X, X − K; A)` vanishes. -/
theorem relativeCohomology.subsingleton_directLimit_complRestrict_zero [PathConnectedSpace X]
    [NoncompactSpace X] [DecidableEq (Compacts X)] :
    Subsingleton (Module.DirectLimit (fun K : Compacts X => relativeCohomology R X A (↑K)ᶜ 0)
      fun _ _ h => relativeCohomology.complRestrict R A 0 (SetLike.coe_subset_coe.2 h)) :=
  Module.DirectLimit.subsingleton_of_forall_subsingleton fun K =>
    relativeCohomology.subsingleton_zero_of_nonempty R A
      (Set.nonempty_compl.2 K.isCompact.ne_univ)

/-! ### Degree one on the real line -/

variable {A} in
/-- The coboundary of the cochain of a function `g : X → A` is a relative cocycle of every pair
`(X, S)` such that `g` takes the same value at two points of `S` joined by a path of `S`. -/
theorem singularCoboundary_functionCochain_mem_of_joined {S : Set X} (g : X → A)
    (hg : ∀ x y : S, Joined x y → g x = g y) :
    singularCoboundary R X A 0 (functionCochain A g) ∈ relativeCocycles R X A S 1 := by
  refine ⟨LinearMap.mem_ker.2 ?_, mem_singularCocycles_iff.2 (singularCoboundary_sq_apply R X A 0 _)⟩
  rw [singularCochainMap_singularCoboundary, singularCochainMap_functionCochain]
  funext τ
  obtain ⟨a, b, γ, -, h1, h0⟩ := SingularSimplex.exists_path_δ τ
  rw [singularCoboundary_zero_apply, h1, h0, functionCochain_vertexAt, functionCochain_vertexAt]
  exact sub_eq_zero.2 (hg a b ⟨γ⟩).symm

/-- A path of the real line that avoids `0` does not change the sign of its ends. -/
theorem pos_iff_pos_of_joined_compl_zero (x y : ↥({0}ᶜ : Set ℝ)) (h : Joined x y) :
    0 < (x : ℝ) ↔ 0 < (y : ℝ) := by
  obtain ⟨γ⟩ := h
  have hc : Continuous fun t => ((γ t : ↥({0}ᶜ : Set ℝ)) : ℝ) :=
    continuous_subtype_val.comp γ.continuous
  have hne : ∀ t, ((γ t : ↥({0}ᶜ : Set ℝ)) : ℝ) ≠ 0 := fun t => (γ t).2
  have h0 : ((γ 0 : ↥({0}ᶜ : Set ℝ)) : ℝ) = x := congrArg Subtype.val γ.source
  have h1 : ((γ 1 : ↥({0}ᶜ : Set ℝ)) : ℝ) = y := congrArg Subtype.val γ.target
  have hx : (x : ℝ) ≠ 0 := x.2
  have hy : (y : ℝ) ≠ 0 := y.2
  constructor
  · intro hpos
    by_contra hneg
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hc
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [h1]; exact not_lt.1 hneg, by rw [h0]; exact hpos.le⟩)
    exact hne t ht
  · intro hpos
    by_contra hneg
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [h0]; exact not_lt.1 hneg, by rw [h1]; exact hpos.le⟩)
    exact hne t ht

/-- On the real line, the direct limit over the compact subsets `K` of the groups
`H^1(ℝ, ℝ − K; A)` is not zero when the coefficients are not: the coboundary of the function
that is `a ≠ 0` on the positive numbers and `0` elsewhere is a relative cocycle of
`(ℝ, ℝ − {0})`, and it is not the coboundary of a cochain that vanishes outside a compact set,
as such a cochain vanishes at a negative and at a positive number. -/
theorem relativeCohomology.not_subsingleton_directLimit_complRestrict_one_real [Nontrivial A]
    [DecidableEq (Compacts ℝ)] :
    ¬ Subsingleton (Module.DirectLimit (fun K : Compacts ℝ => relativeCohomology R ℝ A (↑K)ᶜ 1)
      fun _ _ h => relativeCohomology.complRestrict R A 1 (SetLike.coe_subset_coe.2 h)) := by
  classical
  intro hsub
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  let g : ℝ → A := fun x => if 0 < x then a else 0
  have hg : ∀ x y : ↥(((({0} : Compacts ℝ) : Set ℝ))ᶜ), Joined x y → g x = g y := by
    intro x y hxy
    have hiff : 0 < (x : ℝ) ↔ 0 < (y : ℝ) := by
      have hset : ((({0} : Compacts ℝ) : Set ℝ))ᶜ = ({0}ᶜ : Set ℝ) := by
        rw [Compacts.coe_singleton]
      revert x y
      rw [hset]
      exact fun x y hxy => pos_iff_pos_of_joined_compl_zero x y hxy
    show (if 0 < (x : ℝ) then a else 0) = if 0 < (y : ℝ) then a else 0
    rw [if_congr hiff rfl rfl]
  let φ : relativeCocycles R ℝ A ((({0} : Compacts ℝ) : Set ℝ))ᶜ 1 :=
    ⟨_, singularCoboundary_functionCochain_mem_of_joined R g hg⟩
  have hzero := hsub.elim
    (Module.DirectLimit.of R (Compacts ℝ) (fun K : Compacts ℝ => relativeCohomology R ℝ A (↑K)ᶜ 1)
      (fun _ _ h => relativeCohomology.complRestrict R A 1 (SetLike.coe_subset_coe.2 h)) {0}
      (Submodule.Quotient.mk φ)) 0
  obtain ⟨L, hL, h0⟩ := Module.DirectLimit.of.zero_exact hzero
  rw [relativeCohomology.complRestrict_mk, relativeCohomology.mk_eq_zero_iff,
    mem_relativeCoboundaries_succ_iff] at h0
  obtain ⟨η, hη, hδ⟩ := h0
  obtain ⟨r, hr⟩ := L.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hmem : ∀ z : ℝ, |r| + 1 ≤ |z| → z ∈ ((L : Set ℝ))ᶜ := by
    intro z hz hzL
    have h1 := hr hzL
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
    have := le_abs_self r
    linarith
  have hpos : 0 < |r| + 1 := by positivity
  refine not_exists_restrict_eq_zero_and_singularCoboundary_eq R
    (hmem (-(|r| + 1)) (by rw [abs_neg, abs_of_pos hpos]))
    (hmem (|r| + 1) (by rw [abs_of_pos hpos])) (PathConnectedSpace.joined _ _)
    (functionCochain A g) ?_ ⟨η, LinearMap.mem_ker.1 hη, hδ⟩
  rw [functionCochain_vertexAt, functionCochain_vertexAt]
  show (if 0 < -(|r| + 1) then a else 0) ≠ if 0 < |r| + 1 then a else 0
  rw [if_neg (by linarith), if_pos hpos]
  exact fun h => ha h.symm

end AlgebraicTopology
