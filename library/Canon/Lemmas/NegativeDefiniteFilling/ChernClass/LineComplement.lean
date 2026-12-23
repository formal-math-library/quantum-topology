/-
The first cohomology of the complement of a closed subset of a line in four-space.
-/
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.SingularCohomology.MayerVietoris
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.VanishUnion
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The complement of a closed subset of a line

The first cohomology of `ℝ × ℝ³` minus a closed subset `A` of the line `ℝ × 0` vanishes: it is
covered by the complement of the line, which is simply connected, and by the part over
`ℝ ∖ A`, whose loops contract; and the pieces of their intersection are those of the second.

## Main result

* `FloerAnalysis.subsingleton_cohomology_one_compl_axis`.
-/

open Set TopologicalSpace AlgebraicTopology Module
open scoped unitInterval

noncomputable section

namespace FloerAnalysis

variable {R : Type} [CommRing R]

/-- The complement of the line is simply connected. -/
theorem simplyConnectedSpace_compl_axis :
    SimplyConnectedSpace {p : ℝ × EuclideanSpace ℝ (Fin 3) // p.2 ≠ 0} := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace ⟨1, (one_pos : (0 : ℝ) < 1)⟩
  have : SimplyConnectedSpace
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0 : ℝ)) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace (ℝ × ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    SimplyConnectedSpace.prod
  let e : {p : ℝ × EuclideanSpace ℝ (Fin 3) // p.2 ≠ 0} ≃ₜ
      ℝ × ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.toHomotopyEquiv.simplyConnectedSpace

variable (A : Set (ℝ × EuclideanSpace ℝ (Fin 3)))

/-- The part of the complement off the line. -/
def offAxis : Set ↥Aᶜ := {p | p.1.2 ≠ 0}

/-- The part of the complement over the points of the line outside the set. -/
def overFree : Set ↥Aᶜ :=
  {p | ((p.1.1, (0 : EuclideanSpace ℝ (Fin 3))) : ℝ × EuclideanSpace ℝ (Fin 3)) ∉ A}

/-- The classes of degree one vanish off the line. -/
theorem subsingleton_cohomology_one_offAxis (hA0 : A ⊆ {p | p.2 = 0}) :
    Subsingleton (singularCohomologyB R (offAxis A) R 1) := by
  let e : offAxis A ≃ₜ {p : ℝ × EuclideanSpace ℝ (Fin 3) // p.2 ≠ 0} :=
    { toFun := fun p => ⟨p.1.1, p.2⟩
      invFun := fun p => ⟨⟨p.1, fun h => p.2 (hA0 h)⟩, p.2⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have := simplyConnectedSpace_compl_axis
  have : SimplyConnectedSpace (offAxis A) := e.toHomotopyEquiv.simplyConnectedSpace
  exact subsingleton_singularCohomology_one R _ R

/-- The classes of degree one vanish over the free points of the line. -/
theorem subsingleton_cohomology_one_overFree (hA0 : A ⊆ {p | p.2 = 0}) :
    Subsingleton (singularCohomologyB R (overFree A) R 1) := by
  refine subsingleton_of_forall_eq 0 fun c =>
    singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero R _ R c fun x γ => ?_
  have hseg : ∀ s t : I, ∃ r : I,
      (γ r).1.1.1 = (1 - (s : ℝ)) * (γ t).1.1.1 + s * x.1.1.1 := fun s t => by
    have hc : Continuous fun t : I => (γ t).1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous))
    have hord := (isPreconnected_range hc).ordConnected
    have hx : x.1.1.1 ∈ range fun t : I => (γ t).1.1.1 :=
      ⟨0, show (γ 0).1.1.1 = _ by rw [γ.source]⟩
    exact (convex_iff_ordConnected.2 hord) ⟨t, rfl⟩ hx (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  have hfree : ∀ s t : I, ((((1 - (s : ℝ)) * (γ t).1.1.1 + s * x.1.1.1 : ℝ),
      (0 : EuclideanSpace ℝ (Fin 3))) : ℝ × EuclideanSpace ℝ (Fin 3)) ∉ A := fun s t h => by
    obtain ⟨r, hr⟩ := hseg s t
    exact (γ r).2 (by rwa [hr])
  have hJ : ∀ (s t : I), ((((1 - (s : ℝ)) * (γ t).1.1.1 + s * x.1.1.1 : ℝ),
      (1 - (s : ℝ)) • (γ t).1.1.2 + (s : ℝ) • x.1.1.2) :
      ℝ × EuclideanSpace ℝ (Fin 3)) ∉ A := fun s t h => by
    have h2 : (1 - (s : ℝ)) • (γ t).1.1.2 + (s : ℝ) • x.1.1.2 = 0 := hA0 h
    rw [h2] at h
    exact hfree s t h
  let F : (γ : C(I, ↥(overFree A))).Homotopy (ContinuousMap.const I x) :=
    { toFun := fun p => ⟨⟨((1 - (p.1 : ℝ)) * (γ p.2).1.1.1 + (p.1 : ℝ) * x.1.1.1,
          (1 - (p.1 : ℝ)) • (γ p.2).1.1.2 + (p.1 : ℝ) • x.1.1.2), hJ p.1 p.2⟩, hfree p.1 p.2⟩
      continuous_toFun := by
        refine (Continuous.subtype_mk ?_ _).subtype_mk _
        have hg : Continuous fun p : I × I => (γ p.2).1.1 :=
          continuous_subtype_val.comp (continuous_subtype_val.comp
            (γ.continuous.comp continuous_snd))
        fun_prop
      map_zero_left := fun t => by
        refine Subtype.ext (Subtype.ext ?_)
        simp
      map_one_left := fun t => by
        refine Subtype.ext (Subtype.ext ?_)
        simp }
  let H : γ.Homotopy (Path.refl x) :=
    { F with
      prop' := fun s t ht => by
        have h : γ t = x := by
          rcases ht with rfl | rfl
          exacts [γ.source, γ.target]
        refine Subtype.ext (Subtype.ext ?_)
        show ((1 - (s : ℝ)) * (γ t).1.1.1 + (s : ℝ) * x.1.1.1,
          (1 - (s : ℝ)) • (γ t).1.1.2 + (s : ℝ) • x.1.1.2) = (γ t).1.1
        rw [h]
        exact Prod.ext (by ring) (by module) }
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have hφ : (φ : singularCochain _ R 1) ∈ SingularCochain.oneCocycles ↥(overFree A) R :=
    (SingularCochain.mem_oneCocyclesSubmodule R).1
      ((singularCocycles_one_eq R _ R).le φ.2)
  rw [singularCohomologyB.evalLoop_mk, SingularCochain.map_ofPath_eq_of_homotopic hφ ⟨H⟩,
    SingularCochain.map_ofPath_refl hφ]

/-- A point of `ℝ³` other than zero. -/
def sideVector : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- The side vector is not zero. -/
theorem sideVector_ne_zero : sideVector ≠ 0 := by
  simp [sideVector]

/-- **The complement of a closed subset of a line in `ℝ × ℝ³` has no first cohomology.** -/
theorem subsingleton_cohomology_one_compl_axis (hA : IsClosed A) (hA0 : A ⊆ {p | p.2 = 0}) :
    Subsingleton (singularCohomologyB R ↥Aᶜ R 1) := by
  have hU : IsOpen (offAxis A) := isOpen_compl_singleton.preimage
    (continuous_snd.comp continuous_subtype_val)
  have hV : IsOpen (overFree A) := hA.isOpen_compl.preimage
    ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
  have hUV : offAxis A ∪ overFree A = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h : p.1.2 = 0
    · right
      show ((p.1.1, (0 : EuclideanSpace ℝ (Fin 3))) : ℝ × EuclideanSpace ℝ (Fin 3)) ∉ A
      rw [← h]
      exact p.2
    · exact Or.inl h
  have := subsingleton_cohomology_one_offAxis (R := R) A hA0
  have := subsingleton_cohomology_one_overFree (R := R) A hA0
  refine subsingleton_of_forall_eq 0 fun γ => singularCohomologyB.eq_zero_of_openCover hU hV hUV
    (fun g => ?_) γ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  -- every class of the intersection is the restriction of its pull-back along a section
  let s : C(↥(overFree A), ↥(offAxis A ∩ overFree A)) :=
    ⟨fun p => ⟨⟨(p.1.1.1, sideVector), fun h => sideVector_ne_zero (hA0 h)⟩,
      sideVector_ne_zero, p.2⟩,
      ((((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).prodMk
        continuous_const).subtype_mk _).subtype_mk _⟩
  refine ⟨0, singularCohomologyB.map R R 0 s g, ?_⟩
  rw [map_zero, zero_add, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq g
  rw [singularCohomologyB.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun τ => ?_))
  obtain ⟨p, rfl⟩ : ∃ p, SingularSimplex.vertexAt p = τ :=
    ⟨_, SingularSimplex.vertexAt_toSSetObj₀Equiv τ⟩
  have hj : Joined (s.comp (inclusionMap inter_subset_right) p) p := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Fintype.card_fin]
      exact Nat.one_lt_cast.2 (by norm_num)
    obtain ⟨q, hq⟩ := (isPathConnected_compl_singleton_of_one_lt_rank hrank
      (0 : EuclideanSpace ℝ (Fin 3))).joinedIn sideVector sideVector_ne_zero p.1.1.2 p.2.1
    exact ⟨{ toFun := fun t => ⟨⟨(p.1.1.1, q t), fun h => hq t (hA0 h)⟩, hq t, p.2.2⟩
             continuous_toFun :=
              ((continuous_const.prodMk q.continuous).subtype_mk _).subtype_mk _
             source' := Subtype.ext (Subtype.ext (Prod.ext rfl q.source))
             target' := Subtype.ext (Subtype.ext (Prod.ext rfl q.target)) }⟩
  rw [coe_singularCocycleMap, singularCochainMap_apply]
  refine Eq.trans ?_ (mem_singularCocycles_zero_iff.1 φ.2 _ _ hj)
  refine congrArg _ ?_
  exact SingularSimplex.ext_toMap fun t => rfl

end FloerAnalysis

end
