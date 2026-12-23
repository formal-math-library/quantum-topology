/-
Classes of degree two extend over finitely many interior points.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.SingularCohomology.MayerVietoris
import Canon.Lemmas.SingularCohomology.SphereClass
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Extension over points

The restriction `H²(X) → H²(X ∖ P)` to the complement of finitely many interior points of a
four-manifold is onto, as the punctured ball is homotopy equivalent to the three-sphere.

## Main result

* `FloerAnalysis.surjective_restrict_compl_finset`.
-/

open scoped Manifold ContDiff
open Set Metric TopologicalSpace AlgebraicTopology Module

noncomputable section

namespace FloerAnalysis

variable {R : Type} [CommRing R]

/-- Punctured four-space has no second cohomology. -/
theorem subsingleton_cohomology_two_puncturedSpace :
    Subsingleton (singularCohomologyB R ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) R 2) := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere R 3
  have := hx.subsingleton (j := 2) two_ne_zero (by norm_num)
  have : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi 0).contractibleSpace ⟨1, (one_pos : (0 : ℝ) < 1)⟩
  obtain ⟨k⟩ := ContractibleSpace.hequiv_unit (X := Ioi (0 : ℝ))
  let h : ContinuousMap.HomotopyEquiv ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 4))).toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl _).prodCongr k)).trans
      (Homeomorph.prodPUnit _).toHomotopyEquiv
  exact (singularCohomologyB.equivOfHomotopyEquiv R R 2 h).symm.toEquiv.subsingleton

variable {X : Type} [TopologicalSpace X]

/-- A class of an open set extends over a ball which it meets in the ball less its centre. -/
theorem exists_map_union_eq {W B : Set X} (hW : IsOpen W) (hB : IsOpen B)
    (e : B ≃ₜ EuclideanSpace ℝ (Fin 4)) (he : ∀ x : B, (x : X) ∈ W ↔ e x ≠ 0)
    (α : singularCohomologyB R W R 2) :
    ∃ γ : singularCohomologyB R ↥(W ∪ B) R 2,
      singularCohomologyB.map R R 2 (inclusionMap subset_union_left) γ = α := by
  let U : Set ↥(W ∪ B) := Subtype.val ⁻¹' W
  let V : Set ↥(W ∪ B) := Subtype.val ⁻¹' B
  let ε : ↥(U ∩ V) ≃ₜ ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
    { toFun := fun p => ⟨e ⟨p.1.1, p.2.2⟩, (he _).1 p.2.1⟩
      invFun := fun q => ⟨⟨e.symm q.1, Or.inr (e.symm q.1).2⟩,
        (he _).2 (by rw [e.apply_symm_apply]; exact q.2), (e.symm q.1).2⟩
      left_inv := fun p => by
        refine Subtype.ext (Subtype.ext ?_)
        simp
      right_inv := fun q => by
        refine Subtype.ext ?_
        simp
      continuous_toFun := (e.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp
        (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }
  have := subsingleton_cohomology_two_puncturedSpace (R := R)
  have : Subsingleton (singularCohomologyB R ↥(U ∩ V) R 2) :=
    (singularCohomologyB.equivOfHomotopyEquiv R R 2 ε.toHomotopyEquiv).symm.toEquiv.subsingleton
  let f : C(U, W) := ⟨fun p => ⟨p.1.1, p.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(W, U) := ⟨fun p => ⟨⟨p.1, Or.inl p.2⟩, p.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  obtain ⟨γ, hγ, -⟩ := singularCohomologyB.exists_map_eq_of_openCover
    (hW.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    (eq_univ_of_forall fun p => p.2) (singularCohomologyB.map R R 2 f α) 0 (Subsingleton.elim _ _)
  refine ⟨γ, ?_⟩
  have h := congrArg (singularCohomologyB.map R R 2 g) hγ
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp] at h
  refine Eq.trans h ?_
  rw [show f.comp g = ContinuousMap.id _ from rfl, singularCohomologyB.map_id]
  rfl

variable [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]

omit [T2Space X] in
/-- An interior point has a coordinate ball avoiding a given closed set not containing it. -/
theorem exists_centred_ball {p : X} (hp : (𝓡∂ 4).IsInteriorPoint p) {F : Set X} (hF : IsClosed F)
    (hpF : p ∉ F) :
    ∃ (B : Set X) (e : B ≃ₜ EuclideanSpace ℝ (Fin 4)), IsOpen B ∧ Disjoint B F ∧
      ∃ hpB : p ∈ B, e ⟨p, hpB⟩ = 0 := by
  obtain ⟨U, hU, hpU, ⟨e⟩⟩ := Manifold.exists_homeomorph_euclideanSpace_of_isInteriorPoint
    (n := 4) finrank_euclideanSpace_fin hp
  set q := e ⟨p, hpU⟩ with hq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (hF.isOpen_compl.preimage (continuous_subtype_val.comp e.symm.continuous)) q
      (by show (e.symm q : X) ∉ F; rw [hq, e.symm_apply_apply]; exact hpF)
  let u := OpenPartialHomeomorph.univBall q r
  have hus : ∀ v, v ∈ u.source := fun v => by
    rw [OpenPartialHomeomorph.univBall_source]; trivial
  have hut : ∀ v, u v ∈ ball q r := fun v => by
    rw [← OpenPartialHomeomorph.univBall_target q hr]
    exact u.map_source (hus v)
  have hub : ∀ w ∈ ball q r, w ∈ u.target := fun w hw => by
    rwa [OpenPartialHomeomorph.univBall_target q hr]
  let B : Set X := Subtype.val '' (e ⁻¹' ball q r)
  have hmem : ∀ x : B, (x : X) ∈ U := fun x => by
    obtain ⟨y, -, hy⟩ := x.2
    exact hy ▸ y.2
  have hmem' : ∀ x : B, e ⟨x, hmem x⟩ ∈ ball q r := fun x => by
    obtain ⟨⟨y, hy⟩, hyb, hxy⟩ := x.2
    obtain rfl : y = x.1 := hxy
    exact hyb
  let ε : B ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun x => u.symm (e ⟨x, hmem x⟩)
      invFun := fun v => ⟨e.symm (u v), e.symm (u v), by
        show e (e.symm (u v)) ∈ ball q r
        rw [e.apply_symm_apply]
        exact hut v, rfl⟩
      left_inv := fun x => Subtype.ext (by
        show (e.symm (u (u.symm (e ⟨x, hmem x⟩))) : X) = x
        rw [u.right_inv (hub _ (hmem' x)), e.symm_apply_apply])
      right_inv := fun v => by
        show u.symm (e ⟨e.symm (u v), _⟩) = v
        rw [Subtype.coe_eta, e.apply_symm_apply, u.left_inv (hus v)]
      continuous_toFun := u.continuousOn_symm.comp_continuous
        (e.continuous.comp (continuous_subtype_val.subtype_mk hmem)) fun x => hub _ (hmem' x)
      continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
        (u.continuousOn.comp_continuous continuous_id hus))).subtype_mk _ }
  have hpB : p ∈ B := ⟨⟨p, hpU⟩, mem_ball_self hr, rfl⟩
  refine ⟨B, ε, hU.isOpenMap_subtype_val _ (isOpen_ball.preimage e.continuous), ?_, hpB, ?_⟩
  · rw [disjoint_left]
    rintro x ⟨y, hy, rfl⟩ hxF
    have h := hball hy
    change (e.symm (e y) : X) ∉ F at h
    rw [e.symm_apply_apply] at h
    exact h hxF
  · show u.symm q = 0
    have h := u.left_inv (hus 0)
    rwa [OpenPartialHomeomorph.univBall_apply_zero] at h

/-- **Classes of degree two extend over finitely many interior points.** -/
theorem surjective_restrict_compl_finset (P : Finset X)
    (hP : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p) :
    Function.Surjective (singularCohomologyB.map R R 2 (subsetInclusion (P : Set X)ᶜ)) := by
  classical
  intro α
  suffices h : ∀ s : Finset X, s ⊆ P →
      ∃ γ : singularCohomologyB R ↥((P \ s : Finset X) : Set X)ᶜ R 2,
        singularCohomologyB.map R R 2 (inclusionMap (compl_subset_compl.2
          (Finset.coe_subset.2 Finset.sdiff_subset))) γ = α by
    obtain ⟨γ, hγ⟩ := h P (Finset.Subset.refl P)
    let f : C(X, ↥((P \ P : Finset X) : Set X)ᶜ) :=
      ⟨fun x => ⟨x, by simp⟩, continuous_id.subtype_mk fun x => by simp⟩
    refine ⟨singularCohomologyB.map R R 2 f γ, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← hγ]
    rfl
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    let f : C(↥((P \ ∅ : Finset X) : Set X)ᶜ, ↥(P : Set X)ᶜ) :=
      ⟨fun x => ⟨x, by have h := x.2; simpa using h⟩,
        continuous_subtype_val.subtype_mk fun x => by have h := x.2; simpa using h⟩
    refine ⟨singularCohomologyB.map R R 2 f α, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    exact LinearMap.congr_fun (singularCohomologyB.map_id R R 2) α
  | insert p s hps ih =>
    intro hs
    obtain ⟨hpP, hsP⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨γ, hγ⟩ := ih hsP
    obtain ⟨B, e, hB, hdis, hpB, he⟩ := exists_centred_ball (hP p hpP)
      (F := ((P.erase p : Finset X) : Set X)) (Finset.finite_toSet _).isClosed (by simp)
    have hiff : ∀ x : B, (x : X) ∈ ((P \ s : Finset X) : Set X)ᶜ ↔ e x ≠ 0 := fun x => by
      rw [← he, e.injective.ne_iff]
      constructor
      · rintro h rfl
        exact h (by simp [hpP, hps])
      · intro h hx
        refine disjoint_left.1 hdis x.2 ?_
        have hx' : (x : X) ∈ P \ s := hx
        simp only [Finset.mem_sdiff] at hx'
        simp only [Finset.coe_erase, mem_sdiff, Finset.mem_coe, mem_singleton_iff]
        exact ⟨hx'.1, fun hxp => h (Subtype.ext hxp)⟩
    obtain ⟨δ, hδ⟩ := exists_map_union_eq (Finset.finite_toSet _).isClosed.isOpen_compl hB e hiff γ
    have hset : ((P \ insert p s : Finset X) : Set X)ᶜ ⊆ ((P \ s : Finset X) : Set X)ᶜ ∪ B :=
      fun x hx => by
        by_cases hxp : x = p
        · exact Or.inr (hxp ▸ hpB)
        · refine Or.inl fun h => hx ?_
          simp only [Finset.coe_sdiff, mem_sdiff, Finset.mem_coe, Finset.mem_insert] at h ⊢
          exact ⟨h.1, by simp [hxp, h.2]⟩
    refine ⟨singularCohomologyB.map R R 2 (inclusionMap hset) δ, ?_⟩
    rw [← hγ, ← hδ, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    rfl

end FloerAnalysis

end
