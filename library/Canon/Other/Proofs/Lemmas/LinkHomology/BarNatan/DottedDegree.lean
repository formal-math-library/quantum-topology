import Canon.Other.Proofs.LinkHomology.BarNatan.Grading
import Mathlib.Algebra.DirectSum.Module

/-!
# The degree grades dotted cobordisms modulo their relations

Each of the relations of dotted cobordisms is homogeneous and degrees add under gluing, so the
quotient splits as the direct sum of its homogeneous parts.
-/

namespace Canon.BarNatan

open CategoryTheory Cobordism

variable {k : Type*} [CommRing k] {n : ℕ} {S T : Smoothing n}

/-- The degree adds up for disjoint unions. -/
theorem Cobordism.degree_sideBySide {C : Type} [Fintype C] [DecidableEq C] (g : Cobordism S T)
    (P : Cobordism (Smoothing.ofCircles C) Smoothing.empty) :
    (sideBySide g P).degree = g.degree + P.degree := by
  simp only [Cobordism.degree, sideBySide, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, ComponentData.map_degree, ComponentData.map_dots, Nat.cast_add]
  ring

/-- A product cobordism has degree zero. -/
theorem Cobordism.degree_id (S : Smoothing n) : (Cobordism.id S).degree = 0 := by
  have h := (Cobordism.id S).degree_comp (Cobordism.id S)
  rw [Cobordism.id_comp] at h
  omega

/-- A picture glued into a cobordism adds its degree. -/
theorem Cobordism.degree_fill {C : Type} [Fintype C] [DecidableEq C]
    (X : Cobordism S (T.addCircles C)) (P : Cobordism (Smoothing.ofCircles C) Smoothing.empty) :
    (X.comp (sideBySide (Cobordism.id T) P)).degree = X.degree + P.degree := by
  rw [Cobordism.degree_comp, Cobordism.degree_sideBySide, Cobordism.degree_id, zero_add]

/-- The degrees of the pictures in the relations of dotted cobordisms. -/
theorem degree_dottedPictures :
    (closedSurface 0 0).degree = 2 ∧ (closedSurface 0 1).degree = 0 ∧
      (Cobordism.id Smoothing.empty).degree = 0 ∧ (caps fun _ : Fin 1 => 2).degree = -3 ∧
      (tube (0 : Fin 2) 1 Fin.zero_ne_one).degree = 0 ∧ (caps ![1, 0]).degree = 0 ∧
      (caps ![0, 1]).degree = 0 := by
  decide +kernel

/-- The relations of dotted cobordisms are homogeneous. -/
theorem dottedRelations_degree {r : LocalPicture k} (hr : r ∈ dottedRelations k) :
    ∃ e : ℤ, ∀ P ∈ r.2.support, P.degree = e := by
  classical
  simp only [dottedRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := degree_dottedPictures
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨2, fun P hP => by
      rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hP) with rfl
      assumption⟩
  · refine ⟨0, fun P hP => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_sub hP) with h | h <;>
      rcases Finset.mem_singleton.1 (Finsupp.support_single_subset h) with rfl <;>
        assumption
  · exact ⟨-3, fun P hP => by
      rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hP) with rfl
      assumption⟩
  · refine ⟨0, fun P hP => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_sub hP) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_sub h) with h | h <;>
        rcases Finset.mem_singleton.1 (Finsupp.support_single_subset h) with rfl <;>
          assumption
    · rcases Finset.mem_singleton.1 (Finsupp.support_single_subset h) with rfl
      assumption

/-- Keep the cobordisms of degree `d`. -/
noncomputable def degreeFilter (d : ℤ) (S T : Smoothing n) :
    (Cobordism S T →₀ k) →ₗ[k] (Cobordism S T →₀ k) :=
  Finsupp.lsum k fun f => if f.degree = d then Finsupp.lsingle f else 0

/-- Keeping one degree respects the relations. -/
theorem degreeFilter_mem (d : ℤ) {x : Cobordism S T →₀ k}
    (hx : x ∈ localSubmodule (dottedRelations k) S T) :
    degreeFilter d S T x ∈ localSubmodule (dottedRelations k) S T := by
  refine (Submodule.span_le.2 ?_ : localSubmodule (dottedRelations k) S T ≤
    (localSubmodule (dottedRelations k) S T).comap (degreeFilter d S T)) hx
  rintro _ ⟨r, hr, X, rfl⟩
  obtain ⟨e, he⟩ := dottedRelations_degree hr
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have h : degreeFilter d S T (glueLocal X r.2) =
      if X.degree + e = d then glueLocal X r.2 else 0 := by
    rw [degreeFilter, glueLocal, Finsupp.lsum_apply,
      Finsupp.sum_mapDomain_index (fun _ => map_zero _) fun _ _ _ => map_add _ _ _]
    have hdeg : ∀ P ∈ r.2.support,
        (X.comp (sideBySide (Cobordism.id T) P)).degree = X.degree + e := fun P hP => by
      rw [Cobordism.degree_fill, he P hP]
    by_cases hd : X.degree + e = d
    · rw [if_pos hd]
      exact Finset.sum_congr rfl fun P hP => by
        dsimp only; rw [if_pos ((hdeg P hP).trans hd), Finsupp.lsingle_apply]
    · rw [if_neg hd]
      exact Finset.sum_eq_zero fun P hP => by
        dsimp only; rw [if_neg fun h => hd ((hdeg P hP).symm.trans h), LinearMap.zero_apply]
  rw [h]
  split_ifs
  exacts [glueLocal_mem hr X, zero_mem _]

/-- The part of degree `d` of a class of dotted cobordisms. -/
noncomputable def degreePart (d : ℤ) (S T : Smoothing n) :
    LocalHom (dottedRelations k) S T →ₗ[k] LocalHom (dottedRelations k) S T :=
  Submodule.mapQ _ _ (degreeFilter d S T) fun _ => degreeFilter_mem d

/-- The part of degree `d` of a cobordism is itself or zero. -/
theorem degreePart_localClass (d : ℤ) (f : Cobordism S T) :
    degreePart d S T (localClass (dottedRelations k) f) =
      if f.degree = d then localClass (dottedRelations k) f else 0 := by
  simp only [degreePart, localClass]
  erw [Submodule.mapQ_apply]
  simp only [degreeFilter, Finsupp.lsum_single]
  split_ifs
  · rfl
  · rw [LinearMap.zero_apply]; exact Submodule.Quotient.mk_zero _

namespace DottedCob

variable {X Y : DottedCob k n}

/-- Morphisms of another degree have no part of degree `d`. -/
theorem degreePart_of_mem {d e : ℤ} {x : X ⟶ Y} (hx : x ∈ homogeneous k e X Y) :
    degreePart d X.smoothing Y.smoothing x = if e = d then x else 0 := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨f, rfl, rfl⟩
    exact degreePart_localClass d f
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
    split_ifs <;> simp
  · intro c a _ ha
    rw [map_smul, ha]
    split_ifs <;> simp

/-- Every morphism is a sum of homogeneous ones in one way only: `Cob³•/l` is graded. -/
theorem isInternal_homogeneous [DecidableEq ℤ] (X Y : DottedCob k n) :
    DirectSum.IsInternal fun d : ℤ => homogeneous k d X Y := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_
    have h : ⨆ (e : ℤ) (_ : e ≠ d), homogeneous k e X Y ≤ LinearMap.ker
        (degreePart d X.smoothing Y.smoothing) :=
      iSup₂_le fun e he y hy => LinearMap.mem_ker.2 (by rw [degreePart_of_mem hy, if_neg he])
    have h' := LinearMap.mem_ker.1 (h hx')
    rwa [degreePart_of_mem hx, if_pos rfl] at h'
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction v using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb =>
      rw [Submodule.Quotient.mk_add]
      exact add_mem ha hb
    | single f c =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ c
        (Submodule.mem_iSup_of_mem f.degree (ofCobordism_mem_homogeneous f))

end DottedCob

end Canon.BarNatan
