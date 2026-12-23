import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Tactic.Ring

/-!
# The retraction of a topological simplex onto a horn

For a vertex `i` the topological simplex is covered by the closed sets on which a given coordinate
`j ≠ i` is smallest among those other than `i`. On such a set the retraction onto the horn moves a
point towards the face `j` along the direction of the vertex `i`. So a relation between simplices
at points which the faces respect holds at the common points of the faces of a horn.
-/

open CategoryTheory Simplicial
open scoped BigOperators

namespace Canon.TopologicalSimplex

variable {l : ℕ}

/-- A face map of topological simplices inserts the coordinate zero. -/
theorem map_δ_apply (j : Fin (l + 2)) (u : TopologicalSimplex l) :
    (map (SimplexCategory.δ j) u).1 = Fin.insertNth j (0 : ℝ) u.1 := by
  funext m
  show FunOnFinite.linearMap ℝ ℝ j.succAbove u.1 m = _
  rw [FunOnFinite.linearMap_apply_apply]
  rcases Fin.eq_self_or_eq_succAbove j m with rfl | ⟨k, rfl⟩
  · simp [Fin.succAbove_ne]
  · simp [Finset.filter_eq']

theorem map_δ_self (j : Fin (l + 2)) (u : TopologicalSimplex l) :
    (map (SimplexCategory.δ j) u).1 j = 0 := by
  rw [map_δ_apply, Fin.insertNth_apply_same]

theorem map_δ_injective (j : Fin (l + 2)) :
    Function.Injective (map (SimplexCategory.δ j)) := fun u v h ↦ by
  have h' := congrArg (fun w : TopologicalSimplex (l + 1) ↦
    fun k ↦ w.1 (j.succAbove k)) h
  simp only [map_δ_apply, Fin.insertNth_apply_succAbove] at h'
  exact Subtype.ext h'

/-- A point with vanishing `j`-th coordinate lies on the face opposite to `j`. -/
theorem exists_map_δ_eq (j : Fin (l + 2)) (x : TopologicalSimplex (l + 1))
    (hx : x.1 j = 0) :
    ∃ u : TopologicalSimplex l, map (SimplexCategory.δ j) u = x := by
  refine ⟨⟨fun k ↦ x.1 (j.succAbove k), fun k ↦ x.2.1 _, ?_⟩, ?_⟩
  · have h := x.2.2
    rw [Fin.sum_univ_succAbove _ j, hx, zero_add] at h
    exact h
  · refine Subtype.ext ((map_δ_apply j _).trans ?_)
    conv_rhs => rw [← Fin.insertNth_self_removeNth j x.1, hx]
    rfl

/-- The simplex has a finite closed cover indexed by the faces of a horn, with continuous maps of
its members to these faces which fix the faces and agree on overlaps. -/
theorem exists_hornRetraction (i : Fin (l + 2)) :
    ∃ (C : {j // j ≠ i} → Set (TopologicalSimplex (l + 1)))
      (r : ∀ j, C(C j, TopologicalSimplex l)),
      (∀ j, IsClosed (C j)) ∧ (∀ x, ∃ j, x ∈ C j) ∧
      (∀ j u, ∃ h : map (SimplexCategory.δ j.1) u ∈ C j, r j ⟨_, h⟩ = u) ∧
      ∀ j k x (hj : x ∈ C j) (hk : x ∈ C k),
        map (SimplexCategory.δ j.1) (r j ⟨x, hj⟩) =
          map (SimplexCategory.δ k.1) (r k ⟨x, hk⟩) := by
  classical
  let C : {j // j ≠ i} → Set (TopologicalSimplex (l + 1)) := fun j ↦
    {x | ∀ k, k ≠ i → x.1 j.1 ≤ x.1 k}
  let v : {j // j ≠ i} → TopologicalSimplex (l + 1) → Fin (l + 2) → ℝ := fun j x m ↦
    x.1 m - x.1 j.1 +
      if m = i then ((l : ℝ) + 2) * x.1 j.1 else 0
  have hv0 : ∀ j x, v j x j.1 = 0 := fun j x ↦ by simp [v, j.2]
  have hsum : ∀ j x, ∑ m, v j x m = 1 := fun j x ↦ by
    simp only [v, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rw [show ∑ m, x.1 m = 1 from x.2.2]
    push_cast
    ring
  have hnn : ∀ j x, x ∈ C j → ∀ m, 0 ≤ v j x m := fun j x hx m ↦ by
    by_cases hm : m = i
    · subst hm
      have h₁ : (0 : ℝ) ≤ x.1 m := x.2.1 _
      have h₂ : (0 : ℝ) ≤ x.1 j.1 := x.2.1 _
      have h₃ : (0 : ℝ) ≤ ((l : ℝ) + 1) * x.1 j.1 := by positivity
      simp only [v, if_true]
      linarith
    · simpa [v, hm] using hx m hm
  let r : ∀ j, C(C j, TopologicalSimplex l) := fun j ↦
    { toFun := fun x ↦ ⟨fun k ↦ v j x.1 (j.1.succAbove k), fun k ↦ hnn j x.1 x.2 _, by
        have h := hsum j x.1
        rwa [Fin.sum_univ_succAbove _ j.1, hv0, zero_add] at h⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
        have hc : ∀ m, Continuous fun x : C j ↦ x.1.1 m := fun m ↦
          (continuous_apply m).comp (continuous_subtype_val.comp continuous_subtype_val)
        simp only [v]
        split_ifs
        · exact ((hc _).sub (hc _)).add (continuous_const.mul (hc _))
        · exact ((hc _).sub (hc _)).add continuous_const }
  have hr : ∀ j x (hx : x ∈ C j),
      (map (SimplexCategory.δ j.1) (r j ⟨x, hx⟩)).1 = v j x := fun j x hx ↦ by
    refine (map_δ_apply j.1 _).trans ?_
    conv_rhs => rw [← Fin.insertNth_self_removeNth j.1 (v j x), hv0]
    rfl
  refine ⟨C, r, fun j ↦ ?_, fun x ↦ ?_, fun j u ↦ ?_, fun j k x hj hk ↦ Subtype.ext ?_⟩
  · simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_le
      ((continuous_apply _).comp continuous_subtype_val)
      ((continuous_apply _).comp continuous_subtype_val)
  · have hne : (Finset.univ.filter fun k ↦ k ≠ i).Nonempty := by
      obtain ⟨k, hk⟩ := exists_ne i
      exact ⟨k, by simpa using hk⟩
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun k ↦ x.1 k) hne
    exact ⟨⟨j, (Finset.mem_filter.1 hj).2⟩, fun k hk ↦ hmin k (by simpa using hk)⟩
  · have hu : map (SimplexCategory.δ j.1) u ∈ C j := fun k _ ↦ by
      rw [map_δ_self]
      exact (map (SimplexCategory.δ j.1) u).2.1 k
    refine ⟨hu, map_δ_injective j.1 (Subtype.ext ((hr j _ hu).trans (funext fun m ↦ ?_)))⟩
    simp [v, map_δ_self]
  · refine (hr j x hj).trans (Eq.trans (funext fun m ↦ ?_) (hr k x hk).symm)
    simp only [v, le_antisymm (hj k.1 k.2) (hk j.1 j.2)]

/-- Two points of faces with the same image come from one point of the common face. -/
theorem exists_common_face {j k : Fin (l + 3)} (hjk : j < k) {a b : TopologicalSimplex (l + 1)}
    (h : map (SimplexCategory.δ j) a = map (SimplexCategory.δ k) b) :
    ∃ c : TopologicalSimplex l,
      map (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))) c = a ∧
        map (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))) c = b := by
  obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
  obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
  simp only [Fin.pred_succ, Fin.castPred_castSucc]
  have hle : j ≤ k := Fin.castSucc_lt_succ_iff.1 hjk
  have ha : a.1 k = 0 := by
    have h' := congrArg (fun w : TopologicalSimplex (l + 2) ↦ w.1 k.succ) h
    simp only [map_δ_self] at h'
    rw [map_δ_apply, ← Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hle),
      Fin.insertNth_apply_succAbove] at h'
    exact h'
  obtain ⟨c, rfl⟩ := exists_map_δ_eq k a ha
  refine ⟨c, rfl, map_δ_injective k.succ ?_⟩
  have hc := congrArg (fun f ↦ map f c) (SimplexCategory.δ_comp_δ hle)
  simp only [map_comp, ContinuousMap.comp_apply] at hc
  exact hc.trans h

end Canon.TopologicalSimplex

namespace Canon

/-- A function given on the members of a finite closed cover of a space of parameters by
continuous functions is continuous. -/
theorem continuous_glue {P Z Y ι : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    [TopologicalSpace Y] [Finite ι] {C : ι → Set P} (hC : ∀ j, IsClosed (C j))
    (hcov : ∀ x, ∃ j, x ∈ C j) {F : P × Z → Y} (g : ∀ j, C(C j × Z, Y))
    (hF : ∀ j (x : C j) z, F (x.1, z) = g j (x, z)) : Continuous F := by
  refine (locallyFinite_of_finite fun j ↦ Prod.fst ⁻¹' C j).continuous
    (Set.iUnion_eq_univ_iff.2 fun p ↦ hcov p.1) (fun j ↦ (hC j).preimage continuous_fst) fun j ↦ ?_
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  exact ((g j).continuous.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
    fun p ↦ p.2).prodMk (continuous_snd.comp continuous_subtype_val))).congr
      fun p ↦ (hF j ⟨p.1.1, p.2⟩ p.1.2).symm

/-- The compatibility condition of a horn, read at a common point of two of its faces. -/
theorem horn_face_agree {l : ℕ} {i : Fin (l + 2)} {X : SSet.{0}}
    {f : ∀ j : Fin (l + 2), j ≠ i → ((Δ[l] : SSet.{0}) ⟶ X)} (hf : SSet.horn.IsCompatible f)
    (R : X _⦋l⦌ → TopologicalSimplex l → X _⦋l⦌ → TopologicalSimplex l → Prop)
    (hrefl : ∀ x s, R x s x s) (hsymm : ∀ x s x' s', R x s x' s' → R x' s' x s)
    (hface : ∀ (q : ℕ) (_ : l = q + 1) (x x' : X _⦋l⦌) (f f' : ⦋q⦌ ⟶ ⦋l⦌),
      X.map f.op x = X.map f'.op x' → ∀ c : TopologicalSimplex q,
        R x (TopologicalSimplex.map f c) x' (TopologicalSimplex.map f' c))
    (j k : {j // j ≠ i}) (a b : TopologicalSimplex l)
    (h : TopologicalSimplex.map (SimplexCategory.δ j.1) a =
      TopologicalSimplex.map (SimplexCategory.δ k.1) b) :
    R (SSet.yonedaEquiv (f j.1 j.2)) a (SSet.yonedaEquiv (f k.1 k.2)) b := by
  wlog hjk : j.1 ≤ k.1 generalizing j k a b
  · exact hsymm _ _ _ _ (this k j b a h.symm (le_of_not_ge hjk))
  rcases hjk.eq_or_lt with e | hlt
  · obtain rfl : j = k := Subtype.ext e
    rw [TopologicalSimplex.map_δ_injective _ h]
    exact hrefl _ _
  · cases l with
    | zero =>
      have := j.2
      have := k.2
      omega
    | succ q =>
      obtain ⟨c, rfl, rfl⟩ := TopologicalSimplex.exists_common_face hlt h
      refine hface q rfl _ _ _ _ ?_ c
      have hc := congrArg SSet.yonedaEquiv (hf.δ_pred_comp j.1 k.1 j.2 k.2 hlt)
      rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc

end Canon
