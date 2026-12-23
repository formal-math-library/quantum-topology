import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.Topology.SimplexLift
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# The singular simplicial set of a Serre fibration

A map of singular simplicial sets on a horn is a continuous map on the faces of the topological
simplex other than one of them, and a Serre fibration lifts maps of a simplex relative to these
faces, so it gives a Kan fibration.

## Main results

* `StableMappingClass.FibreTransfer.fibration_toSSet_map`: the singular simplicial set of a Serre
  fibration is a fibration.
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SingularKan (faceProj faceProj_apply faceProj_congr faceProj_map map_faceProj
  map_succAbove_apply_self map_succAbove_map_succAbove)

namespace StableMappingClass.FibreTransfer

open TopCat (toSSet toSSetObjEquiv_δ_apply)

variable {n : ℕ} {T : TopCat.{u}} {i : Fin (n + 2)}

/-- The simplices of a horn in a singular simplicial set agree where two faces meet. -/
theorem horn_faceProj_eq (f : (Λ[n + 1, i] : SSet.{u}) ⟶ toSSet.obj T) {j k : Fin (n + 2)}
    (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) {y : stdSimplex ℝ (Fin (n + 2))} (hyj : y j = 0)
    (hyk : y k = 0) :
    T.toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ f))
        (faceProj j y hyj) =
      T.toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv (SSet.horn.ι i k hk ≫ f))
        (faceProj k y hyk) := by
  obtain _ | n := n
  · exfalso
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hc := congrArg SSet.yonedaEquiv ((SSet.horn.IsCompatible.of_hom f).δ_pred_comp j k)
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc
  have hu : faceProj j y hyj (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
    rw [faceProj_apply, Fin.succAbove_pred_of_lt j k hjk]
    exact hyk
  have h₁ := map_faceProj _ _ hu
  have h₂ : stdSimplex.map k.succAbove (stdSimplex.map
      (j.castPred (Fin.ne_last_of_lt hjk)).succAbove (faceProj _ _ hu)) = y := by
    rw [map_succAbove_map_succAbove j k hjk, h₁, map_faceProj]
  rw [show faceProj k y hyk = stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove
      (faceProj _ _ hu) from (faceProj_congr k h₂.symm _ (map_succAbove_apply_self _ _)).trans
        (faceProj_map k _)]
  conv_lhs => rw [← h₁]
  exact congrArg (fun s => T.toSSetObjEquiv (op ⦋n⦌) s (faceProj _ _ hu)) hc

/-- A horn in a singular simplicial set is a map of the union of the faces other than one. -/
theorem exists_horn_map (f : (Λ[n + 1, i] : SSet.{u}) ⟶ toSSet.obj T) :
    ∃ ℓ : C(({x | ∃ j, j ≠ i ∧ x.1 j = 0} : Set (stdSimplex ℝ (Fin (n + 2)))), T),
      ∀ x j (hj : j ≠ i) (hx : x.1 j = 0),
        ℓ x = T.toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ f))
          (faceProj j x.1 hx) := by
  let σ : ∀ j, j ≠ i → C(stdSimplex ℝ (Fin (n + 1)), T) := fun j hj =>
    T.toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ f))
  let g : ({x | ∃ j, j ≠ i ∧ x.1 j = 0} : Set (stdSimplex ℝ (Fin (n + 2)))) → T := fun x =>
    σ _ x.2.choose_spec.1 (faceProj _ x.1 x.2.choose_spec.2)
  have hg : ∀ x j (hj : j ≠ i) (hx : x.1 j = 0), g x = σ j hj (faceProj j x.1 hx) := by
    intro x j hj hx
    rcases lt_trichotomy x.2.choose j with h | h | h
    · exact horn_faceProj_eq f _ hj h _ hx
    · subst h
      rfl
    · exact (horn_faceProj_eq f hj _ h hx _).symm
  refine ⟨⟨g, ?_⟩, hg⟩
  refine (locallyFinite_of_finite fun j : {j // j ≠ i} => ({x | x.1.1 j.1 = 0} :
    Set ({x | ∃ j, j ≠ i ∧ x.1 j = 0} : Set (stdSimplex ℝ (Fin (n + 2)))))).continuous ?_
    (fun j => IsClosed.preimage continuous_subtype_val (isClosed_eq ((continuous_apply j.1).comp
      continuous_subtype_val) continuous_const)) fun j => ?_
  · exact Set.eq_univ_of_forall fun x =>
      Set.mem_iUnion.2 ⟨⟨_, x.2.choose_spec.1⟩, x.2.choose_spec.2⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ((σ j.1 j.2).continuous.comp (Continuous.subtype_mk
      (continuous_pi fun l => ?_) _)) fun x => (hg x.1 j.1 j.2 x.2).symm
    exact (continuous_apply (j.1.succAbove l)).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))

/-- **The singular simplicial set of a Serre fibration is a fibration.** -/
theorem fibration_toSSet_map {S : TopCat.{u}} (p : T ⟶ S)
    (hp : DeltaGeneratedQuillen.IsSerreFibration p.hom) : Fibration (toSSet.map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B ι hι
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hι
  obtain ⟨n, ⟨i⟩⟩ := hι
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := exists_horn_map f
  let b := S.toSSetObjEquiv (op ⦋n + 1⦌) (SSet.yonedaEquiv g)
  have hface : ∀ j (hj : j ≠ i) t, p.hom (T.toSSetObjEquiv (op ⦋n⦌)
      (SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ f)) t) = b (stdSimplex.map j.succAbove t) := by
    intro j hj t
    have h := congrArg (SSet.horn.ι i j hj ≫ ·) sq.w
    rw [← Category.assoc, ← Category.assoc, SSet.horn.ι_ι] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h'
    rw [← toSSetObjEquiv_δ_apply, ← h']
    rfl
  let swap : C(stdSimplex ℝ (Fin (n + 2)), stdSimplex ℝ (Fin (n + 2))) :=
    ⟨stdSimplex.map (Equiv.swap 0 i), stdSimplex.continuous_map _⟩
  have hswap : ∀ x, swap (swap x) = x := fun x => by
    change stdSimplex.map _ (stdSimplex.map _ x) = x
    rw [stdSimplex.map_comp_apply, show ⇑(Equiv.swap 0 i) ∘ ⇑(Equiv.swap 0 i) = id from
      funext (Equiv.swap_apply_self 0 i), stdSimplex.map_id_apply]
  have happ : ∀ x l, (swap x).1 (Equiv.swap 0 i l) = x.1 l := fun x l => by
    classical
    change FunOnFinite.linearMap ℝ ℝ (Equiv.swap 0 i) x.1 _ = _
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single l]
    · exact fun m hm hne => absurd ((Equiv.injective _) (Finset.mem_filter.1 hm).2) hne
    · simp
  have hmem : ∀ x : ({x | ∃ j, j ≠ 0 ∧ x.1 j = 0} : Set (stdSimplex ℝ (Fin (n + 2)))),
      ∃ j, j ≠ i ∧ (swap x.1).1 j = 0 := fun x => by
    obtain ⟨j, hj, hx⟩ := x.2
    exact ⟨Equiv.swap 0 i j, fun h => hj ((Equiv.swap 0 i).injective
      (h.trans (Equiv.swap_apply_left 0 i).symm)), (happ _ _).trans hx⟩
  obtain ⟨G, hG, hpG⟩ := stdSimplex.exists_lift_rel_horn hp (b.comp swap)
    (ℓ.comp ⟨fun x => ⟨swap x.1, hmem x⟩,
      (swap.continuous.comp continuous_subtype_val).subtype_mk _⟩) fun x => by
    obtain ⟨j, hj, hx⟩ := hmem x
    change p.hom (ℓ ⟨swap x.1, hmem x⟩) = b (swap x.1)
    rw [hℓ _ j hj hx, hface, map_faceProj]
  refine ⟨⟨⟨SSet.yonedaEquiv.symm ((T.toSSetObjEquiv (op ⦋n + 1⦌)).symm (G.comp swap)),
    ?_, ?_⟩⟩⟩
  · refine SSet.horn.hom_ext' fun j hj => ?_
    rw [← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_eq]
    apply (T.toSSetObjEquiv (op ⦋n⦌)).injective
    refine ContinuousMap.ext fun t => ?_
    rw [toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
    let x := stdSimplex.map j.succAbove t
    have hx : x.1 j = 0 := map_succAbove_apply_self j t
    have h0 : ∃ l, l ≠ 0 ∧ (swap x).1 l = 0 :=
      ⟨Equiv.swap 0 i j, fun h => hj ((Equiv.swap 0 i).injective
        (h.trans (Equiv.swap_apply_right 0 i).symm)), (happ _ _).trans hx⟩
    refine (hG ⟨swap x, h0⟩).trans ?_
    change ℓ ⟨swap (swap x), _⟩ = _
    simp only [hswap]
    rw [hℓ _ j hj hx, faceProj_map]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply (S.toSSetObjEquiv (op ⦋n + 1⦌)).injective
    change p.hom.comp (G.comp swap) = b
    rw [← ContinuousMap.comp_assoc, hpG]
    exact ContinuousMap.ext fun t => congrArg b (hswap t)

end StableMappingClass.FibreTransfer
