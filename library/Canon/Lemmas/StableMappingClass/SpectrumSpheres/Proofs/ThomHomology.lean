import Canon.Lemmas.StableMappingClass.SpectrumSpheres.ThomDeformation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietorisExact
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Homology of the Thom spaces of the complements of complex lines

One cell at a time: the model over the lines of `ℂ^k` has cyclic homology in each positive degree,
and none outside the degrees `2 (j + M - 1)` with `j < k`.

## Main results

* `StableMappingClass.reducedHomology_thomModel`: the homology of the models.
* `StableMappingClass.reducedHomology_thomSpace`: that of the Thom space.
* `StableMappingClass.pathConnectedSpace_thomSpace`: it is path connected.
-/

noncomputable section

namespace StableMappingClass

open Canon CobordismProgram CobordismProgram.MadsenTillmann Set Metric
open scoped InnerProductSpace ContinuousMap

variable {M : ℕ}

/-- The homology of the cell without its centre is that of a sphere. -/
theorem reducedHomology_punctured_cell (hM : 2 ≤ M) {k : ℕ} (hk : k < M) :
    (∀ n, IsAddCyclic
      (ReducedHomology ↥({x : thomModel M (k + 1) | x ≠ cellPoint hk} ∩ cellCarrier hk) n)) ∧
    ∀ n, n + 1 ≠ 2 * (k + (M - 1)) → Subsingleton
      (ReducedHomology ↥({x : thomModel M (k + 1) | x ≠ cellPoint hk} ∩ cellCarrier hk) n) := by
  obtain ⟨e, he⟩ := exists_cellHomeomorph hk
  have h0 : ∀ y : cellCarrier hk, (e y).1 = 0 ↔ y.1 = cellPoint hk := fun y =>
    ⟨fun h => congrArg Subtype.val
        (e.injective ((Subtype.ext (h.trans (congrArg Subtype.val he).symm) :
          e y = e ⟨cellPoint hk, cellPoint_mem hk⟩))),
      fun h => by
        rw [show y = ⟨cellPoint hk, cellPoint_mem hk⟩ from Subtype.ext h, he]⟩
  let h : ↥({x : thomModel M (k + 1) | x ≠ cellPoint hk} ∩ cellCarrier hk) ≃ₜ
      {y : CellSpace M k // y ∈ cellSet M k ∧ y ≠ 0} :=
    { toFun := fun x => ⟨(e ⟨x.1, x.2.2⟩).1, (e ⟨x.1, x.2.2⟩).2,
        fun h => x.2.1 ((h0 ⟨x.1, x.2.2⟩).1 h)⟩
      invFun := fun y => ⟨(e.symm ⟨y.1, y.2.1⟩).1, fun h => y.2.2 (by
        have := (h0 (e.symm ⟨y.1, y.2.1⟩)).2 h
        rwa [e.apply_symm_apply] at this), (e.symm ⟨y.1, y.2.1⟩).2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun :=
        (continuous_subtype_val.comp
            (e.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp
          (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  obtain ⟨ε, hε, hball⟩ := (Metric.nhds_basis_closedBall.mem_iff.1
    (isOpen_cellSet.mem_nhds (zero_mem_cellSet (M := M) (k := k))))
  let E := h.toHomotopyEquiv.trans (puncturedEquivSphere starConvex_cellSet hε hball)
  obtain ⟨d, hd⟩ : ∃ d, 2 * (k + (M - 1)) = d + 1 := ⟨2 * (k + (M - 1)) - 1, by omega⟩
  obtain ⟨⟨g⟩, hs⟩ := reducedHomology_sphere d (CellSpace M k)
    ((finrank_cellSpace hk).trans hd)
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · by_cases hnd : n = d
    · subst hnd
      exact isAddCyclic_of_injective
          (g.toAddMonoidHom.comp (reducedEquivOfHomotopyEquiv E n).toAddMonoidHom)
        (g.injective.comp (reducedEquivOfHomotopyEquiv E n).injective)
    · have := hs n hnd
      have := (reducedEquivOfHomotopyEquiv E n).injective.subsingleton
      infer_instance
  · have := hs n fun hnd => hn (by omega)
    exact (reducedEquivOfHomotopyEquiv E n).injective.subsingleton

/-- **The homology of the models.** -/
theorem reducedHomology_thomModel (hM : 2 ≤ M) : ∀ {k : ℕ}, k ≤ M → ∀ n,
    IsAddCyclic (ReducedHomology (thomModel M k) (n + 1)) ∧
      ((∀ j < k, n + 1 ≠ 2 * (j + (M - 1))) →
        Subsingleton (ReducedHomology (thomModel M k) (n + 1))) := by
  intro k
  induction k with
  | zero =>
    intro _ n
    have : Unique (thomModel M 0) :=
      { default := ⟨0, zero_mem_thomModel (by omega) 0⟩
        uniq := fun x => by
          obtain ⟨_, p, hp, rfl⟩ := x
          have hu : p.1 = 0 := PiLp.ext fun j => hp.2.2.1 j (Nat.zero_le _)
          exact Subtype.ext (cornerMap_eq_zero
            (hp.2.2.2.resolve_left fun h => by simp [hu] at h).2) }
    have := subsingleton_reducedHomology_of_contractible (X := thomModel M 0) (n := n + 1)
    exact ⟨inferInstance, fun _ => this⟩
  | succ k ih =>
    intro hk n
    obtain ⟨H⟩ := nonempty_homotopyEquiv_thomModel hM (show k < M by omega)
    have hU : IsOpen {x : thomModel M (k + 1) | x ≠ cellPoint (show k < M by omega)} :=
      isOpen_ne_fun continuous_id continuous_const
    have hcover : {x : thomModel M (k + 1) | x ≠ cellPoint (show k < M by omega)} ∪
        cellCarrier (show k < M by omega) = univ :=
      eq_univ_of_forall fun x => (em (x = cellPoint (show k < M by omega))).symm.imp id
        fun (h : x = cellPoint (show k < M by omega)) => h ▸ cellPoint_mem _
    obtain ⟨ecell, -⟩ := exists_cellHomeomorph (show k < M by omega)
    have : ContractibleSpace (cellSet M k) :=
      starConvex_cellSet.contractibleSpace ⟨0, zero_mem_cellSet⟩
    have : ContractibleSpace (cellCarrier (show k < M by omega)) :=
      ecell.contractibleSpace_iff.2 inferInstance
    have hV := subsingleton_reducedHomology_of_contractible
      (X := cellCarrier (show k < M by omega)) (n := n + 1)
    let δ := connectingMap hU (isOpen_cellCarrier (show k < M by omega)) hcover n
    let f := (reducedMap (subtypeInclusion
      {x : thomModel M (k + 1) | x ≠ cellPoint (show k < M by omega)}) (n + 1)).comp
        (reducedEquivOfHomotopyEquiv H (n + 1)).symm.toAddMonoidHom
    have hker : ∀ x, δ x = 0 → ∃ a, f a = x := fun x hx => by
      obtain ⟨u, v, rfl⟩ := exists_eq_add_of_connectingMap_eq_zero _ _ _ hx
      obtain ⟨a, rfl⟩ := (reducedEquivOfHomotopyEquiv H (n + 1)).symm.surjective u
      exact ⟨a, by rw [Subsingleton.elim v 0, map_zero, add_zero]; rfl⟩
    obtain ⟨hI, hI'⟩ := reducedHomology_punctured_cell hM (show k < M by omega)
    obtain ⟨hA, hA'⟩ := ih (by omega) n
    by_cases hn : n + 1 = 2 * (k + (M - 1))
    · have := hA' fun j hj => by omega
      have := hI n
      exact ⟨isAddCyclic_of_injective δ ((injective_iff_map_eq_zero δ).2 fun x hx => by
        obtain ⟨a, rfl⟩ := hker x hx
        rw [Subsingleton.elim a 0, map_zero]), fun h => absurd hn (h k (lt_add_one k))⟩
    · have := hI' n hn
      have hf : Function.Surjective f := fun x => hker x (Subsingleton.elim _ _)
      refine ⟨isAddCyclic_of_surjective f hf, fun h => ?_⟩
      have := hA' fun j hj => h j (by omega)
      exact hf.subsingleton

/-- The Thom space over the lines of `ℂ^M` is path connected. -/
theorem pathConnectedSpace_thomSpace (hM : 2 ≤ M) :
    PathConnectedSpace ((madsenTillmann complexTheta).space (2 * M)) := by
  obtain ⟨t, g, hgt, -⟩ := exists_retraction_thomModel (show 0 < M by omega)
  let o : thomModel M M := ⟨0, zero_mem_thomModel (by omega) M⟩
  have hj : ∀ x, Joined x o := by
    rintro ⟨_, p, hp, rfl⟩
    by_cases hv : ‖p.2‖ = 1
    · rw [show (⟨_, p, hp, rfl⟩ : thomModel M M) = o from Subtype.ext (cornerMap_eq_zero hv)]
    have hu : ‖p.1‖ = 1 := hp.2.2.2.resolve_right fun h => hv h.2
    obtain ⟨v, hv1, hvo⟩ : ∃ v : EuclideanSpace ℂ (Fin M), ‖v‖ = 1 ∧ ⟪p.1, v⟫_ℂ = 0 := by
      have : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) = (M - 1) + 1) :=
        ⟨by rw [finrank_euclideanSpace, Fintype.card_fin]; omega⟩
      have : Nontrivial (ℂ ∙ p.1)ᗮ := Module.nontrivial_of_finrank_pos (R := ℂ) (by
        rw [Submodule.finrank_orthogonal_span_singleton (n := M - 1) (show p.1 ≠ 0 by
          intro h; simp [h] at hu)]
        omega)
      obtain ⟨w, hw⟩ := exists_ne (0 : (ℂ ∙ p.1)ᗮ)
      refine ⟨((‖w.1‖⁻¹ : ℝ) : ℂ) • w.1, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 fun h => hw (Subtype.ext h))]
      · rw [inner_smul_right,
          Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) w.2,
          mul_zero]
    let q : unitInterval → VectorPair M := fun s => (p.1, (1 - (s : ℝ)) • p.2 + (s : ℝ) • v)
    have hq : ∀ s, q s ∈ thomParam M M := fun s => by
      refine ⟨?_, ?_, hp.2.2.1, .inl hu⟩
      · calc ‖(1 - (s : ℝ)) • p.2 + (s : ℝ) • v‖ ≤ (1 - s) * ‖p.2‖ + s * 1 := by
              refine (norm_add_le _ _).trans_eq ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.2.2),
                Real.norm_of_nonneg s.2.1, hv1]
          _ ≤ 1 := by nlinarith [hp.1, s.2.1, s.2.2]
      · simp only [q, inner_add_right, inner_smul_right_eq_smul, hp.2.1, hvo, smul_zero, add_zero]
    refine ⟨⟨⟨fun s => ⟨cornerMap M (q s), _, hq s, rfl⟩,
      (Continuous.subtype_mk ((map_continuous (cornerMap M)).comp (by fun_prop)) _)⟩, ?_, ?_⟩⟩
    · exact Subtype.ext (by simp [q])
    · refine Subtype.ext ?_
      show cornerMap M (q 1) = 0
      exact cornerMap_eq_zero (by simp [q, hv1])
  have : PathConnectedSpace (thomModel M M) :=
    ⟨⟨o⟩, fun x y => (hj x).trans (hj y).symm⟩
  exact Function.Surjective.pathConnectedSpace (f := g) (fun x => ⟨t x, hgt x⟩) g.continuous

/-- **The homology of the Thom space**: cyclic in positive degrees, and zero in the odd ones. -/
theorem reducedHomology_thomSpace (hM : 2 ≤ M) {n : ℕ} (hn : 0 < n) :
    IsAddCyclic (ReducedHomology ((madsenTillmann complexTheta).space (2 * M)) n) ∧
      (Odd n → Subsingleton (ReducedHomology ((madsenTillmann complexTheta).space (2 * M)) n)) := by
  obtain ⟨t, g, hgt, -⟩ := exists_retraction_thomModel (show 0 < M by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hinj : Function.Injective (reducedMap t (n + 1)) :=
    Function.LeftInverse.injective (g := reducedMap g (n + 1)) fun a => by
      rw [← reducedMap_comp, show g.comp t = ContinuousMap.id _ from ContinuousMap.ext hgt,
        reducedMap_id]
  obtain ⟨h1, h2⟩ := reducedHomology_thomModel hM le_rfl n
  refine ⟨isAddCyclic_of_injective (reducedMap t (n + 1)) hinj, fun ⟨m, hm⟩ => ?_⟩
  have := h2 fun j _ => by omega
  exact hinj.subsingleton

end StableMappingClass
