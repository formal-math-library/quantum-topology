/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.PathClasses
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.GivenCircles

/-!
# The loops of an actual surface

The fundamental group of a component of a compact oriented surface, with given boundary circles some
of which are incoming and at least one outgoing, is the free group
`QuantisationTheory.SurfacePresentation.Loops`.

## Main results

* `QuantisationTheory.SurfacePresentation.exists_mulEquiv_loops`: groups with the relation of a
  surface.
* `QuantisationTheory.SurfacePresentation.exists_mulEquiv_loops_component`: components of surfaces.
-/

noncomputable section

namespace QuantisationTheory.SurfacePresentation

open KTheory KTheory.ConjugationTwisting
open FreeGroup (of lift lift_apply_of)
open FundamentalGroup (Concat fromPath)
open Path.Homotopic (Quotient)
open Surface (IsPositiveBoundaryCircle)
open scoped Manifold ContDiff commutatorElement

variable {g p m : ℕ}

/-- The product over the loops around all circles. -/
theorem relation_outLoop :
    (List.ofFn fun i : Fin g =>
        ⁅(of (.inl (.inl i)) : Loops g p m), of (.inl (.inr i))⁆).prod *
      ((List.ofFn fun j : Fin p => (of (.inr (.inl j)) : Loops g p m)⁻¹).prod *
        (List.ofFn (outLoop : Fin (m + 1) → Loops g p m)).prod) = 1 := by
  have h := map_outLoop_zero (MonoidHom.id (Loops g p m))
  simp only [MonoidHom.id_apply] at h
  simp only [commutatorElement_def]
  rw [List.ofFn_succ (f := outLoop), List.prod_cons, h]
  simp only [outLoop_succ]
  group

/-- **The loops of a surface with boundary are free.** -/
theorem exists_mulEquiv_loops {π : Type*} [Group π] {a b : Fin g → π} {c : Fin p → π}
    {c' : Fin (m + 1) → π} (h : Surface.IsPresentedBySurfaceRelation a b (Fin.append c c')) :
    ∃ e : Loops g p m ≃* π, (∀ j, e (of (.inr (.inl j))) = (c j)⁻¹) ∧
      ∀ k, e (outLoop k) = c' k := by
  let φ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin (p + (m + 1))) →* π :=
    lift (Sum.elim (Sum.elim a b) (Fin.append c c'))
  let f : Loops g p m →* π := lift (Sum.elim (Sum.elim a b)
    (Sum.elim (fun j => (c j)⁻¹) fun k => c' k.succ))
  let ψ : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin (p + (m + 1))) →* Loops g p m :=
    lift (Sum.elim (fun s => of (.inl s)) (Fin.append (fun j => (of (.inr (.inl j)))⁻¹) outLoop))
  have hψ : φ.ker ≤ ψ.ker := by
    rw [h.2]
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 ?_))
    simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement, ψ,
      lift_apply_of, Sum.elim_inl, Sum.elim_inr, List.ofFn_fin_append, List.prod_append]
    exact relation_outLoop
  let k : π →* Loops g p m := φ.liftOfSurjective h.1 ⟨ψ, hψ⟩
  have hk : ∀ w, k (φ w) = ψ w := fun w =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨ψ, hψ⟩ w
  have hf : ∀ k, f (outLoop k) = c' k := fun k => by
    induction k using Fin.cases with
    | succ k => exact lift_apply_of
    | zero =>
      have h1 : (List.ofFn fun i => ⁅a i, b i⁆).prod *
          ((List.ofFn c).prod * (c' 0 * (List.ofFn fun k : Fin m => c' k.succ).prod)) = 1 := by
        have h1 : φ _ = 1 := (h.2.ge (Subgroup.subset_normalClosure rfl) :)
        rw [← List.prod_cons, ← List.ofFn_succ, ← List.prod_append, ← List.ofFn_fin_append]
        simpa [φ, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement] using h1
      have h2 : f _ = 1 := (congrArg f relation_outLoop).trans (map_one f)
      simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement,
        List.ofFn_succ, List.prod_cons, map_inv] at h2
      simp only [outLoop_succ, f, lift_apply_of, Sum.elim_inl, Sum.elim_inr, inv_inv] at h2
      exact mul_right_cancel (mul_left_cancel (mul_left_cancel (h2.trans h1.symm)))
  have hfψ : f.comp ψ = φ := FreeGroup.ext_hom _ _ fun s => by
    rcases s with (h | h) | j
    · simp [f, ψ, φ]
    · simp [f, ψ, φ]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [f, ψ, φ]
      · simp [ψ, φ, hf]
  have hkf : k.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun s => by
    rcases s with (h | h) | j | j
    · exact (congrArg k (by simp [f, φ])).trans ((hk (of (.inl (.inl h)))).trans (by simp [ψ]))
    · exact (congrArg k (by simp [f, φ])).trans ((hk (of (.inl (.inr h)))).trans (by simp [ψ]))
    · exact (congrArg k (by simp [f, φ])).trans
        ((hk (of (.inr (Fin.castAdd _ j)))⁻¹).trans (by simp [ψ]))
    · exact (congrArg k (by simp [f, φ])).trans
        ((hk (of (.inr (Fin.natAdd _ j.succ)))).trans (by simp [ψ, outLoop_succ]))
  have hfk : f.comp k = MonoidHom.id _ := by
    ext w
    obtain ⟨w, rfl⟩ := h.1 w
    change f (k (φ w)) = φ w
    rw [hk, ← hfψ]
    rfl
  exact ⟨MonoidHom.toMulEquiv f k hkf hfk, fun j => lift_apply_of, hf⟩

/-- **The loops of a component.**  Let the boundary circles of a component of an oriented surface be
parametrised in the direction of the boundary orientation, `p` of them incoming and `m + 1`
outgoing. The fundamental group of the component is free on loops some of which go to the circles,
once round them and back, against the boundary orientation for the incoming ones. -/
theorem exists_mulEquiv_loops_component {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {U : TopologicalSpace.Opens S} (hU : IsClosed (U : Set S))
    (hg : Surface.IsOfType U g (p + (m + 1)) 0) (x : U) {γ : Fin p ⊕ Fin (m + 1) → ℝ → S}
    (hγ : ∀ i, IsPositiveBoundaryCircle o (γ i)) (hγU : ∀ i t, γ i t ∈ U)
    (hd : Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j)))
    (hb : ∀ z ∈ U, z ∈ (𝓡∂ 2).boundary S → ∃ i t, γ i t = z) {y : Fin p ⊕ Fin (m + 1) → S}
    (l : ∀ i, Path (y i) (y i)) (hl : ∀ i (t : unitInterval), l i t = γ i t) :
    ∃ (e : Loops g p m ≃* Concat S (x : S)) (d : ∀ i, Path (x : S) (y i)),
      (∀ j, e (of (.inr (.inl j))) =
        Concat.mk ((d (.inl j)).trans ((l (.inl j)).symm.trans (d (.inl j)).symm))) ∧
      ∀ k, e (outLoop k) =
        Concat.mk ((d (.inr k)).trans ((l (.inr k)).trans (d (.inr k)).symm)) := by
  obtain rfl : y = fun i => γ i 0 := funext fun i => (l i).source.symm.trans (hl i 0)
  let σ : Surface.CompactOriented U g (p + (m + 1)) := ⟨o.restrictOpens U, hg⟩
  let γ' : Fin p ⊕ Fin (m + 1) → ℝ → U := fun i t => ⟨γ i t, hγU i t⟩
  let l' : ∀ i, Path (γ' i 0) (γ' i 0) := fun i =>
    ⟨⟨fun t => ⟨l i t, hl i t ▸ hγU i t⟩, (l i).continuous.subtype_mk _⟩,
      Subtype.ext (l i).source, Subtype.ext (l i).target⟩
  have hd' : Pairwise fun i j => Disjoint (Set.range (γ' i)) (Set.range (γ' j)) := fun i j hij =>
    Set.disjoint_left.2 fun y ⟨t, ht⟩ ⟨t', ht'⟩ => Set.disjoint_left.1 (hd hij)
      ⟨t, congrArg Subtype.val ht⟩ ⟨t', congrArg Subtype.val ht'⟩
  have hb' : (⋃ i, Set.range (γ' i)) = (𝓡∂ 2).boundary U := by
    ext y
    rw [show y ∈ (𝓡∂ 2).boundary U ↔ (y : S) ∈ (𝓡∂ 2).boundary S from
      ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val, Set.mem_iUnion]
    refine ⟨?_, fun h => (hb y y.2 h).imp fun i ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
    rintro ⟨i, t, rfl⟩
    exact connectedComponentIn_subset _ _ ((hγ i).2.2.2.2.1.subset (Set.mem_range_self t))
  obtain ⟨a, b, q, h⟩ := σ.exists_isPresentedBySurfaceRelation_circles finSumFinEquiv.symm x
    (γ := γ') (fun i => (hγ i).restrictOpens U (hγU i)) hd' hb' l' fun i t => Subtype.ext (hl i t)
  let c : Fin p ⊕ Fin (m + 1) → Concat U x := fun i =>
    Concat.mk ((q i).trans ((l' i).trans (q i).symm))
  have hc : (fun j => c (finSumFinEquiv.symm j)) =
      Fin.append (fun j => c (.inl j)) fun k => c (.inr k) := funext fun j => by
    refine Fin.addCases (fun j => ?_) (fun k => ?_) j
    · simp
    · simp
  obtain ⟨e, he, he'⟩ := exists_mulEquiv_loops (hc ▸ h)
  let f : Concat U x ≃* Concat S (x : S) := (MulEquiv.ofBijective
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)
    (FundamentalGroup.map_bijective_of_isClopen_range _ .subtypeVal
      (by simpa using ⟨hU, U.2⟩) x)).op
  refine ⟨e.trans f, fun i => (q i).map continuous_subtype_val, fun j => ?_, fun k => ?_⟩
  · have h1 : (c (.inl j))⁻¹ =
        Concat.mk ((q (.inl j)).trans ((l' (.inl j)).symm.trans (q (.inl j)).symm)) := by
      rw [Concat.inv_mk]
      refine congrArg MulOpposite.op (congrArg fromPath ?_)
      simp only [Path.trans_symm, Path.symm_symm, Quotient.mk_trans, Quotient.trans_assoc]
    rw [MulEquiv.trans_apply, he, h1]
    refine congrArg Concat.mk ?_
    dsimp only
    rw [Path.map_trans, Path.map_trans]
    rfl
  · rw [MulEquiv.trans_apply, he']
    refine congrArg Concat.mk ?_
    dsimp only
    rw [Path.map_trans, Path.map_trans]
    rfl

end QuantisationTheory.SurfacePresentation
