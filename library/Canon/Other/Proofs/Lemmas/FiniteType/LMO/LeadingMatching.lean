import Canon.Other.Proofs.Lemmas.FiniteType.LMO.LeadingValue
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.MatchingBracket

/-!
# The leading LMO value of the configuration of a matching

Modulo the next step of the Y-graph filtration the configuration of a matching is the alternating
sum over standard insertions, a box being a conjugate of the Borromean braid up to weight two. So
where the LMO invariant kills that step, its part `n` at the configuration of a matching of `6n`
slots is the graph of the matching times the leading value.

## Main results

* `Canon.linearCombination_lmo_matchingBracket`
-/

noncomputable section

open scoped commutatorElement

namespace Canon

open BraidGroup FiniteType Matrix

/-- The empty graph is the graph of the matching of no slots. -/
theorem FiniteType.mk_matchingDiagram_zero {R : Type} [CommRing R]
    (p : Equiv.Perm (Fin 0 × Fin 3)) (hp : Function.Involutive p) (hne : ∀ a, p a ≠ a) :
    (JacobiModule.mk (matchingDiagram p hp hne) trivial : TrivalentSpace R) = 1 := by
  have hb : Function.Bijective (matchingDiagram p hp hne).colour :=
    ⟨fun i => i.elim0, fun x => x.elim⟩
  have : IsEmpty (Fin (matchingDiagram p hp hne).numVertices) := Fin.isEmpty'
  rw [show (1 : TrivalentSpace R) =
    TrivalentSpace.ofLegged (LeggedGraph.cls R LeggedGraph.emptyLegged) from rfl,
    ← LeggedGraph.cls_eq_cls_emptyLegged (LeggedGraph.ofDiagram _ hb),
    LeggedGraph.cls_ofDiagram, TrivalentSpace.ofLegged, weaken_mk]

namespace BraidGroup

variable {m : ℕ}

/-- A conjugate of the Borromean braid is the box at the images of the first three strands, up to
weight two. -/
theorem conj_borromeanBraid_mul_inv_mem (hm : 3 ≤ m) (g : BraidGroup m) :
    g * borromeanBraid m * g⁻¹ * (tripleBox (toPerm g ⟨0, by omega⟩) (toPerm g ⟨1, by omega⟩)
      (toPerm g ⟨2, by omega⟩))⁻¹ ∈ pureSeries m 2 := by
  set i : Fin (m - 1) := ⟨0, by omega⟩
  set j : Fin (m - 1) := ⟨1, by omega⟩
  have hi : IsBand (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ (bandElement 1 i) := by
    have := isBand_bandElement 1 i
    rwa [map_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at this
  have hj : IsBand (⟨1, by omega⟩ : Fin m) ⟨2, by omega⟩ (bandElement 1 j) := by
    have := isBand_bandElement 1 j
    rwa [map_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at this
  have hb : borromeanBraid m =
      ((⁅bandElement 1 i, bandElement 1 j⁆ : pureBraidGroup m) : BraidGroup m) := by
    simp [borromeanBraid, commutatorElement_def, bandElement,
      natGen_of_lt (show 0 < m - 1 by omega), natGen_of_lt (show 1 < m - 1 by omega), i, j,
      mul_assoc]
  have h₁ := (normal_pureSeries m 2).conj_mem _
    (commutatorElement_mul_tripleBox_inv_mem hi hj) g
  have h₂ := conj_tripleBox_mul_inv_mem hi.ne hj.ne g
  have := mul_mem h₁ h₂
  rw [hb]
  convert this using 1
  group

end BraidGroup

/-- Where the LMO invariant kills the step `2n + 1`, its part `n` at the configuration of a
matching of `6n` slots is the graph times the leading value. -/
theorem linearCombination_lmo_matchingBracket
    (hinv : ∀ N, 0 < N → ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
      L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
        AreOrientedHomeomorphic M.orientation M'.orientation →
          ∀ x x', LMO.IsOmega N L x → LMO.IsOmega N L' x' → x = x')
    (hF : RespectsWeight)
    {Z : HomologySphereClass → ℕ → TrivalentSpace ℚ}
    (hZ : ∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M))) {n : ℕ}
    (hvan : yGraphFiltration ℚ (2 * n + 1) ≤
      LinearMap.ker (Finsupp.linearCombination ℚ fun c => Z c n))
    (τ : Equiv.Perm (Fin (2 * n) × Fin 3)) (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a) :
    Finsupp.linearCombination ℚ (fun c => Z c n) (matchingBracket τ) =
      LMO.leadingValue n (-1) 1 • JacobiModule.mk (matchingDiagram τ hτ hne) trivial := by
  set Λ := fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 (matchingMatrix τ) with hΛ'
  have hΛ : Λ.IsSymm :=
    Matrix.IsSymm.fromBlocks Matrix.isSymm_zero (by simp) (isSymm_matchingMatrix hτ)
  set e := Fintype.equivFin (SlotLabel (2 * n) (Fin 0)) with he
  have hdiag : ∀ l, slotExtension Λ l l = 0 := by
    rintro ((l | l) | l)
    · exact l.elim0
    · simp [slotExtension, hΛ', matchingMatrix, hne l]
    · simp [slotExtension]
  have hφ : (fun i => slotExtension Λ (e.symm i) (e.symm i)) = fun _ => 0 :=
    funext fun i => hdiag _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no slot: the braid is trivial and presents a homology sphere
    have hlab := (isSlotRealisation_slotBraid hΛ).labelling
    have hdet : IsUnit (slotExtension Λ).det := by simp [Matrix.det_isEmpty]
    obtain ⟨c, hc⟩ := (exists_isClosureClass_iff hlab (Equiv.surjective _)
      (A := slotExtension Λ) (φ := fun i => slotExtension Λ (e.symm i) (e.symm i)) (fun _ => rfl)
      fun j k hjk => (crossingCount_slotBraid hΛ hjk).symm).2 hdet
    obtain ⟨M, rfl⟩ : ∃ M : OrientedHomologySphere, M.toClass = c := Quot.exists_rep c
    rw [matchingBracket, slotBracket, List.ofFn_zero, augmentationProd, List.map_nil,
      List.prod_nil, mul_one, classMap_of, hc.closureClass_eq, Finsupp.linearCombination_single,
      one_smul, LMO.leadingValue, dif_neg (lt_irrefl 0), one_smul]
    exact ((hZ M).1).trans (mk_matchingDiagram_zero τ hτ hne).symm
  let pos : (Fin (2 * n) × Fin 3) × Bool → Fin (Fintype.card (SlotLabel (2 * n) (Fin 0))) :=
    fun x => e (cond x.2 (Sum.inl (Sum.inr x.1)) (Sum.inr x.1))
  have hpos : Function.Bijective pos := by
    refine e.bijective.comp ⟨?_, ?_⟩
    · rintro ⟨s, _ | _⟩ ⟨t, _ | _⟩ h
      · exact congrArg (·, false) (Sum.inr_injective h)
      · exact absurd h Sum.inr_ne_inl
      · exact absurd h Sum.inl_ne_inr
      · exact congrArg (·, true) (Sum.inr_injective (Sum.inl_injective h))
    · rintro ((l | l) | l)
      · exact l.elim0
      · exact ⟨(l, true), rfl⟩
      · exact ⟨(l, false), rfl⟩
  set R : Fin (2 * n) → Fin 3 → Fin (Fintype.card (SlotLabel (2 * n) (Fin 0))) :=
    fun i k => pos ((i, k), false)
  have hR : ∀ i, Function.Injective (R i) := fun i k l h => by
    simpa using hpos.1 h
  have hm : 3 ≤ Fintype.card (SlotLabel (2 * n) (Fin 0)) := by simp; omega
  choose g hg using fun i => exists_toPerm_apply hm ![R i 2, R i 0, R i 1] (by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [(hR i).eq_iff] at h ⊢)
  have hg₀ : ∀ i h, toPerm (g i) ⟨0, h⟩ = R i 2 := fun i h => hg i 0
  have hg₁ : ∀ i h, toPerm (g i) ⟨1, h⟩ = R i 0 := fun i h => hg i 1
  have hg₂ : ∀ i h, toPerm (g i) ⟨2, h⟩ = R i 1 := fun i h => hg i 2
  have hsub : matchingBracket τ -
      classMap _ (fun _ => 0) (insertionProduct (slotBraid Λ : BraidGroup _) g) ∈
        yGraphFiltration ℚ (2 * n + 1) := by
    have h := boxValue_eq_mk hF (fun _ => 0) (slotBraid Λ : BraidGroup _) R
      (fun i => g i * borromeanBraid _ * (g i)⁻¹) fun i => by
        have h₁ := conj_borromeanBraid_mul_inv_mem hm (g i)
        rw [hg₀, hg₁, hg₂] at h₁
        have h₂ := tripleBox_mul_inv_add_mem (hR i) 2
        simpa using mul_mem h₁ h₂
    rw [boxValue, Submodule.Quotient.eq] at h
    convert h using 2
    · rw [matchingBracket, slotBracket, ← hΛ', ← he, hφ]
      rfl
    · simp [insertionProduct, augmentationProd, List.map_ofFn, Function.comp_def]
  have hzero := hvan hsub
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hzero
  rw [hzero]
  refine LMO.linearCombination_lmo_insertionProduct_slots hinv hZ hn hpos hτ hne
    isUnit_one.neg (slotBraid Λ).2 (fun z => ?_) g fun i h0 h1 h2 => ⟨hg₁ i h1, hg₂ i h2, hg₀ i h0⟩
  induction z using Sym2.ind with | _ a b => ?_
  obtain ⟨⟨s, β⟩, rfl⟩ := hpos.2 a
  obtain ⟨⟨t, γ⟩, rfl⟩ := hpos.2 b
  rcases eq_or_ne (pos (s, β)) (pos (t, γ)) with h | h
  · rw [h, StrandBlocks.crossingCount_diag _ Function.injective_id, if_neg, if_neg]
    · simp [LMO.pairLink, hpos.1.eq_iff]
      grind
    · simp [LMO.ringLink, hpos.1.eq_iff]
      grind
  · rw [← crossingCount_comp _ id e.symm.injective, Sym2.map_mk, Function.comp_id,
      crossingCount_slotBraid hΛ (e.symm.injective.ne h)]
    simp only [pos, LMO.ringLink, LMO.pairLink, Equiv.symm_apply_apply, Finset.mem_image,
      Finset.mem_univ, true_and, Sym2.eq_iff, e.injective.eq_iff]
    have := hτ s
    have := hτ t
    cases β <;> cases γ <;>
      simp [slotExtension, hΛ', matchingMatrix, Matrix.one_apply] at h ⊢ <;> grind

end Canon

end
