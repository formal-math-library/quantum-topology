/-
Outward fields which are the field along the ends from a given height on.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.OutwardField

/-!
# Outward fields from any height on

The ends of a piece, translated along the line, are again the ends of a piece.  So a piece with a
global frame has an outward field which is the field along the ends from any height on.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.translateEnds`: the piece with translated ends.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.isClosed_image_torusEnd_Ici`: the ends are closed
  from any height on.
* `SeibergWitten.TorsionSide.TorusManifold.exists_outwardField_bound_le`: the field.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The translation of the thickened torus along the line. -/
def endShift (c : ℝ) : Diffeomorph endModel endModel (Torus × ℝ) (Torus × ℝ) ∞ where
  toEquiv := (Equiv.refl Torus).prodCongr (Equiv.addRight c)
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)

/-- The value of the translation. -/
@[simp] theorem endShift_apply (c : ℝ) (p : Torus × ℝ) : endShift c p = (p.1, p.2 + c) := rfl

/-- The translation keeps the direction along the line. -/
theorem mfderiv_endShift_endDirection (c : ℝ) (p : Torus × ℝ) :
    mfderiv endModel endModel (endShift c) p (endDirection p) = endDirection (endShift c p) := by
  have h : HasMFDerivAt endModel endModel (endShift c) p
      (ContinuousLinearMap.id ℝ (TangentSpace endModel p)) :=
    (hasMFDerivAt_fst p).prodMk ((hasMFDerivAt_snd p).add (hasMFDerivAt_const c p)) |>.congr_mfderiv
      (ContinuousLinearMap.ext fun v => Prod.ext rfl (add_zero _))
  rw [h.mfderiv]
  rfl

namespace TorusManifold

variable (P : TorusManifold)

/-- An end is closed from any height on. -/
theorem isClosed_image_torusEnd_Ici (i : Fin P.numEnds) (c : ℝ) :
    IsClosed (P.torusEnd i '' {p | c ≤ p.2}) := by
  have hset : P.torusEnd i '' {p | c ≤ p.2} =
      (P.torusEnd i '' {p | 0 ≤ p.2} ∪ P.torusEnd i '' (univ ×ˢ Icc c 0)) \
        P.torusEnd i '' {p | p.2 < c} := by
    rw [← image_union, ← image_sdiff (P.isOpenEmbedding_torusEnd i).injective]
    congr 1
    ext p
    simp only [mem_ofPred_eq, mem_sdiff, mem_union, mem_prod, mem_univ, true_and, mem_Icc, not_lt]
    exact ⟨fun h => ⟨(le_total 0 p.2).imp id fun h' => ⟨h, h'⟩, h⟩, And.right⟩
  rw [hset, Set.sdiff_eq]
  exact ((P.isClosed_image_torusEnd i).union
    ((isCompact_univ.prod isCompact_Icc).image (P.torusEnd i).continuous).isClosed).inter
    ((P.isOpenEmbedding_torusEnd i).isOpenMap _
      (isOpen_lt continuous_snd continuous_const)).isClosed_compl

/-- The piece with the coordinates of its ends translated: height `0` is the old height `c`. -/
def translateEnds (c : ℝ) : TorusManifold where
  carrier := P.carrier
  orientation := P.orientation
  numEnds := P.numEnds
  torusEnd i := (P.torusEnd i).comp ⟨endShift c, (endShift c).continuous⟩
  isOpenEmbedding_torusEnd i :=
    (P.isOpenEmbedding_torusEnd i).comp (endShift c).toHomeomorph.isOpenEmbedding
  isLocalDiffeomorph_torusEnd i p :=
    IsLocalDiffeomorphAt.comp _ _ ((endShift c).isLocalDiffeomorph p)
      (P.isLocalDiffeomorph_torusEnd i (endShift c p))
  disjoint_torusEnd := fun i j hij => (P.disjoint_torusEnd hij).mono
    (range_comp_subset_range (endShift c) (P.torusEnd i))
    (range_comp_subset_range (endShift c) (P.torusEnd j))
  isClosed_image_torusEnd i := by
    have h : (endShift c) '' {p | 0 ≤ p.2} = {p | c ≤ p.2} := by
      ext ⟨q, t⟩
      refine ⟨?_, fun ht => ⟨(q, t - c), show (0 : ℝ) ≤ t - c from sub_nonneg.2 ht, by simp⟩⟩
      rintro ⟨⟨q', t'⟩, ht, e⟩
      simp only [endShift_apply, Prod.mk.injEq] at e
      simp only [mem_ofPred_eq] at ht ⊢
      linarith [e.2]
    show IsClosed ((P.torusEnd i ∘ endShift c) '' _)
    rw [image_comp, h]
    exact P.isClosed_image_torusEnd_Ici i c
  isCompact_compl := by
    refine (P.isCompact_compl.union (isCompact_iUnion fun i =>
      (isCompact_univ.prod (isCompact_Icc (a := 0) (b := c))).image
        (P.torusEnd i).continuous)).of_isClosed_subset
      (isOpen_iUnion fun i => ((P.isOpenEmbedding_torusEnd i).comp
        (endShift c).toHomeomorph.isOpenEmbedding).isOpenMap _
          (isOpen_lt continuous_const continuous_snd)).isClosed_compl ?_
    intro x hx
    by_cases h : x ∈ ⋃ i, P.torusEnd i '' {p | 0 < p.2}
    · obtain ⟨i, ⟨q, t⟩, ht, rfl⟩ := mem_iUnion.1 h
      refine Or.inr (mem_iUnion.2 ⟨i, (q, t), ⟨trivial, le_of_lt ht, ?_⟩, rfl⟩)
      by_contra hc
      exact hx (mem_iUnion.2 ⟨i, (q, t - c), sub_pos.2 (not_le.1 hc), by simp⟩)
    · exact Or.inl h

variable {P}

/-- **Outward fields from any height on.** -/
theorem exists_outwardField_bound_le {e : Fin 3 → P.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (c : ℝ) :
    ∃ Q : P.OutwardField, Q.bound ≤ c := by
  obtain ⟨Q, hQ⟩ := exists_outwardField_bound_eq_zero (P := P.translateEnds c) he
  refine ⟨⟨Q.toFun, Q.contMDiff, Q.ne_zero, c, fun i p hp => ?_⟩, le_rfl⟩
  have hp' : endShift c (p.1, p.2 - c) = p := by simp
  have h := Q.apply_torusEnd i (p.1, p.2 - c) (by rw [hQ]; exact sub_nonneg.2 hp)
  have hE : MDifferentiableAt endModel (𝓡 3) (P.torusEnd i) (endShift c (p.1, p.2 - c)) :=
    (P.isLocalDiffeomorph_torusEnd i).contMDiff.mdifferentiableAt (by simp)
  have hc := mfderiv_comp (p.1, p.2 - c) hE
    ((endShift c).contMDiff.mdifferentiableAt (by simp))
  have hd : mfderiv endModel (𝓡 3) (P.torusEnd i ∘ endShift c) (p.1, p.2 - c)
      (endDirection (p.1, p.2 - c)) =
        mfderiv endModel (𝓡 3) (P.torusEnd i) (endShift c (p.1, p.2 - c))
          (endDirection (endShift c (p.1, p.2 - c))) := by
    rw [hc, ← mfderiv_endShift_endDirection]
    rfl
  have h' := h.trans hd
  rw [hp'] at h'
  exact (congrArg (fun x => (Q.toFun x : EuclideanSpace ℝ (Fin 3)))
    (congrArg (P.torusEnd i) hp').symm).trans h'

end TorusManifold

end SeibergWitten.TorsionSide

end
