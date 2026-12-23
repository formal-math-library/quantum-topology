/-
Generic pairs of heights of a surgery pair and generic maps to the plane.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.CuspBirth
import Canon.Lemmas.Links3.Proofs.Manifold3.SurgeryPairFolds

/-!
# Generic pairs of heights

## Main results

* `Published3.Links.SurgeryPairFolds.isGenericOver_iff`: a surgery pair is generic over a set of
  values exactly if the map to the plane given by its heights has generic singularities over it.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon Canon.BirthJet Canon.GordonLuecke Canon.GordonLuecke.SurgeryPair Canon.ThinPosition

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace Published3.Links.SurgeryPairFolds

variable {S : SurgeryPair} {b : Bool} {q : ℝ × ℂ}

/-- A birth is a cusp of the heights. -/
theorem isCusp_of_isBirthJet (hq : levelPoint b q ∉ coreCircle S.tube)
    (h : IsBirthJet (S.levelFamily b) q) : PlaneMap.IsCusp S.heights (levelPoint b q) := by
  obtain ⟨P, g, p, hP, hPp, hg, hF, -, h2, h3⟩ := exists_levelCoordinates hq
  rw [← hPp]
  obtain ⟨v, hv⟩ := h.1
  exact CuspJets.isCusp_of_isBirthJet hP hg hF
    ⟨⟨Complex.equivRealProdCLM v, (h2 _).2 (by rwa [ContinuousLinearEquiv.symm_apply_apply])⟩,
      fun hb => h.2 (h3.1 hb)⟩

/-- A cusp of the heights is no bad point. -/
theorem not_isBadJet_of_isCusp (hq : levelPoint b q ∉ coreCircle S.tube)
    (h : PlaneMap.IsCusp S.heights (levelPoint b q)) : ¬ IsBadJet (S.levelFamily b) q := by
  obtain ⟨P, g, p, hP, hPp, hg, hF, -, -, h3⟩ := exists_levelCoordinates hq
  rw [← hPp] at h
  exact fun hb => CuspJets.not_isBadJet_of_isCusp hP hg hF h (h3.2 hb)

/-- A fold point is no cusp. -/
theorem not_isCusp_of_isFold {F : SphereThree → ℝ × ℝ} {x : SphereThree}
    (h : PlaneMap.IsDefiniteFold F x ∨ PlaneMap.IsIndefiniteFold F x) : ¬ PlaneMap.IsCusp F x := by
  rcases h with h | h
  · exact PlaneMap.HasForm.not_isCusp (Q := fun p => p.1 ^ 2 + p.2 ^ 2) h (by fun_prop) (by simp)
      fun p hp => (PlaneMap.not_surjective_definite_iff p).1 hp
  · exact PlaneMap.HasForm.not_isCusp (Q := fun p => p.1 * p.2) h (by fun_prop) (by simp)
      fun p hp => (PlaneMap.not_surjective_indefinite_iff p).1 hp

/-- **Generic pairs**: over a set of pairs of heights of which the first is not that of a pole, a
surgery pair is generic exactly if the map to the plane given by its heights has only folds and
cusps, these singular points form a compact set, the value of a cusp is taken at no other singular
point, and no three singular points have the same value. -/
theorem isGenericOver_iff {W : Set (ℝ × ℝ)} (hW : ∀ p ∈ W, p.1 ^ 2 ≠ 1) :
    S.IsGenericOver W ↔ PlaneMap.HasFoldsAndCusps S.heights (coreCircle S.tube)ᶜ W ∧
      IsCompact (S.tangencies ∩ S.heights ⁻¹' W) ∧
      (∀ x ∈ S.tangencies, S.heights x ∈ W → PlaneMap.IsCusp S.heights x →
        ∀ y ∈ S.tangencies, S.heights y = S.heights x → y = x) ∧
      ∀ x ∈ S.tangencies, ∀ y ∈ S.tangencies, ∀ z ∈ S.tangencies, S.heights x ∈ W →
        S.heights y = S.heights x → S.heights z = S.heights x → x = y ∨ y = z ∨ z = x := by
  constructor
  · intro h
    have hO : IsOpen (coreCircle S.tube)ᶜ :=
      (isCompact_range (S.seifert.1.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
    refine ⟨⟨hO, S.contMDiffOn_heights, fun x hx hxW => ?_⟩, h.isCompact,
      fun x hx hxW hc y hy hyx => ?_, fun x hx y hy z hz hxW hyx hzx => ?_⟩
    · obtain ⟨b, q, rfl, hbad, -⟩ := h.exists_chart x hx hxW
      by_cases hd : ∃ v, IsDegenerateJet (S.levelFamily b) q v
      · exact Or.inr (Or.inr (isCusp_of_isBirthJet hx.1 ⟨hd, hbad⟩))
      · rw [← or_assoc]
        exact Or.inl (isFold_of_nondegenerate hx.1 ((levelPoint_mem_tangencies_iff hx.1).1 hx)
          (not_exists.1 hd))
    · obtain ⟨b, q, rfl, hbad, honly⟩ := h.exists_chart x hx hxW
      by_cases hd : ∃ v, IsDegenerateJet (S.levelFamily b) q v
      · obtain ⟨v, hv⟩ := hd
        exact honly v hv y hy hyx
      · exact absurd hc (not_isCusp_of_isFold (isFold_of_nondegenerate hx.1
          ((levelPoint_mem_tangencies_iff hx.1).1 hx) (not_exists.1 hd)))
    · rcases h.eq_or_eq_or_eq x hx y hy z hz hxW hyx.symm (hyx.trans hzx.symm) with e | e | e
      exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr e.symm)]
  · rintro ⟨h, hcpt, hcusp, htriple⟩
    refine ⟨hcpt, fun x hx hxW => ?_, fun x hx y hy z hz hxW hxy hyz => ?_⟩
    · obtain ⟨b, q, rfl⟩ := exists_levelPoint_eq (S := S) (hW _ hxW)
      refine ⟨b, q, rfl, ?_, fun v hv y hy hyx => ?_⟩
      · rcases h.fold_or_cusp _ hx hxW with hf | hf | hf
        · exact fun ⟨v, hv, _⟩ => not_isDegenerateJet_of_isFold hx.1 (Or.inl hf) v hv
        · exact fun ⟨v, hv, _⟩ => not_isDegenerateJet_of_isFold hx.1 (Or.inr hf) v hv
        · exact not_isBadJet_of_isCusp hx.1 hf
      · rcases h.fold_or_cusp _ hx hxW with hf | hf | hf
        · exact absurd hv (not_isDegenerateJet_of_isFold hx.1 (Or.inl hf) v)
        · exact absurd hv (not_isDegenerateJet_of_isFold hx.1 (Or.inr hf) v)
        · exact hcusp _ hx hxW hf y hy hyx
    · rcases htriple x hx y hy z hz hxW hxy.symm (hyz.symm.trans hxy.symm) with e | e | e
      exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr e.symm)]

end Published3.Links.SurgeryPairFolds
