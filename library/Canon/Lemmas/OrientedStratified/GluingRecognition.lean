/-
Recognising a glued stratified bordism.
-/
import Canon.Lemmas.OrientedStratified.GluingLaws

/-!
# Recognising a glued bordism

A stratified bordism that two others cover, so that they meet in a common end, is equivalent to the
bordism glued from them if the two inclusions and the joined collar respect the strata.

## Main result

* `OrientedStratified.Bord.exists_isEquiv_comp`
-/

open Set Filter Topology

noncomputable section

universe u

namespace OrientedStratified.Bord

open Gluing

variable {n : ℕ} {M N P : Closed.{u} n} {W₁ : Bord M N} {W₂ : Bord N P} {V : Bord M P}
  {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier} {c : N.carrier × ℝ → V.carrier}

/-- **Recognition of a glued bordism** by the inclusions `j₁` and `j₂` of the two parts and the
joined collar `c` of their common end. -/
theorem exists_isEquiv_comp (hc₁ : Continuous j₁) (hc₂ : Continuous j₂)
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (hcov : ∀ x, x ∈ range j₁ ∨ x ∈ range j₂)
    (hseam : ∀ x y, j₁ x = j₂ y ↔ ∃ z, x = outEnd W₁ z ∧ y = inEnd W₂ z)
    (h₁ : ∀ x ∈ W₁.strat.interior, W₁.strat.IsIsoAt V.strat j₁ x)
    (h₂ : ∀ x ∈ W₂.strat.interior, W₂.strat.IsIsoAt V.strat j₂ x)
    (h₀ : ∀ y, (N.strat.prodHalf.comap expLine (isOpenEmbedding_expLine _)).IsIsoAt V.strat c
      (y, 0))
    (hcn : ∀ y, ∀ᶠ q in 𝓝 (y, (0 : ℝ)), ∀ h : q.2 ≤ 0,
      c q = j₁ (W₁.outCollar.toFun (q.1, ⟨-q.2, mem_Ici.2 (neg_nonneg.2 h)⟩)))
    (hcp : ∀ y, ∀ᶠ q in 𝓝 (y, (0 : ℝ)), ∀ h : 0 ≤ q.2,
      c q = j₂ (W₂.inCollar.toFun (q.1, ⟨q.2, mem_Ici.2 h⟩)))
    (hin : ∃ δ > 0, ∀ p : M.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
      j₁ (W₁.inCollar.toFun p) = V.inCollar.toFun p)
    (hout : ∃ δ > 0, ∀ p : P.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
      j₂ (W₂.outCollar.toFun p) = V.outCollar.toFun p) :
    ∃ h, IsEquiv (W₁.comp W₂) V h ∧ (∀ x, h (GluedSpace.inl _ _ x) = j₁ x) ∧
      ∀ x, h (GluedSpace.inr _ _ x) = j₂ x := by
  let H : Space W₁ W₂ → V.carrier := GluedSpace.desc j₁ j₂ fun z => (hseam _ _).2 ⟨z, rfl, rfl⟩
  have hH : Continuous H := GluedSpace.continuous_desc _ hc₁ hc₂
  have hinj : Function.Injective H := fun x y h => by
    rcases GluedSpace.exists_inl_or_inr x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases GluedSpace.exists_inl_or_inr y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg _ (hj₁ h)
    · obtain ⟨z, rfl, rfl⟩ := (hseam _ _).1 h
      exact GluedSpace.inl_seam z
    · obtain ⟨z, rfl, rfl⟩ := (hseam _ _).1 h.symm
      exact (GluedSpace.inl_seam z).symm
    · exact congrArg _ (hj₂ h)
  have hsurj : Function.Surjective H := fun x => by
    rcases hcov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨GluedSpace.inl _ _ y, rfl⟩, ⟨GluedSpace.inr _ _ y, rfl⟩]
  let e : Space W₁ W₂ ≃ₜ V.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H ⟨hinj, hsurj⟩) hH
  obtain ⟨δ, hδ, hin⟩ := hin
  obtain ⟨δ', hδ', hout⟩ := hout
  have hnhds {K : Closed.{u} n} {ε : ℝ} (hε : 0 < ε) (y : K.carrier) :
      ∀ᶠ p : K.carrier × (Ici 0 : Set ℝ) in 𝓝 (y, halfLineZero), (p.2 : ℝ) < ε :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hε)
  have h₁' (x) (hx : x ∉ range (outEnd W₁)) : W₁.strat.IsIsoAt V.strat j₁ x := by
    by_cases hi : x ∈ W₁.strat.interior
    · exact h₁ x hi
    · obtain ⟨y, rfl⟩ := (W₁.boundary_eq.subset hi).resolve_right hx
      have h := W₁.inCollar.isOrientedIsoAt (y, halfLineZero)
      exact h.2.of_comp_right h.map_nhds
        ((V.inCollar.isOrientedIsoAt (y, halfLineZero)).2.congr ((hnhds hδ y).mono hin))
  have h₂' (x) (hx : x ∉ range (inEnd W₂)) : W₂.strat.IsIsoAt V.strat j₂ x := by
    by_cases hi : x ∈ W₂.strat.interior
    · exact h₂ x hi
    · obtain ⟨y, rfl⟩ := (W₂.boundary_eq.subset hi).resolve_left hx
      have h := W₂.outCollar.isOrientedIsoAt (y, halfLineZero)
      exact h.2.of_comp_right h.map_nhds
        ((V.outCollar.isOrientedIsoAt (y, halfLineZero)).2.congr ((hnhds hδ' y).mono hout))
  refine ⟨e, ⟨fun x => isIsoAt_of_parts W₁ W₂ (H := H) x (fun p hp _ => h₁' p hp)
    (fun p hp _ => h₂' p hp) fun y => (h₀ y).congr ?_, min δ δ', lt_min hδ hδ',
    fun p hp => hin p (hp.trans_le (min_le_left _ _)),
    fun p hp => hout p (hp.trans_le (min_le_right _ _))⟩, fun _ => rfl, fun _ => rfl⟩
  filter_upwards [hcn y, hcp y] with q hn hp
  show H (seam W₁ W₂ q) = c q
  rcases le_total q.2 0 with h | h
  · rw [seam_of_nonpos _ _ h, hn h]
    rfl
  · rw [seam_of_nonneg _ _ h, hp h]
    rfl

end OrientedStratified.Bord
