/-
Families of classes on the one-node spaces carried from one labelling.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingIntegrals
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Transport

/-!
# A family from one class

A class at one labelled separating node is carried to the labellings with the same two sides, in
either order.  Where there is a label these transports agree, so they make a family natural in the
labels and symmetric in the sides.  The push-forward of a split does not see the labels.

## Main definitions

* `StableMappingClass.Recon.transportFamily`: the family, zero at the other splits.
* `StableMappingClass.Recon.relabelFamily`: a family read with the labels renamed.

## Main results

* `isPairFamily_transportFamily`, `transportFamily_sumCongr`.
* `IsPairFamily.relabelFamily`.
* `IsPairFamily.splitPush_eq`: the push-forward of a split by any labels of its sides.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g g₁ g₂ n n₁ n₂ : ℕ}

/-- Relabelling two factors twice. -/
theorem pullback_prodMap_relabel_relabel (σ τ : Equiv.Perm (Fin n₁)) (σ' τ' : Equiv.Perm (Fin n₂))
    (x : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) :
    ComplexCohomology.pullback
        ((M.relabel (g := g₁) (extendPerm σ)).hom.prodMap
          (M.relabel (g := g₂) (extendPerm σ')).hom)
        (ComplexCohomology.pullback
          ((M.relabel (g := g₁) (extendPerm τ)).hom.prodMap
            (M.relabel (g := g₂) (extendPerm τ')).hom)
          x) =
      ComplexCohomology.pullback ((M.relabel (g := g₁) (extendPerm (τ * σ))).hom.prodMap
        (M.relabel (g := g₂) (extendPerm (τ' * σ'))).hom) x := by
  rw [show extendPerm (τ * σ) = extendPerm τ * extendPerm σ from extendPerm_mul τ σ,
    show extendPerm (τ' * σ') = extendPerm τ' * extendPerm σ' from extendPerm_mul τ' σ',
    ← relabel_hom_comp, ← relabel_hom_comp, ComplexCohomology.pullback,
    ComplexCohomology.pullback, singularCohomologyRingMap_map]
  rfl

/-- Relabelling two factors by nothing. -/
theorem pullback_prodMap_relabel_one
    (x : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) :
    ComplexCohomology.pullback ((M.relabel (g := g₁) (extendPerm 1)).hom.prodMap
      (M.relabel (g := g₂) (extendPerm 1)).hom) x = x := by
  have h1 : ∀ m : ℕ, extendPerm (1 : Equiv.Perm (Fin m)) = 1 := fun m => Equiv.ext fun i => by
    simp [extendPerm, Equiv.Perm.one_def]
  rw [h1, h1, M.relabel_one, M.relabel_one, ComplexCohomology.pullback]
  exact DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) x

/-- Exchanging the factors twice. -/
theorem pullback_prodSwap_prodSwap {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (x : ComplexCohomology (X × Y)) :
    ComplexCohomology.pullback (ContinuousMap.prodSwap : C(X × Y, Y × X))
      (ComplexCohomology.pullback (ContinuousMap.prodSwap : C(Y × X, X × Y)) x) = x := by
  rw [ComplexCohomology.pullback, ComplexCohomology.pullback, singularCohomologyRingMap_map,
    show (ContinuousMap.prodSwap : C(Y × X, X × Y)).comp ContinuousMap.prodSwap =
      ContinuousMap.id _ from rfl, singularCohomologyRingMap_id]
  rfl

section Transport

variable (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
  (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)))

/-- The transports of the class `y` at the labels `e` to the labels of the same sides. -/
inductive IsTransported : ∀ k₁ m₁ k₂ m₂, k₁ + k₂ = g → (Fin m₁ ⊕ Fin m₂ ≃ Fin n) →
    ComplexCohomology (M.space k₁ (m₁ + 1) × M.space k₂ (m₂ + 1)) → Prop
  | same (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
      IsTransported g₁ n₁ g₂ n₂ hg ((σ₁.sumCongr σ₂).trans e) (ComplexCohomology.pullback
        ((M.relabel (g := g₁) (extendPerm σ₁)).hom.prodMap
          (M.relabel (g := g₂) (extendPerm σ₂)).hom) y)
  | swap (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) (hg' : g₂ + g₁ = g) :
      IsTransported g₂ n₂ g₁ n₁ hg' ((Equiv.sumComm _ _).trans ((σ₁.sumCongr σ₂).trans e))
        (ComplexCohomology.pullback ContinuousMap.prodSwap (ComplexCohomology.pullback
          ((M.relabel (g := g₁) (extendPerm σ₁)).hom.prodMap
            (M.relabel (g := g₂) (extendPerm σ₂)).hom)
          y))

variable {hg e y} {k₁ m₁ k₂ m₂ : ℕ} {hk : k₁ + k₂ = g} {e' : Fin m₁ ⊕ Fin m₂ ≃ Fin n}
  {v v' : ComplexCohomology (M.space k₁ (m₁ + 1) × M.space k₂ (m₂ + 1))}

/-- Transports are stable under relabelling the sides. -/
theorem IsTransported.relabel (h : IsTransported hg e y k₁ m₁ k₂ m₂ hk e' v)
    (σ₁ : Equiv.Perm (Fin m₁)) (σ₂ : Equiv.Perm (Fin m₂)) :
    IsTransported hg e y k₁ m₁ k₂ m₂ hk ((σ₁.sumCongr σ₂).trans e')
      (ComplexCohomology.pullback
        ((M.relabel (g := k₁) (extendPerm σ₁)).hom.prodMap
          (M.relabel (g := k₂) (extendPerm σ₂)).hom)
        v) := by
  cases h with
  | same τ₁ τ₂ =>
    rw [pullback_prodMap_relabel_relabel]
    convert IsTransported.same (hg := hg) (e := e) (y := y) (τ₁ * σ₁) (τ₂ * σ₂) using 1
    exact Equiv.ext fun x => by cases x <;> rfl
  | swap τ₁ τ₂ hg' =>
    convert IsTransported.swap (hg := hg) (e := e) (y := y) (τ₁ * σ₂) (τ₂ * σ₁) hg' using 1
    · exact Equiv.ext fun x => by cases x <;> rfl
    · rw [← pullback_prodMap_relabel_relabel]
      simp only [ComplexCohomology.pullback, singularCohomologyRingMap_map]
      rfl

/-- Transports are stable under exchanging the sides. -/
theorem IsTransported.exchange (h : IsTransported hg e y k₁ m₁ k₂ m₂ hk e' v)
    (hk' : k₂ + k₁ = g) :
    IsTransported hg e y k₂ m₂ k₁ m₁ hk' ((Equiv.sumComm _ _).trans e')
      (ComplexCohomology.pullback ContinuousMap.prodSwap v) := by
  cases h with
  | same τ₁ τ₂ => exact .swap τ₁ τ₂ hk'
  | swap τ₁ τ₂ hg' =>
    rw [pullback_prodSwap_prodSwap]
    convert IsTransported.same (hg := hg) (e := e) (y := y) τ₁ τ₂ using 1
    exact Equiv.ext fun x => by cases x <;> rfl

/-- **Two transports to one labelling agree**, where there is a label. -/
theorem IsTransported.eq (hn : n ≠ 0) (h : IsTransported hg e y k₁ m₁ k₂ m₂ hk e' v)
    (h' : IsTransported hg e y k₁ m₁ k₂ m₂ hk e' v') : v = v' := by
  have hinj : ∀ (σ τ : Equiv.Perm (Fin n₁)) (σ' τ' : Equiv.Perm (Fin n₂)),
      (σ.sumCongr σ').trans e = (τ.sumCongr τ').trans e → σ = τ ∧ σ' = τ' := fun σ τ σ' τ' he =>
    ⟨Equiv.ext fun i => Sum.inl_injective (e.injective (Equiv.ext_iff.1 he (.inl i))),
      Equiv.ext fun i => Sum.inr_injective (e.injective (Equiv.ext_iff.1 he (.inr i)))⟩
  cases h with
  | same σ σ' =>
    generalize hE : (σ.sumCongr σ').trans e = E at h'
    cases h' with
    | same τ τ' =>
      obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hE
      rfl
    | swap τ τ' =>
      refine absurd (card_labels e) fun hc => hn ?_
      rcases n₁ with _ | m
      · omega
      · exact absurd (e.injective (Equiv.ext_iff.1 hE (.inl 0))) Sum.inl_ne_inr
  | swap σ σ' hg' =>
    generalize hE : (Equiv.sumComm _ _).trans ((σ.sumCongr σ').trans e) = E at h'
    cases h' with
    | same τ τ' =>
      refine absurd (card_labels e) fun hc => hn ?_
      rcases n₁ with _ | m
      · omega
      · exact absurd (e.injective (Equiv.ext_iff.1 hE (.inl 0))) Sum.inr_ne_inl
    | swap τ τ' =>
      obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ (Equiv.ext fun x => by
        have := Equiv.ext_iff.1 hE x.swap
        cases x <;> exact this)
      rfl

variable (hg e y) in
open scoped Classical in
/-- The family carried from the class `y` at the labels `e`, zero at the other splits. -/
def transportFamily (k₁ m₁ k₂ m₂ : ℕ) (hk : k₁ + k₂ = g) (e' : Fin m₁ ⊕ Fin m₂ ≃ Fin n) :
    ComplexCohomology (M.space k₁ (m₁ + 1) × M.space k₂ (m₂ + 1)) :=
  if h : ∃ v, IsTransported hg e y k₁ m₁ k₂ m₂ hk e' v then h.choose else 0

/-- The family takes the value of any transport. -/
theorem IsTransported.transportFamily_eq (hn : n ≠ 0)
    (h : IsTransported hg e y k₁ m₁ k₂ m₂ hk e' v) :
    transportFamily hg e y k₁ m₁ k₂ m₂ hk e' = v := by
  have hex : ∃ v, IsTransported hg e y k₁ m₁ k₂ m₂ hk e' v := ⟨v, h⟩
  rw [transportFamily, dif_pos hex]
  exact hex.choose_spec.eq hn h

/-- The value at the labels of the same sides. -/
theorem transportFamily_sumCongr (hn : n ≠ 0) (σ₁ : Equiv.Perm (Fin n₁))
    (σ₂ : Equiv.Perm (Fin n₂)) :
    transportFamily hg e y g₁ n₁ g₂ n₂ hg ((σ₁.sumCongr σ₂).trans e) =
      ComplexCohomology.pullback
        ((M.relabel (g := g₁) (extendPerm σ₁)).hom.prodMap
          (M.relabel (g := g₂) (extendPerm σ₂)).hom)
        y :=
  (IsTransported.same σ₁ σ₂).transportFamily_eq hn

/-- **The family is natural and symmetric.** -/
theorem isPairFamily_transportFamily (hn : n ≠ 0) :
    IsPairFamily M (transportFamily hg e y) where
  sumCongr k₁ m₁ k₂ m₂ hk e' _ _ σ₁ σ₂ := by
    by_cases h : ∃ v, IsTransported hg e y k₁ m₁ k₂ m₂ hk e' v
    · obtain ⟨v, hv⟩ := h
      rw [hv.transportFamily_eq hn, (hv.relabel σ₁ σ₂).transportFamily_eq hn]
    · rw [transportFamily, transportFamily, dif_neg h, map_zero, dif_neg]
      rintro ⟨v, hv⟩
      have := hv.relabel σ₁.symm σ₂.symm
      rw [show (σ₁.symm.sumCongr σ₂.symm).trans ((σ₁.sumCongr σ₂).trans e') = e' from
        Equiv.ext fun x => by cases x <;> simp] at this
      exact h ⟨_, this⟩
  swap k₁ m₁ k₂ m₂ hk hk' e' _ _ := by
    by_cases h : ∃ v, IsTransported hg e y k₁ m₁ k₂ m₂ hk e' v
    · obtain ⟨v, hv⟩ := h
      rw [hv.transportFamily_eq hn, (hv.exchange hk').transportFamily_eq hn]
    · rw [transportFamily, transportFamily, dif_neg h, map_zero, dif_neg]
      rintro ⟨v, hv⟩
      have := hv.exchange hk
      rw [show (Equiv.sumComm _ _).trans ((Equiv.sumComm _ _).trans e') = e' from
        Equiv.ext fun x => by cases x <;> rfl] at this
      exact h ⟨_, this⟩

end Transport

/-- A family read with the labels renamed. -/
def relabelFamily {g' n' : ℕ} (hgg : g' = g) (π : Fin n' ≃ Fin n)
    (Y : ∀ g₁ n₁ g₂ n₂, g₁ + g₂ = g → (Fin n₁ ⊕ Fin n₂ ≃ Fin n) →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) :
    ∀ g₁ n₁ g₂ n₂, g₁ + g₂ = g' → (Fin n₁ ⊕ Fin n₂ ≃ Fin n') →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :=
  fun g₁ n₁ g₂ n₂ hg e => Y g₁ n₁ g₂ n₂ (hg.trans hgg) (e.trans π)

/-- A family read with the labels renamed is one. -/
theorem IsPairFamily.relabelFamily {g' n' : ℕ} (hgg : g' = g) (π : Fin n' ≃ Fin n)
    {Y : ∀ g₁ n₁ g₂ n₂, g₁ + g₂ = g → (Fin n₁ ⊕ Fin n₂ ≃ Fin n) →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))} (hY : IsPairFamily M Y) :
    IsPairFamily M (relabelFamily hgg π Y) where
  sumCongr g₁ n₁ g₂ n₂ hg e h₁ h₂ σ₁ σ₂ :=
    (congrArg (Y g₁ n₁ g₂ n₂ (hg.trans hgg)) (Equiv.trans_assoc _ _ _)).trans
      (hY.sumCongr g₁ n₁ g₂ n₂ (hg.trans hgg) (e.trans π) h₁ h₂ σ₁ σ₂)
  swap g₁ n₁ g₂ n₂ hg hg' e h₁ h₂ :=
    (congrArg (Y g₂ n₂ g₁ n₁ (hg'.trans hgg)) (Equiv.trans_assoc _ _ _)).trans
      (hY.swap g₁ n₁ g₂ n₂ (hg.trans hgg) (hg'.trans hgg) (e.trans π) h₁ h₂)

/-- **The push-forward of a split** is that along any labels of its sides. -/
theorem IsPairFamily.splitPush_eq (hM : M.IsDeligneMumford)
    {Y : ∀ g₁ n₁ g₂ n₂, g₁ + g₂ = g → (Fin n₁ ⊕ Fin n₂ ≃ Fin n) →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))} (hY : IsPairFamily M Y)
    (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (labelGlue M hg e) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (M.integral g n) (Y g₁ n₁ g₂ n₂ hg e) β) :
    splitPush M (Split.ofLabel hg e h₁ h₂) (Y g₁ (Split.ofLabel hg e h₁ h₂).legs.card g₂
      (Split.ofLabel hg e h₁ h₂).legsᶜ.card hg (splitLabel (Split.ofLabel hg e h₁ h₂))) = β := by
  have hn := card_labels e
  suffices key : ∀ a b (e' : Fin a ⊕ Fin b ≃ Fin n), a = n₁ → b = n₂ →
      (∀ i, ∃ j, e' (.inl i) = e (.inl j)) →
      IsPushforward (labelGlue M hg e') (pairIntegral M g₁ (a + 1) g₂ (b + 1)) (M.integral g n)
        (Y g₁ a g₂ b hg e') β by
    rw [splitPush_eq_labelPush]
    have s₁ := (Split.ofLabel hg e h₁ h₂).stable_fst
    have s₂ := (Split.ofLabel hg e h₁ h₂).stable_snd
    refine IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM (by omega))
      (isPushforward_pushMap (exists_labelPush_space hM g n _ _ _ _ hg _ s₁ s₂) _)
      (key _ _ _ ?_ ?_ fun i => ?_)
    · simp [Split.ofLabel]
    · rw [Finset.card_compl, Split.ofLabel, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
      omega
    · have hmem : splitLabel (Split.ofLabel hg e h₁ h₂) (.inl i) ∈
          (Split.ofLabel hg e h₁ h₂).legs := by
        exact Finset.orderEmbOfFin_mem _ rfl i
      simp only [Split.ofLabel, Finset.mem_map, Finset.mem_univ, true_and] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj.symm⟩
  rintro a b e' rfl rfl hmem
  obtain ⟨σ₁, σ₂, rfl⟩ := exists_sumCongr_trans e' e hmem
  rw [hY.sumCongr _ _ _ _ hg e h₁ h₂, labelGlue_sumCongr]
  exact IsPushforward.comp_of_integral_eq
    (pairIntegral_relabel_space hM g₁ _ g₂ _ h₁ h₂ (extendPerm σ₁) (extendPerm σ₂)) hβ

end StableMappingClass.Recon
