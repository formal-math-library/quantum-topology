/-
Symmetries of the push-forwards along labelled gluings.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Facts
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Calculus

/-!
# Symmetries of one-node push-forwards

Push-forwards along gluings do not see a relabelling of the factors or an exchange of the sides,
and relabelling the glued curve carries them to the push-forwards with the new labels.  So a sum
over splits can be computed with any labels of the same sides.

## Main definitions

* `StableMappingClass.Recon.Split.ofLabel`: the split of a labelling.

## Main results

* `GluingPushFacts.labelPush_sumCongr`, `GluingPushFacts.labelPush_swap`: symmetries.
* `GluingPushFacts.pullback_relabel_labelPush`, `GluingPushFacts.pullback_relabel_loopPush`.
* `GluingPushFacts.labelPush_eq_splitPush`: any labels of the sides of a split.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n g₁ n₁ g₂ n₂ : ℕ}

/-- Push-forwards along a map composed with one that keeps the integrals. -/
theorem IsPushforward.comp_of_integral_eq {X X' Y : Type 1} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] {f : C(X, Y)} {h : C(X', X)}
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} {I' : ComplexCohomology X' →ₗ[ℂ] ℂ}
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} (hI : ∀ x, I' (ComplexCohomology.pullback h x) = I x)
    {α : ComplexCohomology X} {β : ComplexCohomology Y} (hβ : IsPushforward f I J α β) :
    IsPushforward (f.comp h) I' J (ComplexCohomology.pullback h α) β := fun γ => by
  rw [hβ, ← hI, map_mul (ComplexCohomology.pullback h)]
  exact congrArg (fun t => I' (_ * t)) (singularCohomologyRingMap_map ℂ f h γ)

/-- Push-forwards followed by a map with an inverse that keeps the integrals. -/
theorem IsPushforward.pullback_of_inverse {X Y Y' : Type 1} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Y'] {f : C(X, Y)} {r : C(Y', Y)} {r' : C(Y, Y')}
    (hr : r'.comp r = ContinuousMap.id Y') {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {J' : ComplexCohomology Y' →ₗ[ℂ] ℂ}
    (hJ : ∀ x, J' (ComplexCohomology.pullback r x) = J x)
    {α : ComplexCohomology X} {β : ComplexCohomology Y} (hβ : IsPushforward f I J α β) :
    IsPushforward (r'.comp f) I J' α (ComplexCohomology.pullback r β) := fun γ => by
  have h1 : ComplexCohomology.pullback r (ComplexCohomology.pullback r' γ) = γ := by
    rw [ComplexCohomology.pullback, ComplexCohomology.pullback, singularCohomologyRingMap_map, hr,
      singularCohomologyRingMap_id]
    rfl
  conv_lhs => rw [← h1, ← map_mul (ComplexCohomology.pullback r), hJ, hβ]
  exact congrArg (fun t => I (_ * t)) (singularCohomologyRingMap_map ℂ r' f γ)

/-- Relabelling back. -/
theorem relabel_comp_inv (σ : Equiv.Perm (Fin n)) :
    (M.relabel (g := g) σ⁻¹).hom.comp (M.relabel (g := g) σ).hom = ContinuousMap.id _ := by
  have h := congrArg TopCat.Hom.hom (M.relabel_mul g n σ⁻¹ σ)
  rw [inv_mul_cancel, M.relabel_one] at h
  exact h.symm

/-- A relabelling of a point undone. -/
theorem relabel_inv_apply (σ : Equiv.Perm (Fin n)) (x : M.space g n) :
    M.relabel (g := g) σ⁻¹ (M.relabel (g := g) σ x) = x :=
  DFunLike.congr_fun (relabel_comp_inv σ) x

/-- An inverse relabelling of a point undone. -/
theorem relabel_apply_inv (σ : Equiv.Perm (Fin n)) (x : M.space g n) :
    M.relabel (g := g) σ (M.relabel (g := g) σ⁻¹ x) = x := by
  simpa only [inv_inv] using relabel_inv_apply σ⁻¹ x

/-- The split of a labelling. -/
def Split.ofLabel (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) : Split g n where
  genusFst := g₁
  genusSnd := g₂
  legs := Finset.univ.map ⟨fun i => e (.inl i), e.injective.comp Sum.inl_injective⟩
  genus_eq := hg
  stable_fst := by simpa using h₁
  stable_snd := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have := card_labels e
    omega

/-- A split is that of its labels. -/
theorem Split.ofLabel_splitLabel (s : Split g n) (h₁ : 2 < 2 * s.genusFst + (s.legs.card + 1))
    (h₂ : 2 < 2 * s.genusSnd + (s.legsᶜ.card + 1)) :
    Split.ofLabel s.genus_eq (splitLabel s) h₁ h₂ = s :=
  Split.ext rfl rfl (Finset.map_orderEmbOfFin_univ s.legs rfl)

/-- The split of relabelled labels. -/
theorem Split.legs_ofLabel_trans (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (σ : Equiv.Perm (Fin n)) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    (Split.ofLabel hg (e.trans σ) h₁ h₂).legs =
      (Split.ofLabel hg e h₁ h₂).legs.map σ.toEmbedding := by
  simp only [Split.ofLabel, Finset.map_map]
  rfl

/-- Two labellings with the same labels on each side differ by permutations of the sides. -/
theorem exists_sumCongr_trans (e e' : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h : ∀ i, ∃ j, e (.inl i) = e' (.inl j)) :
    ∃ σ₁ σ₂, (Equiv.sumCongr σ₁ σ₂).trans e' = e := by
  have hm : Set.MapsTo (e.trans e'.symm) (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, by simp [hj]⟩
  obtain ⟨⟨σ₁, σ₂⟩, hσ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
  refine ⟨σ₁, σ₂, Equiv.ext fun x => ?_⟩
  have hx := congrArg e' (Equiv.ext_iff.1 hσ x)
  simpa using hx

namespace GluingPushFacts

variable (C : GluingPushFacts M) (H : IntersectionFacts M)

include C

/-- The labelled push-forward is one. -/
theorem isPushforward_labelPush (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) :
    IsPushforward (labelGlue M hg e) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1)) (M.integral g n) y
      (labelPush M hg e y) :=
  isPushforward_pushMap (C.exists_labelPush g n g₁ n₁ g₂ n₂ hg e h₁ h₂) y

/-- The loop push-forward is one. -/
theorem isPushforward_loopPush {g' : ℕ} (h : g' + 1 = g) (hs : 2 < 2 * g' + (n + 2))
    (y : ComplexCohomology (M.space g' (n + 2))) :
    IsPushforward (M.glueNonsep (n := n) h).hom (M.integral g' (n + 2)) (M.integral g n) y
      (loopPush M h y) :=
  isPushforward_pushMap (C.exists_loopPush g n g' h hs) y

include H

/-- Relabelling the two sides. -/
theorem labelPush_sumCongr (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (σ₁ : Equiv.Perm (Fin n₁))
    (σ₂ : Equiv.Perm (Fin n₂))
    (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) :
    labelPush M hg ((σ₁.sumCongr σ₂).trans e) (ComplexCohomology.pullback
        ((M.relabel (g := g₁) (extendPerm σ₁)).hom.prodMap (M.relabel (g := g₂) (extendPerm σ₂)).hom)
        y) = labelPush M hg e y := by
  have hs : 2 < 2 * g + n := by have := card_labels e; omega
  refine IsPushforward.unique (H.eq_zero_of_integral_mul g n hs)
    (C.isPushforward_labelPush hg _ h₁ h₂ _) ?_
  rw [labelGlue_sumCongr M hg e]
  exact IsPushforward.comp_of_integral_eq
    (C.pairIntegral_relabel g₁ (n₁ + 1) g₂ (n₂ + 1) h₁ h₂ (extendPerm σ₁) (extendPerm σ₂))
    (C.isPushforward_labelPush hg e h₁ h₂ y)

/-- Exchanging the two sides. -/
theorem labelPush_swap (hg : g₁ + g₂ = g) (hg' : g₂ + g₁ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) :
    labelPush M hg' ((Equiv.sumComm _ _).trans e)
        (ComplexCohomology.pullback ContinuousMap.prodSwap y) = labelPush M hg e y := by
  have hs : 2 < 2 * g + n := by have := card_labels e; omega
  refine IsPushforward.unique (H.eq_zero_of_integral_mul g n hs)
    (C.isPushforward_labelPush hg' _ h₂ h₁ _) ?_
  rw [labelGlue_swap M hg hg' e]
  exact IsPushforward.comp_of_integral_eq (C.pairIntegral_swap g₂ (n₂ + 1) g₁ (n₁ + 1) h₂ h₁)
    (C.isPushforward_labelPush hg e h₁ h₂ y)

/-- Relabelling the glued curve. -/
theorem pullback_relabel_labelPush (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (σ : Equiv.Perm (Fin n))
    (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (labelPush M hg e y) =
      labelPush M hg (e.trans σ.symm) y := by
  have hs : 2 < 2 * g + n := by have := card_labels e; omega
  refine IsPushforward.unique (H.eq_zero_of_integral_mul g n hs) ?_
    (C.isPushforward_labelPush hg _ h₁ h₂ _)
  rw [← relabel_comp_labelGlue M hg e σ.symm]
  exact IsPushforward.pullback_of_inverse (relabel_comp_inv σ) (C.integral_relabel g n hs σ)
    (C.isPushforward_labelPush hg e h₁ h₂ y)

/-- Relabelling a curve with a non-separating node. -/
theorem pullback_relabel_loopPush {g' : ℕ} (h : g' + 1 = g) (hs : 2 < 2 * g' + (n + 2))
    (σ : Equiv.Perm (Fin n)) (y : ComplexCohomology (M.space g' (n + 2))) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (loopPush M h y) =
      loopPush M h (ComplexCohomology.pullback
        (M.relabel (g := g') (finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2))))).hom
        y) := by
  have hgn : 2 < 2 * g + n := by omega
  refine IsPushforward.unique (H.eq_zero_of_integral_mul g n hgn)
    (IsPushforward.pullback_of_inverse (relabel_comp_inv σ) (C.integral_relabel g n hgn σ)
      (C.isPushforward_loopPush h hs y)) ?_
  set τ := finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2)))
  have hτ : finSumFinEquiv.permCongr (σ⁻¹.sumCongr (1 : Equiv.Perm (Fin 2))) = τ⁻¹ := rfl
  have hnat := congrArg (fun f => TopCat.Hom.hom f) (M.relabel_glueNonsep (n := n) h σ⁻¹)
  have hf : (M.relabel (g := g) σ⁻¹).hom.comp (M.glueNonsep (n := n) h).hom =
      (M.glueNonsep (n := n) h).hom.comp (M.relabel (g := g') τ⁻¹).hom := by
    rw [← hτ]; exact hnat.symm
  rw [hf]
  have hy : ComplexCohomology.pullback (M.relabel (g := g') τ⁻¹).hom
      (ComplexCohomology.pullback (M.relabel (g := g') τ).hom y) = y := by
    have e1 := relabel_comp_inv (M := M) (g := g') τ⁻¹
    rw [inv_inv] at e1
    rw [ComplexCohomology.pullback, ComplexCohomology.pullback, singularCohomologyRingMap_map, e1,
      singularCohomologyRingMap_id]
    rfl
  have key := IsPushforward.comp_of_integral_eq (C.integral_relabel g' (n + 2) hs τ⁻¹)
    (C.isPushforward_loopPush h hs
      (ComplexCohomology.pullback (M.relabel (g := g') τ).hom y))
  rwa [hy] at key

/-- **Any labels of the sides of a split.** -/
theorem labelPush_eq_splitPush
    {Y : ∀ g₁ n₁ g₂ n₂, g₁ + g₂ = g → (Fin n₁ ⊕ Fin n₂ ≃ Fin n) →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hY : IsPairFamily M Y) (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    labelPush M hg e (Y g₁ n₁ g₂ n₂ hg e) =
      splitPush M (Split.ofLabel hg e h₁ h₂) (Y g₁ (Split.ofLabel hg e h₁ h₂).legs.card g₂
        (Split.ofLabel hg e h₁ h₂).legsᶜ.card hg (splitLabel (Split.ofLabel hg e h₁ h₂))) := by
  suffices key : ∀ a b (e' : Fin a ⊕ Fin b ≃ Fin n), a = n₁ → b = n₂ →
      (∀ i, ∃ j, e' (.inl i) = e (.inl j)) → 2 < 2 * g₁ + (a + 1) → 2 < 2 * g₂ + (b + 1) →
      labelPush M hg e' (Y g₁ a g₂ b hg e') = labelPush M hg e (Y g₁ n₁ g₂ n₂ hg e) by
    rw [splitPush_eq_labelPush]
    refine (key _ _ _ ?_ ?_ ?_ (Split.ofLabel hg e h₁ h₂).stable_fst
      (Split.ofLabel hg e h₁ h₂).stable_snd).symm
    · simp [Split.ofLabel]
    · have := card_labels e
      rw [Finset.card_compl, Split.ofLabel, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
      omega
    · intro i
      have hmem : splitLabel (Split.ofLabel hg e h₁ h₂) (.inl i) ∈
          (Split.ofLabel hg e h₁ h₂).legs := by
        exact Finset.orderEmbOfFin_mem _ rfl i
      simp only [Split.ofLabel, Finset.mem_map, Finset.mem_univ, true_and] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj.symm⟩
  rintro a b e' rfl rfl hmem ha hb
  obtain ⟨σ₁, σ₂, rfl⟩ := exists_sumCongr_trans e' e hmem
  rw [hY.sumCongr _ _ _ _ hg e h₁ h₂, C.labelPush_sumCongr H hg e h₁ h₂]

end GluingPushFacts

end StableMappingClass.Recon
