/-
Forms regular along the strata of one height.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.FaceValue
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Strata

/-!
# One height

With one height there are two strata: the face, where the tangential part on it is read, and the
two sides with this part removed.  So regularity along the strata is smoothness off the face and
on it, and moderate growth of the two sides.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.faceForm`: the tangential part on the face.
* `QuantisationTheory.BVBFV.SeamRegularisation.sidePart`: a side with the face part removed.
* `QuantisationTheory.BVBFV.SeamRegularisation.singletonHeight`: the one height of the singleton.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isStrataRegular_of_sides`: the criterion.
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_order_sidePart`: growth of a side from the
  limits and the growth of the height derivative.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set X}

/-- Growth does not depend on the names of the heights. -/
theorem HasOrder.reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (σ : ι' ≃ ι) : ∀ {r : ℕ} {k : ι → ℝ} {G : X × (ι → ℝ) → W}, HasOrder U r k G →
      HasOrder U r (k ∘ σ) (G ∘ (ContinuousLinearEquiv.refl ℝ X).prodCongr
        (LinearEquiv.funCongrLeft ℝ ℝ σ.symm).toContinuousLinearEquiv)
  | 0, k, G, h => hasOrder_zero.2 fun x hx b => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 h x hx b
    refine ⟨C, hC.mono fun u hu t ht => (hu (t ∘ σ.symm) fun i => ht _).trans_eq ?_⟩
    rw [← σ.prod_comp]
    simp
  | r + 1, k, G, h => by
    obtain ⟨h0, h1, h2⟩ := hasOrder_succ.1 h
    refine hasOrder_succ.2 ⟨h0.reindex σ, fun v => ?_, fun j => ?_⟩
    · convert (h1 v).reindex σ using 2
      rename_i p
      simp only [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
        Function.comp_apply]
      refine congrArg (fderiv ℝ G _) (Prod.ext rfl ?_)
      funext i
      simp [LinearEquiv.funCongrLeft]
    · convert (h2 (σ j)).reindex σ using 1
      · funext i
        simp [Pi.single_apply]
      · funext p
        simp only [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
          Function.comp_apply]
        refine congrArg (fderiv ℝ G _) (Prod.ext rfl ?_)
        funext i
        simp [LinearEquiv.funCongrLeft, Pi.single_apply, Equiv.symm_apply_eq]

variable {p : ℕ} {κ : Type*} {b : Basis κ ℝ X}

/-- The tangential part on the face, as a form independent of the height. -/
def faceForm (F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) (u : X) :
    (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ :=
  (F (u, 0)).compContinuousLinearMap
    ((ContinuousLinearMap.inl ℝ X (Unit → ℝ)).comp (ContinuousLinearMap.fst ℝ X (Unit → ℝ)))

/-- The side `c = 1` or `c = -1`, read at positive height, with the face part removed. -/
def sidePart (c : ℝ) (F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ)
    (z : X × (Unit → ℝ)) : (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ :=
  (F (z.1, c • z.2)).compContinuousLinearMap
      ((ContinuousLinearMap.id ℝ X).prodMap (c • ContinuousLinearMap.id ℝ (Unit → ℝ))) -
    faceForm F z.1

/-- A side is smooth where the height is positive. -/
theorem contDiffOn_sidePart {F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ} {c : ℝ}
    (hc : c ≠ 0) (hF : ContDiffOn ℝ ∞ F (U ×ˢ {t | t () ≠ 0}))
    (hF0 : ContDiffOn ℝ ∞ (faceForm F) U) :
    ContDiffOn ℝ ∞ (sidePart c F) (U ×ˢ univ.pi fun _ => Ioi 0) := by
  refine ContDiffOn.sub ?_ (hF0.comp contDiff_fst.contDiffOn fun z hz => hz.1)
  have hm : ContDiff ℝ ∞ fun z : X × (Unit → ℝ) => (z.1, c • z.2) :=
    contDiff_fst.prodMk (contDiff_snd.const_smul c)
  exact ((Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((hF.comp hm.contDiffOn fun z (hz : z ∈ U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) =>
      ⟨hz.1, by simpa [hc] using (hz.2 () (mem_univ _)).ne'⟩).prodMk contDiffOn_const)))

/-- **The hypothesis of flat pull-back for a side**: coefficients with a normal vector of order
`δ`, the others with height derivative of order `δ` and limit zero.  The orders stay below any
multiple `θ` of the normal counts with `δ < θ`. -/
theorem exists_order_sidePart (b : Basis κ ℝ X) {δ θ : ℝ} (hδ : δ < θ) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (hU : IsOpen U) {G : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ.pi fun _ => Ioi 0))
    (w : Fin p → κ ⊕ Unit) (r : ℕ)
    (hn : (∃ s, (w s).isRight) →
      HasOrder U r (fun _ => δ) fun z => G z fun s => heightVector b (w s))
    (ht : (∀ s, (w s).isLeft) →
      HasOrder U r (fun _ => δ) (heightDeriv fun z => G z fun s => heightVector b (w s)) ∧
      ∀ u ∈ U, Tendsto (fun a => G (u, fun _ => a) fun s => heightVector b (w s)) (𝓝[>] 0) (𝓝 0)) :
    ∃ k : Unit → ℝ, (∀ i, k i < θ * normalCount w i) ∧
      HasOrder U r k fun z => G z fun s => heightVector b (w s) := by
  classical
  have hnn : ∀ s, 0 ≤ normalOrder (κ := κ) (w s) () := fun s => by
    rcases h : w s with a | a <;> simp [normalOrder]
  have hsum : normalCount w () = ∑ s, normalOrder (w s) () := by
    simp [normalCount, Finset.sum_apply]
  by_cases h : ∃ s, (w s).isRight
  · obtain ⟨s, hs⟩ := h
    refine ⟨fun _ => δ, fun i => hδ.trans_le (le_mul_of_one_le_right hθ₀ ?_), hn ⟨s, hs⟩⟩
    obtain ⟨a, ha⟩ := Sum.isRight_iff.1 hs
    rw [show normalCount w i = normalCount w () from rfl, hsum]
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ s))
    simp [normalOrder, ha]
  · refine ⟨fun _ => δ - 1, fun i => (sub_neg.2 (hδ.trans_le hθ₁)).trans_le
      (mul_nonneg hθ₀ ?_), ?_⟩
    · rw [show normalCount w i = normalCount w () from rfl, hsum]
      exact Finset.sum_nonneg fun a _ => hnn a
    · obtain ⟨h1, h2⟩ := ht fun s => by simpa using not_exists.1 h s
      exact hasOrder_sub_one_of_tendsto hU (hδ.trans_le hθ₁)
        ((ContinuousAlternatingMap.apply ℝ (X × (Unit → ℝ)) ℝ
          fun s => heightVector b (w s)).contDiff.comp_contDiffOn hG) h1 h2

/-- A smooth function of the point alone grows of order zero when there are no heights. -/
theorem hasOrder_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι] :
    ∀ {r : ℕ} {G : X × (ι → ℝ) → W}, IsOpen U → ContDiffOn ℝ ∞ G (U ×ˢ univ) →
      HasOrder U r 0 G
  | 0, G, hU, hG => hasOrder_zero.2 fun x hx b => by
    have hc : ContinuousAt (fun u => ‖G (u, isEmptyElim)‖) x :=
      ((hG.continuousOn.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).comp
        (continuousAt_id.prodMk continuousAt_const)).norm
    refine ⟨‖G (x, isEmptyElim)‖ + 1, (hc.eventually (gt_mem_nhds (lt_add_one _))).mono
      fun u hu t _ => ?_⟩
    rw [Subsingleton.elim t isEmptyElim, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact hu.le
  | r + 1, G, hU, hG => hasOrder_succ.2 ⟨hasOrder_of_isEmpty hU hG, fun v =>
      hasOrder_of_isEmpty hU ((hG.fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).clm_apply
        contDiffOn_const), isEmptyElim⟩

/-- The part of the face. -/
theorem strataPart_empty (c : (∅ : Finset Unit) → Bool)
    (F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) :
    strataPart (∅ : Finset Unit) c F = fun z =>
      (faceForm F z.1).compContinuousLinearMap (signedHeights ∅ c) := funext fun z => by
  have hkeep : ∀ z : X × (Unit → ℝ), linearPullback (keepHeights ∅) F z = faceForm F z.1 :=
    fun z => ContinuousAlternatingMap.ext fun v => by
      simp [linearPullback, faceForm, keepHeights_apply, comp_def, Pi.zero_def]
  simp only [strataPart, linearPullback, stratumSum, Finset.powerset_empty,
    Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, one_smul]
  exact congrArg (fun f : (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ =>
    f.compContinuousLinearMap (signedHeights ∅ c)) (hkeep (signedHeights ∅ c z))

/-- The part of the face is smooth everywhere. -/
theorem contDiffOn_strataPart_empty {F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
    (hface₀ : ContDiffOn ℝ ∞ (faceForm F) U) (c : (∅ : Finset Unit) → Bool) :
    ContDiffOn ℝ ∞ (strataPart ∅ c F) (U ×ˢ univ) := by
  rw [strataPart_empty]
  exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((hface₀.comp (contDiff_fst (E := X) (F := (∅ : Finset Unit) → ℝ)).contDiffOn
      fun z hz => hz.1).prodMk contDiffOn_const)

/-- The sets of one height. -/
theorem finset_unit_cases (S : Finset Unit) : S = ∅ ∨ S = {()} := by
  by_cases h : () ∈ S
  · exact Or.inr (Finset.ext fun i => by simp [h])
  · exact Or.inl (Finset.ext fun i => by simp [h])

/-- The one height of the singleton. -/
def singletonHeight : (X × (({()} : Finset Unit) → ℝ)) ≃L[ℝ] (X × (Unit → ℝ)) :=
  (ContinuousLinearEquiv.refl ℝ X).prodCongr
    (LinearEquiv.funCongrLeft ℝ ℝ
      (Equiv.ofUnique ({()} : Finset Unit) Unit).symm).toContinuousLinearEquiv

/-- The part of the height is a side. -/
theorem strataPart_singleton (c : ({()} : Finset Unit) → Bool)
    (F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) :
    strataPart {()} c F =
      linearPullback
        ((singletonHeight (X := X)) : X × (({()} : Finset Unit) → ℝ) →L[ℝ] X × (Unit → ℝ))
        (sidePart (if c default then (1 : ℝ) else -1) F) := funext fun z => by
  have hR : ∀ w, (signedHeights {()} c w).1 = (singletonHeight w : X × (Unit → ℝ)).1 ∧
      (signedHeights {()} c w).2 = (if c default then (1 : ℝ) else -1) •
        (singletonHeight w : X × (Unit → ℝ)).2 := fun w => by
    refine ⟨rfl, funext fun i => ?_⟩
    simp [signedHeights_apply, singletonHeight, LinearEquiv.funCongrLeft,
      Subsingleton.elim (⟨i, Finset.mem_singleton_self _⟩ : ({()} : Finset Unit)) default]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [strataPart, stratumSum, linearPullback, sidePart,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sub_apply]
  rw [show ({()} : Finset Unit).powerset = {∅, {()}} from rfl,
    Finset.sum_pair (Finset.singleton_ne_empty _).symm]
  simp only [ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Finset.sdiff_empty, Finset.sdiff_self, Finset.card_singleton,
    Finset.card_empty, smul_eq_mul, pow_one, pow_zero, one_mul, neg_one_mul]
  rw [neg_add_eq_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · have hk : ∀ w : X × (Unit → ℝ), keepHeights {()} w = w := fun w => by
      simp [keepHeights_apply]
    simp only [comp_def, hk]
    rw [show signedHeights {()} c z = ((singletonHeight z : X × (Unit → ℝ)).1,
        (if c default then (1 : ℝ) else -1) • (singletonHeight z : X × (Unit → ℝ)).2) from
      Prod.ext (hR z).1 (hR z).2]
    exact congrArg _ (funext fun i => Prod.ext (hR (v i)).1 (hR (v i)).2)
  · simp [faceForm, keepHeights_apply, comp_def, Pi.zero_def, signedHeights_apply]
    rfl

/-- **The orders of the parts** from the orders of the sides, below a multiple `θ` of the normal
counts. -/
theorem exists_order_strataPart (hU : IsOpen U)
    {F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ} {θ : ℝ}
    (hface₀ : ContDiffOn ℝ ∞ (faceForm F) U)
    (horder : ∀ c ∈ ({1, -1} : Set ℝ), ∀ (w : Fin p → κ ⊕ Unit) (r : ℕ), ∃ k : Unit → ℝ,
      (∀ i, k i < θ * normalCount w i) ∧
        HasOrder U r k fun z => sidePart c F z fun s => heightVector b (w s))
    (S : Finset Unit) (c : S → Bool) (w : Fin p → κ ⊕ S) (r : ℕ) :
    ∃ k : S → ℝ, (∀ i, k i < θ * normalCount w i) ∧
      HasOrder U r k fun z => strataPart S c F z fun s => heightVector b (w s) := by
  classical
  rcases finset_unit_cases S with rfl | rfl
  · refine ⟨0, isEmptyElim, hasOrder_of_isEmpty hU
      ((ContinuousAlternatingMap.apply ℝ (X × ((∅ : Finset Unit) → ℝ)) ℝ
        fun s => heightVector b (w s)).contDiff.comp_contDiffOn
          (contDiffOn_strataPart_empty hface₀ c))⟩
  · set σ : ({()} : Finset Unit) ≃ Unit := Equiv.ofUnique _ _
    obtain ⟨k, hk, hord⟩ := horder (if c default then (1 : ℝ) else -1)
      (by cases c default <;> simp) (Sum.map id σ ∘ w) r
    refine ⟨k ∘ σ, fun i => (hk (σ i)).trans_eq (congrArg (θ * ·) ?_), ?_⟩
    · simp only [normalCount, Finset.sum_apply, comp_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases w s with a | a
      · simp [normalOrder]
      · simp [normalOrder, Subsingleton.elim i a]
    · convert hord.reindex σ using 1
      funext z
      rw [strataPart_singleton c]
      simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_apply]
      refine congrArg _ (funext fun s => ?_)
      rcases h : w s with a | a
      · exact Prod.ext (by simp [heightVector, singletonHeight, h]) (funext fun i => by
          simp [heightVector, singletonHeight, h, LinearEquiv.funCongrLeft])
      · exact Prod.ext (by simp [heightVector, singletonHeight, h]) (funext fun i => by
          simp [heightVector, singletonHeight, h, LinearEquiv.funCongrLeft, σ,
            Subsingleton.elim a default])

/-- **Regularity along the strata of one height.** -/
theorem isStrataRegular_of_sides (hU : IsOpen U)
    {F : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
    (hoff : ContDiffOn ℝ ∞ F (U ×ˢ {t | t () ≠ 0})) (hface₀ : ContDiffOn ℝ ∞ (faceForm F) U)
    (horder : ∀ c ∈ ({1, -1} : Set ℝ), ∀ (w : Fin p → κ ⊕ Unit) (r : ℕ), ∃ k : Unit → ℝ,
      (∀ i, k i < normalCount w i) ∧
        HasOrder U r k fun z => sidePart c F z fun s => heightVector b (w s)) :
    IsStrataRegular b U F := by
  classical
  refine ⟨hU, fun S c => ?_, fun S c w r => ?_⟩
  · rcases finset_unit_cases S with rfl | rfl
    · exact (contDiffOn_strataPart_empty hface₀ c).mono (prod_mono subset_rfl (subset_univ _))
    · rw [strataPart_singleton c]
      set R := singletonHeight (X := X)
      have hmap : MapsTo R (U ×ˢ univ.pi fun _ => Ioi 0) (U ×ˢ univ.pi fun _ => Ioi 0) :=
        fun z hz => ⟨hz.1, fun i _ => hz.2 _ (mem_univ _)⟩
      refine Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        (((contDiffOn_sidePart ?_ hoff hface₀).comp
          R.contDiff.contDiffOn hmap).prodMk contDiffOn_const)
      cases c default <;> simp
  · obtain ⟨k, hk, hord⟩ := exists_order_strataPart hU hface₀ (θ := 1)
      (fun c hc w r => by simpa only [one_mul] using horder c hc w r) S c w r
    exact ⟨k, fun i => (hk i).trans_eq (one_mul _), hord⟩

end QuantisationTheory.BVBFV.SeamRegularisation

end
