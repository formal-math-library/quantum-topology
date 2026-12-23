import Canon.Lemmas.Soergel.Yified.Conjugation
import Canon.Lemmas.Soergel.Yified.Stabilisation
import Canon.Soergel.YifiedHomology
import Canon.Braid.LabelledClosure
import Canon.Lemmas.PLMarkov.Assembly

/-!
# Invariance of y-ified homology under changes of the braid

The relation of labelled braid words respected by y-ified homology holds between any two words
whose labelled closures are isotopic.

## Main results

* `Soergel.exists_componentEquiv`.
* `Soergel.yifiedRel_of_isLabelledClosure`.
-/

open scoped Manifold

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

open BimoduleComplex TwistedAction

variable (k : Type) [CommRing k]

/-- The exterior generators of the two ends of a strand agree on y-ified homology. -/
theorem labelledTheta_apply_perm {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : List (Fin (n - 1) × Bool)) (lab : Fin n → ι) (i : Fin n) :
    (rouquierAction k n w).labelledTheta lab
        ((Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ i) =
      (rouquierAction k n w).labelledTheta lab i := by
  obtain ⟨M, T, -, hMb, hM, hΔ⟩ := exists_translation (k := k) w
  obtain ⟨Δ⟩ := hΔ i
  obtain ⟨e, -, -, hn⟩ := (rouquierAction k n w).exists_labelledEquiv_of_htpyEquiv T lab
    (β := Braid.BraidGroup.mk n (FreeGroup.mk w)) (isHomBounded_rouquierEH w) hMb
    (htpyEquiv_rouquierBraid_mk k n w) ((htpyEquiv_rouquierBraid_mk k n w).trans hM)
  refine LinearMap.ext fun z => e.injective ?_
  have h₁ := LinearMap.congr_fun (hn i).2 z
  have h₂ := LinearMap.congr_fun
    (hn ((Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ i)).2 z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h₁ h₂
  rw [h₁, h₂, labelledTheta_eq_of_translation T lab i Δ]

/-- The exterior generators of the two ends of a strand agree on triply graded homology. -/
theorem totalTheta_apply_perm {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    (rouquierEH k n w).totalTheta
        ((Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ i) =
      (rouquierEH k n w).totalTheta i := by
  obtain ⟨M, T, -, -, hM, hΔ⟩ := exists_translation (k := k) w
  obtain ⟨Δ⟩ := hΔ i
  obtain ⟨e, -, hn⟩ := exists_totalEquiv_of_htpyEquiv hM
  refine (LinearMap.cancel_left e.injective).mp ?_
  rw [(hn _).2, (hn i).2, T.totalTheta_eq_of_translation i Δ]

/-- A family that is constant along a permutation is constant on its cycles. -/
theorem eq_of_sameCycle {α β : Type*} {σ : Equiv.Perm α} {F : α → β} (h : ∀ i, F (σ i) = F i)
    {i j : α} (hij : σ.SameCycle i j) : F j = F i := by
  obtain ⟨z, rfl⟩ := hij
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, h, ih]
  | pred z ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have := h (σ⁻¹ ((σ ^ (-(z : ℤ))) i))
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    exact this.symm.trans ih

/-- The labelling of the slots by the components of a closed braid. -/
theorem exists_label {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosedBraidFrom w f L) :
    ∃ lab : Fin n → Fin m, (∀ i, lab (Braid.strandPerm w i) = lab i) ∧ (∀ c, lab (f c) = c) ∧
      ∀ i, (Braid.strandPerm w).SameCycle (f (lab i)) i := by
  choose lab hlab huniq using h.1
  exact ⟨lab, fun i => (huniq _ _ ((hlab i).trans
      (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ i)))).symm,
    fun c => (huniq _ c (Equiv.Perm.SameCycle.refl _ _)).symm, hlab⟩

/-- The components of a labelled closure are the cycles of the permutation of the word. -/
theorem exists_componentEquiv {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.IsClosedBraidFrom w f L) :
    ∃ (lab : Fin n → Fin m) (ε : Fin m ≃ Quotient (Equiv.Perm.SameCycle.setoid
        (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹)),
      (∀ i, lab (Braid.strandPerm w i) = lab i) ∧ (∀ c, lab (f c) = c) ∧
        ε ∘ lab = Quotient.mk _ ∧ ∀ c, ε c = Quotient.mk _ (f c) := by
  obtain ⟨lab, hlab, hf, hcyc⟩ := exists_label h
  rw [Braid.strandPerm_eq_toPerm_inv] at hlab hcyc
  refine ⟨lab, ⟨fun c => Quotient.mk _ (f c),
    Quotient.lift lab fun i j hij => (eq_of_sameCycle hlab hij).symm, hf, fun q => ?_⟩,
    by rwa [Braid.strandPerm_eq_toPerm_inv], hf, funext fun i => Quotient.sound (hcyc i),
    fun c => rfl⟩
  induction q using Quotient.inductionOn with
  | h i => exact Quotient.sound (hcyc i)

/-- Words with isotopic labelled closures are related. -/
theorem yifiedRel_of_isLabelledClosure {m n n' : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (n' - 1) × Bool)} {f : Fin m → Fin n} {f' : Fin m → Fin n'}
    {C C' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hC : Braid.IsClosedBraidFrom w f C) (hC' : Braid.IsClosedBraidFrom w' f' C')
    (hiso : C.IsotopicB C') {lab : Fin n → Fin m} {lab' : Fin n' → Fin m}
    (hlab : ∀ i, lab (Braid.strandPerm w i) = lab i) (hf : ∀ c, lab (f c) = c)
    (hlab' : ∀ i, lab' (Braid.strandPerm w' i) = lab' i) (hf' : ∀ c, lab' (f' c) = c) :
    YifiedRel k (⟨n, w, lab⟩ : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → Fin m))
      ⟨n', w', lab'⟩ :=
  Braid.rel_of_lMarkovEquiv (YifiedRel k) (yifiedRel_equivalence k (Fin m))
    (fun _ _ _ lab _ h => yifiedRel_of_mk_eq k lab h)
    (fun _ w₁ w₂ lab lab' h₁ h₂ => yifiedRel_comm k w₁ w₂ lab lab' h₁ h₂)
    (fun n hn w e lab lab' h₁ h₂ h₃ => yifiedRel_stabilisation k n hn w e lab lab' h₁ h₂ h₃)
    w w' lab lab' hlab
    (Braid.lMarkovEquiv_of_isotopic_closedBraids hC hC' hiso hlab hf hlab' hf')

end Soergel
