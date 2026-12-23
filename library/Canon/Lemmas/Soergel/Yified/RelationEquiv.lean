import Canon.Lemmas.Soergel.Yified.Relation
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.Hochschild

/-!
# The relation of labelled braid words is an equivalence relation

## Main results

* `Soergel.yifiedRel_equivalence`, `Soergel.yifiedRel_of_mk_eq`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex TwistedAction

variable (k : Type) [CommRing k] {ι : Type}

/-- Transporting an intertwining relation to the inverse map. -/
theorem intertwine_symm {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) {P : Module.End k V} {Q : Module.End k W}
    (h : e.toLinearMap ∘ₗ P = Q ∘ₗ e.toLinearMap) :
    e.symm.toLinearMap ∘ₗ Q = P ∘ₗ e.symm.toLinearMap := by
  refine LinearMap.ext fun w => e.injective ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have := LinearMap.congr_fun h (e.symm w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
  exact this.symm

/-- Composing intertwining relations. -/
theorem intertwine_trans {V W U : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U] (e : V ≃ₗ[k] W) (e' : W ≃ₗ[k] U) {P : Module.End k V}
    {Q : Module.End k W} {R : Module.End k U} (h : e.toLinearMap ∘ₗ P = Q ∘ₗ e.toLinearMap)
    (h' : e'.toLinearMap ∘ₗ Q = R ∘ₗ e'.toLinearMap) :
    (e.trans e').toLinearMap ∘ₗ P = R ∘ₗ (e.trans e').toLinearMap := by
  rw [LinearEquiv.coe_trans, LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, h',
    LinearMap.comp_assoc]

section TotalRel

variable {k} {l m n : ℕ} {L : BimoduleComplex k l} {M : BimoduleComplex k m}
  {N : BimoduleComplex k n} {lab : Fin l → ι} {lab' : Fin m → ι} {lab'' : Fin n → ι}
  {Δa Δj Δb Δa' Δj' Δb' : ℤ}

/-- An isomorphism and a surjection of the strands give the relation. -/
theorem TotalRel.of_partner (e : L.TotalHomology ≃ₗ[k] M.TotalHomology)
    (hp : ∀ a j b : ℤ, (L.totalPiece a j b).map e.toLinearMap =
      M.totalPiece (a + Δa) (j + Δj) (b + Δb))
    (p : Fin l → Fin m) (hs : Function.Surjective p) (hl : ∀ i, lab i = lab' (p i))
    (h : ∀ i, e.toLinearMap ∘ₗ L.totalX i = M.totalX (p i) ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ L.totalTheta i = M.totalTheta (p i) ∘ₗ e.toLinearMap) :
    TotalRel L M lab lab' Δa Δj Δb :=
  ⟨e, hp, fun i => ⟨p i, hl i, h i⟩, fun i' => by
    obtain ⟨i, rfl⟩ := hs i'
    exact ⟨i, hl i, h i⟩⟩

theorem TotalRel.of_htpyEquiv {M' : BimoduleComplex k m} (lab : Fin m → ι) (h : HtpyEquiv M M') :
    TotalRel M M' lab lab 0 0 0 := by
  obtain ⟨e, hp, hn⟩ := exists_totalEquiv_of_htpyEquiv h
  exact .of_partner e (fun a j b => by simpa only [add_zero] using hp a j b) id
    Function.surjective_id (fun _ => rfl) hn

theorem TotalRel.symm (h : TotalRel L M lab lab' Δa Δj Δb) :
    TotalRel M L lab' lab (-Δa) (-Δj) (-Δb) := by
  obtain ⟨e, hp, h₁, h₂⟩ := h
  refine ⟨e.symm, fun a j b => ?_, fun i' => ?_, fun i => ?_⟩
  · have := congrArg (Submodule.map e.symm.toLinearMap) (hp (a + -Δa) (j + -Δj) (b + -Δb))
    simpa [← Submodule.map_comp] using this.symm
  · obtain ⟨i, hl, hx, ht⟩ := h₂ i'
    exact ⟨i, hl.symm, intertwine_symm k e hx, intertwine_symm k e ht⟩
  · obtain ⟨i', hl, hx, ht⟩ := h₁ i
    exact ⟨i', hl.symm, intertwine_symm k e hx, intertwine_symm k e ht⟩

theorem TotalRel.trans (h : TotalRel L M lab lab' Δa Δj Δb)
    (h' : TotalRel M N lab' lab'' Δa' Δj' Δb') :
    TotalRel L N lab lab'' (Δa + Δa') (Δj + Δj') (Δb + Δb') := by
  obtain ⟨e, hp, h₁, h₂⟩ := h
  obtain ⟨e', hp', h₁', h₂'⟩ := h'
  refine ⟨e.trans e', fun a j b => ?_, fun i => ?_, fun i'' => ?_⟩
  · rw [LinearEquiv.coe_trans, Submodule.map_comp, hp, hp']
    simp only [add_assoc]
  · obtain ⟨i', hl, hx, ht⟩ := h₁ i
    obtain ⟨i'', hl', hx', ht'⟩ := h₁' i'
    exact ⟨i'', hl.trans hl', intertwine_trans k e e' hx hx', intertwine_trans k e e' ht ht'⟩
  · obtain ⟨i', hl', hx', ht'⟩ := h₂' i''
    obtain ⟨i, hl, hx, ht⟩ := h₂ i'
    exact ⟨i, hl.trans hl', intertwine_trans k e e' hx hx', intertwine_trans k e e' ht ht'⟩

end TotalRel

theorem yifiedRel_refl (x : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) :
    YifiedRel k x x :=
  ⟨0, 0, 0, LinearEquiv.refl k _, fun a j b => by simp, fun c => rfl,
    fun i => ⟨i, rfl, rfl, rfl⟩, fun i => ⟨i, rfl, rfl, rfl⟩,
    fun a j b => ⟨by rw [add_zero, add_zero, add_zero]⟩, .of_htpyEquiv _ (HtpyEquiv.refl _)⟩

variable {k}

theorem YifiedRel.symm {x y : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)}
    (h : YifiedRel k x y) : YifiedRel k y x := by
  obtain ⟨Δa, Δj, Δb, e, hp, hy, h₁, h₂, hH, hT⟩ := h
  refine ⟨-Δa, -Δj, -Δb, e.symm, fun a j b => ?_, fun c => intertwine_symm k e (hy c),
    fun i' => ?_, fun i => ?_, fun a j b => ?_, hT.symm⟩
  · have := congrArg (Submodule.map e.symm.toLinearMap) (hp (a + -Δa) (j + -Δj) (b + -Δb))
    simpa [← Submodule.map_comp] using this.symm
  · obtain ⟨i, hl, hx, ht⟩ := h₂ i'
    exact ⟨i, hl.symm, intertwine_symm k e hx, intertwine_symm k e ht⟩
  · obtain ⟨i', hl, hx, ht⟩ := h₁ i
    exact ⟨i', hl.symm, intertwine_symm k e hx, intertwine_symm k e ht⟩
  · obtain ⟨g⟩ := hH (a + -Δa) (j + -Δj) (b + -Δb)
    rw [neg_add_cancel_right, neg_add_cancel_right, neg_add_cancel_right] at g
    exact ⟨g.symm⟩

theorem YifiedRel.trans {x y z : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)}
    (h : YifiedRel k x y) (h' : YifiedRel k y z) : YifiedRel k x z := by
  obtain ⟨Δa, Δj, Δb, e, hp, hy, h₁, h₂, hH, hT⟩ := h
  obtain ⟨Δa', Δj', Δb', e', hp', hy', h₁', h₂', hH', hT'⟩ := h'
  refine ⟨Δa + Δa', Δj + Δj', Δb + Δb', e.trans e', fun a j b => ?_,
    fun c => intertwine_trans k e e' (hy c) (hy' c), fun i => ?_, fun i'' => ?_,
    fun a j b => ?_, hT.trans hT'⟩
  · rw [LinearEquiv.coe_trans, Submodule.map_comp, hp, hp']
    simp only [add_assoc]
  · obtain ⟨i', hl, hx, ht⟩ := h₁ i
    obtain ⟨i'', hl', hx', ht'⟩ := h₁' i'
    exact ⟨i'', hl.trans hl', intertwine_trans k e e' hx hx', intertwine_trans k e e' ht ht'⟩
  · obtain ⟨i', hl', hx', ht'⟩ := h₂' i''
    obtain ⟨i, hl, hx, ht⟩ := h₂ i'
    exact ⟨i, hl.trans hl', intertwine_trans k e e' hx hx', intertwine_trans k e e' ht ht'⟩
  · obtain ⟨g⟩ := hH a j b
    obtain ⟨g'⟩ := hH' (a + Δa) (j + Δj) (b + Δb)
    rw [add_assoc, add_assoc, add_assoc] at g'
    exact ⟨g.trans g'⟩

variable (k) (ι)

/-- The relation of labelled braid words is an equivalence relation. -/
theorem yifiedRel_equivalence : Equivalence (YifiedRel k (ι := ι)) :=
  ⟨yifiedRel_refl k, fun h => h.symm, fun h h' => h.trans h'⟩

variable {ι}

/-- Two words of one braid with the same labels are related. -/
theorem yifiedRel_of_mk_eq [Fintype ι] [DecidableEq ι] {n : ℕ}
    {w w' : List (Fin (n - 1) × Bool)} (lab : Fin n → ι)
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    YifiedRel k (⟨n, w, lab⟩ : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι))
      ⟨n, w', lab⟩ := by
  obtain ⟨e, hp, hy, hn⟩ := ((rouquierAction k n w).cast
      (show _ = (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w')))⁻¹ by rw [h])
      ).exists_labelledEquiv_of_htpyEquiv (rouquierAction k n w') lab (isHomBounded_rouquierEH w)
    (isHomBounded_rouquierEH w') (htpyEquiv_rouquierBraid_of_mk_eq h)
    (htpyEquiv_rouquierBraid_mk k n w')
  refine ⟨0, 0, 0, e, fun a j b => by simp only [add_zero]; exact hp a j b, hy,
    fun i => ⟨i, rfl, hn i⟩, fun i => ⟨i, rfl, hn i⟩, fun a j b => ?_,
    .of_htpyEquiv _ (rouquierEH_htpyEquiv_of_mk_eq k n w w' h)⟩
  rw [add_zero, add_zero, add_zero]
  exact (rouquierEH_htpyEquiv_of_mk_eq k n w w' h).homotopyEquivalent.nonempty_linearEquiv_HHH a j b

end Soergel
