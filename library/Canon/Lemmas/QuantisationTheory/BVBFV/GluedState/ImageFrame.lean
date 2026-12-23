/-
The Berezinian of a frame made of lines and their images under a differential.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition

/-!
# Frames of lines and their images

A linear map of square zero which lowers the degree by one and kills the rows of `M` makes, from
lines `e` completing its kernel, the frame `M`, `e`, `z e`.  In another such frame the lines are
`A e` modulo kernel and their images `A (z e)`, so `A` is inverted in the Berezinian by itself: the
degrees of the lines and the Berezinian of the frame do not depend on the lines.

## Main definitions

* `QuantisationTheory.BVBFV.GluedState.imageFrame`: the frame.
* `QuantisationTheory.BVBFV.GluedState.imageDegree`: its degrees.

## Main results

* `QuantisationTheory.BVBFV.GluedState.parityBerezinian_permute_columns`: columns are renamed.
* `QuantisationTheory.BVBFV.GluedState.imageFrame_independent`: two frames agree.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical
open Module

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

/-- Renaming the columns inside each parity does not change the Berezinian. -/
theorem parityBerezinian_permute_columns {T : Type} [Fintype T] [DecidableEq T] (d : T → ℤ)
    (K : Matrix T T ℝ) (π : T ≃ T) (hπ : ∀ t, Even (d t) ↔ Even (d (π t))) :
    parityBerezinian d (K.submatrix id π) = parityBerezinian d K := by
  have key : ∀ (p : T → Prop) [DecidablePred p] (hp : ∀ t, p t ↔ p (π t)),
      |((K.submatrix id π).submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).det| =
        |(K.submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).det| := by
    intro p _ hp
    rw [show (K.submatrix id π).submatrix (fun x : {x // p x} => x.1) (fun x => x.1) =
        (K.submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).submatrix id
          (π.subtypeEquiv hp) from Matrix.ext fun x y => rfl, Matrix.det_permute', abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π.subtypeEquiv hp)) with h | h <;> simp [h]
  rw [parityBerezinian, parityBerezinian, key _ hπ, key (fun t => Odd (d t)) fun t => by
    simp only [← Int.not_even_iff_odd, hπ t]]

variable {X Y : Type} {m : ℕ}

/-- The rows of `M`, the lines and their images. -/
def imageFrame (M : X → Y → ℝ) (z : (Y → ℝ) →ₗ[ℝ] Y → ℝ) (e : Fin m → Y → ℝ) :
    X ⊕ Fin m ⊕ Fin m → Y → ℝ :=
  Sum.elim M (Sum.elim e fun r => z (e r))

/-- The degrees of the rows, the lines and their images. -/
def imageDegree (dX : X → ℤ) (de : Fin m → ℤ) : X ⊕ Fin m ⊕ Fin m → ℤ :=
  Sum.elim dX (Sum.elim de fun r => de r - 1)

variable [Fintype Y] {d : Y → ℤ}

omit [Fintype Y] in
/-- In a homogeneous basis a homogeneous vector has coefficients in its degree only. -/
theorem repr_eq_zero_of_degree {T : Type} [Fintype T] (B : Basis T ℝ (Y → ℝ)) {dT : T → ℤ}
    (hB : ∀ t y, d y ≠ dT t → B t y = 0) {v : Y → ℝ} {g : ℤ} (hv : ∀ y, d y ≠ g → v y = 0)
    {t : T} (ht : dT t ≠ g) : B.repr v t = 0 := by
  let c : T → ℝ := fun u => if dT u = g then B.repr v u else 0
  have hsum : ∑ u, c u • B u = v := by
    funext y
    have h := congrFun (B.sum_repr v) y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    by_cases hy : d y = g
    · rw [← h]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : dT u = g
      · simp [c, hu]
      · simp [c, hu, hB u y (hy ▸ Ne.symm hu)]
    · rw [hv y hy]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : dT u = g
      · rw [hB u y (hu ▸ hy), mul_zero]
      · simp [c, hu]
  have h2 := congrFun (congrArg (⇑) (congrArg B.repr hsum)) t
  rw [B.repr_sum_self] at h2
  simpa [c, ht] using h2.symm

variable [Fintype X] {dX : X → ℤ} {M : X → Y → ℝ} {z : (Y → ℝ) →ₗ[ℝ] Y → ℝ}

/-- **The Berezinian of a frame of lines and images does not depend on the lines.** -/
theorem imageFrame_independent {m₀ : ℕ} {de : Fin m → ℤ} {de₀ : Fin m₀ → ℤ}
    {e : Fin m → Y → ℝ} {e₀ : Fin m₀ → Y → ℝ}
    (hM : ∀ x y, d y ≠ dX x → M x y = 0) (hzM : ∀ x, z (M x) = 0) (hzz : ∀ v, z (z v) = 0)
    (hz : ∀ (g : ℤ) (v : Y → ℝ), (∀ y, d y ≠ g → v y = 0) → ∀ y, d y ≠ g - 1 → z v y = 0)
    (he : ∀ r y, d y ≠ de r → e r y = 0) (he₀ : ∀ r y, d y ≠ de₀ r → e₀ r y = 0)
    (hspan : ⊤ ≤ Submodule.span ℝ (Set.range (imageFrame M z e)))
    (hspan₀ : ⊤ ≤ Submodule.span ℝ (Set.range (imageFrame M z e₀)))
    (σ : X ⊕ Fin m ⊕ Fin m ≃ Y) (hσ : ∀ t, Even (d (σ t)) ↔ Even (imageDegree dX de t))
    (σ₀ : X ⊕ Fin m₀ ⊕ Fin m₀ ≃ Y)
    (hσ₀ : ∀ t, Even (d (σ₀ t)) ↔ Even (imageDegree dX de₀ t)) :
    (∃ π : Fin m ≃ Fin m₀, ∀ r, de r = de₀ (π r)) ∧
      parityBerezinian (imageDegree dX de)
          (Matrix.of fun t t' => imageFrame M z e t (σ t')) =
        parityBerezinian (imageDegree dX de₀)
          (Matrix.of fun t t' => imageFrame M z e₀ t (σ₀ t')) := by
  obtain rfl : m = m₀ := by
    have := Fintype.card_congr (σ.trans σ₀.symm)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  let B := basisOfTopLeSpanOfCardEqFinrank (imageFrame M z e) hspan (by
    rw [finrank_fintype_fun_eq_card, Fintype.card_congr σ])
  let B₀ := basisOfTopLeSpanOfCardEqFinrank (imageFrame M z e₀) hspan₀ (by
    rw [finrank_fintype_fun_eq_card, Fintype.card_congr σ₀])
  have hB : ⇑B = imageFrame M z e := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  have hB₀ : ⇑B₀ = imageFrame M z e₀ := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  have hdeg : ∀ {de : Fin m → ℤ} {e : Fin m → Y → ℝ}, (∀ r y, d y ≠ de r → e r y = 0) →
      ∀ t y, d y ≠ imageDegree dX de t → imageFrame M z e t y = 0 := by
    intro de e he t y hy
    rcases t with x | r | r
    exacts [hM x y hy, he r y hy, hz _ _ (he r) y hy]
  have hdeg₀ : ∀ t y, d y ≠ imageDegree dX de₀ t → B₀ t y = 0 := by
    rw [hB₀]
    exact hdeg he₀
  -- the change to the first frame
  let G : Matrix (X ⊕ Fin m ⊕ Fin m) (X ⊕ Fin m ⊕ Fin m) ℝ :=
    Matrix.of fun t u => B₀.repr (B t) u
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s => G (.inr (.inl r)) (.inr (.inl s))
  have hGM : ∀ x u, G (.inl x) u = (1 : Matrix (X ⊕ Fin m ⊕ Fin m) _ ℝ) (Sum.inl x) u := fun x u => by
    show B₀.repr (B (.inl x)) u = _
    rw [hB, show imageFrame M z e (Sum.inl x) = B₀ (Sum.inl x) by rw [hB₀]; rfl, Basis.repr_self,
      Finsupp.single_apply, Matrix.one_apply]
  have hGz : ∀ r u, G (.inr (.inr r)) u = Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (A r)) u := by
    intro r u
    have h : z (e r) = ∑ s, A r s • B₀ (.inr (.inr s)) := by
      have := congrArg z (B₀.sum_repr (e r))
      rw [← this]
      simp only [Fintype.sum_sum_type, hB₀, imageFrame, Sum.elim_inl, Sum.elim_inr]
      simp only [map_add, map_sum, map_smul, hzM, hzz, smul_zero, Finset.sum_const_zero,
        zero_add, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      show B₀.repr (e r) (.inr (.inl s)) • _ = B₀.repr (B (.inr (.inl r))) (.inr (.inl s)) • _
      rw [hB]
      rfl
    show B₀.repr (B (.inr (.inr r))) u = _
    rw [hB, show imageFrame M z e (.inr (.inr r)) = z (e r) from rfl, h, map_sum]
    simp only [map_smul, Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rcases u with x | s | s <;> simp
  have hGdet : G.det ≠ 0 := by
    have h : G.transpose = B₀.toMatrix B := rfl
    rw [← Matrix.det_transpose, h, ← Basis.det_apply]
    exact (B₀.isUnit_det B).ne_zero
  have hAdet : A.det ≠ 0 := fun h0 => hGdet (by
    obtain ⟨a, ha, haA⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine Matrix.exists_vecMul_eq_zero_iff.1
      ⟨Sum.elim 0 (Sum.elim 0 a), fun h => ha (funext fun r => congrFun h (.inr (.inr r))), ?_⟩
    funext u
    have hu := fun s => congrFun haA s
    simp only [Matrix.vecMul, dotProduct] at hu ⊢
    rcases u with x | s | s <;> simp [Fintype.sum_sum_type, hGz, hu])
  have hGdeg : ∀ t u, G t u ≠ 0 → imageDegree dX de₀ u = imageDegree dX de t := fun t u h =>
    by_contra fun hne => h (repr_eq_zero_of_degree B₀ hdeg₀
      (fun y hy => by rw [hB]; exact hdeg he t y hy) hne)
  obtain ⟨π, hπ⟩ : ∃ π : Fin m ≃ Fin m, ∀ r, de r = de₀ (π r) := by
    rw [Matrix.det_apply] at hAdet
    obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAdet
    refine ⟨π.symm, fun r => by_contra fun hne => hπ ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ (π.symm r)), smul_zero]
    rw [Equiv.apply_symm_apply]
    exact by_contra fun h => hne (hGdeg (.inr (.inl r)) (.inr (.inl _)) h).symm
  refine ⟨⟨π, hπ⟩, ?_⟩
  let τ : X ⊕ Fin m ⊕ Fin m ≃ X ⊕ Fin m ⊕ Fin m := (Equiv.refl X).sumCongr (π.sumCongr π)
  have hτ : ∀ t, imageDegree dX de₀ (τ t) = imageDegree dX de t := by
    rintro (x | r | r) <;> simp [τ, imageDegree, hπ]
  let G' := G.submatrix id τ
  let N₀ : Matrix (X ⊕ Fin m ⊕ Fin m) (X ⊕ Fin m ⊕ Fin m) ℝ :=
    Matrix.of fun t t' => imageFrame M z e₀ t (σ₀ t')
  have hprod : (Matrix.of fun t t' => imageFrame M z e t (σ t')) =
      G' * (N₀.submatrix τ τ).submatrix id (σ.trans (σ₀.symm.trans τ.symm)) := by
    ext t t'
    have h := congrFun (B₀.sum_repr (B t)) (σ t')
    rw [hB] at h
    rw [Matrix.of_apply, ← h]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB₀, Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl fun u _ => show _ = G t u * imageFrame M z e₀ u (σ t')
      by simp [G, hB]) ?_
    refine (τ.sum_comp fun u => G t u * imageFrame M z e₀ u (σ t')).symm.trans
      (Finset.sum_congr rfl fun u _ => ?_)
    simp [G', N₀]
  have hG'deg : ∀ i k, G' i k ≠ 0 → imageDegree dX de k = imageDegree dX de i := fun i k h =>
    (hτ k).symm.trans (hGdeg i (τ k) h)
  have hG'one : parityBerezinian (imageDegree dX de) G' = 1 := by
    let p : Bool → (X ⊕ Fin m ⊕ Fin m) → Prop := fun b t =>
      if b then Even (imageDegree dX de t) else Odd (imageDegree dX de t)
    let A' := A.submatrix id π
    have hpart : ∀ (Q : ℤ → Prop) [DecidablePred Q],
        (G'.submatrix (fun x : {x // Q (imageDegree dX de x)} => x.1) (fun x => x.1)).det =
          (A'.submatrix (fun a : {a // Q (de a)} => a.1) (fun a => a.1)).det *
            (A'.submatrix (fun a : {a // Q (de a - 1)} => a.1) (fun a => a.1)).det := by
      intro Q _
      rw [det_part_lowerTriangular (fun t => Q (imageDegree dX de t)) G' fun x b => by
          show G (.inl x) (τ (.inr b)) = 0
          rw [hGM, Matrix.one_apply, if_neg (by simp [τ])]]
      have h1 : G'.submatrix Sum.inl Sum.inl = (1 : Matrix X X ℝ) := Matrix.ext fun x x' => by
        show G (.inl x) (.inl x') = _
        rw [hGM, Matrix.one_apply, Matrix.one_apply]
        simp
      rw [show (G'.submatrix (fun a : {a // Q (imageDegree dX de (.inl a))} => Sum.inl a.1)
          fun a : {a // Q (imageDegree dX de (.inl a))} => Sum.inl a.1).det = 1 from
        det_part_one (fun a => Q (imageDegree dX de (.inl a))) h1, one_mul]
      refine (det_part_upperTriangular (fun b => Q (imageDegree dX de (.inr b)))
        (G'.submatrix Sum.inr Sum.inr) fun r s => ?_).trans ?_
      · show G (.inr (.inr r)) (τ (.inr (.inl s))) = 0
        rw [hGz]
        simp [τ]
      · refine congrArg₂ (· * ·) rfl (congrArg Matrix.det (Matrix.ext fun r s => ?_))
        show G (.inr (.inr r.1)) (τ (.inr (.inr s.1))) = A r.1 (π s.1)
        rw [hGz]
        simp [τ]
    have hswap : ∀ (p q : Fin m → Prop) [DecidablePred p] [DecidablePred q], (∀ a, p a ↔ q a) →
        (A'.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det =
          (A'.submatrix (fun a : {a // q a} => a.1) (fun a => a.1)).det := fun p q _ _ h =>
      Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight h)
        (A'.submatrix (fun a : {a // q a} => a.1) (fun a => a.1))
    have hne : ((G'.submatrix (fun x : {x // Odd (imageDegree dX de x)} => x.1)
        (fun x => x.1))).det ≠ 0 := by
      have h0 : G'.det ≠ 0 := by
        show (G.submatrix id τ).det ≠ 0
        rw [Matrix.det_permute']
        exact mul_ne_zero (by simp) hGdet
      rw [det_eq_mul_parity (imageDegree dX de) G' fun i k h =>
        by_contra fun hne => h (by rw [hG'deg i k hne])] at h0
      exact right_ne_zero_of_mul h0
    rw [parityBerezinian, hpart Even, ← abs_div, hpart Odd,
      hswap (fun a => Odd (de a)) (fun a => Even (de a - 1)) (fun a => by simp [parity_simps]),
      hswap (fun a => Odd (de a - 1)) (fun a => Even (de a)) (fun a => by simp [parity_simps]),
      mul_comm, div_self, abs_one]
    rw [hpart Odd,
      hswap (fun a => Odd (de a)) (fun a => Even (de a - 1)) (fun a => by simp [parity_simps]),
      hswap (fun a => Odd (de a - 1)) (fun a => Even (de a)) (fun a => by simp [parity_simps])]
      at hne
    exact hne
  rw [hprod, parityBerezinian_mul (fun i k h => by rw [hG'deg i k h]), hG'one, one_mul,
    parityBerezinian_permute_columns _ _ _ fun t => ?_]
  · rw [← parityBerezinian_rename τ (imageDegree dX de₀) N₀]
    exact congrArg (fun f => parityBerezinian f (N₀.submatrix τ τ)) (funext hτ).symm
  · show _ ↔ Even (imageDegree dX de (τ.symm (σ₀.symm (σ t))))
    rw [← hτ (τ.symm _), Equiv.apply_symm_apply, ← hσ₀, Equiv.apply_symm_apply, hσ]

end QuantisationTheory.BVBFV.GluedState

end
