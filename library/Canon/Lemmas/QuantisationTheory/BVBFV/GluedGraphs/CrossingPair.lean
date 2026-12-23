/-
Two contracted forms on a common space multiplied.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.PieceForm

/-!
# The product of two contractions over different spaces

A form on `V × F₁` contracted with vectors of `F₁` and one on `V × F₂` contracted with vectors of
`F₂` give two forms on `V`.  Their product on vectors of `V` is, up to a sign of the degrees, the
product of the two forms on `(F₁ × F₂) × V` on the vectors of `F₁`, of `F₂` and of `V` in this
order.

## Main results

* `QuantisationTheory.BVBFV.apply_append_swap`: two blocks of arguments exchanged.
* `QuantisationTheory.BVBFV.wedgeValue_secondSlot_pair`: **the product of the contractions.**
-/

open Module Manifold Manifold.WedgeAlgebra Function
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeForm wedgeForm_apply wedgeForm_append
  wedgeValue_singleton_apply wedgeValue_congr_cast)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- Two blocks exchanged are the same blocks permuted. -/
theorem append_swap_eq_comp {W : Type*} {p r : ℕ} (a : Fin p → W) (b : Fin r → W) :
    Fin.append b a ∘ Fin.cast (Nat.add_comm p r) =
      Fin.append a b ∘ ⇑((finCongr (Nat.add_comm p r)).trans finAddFlip) := by
  funext i
  obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm r p)).surjective i
  induction j using Fin.addCases <;> simp

/-- An alternating form with two blocks of its arguments exchanged changes by the sign of the
exchange. -/
theorem apply_append_swap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p r : ℕ}
    (Ω : V [⋀^Fin (p + r)]→L[ℝ] ℝ) (a : Fin p → V) (b : Fin r → V) :
    Ω (Fin.append b a ∘ Fin.cast (Nat.add_comm p r)) = (-1) ^ (p * r) * Ω (Fin.append a b) := by
  set π : Equiv.Perm (Fin (p + r)) := (finCongr (Nat.add_comm p r)).trans finAddFlip
  have key : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (θ : W [⋀^Fin (p + r)]→L[ℝ] ℝ) (x : Fin p → W) (y : Fin r → W),
      θ (Fin.append y x ∘ Fin.cast (Nat.add_comm p r)) =
        (Equiv.Perm.sign π : ℤ) • θ (Fin.append x y) := fun θ x y =>
    (congrArg θ (append_swap_eq_comp x y)).trans (θ.toAlternatingMap.map_perm _ π)
  have hdet : ∀ q : ℕ, (Pi.basisFun ℝ (Fin q)).det (fun i => Pi.single i 1) = 1 := fun q => by
    rw [show (fun i => Pi.single i (1 : ℝ)) = ⇑(Pi.basisFun ℝ (Fin q)) from
      funext fun i => (Pi.basisFun_apply ℝ (Fin q) i).symm, Basis.det_self]
  set A : (Fin p → ℝ) [⋀^Fin p]→L[ℝ] ℝ := AngularForm.detForm (Pi.basisFun ℝ (Fin p))
  set B : (Fin r → ℝ) [⋀^Fin r]→L[ℝ] ℝ := AngularForm.detForm (Pi.basisFun ℝ (Fin r))
  set x : Fin p → (Fin r → ℝ) × (Fin p → ℝ) := fun i => (0, Pi.single i 1)
  set y : Fin r → (Fin r → ℝ) × (Fin p → ℝ) := fun j => (Pi.single j 1, 0)
  set fst := ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin p → ℝ)
  set snd := ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin p → ℝ)
  have hone : wedgeAt (B.compContinuousLinearMap fst) (A.compContinuousLinearMap snd)
      (Fin.append y x) = 1 := by
    refine (wedgeAt_fst_snd B A _ _).trans ?_
    simp only [A, B, AngularForm.detForm_apply, hdet, one_mul]
  have hsign : ((Equiv.Perm.sign π : ℤ) : ℝ) = (-1) ^ (p * r) := by
    set θ := wedgeAt (A.compContinuousLinearMap snd) (B.compContinuousLinearMap fst)
    have hcomm : θ (Fin.append y x ∘ Fin.cast (Nat.add_comm p r)) = (-1) ^ (p * r) := by
      refine (wedgeAt_comm _ _ _).trans ?_
      rw [smul_eq_mul]
      refine (congrArg _ ((congrArg _ ?_).trans hone)).trans (mul_one _)
      funext i
      simp
    have hplain : θ (Fin.append x y) * (Equiv.Perm.sign π : ℤ) = (-1) ^ (p * r) := by
      rw [← hcomm, key θ x y, zsmul_eq_mul, mul_comm]
    have hval : θ (Fin.append x y) = 1 := by
      let S : (Fin r → ℝ) × (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) × (Fin r → ℝ) := snd.prod fst
      have hS : θ (Fin.append x y) = wedgeAt (A.compContinuousLinearMap
          (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin r → ℝ))) (B.compContinuousLinearMap
            (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin r → ℝ))) (⇑S ∘ Fin.append x y) := by
        rw [← ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ← wedgeAt_compContinuousLinearMap]
        rfl
      have hframe : ⇑S ∘ Fin.append x y = Fin.append
          (fun i => ((Pi.single i 1 : Fin p → ℝ), (0 : Fin r → ℝ)))
          fun j => ((0 : Fin p → ℝ), (Pi.single j 1 : Fin r → ℝ)) := by
        funext i
        induction i using Fin.addCases <;> simp [S, x, y, fst, snd]
      rw [hS, hframe]
      refine (wedgeAt_fst_snd A B _ _).trans ?_
      simp only [A, B, AngularForm.detForm_apply, hdet, one_mul]
    rwa [hval, one_mul] at hplain
  rw [append_swap_eq_comp, ← hsign, ← zsmul_eq_mul]
  exact Ω.toAlternatingMap.map_perm _ π

section Pair

variable {V F₁ F₂ W₁ W₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup W₁]
  [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] {D₁ D₂ N₁ N₂ r : ℕ}

/-- **The product of two contractions**: the vectors of `V` pass those of both other spaces. -/
theorem wedgeValue_secondSlot_pair (l₁ : List (HomForm W₁)) (l₂ : List (HomForm W₂))
    (h₁ : degreeSum l₁ = D₁ + N₁) (h₂ : degreeSum l₂ = D₂ + N₂) (B₁ : V × F₁ →L[ℝ] W₁)
    (B₂ : V × F₂ →L[ℝ] W₂) (hr : D₁ + D₂ = r) (f : Fin r → V) (w₁ : Fin N₁ → F₁)
    (w₂ : Fin N₂ → F₂) :
    wedgeValue [(⟨D₁, secondSlot (wedgeForm (D₁ + N₁) (l₁.map (·.comp B₁))) w₁⟩ : HomForm V),
        ⟨D₂, secondSlot (wedgeForm (D₂ + N₂) (l₂.map (·.comp B₂))) w₂⟩] f =
      (-1) ^ (N₁ * D₂ + r * (N₁ + N₂)) *
        wedgeValue (l₁.map (·.comp (B₁.comp ((ContinuousLinearMap.snd ℝ (F₁ × F₂) V).prod
            ((ContinuousLinearMap.fst ℝ F₁ F₂).comp (ContinuousLinearMap.fst ℝ (F₁ × F₂) V))))) ++
          l₂.map (·.comp (B₂.comp ((ContinuousLinearMap.snd ℝ (F₁ × F₂) V).prod
            ((ContinuousLinearMap.snd ℝ F₁ F₂).comp (ContinuousLinearMap.fst ℝ (F₁ × F₂) V))))))
          (pairFrame (pairFrame w₁ w₂) f) := by
  subst hr
  set Q₁ := B₁.comp ((ContinuousLinearMap.snd ℝ (F₁ × F₂) V).prod
    ((ContinuousLinearMap.fst ℝ F₁ F₂).comp (ContinuousLinearMap.fst ℝ (F₁ × F₂) V)))
  set Q₂ := B₂.comp ((ContinuousLinearMap.snd ℝ (F₁ × F₂) V).prod
    ((ContinuousLinearMap.snd ℝ F₁ F₂).comp (ContinuousLinearMap.fst ℝ (F₁ × F₂) V)))
  set ω₁ := wedgeForm (D₁ + N₁) (l₁.map (·.comp B₁))
  set ω₂ := wedgeForm (D₂ + N₂) (l₂.map (·.comp B₂))
  set T₁ := ContinuousLinearMap.fst ℝ (V × F₁) F₂
  set T₂ := (ContinuousLinearMap.fst ℝ V F₁).prodMap (ContinuousLinearMap.id ℝ F₂)
  let τ : (F₁ × F₂) × V →L[ℝ] (V × F₁) × F₂ :=
    ((ContinuousLinearMap.snd ℝ (F₁ × F₂) V).prod
      ((ContinuousLinearMap.fst ℝ F₁ F₂).comp (ContinuousLinearMap.fst ℝ (F₁ × F₂) V))).prod
      ((ContinuousLinearMap.snd ℝ F₁ F₂).comp (ContinuousLinearMap.fst ℝ (F₁ × F₂) V))
  have hpair : wedgeValue [(⟨D₁, secondSlot ω₁ w₁⟩ : HomForm V), ⟨D₂, secondSlot ω₂ w₂⟩] f =
      wedgeAt (secondSlot ω₁ w₁) (secondSlot ω₂ w₂) f := by
    have hsingle : ∀ (q : ℕ) (c : V [⋀^Fin q]→L[ℝ] ℝ),
        wedgeForm q [(⟨q, c⟩ : HomForm V)] = c := fun q c =>
      ContinuousAlternatingMap.ext fun x => by rw [wedgeForm_apply, wedgeValue_singleton_apply]
    rw [← wedgeForm_apply, show [(⟨D₁, secondSlot ω₁ w₁⟩ : HomForm V), ⟨D₂, secondSlot ω₂ w₂⟩] =
      [(⟨D₁, secondSlot ω₁ w₁⟩ : HomForm V)] ++ [⟨D₂, secondSlot ω₂ w₂⟩] from rfl,
      wedgeForm_append _ _ (by simp [degreeSum]) (by simp [degreeSum]), hsingle, hsingle]
  set big := l₁.map (·.comp (B₁.comp T₁)) ++ l₂.map (·.comp (B₂.comp T₂)) with hbig
  have hbigmap : l₁.map (·.comp Q₁) ++ l₂.map (·.comp Q₂) = big.map (·.comp τ) := by
    rw [hbig, List.map_append, List.map_map, List.map_map]
    rfl
  have hwedge : wedgeAt (ω₁.compContinuousLinearMap T₁) (ω₂.compContinuousLinearMap T₂) =
      wedgeForm (D₁ + N₁ + (D₂ + N₂)) big := by
    rw [hbig, wedgeForm_append (l₁.map (·.comp (B₁.comp T₁))) (l₂.map (·.comp (B₂.comp T₂)))
      ((_root_.BVBFV.degreeSum_map_compContinuousLinearMap l₁ _).trans h₁)
      ((_root_.BVBFV.degreeSum_map_compContinuousLinearMap l₂ _).trans h₂),
      ← wedgeForm_map_compContinuousLinearMap, ← wedgeForm_map_compContinuousLinearMap,
      List.map_map, List.map_map]
    rfl
  set x : Fin (N₁ + N₂) → (F₁ × F₂) × V := fun i => (pairFrame w₁ w₂ i, 0)
  set y : Fin (D₁ + D₂) → (F₁ × F₂) × V := fun i => (0, f i)
  have hframe : pairFrame (pairFrame f w₁ ∘ Fin.cast (by omega : D₁ + N₁ + D₂ = D₁ + D₂ + N₁)) w₂ ∘
        Fin.cast (by omega : D₁ + N₁ + (D₂ + N₂) = D₁ + N₁ + D₂ + N₂) =
      (⇑τ ∘ Fin.append y x ∘ Fin.cast (Nat.add_comm _ _)) ∘
        Fin.cast (by omega : D₁ + N₁ + (D₂ + N₂) = N₁ + N₂ + (D₁ + D₂)) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j : Fin (D₁ + D₂ + N₁ + N₂),
        i = Fin.cast (by omega) j := ⟨Fin.cast (by omega) i, by simp⟩
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left i =>
        simp only [comp_apply, Fin.cast_cast]
        rw [show Fin.cast _ (Fin.castAdd N₂ (Fin.castAdd N₁ i)) =
            Fin.castAdd N₂ (Fin.cast (by omega : D₁ + D₂ + N₁ = D₁ + N₁ + D₂) (Fin.castAdd N₁ i))
            from Fin.ext rfl,
          show Fin.cast _ (Fin.castAdd N₂ (Fin.castAdd N₁ i)) = Fin.castAdd (N₁ + N₂) i from
            Fin.ext rfl]
        simp [pairFrame, τ, y]
      | right i =>
        simp only [comp_apply, Fin.cast_cast]
        rw [show Fin.cast _ (Fin.castAdd N₂ (Fin.natAdd (D₁ + D₂) i)) =
            Fin.castAdd N₂ (Fin.cast (by omega : D₁ + D₂ + N₁ = D₁ + N₁ + D₂)
              (Fin.natAdd (D₁ + D₂) i)) from Fin.ext rfl,
          show Fin.cast _ (Fin.castAdd N₂ (Fin.natAdd (D₁ + D₂) i)) =
            Fin.natAdd (D₁ + D₂) (Fin.castAdd N₂ i) from Fin.ext rfl]
        simp [pairFrame, τ, x]
    | right i =>
      simp only [comp_apply, Fin.cast_cast]
      rw [show Fin.cast _ (Fin.natAdd (D₁ + D₂ + N₁) i) = Fin.natAdd (D₁ + N₁ + D₂) i from
          Fin.ext (by simp),
        show Fin.cast _ (Fin.natAdd (D₁ + D₂ + N₁) i) = Fin.natAdd (D₁ + D₂) (Fin.natAdd N₁ i) from
          Fin.ext (by simp; omega)]
      simp [pairFrame, τ, x, Prod.zero_eq_mk]
  have hmain : wedgeAt (ω₁.compContinuousLinearMap T₁) (ω₂.compContinuousLinearMap T₂)
      (pairFrame (pairFrame f w₁ ∘ Fin.cast (by omega : D₁ + N₁ + D₂ = D₁ + D₂ + N₁)) w₂ ∘
        Fin.cast (by omega : D₁ + N₁ + (D₂ + N₂) = D₁ + N₁ + D₂ + N₂)) =
      (-1) ^ ((N₁ + N₂) * (D₁ + D₂)) *
        wedgeValue (big.map (·.comp τ)) (pairFrame (pairFrame w₁ w₂) f) := by
    rw [hwedge, hframe, wedgeForm_apply, ← wedgeValue_congr_cast,
      ← _root_.BVBFV.wedgeValue_map_comp, ← wedgeForm_apply, apply_append_swap, wedgeForm_apply]
    rfl
  rw [hpair, hbigmap]
  have h := wedgeAt_pair_secondSlot ω₁ ω₂ f w₁ w₂
  rw [hmain] at h
  rw [pow_add, mul_assoc, mul_comm (D₁ + D₂) (N₁ + N₂), h, ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨_, rfl⟩, one_mul]

end Pair

end QuantisationTheory.BVBFV
