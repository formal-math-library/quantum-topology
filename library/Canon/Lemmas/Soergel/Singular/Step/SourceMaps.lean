import Canon.Lemmas.Soergel.Singular.Step.SourceRing
import Canon.Lemmas.Soergel.Singular.Step.SquareResidue

/-!
# The differentials of two crossings in a row on the rings of the step

On products of elements of the two crossings the maps `zeroDown`, `oneDown`, `zeroUp`, `oneUp` are
the map of the first crossing on the first factor, and `stepVertical` and `stepQuot` the map of
the second crossing on the second.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.zeroDown_toStep`, `oneDown_toStep`, `zeroUp_toStep`, `oneUp_toStep`.
* `Soergel.Singular.stepVertical_toStep`, `stepQuot_toStep`.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.Singular

variable {k : Type} [CommRing k] {a b c i i' j j' : ℕ}

/-- The maps of a crossing with the values of the variables. -/
theorem squareDown_leftValue (ha : i < a) (hb : i < b) (x : Fin a ⊕ Fin b)
    (q : SquareRing k a b (i + 1)) :
    squareDown k ha hb (leftValue k a b (i + 1) x * q) =
      leftValue k a b i x * squareDown k ha hb q := by
  rw [← mk_freeLeftValue]
  exact squareDown_mul k ha hb (downClass_mul_leftValue k ha x) q

theorem squareDown_rightValue (ha : i < a) (hb : i < b) (x : Fin b ⊕ Fin a)
    (q : SquareRing k a b (i + 1)) :
    squareDown k ha hb (rightValue k a b (i + 1) x * q) =
      rightValue k a b i x * squareDown k ha hb q := by
  rw [← mk_freeRightValue]
  exact squareDown_mul k ha hb (downClass_mul_rightValue k hb x) q

/-- The right values and the single left root generate a term of a crossing with colour one. -/
theorem adjoin_rightValues_beta (hj : j ≤ a) (hj₁ : j ≤ 1) :
    Algebra.adjoin k (Set.range (rightValue k a 1 j) ∪ {leftValue k a 1 j (.inr 0)}) = ⊤ := by
  refine top_unique ((Base.adjoin_strandValues (k := k) hj hj₁).symm.le.trans
    (Algebra.adjoin_le ?_))
  set V := Algebra.adjoin k (Set.range (rightValue k a 1 j) ∪ {leftValue k a 1 j (.inr 0)})
  have hr : ∀ y, rightValue k a 1 j y ∈ V := fun y => Algebra.subset_adjoin (.inl ⟨y, rfl⟩)
  have hβ : leftValue k a 1 j (.inr 0) ∈ V := Algebra.subset_adjoin (.inr rfl)
  have hlin : ∀ z : SquareRing k a 1 j, z ∈ V → X + C z ∈ coeffsIn k V := fun z hz =>
    Base.monicOf_one (fun _ : Fin 1 => z) ▸ monicOf_mem_coeffsIn k fun _ => hz
  have hR : Base.rightBlock k a j ∈ coeffsIn k V := monicOf_mem_coeffsIn k fun r => hr (.inr r)
  have hm : (X + C (leftValue k a 1 j (.inr 0))).Monic := monic_X_add_C _
  have hL : Base.leftBlock k a j ∈ coeffsIn k V := by
    have h := divByMonic_mem_coeffsIn k (mul_mem (hlin _ (hr (.inl 0))) hR) (hlin _ hβ) hm
    rwa [← Base.strand_relation hj hj₁, mul_comm (Base.leftBlock k a j),
      mul_divByMonic_left hm] at h
  rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
  · rcases y with s | s
    · have h := (mem_coeffsIn k).mp hL (s : ℕ)
      rwa [Base.leftBlock, coeff_monicOf_fin] at h
    · rw [Subsingleton.elim s 0]; exact hβ
  · exact hr y

/-- A rule for an element is one for its negative. -/
theorem map_neg_mul {S T : Type*} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (F : S →ₗ[k] T) {u : S} {u' : T} (h : ∀ t, F (u * t) = u' * F t) (t : S) :
    F (-u * t) = -u' * F t := by
  rw [neg_mul, map_neg, h, neg_mul]

section Transfer

variable {r : MvPolynomial (StepGen a c i) k} {r' : MvPolynomial (StepGen a c i') k}
  {Y A C' D : (StepRing k a c i r)[X]} {Y' A' C'' D' : (StepRing k a c i' r')[X]}
  (h : IsSquare a 1 j Y A (X - C (stepBeta r)) C' D)
  (hA : Y * A = stepPoly r .rightSecond) (hC : Y * C' = X - C (stepGamma r))
  (h' : IsSquare a 1 j Y' A' (X - C (stepBeta r')) C'' D')
  (hA' : Y' * A' = stepPoly r' .rightSecond) (hC' : Y' * C'' = X - C (stepGamma r'))
  (F : StepRing k a c i r →ₗ[k] StepRing k a c i' r')
  (hs : ∀ x t, F (stepScalar r D x * t) = stepScalar r' D' x * F t)
  (hβ : ∀ t, F (stepBeta r * t) = stepBeta r' * F t)

theorem hom_rightValue_inr (s : Fin a) : h.hom k (rightValue k a 1 j (.inr s)) = D.coeff s := by
  show (h.hom k).toRingHom _ = _
  rw [rightValue, map_leftImage, h.map_hom.2.2.2.2]
  rfl

theorem hom_leftValue_inr :
    h.hom k (leftValue k a 1 j (.inr 0)) = -stepBeta r := by
  show (h.hom k).toRingHom _ = _
  rw [leftValue, map_leftImage, h.map_hom.2.2.1]
  simp [leftImage]

include hC hC' hs hβ in
theorem map_hom_mul (hj : j ≤ a) (hj₁ : j ≤ 1) (q : SquareRing k a 1 j) :
    ∀ t, F (h.hom k q * t) = h'.hom k q * F t := by
  have hq : q ∈ Algebra.adjoin k
      (Set.range (rightValue k a 1 j) ∪ {leftValue k a 1 j (.inr 0)}) := by
    rw [adjoin_rightValues_beta hj hj₁]; exact Algebra.mem_top
  induction hq using Algebra.adjoin_induction with
  | mem v hv =>
    intro t
    rcases hv with ⟨y, rfl⟩ | rfl
    · rcases y with s | s
      · rw [Subsingleton.elim s 0, hom_rightValue_inl h hC, hom_rightValue_inl h' hC']
        exact map_neg_mul F (hs (.inr (.inr (.inr ())))) t
      · rw [hom_rightValue_inr h, hom_rightValue_inr h']
        exact hs (.inr (.inr (.inl s))) t
    · rw [hom_leftValue_inr h, hom_leftValue_inr h']
      exact map_neg_mul F hβ t
  | algebraMap x =>
    intro t
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | add u v _ _ hu hv => intro t; rw [map_add, map_add, add_mul, map_add, hu, hv, add_mul]
  | mul u v _ _ hu hv =>
    intro t
    rw [map_mul (h.hom k), map_mul (h'.hom k), mul_assoc, hu, hv, mul_assoc]

include hC hC' hs hβ in
theorem map_secondValue_mul (hj : j ≤ a) (hj₁ : j ≤ 1)
    (y : SquareRing k a 1 j ⊗[k] MvPolynomial (Fin c) k) :
    ∀ t, F (secondValue h y * t) = secondValue h' y * F t := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul q p =>
    induction p using MvPolynomial.induction_on generalizing q with
    | C x =>
      intro t
      have e : q ⊗ₜ[k] MvPolynomial.C x = (x • q) ⊗ₜ[k] (1 : MvPolynomial (Fin c) k) := by
        rw [TensorProduct.smul_tmul, MvPolynomial.smul_eq_C_mul,
          mul_one]
      rw [e, secondValue_tmul_one, secondValue_tmul_one]
      exact map_hom_mul h hC h' hC' F hs hβ hj hj₁ _ t
    | add u v hu hv =>
      intro t
      rw [TensorProduct.tmul_add, map_add, map_add, add_mul, map_add, hu, hv, add_mul]
    | mul_X p s hp =>
      intro t
      rw [show q ⊗ₜ[k] (p * MvPolynomial.X s) =
          (q ⊗ₜ[k] p) * ((1 : SquareRing k a 1 j) ⊗ₜ[k] MvPolynomial.X s) by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one],
        map_mul (secondValue h), map_mul (secondValue h'), secondValue_one_tmul_X,
        secondValue_one_tmul_X, mul_assoc, hp, mul_assoc]
      exact congrArg (_ * ·) (hs (.inr (.inl s)) t)
  | add u v hu hv => intro t; rw [map_add, map_add, add_mul, map_add, hu, hv, add_mul]

include hC hC' hs hβ in
/-- A map over both ends that extends a map of the first crossing is that map on the first
factor. -/
theorem map_toStep_first (hj : j ≤ a) (hj₁ : j ≤ 1)
    (f : SquareRing k a c i →ₗ[k] SquareRing k a c i')
    (hf : ∀ u, F (stepIncl r u) = stepIncl r' (f u))
    (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 j ⊗[k] MvPolynomial (Fin c) k) :
    F (toStep h hA (Balanced.left _ _ x * Balanced.right _ _ y)) =
      toStep h' hA' (Balanced.left _ _ (TensorProduct.map f LinearMap.id x) *
        Balanced.right _ _ y) := by
  rw [map_mul (toStep h hA), map_mul (toStep h' hA'), toStep, toStep, Balanced.lift_left,
    Balanced.lift_left,
    Balanced.lift_right, Balanced.lift_right, mul_comm,
    map_secondValue_mul h hC h' hC' F hs hβ hj hj₁ y, mul_comm]
  refine congrArg (· * _) ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u p =>
    induction p using MvPolynomial.induction_on generalizing u with
    | C z =>
      have e : ∀ (n : ℕ) (w : SquareRing k a c n),
          w ⊗ₜ[k] MvPolynomial.C z = (z • w) ⊗ₜ[k] (1 : MvPolynomial (Fin 1) k) := fun n w => by
        rw [TensorProduct.smul_tmul, MvPolynomial.smul_eq_C_mul,
          mul_one]
      rw [TensorProduct.map_tmul, LinearMap.id_apply, e, e, firstValue_tmul_one,
        firstValue_tmul_one, map_smul, map_smul, map_smul, hf]
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
    | mul_X p s hp =>
      have e : ∀ (n : ℕ) (w : SquareRing k a c n), w ⊗ₜ[k] (p * MvPolynomial.X s) =
          ((1 : SquareRing k a c n) ⊗ₜ[k] MvPolynomial.X s) * (w ⊗ₜ[k] p) := fun n w => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm p]
      rw [TensorProduct.map_tmul, LinearMap.id_apply, e, e, map_mul (firstValue r),
        map_mul (firstValue r'), firstValue_one_tmul_X, firstValue_one_tmul_X]
      refine (map_neg_mul F hβ _).trans (congrArg (-stepBeta r' * ·) ?_)
      rw [hp, TensorProduct.map_tmul, LinearMap.id_apply]
  | add u v hu hv => simp only [map_add, hu, hv]

end Transfer

section Second

variable {r r' : MvPolynomial (StepGen a c i) k}
  {Y A C' D : (StepRing k a c i r)[X]} {Y' A' C'' D' : (StepRing k a c i r')[X]}
  (h : IsSquare a 1 j Y A (X - C (stepBeta r)) C' D)
  (hA : Y * A = stepPoly r .rightSecond) (hC : Y * C' = X - C (stepGamma r))
  (h' : IsSquare a 1 j' Y' A' (X - C (stepBeta r')) C'' D')
  (hA' : Y' * A' = stepPoly r' .rightSecond) (hC' : Y' * C'' = X - C (stepGamma r'))
  (F : StepRing k a c i r →ₗ[k] StepRing k a c i r')
  (hs : ∀ x t, F (stepScalar r D x * t) = stepScalar r' D' x * F t)
  (hβ : ∀ t, F (stepBeta r * t) = stepBeta r' * F t)
  (hincl : ∀ u t, F (stepIncl r u * t) = stepIncl r' u * F t)

theorem hom_leftValue_inl (hA : Y * A = stepPoly r .rightSecond) (s : Fin a) :
    h.hom k (leftValue k a 1 j (.inl s)) = stepIncl r (rightValue k a c i (.inr s)) := by
  show (h.hom k).toRingHom _ = (stepIncl r).toRingHom _
  rw [leftValue, rightValue, map_leftImage, map_leftImage, h.map_hom.1, h.map_hom.2.1]
  simp only [leftImage, Sum.elim_inl, Sum.elim_inr, hA]
  rfl

include hβ hincl in
theorem map_firstValue_mul (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k) :
    ∀ t, F (firstValue r x * t) = firstValue r' x * F t := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u p =>
    induction p using MvPolynomial.induction_on generalizing u with
    | C z =>
      intro t
      have e : u ⊗ₜ[k] MvPolynomial.C z = (z • u) ⊗ₜ[k] (1 : MvPolynomial (Fin 1) k) := by
        rw [TensorProduct.smul_tmul, MvPolynomial.smul_eq_C_mul,
          mul_one]
      rw [e, firstValue_tmul_one, firstValue_tmul_one, hincl]
    | add p q hp hq =>
      intro t
      rw [TensorProduct.tmul_add, map_add, map_add, add_mul, map_add, hp, hq, add_mul]
    | mul_X p s hp =>
      intro t
      rw [show u ⊗ₜ[k] (p * MvPolynomial.X s) =
          ((1 : SquareRing k a c i) ⊗ₜ[k] MvPolynomial.X s) * (u ⊗ₜ[k] p) by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm p],
        map_mul (firstValue r), map_mul (firstValue r'), firstValue_one_tmul_X,
        firstValue_one_tmul_X, mul_assoc, mul_assoc]
      exact (map_neg_mul F hβ _).trans (congrArg (_ * ·) (hp u t))
  | add u v hu hv => intro t; rw [map_add, map_add, add_mul, map_add, hu, hv, add_mul]

include hA hA' hC hC' hs hβ hincl in
/-- A map over both ends that extends a map of the second crossing is that map on the second
factor. -/
theorem map_toStep_second (hj : j ≤ a) (hj₁ : j ≤ 1)
    (g : SquareRing k a 1 j →ₗ[k] SquareRing k a 1 j')
    (hgl : ∀ y q, g (leftValue k a 1 j y * q) = leftValue k a 1 j' y * g q)
    (hgr : ∀ y q, g (rightValue k a 1 j y * q) = rightValue k a 1 j' y * g q)
    (h1 : F 1 = h'.hom k (g 1))
    (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 j ⊗[k] MvPolynomial (Fin c) k) :
    F (toStep h hA (Balanced.left _ _ x * Balanced.right _ _ y)) =
      toStep h' hA' (Balanced.left _ _ x *
        Balanced.right _ _ (TensorProduct.map g LinearMap.id y)) := by
  rw [map_mul (toStep h hA), map_mul (toStep h' hA'), toStep, toStep, Balanced.lift_left,
    Balanced.lift_left,
    Balanced.lift_right, Balanced.lift_right, map_firstValue_mul F hβ hincl x]
  refine congrArg (_ * ·) ?_
  have hq : ∀ q, F (h.hom k q) = h'.hom k (g q) := fun q => by
    have hqa : q ∈ Algebra.adjoin k
        (Set.range (leftValue k a 1 j) ∪ Set.range (rightValue k a 1 j)) := by
      rw [Base.adjoin_strandValues hj hj₁]; exact Algebra.mem_top
    suffices ∀ w, F (h.hom k w) = h'.hom k (g w) → F (h.hom k (q * w)) = h'.hom k (g (q * w)) by
      simpa using this 1 (by rw [map_one, h1])
    induction hqa using Algebra.adjoin_induction with
    | mem v hv =>
      intro w hw
      rw [map_mul (h.hom k)]
      rcases hv with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · rw [hgl, map_mul (h'.hom k), ← hw]
        rcases v with s | s
        · rw [hom_leftValue_inl h hA, hom_leftValue_inl h' hA']
          exact hincl _ _
        · rw [Subsingleton.elim s 0, hom_leftValue_inr h, hom_leftValue_inr h']
          exact map_neg_mul F hβ _
      · rw [hgr, map_mul (h'.hom k), ← hw]
        rcases v with s | s
        · rw [Subsingleton.elim s 0, hom_rightValue_inl h hC, hom_rightValue_inl h' hC']
          exact map_neg_mul F (hs (.inr (.inr (.inr ())))) _
        · rw [hom_rightValue_inr h, hom_rightValue_inr h']
          exact hs (.inr (.inr (.inl s))) _
    | algebraMap z =>
      intro w hw
      rw [← Algebra.smul_def, map_smul, map_smul, map_smul, map_smul, hw]
    | add u v _ _ hu hv =>
      intro w hw
      rw [add_mul, map_add, map_add, map_add, map_add, hu w hw, hv w hw]
    | mul u v _ _ hu hv => intro w hw; rw [mul_assoc]; exact hu _ (hv w hw)
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul q p =>
    induction p using MvPolynomial.induction_on generalizing q with
    | C z =>
      have e : ∀ (n : ℕ) (w : SquareRing k a 1 n),
          w ⊗ₜ[k] MvPolynomial.C z = (z • w) ⊗ₜ[k] (1 : MvPolynomial (Fin c) k) := fun n w => by
        rw [TensorProduct.smul_tmul, MvPolynomial.smul_eq_C_mul,
          mul_one]
      rw [TensorProduct.map_tmul, LinearMap.id_apply, e, e, secondValue_tmul_one,
        secondValue_tmul_one, map_smul, map_smul, map_smul, hq]
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | mul_X p s hp =>
      have e : ∀ (n : ℕ) (w : SquareRing k a 1 n), w ⊗ₜ[k] (p * MvPolynomial.X s) =
          ((1 : SquareRing k a 1 n) ⊗ₜ[k] MvPolynomial.X s) * (w ⊗ₜ[k] p) := fun n w => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm p]
      rw [TensorProduct.map_tmul, LinearMap.id_apply, e, e, map_mul (secondValue h),
        map_mul (secondValue h'), secondValue_one_tmul_X, secondValue_one_tmul_X]
      refine (hs (.inr (.inl s)) _).trans (congrArg (_ * ·) ?_)
      rw [hp, TensorProduct.map_tmul, LinearMap.id_apply]
  | add u v hu hv => simp only [map_add, hu, hv]

end Second

/-! ### The six maps -/

variable {k : Type} [CommRing k]

theorem zeroHom_stepIncl {U : Type*} [CommRing U] [Algebra k U] (H : SquareRing k a c i →ₐ[k] U)
    (β γ : U) (h) (u : SquareRing k a c i) : zeroHom H β γ h (stepIncl _ u) = H u := by
  unfold zeroHom
  rw [← AlgHom.comp_apply, stepHom_comp_stepIncl]

theorem oneHom_stepIncl {U : Type*} [CommRing U] [Algebra k U] (H : SquareRing k a c i →ₐ[k] U)
    (β γ : U) (h) (u : SquareRing k a c i) : oneHom H β γ h (stepIncl _ u) = H u := by
  unfold oneHom
  rw [← AlgHom.comp_apply, stepHom_comp_stepIncl]

theorem zeroDown_beta (ha : i < a) (hc : i < c) (t : StepZero k a c (i + 1)) :
    zeroDown ha hc (stepBeta _ * t) = stepBeta _ * zeroDown ha hc t :=
  residueMap_mul (t := stepBeta _) _ (zeroHom_beta _ _ _ _) t

theorem oneDown_beta (ha : i < a) (hc : i < c) (t : StepOne k a c (i + 1)) :
    oneDown ha hc (stepBeta _ * t) = stepBeta _ * oneDown ha hc t :=
  residueMap_mul (t := stepBeta _) _ (oneHom_beta _ _ _ _) t

theorem zeroUp_beta (ha : i < a) (hc : i < c) (t : StepZero k a c i) :
    zeroUp ha hc (stepBeta _ * t) = stepBeta _ * zeroUp ha hc t :=
  residueMap_mul (t := stepBeta _) _ (zeroHom_beta _ _ _ _) t

theorem oneUp_beta (ha : i < a) (hc : i < c) (t : StepOne k a c i) :
    oneUp ha hc (stepBeta _ * t) = stepBeta _ * oneUp ha hc t :=
  residueMap_mul (t := stepBeta _) _ (oneHom_beta _ _ _ _) t

theorem zeroDown_stepIncl (ha : i < a) (hc : i < c) (u : SquareRing k a c (i + 1)) :
    zeroDown ha hc (stepIncl _ u) = stepIncl _ (squareDown k ha hc u) :=
  residueMap_downHom (stepIncl (zeroRel k a c i)) ha hc _ _ (stepHom_comp_stepIncl _ _ _ _ _) u

theorem oneDown_stepIncl (ha : i < a) (hc : i < c) (u : SquareRing k a c (i + 1)) :
    oneDown ha hc (stepIncl _ u) = stepIncl _ (squareDown k ha hc u) :=
  residueMap_downHom (stepIncl (oneRel k a c i)) ha hc _ _ (stepHom_comp_stepIncl _ _ _ _ _) u

theorem zeroUp_stepIncl (ha : i < a) (hc : i < c) (u : SquareRing k a c i) :
    zeroUp ha hc (stepIncl _ u) = stepIncl _ (squareUp k ha hc u) :=
  residueMap_upHom (stepIncl (zeroRel k a c (i + 1))) ha hc _ _
    (stepHom_comp_stepIncl _ _ _ _ _) u

theorem oneUp_stepIncl (ha : i < a) (hc : i < c) (u : SquareRing k a c i) :
    oneUp ha hc (stepIncl _ u) = stepIncl _ (squareUp k ha hc u) :=
  residueMap_upHom (stepIncl (oneRel k a c (i + 1))) ha hc _ _
    (stepHom_comp_stepIncl _ _ _ _ _) u

/-- `zeroDown` is the map of the first crossing. -/
theorem zeroDown_toStep (ha : i < a) (hc : i < c)
    (x : SquareRing k a c (i + 1) ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 0 ⊗[k] MvPolynomial (Fin c) k) :
    zeroDown ha hc (zeroSourceEquiv k a c (i + 1) (Balanced.left _ _ x * Balanced.right _ _ y)) =
      zeroSourceEquiv k a c i (Balanced.left _ _
        (TensorProduct.map (squareDown k ha hc) LinearMap.id x) * Balanced.right _ _ y) :=
  map_toStep_first (isSquare_secondZero k a c _) (one_mul _) (one_mul _)
    (isSquare_secondZero k a c _) (one_mul _) (one_mul _) (zeroDown ha hc)
    (zeroDown_scalar ha hc) (zeroDown_beta ha hc) (Nat.zero_le a) (Nat.zero_le 1) _
    (zeroDown_stepIncl ha hc) x y

/-- `oneDown` is the map of the first crossing. -/
theorem oneDown_toStep (ha : i < a) (hc : i < c) (ha₀ : 0 < a)
    (x : SquareRing k a c (i + 1) ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 1 ⊗[k] MvPolynomial (Fin c) k) :
    oneDown ha hc (oneSourceEquiv k a c (i + 1) ha₀
        (Balanced.left _ _ x * Balanced.right _ _ y)) =
      oneSourceEquiv k a c i ha₀ (Balanced.left _ _
        (TensorProduct.map (squareDown k ha hc) LinearMap.id x) * Balanced.right _ _ y) :=
  map_toStep_first (isSquare_secondOne k a c _ ha₀) (X_sub_C_mul_oneE k a c _) (mul_one _)
    (isSquare_secondOne k a c _ ha₀) (X_sub_C_mul_oneE k a c _) (mul_one _) (oneDown ha hc)
    (oneDown_scalar ha hc) (oneDown_beta ha hc) ha₀ le_rfl _ (oneDown_stepIncl ha hc) x y

/-- `zeroUp` is the map of the first crossing. -/
theorem zeroUp_toStep (ha : i < a) (hc : i < c)
    (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 0 ⊗[k] MvPolynomial (Fin c) k) :
    zeroUp ha hc (zeroSourceEquiv k a c i (Balanced.left _ _ x * Balanced.right _ _ y)) =
      zeroSourceEquiv k a c (i + 1) (Balanced.left _ _
        (TensorProduct.map (squareUp k ha hc) LinearMap.id x) * Balanced.right _ _ y) :=
  map_toStep_first (isSquare_secondZero k a c _) (one_mul _) (one_mul _)
    (isSquare_secondZero k a c _) (one_mul _) (one_mul _) (zeroUp ha hc)
    (zeroUp_scalar ha hc) (zeroUp_beta ha hc) (Nat.zero_le a) (Nat.zero_le 1) _
    (zeroUp_stepIncl ha hc) x y

/-- `oneUp` is the map of the first crossing. -/
theorem oneUp_toStep (ha : i < a) (hc : i < c) (ha₀ : 0 < a)
    (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 1 ⊗[k] MvPolynomial (Fin c) k) :
    oneUp ha hc (oneSourceEquiv k a c i ha₀ (Balanced.left _ _ x * Balanced.right _ _ y)) =
      oneSourceEquiv k a c (i + 1) ha₀ (Balanced.left _ _
        (TensorProduct.map (squareUp k ha hc) LinearMap.id x) * Balanced.right _ _ y) :=
  map_toStep_first (isSquare_secondOne k a c _ ha₀) (X_sub_C_mul_oneE k a c _) (mul_one _)
    (isSquare_secondOne k a c _ ha₀) (X_sub_C_mul_oneE k a c _) (mul_one _) (oneUp ha hc)
    (oneUp_scalar ha hc) (oneUp_beta ha hc) ha₀ le_rfl _ (oneUp_stepIncl ha hc) x y

theorem stepVertical_beta (t : StepOne k a c i) :
    stepVertical (stepBeta _ * t) = stepBeta _ * stepVertical t :=
  classMap_mul _ (oneHom_beta _ _ _ _) t

theorem stepVertical_stepIncl (u : SquareRing k a c i) (t : StepOne k a c i) :
    stepVertical (stepIncl _ u * t) = stepIncl _ u * stepVertical t := by
  refine classMap_mul _ ?_ t
  exact oneHom_stepIncl _ _ _ _ u

theorem stepVertical_one :
    stepVertical (1 : StepOne k a c i) = stepGamma _ - stepBeta _ :=
  (classMap_eq_of_mk _ (u := 1) ((map_one _).trans (map_one _).symm)).trans (mul_one _)

/-- `stepVertical` is the map of a positive second crossing. -/
theorem stepVertical_toStep (ha₀ : 0 < a)
    (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 1 ⊗[k] MvPolynomial (Fin c) k) :
    stepVertical (oneSourceEquiv k a c i ha₀ (Balanced.left _ _ x * Balanced.right _ _ y)) =
      zeroSourceEquiv k a c i (Balanced.left _ _ x * Balanced.right _ _
        (TensorProduct.map (squareDown k (i := 0) ha₀ one_pos) LinearMap.id y)) :=
  map_toStep_second (isSquare_secondOne k a c i ha₀) (X_sub_C_mul_oneE k a c i) (mul_one _)
    (isSquare_secondZero k a c i) (one_mul _) (one_mul _) stepVertical stepVertical_scalar
    stepVertical_beta stepVertical_stepIncl ha₀ le_rfl _ (squareDown_leftValue ha₀ one_pos)
    (squareDown_rightValue ha₀ one_pos) (by
      rw [stepVertical_one, Base.squareDown_one ha₀, map_sub, hom_leftValue_inr,
        hom_rightValue_inl _ (one_mul _)]
      ring) x y

/-- `stepQuot` is the map of a negative second crossing. -/
theorem stepQuot_toStep (ha₀ : 0 < a)
    (x : SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k)
    (y : SquareRing k a 1 0 ⊗[k] MvPolynomial (Fin c) k) :
    stepQuot (zeroSourceEquiv k a c i (Balanced.left _ _ x * Balanced.right _ _ y)) =
      oneSourceEquiv k a c i ha₀ (Balanced.left _ _ x * Balanced.right _ _
        (TensorProduct.map (squareUp k (i := 0) ha₀ one_pos) LinearMap.id y)) :=
  map_toStep_second (isSquare_secondZero k a c i) (one_mul _) (one_mul _)
    (isSquare_secondOne k a c i ha₀) (X_sub_C_mul_oneE k a c i) (mul_one _)
    stepQuot.toLinearMap stepQuot_scalar_mul
    (fun t => by
      show stepQuot (stepBeta _ * t) = stepBeta _ * stepQuot t
      rw [map_mul]
      exact congrArg (· * _) (zeroHom_beta _ _ _ _))
    (fun u t => by
      show stepQuot (stepIncl _ u * t) = stepIncl _ u * stepQuot t
      rw [map_mul]
      exact congrArg (· * _) (zeroHom_stepIncl _ _ _ _ u))
    (Nat.zero_le a) (Nat.zero_le 1) _
    (fun y q => squareUp_mul k ha₀ one_pos (upHom_leftValue k ha₀ one_pos y) q)
    (fun y q => squareUp_mul k ha₀ one_pos (upHom_rightValue k ha₀ one_pos y) q)
    (by
      show stepQuot 1 = _
      rw [map_one, Base.squareUp_one ha₀, map_one]) x y

end Soergel.Singular
