import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.StateModel

/-!
# Models of states at inverse letters

At an inverse letter the two arcs carry `B{1}` in place of `B{-1}`, and the unit map into `B_m ⊗ B`
is multiplication by the difference of the corners above left and below right. So a letter of
either sign in front of a state has a model, and the differential carries it as expected.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.Lemmas.LinkHomology.StateModel

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {n : ℕ} {τ : Type} {B : GradedBimodule ℚ n} {top bottom : Fin n → τ} {N : ℕ}
  {column : Fin N → MvPolynomial τ ℚ} {offset : ℤ}

/-- A model of `B{a}` as one of `B{c}`. -/
def reshift {a : ℤ} (M : StateModel τ (B.shift a) top bottom N column offset) (c : ℤ) :
    StateModel τ (B.shift c) top bottom N column (offset + c - a) where
  proj := M.proj
  proj_top := M.proj_top
  proj_bottom := M.proj_bottom
  proj_eq_zero_iff := M.proj_eq_zero_iff
  surjective := M.surjective
  isRegular := M.isRegular
  proj_monomial_mem e := by
    have h : M.proj (monomial e 1) ∈ B.grading (offset + 2 * (e.degree : ℤ) - a) :=
      M.proj_monomial_mem e
    show M.proj (monomial e 1) ∈ B.grading (offset + c - a + 2 * (e.degree : ℤ) - c)
    convert h using 2
    ring

variable (M : StateModel τ B top bottom N column offset) (m : Fin (n - 1))

/-- The model of `B{1}` at two arcs. -/
def inverseArcs : StateModel (Option (Option τ)) (B.shift 1) (newTop top m)
    (fun p => some (some (bottom p))) (N + 1 + 1) (stepColumn false top column m) (offset + 1) :=
  ((M.arcs m).reshift 1).copy (by ring)

/-- The unit map carries the model at `R` to the multiples of `x₁ - x₃` in the model at `B`. -/
lemma soergelUnitMap_inverseArcs (u : MvPolynomial (Option (Option τ)) ℚ) :
    (soergelUnitMap B m).toLinearMap ((M.inverseArcs m).proj u) =
      (M.wide m).proj ((X (some none) - X (some (some (top (BraidGroup.right m))))) * u) := by
  induction u using newVariables_induction with
  | hp a i j =>
    show coevaluation (M := B) m (M.proj (rename (arcTarget top m) _)) = M.wideProj m _
    have hpow : ∀ (p : Fin n) (k : ℕ) (v : MvPolynomial τ ℚ),
        M.proj (X (top p) ^ k * v) = (X p : SoergelRing ℚ n) ^ k • M.proj v := by
      intro p k
      induction k with
      | zero => simp
      | succ k ih => intro v; rw [pow_succ', mul_assoc, M.proj_top, ih, pow_succ', mul_smul]
    have hX : (X (some (some (top (BraidGroup.right m)))) : MvPolynomial (Option (Option τ)) ℚ) =
        oldPolys (X (top (BraidGroup.right m))) :=
      (rename_X (R := ℚ) (fun v : τ => (some (some v) : Option (Option τ))) _).symm
    rw [hX, show (X (some none) - oldPolys (X (top (BraidGroup.right m)))) *
        (oldPolys a * X (some none) ^ i * X none ^ j) =
      oldPolys a * X (some none) ^ (i + 1) * X none ^ j -
        oldPolys (X (top (BraidGroup.right m)) * a) * X (some none) ^ i * X none ^ j by
      rw [map_mul]; ring]
    rw [map_sub, wideProj_apply, wideProj_apply, M.proj_top]
    simp only [map_mul, map_pow, rename_X, oldPolys, rename_rename]
    rw [show arcTarget top m ∘ (fun v : τ => (some (some v) : Option (Option τ))) = id from rfl,
      rename_id_apply]
    show coevaluation (M := B) m (M.proj (a * X (top _) ^ i * X (top _) ^ j)) = _
    rw [mul_assoc, mul_comm a, mul_assoc, hpow, hpow, ← mul_smul, ← mul_coevaluation, coevaluation,
      smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one]
    congr 2
    rw [pow_succ]
    ring
  | hadd u v hu hv => rw [map_add, map_add, mul_add, map_add, hu, hv]

/-- A map that multiplies the projections by `c` times `d` does so with one more letter at `B`. -/
lemma soergelTensorMap_wide_mul {B' : GradedBimodule ℚ n} {column' : Fin N → MvPolynomial τ ℚ}
    {offset' : ℤ} (M' : StateModel τ B' top bottom N column' offset') (f : B ⟶ B') (c : ℤ)
    (d : MvPolynomial τ ℚ) (hf : ∀ a, f.toLinearMap (M.proj a) = c • M'.proj (d * a))
    (u : MvPolynomial (Option (Option τ)) ℚ) :
    (soergelTensorMap m f).toLinearMap ((M.wide m).proj u) =
      c • (M'.wide m).proj (oldPolys d * u) := by
  induction u using newVariables_induction with
  | hp a i j =>
    show (soergelTensorMap m f).toLinearMap (M.wideProj m _) = c • M'.wideProj m _
    rw [show oldPolys d * (oldPolys a * X (some none) ^ i * X none ^ j) =
        oldPolys (d * a) * X (some none) ^ i * X none ^ j by rw [map_mul]; ring,
      wideProj_apply, wideProj_apply, soergelTensorMap_pureTensor, hf]
    exact (map_zsmul (AddMonoidHom.mk' (pureTensor B' m _) (pureTensor_add_right _)) c _)
  | hadd u v hu hv => simp only [map_add, mul_add, hu, hv, smul_add]

/-- Multiplication by an old polynomial at two arcs. -/
lemma arcs_proj_old_mul (d : MvPolynomial τ ℚ) (u : MvPolynomial (Option (Option τ)) ℚ) :
    (M.arcs m).proj (oldPolys d * u) = M.proj (d * rename (arcTarget top m) u) := by
  show M.proj (rename _ (oldPolys d * u)) = _
  rw [map_mul, oldPolys, rename_rename,
    show arcTarget top m ∘ (fun v : τ => (some (some v) : Option (Option τ))) = id from rfl,
    rename_id_apply]

section Letter

variable {w : BraidWord n} {s t : BraidState w} {column' : Fin N → MvPolynomial τ ℚ} {offset' : ℤ}

/-- The model of a state with one more letter in front. -/
def cons (x wide : Bool) (M : StateModel τ (stateObj ℚ w s) top bottom N column offset) :
    StateModel (Option (Option τ)) (stateObj ℚ ((m, x) :: w) (wide, s)) (newTop top m)
      (fun p => some (some (bottom p))) (N + 1 + 1) (stepColumn wide top column m)
      (offset + if x || wide then -1 else 1) :=
  match x, wide with
  | true, true => (M.wide m).copy rfl
  | true, false => (M.arcs m).copy rfl
  | false, true => (M.wide m).copy rfl
  | false, false => (M.inverseArcs m).copy rfl

/-- The differential at an inner letter, with a letter in front. -/
lemma stateEntry_cons (x wide : Bool) (M : StateModel τ (stateObj ℚ w s) top bottom N column offset)
    (M' : StateModel τ (stateObj ℚ w t) top bottom N column' offset') (c : ℤ)
    (d : MvPolynomial τ ℚ)
    (hf : ∀ a, (stateEntry ℚ w s t).toLinearMap (M.proj a) = c • M'.proj (d * a))
    (u : MvPolynomial (Option (Option τ)) ℚ) :
    (stateEntry ℚ ((m, x) :: w) (wide, s) (wide, t)).toLinearMap ((cons m x wide M).proj u) =
      (if wide then c else -c) • (cons m x wide M').proj (oldPolys d * u) := by
  cases x <;> cases wide
  · exact (congrArg Neg.neg ((hf _).trans (congrArg (c • ·)
      (M'.arcs_proj_old_mul m d u).symm))).trans (neg_smul _ _).symm
  · exact M.soergelTensorMap_wide_mul m M' _ c d hf u
  · exact (congrArg Neg.neg ((hf _).trans (congrArg (c • ·)
      (M'.arcs_proj_old_mul m d u).symm))).trans (neg_smul _ _).symm
  · exact M.soergelTensorMap_wide_mul m M' _ c d hf u

/-- The differential at a first positive letter is multiplication. -/
lemma stateEntry_cons_mul (M : StateModel τ (stateObj ℚ w s) top bottom N column offset)
    (u : MvPolynomial (Option (Option τ)) ℚ) :
    (stateEntry ℚ ((m, true) :: w) (true, s) (false, s)).toLinearMap
        ((cons m true true M).proj u) = (cons m true false M).proj u := by
  show (shiftMap (if h : s = s then eqToHom (congrArg (stateObj ℚ w) h) else 0) (-1)).toLinearMap
    ((soergelMul (stateObj ℚ w s) m).toLinearMap ((M.wide m).proj u)) = _
  rw [soergelMul_wide, dif_pos rfl]
  rfl

/-- The differential at a first inverse letter is multiplication by `x₁ - x₃`. -/
lemma stateEntry_cons_unit (M : StateModel τ (stateObj ℚ w s) top bottom N column offset)
    (u : MvPolynomial (Option (Option τ)) ℚ) :
    (stateEntry ℚ ((m, false) :: w) (false, s) (true, s)).toLinearMap
        ((cons m false false M).proj u) = (cons m false true M).proj
      ((X (some none) - X (some (some (top (BraidGroup.right m))))) * u) := by
  refine Eq.trans ?_ (M.soergelUnitMap_inverseArcs m u)
  show (soergelUnitMap (stateObj ℚ w s) m).toLinearMap
    ((shiftMap (if h : s = s then eqToHom (congrArg (stateObj ℚ w) h) else 0) 1).toLinearMap
      ((M.inverseArcs m).proj u)) = _
  rw [dif_pos rfl]
  rfl

end Letter

end Canon.Lemmas.LinkHomology.StateModel
