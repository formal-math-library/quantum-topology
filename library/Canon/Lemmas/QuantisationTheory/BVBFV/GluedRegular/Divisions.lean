/-
Sums over divisions of regular coefficients.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Permute
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Restriction
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Plugging
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Restriction

/-!
# Sums over divisions of regular coefficients

A series of the variables of two pieces gives one of the variables of the glued manifold as the
sum over the divisions of a list with the signs of Koszul.  A residual variable stands on one
piece, and a field of a given word on either, restricted.  So if the contraction of the series is
regular, also times functions of the degree on the first piece, the sum is regular: each division
is a regular coefficient of the fields in another order.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.isLogSum_pairSum`
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {ι : Type}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}

variable {G} in
/-- A residual entry on the first piece keeps the contraction regular. -/
theorem HasRegularContraction.insertLeft
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : HasRegularContraction G w) (x : (Bool × ι × c₁.gaugeData.Res) × ℝ) :
    HasRegularContraction G fun a => w (residualVariable x :: a) :=
  fun r₁ r₂ k₁ k₂ c K e s => hw (x :: r₁) r₂ k₁ k₂ c K e s

variable {G} in
/-- A residual entry on the second piece, passing the first, keeps it regular. -/
theorem HasRegularContraction.insertRight
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : HasRegularContraction G w) (d : ℤ) (x : (Bool × ι × c₂.gaugeData.Res) × ℝ) :
    HasRegularContraction G fun a b => koszulSign StateRing d
      ((c₁.gaugeData.variables ι).listDegree a) * w a (residualVariable x :: b) := by
  intro r₁ r₂ k₁ k₂ c K e s
  let A : ℤ := (c₁.gaugeData.variables ι).listDegree (r₁.map residualVariable) +
    ∑ a : Fin k₁, compositeDegree n (c (Fin.castAdd k₂ a)).1 (c (Fin.castAdd k₂ a)).2.1.length
  convert hw r₁ (x :: r₂) k₁ k₂ c K e
    (fun m => s m * (((d * (A - (m : ℤ))).negOnePow : ℤ) : ℂ)) using 3 with q β
  have hA : (c₁.gaugeData.variables ι).listDegree (variableList r₁
      (fun a => (c (Fin.castAdd k₂ a)).inDegree (q (Fin.castAdd k₂ a)))
      fun a => leftKind G _ (β (Fin.castAdd k₂ a))) =
        A - ((∑ a : Fin k₁, q (Fin.castAdd k₂ a) : ℕ) : ℤ) := by
    simp only [A, variableList, GradedSpace.listDegree, List.map_append, List.sum_append,
      List.map_ofFn, List.sum_ofFn, Nat.cast_sum]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    rfl
  refine (congrArg (fun z : ℂ => s _ * z) ?_).trans (mul_assoc _ _ _).symm
  refine (congrArg (fun p : LaurentPolynomial ℂ => p.coeff e)
    (coeff_koszulSign_mul d _ _ K)).trans ?_
  rw [hbarMonomial, LaurentPolynomial.T_zero, mul_one, ← LaurentPolynomial.smul_eq_C_mul,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  exact congrArg (fun D : ℤ => (((d * D).negOnePow : ℤ) : ℂ) * _) hA

/-- The image of a composite field on the first piece. -/
theorem leftVariable_apply : ∀ (κ : FieldKind ι) (β : KindForms n P.N P.aPart κ),
    (leftVariable G c₁ c₂ ι).apply ⟨Sum.inr κ, β⟩ = [⟨Sum.inr κ, leftKind G κ β⟩]
  | (true, _, _), _ => rfl
  | (false, _, _), _ => rfl

/-- The image of a composite field on the second piece. -/
theorem rightVariable_apply : ∀ (κ : FieldKind ι) (β : KindForms n P.N P.aPart κ),
    (rightVariable G c₁ c₂ ι).apply ⟨Sum.inr κ, β⟩ = [⟨Sum.inr κ, rightKind G κ β⟩]
  | (true, _, _), _ => rfl
  | (false, _, _), _ => rfl

/-- A substitution along images given entry by entry. -/
theorem comap_map_of_apply {W W' : GradedSpace} {R : Type*} [CommRing R] (L : GradedMap W W' 0)
    (F : List W'.Point → R) {α : Type*} (v : α → W.Point) (v' : α → W'.Point)
    (h : ∀ a, L.apply (v a) = [v' a]) (l : List α) :
    comap L F (l.map v) = F (l.map v') := by
  induction l generalizing F with
  | nil => simp [comap, GradedMap.choices]
  | cons a l ih =>
    simp only [List.map_cons, comap_cons, h, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ih]
    rfl

/-- The exponent of a division counts the pairs that its interleaving turns over. -/
theorem inversionExponent_splitBlocks {k : ℕ} (T : Fin k → Bool) (u : Fin k → ℤ) :
    inversionExponent (finSumFinEquiv.symm.trans (splitBlocks T))
      (fun x => u (finSumFinEquiv.symm.trans (splitBlocks T) x)) = divisionExponent T u := by
  rw [divisionExponent_eq_crossExponent, inversionExponent, crossExponent]
  simp only [Finset.sum_filter]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [← finSumFinEquiv.sum_comp (fun y : Fin _ => if (_ : Fin _) < y ∧ _ then _ else _),
    Equiv.trans_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type]
  have hl : ∀ x y : Fin (leftIndices T).length, ¬((finSumFinEquiv (Sum.inl x) :
      Fin ((leftIndices T).length + (rightIndices T).length)) < finSumFinEquiv (Sum.inl y) ∧
      splitBlocks T (Sum.inl y) < splitBlocks T (Sum.inl x)) := fun x y h =>
    (strictMono_splitBlocks_inl T (show x < y by
      have := Fin.lt_def.1 h.1
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, Fin.val_castAdd,
        Fin.val_castAdd] at this
      exact Fin.lt_def.2 this)).not_gt h.2
  have hr : ∀ x y : Fin (rightIndices T).length, ¬((finSumFinEquiv (Sum.inr x) :
      Fin ((leftIndices T).length + (rightIndices T).length)) < finSumFinEquiv (Sum.inr y) ∧
      splitBlocks T (Sum.inr y) < splitBlocks T (Sum.inr x)) := fun x y h =>
    (strictMono_splitBlocks_inr T (show x < y by
      have := Fin.lt_def.1 h.1
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd,
        Fin.val_natAdd] at this
      exact Fin.lt_def.2 (by omega))).not_gt h.2
  have hlr : ∀ (x : Fin (leftIndices T).length) (y : Fin (rightIndices T).length),
      finSumFinEquiv (Sum.inl x) < finSumFinEquiv (Sum.inr y) := fun x y => by
    simp [Fin.lt_def]; omega
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_)
    (Finset.sum_eq_zero fun x _ => ?_)).trans (add_zero _)
  · rw [Finset.sum_eq_zero fun y _ => if_neg (hl x y), zero_add]
    exact Finset.sum_congr rfl fun y _ => if_congr ⟨And.right, fun h => ⟨hlr x y, h⟩⟩ rfl rfl
  · rw [Finset.sum_eq_zero fun y _ => if_neg fun h => (hlr y x).not_gt h.1,
      Finset.sum_eq_zero fun y _ => if_neg (hr x y), add_zero]

variable {G} in
/-- A regular contraction on fields picked by two increasing blocks is regular, with the sign of
bringing them to their places. -/
theorem HasRegularContraction.interleave
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : HasRegularContraction G w) {k k₁ k₂ : ℕ} (σ : Fin k₁ ⊕ Fin k₂ ≃ Fin k)
    (c : Fin k → WordKind ι) (K : ℕ) (e : ℤ) :
    IsLogSum P.boundaryOrientation c fun q β =>
      (((inversionExponent (finSumFinEquiv.symm.trans σ) fun x =>
        compositeDegree n (c (finSumFinEquiv.symm.trans σ x)).1
            (c (finSumFinEquiv.symm.trans σ x)).2.1.length -
          (q (finSumFinEquiv.symm.trans σ x) : ℤ)).negOnePow : ℤˣ) : ℤ) *
        (PowerSeries.coeff K (w
          (variableList [] (fun a => (c (σ (Sum.inl a))).inDegree (q (σ (Sum.inl a))))
            fun a => leftKind G _ (β (σ (Sum.inl a))))
          (variableList [] (fun a => (c (σ (Sum.inr a))).inDegree (q (σ (Sum.inr a))))
            fun a => rightKind G _ (β (σ (Sum.inr a)))))).coeff e := by
  set π := finSumFinEquiv.symm.trans σ with hπ
  have key : ∀ (f : Fin k₁ → Fin k) (g : Fin k₂ → Fin k),
      (∀ a, π (Fin.castAdd k₂ a) = f a) → (∀ a, π (Fin.natAdd k₁ a) = g a) →
      IsLogSum P.boundaryOrientation c fun q β =>
        (((inversionExponent π fun x => compositeDegree n (c (π x)).1 (c (π x)).2.1.length -
            (q (π x) : ℤ)).negOnePow : ℤˣ) : ℤ) *
          (PowerSeries.coeff K (w
            (variableList [] (fun a => (c (f a)).inDegree (q (f a)))
              fun a => leftKind G _ (β (f a)))
            (variableList [] (fun a => (c (g a)).inDegree (q (g a)))
              fun a => rightKind G _ (β (g a))))).coeff e := fun f g hf hg => by
    obtain rfl : (fun a => π (Fin.castAdd k₂ a)) = f := funext hf
    obtain rfl : (fun a => π (Fin.natAdd k₁ a)) = g := funext hg
    have h := isLogSum_permute (oN := P.boundaryOrientation) π
      (hw [] [] k₁ k₂ (c ∘ π) K e fun _ => 1)
    simp only [one_mul] at h
    exact h
  exact key (fun a => σ (Sum.inl a)) (fun a => σ (Sum.inr a)) (fun a => by simp [hπ])
    fun a => by simp [hπ]

/-- **A sum over divisions of regular coefficients is regular.** -/
theorem isLogSum_pairSum
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : HasRegularContraction G w) {k : ℕ} (c : Fin k → WordKind ι) (K : ℕ) (e : ℤ)
    (r : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ)) :
    IsLogSum P.boundaryOrientation c fun q β => (PowerSeries.coeff K
      (pairSum (leftVariable G c₁ c₂ ι) (rightVariable G c₁ c₂ ι) w
        (variableList r (fun a => (c a).inDegree (q a)) β))).coeff e := by
  induction r generalizing w with
  | nil =>
    refine (congrArg (IsLogSum P.boundaryOrientation c)
      (funext fun q => funext fun β => Eq.symm ?_)).mp (isLogSum_finsetSum Finset.univ
        fun T _ => hw.interleave (splitBlocks T) c K e)
    let v : Fin k → (gluedVariables c₁ c₂ G ι).Point :=
      fun a => ⟨Sum.inr ((c a).inDegree (q a)), β a⟩
    show (PowerSeries.coeff K (splitSum (fun S T => comap (leftVariable G c₁ c₂ ι)
      (fun a => comap (rightVariable G c₁ c₂ ι) (w a) T) S) (List.ofFn v))).coeff e = _
    rw [splitSum_ofFn, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [comap_map_of_apply _ _ v _ (fun a => leftVariable_apply G _ (β a)),
      comap_map_of_apply _ _ v _ (fun a => rightVariable_apply G _ (β a)),
      ← List.ofFn_getElem_eq_map, ← List.ofFn_getElem_eq_map, ← zsmul_eq_mul, map_zsmul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, zsmul_eq_mul,
      ← inversionExponent_splitBlocks]
    rfl
  | cons x r ih =>
    obtain ⟨⟨inA, i, y | y⟩, t⟩ := x
    · refine (congrArg (IsLogSum P.boundaryOrientation c)
        (funext fun q => funext fun β => Eq.symm ?_)).mp (ih (hw.insertLeft ((inA, i, y), t)))
      rw [show variableList (deg := _) (((inA, i, Sum.inl y), t) :: r) _ β =
        residualVariable _ :: variableList r _ β from rfl, pairSum_cons]
      rw [show (leftVariable G c₁ c₂ ι).apply (residualVariable ((inA, i, Sum.inl y), t)) =
          [residualVariable ((inA, i, y), t)] from rfl,
        show (rightVariable G c₁ c₂ ι).apply (residualVariable ((inA, i, Sum.inl y), t)) = []
          from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_nil,
        List.sum_nil, add_zero, add_zero]
    · refine (congrArg (IsLogSum P.boundaryOrientation c)
        (funext fun q => funext fun β => Eq.symm ?_)).mp (ih (hw.insertRight (coordinateDegree
          (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (inA, i, Sum.inr y)) ((inA, i, y), t)))
      rw [show variableList (deg := _) (((inA, i, Sum.inr y), t) :: r) _ β =
        residualVariable _ :: variableList r _ β from rfl, pairSum_cons]
      rw [show (leftVariable G c₁ c₂ ι).apply (residualVariable ((inA, i, Sum.inr y), t)) = []
          from rfl,
        show (rightVariable G c₁ c₂ ι).apply (residualVariable ((inA, i, Sum.inr y), t)) =
          [residualVariable ((inA, i, y), t)] from rfl, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.map_nil, List.sum_nil, add_zero, zero_add]
      rfl

end QuantisationTheory.BVBFV.GluedRegular

end
