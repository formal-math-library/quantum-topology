/-
Cancelling the pairs of the seam at a residual coordinate in the contractions of marked sums.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.CancelTerms

/-!
# Cancelling the pairs of the seam at one residual coordinate

In the contraction of sums with marked variables a residual coordinate in front is single, or
meets an outer field, or a field on the seam.  The last pair, integrated out, puts the field that
the coordinate's representative restricts to on the seam among the outer variables of the other
piece, where it is single, or meets an outer variable with the value of the form of the seam.  So
cancelling the pairs of the seam at the coordinate leaves contractions of such sums.

## Main results

* `QuantisationTheory.BVBFV.isReached_strippedLeft_contractionFamily`
* `QuantisationTheory.BVBFV.isReached_strippedRight_contractionFamily`
-/

open scoped Manifold ContDiff
open Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}

section Rules

/-- The value of Wick's rule against the sign of one pair. -/
theorem wickValue_mul (X : ℤ) :
    Complex.I * (-1) ^ (n + 1) * (signParity (n + X) * Complex.I) = signParity X := by
  rw [← signParity_natCast (n + 1), signParity_add]
  have h : signParity ((n + 1 : ℕ) : ℤ) * signParity (n : ℤ) = -1 := by
    rw [signParity_natCast, signParity_natCast, ← pow_add, Odd.neg_one_pow ⟨n, by omega⟩]
  linear_combination (Complex.I * Complex.I * signParity X) * h - signParity X * Complex.I_mul_I

/-- The coefficients of a product with the components of one variable. -/
theorem coeff_mul_leafPairing {P₀ : PolarisedManifold n} {gf₀ : GaugeFixing P₀}
    {c₀ : ResidualBases gf₀} (x : (c₀.gaugeData.variables ι).Point)
    (g : List (c₀.gaugeData.variables ι).Point → StateRing)
    (a : List (c₀.gaugeData.variables ι).Point) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (mul (linearPart (leafPairing P₀.boundaryOrientation x)) g a)).coeff e =
      ∑ j : Fin a.length, signParity ((c₀.gaugeData.variables ι).listDegree (a.take j) *
          (c₀.gaugeData.variables ι).degree (a.get j).1) *
        leafValue P₀.boundaryOrientation x (a.get j) *
          (PowerSeries.coeff K (g (a.eraseIdx j))).coeff (e + 1) := by
  rw [mul_entry_apply (φ := linearPart (leafPairing P₀.boundaryOrientation x)) rfl
    fun _ _ _ => rfl]
  simp only [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_koszulSign_mul_stateRing]
  show _ * (PowerSeries.coeff K (leafPairing P₀.boundaryOrientation x (a.get j) * _)).coeff e = _
  rw [leafPairing_eq_constantCoefficient, coeff_constantCoefficient_mul_stateRing, sub_neg_eq_add,
    mul_assoc]

variable [Fintype ι] (hn : n ≠ 0) (hcon : MarkedContractible G c₁ c₂ V₁ V₂)
include hn hcon

/-- **An entry in front on the first piece that meets no field on the seam.** -/
theorem contractionFamily_cons_left
    (Y₁ : List (c₁.gaugeData.variables ι).Point)
    (Y₂ : List (c₂.gaugeData.variables ι).Point) (x : (c₁.gaugeData.variables ι).Point) (i₀ : ι)
    (hx : ∀ (i : ι) (q : ℕ) (β : formsOn P₁ (Set.range G.seam₁) q),
      leafValue P₁.boundaryOrientation x (seamVariableB G i β) = 0)
    (a : List (c₁.gaugeData.variables ι).Point) (b : List (c₂.gaugeData.variables ι).Point) :
    contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂ (x :: a) b =
      contractionFamily G c₁ c₂ V₁ V₂ (Y₁ ++ [x]) Y₂ a b +
        outerLeft (leafPairing P₁.boundaryOrientation x)
          (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂) a b := by
  classical
  refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, outerLeft, coeff_mul_leafPairing]
  have h := coeff_contraction_cons_left (hcon Y₁ Y₂) (hcon (Y₁ ++ [x]) Y₂) (x := x) (a := a) (b := b)
    (fun j : Fin a.length => signParity ((c₁.gaugeData.variables ι).listDegree (a.take j) *
        (c₁.gaugeData.variables ι).degree (a.get j).1) *
      leafValue P₁.boundaryOrientation x (a.get j))
    i₀ 0 (seamVariableA G i₀ (0 : formsOn P₂ (Set.range G.seam₂) 0))
    (fun i K₁ K₂ e₁ e₂ => seamTerm_markedSum_cons_left hn hcon Y₁ Y₂ x a b i K₁ K₂ e₁ e₂
      fun r => r.elim0)
    (fun i K₁ K₂ e₁ e₂ => by
      rw [seamTerm_markedSum_cons_left hn hcon Y₁ Y₂ x a b i K₁ K₂ e₁ e₂ fun r => hx (i r)]
      simp)
    (isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ (x :: a) b)
    (isCompositeSeamContraction_contractionFamily hcon (Y₁ ++ [x]) Y₂ a b)
    (fun j => isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ (a.eraseIdx j) b)
    (isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ a _) K e
  rw [h]
  simp

/-- **A residual coordinate in front on the first piece.** -/
theorem contractionFamily_cons_residual_left
    (hX : MarkedCrossIntegrable G c₁ c₂ V₁ V₂)
    (Y₁ : List (c₁.gaugeData.variables ι).Point) (Y₂ : List (c₂.gaugeData.variables ι).Point)
    (i₀ : ι) (s : c₁.gaugeData.Res) (v : ℝ) (hp : c₁.gaugeData.deg s ≤ n)
    (α : formsOn P₂ (Set.range G.seam₂) (c₁.gaugeData.deg s))
    (hα : Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1 = seamChi G c₁ s v)
    (a : List (c₁.gaugeData.variables ι).Point) (b : List (c₂.gaugeData.variables ι).Point) :
    contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂
        ((⟨Sum.inl (true, i₀, s), v⟩ : (c₁.gaugeData.variables ι).Point) :: a) b =
      contractionFamily G c₁ c₂ V₁ V₂
          (Y₁ ++ [(⟨Sum.inl (true, i₀, s), v⟩ : (c₁.gaugeData.variables ι).Point)]) Y₂ a b +
        outerLeft (leafPairing P₁.boundaryOrientation
            (⟨Sum.inl (true, i₀, s), v⟩ : (c₁.gaugeData.variables ι).Point))
          (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂) a b +
        koszulSign StateRing (1 - (c₁.gaugeData.deg s : ℤ))
            ((c₁.gaugeData.variables ι).listDegree a) *
          contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂ a (seamVariableA G i₀ α :: b) := by
  classical
  set y : (c₁.gaugeData.variables ι).Point := ⟨Sum.inl (true, i₀, s), v⟩
  refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  rw [map_add, map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finsupp.add_apply, outerLeft, coeff_mul_leafPairing, coeff_koszulSign_mul_stateRing]
  have h := coeff_contraction_cons_left (hcon Y₁ Y₂) (hcon (Y₁ ++ [y]) Y₂) (x := y) (a := a) (b := b)
    (fun j : Fin a.length => signParity ((c₁.gaugeData.variables ι).listDegree (a.take j) *
        (c₁.gaugeData.variables ι).degree (a.get j).1) *
      leafValue P₁.boundaryOrientation y (a.get j))
    i₀ (signParity (n + (1 - (c₁.gaugeData.deg s : ℤ)) *
      (c₁.gaugeData.variables ι).listDegree a) * Complex.I) (seamVariableA G i₀ α)
    (fun i K₁ K₂ e₁ e₂ => seamTerm_markedSum_cons_left hn hcon Y₁ Y₂ y a b i K₁ K₂ e₁ e₂
      fun r => r.elim0)
    (fun i K₁ K₂ e₁ e₂ => seamTerm_markedSum_cons_residual_left hn hcon hX Y₁ Y₂ i₀ s v hp α hα
      a b i K₁ K₂ e₁ e₂)
    (isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ (y :: a) b)
    (isCompositeSeamContraction_contractionFamily hcon (Y₁ ++ [y]) Y₂ a b)
    (fun j => isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ (a.eraseIdx j) b)
    (isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ a _) K e
  rw [h, wickValue_mul]

/-- **An entry in front on the second piece that meets no field on the seam.** -/
theorem contractionFamily_cons_right
    (Y₁ : List (c₁.gaugeData.variables ι).Point)
    (Y₂ : List (c₂.gaugeData.variables ι).Point) (x : (c₂.gaugeData.variables ι).Point) (i₀ : ι)
    (hx : ∀ (i : ι) (q : ℕ) (α : formsOn P₂ (Set.range G.seam₂) q),
      leafValue P₂.boundaryOrientation x (seamVariableA G i α) = 0)
    (a : List (c₁.gaugeData.variables ι).Point) (b : List (c₂.gaugeData.variables ι).Point) :
    contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂ a (x :: b) =
      koszulSign StateRing ((c₁.gaugeData.variables ι).listDegree Y₁ +
            (c₁.gaugeData.variables ι).listDegree a) ((c₂.gaugeData.variables ι).degree x.1) *
          contractionFamily G c₁ c₂ V₁ V₂ Y₁ (Y₂ ++ [x]) a b +
        mul (linearPart (leafPairing P₂.boundaryOrientation x))
          (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂ a) b := by
  classical
  refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_leafPairing,
    coeff_koszulSign_mul_stateRing]
  have h := coeff_contraction_cons_right (hcon Y₁ Y₂) (hcon Y₁ (Y₂ ++ [x])) (x := x) (a := a) (b := b)
    (signParity (((c₁.gaugeData.variables ι).listDegree Y₁ +
      (c₁.gaugeData.variables ι).listDegree a) * (c₂.gaugeData.variables ι).degree x.1))
    (fun j : Fin b.length => signParity ((c₂.gaugeData.variables ι).listDegree (b.take j) *
        (c₂.gaugeData.variables ι).degree (b.get j).1) *
      leafValue P₂.boundaryOrientation x (b.get j))
    i₀ 0 (seamVariableB G i₀ (0 : formsOn P₁ (Set.range G.seam₁) 0))
    (fun i K₁ K₂ e₁ e₂ => seamTerm_markedSum_cons_right hn hcon Y₁ Y₂ x a b i K₁ K₂ e₁ e₂
      fun r => r.elim0)
    (fun i K₁ K₂ e₁ e₂ => by
      rw [seamTerm_markedSum_cons_right hn hcon Y₁ Y₂ x a b i K₁ K₂ e₁ e₂ fun r => hx (i r)]
      simp)
    (isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ a (x :: b))
    (isCompositeSeamContraction_contractionFamily hcon Y₁ (Y₂ ++ [x]) a b)
    (fun j => isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ a (b.eraseIdx j))
    (isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ _ b) K e
  rw [h]
  simp

/-- **A residual coordinate in front on the second piece.** -/
theorem contractionFamily_cons_residual_right
    (hX : MarkedCrossIntegrable G c₁ c₂ V₁ V₂)
    (Y₁ : List (c₁.gaugeData.variables ι).Point) (Y₂ : List (c₂.gaugeData.variables ι).Point)
    (i₀ : ι) (s : c₂.gaugeData.Res) (v : ℝ) (hp : n + 1 - c₂.gaugeData.deg s ≤ n)
    (β : formsOn P₁ (Set.range G.seam₁) (n + 1 - c₂.gaugeData.deg s))
    (hβ : Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ β.1 = seamChiDual G c₂ s v)
    (a : List (c₁.gaugeData.variables ι).Point) (b : List (c₂.gaugeData.variables ι).Point) :
    contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂ a
        ((⟨Sum.inl (false, i₀, s), v⟩ : (c₂.gaugeData.variables ι).Point) :: b) =
      koszulSign StateRing ((c₁.gaugeData.variables ι).listDegree Y₁ +
            (c₁.gaugeData.variables ι).listDegree a) ((c₂.gaugeData.deg s : ℤ) - 2) *
          contractionFamily G c₁ c₂ V₁ V₂ Y₁
            (Y₂ ++ [(⟨Sum.inl (false, i₀, s), v⟩ : (c₂.gaugeData.variables ι).Point)]) a b +
        mul (linearPart (leafPairing P₂.boundaryOrientation
            (⟨Sum.inl (false, i₀, s), v⟩ : (c₂.gaugeData.variables ι).Point)))
          (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂ a) b +
        koszulSign StateRing ((c₂.gaugeData.deg s : ℤ) - 2)
            ((c₁.gaugeData.variables ι).listDegree a) *
          contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂ (seamVariableB G i₀ β :: a) b := by
  classical
  set z : (c₂.gaugeData.variables ι).Point := ⟨Sum.inl (false, i₀, s), v⟩
  refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  rw [map_add, map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finsupp.add_apply, coeff_mul_leafPairing, coeff_koszulSign_mul_stateRing,
    coeff_koszulSign_mul_stateRing]
  have h := coeff_contraction_cons_right (hcon Y₁ Y₂) (hcon Y₁ (Y₂ ++ [z])) (x := z) (a := a) (b := b)
    (signParity (((c₁.gaugeData.variables ι).listDegree Y₁ +
      (c₁.gaugeData.variables ι).listDegree a) * ((c₂.gaugeData.deg s : ℤ) - 2)))
    (fun j : Fin b.length => signParity ((c₂.gaugeData.variables ι).listDegree (b.take j) *
        (c₂.gaugeData.variables ι).degree (b.get j).1) *
      leafValue P₂.boundaryOrientation z (b.get j))
    i₀ (signParity (n + ((n : ℤ) - 1 - ((n + 1 - c₂.gaugeData.deg s : ℕ) : ℤ)) *
      (c₁.gaugeData.variables ι).listDegree a) * Complex.I) (seamVariableB G i₀ β)
    (fun i K₁ K₂ e₁ e₂ => seamTerm_markedSum_cons_right hn hcon Y₁ Y₂ z a b i K₁ K₂ e₁ e₂
      fun r => r.elim0)
    (fun i K₁ K₂ e₁ e₂ => seamTerm_markedSum_cons_residual_right hn hcon hX Y₁ Y₂ i₀ s v hp β hβ
      a b i K₁ K₂ e₁ e₂)
    (isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ a (z :: b))
    (isCompositeSeamContraction_contractionFamily hcon Y₁ (Y₂ ++ [z]) a b)
    (fun j => isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ a (b.eraseIdx j))
    (isCompositeSeamContraction_contractionFamily hcon Y₁ Y₂ _ b) K e
  rw [h, wickValue_mul, show ((n : ℤ) - 1 - ((n + 1 - c₂.gaugeData.deg s : ℕ) : ℤ)) =
    (c₂.gaugeData.deg s : ℤ) - 2 by have := deg_gaugeData_le c₂ s; omega]

/-- **Cancelling the pairs of the seam at a residual coordinate of the first piece.** -/
theorem isReached_strippedLeft_contractionFamily
    (hX : MarkedCrossIntegrable G c₁ c₂ V₁ V₂)
    (Y₁ : List (c₁.gaugeData.variables ι).Point) (Y₂ : List (c₂.gaugeData.variables ι).Point)
    (y : (c₁.gaugeData.variables ι).Point) (hY₁ : ∀ x ∈ Y₁, isMarkedVariable false x)
    (hY₂ : ∀ x ∈ Y₂, isMarkedVariable true x) (hy : isResidualVariable y = true) :
    IsReached (isMarkedVariable false) (isMarkedVariable true)
      (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
      (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
      (strippedLeft (seamCross G c₁ c₂) y (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂)) := by
  classical
  obtain ⟨⟨a', i₀, s⟩ | j, v⟩ := y
  swap
  · simp [isResidualVariable, CompositeIndex.block?] at hy
  set y : (c₁.gaugeData.variables ι).Point := ⟨Sum.inl (a', i₀, s), v⟩
  have hY₁' : ∀ x ∈ Y₁ ++ [y], isMarkedVariable false x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hY₁ x hx
    · rw [List.mem_singleton.1 hx]; exact Or.inl rfl
  have h₁ : IsReached (isMarkedVariable false) (isMarkedVariable true)
      (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
      (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
      (contractionFamily G c₁ c₂ V₁ V₂ (Y₁ ++ [y]) Y₂) := by
    have := IsReached.base (e₁ := fun x => isResidualVariable x = true)
      (e₂ := fun x => isResidualVariable x = true) (U := contractionFamily G c₁ c₂ V₁ V₂) hY₁' hY₂
    rwa [List.length_append, List.length_singleton, add_right_comm] at this
  have h₂ : IsReached (isMarkedVariable false) (isMarkedVariable true)
      (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
      (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
      (outerLeft (leafPairing P₁.boundaryOrientation y)
        (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂)) := by
    refine IsReached.left (isLinearOfParity_leafPairing _ (deg_gaugeData_le c₁) y)
      (fun w hw => ?_) (IsReached.base hY₁ hY₂)
    have h0 : leafValue P₁.boundaryOrientation y w = 0 := leafValue_eq_zero_of_alike (by
      rw [hw]; rfl)
    rw [leafPairing_eq_constantCoefficient, h0, constantCoefficient, hbarMonomial_zero, map_zero]
  by_cases hcase : a' = true ∧ c₁.gaugeData.deg s ≤ n
  · obtain ⟨rfl, hp⟩ := hcase
    obtain ⟨α, hα⟩ := G.exists_formsOn_seam₂ (isSmoothForm_seamChi G c₁ s v)
    set αy := seamVariableA G (c₂ := c₂) i₀ α
    have hdα : (c₂.gaugeData.variables ι).degree αy.1 = 1 - (c₁.gaugeData.deg s : ℤ) := by
      show compositeDegree n true 1 - (c₁.gaugeData.deg s : ℤ) = _
      simp [compositeDegree]
    have hY₂' : ∀ x ∈ Y₂ ++ [αy], isMarkedVariable true x := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hY₂ x hx
      · rw [List.mem_singleton.1 hx]; exact Or.inr rfl
    have h₃ : IsReached (isMarkedVariable false) (isMarkedVariable true)
        (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
        (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
        (contractionFamily G c₁ c₂ V₁ V₂ Y₁ (Y₂ ++ [αy])) := by
      have := IsReached.base (e₁ := fun x => isResidualVariable x = true)
        (e₂ := fun x => isResidualVariable x = true) (U := contractionFamily G c₁ c₂ V₁ V₂) hY₁ hY₂'
      rwa [List.length_append, List.length_singleton, ← add_assoc] at this
    have key : strippedLeft (seamCross G c₁ c₂) y (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂) =
        koszulSign StateRing (1 - (c₁.gaugeData.deg s : ℤ))
            ((c₁.gaugeData.variables ι).listDegree Y₁) •
          contractionFamily G c₁ c₂ V₁ V₂ Y₁ (Y₂ ++ [αy]) +
        (contractionFamily G c₁ c₂ V₁ V₂ (Y₁ ++ [y]) Y₂ +
          outerLeft (leafPairing P₁.boundaryOrientation y)
            (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂)) := by
      funext a b
      rw [strippedLeft,
        contractionFamily_cons_residual_left hn hcon hX Y₁ Y₂ i₀ s v hp α hα a b,
        contractionFamily_cons_right hn hcon Y₁ Y₂ αy i₀
          (fun i q α' => leafValue_eq_zero_of_alike rfl) a b, hdα,
        show leafPairing P₂.boundaryOrientation αy = seamCross G c₁ c₂ y from
          funext fun z => leafPairing_seamVariableA_eq_seamCross G i₀ s v α hα z]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (c₁.gaugeData.variables ι).degree y.1 = 1 - (c₁.gaugeData.deg s : ℤ) from rfl,
        _root_.BVBFV.koszulSign_comm _ (1 - (c₁.gaugeData.deg s : ℤ)), koszulSign_add_right]
      linear_combination (koszulSign StateRing (1 - (c₁.gaugeData.deg s : ℤ))
          ((c₁.gaugeData.variables ι).listDegree Y₁) *
        contractionFamily G c₁ c₂ V₁ V₂ Y₁ (Y₂ ++ [αy]) a b) *
        koszulSign_mul_self (R := StateRing) (1 - (c₁.gaugeData.deg s : ℤ))
          ((c₁.gaugeData.variables ι).listDegree a)
    rw [key]
    exact IsReached.add_smul _ h₃ (h₁.add h₂)
  · have hzero : ∀ (i : ι) (q : ℕ) (β : formsOn P₁ (Set.range G.seam₁) q),
        leafValue P₁.boundaryOrientation y (seamVariableB G i β) = 0 := fun i q β => by
      rw [leafValue_residual_seamVariableB G a' i₀ s v i β]
      split_ifs with h
      · rw [Manifold.integral, dif_neg (by
          rw [finrank_euclideanSpace_fin]
          have hnp : ¬ c₁.gaugeData.deg s ≤ n := fun hp => hcase ⟨h.1, hp⟩
          omega)]
        simp
      · rfl
    have hS : seamCross G c₁ c₂ y = fun _ => 0 := by
      funext z
      obtain ⟨⟨u, i', r'⟩ | j, w⟩ := z
      · refine (seamCross_eq_integral G a' u i₀ i' s r' v w).trans ?_
        split_ifs with h
        · rw [Manifold.integral, dif_neg (by
            rw [finrank_euclideanSpace_fin]
            have hnp : ¬ c₁.gaugeData.deg s ≤ n := fun hp => hcase ⟨h.1, hp⟩
            omega)]
          simp [constantCoefficient, hbarMonomial]
        · rfl
      · exact seamCross_inr_right G c₁ c₂ y w
    have key : strippedLeft (seamCross G c₁ c₂) y (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂) =
        contractionFamily G c₁ c₂ V₁ V₂ (Y₁ ++ [y]) Y₂ +
          outerLeft (leafPairing P₁.boundaryOrientation y)
            (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂) := by
      funext a b
      rw [strippedLeft, contractionFamily_cons_left hn hcon Y₁ Y₂ y i₀ hzero a b, hS,
        show linearPart (fun _ : (c₂.gaugeData.variables ι).Point => (0 : StateRing)) = 0 from
          funext fun l => by rcases l with _ | ⟨u, _ | ⟨u', l⟩⟩ <;> rfl,
        zero_mul', Pi.zero_apply, mul_zero, sub_zero]
      rfl
    rw [key]
    exact h₁.add h₂

/-- **Cancelling the pairs of the seam at a residual coordinate of the second piece.** -/
theorem isReached_strippedRight_contractionFamily
    (hX : MarkedCrossIntegrable G c₁ c₂ V₁ V₂)
    (Y₁ : List (c₁.gaugeData.variables ι).Point) (Y₂ : List (c₂.gaugeData.variables ι).Point)
    (z : (c₂.gaugeData.variables ι).Point) (hY₁ : ∀ x ∈ Y₁, isMarkedVariable false x)
    (hY₂ : ∀ x ∈ Y₂, isMarkedVariable true x) (hz : isResidualVariable z = true) :
    IsReached (isMarkedVariable false) (isMarkedVariable true)
      (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
      (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
      (strippedRight (seamCross G c₁ c₂) z (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂)) := by
  classical
  obtain ⟨⟨a', i₀, s⟩ | j, v⟩ := z
  swap
  · simp [isResidualVariable, CompositeIndex.block?] at hz
  set z : (c₂.gaugeData.variables ι).Point := ⟨Sum.inl (a', i₀, s), v⟩
  have hY₂' : ∀ x ∈ Y₂ ++ [z], isMarkedVariable true x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hY₂ x hx
    · rw [List.mem_singleton.1 hx]; exact Or.inl rfl
  have h₁ : IsReached (isMarkedVariable false) (isMarkedVariable true)
      (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
      (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
      (contractionFamily G c₁ c₂ V₁ V₂ Y₁ (Y₂ ++ [z])) := by
    have := IsReached.base (e₁ := fun x => isResidualVariable x = true)
      (e₂ := fun x => isResidualVariable x = true) (U := contractionFamily G c₁ c₂ V₁ V₂) hY₁ hY₂'
    rwa [List.length_append, List.length_singleton, ← add_assoc] at this
  have h₂ : IsReached (isMarkedVariable false) (isMarkedVariable true)
      (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
      (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
      (outerRight ((c₂.gaugeData.variables ι).degree z.1) (leafPairing P₂.boundaryOrientation z)
        (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂)) := by
    refine IsReached.right (isLinearOfParity_leafPairing _ (deg_gaugeData_le c₂) z)
      (fun w hw => ?_) (IsReached.base hY₁ hY₂)
    have h0 : leafValue P₂.boundaryOrientation z w = 0 := leafValue_eq_zero_of_alike (by
      rw [hw]; rfl)
    rw [leafPairing_eq_constantCoefficient, h0, constantCoefficient, hbarMonomial_zero, map_zero]
  by_cases hcase : a' = false ∧ n + 1 - c₂.gaugeData.deg s ≤ n
  · obtain ⟨rfl, hp⟩ := hcase
    obtain ⟨β, hβ⟩ := G.exists_formsOn_seam₁ (isSmoothForm_seamChiDual G c₂ s v)
    set βz := seamVariableB G (c₁ := c₁) i₀ β
    have hY₁' : ∀ x ∈ Y₁ ++ [βz], isMarkedVariable false x := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hY₁ x hx
      · rw [List.mem_singleton.1 hx]; exact Or.inr rfl
    have h₃ : IsReached (isMarkedVariable false) (isMarkedVariable true)
        (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
        (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
        (contractionFamily G c₁ c₂ V₁ V₂ (Y₁ ++ [βz]) Y₂) := by
      have := IsReached.base (e₁ := fun x => isResidualVariable x = true)
        (e₂ := fun x => isResidualVariable x = true) (U := contractionFamily G c₁ c₂ V₁ V₂) hY₁' hY₂
      rwa [List.length_append, List.length_singleton, add_right_comm] at this
    have hdz : (c₂.gaugeData.variables ι).degree z.1 = (c₂.gaugeData.deg s : ℤ) - 2 := rfl
    have key : strippedRight (seamCross G c₁ c₂) z (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂) =
        koszulSign StateRing ((c₂.gaugeData.deg s : ℤ) - 2)
            ((c₁.gaugeData.variables ι).listDegree Y₁) •
          contractionFamily G c₁ c₂ V₁ V₂ Y₁ (Y₂ ++ [z]) +
        (contractionFamily G c₁ c₂ V₁ V₂ (Y₁ ++ [βz]) Y₂ +
          outerRight ((c₂.gaugeData.variables ι).degree z.1)
            (leafPairing P₂.boundaryOrientation z)
            (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂)) := by
      funext a b
      rw [strippedRight,
        contractionFamily_cons_residual_right hn hcon hX Y₁ Y₂ i₀ s v hp β hβ a b,
        contractionFamily_cons_left hn hcon Y₁ Y₂ βz i₀
          (fun i q β' => leafValue_eq_zero_of_alike rfl) a b,
        show (fun y => koszulSign StateRing ((c₂.gaugeData.variables ι).degree z.1)
            ((c₁.gaugeData.variables ι).degree y.1) * seamCross G c₁ c₂ y z) =
            leafPairing P₁.boundaryOrientation βz from
          funext fun y => (leafPairing_seamVariableB_eq_seamCross G i₀ s v β hβ y).symm]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, outerRight, outerLeft]
      rw [hdz, _root_.BVBFV.koszulSign_comm _ ((c₂.gaugeData.deg s : ℤ) - 2), koszulSign_add_right]
      linear_combination (koszulSign StateRing ((c₂.gaugeData.deg s : ℤ) - 2)
          ((c₁.gaugeData.variables ι).listDegree Y₁) *
        contractionFamily G c₁ c₂ V₁ V₂ Y₁ (Y₂ ++ [z]) a b +
        (contractionFamily G c₁ c₂ V₁ V₂ (Y₁ ++ [βz]) Y₂ a b +
          mul (linearPart (leafPairing P₁.boundaryOrientation βz))
            (fun a' => contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂ a' b) a)) *
        koszulSign_mul_self (R := StateRing) ((c₂.gaugeData.deg s : ℤ) - 2)
          ((c₁.gaugeData.variables ι).listDegree a)
    rw [key]
    exact IsReached.add_smul _ h₁ (h₃.add h₂)
  · have hzero : ∀ (i : ι) (q : ℕ) (α : formsOn P₂ (Set.range G.seam₂) q),
        leafValue P₂.boundaryOrientation z (seamVariableA G i α) = 0 := fun i q α => by
      rw [leafValue_residual_seamVariableA G a' i₀ s v i α]
      split_ifs with h
      · rw [Manifold.integral, dif_neg (by
          rw [finrank_euclideanSpace_fin]
          have hnp : ¬ n + 1 - c₂.gaugeData.deg s ≤ n := fun hp => hcase ⟨h.1, hp⟩
          omega)]
        simp
      · rfl
    have hS : (fun y => koszulSign StateRing ((c₂.gaugeData.variables ι).degree z.1)
        ((c₁.gaugeData.variables ι).degree y.1) * seamCross G c₁ c₂ y z) = fun _ => 0 := by
      funext y
      obtain ⟨⟨u, i', r'⟩ | j, w⟩ := y
      · rw [show seamCross G c₁ c₂ (⟨Sum.inl (u, i', r'), w⟩ : (c₁.gaugeData.variables ι).Point) z
            = 0 from ?_, mul_zero]
        refine (seamCross_eq_integral G u a' i' i₀ r' s w v).trans ?_
        split_ifs with h
        · rw [Manifold.integral, dif_neg (by
            rw [finrank_euclideanSpace_fin]
            have hnp : ¬ n + 1 - c₂.gaugeData.deg s ≤ n := fun hp => hcase ⟨h.2.1, hp⟩
            omega)]
          simp [constantCoefficient, hbarMonomial]
        · rfl
      · exact (congrArg (_ * ·) (seamCross_inr_left G c₁ c₂ w z)).trans (mul_zero _)
    have key : strippedRight (seamCross G c₁ c₂) z (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂) =
        koszulSign StateRing ((c₂.gaugeData.variables ι).degree z.1)
            ((c₁.gaugeData.variables ι).listDegree Y₁) •
          contractionFamily G c₁ c₂ V₁ V₂ Y₁ (Y₂ ++ [z]) +
        outerRight ((c₂.gaugeData.variables ι).degree z.1) (leafPairing P₂.boundaryOrientation z)
          (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂) := by
      funext a b
      rw [strippedRight, contractionFamily_cons_right hn hcon Y₁ Y₂ z i₀ hzero a b, hS,
        show linearPart (fun _ : (c₁.gaugeData.variables ι).Point => (0 : StateRing)) = 0 from
          funext fun l => by rcases l with _ | ⟨u, _ | ⟨u', l⟩⟩ <;> rfl,
        zero_mul', Pi.zero_apply, sub_zero]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, outerRight]
      rw [_root_.BVBFV.koszulSign_comm _ ((c₂.gaugeData.variables ι).degree z.1),
        koszulSign_add_right]
      linear_combination (koszulSign StateRing ((c₂.gaugeData.variables ι).degree z.1)
          ((c₁.gaugeData.variables ι).listDegree Y₁) *
        contractionFamily G c₁ c₂ V₁ V₂ Y₁ (Y₂ ++ [z]) a b) *
        koszulSign_mul_self (R := StateRing) ((c₂.gaugeData.variables ι).degree z.1)
          ((c₁.gaugeData.variables ι).listDegree a)
    rw [key]
    exact IsReached.add_smul _ h₁ h₂

end Rules

end QuantisationTheory.BVBFV

end
