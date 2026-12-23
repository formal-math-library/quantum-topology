/-
The writhe of bands in a manifold placed over a plane region.
-/
import Canon.Lemmas.Homfly.WritheForm
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge
import Canon.Lemmas.SkeinStructure.PlacedSkein.Germs

/-!
# The writhe of placed bands

Bands in a manifold that is placed over a plane region have a writhe, that of their centre lines
with the field across the bands.  It goes up by one with a twist of the framing, and when a
negative crossing is smoothed or a smoothed crossing becomes a positive one.

## Main definitions and results

* `SkeinStructure.PlacedSkein.placedWrithe j b`: the writhe.
* `SkeinStructure.PlacedSkein.placedWrithe_twist`, `SkeinStructure.PlacedSkein.placedWrithe_triple`,
  `SkeinStructure.PlacedSkein.placedWrithe_circle`: its changes.
-/

open Set Function Homfly Skein SkeinStructure.BandBridge LaurentPolynomial
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.PlacedSkein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3} {n m : ℕ}

/-- The writhe of placed bands. -/
def placedWrithe (j : M → R3) (b : Fin n → ℝ × ℝ → M) : ℤ :=
  (closedCurves (level (fun i p => j (b i p)) 0) (side (fun i p => j (b i p)) 0)).writhe

/-- The writhe form reads off the writhe. -/
theorem exists_form_linkValue {R : Type*} [CommRing R] (hj : IsPlacement F o j) (v : Rˣ) :
    ∃ f : ClosedSkein F 1 v ((↑v⁻¹ : R) - v) →ₗ[R] R, ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → M}
      (hb : IsBandFamily I b), f (linkValue hj v _ (OrientedLinkClass.mk b hb)) =
        ((v⁻¹ ^ placedWrithe j b : Rˣ) : R) := by
  obtain ⟨f, hf⟩ := exists_writheForm (F := F) 1 v (z := (↑v⁻¹ : R) - v) rfl
  refine ⟨f, fun hb => ?_⟩
  rw [linkValue_mk, bandValue_eq_mk rfl, hf, one_mul]
  rfl

/-- The variable of the Laurent polynomials, inverted. -/
private def var : ℤ[T;T⁻¹]ˣ :=
  ⟨T (-1), T 1, by rw [← T_add, neg_add_cancel, T_zero], by rw [← T_add, add_neg_cancel, T_zero]⟩

/-- The powers of the variable. -/
private theorem coe_var_zpow (k : ℤ) : ((var⁻¹ ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T k := by
  induction k with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, T_add]; rfl
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add]; rfl

/-- The coefficients of the powers of the variable. -/
private theorem coeff_T (k l : ℤ) : (T k : ℤ[T;T⁻¹]).coeff l = if k = l then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- A linear form takes a link to the power of the variable with its writhe as exponent. -/
private theorem exists_form (hj : IsPlacement F o j) :
    ∃ f : ClosedSkein F 1 var ((T 1 : ℤ[T;T⁻¹]) - T (-1)) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹],
      ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b),
        f (linkValue hj var _ (OrientedLinkClass.mk b hb)) = T (placedWrithe j b) := by
  obtain ⟨f, hf⟩ := exists_form_linkValue hj var
  exact ⟨f, fun hb => (hf hb).trans (coe_var_zpow _)⟩

/-- Bands of one class have one writhe. -/
theorem placedWrithe_eq (hj : IsPlacement F o j) {b : Fin n → ℝ × ℝ → M} {b' : Fin m → ℝ × ℝ → M}
    {hb : IsBandFamily I b} {hb' : IsBandFamily I b'}
    (h : OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' hb') :
    placedWrithe j b = placedWrithe j b' := by
  obtain ⟨f, hf⟩ := exists_form hj
  have e := (hf hb).symm.trans ((congrArg (fun c => f (linkValue hj var _ c)) h).trans (hf hb'))
  have e1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (placedWrithe j b)) e
  simp only [coeff_T, if_true] at e1
  by_contra hne
  rw [if_neg (Ne.symm hne)] at e1
  exact one_ne_zero e1

/-- A twist of the framing raises the writhe by one. -/
theorem placedWrithe_twist (hj : IsPlacement F o j) {b : Fin n → ℝ × ℝ → M} {k : Fin n}
    {c : ℝ × ℝ → M} (hb : IsBandFamily I b) (hc : IsBandFamily I (update b k c))
    (h : IsFramingTwistAt o b k c) : placedWrithe j (update b k c) = placedWrithe j b + 1 := by
  obtain ⟨f, hf⟩ := exists_form hj
  have e := congrArg f (linkValue_twist (v := var) (z := (T 1 : ℤ[T;T⁻¹]) - T (-1)) hj hb hc h)
  rw [map_smul, hf, hf, smul_eq_mul, show (var⁻¹ : ℤ[T;T⁻¹]ˣ).val = T 1 from rfl, ← T_add] at e
  have e1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (placedWrithe j (update b k c))) e
  simp only [coeff_T, if_true] at e1
  by_contra hne
  rw [if_neg (by omega)] at e1
  exact one_ne_zero e1

/-- The writhes of a skein triple. -/
theorem placedWrithe_triple (hj : IsPlacement F o j) {bp bm : Fin n → ℝ × ℝ → M}
    {bz : Fin m → ℝ × ℝ → M} (hp : IsBandFamily I bp) (hm : IsBandFamily I bm)
    (hz : IsBandFamily I bz) (h : IsFramedSkeinTriple o bp bm bz) :
    placedWrithe j bp = placedWrithe j bz + 1 ∧ placedWrithe j bm = placedWrithe j bz - 1 := by
  obtain ⟨f, hf⟩ := exists_form hj
  have e := congrArg f (linkValue_triple (v := var) (z := (T 1 : ℤ[T;T⁻¹]) - T (-1)) hj hp hm hz h)
  rw [map_sub, map_smul, hf, hf, hf, smul_eq_mul, sub_mul, ← T_add, ← T_add] at e
  have e1 (l : ℤ) := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff l) e
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T] at e1
  have h1 := e1 (1 + placedWrithe j bz)
  have h2 := e1 (-1 + placedWrithe j bz)
  constructor <;> split_ifs at h1 h2 <;> omega

/-- A small circle keeps the writhe. -/
theorem placedWrithe_circle (hj : IsPlacement F o j) {b : Fin n → ℝ × ℝ → M} {φ : R3 → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I (Fin.append b (circleBand φ)))
    (hφ : IsOrientedBall o φ) (hd : Disjoint (φ '' standardBall) (bandSet b)) :
    placedWrithe j (Fin.append b (circleBand φ)) = placedWrithe j b := by
  have h2 : (2 : ℚ) ≠ 0 := two_ne_zero
  obtain ⟨f, hf⟩ := exists_form_linkValue hj (Units.mk0 2 h2)⁻¹
  have e := congrArg f (linkValue_circle (v := (Units.mk0 2 h2)⁻¹) (δ := 1) hj
    (by norm_num [isUnit_iff_ne_zero]) (one_mul _) hb hb' hφ hd)
  rw [one_smul, hf, hf, inv_inv, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at e
  exact zpow_right_injective₀ two_pos (by norm_num) e

end SkeinStructure.PlacedSkein
