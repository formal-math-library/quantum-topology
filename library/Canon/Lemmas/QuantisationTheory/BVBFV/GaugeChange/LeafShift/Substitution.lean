/-
The derivative of a substitution that moves coordinates by multiples of a linear field.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Coefficientwise

/-!
# Substitutions `x ↦ x + s · D x`

Composed with a family of formal functionals, such substitutions have at `s = 0` the derivative of
the family plus the derivation of `D`.

## Main results

* `QuantisationTheory.BVBFV.hasDerivAt_comap_scaled`
-/

open BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {A A' : GradedSpace.{0}} {inc : A'.Point → A.Point} {D : GradedMap A A 0}
  {L : ℝ → GradedMap A' A 0}
  (hL : ∀ s x, (L s).apply x =
    inc x :: (D.apply (inc x)).map fun y => (⟨y.1, s • y.2⟩ : A.Point))

/-- The real part of the scalars passes to the coefficients. -/
theorem seriesCoefficient_real_smul (K : ℕ) (e : ℤ) (r : ℝ) (a : StateRing) :
    seriesCoefficient K e (r • a) = (r : ℂ) * seriesCoefficient K e a := by
  simp [seriesCoefficient, Complex.real_smul]

include hL

/-- At zero the substitution is the inclusion. -/
theorem comap_scaled_zero {f : List A.Point → StateRing}
    (hf : ∀ pre post i (c : ℝ) (v : A.space i),
      f (pre ++ ⟨i, c • v⟩ :: post) = c • f (pre ++ ⟨i, v⟩ :: post))
    (l : List A'.Point) : comap (L 0) f l = f (l.map inc) := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    have hins : ∀ z, ∀ pre post i (c : ℝ) (v : A.space i),
        insertion z f (pre ++ ⟨i, c • v⟩ :: post) =
          c • insertion z f (pre ++ ⟨i, v⟩ :: post) :=
      fun z pre post i c v => hf (z :: pre) post i c v
    rw [comap_cons, hL, List.map_cons, List.sum_cons, ih (hins _), List.map_map]
    rw [List.sum_eq_zero fun t ht => ?_, add_zero]
    · rfl
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ht
    show comap (L 0) (insertion ⟨y.1, (0 : ℝ) • y.2⟩ f) l = 0
    rw [ih (hins _)]
    exact (hf [] _ y.1 0 y.2).trans (zero_smul ℝ _)

/-- **The derivative at zero.** -/
theorem hasDerivAt_comap_scaled (K : ℕ) (e : ℤ) {f : ℝ → List A.Point → StateRing}
    (hf : ∀ s pre post i (c : ℝ) (v : A.space i),
      f s (pre ++ ⟨i, c • v⟩ :: post) = c • f s (pre ++ ⟨i, v⟩ :: post))
    {f' : List A.Point → ℂ} (hd : ∀ m, HasDerivAt (fun s => seriesCoefficient K e (f s m)) (f' m) 0)
    (l : List A'.Point) :
    HasDerivAt (fun s => seriesCoefficient K e (comap (L s) (f s) l))
      (f' (l.map inc) + seriesCoefficient K e (derivation D (f 0) (l.map inc))) 0 := by
  have hadd : IsLinearMap ℂ (seriesCoefficient K e) := isLinearMap_seriesCoefficient K e
  let φ : StateRing →+ ℂ := AddMonoidHom.mk' (seriesCoefficient K e) hadd.map_add
  induction l generalizing f f' with
  | nil =>
    have h0 : seriesCoefficient K e 0 = 0 := φ.map_zero
    simpa [h0] using hd []
  | cons x l ih =>
    have hins : ∀ z s pre post i (c : ℝ) (v : A.space i),
        insertion z (f s) (pre ++ ⟨i, c • v⟩ :: post) =
          c • insertion z (f s) (pre ++ ⟨i, v⟩ :: post) :=
      fun z s pre post i c v => hf s (z :: pre) post i c v
    have hI : ∀ z, HasDerivAt (fun s => φ (comap (L s) (insertion z (f s)) l))
        (f' (z :: l.map inc) + φ (derivation D (insertion z (f 0)) (l.map inc))) 0 :=
      fun z => ih (hins z) (f' := fun m => f' (z :: m)) (fun m => hd (z :: m))
    have hfun : ∀ s, seriesCoefficient K e (comap (L s) (f s) (x :: l)) =
        φ (comap (L s) (insertion (inc x) (f s)) l) +
          ((D.apply (inc x)).map fun y => (s : ℂ) * φ (comap (L s) (insertion y (f s)) l)).sum := by
      intro s
      show φ _ = _
      rw [comap_cons, hL, List.map_cons, List.sum_cons, map_add, List.map_map, map_list_sum,
        List.map_map]
      refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun y _ => ?_))
      have hy : insertion ⟨y.1, s • y.2⟩ (f s) = algebraMap ℝ StateRing s • insertion y (f s) :=
        funext fun m => (hf s [] m y.1 s y.2).trans (algebraMap_smul StateRing s _).symm
      show φ (comap (L s) (insertion ⟨y.1, s • y.2⟩ (f s)) l) = _
      rw [hy, comap_smul, Pi.smul_apply, algebraMap_smul]
      exact seriesCoefficient_real_smul K e s _
    have hs : HasDerivAt (fun s : ℝ => ((D.apply (inc x)).map fun y =>
        (s : ℂ) * φ (comap (L s) (insertion y (f s)) l)).sum)
        ((D.apply (inc x)).map fun y => φ (f 0 (y :: l.map inc))).sum 0 := by
      induction D.apply (inc x) with
      | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons]
        refine HasDerivAt.add ?_ ihy
        have hz := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul (hI y)
        refine hz.congr_deriv ?_
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
          zero_mul, add_zero, comap_scaled_zero hL (hins y 0)]
        rfl
    refine (((hI (inc x)).add hs).congr_of_eventuallyEq (.of_forall hfun)).congr_deriv ?_
    rw [List.map_cons, derivation_cons, koszulSign_zero_left, one_mul]
    show _ = f' _ + φ _
    rw [map_add, map_list_sum, List.map_map]
    simp only [Function.comp_def]
    rw [add_assoc, add_comm (φ (derivation D (insertion (inc x) (f 0)) (l.map inc)))]

end QuantisationTheory.BVBFV
