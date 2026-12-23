/-
Finiteness of the fillings of a module with the relations of the figure-eight complement.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightRelation
import Canon.Lemmas.Skein.SurgeryFilling.Reduction
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Fillings with the relations of the figure-eight complement

Let the boundary torus act on a module with a vector killed by the relation of the figure-eight
knot, and three elements which span over the meridian and which a matrix with determinant of
degree five with invertible leading coefficient moves into three translates of that vector. A
surjection which factors through a glued solid torus at a slope `p / q` other than `0` and `±4`
then has a finitely generated target.

## Main results

* `Skein.moduleFinite_filling_of_figureEight_relations`
-/

noncomputable section

open Polynomial

namespace Skein

open QuantumTorus DAHA.RankOne

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The sum of a list of terms is its top term up to lower terms. -/
theorem list_sum_sub_mem_lowerSpan {a p d : ℤ} (L : List (R × (ℤ × ℤ))) (i : Fin L.length)
    (h : ∀ j, j ≠ i → |coreDegree a p (L.get j).2| < d) :
    (L.map fun cv => cv.1 • threaded A detForm cv.2).sum -
      (L.get i).1 • threaded A detForm (L.get i).2 ∈ lowerSpan A a p d := by
  classical
  rw [← Fin.sum_univ_fun_getElem, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [List.get_eq_getElem, add_sub_cancel_left]
  exact sum_mem fun j hj => Submodule.smul_mem _ _ <| threaded_mem_lowerSpan A a p <| by
    simpa using h j (Finset.ne_of_mem_erase hj)

/-- The relation element has a single term of largest degree, with coefficient a unit, at every
slope `p / q` with `q ≠ 0` and `p ≠ ±4 q`, `p` positive. -/
theorem exists_top_relationElement {p : ℕ} {q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h4 : (p : ℤ) ≠ 4 * q) (h4' : (p : ℤ) ≠ -(4 * q)) :
    ∃ (u₀ : ℤ × ℤ) (c : Rˣ), coreDegree q (p : ℤ) u₀ ≠ 0 ∧
      FigureEight.relationElement A - (c : R) • threaded A detForm u₀ ∈
        lowerSpan A q (p : ℤ) |coreDegree q (p : ℤ) u₀| := by
  have hlen : (FigureEight.relationTerms A).length = 15 := rfl
  have key : ∀ (i : Fin 15) (c : Rˣ) (u₀ : ℤ × ℤ),
      (FigureEight.relationTerms A).get (i.cast hlen.symm) = ((c : R), u₀) →
      0 < coreDegree q (p : ℤ) u₀ →
      (∀ j : Fin 15, j ≠ i →
        -coreDegree q (p : ℤ) u₀ <
            coreDegree q (p : ℤ) ((FigureEight.relationTerms A).get (j.cast hlen.symm)).2 ∧
          coreDegree q (p : ℤ) ((FigureEight.relationTerms A).get (j.cast hlen.symm)).2 <
            coreDegree q (p : ℤ) u₀) →
      ∃ (u₁ : ℤ × ℤ) (d : Rˣ), coreDegree q (p : ℤ) u₁ ≠ 0 ∧
        FigureEight.relationElement A - (d : R) • threaded A detForm u₁ ∈
          lowerSpan A q (p : ℤ) |coreDegree q (p : ℤ) u₁| := fun i c u₀ he hpos h => by
    have := list_sum_sub_mem_lowerSpan (A := A) (a := q) (p := (p : ℤ))
      (d := |coreDegree q (p : ℤ) u₀|) (FigureEight.relationTerms A) (i.cast hlen.symm)
      fun j hj => by
        rw [abs_of_pos hpos, abs_lt]
        exact h (j.cast hlen) fun e => hj (by rw [← e]; rfl)
    rw [he] at this
    exact ⟨u₀, c, hpos.ne', this⟩
  rcases lt_or_gt_of_ne hq with hq' | hq'
  · rcases lt_or_gt_of_ne h4' with h | h
    · refine key 4 (-(A ^ (-5 : ℤ))) (-7, 1) rfl (by simp only [coreDegree]; omega) fun j hj => ?_
      fin_cases j <;>
        simp [FigureEight.relationTerms, FigureEight.relationTail, coreDegree] at hj ⊢ <;> omega
    · refine key 11 (-(A ^ (-14 : ℤ))) (-3, 2) rfl (by simp only [coreDegree]; omega) fun j hj => ?_
      fin_cases j <;>
        simp [FigureEight.relationTerms, FigureEight.relationTail, coreDegree] at hj ⊢ <;> omega
  · rcases lt_or_gt_of_ne h4 with h | h
    · refine key 0 (A ^ (5 : ℤ)) (7, 1) rfl (by simp only [coreDegree]; omega) fun j hj => ?_
      fin_cases j <;>
        simp [FigureEight.relationTerms, FigureEight.relationTail, coreDegree] at hj ⊢ <;> omega
    · refine key 14 (A ^ (14 : ℤ)) (3, 2) rfl (by simp only [coreDegree]; omega) fun j hj => ?_
      fin_cases j <;>
        simp [FigureEight.relationTerms, FigureEight.relationTail, coreDegree] at hj ⊢ <;> omega

/-- The combinations of the unit and of the meridian curves of degree less than `k`. -/
def meridianLowerSpan (A : Rˣ) (k : ℤ) : Submodule R (symmetricSubalgebra A detForm) :=
  Submodule.span R (insert 1 ((fun j : ℤ => threaded A detForm (j, 0)) '' {j | |j| < k}))

/-- A meridian curve of degree less than `k` is in the lower span. -/
theorem threaded_mem_meridianLowerSpan {j k : ℤ} (h : |j| < k) :
    threaded A detForm (j, 0) ∈ meridianLowerSpan A k :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, h, rfl⟩)

/-- A power of the meridian is the curve of that degree up to lower ones. -/
theorem threaded_meridian_pow_sub_mem (k : ℕ) :
    threaded A detForm (1, 0) ^ (k + 1) - threaded A detForm ((k : ℤ) + 1, 0) ∈
      meridianLowerSpan A ((k : ℤ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hω : ∀ i : ℤ, detForm ((i, 0) : ℤ × ℤ) ((1, 0) : ℤ × ℤ) = 0 := fun i => by
      simp [TorusRep.detForm_val]
    have hprod : ∀ i : ℤ, threaded A detForm (i, 0) * threaded A detForm (1, 0) =
        threaded A detForm (i + 1, 0) + threaded A detForm (i - 1, 0) := fun i => by
      rw [threaded_mul_threaded, hω]
      simp
    have hmul : ∀ y ∈ meridianLowerSpan A ((k : ℤ) + 1),
        y * threaded A detForm (1, 0) ∈ meridianLowerSpan A ((k : ℤ) + 1 + 1) := by
      intro y hy
      refine (Submodule.span_le (p := (meridianLowerSpan A ((k : ℤ) + 1 + 1)).comap
        (LinearMap.mulRight R (threaded A detForm (1, 0))))).2 ?_ hy
      rintro _ (rfl | ⟨i, hi, rfl⟩)
      · rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply, one_mul]
        exact threaded_mem_meridianLowerSpan (by rw [abs_one]; omega)
      · rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
        have hi' : |i| < (k : ℤ) + 1 := hi
        rw [abs_lt] at hi'
        rw [hprod]
        exact add_mem (threaded_mem_meridianLowerSpan (by rw [abs_lt]; omega))
          (threaded_mem_meridianLowerSpan (by rw [abs_lt]; omega))
    have h1 := hmul _ ih
    rw [sub_mul, ← pow_succ, hprod] at h1
    have h2 : threaded A detForm ((k : ℤ) + 1 - 1, 0) ∈
        meridianLowerSpan A ((k : ℤ) + 1 + 1) :=
      threaded_mem_meridianLowerSpan (by rw [abs_lt]; omega)
    push_cast
    convert add_mem h1 h2 using 1
    abel

/-- A polynomial of degree at most five in the meridian is its term of degree five up to lower
terms, at every slope with `q ≠ 0`. -/
theorem aeval_meridian_sub_mem_lowerSpan {q p : ℤ} (hq : q ≠ 0) {P : R[X]}
    (hP : P.natDegree ≤ 5) :
    aeval (threaded A detForm (1, 0)) P - P.coeff 5 • threaded A detForm (5, 0) ∈
      lowerSpan A q p |coreDegree q p (5, 0)| := by
  have hd : ∀ j : ℤ, |coreDegree q p (j, 0)| = |q| * |j| := fun j => by
    simp [coreDegree, abs_mul]
  have hq0 := abs_pos.2 hq
  have hle : ∀ k : ℤ, k ≤ 5 →
      meridianLowerSpan A k ≤ lowerSpan A q p |coreDegree q p (5, 0)| := by
    intro k hk
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨j, hj, rfl⟩)
    · exact one_mem_lowerSpan A q p _
    · refine threaded_mem_lowerSpan A q p ?_
      rw [hd, hd]
      have : |j| < 5 := lt_of_lt_of_le hj hk
      norm_num
      nlinarith
  have hpow : ∀ k, k < 5 →
      threaded A detForm (1, 0) ^ k ∈ lowerSpan A q p |coreDegree q p (5, 0)| := by
    rintro (_ | k) hk
    · rw [pow_zero]; exact one_mem_lowerSpan A q p _
    · have h2 : threaded A detForm ((k : ℤ) + 1, 0) ∈ meridianLowerSpan A 5 :=
        threaded_mem_meridianLowerSpan (by rw [abs_lt]; omega)
      have := add_mem (hle _ (by omega) (threaded_meridian_pow_sub_mem k)) (hle 5 le_rfl h2)
      rwa [sub_add_cancel] at this
  have h5 := hle _ (by norm_num) (threaded_meridian_pow_sub_mem (A := A) 4)
  norm_num at h5
  rw [aeval_eq_sum_range' (n := 6) (by omega), Finset.sum_range_succ, add_sub_assoc, ← smul_sub]
  exact add_mem (sum_mem fun k hk => Submodule.smul_mem _ _ (hpow k (Finset.mem_range.1 hk)))
    (Submodule.smul_mem _ _ h5)

/-- **Finiteness of the fillings.** A module on which the boundary torus acts, with a vector
killed by the relation of the figure-eight knot and three elements spanning over the meridian
which a matrix with determinant of degree five with invertible leading coefficient moves into
three translates of that vector, has finitely generated images under the surjections which
factor through a glued solid torus at slope `p / q` not `±4`, the case `q = 0` needing `p = 1`. -/
theorem moduleFinite_filling_of_figureEight_relations {p : ℕ} {q r s : ℤ}
    (hrs : s * p - q * r = 1) (hp : p ≠ 0) (h4 : (p : ℤ) ≠ 4 * q) (h4' : (p : ℤ) ≠ -(4 * q))
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : symmetricSubalgebra A detForm →ₐ[R] Module.End R V) (ε : V →ₗ[R] W)
    (hε : Function.Surjective ε)
    (hfac : ∀ v, ∃ G : SolidTorusSkein R A →ₗ[R] W, ∀ x,
      ε (ρ x v) = G (solidTorusClass R A (torusGluing R A q s p r x)))
    (v₀ : V) (hz : ρ (FigureEight.relationElement A) v₀ = 0) (S : Fin 3 → V)
    (hspan : ∀ v, ∃ d : Fin 3 → R[X], v = ∑ j, aeval (ρ (threaded A detForm (1, 0))) (d j) (S j))
    (c : Matrix (Fin 3) (Fin 3) R[X])
    (hc : ∀ i, ρ (![1, threaded A detForm (0, 1), threaded A detForm (1, 1)] i) v₀ =
      ∑ j, aeval (ρ (threaded A detForm (1, 0))) (c i j) (S j))
    (hdeg : c.det.natDegree ≤ 5) (hunit : IsUnit (c.det.coeff 5)) : Module.Finite R W := by
  set μ := ρ (threaded A detForm (1, 0)) with hμ
  have hdet : q * r - s * (p : ℤ) = -1 := by linear_combination -hrs
  -- it is enough to reach the images of the polynomials in the meridian at the generators
  suffices ∃ N : Submodule R W, N.FG ∧ ∀ (P : R[X]) j, ε (aeval μ P (S j)) ∈ N by
    obtain ⟨N, hN, hmem⟩ := this
    have htop : N = ⊤ := eq_top_iff.2 fun w _ => by
      obtain ⟨v, rfl⟩ := hε w
      obtain ⟨d, rfl⟩ := hspan v
      rw [map_sum]
      exact sum_mem fun j _ => hmem _ j
    exact ⟨htop ▸ hN⟩
  have haeval : ∀ P : R[X], aeval μ P = ρ (aeval (threaded A detForm (1, 0)) P) := fun P =>
    (aeval_algHom_apply ρ _ P).symm ▸ rfl
  by_cases hq : q = 0
  · subst hq
    refine ⟨Submodule.span R (Set.range fun j => ε (S j)),
      Submodule.fg_span (Set.finite_range _), fun P j => ?_⟩
    obtain ⟨t, ht⟩ : ∃ t : R, solidTorusClass R A
        (torusGluing R A 0 s p r (threaded A detForm (1, 0))) = t • solidTorusClass R A 1 := by
      have h := solidTorusClass_gluing_mem_coreSpan (A := A) (a := 0) (p := (p : ℤ)) (b := s)
        (r := r) (n := 0) (u := (1, 0)) (by simp [coreDegree])
      rw [coreSpan, show Set.Iic 0 = ({0} : Set ℕ) from Set.ext fun x => Nat.le_zero, Set.image_singleton,
        Submodule.mem_span_singleton] at h
      obtain ⟨t, ht⟩ := h
      exact ⟨t, by rw [← ht, pow_zero]⟩
    have hstep : ∀ v, ε (μ v) = t • ε v := fun v => by
      obtain ⟨G, hG⟩ := hfac v
      have h1 := hG 1
      rw [map_one, torusGluing_one] at h1
      rw [hμ, hG, ht, map_smul, ← h1]
      rfl
    induction P using Polynomial.induction_on with
    | C a =>
      rw [aeval_C, Module.algebraMap_end_apply, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    | add P P' hP hP' => rw [map_add, LinearMap.add_apply, map_add]; exact add_mem hP hP'
    | monomial n a h =>
      rw [pow_succ', mul_left_comm, map_mul, aeval_X, Module.End.mul_apply, hstep]
      exact Submodule.smul_mem _ _ h
  obtain ⟨u₀, u, hu, hzu⟩ := exists_top_relationElement (A := A) hp hq h4 h4'
  obtain ⟨N₀, hN₀, hx₀⟩ := exists_fg_forall_mem_sup hdet ρ ε v₀ (hfac v₀) hu hzu ⊥ fun x => by
    rw [map_mul, Module.End.mul_apply, hz, map_zero, map_zero]
    exact zero_mem _
  simp only [bot_sup_eq] at hx₀
  set th := threaded A detForm (1, 0)
  set w := ![1, threaded A detForm (0, 1), threaded A detForm (1, 1)]
  -- the determinant moves every generator into the translates of the vector
  have hrel : ∀ j, ∃ y, ρ (aeval th c.det) (S j) = ρ y v₀ := fun j => by
    refine ⟨∑ i, aeval th (c.adjugate j i) * w i, ?_⟩
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_mul, Module.End.mul_apply, ← haeval, hc, map_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · rw [show ∑ i, aeval μ (c.adjugate j i) (aeval μ (c i j) (S j)) =
        aeval μ (∑ i, c.adjugate j i * c i j) (S j) by simp,
        show ∑ i, c.adjugate j i * c i j = c.det from
          (congrFun (congrFun c.adjugate_mul j) j).trans (by simp)]
    · intro k _ hk
      rw [show ∑ i, aeval μ (c.adjugate j i) (aeval μ (c i k) (S k)) =
        aeval μ (∑ i, c.adjugate j i * c i k) (S k) by simp,
        show ∑ i, c.adjugate j i * c i k = 0 from
          (congrFun (congrFun c.adjugate_mul j) k).trans (by simp [Matrix.one_apply_ne hk.symm]),
        map_zero, LinearMap.zero_apply]
    · simp
  have hj : ∀ j, ∃ N : Submodule R W, N.FG ∧ ∀ x, ε (ρ x (S j)) ∈ N₀ ⊔ N := fun j => by
    obtain ⟨y, hy⟩ := hrel j
    refine exists_fg_forall_mem_sup hdet ρ ε (S j) (hfac _) (u₀ := (5, 0)) (c := hunit.unit)
      (by simp [coreDegree, hq]) (aeval_meridian_sub_mem_lowerSpan hq hdeg) N₀ fun x => ?_
    show ε (ρ (x * aeval th c.det) (S j)) ∈ N₀
    rw [map_mul, Module.End.mul_apply, hy, ← Module.End.mul_apply, ← map_mul]
    exact hx₀ _
  choose N hN hxN using hj
  refine ⟨N₀ ⊔ ⨆ j, N j, hN₀.sup (Submodule.fg_iSup _ hN), fun P j => ?_⟩
  rw [haeval]
  exact sup_le_sup_left (le_iSup N j) _ (hxN j _)

end Skein

end
