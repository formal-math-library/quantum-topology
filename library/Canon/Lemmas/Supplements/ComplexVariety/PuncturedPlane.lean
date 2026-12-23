/-
The punctured plane as a complex variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.CoordinateRatio
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Affine
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularMap
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The punctured plane

The plane without the origin is a complex variety, covered by two affine charts.  Its everywhere
regular functions are the polynomials in the two coordinates, so it is not affine; and it is not
compact, so it is no image of a projective variety.

## Main definitions

* `Supplements.puncturedPlane`: the plane without the origin as a complex variety.

## Main results

* `Supplements.forall_isRegularAt_puncturedPlane_iff`: the everywhere regular functions.
* `Supplements.not_isAffineChart_puncturedPlane`: the punctured plane is not affine.
* `Supplements.not_surjective_of_isRegularMap_puncturedPlane`: it is not projective.
-/

open Module.Grassmannian MvPolynomial FurtherNotions Set Topology Filter

namespace Supplements

/-- The points of the plane without the origin. -/
abbrev PuncturedPlane : Type := {v : Fin 2 → ℂ // v ≠ 0}

/-- The function is a quotient of polynomials, the denominator not zero at the point. -/
def IsPlaneQuotient (z : PuncturedPlane → ℂ) (x : PuncturedPlane) : Prop :=
  ∃ P Q : MvPolynomial (Fin 2) ℂ, eval x.1 Q ≠ 0 ∧ ∀ y, eval y.1 Q * z y = eval y.1 P

/-- The part of the plane where a coordinate is not zero, with the inverse of the coordinate. -/
noncomputable def planeChart (i : Fin 2) (v : PuncturedPlane) : Fin 3 → ℂ :=
  ![v.1 0, v.1 1, (v.1 i)⁻¹]

/-- A polynomial in the coordinates and the inverse of one of them is a polynomial in the
coordinates up to a power of that coordinate. -/
theorem exists_eval_planeChart (i : Fin 2) (P : MvPolynomial (Fin 3) ℂ) :
    ∃ (N : ℕ) (P' : MvPolynomial (Fin 2) ℂ), ∀ v : PuncturedPlane, v.1 i ≠ 0 →
      v.1 i ^ N * eval (planeChart i v) P = eval v.1 P' := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨N, P', hP⟩ := hP
    obtain ⟨N', Q', hQ⟩ := hQ
    refine ⟨N + N', X i ^ N' * P' + X i ^ N * Q', fun v hv => ?_⟩
    simp [← hP v hv, ← hQ v hv]
    ring
  | mul_X P j hP =>
    obtain ⟨N, P', hP⟩ := hP
    fin_cases j
    · exact ⟨N, P' * X 0, fun v hv => by simp [← hP v hv, planeChart, mul_assoc]⟩
    · exact ⟨N, P' * X 1, fun v hv => by simp [← hP v hv, planeChart, mul_assoc]⟩
    · refine ⟨N + 1, P', fun v hv => ?_⟩
      simp [← hP v hv, planeChart, pow_succ]
      field_simp

theorem isRegularChart_planeChart (i : Fin 2) :
    IsRegularChart IsPlaneQuotient {v | v.1 i ≠ 0} (planeChart i) := by
  have hc (j) : Continuous fun v : PuncturedPlane => v.1 j :=
    (continuous_apply j).comp continuous_subtype_val
  refine ⟨isOpen_ne_fun (hc i) continuous_const, ?_, ⟨{X (Fin.castSucc i) * X 2 - 1}, ?_⟩,
    fun x hx z => ⟨?_, ?_⟩⟩
  · refine IsEmbedding.of_comp (g := fun w : Fin 3 → ℂ => ![w 0, w 1])
      (continuous_pi (Fin.forall_fin_succ.2 ⟨(hc 0).comp continuous_subtype_val,
        Fin.forall_fin_two.2 ⟨(hc 1).comp continuous_subtype_val,
          ((hc i).comp continuous_subtype_val).inv₀ Subtype.prop⟩⟩)) (by fun_prop) ?_
    · convert IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal using 1
      ext v j
      fin_cases j <;> rfl
  · ext w
    simp only [mem_image, mem_ofPred_eq, mem_singleton_iff, forall_eq, map_sub, map_mul, eval_X,
      map_one, sub_eq_zero]
    constructor
    · rintro ⟨v, hv, rfl⟩
      fin_cases i <;> simpa [planeChart] using mul_inv_cancel₀ hv
    · intro h
      have h0 := left_ne_zero_of_mul_eq_one h
      refine ⟨⟨![w 0, w 1], fun hw => h0 ?_⟩, ?_, ?_⟩
      · have := congrFun hw i
        fin_cases i <;> simpa using this
      · fin_cases i <;> simpa using h0
      · ext j
        fin_cases j
        · rfl
        · rfl
        · have := (eq_inv_of_mul_eq_one_right h).symm
          fin_cases i <;> simpa [planeChart] using this
  · rintro ⟨P, Q, hQ, h⟩
    let k : Fin 2 → Fin 3 := Fin.castSucc
    have key (R : MvPolynomial (Fin 2) ℂ) (v : PuncturedPlane) :
        eval (planeChart i v) (rename k R) = eval v.1 R := by
      rw [eval_rename]
      congr 2
      ext j
      fin_cases j <;> rfl
    exact ⟨rename k P, rename k Q, by rwa [key], fun y _ => by rw [key, key, h]⟩
  · rintro ⟨P, Q, hQ, h⟩
    obtain ⟨N, P', hP⟩ := exists_eval_planeChart i P
    obtain ⟨N', Q', hQ'⟩ := exists_eval_planeChart i Q
    refine ⟨X i * (X i ^ N' * P'), X i * (X i ^ N * Q'), ?_, fun y => ?_⟩
    · simp only [map_mul, map_pow, eval_X, ← hQ' x hx]
      have hx : x.1 i ≠ 0 := hx
      positivity
    · by_cases hy : y.1 i = 0
      · simp [hy]
      · simp only [map_mul, map_pow, eval_X, ← hQ' y hy, ← hP y hy, ← h y hy]
        ring

/-- The **plane without the origin**, as a complex variety. -/
noncomputable def puncturedPlane : ComplexVariety PuncturedPlane :=
  .ofRegularAt (R := IsPlaneQuotient) ⟨range fun i => {v | v.1 i ≠ 0}, finite_range _, by
    rw [sUnion_range]
    refine eq_univ_of_forall fun v => mem_iUnion.2 ?_
    exact Function.ne_iff.1 v.2, by
    rintro _ ⟨i, rfl⟩
    exact ⟨3, _, isRegularChart_planeChart i⟩⟩

theorem isRegularAt_puncturedPlane {z : PuncturedPlane → ℂ} {x : PuncturedPlane} :
    puncturedPlane.IsRegularAt z x ↔ IsPlaneQuotient z x :=
  ComplexVariety.isRegularAt_ofRegularAt _

/-- **Everywhere regular functions on the punctured plane are polynomials.** -/
theorem exists_eq_eval_of_isPlaneQuotient {z : PuncturedPlane → ℂ} (hz : ∀ x, IsPlaneQuotient z x) :
    ∃ P : MvPolynomial (Fin 2) ℂ, ∀ v, z v = eval v.1 P := by
  -- the polynomials `Q` for which `Q z` is a polynomial form an ideal without zeros but the origin
  let I : Ideal (MvPolynomial (Fin 2) ℂ) :=
    { carrier := {Q | ∃ P, ∀ v : PuncturedPlane, eval v.1 Q * z v = eval v.1 P}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro Q Q' ⟨P, hP⟩ ⟨P', hP'⟩
        exact ⟨P + P', fun v => by rw [map_add, add_mul, hP, hP', map_add]⟩
      smul_mem' := by
        rintro R Q ⟨P, hP⟩
        exact ⟨R * P, fun v => by rw [smul_eq_mul, map_mul, mul_assoc, hP, map_mul]⟩ }
  have hI (i) : ∃ (N : ℕ) (P : MvPolynomial (Fin 2) ℂ), ∀ v : PuncturedPlane,
      v.1 i ^ N * z v = eval v.1 P := by
    have h : X i ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      refine fun v hv => ?_
      by_cases h0 : v = 0
      · simp [h0]
      · obtain ⟨P, Q, hQ, hP⟩ := hz ⟨v, h0⟩
        exact absurd (by simpa using hv Q ⟨P, hP⟩) hQ
    obtain ⟨N, P, hP⟩ := h
    exact ⟨N, P, fun v => by simpa using hP v⟩
  obtain ⟨N, P, hP⟩ := hI 0
  obtain ⟨N', P', hP'⟩ := hI 1
  have h : X 1 ^ N' * P = X 0 ^ N * P' := by
    refine mul_left_cancel₀ (X_ne_zero (0 : Fin 2)) (MvPolynomial.funext fun v => ?_)
    by_cases h0 : v = 0
    · simp [h0]
    · have h1 := hP ⟨v, h0⟩
      have h2 := hP' ⟨v, h0⟩
      simp only [map_mul, map_pow, eval_X, ← h1, ← h2]
      ring
  have hX : ¬ (X 0 : MvPolynomial (Fin 2) ℂ) ∣ X 1 ^ N' := by
    rintro ⟨R, hR⟩
    simpa using congrArg (eval ![0, 1]) hR
  obtain ⟨R, rfl⟩ := X_prime.pow_dvd_of_dvd_mul_left N hX ⟨P', h⟩
  have h' : X 1 ^ N' * R = P' := mul_left_cancel₀ (pow_ne_zero N (X_ne_zero (0 : Fin 2)))
    (by rw [← h]; ring)
  refine ⟨R, fun v => ?_⟩
  by_cases h0 : v.1 0 = 0
  · have h1 : v.1 1 ≠ 0 := fun h1 => v.2 (by ext i; fin_cases i <;> simpa)
    refine mul_left_cancel₀ (pow_ne_zero N' h1) ((hP' v).trans ?_)
    rw [← h', map_mul, map_pow, eval_X]
  · refine mul_left_cancel₀ (pow_ne_zero N h0) ((hP v).trans ?_)
    rw [map_mul, map_pow, eval_X]

/-- The functions that are regular everywhere on the punctured plane are the polynomials. -/
theorem forall_isRegularAt_puncturedPlane_iff {z : PuncturedPlane → ℂ} :
    (∀ x, puncturedPlane.IsRegularAt z x) ↔
      ∃ P : MvPolynomial (Fin 2) ℂ, ∀ v, z v = eval v.1 P :=
  ⟨fun h => exists_eq_eval_of_isPlaneQuotient fun x => isRegularAt_puncturedPlane.1 (h x),
    fun ⟨P, hP⟩ x => isRegularAt_puncturedPlane.2 ⟨P, 1, by simp, by simp [hP]⟩⟩

/-- The points `(1 / (n + 1), 0)` of the punctured plane. -/
noncomputable def nearOrigin (n : ℕ) : PuncturedPlane :=
  ⟨Pi.single 0 (1 / (n + 1 : ℂ)), by
    simpa using (Nat.cast_add_one_ne_zero n : (n + 1 : ℂ) ≠ 0)⟩

theorem tendsto_nearOrigin : Tendsto (fun n => (nearOrigin n).1) atTop (𝓝 0) := by
  have h := (continuous_single (A := fun _ : Fin 2 => ℂ) 0).continuousAt.tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  rwa [Pi.single_zero] at h

/-- The points `(1 / (n + 1), 0)` have no limit in the punctured plane. -/
theorem not_tendsto_nearOrigin (x : PuncturedPlane) : ¬ Tendsto nearOrigin atTop (𝓝 x) := fun h =>
  x.2 (tendsto_nhds_unique ((continuous_subtype_val.tendsto x).comp h) tendsto_nearOrigin)

/-- **The punctured plane is not affine.** -/
theorem not_isAffineChart_puncturedPlane {n : ℕ} (f : PuncturedPlane → Fin n → ℂ) :
    ¬ IsAffineChart puncturedPlane.regular univ f := by
  intro h
  have hf := h.isRegularChart
  have hF (j) : ∃ P : MvPolynomial (Fin 2) ℂ, ∀ v, f v j = eval v.1 P :=
    forall_isRegularAt_puncturedPlane_iff.1 fun x => by
      simpa using hf.isRegularAt_eval (mem_univ x) (X j)
  choose F hF using hF
  -- the coordinates of the chart have a limit at the origin, which is the image of a point
  have ht : Tendsto (fun k => f (nearOrigin k)) atTop (𝓝 fun j => eval 0 (F j)) :=
    tendsto_pi_nhds.2 fun j => by
      simp only [hF]
      exact ((MvPolynomial.continuous_eval (F j)).tendsto 0).comp tendsto_nearOrigin
  have hc : IsClosed (f '' univ) := by
    obtain ⟨S, hS⟩ := hf.2.2.1
    rw [hS, ofPred_forall]
    refine isClosed_iInter fun P => ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (MvPolynomial.continuous_eval P) continuous_const
  obtain ⟨x, -, hx⟩ := hc.mem_of_tendsto ht (Eventually.of_forall fun k => ⟨_, trivial, rfl⟩)
  have he : IsEmbedding f := hf.2.1.comp (Homeomorph.Set.univ PuncturedPlane).symm.isEmbedding
  exact not_tendsto_nearOrigin x (he.tendsto_nhds_iff.2 (hx ▸ ht))

attribute [local instance] Module.Grassmannian.classicalTopology

/-- **The punctured plane is no image of a projective variety**, so it is not projective. -/
theorem not_surjective_of_isRegularMap_puncturedPlane {n a b : ℕ}
    {Z : Set (Module.Grassmannian ℂ (Fin n → ℂ) a × Module.Grassmannian ℂ (Fin n → ℂ) b)}
    (hZ : IsZariskiClosedPair Z) {ε : Z → PuncturedPlane}
    (hε : (ComplexVariety.ofPair hZ).IsRegularMap puncturedPlane fun s => (ε s : OnePoint _)) :
    ¬ Function.Surjective ε := by
  intro hs
  rw [puncturedPlane.isRegularMap_iff, WeightFiltration.isRegularAt_ofPair] at hε
  have hc : Continuous fun s => (ε s).1 :=
    continuous_pi fun j => continuous_iff_continuousAt.2 fun s =>
      WeightFiltration.IsQuotientAt.continuousAt continuous_subtype_val
        (hε s _ rfl (fun t => t.elim 0 fun v => v.1 j)
          (isRegularAt_puncturedPlane.2 ⟨X j, 1, by simp, fun y => by simp⟩))
  have := hZ.compactSpace
  obtain ⟨s, hs⟩ := (isCompact_range hc).isClosed.mem_of_tendsto tendsto_nearOrigin
    (Eventually.of_forall fun n => (hs (nearOrigin n)).imp fun s hs => congrArg Subtype.val hs)
  exact (ε s).2 hs

end Supplements
