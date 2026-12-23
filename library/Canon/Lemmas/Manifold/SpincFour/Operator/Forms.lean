/-
The coefficients of one-forms, functions and self-dual two-forms, and the codifferential.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Operator
import Canon.Lemmas.Manifold.HodgeDecomposition.SelfDualCoefficients
import Canon.Lemmas.Manifold.SpincFour.Operator.FormModel
import Canon.Manifold.SelfDual

/-!
# Forms of the half de Rham complex in positive frames

A one-form and a pair of a self-dual two-form and a number have four coefficients in a positive
orthonormal frame, parts of the coefficients of forms of all degrees.

## Main definitions

* `Manifold.selfDualSubmodule g o x`: the self-dual two-forms at a point.
* `Manifold.oneFormCoeff L a`, `Manifold.selfDualCoeff L w`: the coefficients in a frame `L`.
* `Manifold.codifferentialOne g o a`: the function `d*a = -⋆d⋆a` of a one-form.

## Main results

* `Manifold.oneFormCoeff_eq_oneProj`, `Manifold.selfDualCoeff_eq_selfDualProj`: the coefficients
  from those of forms of all degrees.
* `Manifold.IsPosOrthoFrame.inner_oneFormCoeff`, `Manifold.IsPosOrthoFrame.inner_selfDualCoeff`:
  inner products do not depend on the frame.
-/

open Module Set Filter Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FormCoeff

/-- Euclidean four-space. -/
private abbrev V4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coefficients of a one-form have degree one. -/
theorem degree_one_oneEmbed (p : V4) : degree 1 (oneEmbed p) = oneEmbed p := by
  ext S
  rw [degree_apply]
  split_ifs with hS
  · rfl
  · rw [oneEmbed_apply]
    refine (Finset.sum_eq_zero fun k _ => if_neg ?_).symm
    rintro rfl
    exact hS (Finset.card_singleton k)

/-- Coefficients of degree one are those of their one-form part. -/
theorem oneEmbed_oneProj {u : Coeff 4} (hu : degree 1 u = u) : oneEmbed (oneProj u) = u := by
  ext S
  rw [oneEmbed_apply]
  conv_rhs => rw [← hu, degree_apply]
  split_ifs with hS
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
    simp
  · refine Finset.sum_eq_zero fun k _ => if_neg ?_
    rintro rfl
    exact hS (Finset.card_singleton k)

/-- The values of the sign of the star on pairs. -/
theorem starSign_pairs : starSign ({0, 1} : Finset (Fin 4)) = 1 ∧
    starSign ({2, 3} : Finset (Fin 4)) = 1 ∧ starSign ({0, 2} : Finset (Fin 4)) = -1 ∧
    starSign ({1, 3} : Finset (Fin 4)) = -1 ∧ starSign ({0, 3} : Finset (Fin 4)) = 1 ∧
    starSign ({1, 2} : Finset (Fin 4)) = 1 := by
  have hs : ∀ S : Finset (Fin 4), starSign S =
      ((∏ a ∈ S, HodgeRiemann.Coord.placeSign a Sᶜ : ℤ) : ℝ) := fun S => by
    simp [starSign, shuffleSign, posSign]
  simp +decide [hs, HodgeRiemann.Coord.placeSign]

/-- The subsets of four indices of size two or zero. -/
theorem eq_pair_cases : ∀ S : Finset (Fin 4), (S.card = 0 → S = ∅) ∧ (S.card = 2 → S = {0, 1} ∨
    S = {2, 3} ∨ S = {0, 2} ∨ S = {1, 3} ∨ S = {0, 3} ∨ S = {1, 2}) := by
  decide

/-- The coefficients of a function and a self-dual form have degree zero or two. -/
theorem degree_selfDualEmbed (p : V4) :
    degree 0 (selfDualEmbed p) + degree 2 (selfDualEmbed p) = selfDualEmbed p := by
  ext S
  simp only [PiLp.add_apply, degree_apply]
  split_ifs with h0 h2 h2
  · omega
  · rw [add_zero]
  · rw [zero_add]
  · rw [selfDualEmbed_apply]
    have hS : S ≠ ∅ ∧ S ≠ {0, 1} ∧ S ≠ {2, 3} ∧ S ≠ {0, 2} ∧ S ≠ {1, 3} ∧ S ≠ {0, 3} ∧
        S ≠ {1, 2} := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
        first | exact h0 (by decide) | exact h2 (by decide)
    simp [hS]

/-- The two-form part of the embedding is self-dual. -/
theorem star_degree_two_selfDualEmbed (p : V4) :
    star (degree 2 (selfDualEmbed p)) = degree 2 (selfDualEmbed p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := starSign_pairs
  ext S
  rw [star_apply, degree_apply, degree_apply, Finset.card_compl, Fintype.card_fin]
  by_cases hS : S.card = 2
  · rw [if_pos (by rw [hS]), if_pos hS]
    have c1 : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
    have c2 : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by decide
    have c3 : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
    have c4 : ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} := by decide
    have c5 : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
    have c6 : ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} := by decide
    rcases (eq_pair_cases S).2 hS with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [selfDualEmbed_apply, c1, c2, c3, c4, c5, c6, h1, h2, h3, h4, h5, h6]
  · have := (Finset.card_le_univ S).trans (Fintype.card_fin 4).le
    rw [if_neg hS, if_neg (by omega), mul_zero]

/-- Coefficients of degrees zero and two, self-dual in degree two, are determined by their
projection. -/
theorem selfDualEmbed_selfDualProj {u : Coeff 4} (hu : degree 0 u + degree 2 u = u)
    (hs : star (degree 2 u) = degree 2 u) : selfDualEmbed (selfDualProj u) = u := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := starSign_pairs
  have hstar : ∀ S : Finset (Fin 4), S.card = 2 → starSign Sᶜ * u Sᶜ = u S := fun S hS => by
    have h := congrArg (fun w : Coeff 4 => w S) hs
    simp only [star_apply, degree_apply, Finset.card_compl, Fintype.card_fin, hS] at h
    simpa using h
  have e1 := hstar {0, 1} (by decide)
  have e2 := hstar {0, 2} (by decide)
  have e3 := hstar {0, 3} (by decide)
  rw [show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide, h2, one_mul] at e1
  rw [show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} by decide, h4, neg_one_mul] at e2
  rw [show ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} by decide, h6, one_mul] at e3
  ext S
  by_cases h0 : S.card = 0
  · obtain rfl := (eq_pair_cases S).1 h0
    simp +decide [selfDualEmbed_apply, selfDualProj_apply]
  by_cases hS : S.card = 2
  · rcases (eq_pair_cases S).2 hS with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [selfDualEmbed_apply, selfDualProj_apply] <;> linarith
  · have hz : u S = 0 := by
      rw [← hu]
      simp [degree_apply, h0, hS]
    rw [hz, ← degree_selfDualEmbed]
    simp [degree_apply, h0, hS]

end FormCoeff

namespace Manifold

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

variable (g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x))
  (o : Manifold.Orientation (𝓡 4) M)

/-- The self-dual two-forms at a point. -/
def selfDualSubmodule (x : M) : Submodule ℝ (TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
  LinearMap.eqLocus
    (open Classical in LinearMap.proj x ∘ₗ hodgeStar g o 2 ∘ₗ
      LinearMap.single ℝ (fun y : M => TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ) x)
    LinearMap.id

/-- The codifferential `d*a = -⋆d⋆a` of a one-form, as a function. -/
def codifferentialOne (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) : ℝ :=
  codiff g o 0 a x ![]

variable {g o}

/-- Being self-dual at a point depends only on the value there. -/
theorem mem_selfDualSubmodule_iff (β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)
    (x : M) : β x ∈ selfDualSubmodule g o x ↔ hodgeStar g o 2 β x = β x := by
  classical
  simp [selfDualSubmodule, LinearMap.mem_eqLocus, hodgeStar]

/-- A form of one degree among the forms of all degrees. -/
abbrev singleDegree {x : M} (q : ℕ) :
    (TangentSpace (𝓡 4) x [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] FormsAt 4 x :=
  LinearMap.single ℝ (fun q => TangentSpace (𝓡 4) x [⋀^Fin q]→L[ℝ] ℝ) q

/-- The number as a form of degree zero. -/
def zeroFormOf {x : M} : ℝ →ₗ[ℝ] TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] ℝ where
  toFun r := ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 4) x) (Fin 0) r
  map_add' r r' := by ext; simp
  map_smul' r r' := by ext; simp

/-- The coefficients of a one-form in a frame. -/
def oneFormCoeff {x : M} (L : E4 →L[ℝ] TangentSpace (𝓡 4) x) :
    (TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) →ₗ[ℝ] E4 :=
  FormCoeff.oneProj.toLinearMap ∘ₗ pointCoeff L ∘ₗ singleDegree 1

/-- The coefficients of a two-form and a number in a frame. -/
def selfDualCoeff {x : M} (L : E4 →L[ℝ] TangentSpace (𝓡 4) x) :
    (TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) × ℝ →ₗ[ℝ] E4 :=
  FormCoeff.selfDualProj.toLinearMap ∘ₗ pointCoeff L ∘ₗ
    (singleDegree 2).coprod (singleDegree 0 ∘ₗ zeroFormOf)

/-- The value of a number as a form of degree zero. -/
def scalarPart {x : M} : (TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun w := w ![]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsManifold (𝓡 4) ∞ M] in
/-- A form of degree zero is its number. -/
@[simp]
theorem zeroFormOf_scalarPart {x : M} (w : TangentSpace (𝓡 4) x [⋀^Fin 0]→L[ℝ] ℝ) :
    zeroFormOf (scalarPart w) = w :=
  ContinuousAlternatingMap.ext fun v => by
    simp [zeroFormOf, scalarPart, Subsingleton.elim v ![]]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The number of a form made from a number. -/
@[simp]
theorem scalarPart_zeroFormOf {x : M} (r : ℝ) : scalarPart (zeroFormOf (x := x) r) = r := by
  simp [zeroFormOf, scalarPart]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A coefficient of forms of all degrees only depends on the form of its degree. -/
theorem pointCoeff_apply_congr {x : M} (L : E4 →L[ℝ] TangentSpace (𝓡 4) x) {w w' : FormsAt 4 x}
    {S : Finset (Fin 4)} {k : ℕ} (hS : S.card = k) (h : w k = w' k) :
    pointCoeff L w S = pointCoeff L w' S := by
  subst hS
  simp [pointCoeff, FormCoeff.formCoeff, h]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A form of one degree has coefficients of that degree. -/
theorem degree_pointCoeff {x : M} (L : E4 →L[ℝ] TangentSpace (𝓡 4) x) (k : ℕ)
    (w : FormsAt 4 x) :
    FormCoeff.degree k (pointCoeff L w) = pointCoeff L (singleDegree k (w k)) := by
  ext S
  rw [FormCoeff.degree_apply]
  split_ifs with h
  · exact pointCoeff_apply_congr L h (by simp)
  · rw [pointCoeff_apply_congr L (w' := 0) rfl (by simp [h])]
    simp [pointCoeff, FormCoeff.formCoeff]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The coefficients of a one-form from those of forms of all degrees. -/
theorem oneFormCoeff_eq_oneProj {x : M} (L : E4 →L[ℝ] TangentSpace (𝓡 4) x) (w : FormsAt 4 x) :
    oneFormCoeff L (w 1) = FormCoeff.oneProj (pointCoeff L w) := by
  ext k
  show pointCoeff L _ {k} = pointCoeff L w {k}
  exact pointCoeff_apply_congr L (Finset.card_singleton k) (by simp)

omit [IsManifold (𝓡 4) ∞ M] in
/-- The coefficients of a two-form and a number from those of forms of all degrees. -/
theorem selfDualCoeff_eq_selfDualProj {x : M} (L : E4 →L[ℝ] TangentSpace (𝓡 4) x)
    (w : FormsAt 4 x) :
    selfDualCoeff L (w 2, scalarPart (w 0)) = FormCoeff.selfDualProj (pointCoeff L w) := by
  have key : ∀ S : Finset (Fin 4), S.card = 0 ∨ S.card = 2 →
      pointCoeff L (singleDegree 2 (w 2) + singleDegree 0 (zeroFormOf (scalarPart (w 0)))) S =
        pointCoeff L w S := fun S hS => by
    rcases hS with h | h <;> exact pointCoeff_apply_congr L h (by simp)
  show FormCoeff.selfDualProj
    (pointCoeff L (singleDegree 2 (w 2) + singleDegree 0 (zeroFormOf (scalarPart (w 0))))) = _
  rw [FormCoeff.selfDualProj_apply, FormCoeff.selfDualProj_apply, key ∅ (.inl rfl),
    key {0, 1} (.inr rfl), key {2, 3} (.inr rfl), key {0, 2} (.inr rfl), key {1, 3} (.inr rfl),
    key {0, 3} (.inr rfl), key {1, 2} (.inr rfl)]

namespace IsPosOrthoFrame

variable {x : M} {L L' : E4 →L[ℝ] TangentSpace (𝓡 4) x}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The coefficients of a one-form are those of a form of degree one. -/
theorem oneEmbed_oneFormCoeff (L : E4 →L[ℝ] TangentSpace (𝓡 4) x)
    (a : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :
    FormCoeff.oneEmbed (oneFormCoeff L a) = pointCoeff L (singleDegree 1 a) := by
  refine FormCoeff.oneEmbed_oneProj ?_
  show FormCoeff.degree 1 (pointCoeff L (singleDegree 1 a)) = _
  rw [degree_pointCoeff]
  simp

/-- The coefficients of a self-dual form and a number are those of a form of all degrees. -/
theorem selfDualEmbed_selfDualCoeff (hL : IsPosOrthoFrame g o x L)
    {w : (TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) × ℝ} (hw : w.1 ∈ selfDualSubmodule g o x) :
    FormCoeff.selfDualEmbed (selfDualCoeff L w) =
      pointCoeff L (singleDegree 2 w.1 + singleDegree 0 (zeroFormOf w.2)) := by
  refine FormCoeff.selfDualEmbed_selfDualProj ?_ ?_
  · simp only [LinearMap.comp_apply, LinearMap.coprod_apply]
    rw [degree_pointCoeff, degree_pointCoeff, ← map_add]
    simp [add_comm]
  · simp only [LinearMap.comp_apply, LinearMap.coprod_apply]
    rw [degree_pointCoeff]
    simp only [Pi.add_apply, singleDegree, LinearMap.coe_single, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (2 : ℕ) ≠ 0 by decide), add_zero]
    rw [pointCoeff_apply, ← hL.formCoeff_pointStar]
    refine congrArg FormCoeff.formCoeff (funext fun q => ?_)
    refine congrArg (fun v => ContinuousAlternatingMap.compContinuousLinearMap v L) ?_
    classical
    let β : (y : M) → TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ := Pi.single x w.1
    have hx : β x = w.1 := by simp [β]
    have hβ : hodgeStar g o 2 β x = β x := (mem_selfDualSubmodule_iff β x).1 (hx ▸ hw)
    by_cases hq : q = 2
    · subst hq
      have h : pointStar g o x (fun j => singleDegree 2 (β x) j) 2 =
          hodgeStar g o 2 (fun y => singleDegree 2 (β y) 2) x := rfl
      simp only [singleDegree, LinearMap.coe_single, Pi.single_eq_same, hx] at h ⊢
      exact h.trans (hβ.trans hx)
    · have h4 : (4 - q) ≠ 2 := by omega
      simp [pointStar, Pi.single_eq_of_ne h4, Pi.single_eq_of_ne hq]

/-- The inner product of one-forms does not depend on the frame. -/
theorem inner_oneFormCoeff (hL : IsPosOrthoFrame g o x L) (hL' : IsPosOrthoFrame g o x L')
    (a a' : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :
    ⟪oneFormCoeff L' a, oneFormCoeff L' a'⟫ = ⟪oneFormCoeff L a, oneFormCoeff L a'⟫ := by
  rw [← FormCoeff.inner_oneEmbed, ← FormCoeff.inner_oneEmbed (oneFormCoeff L a),
    oneEmbed_oneFormCoeff, oneEmbed_oneFormCoeff, oneEmbed_oneFormCoeff, oneEmbed_oneFormCoeff,
    hL.inner_pointCoeff hL']

/-- The inner product of self-dual forms and numbers does not depend on the frame. -/
theorem inner_selfDualCoeff (hL : IsPosOrthoFrame g o x L) (hL' : IsPosOrthoFrame g o x L')
    {w w' : (TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) × ℝ}
    (hw : w.1 ∈ selfDualSubmodule g o x) (hw' : w'.1 ∈ selfDualSubmodule g o x) :
    ⟪selfDualCoeff L' w, selfDualCoeff L' w'⟫ = ⟪selfDualCoeff L w, selfDualCoeff L w'⟫ := by
  have h0 : ∀ (K : E4 →L[ℝ] TangentSpace (𝓡 4) x) (u : (TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) × ℝ),
      selfDualCoeff K u 0 = u.2 := fun K u => by
    show FormCoeff.selfDualProj (pointCoeff K _) 0 = _
    rw [FormCoeff.selfDualProj_apply]
    simp only [LinearMap.coprod_apply, LinearMap.comp_apply, Matrix.cons_val_zero]
    rw [pointCoeff_apply_congr K (w' := singleDegree 0 (zeroFormOf u.2)) rfl (by simp)]
    simp [pointCoeff, FormCoeff.formCoeff, zeroFormOf]
    rfl
  rw [← FormCoeff.inner_selfDualEmbed, ← FormCoeff.inner_selfDualEmbed (selfDualCoeff L w),
    hL.selfDualEmbed_selfDualCoeff hw, hL.selfDualEmbed_selfDualCoeff hw',
    hL'.selfDualEmbed_selfDualCoeff hw, hL'.selfDualEmbed_selfDualCoeff hw',
    hL.inner_pointCoeff hL', h0, h0, h0, h0]

end IsPosOrthoFrame

end Manifold

end
