/-
The value of two residual coordinates paired along the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Quadratic
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingValues
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreLocal

/-!
# The value of a pair of residual coordinates at the seam

A `B`-coordinate of the second piece and an `A`-coordinate of the first are paired with one order
of the form of the seam.  The quadratic functional of these values is that of the seam, and the
values are signs times the integrals of the representatives over the seam.

## Main definitions

* `QuantisationTheory.BVBFV.seamValue`: the value.

## Main results

* `QuantisationTheory.BVBFV.crossedQuadratic_seamValue`
* `QuantisationTheory.BVBFV.seamValue_eq_crossValue`
* `QuantisationTheory.BVBFV.seamFibre_zero_eq_integral`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set
open scoped Manifold ContDiff
open MeasureTheory
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {ι : Type}

open Classical in
/-- **The value of a pair**: `i` times one order of the form of the seam, for a `B`-coordinate of
the second piece and an `A`-coordinate of the first. -/
def seamValue : (gluedVariables c₁ c₂ Gl ι).Point → (gluedVariables c₁ c₂ Gl ι).Point → ℂ
  | ⟨Sum.inl (false, i, Sum.inr r), v⟩, ⟨Sum.inl (true, i', Sum.inl r'), v'⟩ =>
      if i = i' then
        Complex.I * ((show ℝ from v) * (show ℝ from v') *
          Gl.seamLinear (pairVector c₁ c₂ (false, Sum.inr r)).1
            (pairVector c₁ c₂ (true, Sum.inl r')).1 (pairVector c₁ c₂ (false, Sum.inr r)).2
            (pairVector c₁ c₂ (true, Sum.inl r')).2 : ℝ)
      else 0
  | _, _ => 0

/-- A form of the seam between basis vectors lives on a `B`-coordinate of the second piece and an
`A`-coordinate of the first. -/
theorem seamLinear_pairVector_eq_zero (y y' : Bool × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res))
    (h : ∀ r r', ¬(y = (false, Sum.inr r) ∧ y' = (true, Sum.inl r'))) :
    Gl.seamLinear (pairVector c₁ c₂ y).1 (pairVector c₁ c₂ y').1 (pairVector c₁ c₂ y).2
      (pairVector c₁ c₂ y').2 = 0 := by
  refine Gl.seamLinear_eq_zero fun p q _ _ _ => ?_
  suffices h0 : compB P₂ (pairVector c₁ c₂ y).1 q (pairVector c₁ c₂ y).2.2 = 0 ∨
      compA P₁ (pairVector c₁ c₂ y').1 p (pairVector c₁ c₂ y').2.1 = 0 by
    rcases h0 with h0 | h0 <;> simp [h0]
  obtain ⟨_ | _, ⟨d, r⟩ | ⟨d, r⟩⟩ := y <;> obtain ⟨_ | _, ⟨d', r'⟩ | ⟨d', r'⟩⟩ := y'
  case false.inr.true.inl => exact (h _ _ ⟨rfl, rfl⟩).elim
  all_goals first
    | exact Or.inl (map_zero _)
    | exact Or.inl (compB_residualA ..)
    | exact Or.inr (map_zero _)
    | exact Or.inr (compA_residualB ..)

open Classical in
/-- The value of two residual coordinates is one order of the form of the seam. -/
theorem seamValue_inl (y y' : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) (v v' : ℝ) :
    seamValue Gl c₁ c₂ (⟨Sum.inl y, v⟩ : (gluedVariables c₁ c₂ Gl ι).Point) ⟨Sum.inl y', v'⟩ =
      if y.2.1 = y'.2.1 then
        Complex.I * (v * v' * Gl.seamLinear (pairVector c₁ c₂ (y.1, y.2.2)).1
          (pairVector c₁ c₂ (y'.1, y'.2.2)).1 (pairVector c₁ c₂ (y.1, y.2.2)).2
            (pairVector c₁ c₂ (y'.1, y'.2.2)).2 : ℝ)
      else 0 := by
  obtain ⟨_ | _, i, r | r⟩ := y <;> obtain ⟨_ | _, i', r' | r'⟩ := y'
  case false.inr.true.inl => rfl
  all_goals
    rw [seamLinear_pairVector_eq_zero Gl c₁ c₂ _ _ fun _ _ h => by simp at h]
    simp [seamValue]

/-- The product of two forms on vectors of the second factor alone. -/
theorem wedgeValue_pair_snd {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q p : ℕ} (b : V [⋀^Fin q]→L[ℝ] ℝ)
    (a : V [⋀^Fin p]→L[ℝ] ℝ) (u : Fin (q + p) → V) :
    wedgeValue [(⟨q, b⟩ : HomForm V), ⟨p, a⟩]
        ((ContinuousLinearMap.snd ℝ E V) ∘ pairFrame (Fin.elim0 : Fin 0 → E) u) =
      Manifold.wedgeAt b a u := by
  refine (wedgeValue_pair b a (Nat.zero_add (q + p)).symm _).trans ?_
  refine congrArg (Manifold.wedgeAt b a) (funext fun i => ?_)
  have hi : Fin.cast (Nat.zero_add (q + p)).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
  show (pairFrame (Fin.elim0 : Fin 0 → E) u (Fin.cast (Nat.zero_add (q + p)).symm i)).2 = u i
  rw [hi, pairFrame, Fin.append_right]

/-- The forms of two fields on the seam integrated over a seam point: the integral of their
product. -/
theorem seamFibre_zero_eq_integral {m : ℕ} {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S] [T2Space S] [CompactSpace S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (oS : Manifold.Orientation (𝓡 m) S)
    {q p : ℕ} (B : (s : S) → TangentSpace (𝓡 m) s [⋀^Fin q]→L[ℝ] ℝ)
    (A : (s : S) → TangentSpace (𝓡 m) s [⋀^Fin p]→L[ℝ] ℝ)
    {F : S → List (HomForm (E × EuclideanSpace ℝ (Fin m)))}
    (hF : ∀ s, F s = [(⟨q, B s⟩ : HomForm (EuclideanSpace ℝ (Fin m))),
      ⟨p, A s⟩].map
        fun f : HomForm _ => f.comp (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin m))))
    (hc : ∀ e, ContinuousOn (seamReading 0 F e) (extChartAt (𝓡 m) e).target) :
    seamFibre oS 0 F Fin.elim0 = Manifold.integral (𝓡 m) oS (Manifold.wedgeForms B A) := by
  have hsum : seamFibre oS 0 F Fin.elim0 =
      Manifold.integral (𝓡 m) oS (seamPointForm F Fin.elim0) := by
    rcases isEmpty_or_nonempty S with hS | hS
    · rw [Manifold.integral, dif_pos finrank_euclideanSpace_fin.symm]
      rw [seamFibre, finsum_of_isEmpty, finsum_of_isEmpty]
      rfl
    · have h := seamFibre_apply_eq_setIntegral_add (oS := oS) hc Fin.elim0 (w := fun _ => (0 : ℝ))
        continuous_const (g := fun _ => hS.some) MeasurableSet.empty (by simp) (by simp) (by simp)
      rw [h, ← integral_smul_seamPointForm (oS := oS) (F := F) Fin.elim0 fun _ => 1 - 0]
      simp
  have hval : ∀ (s : S) (u : Fin m → EuclideanSpace ℝ (Fin m)),
      seamPointForm F Fin.elim0 s u = wedgeValue [(⟨q, B s⟩ : HomForm (EuclideanSpace ℝ (Fin m))),
        ⟨p, A s⟩] ((ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin m))) ∘
          pairFrame (Fin.elim0 : Fin 0 → E) u) := fun s u => by
    rw [seamPointForm_apply, secondSlot_apply, wedgeForm_apply, hF, wedgeValue_map_comp]
  rw [hsum]
  by_cases hm : q + p = m
  · subst hm
    refine congrArg (Manifold.integral (𝓡 (q + p)) oS)
      (funext fun s => ContinuousAlternatingMap.ext fun u => ?_)
    exact (hval s u).trans (wedgeValue_pair_snd (V := EuclideanSpace ℝ (Fin (q + p))) (B s) (A s) u)
  · have h0 : seamPointForm F Fin.elim0 = 0 := funext fun s => ContinuousAlternatingMap.ext fun u =>
      (hval s u).trans (wedgeValue_of_degree_ne _ (by simp only [degreeSum]; omega) _)
    rw [h0]
    conv_rhs => rw [Manifold.integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega)]
    rw [Manifold.integral, dif_pos finrank_euclideanSpace_fin.symm]
    refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    exact mul_zero _

/-- A composite field has no value in front. -/
theorem seamValue_inr_left (q : Bool × { I : List ι // I ≠ [] } × ℕ)
    (v : (gluedVariables c₁ c₂ Gl ι).space (Sum.inr q)) (z : (gluedVariables c₁ c₂ Gl ι).Point) :
    seamValue Gl c₁ c₂ ⟨Sum.inr q, v⟩ z = 0 :=
  rfl

/-- A composite field has no value behind. -/
theorem seamValue_inr_right (x : (gluedVariables c₁ c₂ Gl ι).Point)
    (q : Bool × { I : List ι // I ≠ [] } × ℕ) (v : (gluedVariables c₁ c₂ Gl ι).space (Sum.inr q)) :
    seamValue Gl c₁ c₂ x ⟨Sum.inr q, v⟩ = 0 := by
  rcases x with ⟨⟨_ | _, i, r | r⟩ | p, w⟩ <;> rfl

variable {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

/-- Only coordinates of opposite kind across the seam, of opposite degrees, have values. -/
theorem seamValue_spec (x z : ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).Point)
    (h : seamValue Gl c₁ c₂ x z ≠ 0) :
    ∃ i, ∃ r r' : (joinedData c₁ c₂ Gl chi chiDual eta).Res,
      Sum.isRight r = true ∧ Sum.isRight r' = false ∧
      x.1 = Sum.inl (false, i, r) ∧ z.1 = Sum.inl (true, i, r') ∧
        ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).degree x.1 +
          ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).degree z.1 = 0 := by
  obtain ⟨⟨inA, i, r⟩ | q, v⟩ := x <;> obtain ⟨⟨inA', i', r'⟩ | q', v'⟩ := z
  case inl.inl =>
    erw [seamValue_inl Gl c₁ c₂] at h
    split_ifs at h with hi
    swap
    · exact absurd rfl h
    · subst hi
      obtain ⟨h', hne⟩ : Gl.seamLinear _ _ (pairVector c₁ c₂ (inA, r)).2
          (pairVector c₁ c₂ (inA', r')).2 ≠ 0 ∧ True := ⟨fun h0 => h (by simp [h0]), trivial⟩
      obtain ⟨r₂, r₁, hy, hy'⟩ : ∃ r₂ r₁, (inA, r) = (false, Sum.inr r₂) ∧
          (inA', r') = (true, Sum.inl r₁) := by
        by_contra hn
        push Not at hn
        exact h' (seamLinear_pairVector_eq_zero Gl c₁ c₂ _ _ fun a b hab => hn a b hab.1 hab.2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy'
      refine ⟨i, _, _, rfl, rfl, rfl, rfl, ?_⟩
      show coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (false, i, Sum.inr r₂) +
        coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (true, i, Sum.inl r₁) = 0
      rw [pairVector_degree c₁ c₂ i (false, Sum.inr r₂),
        pairVector_degree c₁ c₂ i (true, Sum.inl r₁)]
      by_contra hd
      exact h' (Gl.seamLinear_eq_zero fun p q hq hp hpq => absurd (by omega) hd)
  case inl.inr => exact absurd (seamValue_inr_right Gl c₁ c₂ _ q' v') h
  all_goals exact absurd (seamValue_inr_left Gl c₁ c₂ q v _) h

/-- **The quadratic functional of these values is that of the seam.** -/
theorem crossedQuadratic_seamValue :
    crossedQuadratic (G := joinedData c₁ c₂ Gl chi chiDual eta) (ι := ι) (seamValue Gl c₁ c₂) =
      seamQuadratic Gl c₁ c₂ := by
  funext l
  by_cases hl : l.length = 2
  swap
  · rw [seamQuadratic_eq_zero Gl c₁ c₂ hl]
    rcases l with _ | ⟨x, _ | ⟨z, _ | ⟨w, l⟩⟩⟩ <;> first | rfl | simp at hl
  obtain ⟨⟨y | q, v⟩, ⟨y' | q', v'⟩, rfl⟩ := List.length_eq_two.1 hl
  case inl.inl =>
    change ℝ at v v'
    refine congrArg (fun c => PowerSeries.C (hbarMonomial c (-1))) ?_
    erw [seamValue_inl Gl c₁ c₂, seamValue_inl Gl c₁ c₂]
    simp only [seamMatrix]
    rw [show ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).degree (Sum.inl y) =
        (pairVector c₁ c₂ (y.1, y.2.2)).1 from pairVector_degree c₁ c₂ y.2.1 (y.1, y.2.2),
      show ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).degree (Sum.inl y') =
        (pairVector c₁ c₂ (y'.1, y'.2.2)).1 from pairVector_degree c₁ c₂ y'.2.1 (y'.1, y'.2.2),
      BoundaryGluing.seamBilin_apply]
    by_cases hi : y.2.1 = y'.2.1
    · rw [if_pos hi, if_pos hi.symm, if_pos hi]
      simp only [koszulSign]
      push_cast
      ring
    · simp [hi, Ne.symm hi]
  all_goals
    show PowerSeries.C (hbarMonomial (_ + _ * _) (-1)) = 0
    try erw [seamValue_inr_left Gl c₁ c₂]
    try erw [seamValue_inr_right Gl c₁ c₂]
    simp [hbarMonomial]

variable {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
  {K K₁ K₂ : ℕ} {τ : Fin K → V.Monomial}
  {l : List ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).Point}
  {τ₁ : Fin K₁ → V₁.Monomial} {a : List (c₁.gaugeData.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (c₂.gaugeData.variables ι).Point} {k : ℕ}
  (S : PartSplit (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight τ l τ₁ a τ₂ c)
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)

/-- A multiple of a form on the second piece at a seam point, as a form of the seam. -/
theorem comp_seamTangentSnd {q : ℕ} (v : ℝ)
    (χ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (s : Gl.S) :
    HomForm.comp (⟨q, v • (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from χ (seamPointSnd Gl s))⟩ :
        HomForm (PointVector n))
        ((seamTangentSnd Gl s).comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))) =
      HomForm.comp (⟨q, show SeamVector n [⋀^Fin q]→L[ℝ] ℝ from
          (v • Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd Gl) χ) s⟩ :
        HomForm (SeamVector n))
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)) := by
  refine congrArg (Sigma.mk q) (ContinuousAlternatingMap.ext fun w => ?_)
  rfl

/-- A multiple of a form on the first piece at a seam point, as a form of the seam. -/
theorem comp_seamTangentFst {q : ℕ} (v : ℝ)
    (χ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (s : Gl.S) :
    HomForm.comp (⟨q, v • (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from χ (seamPointFst Gl s))⟩ :
        HomForm (PointVector n))
        ((seamTangentFst Gl s).comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))) =
      HomForm.comp (⟨q, show SeamVector n [⋀^Fin q]→L[ℝ] ℝ from
          (v • Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst Gl) χ) s⟩ :
        HomForm (SeamVector n))
        (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)) := by
  refine congrArg (Sigma.mk q) (ContinuousAlternatingMap.ext fun w => ?_)
  rfl

/-- **The value is a sign times the integral of both representatives over the seam.** -/
theorem seamValue_eq_crossValue (h : IsGluedSplit Gl S) (hfst : S.resFst = Sum.inl)
    (hsnd : S.resSnd = Sum.inr) {r : Fin k} {j : ResidualPosition c} {j' : ResidualPosition a}
    (h₂ : D.end₂ r = Sum.inr j) (h₁ : D.end₁ r = Sum.inr j') :
    seamValue Gl c₁ c₂ (l.get (S.posSnd j.1)) (l.get (S.posFst j'.1)) =
      Complex.I * (-1) ^ (n + variableFormDegree c₂.gaugeData (c.get j.1).1 *
        (1 + variableFormDegree c₁.gaugeData (a.get j'.1).1)) * (crossValue Gl D r : ℂ) := by
  obtain ⟨i₂, r₂, v₂, hc₂⟩ := exists_get_end₂ D h₂
  obtain ⟨i₁, r₁, v₁, hc₁⟩ := exists_get_end₁ D h₁
  have hi : i₂ = i₁ := by
    have e₂ := D.field_end₂ r
    have e₁ := D.field_end₁ r
    rw [h₂] at e₂
    rw [h₁] at e₁
    simp only [endField, Sum.elim_inr, hc₂, hc₁, residualEndField, cond_false, cond_true,
      Sum.inl.injEq, Sum.inr.injEq] at e₂ e₁
    rw [e₂, e₁]
  subst hi
  rw [h.residual_fst j'.1 _ _ _ _ hc₁, h.residual_snd j.1 _ _ _ _ hc₂, hfst, hsnd]
  erw [seamValue_inl Gl c₁ c₂]
  rw [if_pos rfl]
  obtain ⟨p₂, k₂⟩ := r₂
  obtain ⟨p₁, k₁⟩ := r₁
  have e₂ : ∀ x, residualForm (G := c₂.gaugeData) j.1 x = ⟨n + 1 - (p₂ : ℕ), v₂ •
      (show PointVector n [⋀^Fin (n + 1 - (p₂ : ℕ))]→L[ℝ] ℝ from
        (gf₂.repB _ (c₂.basisB p₂ k₂)).1.1 x)⟩ := fun x => by
    simp only [residualForm, hc₂]
    rfl
  have e₁ : ∀ x, residualForm (G := c₁.gaugeData) j'.1 x = ⟨(p₁ : ℕ), v₁ •
      (show PointVector n [⋀^Fin (p₁ : ℕ)]→L[ℝ] ℝ from
        (gf₁.repA _ (c₁.basisA p₁ k₁)).1.1 x)⟩ := fun x => by
    simp only [residualForm, hc₁]
    rfl
  simp only [crossValue, h₂, h₁]
  rw [seamFibre_zero_eq_integral Gl.seamOrientation
    (v₂ • Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd Gl)
      (gf₂.repB _ (c₂.basisB p₂ k₂)).1.1)
    (v₁ • Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst Gl)
      (gf₁.repA _ (c₁.basisA p₁ k₁)).1.1)
    (fun s => by
      simp only [List.map_cons, List.map_nil, residualPair]
      rw [e₂, e₁]
      exact congrArg₂ (fun A B => [A, B])
        (comp_seamTangentSnd Gl v₂ (gf₂.repB _ (c₂.basisB p₂ k₂)).1.1 s)
        (comp_seamTangentFst Gl v₁ (gf₁.repA _ (c₁.basisA p₁ k₁)).1.1 s))
    fun e => continuousOn_seamReading_residualPair Gl D h₂ h₁ 0 e]
  erw [(integral_wedgeForms_smul_left Gl.seamOrientation v₂ _ _).trans
    (congrArg (v₂ * ·) (integral_wedgeForms_smul_right Gl.seamOrientation v₁ _ _))]
  rw [hc₂, hc₁]
  simp only [pairVector, ResidualBases.coordinateVector, variableFormDegree]
  show Complex.I * _ = _
  erw [Gl.seamLinear_apply (q := n + 1 - (p₂ : ℕ)) (p := (p₁ : ℕ)) (by ring) (by ring)]
  have hB : (residualB P₂ (n + 1 - (p₂ : ℕ)) (c₂.basisB p₂ k₂)).2
      ⟨n + 1 - (p₂ : ℕ), by ring⟩ = c₂.basisB p₂ k₂ := Pi.single_eq_same _ _
  have hA : (residualA P₁ p₁ (c₁.basisA p₁ k₁)).1 ⟨(p₁ : ℕ), by ring⟩ = c₁.basisA p₁ k₁ :=
    Pi.single_eq_same _ _
  erw [hB, hA, ← Gl.classSeamPairing_apply, gf₂.classB_repB, gf₁.classA_repA]
  simp only [seamSign, pow_add]
  dsimp only [ResidualBases.gaugeData]
  push_cast
  ring

end QuantisationTheory.BVBFV
