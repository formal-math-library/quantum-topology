/-
The average over the lines as second derivatives along residual coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Existence

/-!
# The average of a restriction to lines

Contracting the restriction of a functional to the image of an identification and to lines with a
matrix is the restriction to the image of its second derivatives along the residual coordinates
with the matrix carried along the lines.

## Main definitions

* `QuantisationTheory.BVBFV.lineTensor`: the matrix carried along the lines.
* `QuantisationTheory.BVBFV.entryContraction`: the second derivative.
* `QuantisationTheory.BVBFV.imageMap`: the restriction to the image.

## Main results

* `QuantisationTheory.BVBFV.seriesContraction_comap_reductionMap`: one contraction.
* `QuantisationTheory.BVBFV.iterate_seriesContraction_comap_reductionMap`: iterated contractions.
* `QuantisationTheory.BVBFV.coeff_eq_finsum_entryContraction`: the average.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type} [Fintype ι]

/-- The matrix on residual coordinates carried by lines with a matrix. -/
def lineTensor {m : ℕ} (e : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) (y z : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) : ℝ :=
  ∑ r, ∑ s, q⁻¹ r s * e r y * e s z

/-- The second derivative along residual coordinates. -/
def entryContraction
    (C : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) →
      Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    (R : List (gluedVariables c₁ c₂ G ι).Point → StateRing)
    (l : List (gluedVariables c₁ c₂ G ι).Point) : StateRing :=
  ∑ y, ∑ z, C y z • R (residualEntry G c₁ c₂ (y, 1) :: residualEntry G c₁ c₂ (z, 1) :: l)

open Classical in
/-- The variables of the glued manifold sent to the image of the identification. -/
def imageMap
    (M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) :
    GradedMap (c.gaugeData.variables ι) (gluedVariables c₁ c₂ G ι) 0 where
  components
    | Sum.inl x =>
        ((Finset.univ.filter fun y =>
          coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y =
            coordinateDegree c.gaugeData.deg x).toList).map fun y =>
          ⟨Sum.inl y, M x y • LinearMap.id (R := ℝ) (M := ℝ)⟩
    | Sum.inr a => [⟨Sum.inr a, LinearMap.id (R := ℝ)
        (M := sideForms n P.N (bif a.1 then P.aPart else P.aPartᶜ) a.2.2)⟩]
  degree_eq
    | Sum.inl x, _, h => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact ((Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2).trans (add_zero _).symm
    | Sum.inr a, _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

variable {m : ℕ} {de : Fin m → ℤ}
  {e : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ}
  (M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)

/-- The second derivative is a combination of double insertions. -/
theorem entryContraction_eq_sum
    (C : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) →
      Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    (R : List (gluedVariables c₁ c₂ G ι).Point → StateRing) :
    entryContraction G c₁ c₂ C R = ∑ y, ∑ z, algebraMap ℝ StateRing (C y z) •
      insertion (residualEntry G c₁ c₂ (z, 1)) (insertion (residualEntry G c₁ c₂ (y, 1)) R) := by
  funext l
  simp only [entryContraction, Finset.sum_apply, Algebra.smul_def]
  rfl

/-- The second derivative of a formal functional is formal. -/
theorem entryContraction_mem
    (C : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) →
      Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing) :
    entryContraction G c₁ c₂ C R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing := by
  rw [entryContraction_eq_sum]
  exact Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun z _ =>
    Submodule.smul_mem _ _ (insertion_mem (insertion_mem hR _) _)

/-- An entry on a line is the derivative along the vector of the line. -/
theorem comap_reductionMap_cons_line
    (he : ∀ r y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
      e r y = 0)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing) (r : Fin m)
    (k : List ((c.gaugeData.variables ι).prod (lineSpace de)).Point) :
    comap (reductionMap G c₁ c₂ c ι de e M) F (⟨Sum.inr r, (1 : ℝ)⟩ :: k) =
      ∑ y, algebraMap ℝ StateRing (e r y) * comap (reductionMap G c₁ c₂ c ι de e M)
        (insertion (residualEntry G c₁ c₂ (y, 1)) F) k := by
  have h : ∀ y, insertion (⟨Sum.inl y, e r y • (1 : ℝ)⟩ : (gluedVariables c₁ c₂ G ι).Point) F =
      algebraMap ℝ StateRing (e r y) • insertion (residualEntry G c₁ c₂ (y, 1)) F := fun y =>
    funext fun l => (hF.2.1 [] l (Sum.inl y) (e r y) (1 : ℝ)).trans (Algebra.smul_def _ _)
  classical
  rw [comap_cons]
  simp only [GradedMap.apply, reductionMap, List.map_map, Function.comp_def,
    Finset.sum_map_toList]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (Finset.sum_filter_of_ne fun y _ hy =>
    by_contra fun h => hy (by simp [he r y h]))
  exact (congrFun (congrArg (comap (reductionMap G c₁ c₂ c ι de e M)) (h y)) k).trans
    (congrFun (comap_smul _ _ _) k)

/-- **A contraction on the lines is a second derivative along residual coordinates.** -/
theorem seriesContraction_comap_reductionMap
    (he : ∀ r y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
      e r y = 0)
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing) :
    seriesContraction de q _ (comap (reductionMap G c₁ c₂ c ι de e M) R) =
      comap (reductionMap G c₁ c₂ c ι de e M)
        (entryContraction G c₁ c₂ (lineTensor c₁ c₂ e q) R) := by
  set L := reductionMap G c₁ c₂ c ι de e M
  funext l
  have hsum : comap L (entryContraction G c₁ c₂ (lineTensor c₁ c₂ e q) R) l =
      ∑ y, ∑ z, lineTensor c₁ c₂ e q y z • comap L
        (insertion (residualEntry G c₁ c₂ (z, 1)) (insertion (residualEntry G c₁ c₂ (y, 1)) R))
        l := by
    have hcomap : ∀ f : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) →
        List (gluedVariables c₁ c₂ G ι).Point → StateRing,
        comap L (∑ y, f y) = ∑ y, comap L (f y) :=
      fun f => map_sum (AddMonoidHom.mk' (comap L) (comap_add L)) f _
    rw [entryContraction_eq_sum, hcomap, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hcomap, Finset.sum_apply]
    exact Finset.sum_congr rfl fun z _ => by
      rw [comap_smul, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
  rw [hsum]
  simp only [seriesContraction, comap_reductionMap_cons_line G c₁ c₂ c M he hR,
    comap_reductionMap_cons_line G c₁ c₂ c M he (insertion_mem hR _), ← Algebra.smul_def,
    Finset.smul_sum, smul_smul, lineTensor, Finset.sum_smul, L, mul_assoc]
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]

/-- A restriction to the image and the lines is, away from the lines, that to the image. -/
theorem comap_reductionMap_map_inl (F : List (gluedVariables c₁ c₂ G ι).Point → StateRing)
    (l : List (c.gaugeData.variables ι).Point) :
    comap (reductionMap G c₁ c₂ c ι de e M) F (l.map fun x => ⟨Sum.inl x.1, x.2⟩) =
      comap (imageMap G c₁ c₂ c M) F l := by
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, comap_cons, comap_cons, show
      (reductionMap G c₁ c₂ c ι de e M).apply ⟨Sum.inl x.1, x.2⟩ =
        (imageMap G c₁ c₂ c M).apply x by obtain ⟨x | a, v⟩ := x <;> rfl]
    exact congrArg List.sum (List.map_congr_left fun y _ => ih (insertion y F))

/-- **Iterated contractions on the lines are iterated second derivatives.** -/
theorem iterate_seriesContraction_comap_reductionMap
    (he : ∀ r y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
      e r y = 0)
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing) (j : ℕ) :
    (entryContraction G c₁ c₂ (lineTensor c₁ c₂ e q))^[j] R ∈
        formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing ∧
      (seriesContraction de q _)^[j] (comap (reductionMap G c₁ c₂ c ι de e M) R) =
        comap (reductionMap G c₁ c₂ c ι de e M)
          ((entryContraction G c₁ c₂ (lineTensor c₁ c₂ e q))^[j] R) := by
  induction j with
  | zero => exact ⟨hR, rfl⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨entryContraction_mem G c₁ c₂ _ ih.1,
      by rw [ih.2, seriesContraction_comap_reductionMap G c₁ c₂ c M he ih.1]⟩

/-- **The average of the restriction is the restriction of the contractions.** -/
theorem coeff_eq_finsum_entryContraction
    (he : ∀ r y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
      e r y = 0)
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ : IsSeriesExpectation de q _ (comap (reductionMap G c₁ c₂ c ι de e M) R) Ψ₀)
    (l : List (c.gaugeData.variables ι).Point) (K : ℕ) :
    PowerSeries.coeff K (Ψ₀ l) = ∑ᶠ j : ℕ,
      hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j *
        PowerSeries.coeff K (comap (imageMap G c₁ c₂ c M)
          ((entryContraction G c₁ c₂ (lineTensor c₁ c₂ e q))^[j] R) l) := by
  refine (hΨ l K).2.trans (finsum_congr fun j => ?_)
  rw [(iterate_seriesContraction_comap_reductionMap G c₁ c₂ c M he hR j).2,
    comap_reductionMap_map_inl]

end QuantisationTheory.BVBFV
