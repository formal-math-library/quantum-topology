/-
Changes of the lines of a fibre integral.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.LineChange
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.GaussianStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.Restriction

/-!
# Series in other coordinates of the lines

A matrix that preserves degrees substitutes coordinates on lines.  For series it carries the
quadratic exponent of `q` to that of `Aᵀ q A`, contractions to contractions, and the restriction
of a series to one family of vectors to the restriction to another.  So the Gaussian average of a
series with given exponential weight does not depend on the coordinates of the lines.

## Main results

* `QuantisationTheory.BVBFV.comap_lineChange_seriesQuadratic`: the exponent.
* `QuantisationTheory.BVBFV.isSeriesExpectation_lineChange`: the average.
* `QuantisationTheory.BVBFV.comap_lineChange_fibreMap`: the restriction.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Lines

variable {m m' : ℕ} {G : GradedSpace.{0}} {de : Fin m → ℤ} {de' : Fin m' → ℤ}
  {A : Matrix (Fin m) (Fin m') ℝ}

/-- A formal functional is linear in its first entry. -/
theorem insertion_smul {H : GradedSpace.{0}} {f : List H.Point → StateRing}
    (hf : f ∈ formalFunctionals H StateRing) (i : H.Index) (c : ℝ) (v : H.space i) :
    insertion ⟨i, c • v⟩ f = algebraMap ℝ StateRing c • insertion ⟨i, v⟩ f :=
  funext fun k => (hf.2.1 [] k i c v).trans (Algebra.smul_def c _)

/-- The substitution on the coordinate of a line. -/
theorem comap_lineChange_cons (hA : ∀ t r, A t r ≠ 0 → de t = de' r)
    {f : List (G.prod (lineSpace de)).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.prod (lineSpace de)) StateRing) (r : Fin m') (x : ℝ)
    (l : List (G.prod (lineSpace de')).Point) :
    comap (lineChange G de de' A) f (⟨Sum.inr r, x⟩ :: l) =
      x • ∑ t, A t r • comap (lineChange G de de' A) (insertion (unitLine de G t) f) l := by
  refine (comap_lineChange_line f r x l).trans ?_
  rw [Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
    (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_)
  · have h := insertion_smul hf (Sum.inr t) (A t r * x) (1 : ℝ)
    rw [smul_smul, mul_comm x]
    refine (congrArg (comap (lineChange G de de' A) · l) ((congrArg (fun y : ℝ =>
      insertion (⟨Sum.inr t, y⟩ : (G.prod (lineSpace de)).Point) f)
        (mul_one (A t r * x)).symm).trans h)).trans ((congrFun (comap_smul ..) l).trans ?_)
    rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
  · rw [show A t r = 0 from by_contra fun h => ht (by simp [hA t r h]), zero_smul, smul_zero]

/-- **The quadratic exponent in new coordinates.** -/
theorem comap_lineChange_seriesQuadratic (hA : ∀ t r, A t r ≠ 0 → de t = de' r)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    comap (lineChange G de de' A) (seriesQuadratic de q G) =
      seriesQuadratic de' (Aᵀ * q * A) G := by
  let φ : ℂ →+ StateRing :=
    { toFun := fun c => constantCoefficient c (-1)
      map_zero' := by simp [constantCoefficient, hbarMonomial]
      map_add' := fun c d => by simp [constantCoefficient, hbarMonomial, add_mul] }
  have hφ : ∀ {k : ℕ} (d : Fin k → ℤ) (p : Matrix (Fin k) (Fin k) ℝ),
      seriesQuadratic d p G = fun l => φ (lineQuadratic d p Complex.I G l) := by
    intro k d p
    funext l
    match l with
    | [] | [_] | _ :: _ :: _ :: _ => simp [seriesQuadratic, lineQuadratic]
    | [⟨Sum.inl _, _⟩, _] | [⟨Sum.inr _, _⟩, ⟨Sum.inl _, _⟩] => exact (map_zero φ).symm
    | [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] => rfl
  rw [hφ, hφ, ← comap_lineChange_lineQuadratic hA]
  funext l
  simp only [comap, map_list_sum, List.map_map, Function.comp_def]

/-- **A contraction in new coordinates.** -/
theorem seriesContraction_comap_lineChange (hA : ∀ t r, A t r ≠ 0 → de t = de' r)
    {q : Matrix (Fin m) (Fin m) ℝ} {q' : Matrix (Fin m') (Fin m') ℝ} (hq : A * q'⁻¹ * Aᵀ = q⁻¹)
    {f : List (G.prod (lineSpace de)).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.prod (lineSpace de)) StateRing) :
    seriesContraction de' q' G (comap (lineChange G de de' A) f) =
      comap (lineChange G de de' A) (seriesContraction de q G f) := by
  funext l
  have h2 : ∀ r r', comap (lineChange G de de' A) f (unitLine de' G r :: unitLine de' G r' :: l) =
      ∑ t, ∑ s, (A t r * A s r') • comap (lineChange G de de' A)
        (insertion (unitLine de G s) (insertion (unitLine de G t) f)) l := fun r r' => by
    refine (comap_lineChange_cons hA hf r 1 _).trans ?_
    rw [one_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [comap_lineChange_cons hA (insertion_mem hf _) r' 1 l, one_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => smul_smul ..
  have h3 : comap (lineChange G de de' A) (seriesContraction de q G f) l =
      ∑ t, ∑ s, q⁻¹ t s • comap (lineChange G de de' A)
        (insertion (unitLine de G s) (insertion (unitLine de G t) f)) l := by
    simp only [seriesContraction_eq_sum, comap_finset_sum, comap_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [Algebra.smul_def]
  have h4 : ∀ t s, q⁻¹ t s = ∑ r, ∑ r', q'⁻¹ r r' * (A t r * A s r') := fun t s => by
    rw [← hq, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [Matrix.transpose_apply]; ring
  rw [h3]
  simp only [seriesContraction, h2, h4, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [eq_comm, Finset.sum_congr rfl fun t _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl fun t _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- All contractions in new coordinates. -/
theorem iterate_seriesContraction_comap_lineChange (hA : ∀ t r, A t r ≠ 0 → de t = de' r)
    {q : Matrix (Fin m) (Fin m) ℝ} {q' : Matrix (Fin m') (Fin m') ℝ} (hq : A * q'⁻¹ * Aᵀ = q⁻¹)
    {f : List (G.prod (lineSpace de)).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.prod (lineSpace de)) StateRing) (j : ℕ) :
    (seriesContraction de' q' G)^[j] (comap (lineChange G de de' A) f) =
      comap (lineChange G de de' A) ((seriesContraction de q G)^[j] f) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      seriesContraction_comap_lineChange hA hq hf, ih (seriesContraction_mem hf)]

/-- **The Gaussian average does not depend on the coordinates of the lines.** -/
theorem isSeriesExpectation_lineChange (hA : ∀ t r, A t r ≠ 0 → de t = de' r)
    {q : Matrix (Fin m) (Fin m) ℝ} {q' : Matrix (Fin m') (Fin m') ℝ} (hq : A * q'⁻¹ * Aᵀ = q⁻¹)
    {f : List (G.prod (lineSpace de)).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.prod (lineSpace de)) StateRing)
    {Ψ Ψ' : List G.Point → StateRing} (h : IsSeriesExpectation de q G f Ψ)
    (h' : IsSeriesExpectation de' q' G (comap (lineChange G de de' A) f) Ψ') : Ψ = Ψ' := by
  funext l
  refine PowerSeries.ext fun K => (h l K).2.trans (Eq.trans ?_ (h' l K).2.symm)
  refine finsum_congr fun j => ?_
  rw [iterate_seriesContraction_comap_lineChange hA hq hf, comap_lineChange_map_param]

end Lines

section Restriction

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} {deg : ρ → ℕ} {deg' : ρ' → ℕ}
  [Fintype ι] [Fintype ρ] {m m' : ℕ} {de : Fin m → ℤ} {de' : Fin m' → ℤ}
  {e : Fin m → Bool × ι × ρ → ℝ} {e' : Fin m' → Bool × ι × ρ → ℝ}
  {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {A : Matrix (Fin m) (Fin m') ℝ}

/-- The restriction on the coordinate of a line, as a sum over all coordinates. -/
theorem comap_fibreMap_line {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) StateRing)
    (he : ∀ r y, coordinateDegree deg y ≠ de r → e r y = 0) (r : Fin m) (x : ℝ)
    (l : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point) :
    comap (fibreMap n aPart deg deg' de e M) F (⟨Sum.inr r, x⟩ :: l) =
      x • ∑ y, e r y • comap (fibreMap n aPart deg deg' de e M)
        (insertion (⟨Sum.inl y, (1 : ℝ)⟩ : (compositeSpace n N ι ρ aPart deg).Point) F) l := by
  refine ((comap_cons ..).trans (congrArg List.sum
    ((List.map_map ..).trans (List.map_map ..)))).trans ((Finset.sum_map_toList _ _).trans ?_)
  rw [Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
    (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_)
  · have h := insertion_smul hF (Sum.inl y) (e r y * x) (1 : ℝ)
    rw [smul_smul, mul_comm x]
    refine (congrArg (comap (fibreMap n aPart deg deg' de e M) · l) ((congrArg (fun z : ℝ =>
      insertion (⟨Sum.inl y, z⟩ : (compositeSpace n N ι ρ aPart deg).Point) F)
        (mul_one (e r y * x)).symm).trans h)).trans ((congrFun (comap_smul ..) l).trans ?_)
    rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
  · rw [he r y fun h => hy (by simp [h]), zero_smul, smul_zero]

/-- **The restriction to another family of vectors.** -/
theorem comap_lineChange_fibreMap
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) StateRing)
    (he : ∀ r y, coordinateDegree deg y ≠ de r → e r y = 0)
    (he' : ∀ r y, coordinateDegree deg y ≠ de' r → e' r y = 0)
    (hA : ∀ t r, A t r ≠ 0 → de t = de' r) (hee : ∀ r, e' r = ∑ t, A t r • e t) :
    comap (lineChange _ de de' A) (comap (fibreMap n aPart deg deg' de e M) F) =
      comap (fibreMap n aPart deg deg' de' e' M) F := by
  funext l
  induction l generalizing F with
  | nil => simp
  | cons p l ih =>
    have hparam : ∀ x : (compositeSpace n N ι ρ' aPart deg').Point,
        comap (lineChange _ de de' A) (comap (fibreMap n aPart deg deg' de e M) F)
            (⟨Sum.inl x.1, x.2⟩ :: l) =
          comap (fibreMap n aPart deg deg' de' e' M) F (⟨Sum.inl x.1, x.2⟩ :: l) := by
      intro x
      have hx : (fibreMap n aPart deg deg' de e M).apply ⟨Sum.inl x.1, x.2⟩ =
          (fibreMap n aPart deg deg' de' e' M).apply ⟨Sum.inl x.1, x.2⟩ := by
        obtain ⟨x | a, v⟩ := x <;> rfl
      refine (comap_lineChange_param _ x _).trans (Eq.trans ?_ (comap_cons ..).symm)
      rw [← hx]
      refine (congrArg (comap (lineChange _ de de' A) · l) (funext fun k => comap_cons ..)).trans
        ((Restriction.comap_list_sum _ _ _ l).trans ?_)
      exact congrArg List.sum (List.map_congr_left fun y _ => ih (insertion_mem hF y))
    obtain ⟨(x | a) | r, v⟩ := p
    · exact hparam ⟨Sum.inl x, v⟩
    · exact hparam ⟨Sum.inr a, v⟩
    · refine (comap_lineChange_cons hA (comap_mem _ hF) r v l).trans
        (Eq.trans (congrArg _ ?_) (comap_fibreMap_line hF he' r v l).symm)
      have ht : ∀ t, comap (lineChange (compositeSpace n N ι ρ' aPart deg') de de' A)
          (insertion (unitLine de _ t) (comap (fibreMap n aPart deg deg' de e M) F)) l =
          ∑ y, e t y • comap (fibreMap n aPart deg deg' de' e' M)
            (insertion (⟨Sum.inl y, (1 : ℝ)⟩ : (compositeSpace n N ι ρ aPart deg).Point) F) l := by
        intro t
        rw [show insertion (unitLine de _ t) (comap (fibreMap n aPart deg deg' de e M) F) =
          ∑ y, algebraMap ℝ StateRing (e t y) • comap (fibreMap n aPart deg deg' de e M)
            (insertion (⟨Sum.inl y, (1 : ℝ)⟩ : (compositeSpace n N ι ρ aPart deg).Point) F) from
          funext fun k => ?_]
        · simp only [comap_finset_sum, comap_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            fun y => ih (insertion_mem hF (⟨Sum.inl y, (1 : ℝ)⟩ :
              (compositeSpace n N ι ρ aPart deg).Point))]
          simp only [Algebra.smul_def]
        · refine (comap_fibreMap_line hF he t 1 k).trans ?_
          simp only [one_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          simp only [Algebra.smul_def]
      have hy : ∀ y, e' r y = ∑ t, A t r * e t y := fun y =>
        (congrFun (hee r) y).trans ((Finset.sum_apply ..).trans rfl)
      simp only [ht, hy, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm

end Restriction

end QuantisationTheory.BVBFV
