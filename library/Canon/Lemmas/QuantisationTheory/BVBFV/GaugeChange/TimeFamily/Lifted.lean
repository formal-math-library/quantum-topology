/-
A field family of boundary variables as an operator on all variables.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Extension
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Operators
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFunctional

/-!
# `τ_t ⊗ 1` on families

The extension of a field family of boundary variables to all variables has at one time the lifts
of the fields of each order as values, and keeps the families when the fields at the natural times
keep the symmetric functionals.

## Main results

* `QuantisationTheory.BVBFV.hasLowerRows_extendTime`
* `QuantisationTheory.BVBFV.coeff_timeValue_extendTime`: its values to an order.
* `QuantisationTheory.BVBFV.isSymmetricFunctional_liftKernel`: lifts keep the symmetric functionals.
* `QuantisationTheory.BVBFV.extendTime_fieldFamily_mem`: it keeps the families.
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The extension uses lower coefficients when the operator does. -/
theorem hasLowerRows_extendTime
    {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    {Z : (List ((G.boundaryData η).variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
      (List ((G.boundaryData η).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}
    (hZ : HasLowerRows Z) : HasLowerRows (extendTime η Z) := by
  rintro ⟨l, i⟩
  let R : (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →+
      (List ((G.boundaryData η).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :=
    AddMonoidHom.mk' (fun F => F ∘ withResidualTail η l) fun _ _ => rfl
  have hsum : (timeCoordinate (l, i)).comp (extendTime η Z).toAddMonoidHom =
      (boundarySortingSign η l : (LaurentPolynomial ℂ)[X]) •
        ((timeCoordinate (l.filterMap (boundaryPart? G η), i)).comp Z.toAddMonoidHom).comp R :=
    AddMonoidHom.ext fun (F : List (G.variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]) => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, timeCoordinate_apply,
        LinearMap.toAddMonoidHom_coe, smul_eq_mul]
      show PowerSeries.coeff i ((boundarySortingSign η l : PowerSeries (LaurentPolynomial ℂ)[X]) *
        Z (R F) (l.filterMap (boundaryPart? G η))) = _
      rw [← map_intCast (PowerSeries.C (R := (LaurentPolynomial ℂ)[X])), PowerSeries.coeff_C_mul]
  rw [hsum]
  refine Submodule.smul_mem _ _ ?_
  suffices key : ∀ φ ∈ timeRows (LaurentPolynomial ℂ)
      (List ((G.boundaryData η).variables ι).Point) i,
      φ.comp R ∈ timeRows (LaurentPolynomial ℂ) (List (G.variables ι).Point) i from
    key _ (hZ (l.filterMap (boundaryPart? G η), i))
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    exact timeCoordinate_mem (p := (withResidualTail η l q.1, q.2)) hq
  | zero => simp
  | add x y _ _ hx hy => rw [AddMonoidHom.add_comp]; exact add_mem hx hy
  | smul a x _ hx =>
    have h : (a • x).comp R = a • x.comp R :=
      AddMonoidHom.ext fun _ => by simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply]
    rw [h]
    exact Submodule.smul_mem _ a hx

variable {τ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
  List (PowerSeries (LaurentPolynomial ℂ)[X] × List ((G.boundaryData G.eta).variables ι).Point)}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Its values to an order** are those of the lift of the field of that order. -/
theorem coeff_timeValue_extendTime {a : LaurentPolynomial ℂ}
    (hτ : ∀ i K, i ≤ K → ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      ∀ U, PowerSeries.coeff i (collapseField (mapKernel (evalTime a) (τ i)) x U) =
        PowerSeries.coeff i (collapseField (mapKernel (evalTime a) (τ K)) x U))
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) {j K : ℕ} (hj : j ≤ K)
    (l : List (G.variables ι).Point) :
    PowerSeries.coeff j (timeValue (extendTime G.eta (fieldFamily τ)) a F l) =
      PowerSeries.coeff j
        (collapseField (liftKernel G (mapKernel (evalTime a) (τ K))) F l) := by
  rw [collapseField_liftKernel_eq _ hF]
  have h : timeValue (extendTime G.eta (fieldFamily τ)) a F l =
      (boundarySortingSign G.eta l : StateRing) * timeValue (fieldFamily τ) a
        (F ∘ withResidualTail G.eta l) (l.filterMap (boundaryPart? G G.eta)) := by
    show evalTime a (_ * _) = _
    rw [map_mul, map_intCast]
    rfl
  rw [h, ← map_intCast (PowerSeries.C (R := LaurentPolynomial ℂ)), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul]
  exact congrArg (_ * ·) (coeff_timeValue_fieldFamily hτ
    (mem_formalFunctionals_inclusion_append G hF
      (l.filter fun x => (boundaryPart? G G.eta x).isNone)) hj _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A lift keeps the symmetric functionals when the field does.** -/
theorem isSymmetricFunctional_liftKernel
    {κ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    (hκ : ∀ g : List ((G.boundaryData G.eta).variables ι).Point → StateRing,
      IsSymmetricFunctional g → IsSymmetricFunctional fun U => listKernelValue (κ U) g)
    {f : List (G.variables ι).Point → StateRing} (hf : IsSymmetricFunctional f) :
    IsSymmetricFunctional fun S => listKernelValue (liftKernel G κ S) f := by
  set g : List ((G.boundaryData G.eta).variables ι).Point → StateRing :=
    fun m => f (m.map (boundaryInclusion G G.eta))
  have hg : IsSymmetricFunctional g := by
    have h := And.intro (mem_formalFunctionals_inclusion_append G hf.1 [])
      (isWordSymmetric_inclusion_append G hf.2 [])
    simpa [g, IsSymmetricFunctional] using h
  set φ := fun U => listKernelValue (κ U) g with hφ
  obtain ⟨⟨hadd, hsmul, hswap⟩, hword⟩ := hκ g hg
  -- the value on a list through one of its entries
  have hsome : ∀ (pre post : List (G.variables ι).Point) {x : (G.variables ι).Point}
      {x' : ((G.boundaryData G.eta).variables ι).Point}, boundaryPart? G G.eta x = some x' →
      listKernelValue (liftKernel G κ (pre ++ x :: post)) f =
        if ((pre ++ post).all fun y => (boundaryPart? G G.eta y).isSome) = true then
          φ (pre.filterMap (boundaryPart? G G.eta) ++
            x' :: post.filterMap (boundaryPart? G G.eta))
        else 0 := fun pre post x x' hx => by
    simp only [liftKernel, List.all_append, List.all_cons, hx, Option.isSome_some, Bool.true_and]
    split_ifs
    · simp [listKernelValue, φ, g, List.filterMap_cons_some hx, Function.comp_def]
    · rfl
  have hnone : ∀ (pre post : List (G.variables ι).Point) {x : (G.variables ι).Point},
      boundaryPart? G G.eta x = none →
      listKernelValue (liftKernel G κ (pre ++ x :: post)) f = 0 := fun pre post x hx => by
    rw [liftKernel, if_neg (by simp [hx]), listKernelValue_nil]
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩,
    fun pre post inA u v a b q α => ?_⟩
  · rcases i with r | d
    · simp [hnone pre post (x := ⟨Sum.inl r, _⟩) rfl]
    · simp only [hsome pre post (x := ⟨Sum.inr d, _⟩) rfl, hφ]
      split_ifs
      · exact hadd _ _ (Sum.inr d) v v'
      · rw [add_zero]
  · rcases i with r | d
    · simp [hnone pre post (x := ⟨Sum.inl r, _⟩) rfl]
    · simp only [hsome pre post (x := ⟨Sum.inr d, _⟩) rfl, hφ]
      split_ifs
      · exact hsmul _ _ (Sum.inr d) c v
      · rw [smul_zero]
  · dsimp only
    cases hx : boundaryPart? G G.eta x with
    | none =>
      have hl : pre ++ y :: x :: post = (pre ++ [y]) ++ x :: post := by simp
      rw [hl, hnone pre (y :: post) hx, hnone (pre ++ [y]) post hx, mul_zero]
    | some x' =>
      cases hy : boundaryPart? G G.eta y with
      | none =>
        have hl : pre ++ x :: y :: post = (pre ++ [x]) ++ y :: post := by simp
        rw [hl, hnone (pre ++ [x]) post hy, hnone pre (x :: post) hy, mul_zero]
      | some y' =>
        have hl : pre ++ y :: x :: post = (pre ++ [y]) ++ x :: post := by simp
        rw [hl, hsome pre (y :: post) hx, hsome (pre ++ [y]) post hx,
          ← degree_of_boundaryPart hx, ← degree_of_boundaryPart hy]
        simp only [hφ, List.all_append, List.all_cons, hy, Option.isSome_some,
          Bool.true_and, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, List.append_assoc, List.singleton_append]
        split_ifs
        · exact hswap _ _ x' y'
        · rw [mul_zero]
  · dsimp only
    rw [hsome pre post (x := ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩) rfl,
      hsome pre post (x := ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩) rfl]
    rw [mul_ite, mul_zero]
    exact if_congr Iff.rfl (hword _ _ inA u v a b q α) rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **It keeps the families** when the fields at the natural times keep the symmetric
functionals. -/
theorem extendTime_fieldFamily_mem
    (hτ : ∀ (r i K : ℕ), i ≤ K →
      ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ U,
      PowerSeries.coeff i
          (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ i)) x U) =
        PowerSeries.coeff i
          (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K)) x U))
    (hsymm : ∀ (r K : ℕ) (g : List ((G.boundaryData G.eta).variables ι).Point → StateRing),
      IsSymmetricFunctional g → IsSymmetricFunctional fun U =>
        listKernelValue (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K) U) g)
    {F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (hF : F ∈ timeFunctionals ι G) :
    extendTime G.eta (fieldFamily τ) F ∈ timeFunctionals ι G := by
  refine mem_timeFunctionals_of_evalTime fun r => ?_
  rw [← timeValue_evalTime]
  obtain ⟨hx, hxw⟩ := evalTime_mem hF (r : LaurentPolynomial ℂ)
  set x := evalTime (r : LaurentPolynomial ℂ) ∘ F
  have h : ∀ K, ∃ y, IsSymmetricFunctional y ∧
      EqUpTo K y (timeValue (extendTime G.eta (fieldFamily τ)) (r : LaurentPolynomial ℂ) x) :=
    fun K => ⟨_, isSymmetricFunctional_collapseField
      (fun g hg => isSymmetricFunctional_liftKernel (hsymm r K) hg) ⟨hx, hxw⟩,
      fun l j hj => (coeff_timeValue_extendTime (hτ r) hx hj.le l).symm⟩
  exact ⟨mem_formalFunctionals_of_eqUpTo fun K => ⟨_, (h K).choose_spec.1.1, (h K).choose_spec.2⟩,
    mem_wordSymmetricSubmodule_of_eqUpTo G fun K =>
      ⟨_, (h K).choose_spec.1.2, (h K).choose_spec.2⟩⟩

end QuantisationTheory.BVBFV

end
