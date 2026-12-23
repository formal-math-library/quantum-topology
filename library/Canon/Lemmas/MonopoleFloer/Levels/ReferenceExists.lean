/-
The signs of a reference exist over a simply connected space.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MovingComplexTerms
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ClosedWays
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTurns

/-!
# The signs of a reference exist

The limits `r w` of operators over the cylinders for the data of a family move continuously.  Signs
of the operators which lead from them to complex linear limits can be chosen for all parameters in a
simply connected space, such that they agree with the complex signs and do not jump.  The coherent
signs for one datum differ from them by one common sign.  These common signs say how the coherent
signs for different data fit together.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isReferenceSign`.
-/

open MeasureTheory UniformSpace
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs

namespace InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {J C r : H →L[ℝ] H}

/-- The term of a complex structure, by a complex linear limit. -/
private theorem IsComplexFor.eq_sub (h : IsComplexFor R J C) {b β : H →L[ℝ] H}
    (hb : conjugateTerm J C (b - β) = b - β) : C = (β - b) ∘L J - J ∘L (β - b) := by
  have h1 (x : H) : J (J x) = -x := DFunLike.congr_fun h.comp_self x
  refine ContinuousLinearMap.ext fun x => ?_
  have h2 : -(J (b (J x) - β (J x)) + J (C x)) = b x - β x := DFunLike.congr_fun hb x
  have h3 := congrArg J h2
  rw [← map_add, ← map_neg, h1, neg_neg, map_sub] at h3
  change C x = β (J x) - b (J x) - J (β x - b x)
  rw [map_sub]
  linear_combination (norm := module) h3

variable [CompleteSpace H] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- Signs which agree with the complex ones have one common ratio to coherent signs. -/
private theorem AreLinearSigns.mul_eq_one
    {f : (unitInterval → H →L[ℝ] H) → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hf : AreLinearSigns hσ R J C r f) (h : IsGreenLine hσ R β τ) {k i j : 𝓛} (hk : β k = r)
    (hi : conjugateTerm J C (β i) = β i) (hj : conjugateTerm J C (β j) = β j)
    (hij : IsMultiple 1 (greenHull σ R (β i) (β j))
      (complexSigns (onUnknowns R J C) (J.compLpL 2 volume)) (τ i j)) {m n m' n' : ℕ}
    {T : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    {T' : SquarePaths H × (Fin m' → ℝ) →L[ℝ] SquarePaths H × (Fin n' → ℝ)}
    (hT : corner T ∈ greenHull σ R r (β i)) (hTi : T.IsInvertible)
    (hT' : corner T' ∈ greenHull σ R r (β j)) (hTi' : T'.IsInvertible) :
    τ k i T * f (fun _ => β i) T * (τ k j T' * f (fun _ => β j) T') = 1 := by
  obtain ⟨D, hD⟩ := exists_isMoving_greenHull (Z := unitInterval) hσ (R := fun _ => R)
    continuous_const (fun _ => h.isGreen) (β₀ := fun _ => β i) (β₁ := fun _ => β j)
    continuous_const continuous_const (fun _ => h.isInvertible i) fun _ => h.isInvertible j
  exact hf.mul_eq h hk ⟨continuous_const, fun _ => h.isInvertible i, hi⟩
    ⟨continuous_const, fun _ => h.isInvertible j, hj⟩ rfl rfl hT hTi hT' hTi'
    ⟨D, fun _ => τ i j, (h.isSignedLine.orients i j).orientsMoving hD, .refl _ _, hij⟩

omit [CompleteSpace H] in
/-- Operators of a class which isomorphisms carry to operators on paths. -/
private theorem corner_carried_mem_greenHull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E ≃L[ℝ] SquarePaths H} {b : F ≃L[ℝ] SquarePaths H}
    {𝒟 : Set (E →L[ℝ] F)} {β β' : H →L[ℝ] H}
    (h : carriedClass a b 𝒟 = greenOperators σ R (β - β) β') {m n : ℕ}
    {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hS : corner S ∈ 𝒟) :
    corner (carried a b S) ∈ greenHull σ R 0 β' := by
  rw [sub_self] at h
  rw [corner_carried]
  exact subset_hull _ (h ▸ comp_comp_mem_carriedClass hS)

/-- Operators with further unknowns and equations in isomorphic spaces. -/
private theorem carried_apply_eq {E F G K U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] K} (S : E × U →L[ℝ] F × W)
    {x : E} {y : G} (h : a x = y) (c : U) :
    carried a b S (y, c) = (b (S (x, c)).1, (S (x, c)).2) :=
  congrArg (fun x => (b (S (x, c)).1, (S (x, c)).2)) (a.symm_apply_eq.2 h.symm)

/-- A sign as a product of three signs. -/
private theorem eq_mul_mul {a a' b c d : ℤ} (h : a * b * (c * d) = 1) (ha : a = a')
    (ha' : a' * a' = 1) (hb : b * b = 1) (hd : d * d = 1) : c = a' * b * d := by
  subst ha
  linear_combination a * b * d * h - c * (b * b * d * d * ha' + d * d * hb + hd)

/-- Products of signs with one common factor. -/
private theorem mul_eq_mul_of_eq {a b c d x y : ℤ} (ha : a = c * x) (hb : b = d * y) (h : x = y)
    (hx : x * x = 1) : a * b = c * d := by
  subst ha hb h
  linear_combination c * d * hx

end InstantonKnot

end FurtherProofs

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

set_option maxSynthPendingDepth 3

namespace SliceDatum

variable {D : SliceDatum}

/-- Static operators with the limits of a datum. -/
private theorem isInvertible_greenOperator (r s : D.Limit) :
    (greenOperator (H := Completion (SmoothSection D.pairs)) (D.green r.term)
      (.const ℝ (s.term - r.term))).IsInvertible := by
  obtain ⟨ρ, hρ⟩ := D.exists_isLimitLine
  obtain ⟨τ, hτ⟩ := hρ.exists_isPathLine r.isInvertible_line
  exact hτ.isGreenLine.isInvertible s

/-- The ratio of coherent signs for one datum and of signs which agree with the complex ones. -/
private theorem exists_forall_eq_mul {r : D.Limit} {C : D.ZeroTerm}
    (hC : IsComplexFor (H := Completion (SmoothSection D.pairs)) (D.green r.term)
      D.isComplexField.term C)
    (hC' : ∀ y : D.ComplexTerm,
      conjugateTerm D.isComplexField.term C (y.1 - r.term) = y.1 - r.term)
    {f : (unitInterval → D.ZeroTerm) → BorderFunction
      (SquarePaths (Completion (SmoothSection D.pairs)))
      (SquarePaths (Completion (SmoothSection D.pairs)))}
    (hf : AreLinearSigns (H := Completion (SmoothSection D.pairs)) (σ := -1) (by norm_num)
      (D.green r.term) D.isComplexField.term C 0 f) {ρ : D.LimitSigns} (hρ : D.IsLimitLine ρ) :
    ∃ e : ℤ, e * e = 1 ∧ ∀ {τ : D.PathSigns}, IsPathLine r.term ρ τ → ∀ (y : D.ComplexTerm)
      {m n : ℕ} {T : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin m → ℝ) →L[ℝ]
        SquarePaths (Completion (SmoothSection D.pairs)) × (Fin n → ℝ)},
      corner T ∈ greenHull (-1) (D.green r.term) 0 (y.1 - r.term) → T.IsInvertible →
        τ r (.inr y) T = e * f (fun _ => y.1 - r.term) T := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty D.ComplexTerm)
  have hβ := r.isInvertible_line
  obtain ⟨p, q, S, hS, hi⟩ := (isGlueing_limits 0 r r (.inr y₀)).second.exists_isInvertible
  have h1 : corner (carried (jetPaths hβ) D.valuePaths S) ∈
      greenHull (H := Completion (SmoothSection D.pairs)) (-1) (D.green r.term) 0
        (y₀.1 - r.term) :=
    corner_carried_mem_greenHull (H := Completion (SmoothSection D.pairs))
      (carriedClass_lines hβ (by norm_num) r.term y₀.1) hS
  have h2 (y : D.ComplexTerm) : IsLinearPath (H := Completion (SmoothSection D.pairs))
      (D.green r.term) D.isComplexField.term C fun _ => y.1 - r.term :=
    ⟨continuous_const, fun _ => isInvertible_greenOperator r (.inr y), hC' y⟩
  have h3 := (hρ.orients r (.inr y₀)).mul_self hS hi
  have h4 := (hf.orients (h2 y₀)).mul_self h1 (isInvertible_carried hi)
  refine ⟨ρ r (.inr y₀) S * f (fun _ => y₀.1 - r.term) (carried (jetPaths hβ) D.valuePaths S),
    ?_, fun {τ} hτ y {m n T} hT hTi => ?_⟩
  · exact (mul_mul_mul_comm _ _ _ _).trans (by rw [h3, h4, one_mul])
  · exact eq_mul_mul (hf.mul_eq_one hτ.isGreenLine (k := r) (i := .inr y₀) (j := .inr y)
      (sub_self _) (hC' y₀) (hC' y) (hτ.isMultiple_complexSigns hβ hρ hC y₀ y) h1
      (isInvertible_carried hi) hT hTi) (hτ.apply_eq hS hi fun J c =>
        carried_apply_eq S (jetPaths_apply hβ J) c).2 h3 h4
      ((hf.orients (h2 y)).mul_self hT hTi)

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **The signs of a reference exist** over a simply connected space. -/
theorem exists_isReferenceSign {W : Type*} [TopologicalSpace W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] {s : W → V} (hs : Continuous s)
    {r : ∀ w, (P.datum (s w)).Limit} (hr : P.IsMovingLimit s r) : ∃ u, P.IsReferenceSign s r u := by
  choose C hC hC' using fun w => SliceDatum.exists_isComplexFor_green (r w).isInvertible_line
  have h1 : Continuous fun w =>
      (P.sliceChange (s w) 0).arrowCongr (P.sliceChange (s w) 0) (C w) := by
    have b (w) : (P.datum (s w)).ComplexTerm := Classical.arbitrary _
    exact (P.continuous_commutator 0 hs hr fun w => (b w).2.1).congr fun w => congrArg _
      ((hC w).eq_sub (H := Completion (SmoothSection (P.datum (s w)).pairs)) (hC' w (b w))).symm
  have h2 : Continuous fun w => (P.sliceChange (s w) 0).arrowCongr (P.sliceChange (s w) 0)
      (P.datum (s w)).isComplexField.term := by
    refine continuous_const (y := (P.datum 0).isComplexField.term).congr fun w =>
      ContinuousLinearMap.ext fun x => ?_
    exact ((P.sliceChange_term (s w) 0 _).trans
      (congrArg _ ((P.sliceChange (s w) 0).apply_symm_apply x))).symm
  obtain ⟨f, hf⟩ := exists_areLinearSigns (H := Completion (SmoothSection (P.datum 0).pairs))
    (σ := -1) (hσ := by norm_num) (S := fun w => Completion (SmoothSection (P.datum (s w)).pairs))
    (fun w => P.sliceChange (s w) 0) (R := fun w => (P.datum (s w)).green (r w).term)
    (P.continuous_green 0 hs hr fun w => (r w).isInvertible_line)
    (fun w => SliceDatum.isGreen_green (r w).isInvertible_line)
    (J := fun w => (P.datum (s w)).isComplexField.term) (C := C)
    (r := fun w => (r w).term - (r w).term) h2 h1
    (by simp only [sub_self, map_zero]; exact continuous_const) hC
    (fun w => SliceDatum.isInvertible_greenOperator (r w) (r w)) fun w => by
      obtain ⟨b⟩ := (inferInstance : Nonempty (P.datum (s w)).ComplexTerm)
      exact ⟨_, hC' w b, SliceDatum.isInvertible_greenOperator (r w) (.inr b)⟩
  simp only [sub_self] at hf
  choose! u hu hu' using fun w (ρ : (P.datum (s w)).LimitSigns)
      (hρ : (P.datum (s w)).IsLimitLine ρ) =>
    SliceDatum.exists_forall_eq_mul (hC w) (hC' w) (hf.areLinearSigns w) hρ
  refine ⟨u, fun {w ρ} hρ => hu w ρ hρ,
    fun {ℓ} hℓ {y} hy {m n T} hT {ρ ρ'} hρ hρ' {τ τ'} hτ hτ' => ?_⟩
  have h3 (v : unitInterval) : IsLinearPath
      (H := Completion (SmoothSection (P.datum (s (ℓ v))).pairs))
      ((P.datum (s (ℓ v))).green (r (ℓ v)).term) (P.datum (s (ℓ v))).isComplexField.term (C (ℓ v))
      fun _ => (y v).1 - (r (ℓ v)).term :=
    ⟨continuous_const, fun _ => SliceDatum.isInvertible_greenOperator (r (ℓ v)) (.inr (y v)),
      hC' (ℓ v) (y v)⟩
  exact mul_eq_mul_of_eq (hu' (ℓ 0) ρ hρ hτ (y 0) (hT.corner_mem 0) (hT.isInvertible 0))
    (hu' (ℓ 1) ρ' hρ' hτ' (y 1) (hT.corner_mem 1) (hT.isInvertible 1))
    (hf.eq_of_continuous (x := fun v _ => (y v).1 - (r (ℓ v)).term) hℓ
      (((hy.sub (hr.comp hℓ)).comp continuous_fst).congr fun _ => (map_sub _ _ _).symm)
      hT.continuous h3 hT.corner_mem hT.isInvertible)
    (((hf.areLinearSigns (ℓ 0)).orients (h3 0)).mul_self (hT.corner_mem 0) (hT.isInvertible 0))

end DataPath

end FurtherProofs.MonopoleKnot
