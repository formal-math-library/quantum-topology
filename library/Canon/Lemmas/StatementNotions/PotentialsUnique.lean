/-
Ricci potentials are unique.
-/
import Canon.Lemmas.Manifold.KahlerLeviCivita
import Canon.Lemmas.Manifold.LeviFormMaximum
import Canon.Lemmas.FurtherNotions.HitchinOperator.Volume
import Canon.StatementNotions.PublishedConnection

/-!
# Ricci potentials are unique

On a closed connected manifold a complex structure has at most one Ricci potential: the difference
`u` of two of them has `dd^c u = 0`, so it is constant by the maximum principle, and its average is
zero.

## Main results

* `Manifold.IsRicciForm.unique`: the Ricci form is unique.
* `Manifold.IsRicciPotential.unique`: the Ricci potential is unique.
* `StatementNotions.ArePublishedPotentials.unique`: the same for a family of complex structures.
-/

open MeasureTheory VectorField FurtherNotions.HitchinOperator
open scoped Manifold ContDiff

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M]
  {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}

namespace Manifold

/-- A Kähler structure of a symplectic form is determined by its complex structure. -/
theorem KahlerStructure.eq_of_J_eq {K K' : KahlerStructure (𝓡 m) Ω} (h : K.J = K'.J) : K = K' := by
  have hs : K.symplecticForm = K'.symplecticForm := by
    have hf : K.symplecticForm.toFun = K'.symplecticForm.toFun := funext fun x =>
      ContinuousAlternatingMap.ext fun v => by
        rw [show v = ![v 0, v 1] from List.ofFn_inj.1 rfl, K.symplecticForm_apply,
          K'.symplecticForm_apply]
    cases hK : K.symplecticForm
    cases hK' : K'.symplecticForm
    simp only [hK, hK'] at hf
    subst hf
    rfl
  cases K
  cases K'
  cases h
  cases hs
  rfl

/-- **The Ricci form of a Kähler structure is unique.** -/
theorem IsRicciForm.unique {K : KahlerStructure (𝓡 m) Ω}
    {ric ric' : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
    (h : IsRicciForm K ric) (h' : IsRicciForm K ric') : ric = ric' := by
  obtain ⟨_, D, hD⟩ := h
  obtain ⟨_, D', hD'⟩ := h'
  obtain ⟨D₀, hu⟩ := K.exists_kahlerConnection_unique
  have e : D.R = D'.R := (hu D).1.trans (hu D').1.symm
  funext x
  ext v w
  rw [hD x v w, hD' x v w, e]

/-- On the fields `X` and `J X` the form `dd^c F` is the Levi form of `F`. -/
theorem ddc_apply_complexStructure (K : KahlerStructure (𝓡 m) Ω) (F : M → ℝ)
    (X : Π x : M, TangentSpace (𝓡 m) x) (x : M) :
    ddc K F X (fun y => K.J y (X y)) x = leviForm K.J F X x := by
  have h₁ : (fun y => -mvfderiv (𝓡 m) F y (K.J y (K.J y (X y)))) =
      fun y => mvfderiv (𝓡 m) F y (X y) := funext fun y => by rw [K.J_J, map_neg, neg_neg]
  have h₂ : mvfderiv (𝓡 m) (fun y => -mvfderiv (𝓡 m) F y (K.J y (X y))) x (K.J x (X x)) =
      -mvfderiv (𝓡 m) (fun y => mvfderiv (𝓡 m) F y (K.J y (X y))) x (K.J x (X x)) :=
    congrArg (fun L => L (K.J x (X x))) (mvfderiv_neg (I := 𝓡 m)
      (g := fun y => mvfderiv (𝓡 m) F y (K.J y (X y))) (x := x))
  change mvfderiv (𝓡 m) (fun y => -mvfderiv (𝓡 m) F y (K.J y (K.J y (X y)))) x (X x) -
    mvfderiv (𝓡 m) (fun y => -mvfderiv (𝓡 m) F y (K.J y (X y))) x (K.J x (X x)) -
      -mvfderiv (𝓡 m) F x (K.J x (mlieBracket (𝓡 m) X (fun y => K.J y (X y)) x)) = _
  rw [h₁, h₂, sub_neg_eq_add, sub_neg_eq_add, leviForm]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [PreconnectedSpace M]

/-- **The Ricci potential of a Kähler structure on a closed connected manifold is unique.** -/
theorem IsRicciPotential.unique {K : KahlerStructure (𝓡 m) Ω} {vol vol' : LiouvilleMeasure (𝓡 m) Ω}
    {n : ℕ} {ric ric' : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
    {F F' : M → ℝ} (h : IsRicciPotential K vol n ric F) (h' : IsRicciPotential K vol' n ric' F') :
    F = F' := by
  have := h.isRicciForm.1
  have := isFiniteMeasure_of_symplecticForm K.symplecticForm_apply vol'
  have hu : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => F x + -1 * F' x :=
    h.contMDiff.add (contMDiff_const.mul h'.contMDiff)
  obtain ⟨a, ha⟩ := exists_eq_const_of_leviForm_eq_zero K.contMDiff_J hu fun X hX x => by
    have e := h.ric_eq X _ hX (K.contMDiff_J X hX) x
    rw [h.isRicciForm.unique h'.isRicciForm, h'.ric_eq X _ hX (K.contMDiff_J X hX) x,
      ddc_apply_complexStructure, ddc_apply_complexStructure, add_right_inj] at e
    rw [leviForm_add_const_mul (-1) (h.contMDiff x) (h'.contMDiff x) (hX x)
      (K.contMDiff_J X hX x), e]
    ring
  have hF : F = fun x => a + F' x := funext fun x => by linear_combination ha x
  rcases isEmpty_or_nonempty M with _ | _
  · exact funext isEmptyElim
  have hi := h.integral_eq_zero
  rw [liouvilleMeasure_eq vol vol', hF, integral_add (integrable_const a)
    (h'.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    h'.integral_eq_zero, integral_const, add_zero, smul_eq_mul, mul_eq_zero,
    measureReal_eq_zero_iff] at hi
  rw [hF, hi.resolve_left (measure_univ_ne_zero_of_symplecticForm K.symplecticForm_apply vol')]
  simp

end Manifold

/-- **The Ricci potentials of a family of complex structures on a closed connected manifold are
unique.** -/
theorem StatementNotions.ArePublishedPotentials.unique [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [PreconnectedSpace M] {𝒯 : Type*} {n : ℕ}
    {J : 𝒯 → Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x} {F F' : 𝒯 → M → ℝ}
    (h : ArePublishedPotentials Ω n J F) (h' : ArePublishedPotentials Ω n J F') : F = F' := by
  funext σ
  obtain ⟨K, vol, ric, hJ, -, hF⟩ := h σ
  obtain ⟨K', vol', ric', hJ', -, hF'⟩ := h' σ
  obtain rfl := Manifold.KahlerStructure.eq_of_J_eq (hJ.trans hJ'.symm)
  exact hF.unique hF'
