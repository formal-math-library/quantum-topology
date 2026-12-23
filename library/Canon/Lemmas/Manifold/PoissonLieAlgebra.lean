/-
The smooth functions on a symplectic manifold are a Lie algebra.
-/
import Canon.Geometry.Manifold.Symplectic.PoissonBracketAt
import Canon.Lemmas.ComplementaryLemmas.Cotangent.VectorField
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The Lie algebra of functions on a symplectic manifold

The Poisson bracket of two functions on a finite-dimensional symplectic manifold over `ℝ` or `ℂ` is
the symplectic product of their Hamiltonian vectors.  The bracket of smooth functions is smooth,
and makes them a Lie algebra that acts on itself by derivations.  In a chart the Jacobi identity is
a sum of second derivatives of the functions, which cancel, and of derivatives of the form, which
add up to its exterior derivative.

## Main results

* `Manifold.isPoissonBracketAt_iff_exists_hamiltonian`: the bracket as a symplectic product.
* `SymplecticForm.isPoissonBracketAt_iff`: the bracket of a real symplectic form.
* `Manifold.IsSymplecticOver.exists_lieBracket`: the Lie algebra of the smooth functions.
-/

open Filter Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A 2-form as a map from vectors to covectors. -/
def twoFormFlat : (E [⋀^Fin 2]→L[𝕜] 𝕜) →L[𝕜] E →L[𝕜] E →L[𝕜] 𝕜 :=
  (ContinuousLinearMap.compL 𝕜 E (E [⋀^Fin 1]→L[𝕜] 𝕜) (E →L[𝕜] 𝕜)
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := 𝕜)
      (0 : Fin 1)).symm.toContinuousLinearEquiv).comp
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap

theorem twoFormFlat_apply (φ : E [⋀^Fin 2]→L[𝕜] 𝕜) (v w : E) : twoFormFlat φ v w = φ ![v, w] := by
  refine congrArg φ (funext fun i => ?_)
  fin_cases i <;> rfl

theorem twoFormFlat_swap (φ : E [⋀^Fin 2]→L[𝕜] 𝕜) (v w : E) :
    twoFormFlat φ v w = -twoFormFlat φ w v := by
  rw [twoFormFlat_apply, twoFormFlat_apply]
  refine Eq.trans (congrArg φ (funext fun i => ?_)) (φ.map_swap ![w, v] (i := 0) (j := 1)
    (by decide))
  fin_cases i <;> rfl

theorem contDiff_twoFormFlat {n : ℕ∞ω} :
    ContDiff 𝕜 n (twoFormFlat : (E [⋀^Fin 2]→L[𝕜] 𝕜) → E →L[𝕜] E →L[𝕜] 𝕜) := by
  fun_prop

variable {s : Set E} {z : E} (hs : UniqueDiffWithinAt 𝕜 s z) (hz : z ∈ s)
  {A : E → E →L[𝕜] E →L[𝕜] 𝕜} (hA : DifferentiableWithinAt 𝕜 A s z)

include hs hz hA

/-- The derivative of a field of alternating forms is alternating. -/
theorem fderivWithin_swap (ha : ∀ y ∈ s, ∀ v w, A y v w = -A y w v) (u v w : E) :
    fderivWithin 𝕜 A s z u v w = -fderivWithin 𝕜 A s z u w v := by
  have h (v w : E) := ((hA.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const v z s)).clm_apply
    (hasFDerivWithinAt_const w z s)).fderivWithin hs
  have h' := (h w v).symm.trans (fderivWithin_congr (f := fun y => -A y v w)
    (fun y hy => ha y hy w v) (ha z hz w v))
  rw [fderivWithin_fun_neg hs, h] at h'
  refine Eq.symm ?_
  simpa using congrArg (fun φ => -φ u) h'

/-- The derivative of the product of two Hamiltonian vector fields. -/
theorem fderivWithin_apply_hamiltonian (ha : ∀ v w, A z v w = -A z w v) {P Q : E → E →L[𝕜] 𝕜}
    {X Y : E → E} (hP : DifferentiableWithinAt 𝕜 P s z) (hY : DifferentiableWithinAt 𝕜 Y s z)
    (hXP : A z (X z) = P z) (hYQ : (fun y => A y (Y y)) =ᶠ[𝓝[s] z] Q) (v : E) :
    fderivWithin 𝕜 (fun y => P y (Y y)) s z v = fderivWithin 𝕜 P s z v (Y z) -
      fderivWithin 𝕜 Q s z v (X z) + fderivWithin 𝕜 A s z v (Y z) (X z) := by
  rw [fderivWithin_clm_apply hs hP hY, ← hYQ.fderivWithin_eq_of_mem hz,
    fderivWithin_clm_apply hs hA hY]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ← hXP,
    ha (X z)]
  ring

/-- The Jacobi identity for the products of three Hamiltonian vector fields. -/
theorem sum_fderivWithin_apply_hamiltonian (ha : ∀ y ∈ s, ∀ v w, A y v w = -A y w v)
    (hd : ∀ u v w, fderivWithin 𝕜 A s z u v w + fderivWithin 𝕜 A s z v w u +
      fderivWithin 𝕜 A s z w u v = 0)
    {F : Fin 3 → E → 𝕜} {X : Fin 3 → E → E}
    (hF : ∀ i, DifferentiableWithinAt 𝕜 (fderivWithin 𝕜 (F i) s) s z)
    (hF' : ∀ i, IsSymmSndFDerivWithinAt 𝕜 (F i) s z)
    (hX : ∀ i, DifferentiableWithinAt 𝕜 (X i) s z)
    (hXF : ∀ i, (fun y => A y (X i y)) =ᶠ[𝓝[s] z] fderivWithin 𝕜 (F i) s) :
    ∑ i, fderivWithin 𝕜 (fun y => fderivWithin 𝕜 (F i) s y (X (i + 1) y)) s z (X (i + 2) z) =
      0 := by
  have key (i j : Fin 3) := fderivWithin_apply_hamiltonian hs hz hA (ha z hz) (hF i) (hX j)
    ((hXF i).self_of_nhdsWithin hz) (hXF j)
  simp only [key, Fin.sum_univ_three]
  have h := hd (X 0 z) (X 1 z) (X 2 z)
  have h0 := hF' 0 (X 1 z) (X 2 z)
  have h1 := hF' 1 (X 2 z) (X 0 z)
  have h2 := hF' 2 (X 0 z) (X 1 z)
  have h3 := fderivWithin_swap hs hz hA ha (X 0 z) (X 1 z) (X 2 z)
  have h4 := fderivWithin_swap hs hz hA ha (X 1 z) (X 2 z) (X 0 z)
  have h5 := fderivWithin_swap hs hz hA ha (X 2 z) (X 0 z) (X 1 z)
  simp only [zero_add, show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl]
  linear_combination -h0 - h1 - h2 + h3 + h4 + h5 - h

end Field

section Bracket

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[𝕜] 𝕜} {f h : M → 𝕜} {x : M} {b b' : 𝕜}

/-- The bracket has at most one value. -/
theorem IsPoissonBracketAt.unique (hb : IsPoissonBracketAt I σ f h x b)
    (hb' : IsPoissonBracketAt I σ f h x b') : b = b' := by
  obtain ⟨hσ, -, -, X, hX, rfl⟩ := hb
  obtain ⟨-, -, -, X', hX', rfl⟩ := hb'
  congr 1
  refine sub_eq_zero.1 (hσ.nondegenerate x _ fun Y => ?_)
  have h := (σ x).vecCons_add ![Y] (X - X') X'
  rw [sub_add_cancel] at h
  exact right_eq_add.1 (((hX' Y).trans (hX Y).symm).trans h)

/-- Every covector of a finite-dimensional symplectic manifold is the product with a vector. -/
theorem IsSymplecticOver.exists_apply_eq [FiniteDimensional 𝕜 E] (hσ : IsSymplecticOver I σ)
    (φ : TangentSpace I x →ₗ[𝕜] 𝕜) : ∃ X, ∀ Y, σ x ![X, Y] = φ Y := by
  have : FiniteDimensional 𝕜 (TangentSpace I x) := ‹FiniteDimensional 𝕜 E›
  have hu (X Y : TangentSpace I x) : ![X, Y] = Function.update ![X, 0] 1 Y := by
    ext i
    fin_cases i <;> rfl
  let B : TangentSpace I x →ₗ[𝕜] Module.Dual 𝕜 (TangentSpace I x) :=
    LinearMap.mk₂ 𝕜 (fun X Y => σ x ![X, Y]) (fun X X' Y => (σ x).vecCons_add ![Y] X X')
      (fun c X Y => (σ x).vecCons_smul ![Y] c X)
      (fun X Y Y' => by rw [hu, hu X Y, hu X Y', (σ x).map_update_add])
      (fun c X Y => by rw [hu, hu X Y, (σ x).map_update_smul])
  have hB : Function.Injective B := (injective_iff_map_eq_zero B).2 fun X hX =>
    hσ.nondegenerate x X fun Y => LinearMap.congr_fun hX Y
  obtain ⟨X, hX⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hB φ
  exact ⟨X, LinearMap.congr_fun hX⟩

/-- **The Poisson bracket is the symplectic product of the Hamiltonian vectors** `X` and `Y` of the
two functions. -/
theorem isPoissonBracketAt_iff_exists_hamiltonian [FiniteDimensional 𝕜 E]
    (hσ : IsSymplecticOver I σ) (hf : MDifferentiableAt I 𝓘(𝕜, 𝕜) f x)
    (hh : MDifferentiableAt I 𝓘(𝕜, 𝕜) h x) :
    IsPoissonBracketAt I σ f h x b ↔ ∃ X Y : TangentSpace I x,
      (∀ Z, σ x ![X, Z] = mfderiv I 𝓘(𝕜, 𝕜) f x Z) ∧
        (∀ Z, σ x ![Y, Z] = mfderiv I 𝓘(𝕜, 𝕜) h x Z) ∧ σ x ![X, Y] = b := by
  constructor
  · rintro ⟨-, -, -, Y, hY, hb⟩
    obtain ⟨X, hX⟩ := hσ.exists_apply_eq (mfderiv I 𝓘(𝕜, 𝕜) f x).toLinearMap
    exact ⟨X, Y, hX, hY, (hX Y).trans hb⟩
  · rintro ⟨X, Y, hX, hY, hb⟩
    exact ⟨hσ, hf, hh, Y, hY, (hX Y).symm.trans hb⟩

end Bracket

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[𝕜] 𝕜} {f h : M → 𝕜} {x : M}

omit [FiniteDimensional 𝕜 E] [IsManifold I ∞ M] in
/-- The form in a chart. -/
theorem twoFormFlat_chartTwoForm (y v w : E) : twoFormFlat (chartTwoForm I σ x y) v w =
    σ ((extChartAt I x).symm y) ![mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) y v,
      mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) y w] := by
  refine (twoFormFlat_apply _ v w).trans (congrArg (σ _) (funext fun i => ?_))
  fin_cases i <;> rfl

/-- In a chart the form is nondegenerate. -/
theorem IsSymplecticOver.isInvertible_flat (hσ : IsSymplecticOver I σ) {y : E}
    (hy : y ∈ (extChartAt I x).target) : (twoFormFlat (chartTwoForm I σ x y)).IsInvertible := by
  have hinj : Function.Injective (twoFormFlat (chartTwoForm I σ x y)).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hD := isInvertible_mfderivWithin_extChartAt_symm (I := I) hy
    refine hD.injective ((hσ.nondegenerate _ _ fun w => ?_).trans (map_zero _).symm)
    obtain ⟨w, rfl⟩ := hD.surjective w
    exact (twoFormFlat_chartTwoForm y v w).symm.trans (DFunLike.congr_fun hv w)
  exact ⟨(LinearMap.linearEquivOfInjective _ hinj (Subspace.dual_finrank_eq.symm.trans
    LinearMap.toContinuousLinearMap.finrank_eq)).toContinuousLinearEquiv, by ext; rfl⟩

omit [FiniteDimensional 𝕜 E] in
theorem IsSymplecticOver.contDiffWithinAt_flat (hσ : IsSymplecticOver I σ) (x : M) :
    ContDiffWithinAt 𝕜 ∞ (fun y => twoFormFlat (chartTwoForm I σ x y)) (range I)
      (extChartAt I x x) :=
  contDiff_twoFormFlat.comp_contDiffWithinAt (hσ.contDiffWithinAt x)

omit [FiniteDimensional 𝕜 E] in
/-- The form in a chart is closed. -/
theorem IsSymplecticOver.sum_fderivWithin (hσ : IsSymplecticOver I σ) (x : M) (u v w : E) :
    let A := fderivWithin 𝕜 (fun y => twoFormFlat (chartTwoForm I σ x y)) (range I)
      (extChartAt I x x)
    A u v w + A v w u + A w u v = 0 := by
  intro A
  have hz : extChartAt I x x ∈ range I := mem_range_self _
  have hs := I.uniqueDiffOn _ hz
  have hd := (hσ.contDiffWithinAt_flat x).differentiableWithinAt (by simp)
  have hA (v w : E) : fderivWithin 𝕜 (fun y => chartTwoForm I σ x y ![v, w]) (range I)
      (extChartAt I x x) = (A.flip v).flip w := by
    simpa [twoFormFlat_apply, A] using ((hd.hasFDerivWithinAt.clm_apply
      (hasFDerivWithinAt_const v _ _)).clm_apply (hasFDerivWithinAt_const w _ _)).fderivWithin hs
  have h := DFunLike.congr_fun (hσ.closed x) ![u, v, w]
  rw [extDerivWithin_apply ((hσ.contDiffWithinAt x).differentiableWithinAt (by simp)) hs] at h
  have h0 : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by ext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by ext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_three, h0, h1, h2, hA, hA, hA] at h
  change (-1) ^ 0 • A u v w + (-1) ^ 1 • A v u w + (-1) ^ 2 • A w u v = 0 at h
  rw [fderivWithin_swap hs hz hd (fun y _ v w => twoFormFlat_swap _ v w) v u w] at h
  simpa [A] using h

/-- The bracket in a chart. -/
theorem IsSymplecticOver.isPoissonBracketAt (hσ : IsSymplecticOver I σ) {y : E}
    (hy : y ∈ (extChartAt I x).target)
    (hf : MDifferentiableAt I 𝓘(𝕜, 𝕜) f ((extChartAt I x).symm y))
    (hh : MDifferentiableAt I 𝓘(𝕜, 𝕜) h ((extChartAt I x).symm y)) :
    IsPoissonBracketAt I σ f h ((extChartAt I x).symm y)
      (fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (range I) y
        ((twoFormFlat (chartTwoForm I σ x y)).inverse
          (fderivWithin 𝕜 (h ∘ (extChartAt I x).symm) (range I) y))) := by
  have hD := isInvertible_mfderivWithin_extChartAt_symm (I := I) hy
  have hc {f : M → 𝕜} (hf : MDifferentiableAt I 𝓘(𝕜, 𝕜) f ((extChartAt I x).symm y)) :
      fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (range I) y =
        (mfderiv I 𝓘(𝕜, 𝕜) f ((extChartAt I x).symm y)).comp
          (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) y) := by
    rw [← mfderivWithin_eq_fderivWithin]
    exact mfderiv_comp_mfderivWithin _ hf (mdifferentiableWithinAt_extChartAt_symm hy)
      (I.uniqueMDiffOn _ (extChartAt_target_subset_range x hy))
  refine ⟨hσ, hf, hh, mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) y
    ((twoFormFlat (chartTwoForm I σ x y)).inverse
          (fderivWithin 𝕜 (h ∘ (extChartAt I x).symm) (range I) y)), fun Y => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := hD.surjective Y
    exact (twoFormFlat_chartTwoForm y _ w).symm.trans (DFunLike.congr_fun
      ((ContinuousLinearMap.IsInvertible.self_apply_inverse (hσ.isInvertible_flat hy) _).trans
        (hc hh)) w)
  · rw [hc hf]
    rfl

omit [FiniteDimensional 𝕜 E] [IsManifold I ∞ M] in
theorem contDiffWithinAt_comp_symm (g : C^∞⟮I, M; 𝕜⟯) (x : M) :
    ContDiffWithinAt 𝕜 ∞ (g ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) :=
  (contMDiffAt_iff_source.1 (g.contMDiff x)).contDiffWithinAt

/-- Hamiltonian vector fields are smooth. -/
theorem IsSymplecticOver.contDiffWithinAt_hamiltonian (hσ : IsSymplecticOver I σ)
    (g : C^∞⟮I, M; 𝕜⟯) (x : M) :
    ContDiffWithinAt 𝕜 ∞ (fun y => (twoFormFlat (chartTwoForm I σ x y)).inverse
      (fderivWithin 𝕜 (g ∘ (extChartAt I x).symm) (range I) y)) (range I) (extChartAt I x x) := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  exact (ContDiffAt.comp_contDiffWithinAt _ (f := fun y => twoFormFlat (chartTwoForm I σ x y))
    (hσ.isInvertible_flat (mem_extChartAt_target x)).contDiffAt_map_inverse
      (hσ.contDiffWithinAt_flat x)).clm_apply
      ((contDiffWithinAt_comp_symm g x).fderivWithin_right I.uniqueDiffOn (m := ∞)
        (by simp) (mem_range_self _))

/-- **Smooth functions have a smooth Poisson bracket.** -/
theorem IsSymplecticOver.exists_isPoissonBracketAt (hσ : IsSymplecticOver I σ)
    (f g : C^∞⟮I, M; 𝕜⟯) :
    ∃ b : C^∞⟮I, M; 𝕜⟯, ∀ x, IsPoissonBracketAt I σ f g x (b x) := by
  have key (x : M) {y : E} (hy : y ∈ (extChartAt I x).target) := hσ.isPoissonBracketAt hy
    (f.contMDiff.mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp))
  have h (x : M) : ∃ b, IsPoissonBracketAt I σ f g x b := by
    have h := key x (mem_extChartAt_target x)
    rw [extChartAt_to_inv] at h
    exact ⟨_, h⟩
  choose b hb using h
  refine ⟨⟨b, fun x => ?_⟩, hb⟩
  refine contMDiffAt_iff_source.2 (ContDiffWithinAt.contMDiffWithinAt ?_)
  refine (((contDiffWithinAt_comp_symm f x).fderivWithin_right I.uniqueDiffOn
    (m := ∞) (by simp) (mem_range_self _)).clm_apply (hσ.contDiffWithinAt_hamiltonian g x)
      ).congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with y hy
  exact (hb _).unique (key x hy)

/-- **The smooth functions on a symplectic manifold are a Lie algebra** under the Poisson bracket,
and the bracket with a function is a derivation. -/
theorem IsSymplecticOver.exists_lieBracket (hσ : IsSymplecticOver I σ) :
    ∃ B : C^∞⟮I, M; 𝕜⟯ →ₗ[𝕜] C^∞⟮I, M; 𝕜⟯ →ₗ[𝕜] C^∞⟮I, M; 𝕜⟯,
      (∀ (f g : C^∞⟮I, M; 𝕜⟯) x, IsPoissonBracketAt I σ f g x (B f g x)) ∧ (∀ f, B f f = 0) ∧
        (∀ f g h, B (B f g) h + B (B g h) f + B (B h f) g = 0) ∧
          ∀ f g h, B f (g * h) = B f g * h + g * B f h := by
  choose B hB using hσ.exists_isPoissonBracketAt
  let d (f : C^∞⟮I, M; 𝕜⟯) (x : M) : E →L[𝕜] 𝕜 :=
    fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x)
  have hd (f : C^∞⟮I, M; 𝕜⟯) (x : M) : HasFDerivWithinAt (f ∘ (extChartAt I x).symm) (d f x)
      (range I) (extChartAt I x x) :=
    ((contDiffWithinAt_comp_symm f x).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hB' (f g : C^∞⟮I, M; 𝕜⟯) (x : M) : B f g x =
      d f x ((twoFormFlat (chartTwoForm I σ x (extChartAt I x x))).inverse (d g x)) := by
    have h := hσ.isPoissonBracketAt (mem_extChartAt_target x)
      (f.contMDiff.mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp))
    rw [extChartAt_to_inv] at h
    exact (hB f g x).unique h
  have hs (x : M) := I.uniqueDiffOn _ (mem_range_self (f := I) (chartAt H x x))
  have hadd (f g : C^∞⟮I, M; 𝕜⟯) (x : M) : d (f + g) x = d f x + d g x :=
    ((hd f x).add (hd g x)).fderivWithin (hs x)
  have hsmul (c : 𝕜) (f : C^∞⟮I, M; 𝕜⟯) (x : M) : d (c • f) x = c • d f x :=
    ((hd f x).const_smul c).fderivWithin (hs x)
  have hmul (f g : C^∞⟮I, M; 𝕜⟯) (x : M) : d (f * g) x = f x • d g x + g x • d f x := by
    have h := ((hd f x).mul (hd g x)).fderivWithin (hs x)
    simp only [Function.comp_apply, extChartAt_to_inv] at h
    exact h
  refine ⟨LinearMap.mk₂ 𝕜 B ?_ ?_ ?_ ?_, hB, fun f => ?_, fun f g h => ?_, fun f g h => ?_⟩
  · intro f f' g
    ext x
    simp [hB', hadd]
  · intro c f g
    ext x
    simp [hB', hsmul]
  · intro f g g'
    ext x
    simp [hB', hadd]
  · intro c f g
    ext x
    simp [hB', hsmul]
  · ext x
    obtain ⟨-, -, -, X, hX, h⟩ := hB f f x
    exact h.symm.trans ((hX X).symm.trans ((σ x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl
      (by decide)))
  · ext x
    have hz : extChartAt I x x ∈ range I := mem_range_self _
    let F (i : Fin 3) : C^∞⟮I, M; 𝕜⟯ := ![f, g, h] i
    have hB'' (f g : C^∞⟮I, M; 𝕜⟯) : d (B f g) x = fderivWithin 𝕜 (fun y =>
        fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (range I) y
          ((twoFormFlat (chartTwoForm I σ x y)).inverse
            (fderivWithin 𝕜 (g ∘ (extChartAt I x).symm) (range I) y))) (range I)
              (extChartAt I x x) := by
      refine Filter.EventuallyEq.fderivWithin_eq_of_mem ?_ hz
      filter_upwards [extChartAt_target_mem_nhdsWithin x] with y hy
      exact (hB f g _).unique (hσ.isPoissonBracketAt hy
        (f.contMDiff.mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp)))
    have key := sum_fderivWithin_apply_hamiltonian (hs x) hz
      ((hσ.contDiffWithinAt_flat x).differentiableWithinAt (by simp))
      (fun y _ => twoFormFlat_swap _) (hσ.sum_fderivWithin x)
      (F := fun i => F i ∘ (extChartAt I x).symm)
      (X := fun i y => (twoFormFlat (chartTwoForm I σ x y)).inverse
        (fderivWithin 𝕜 (F i ∘ (extChartAt I x).symm) (range I) y))
      (fun i => ((contDiffWithinAt_comp_symm (F i) x).fderivWithin_right
        I.uniqueDiffOn (m := ∞) (by simp) hz).differentiableWithinAt (by simp))
      (fun i => (contDiffWithinAt_comp_symm (F i) x).isSymmSndFDerivWithinAt
        (by simpa using ENat.LEInfty.out) I.uniqueDiffOn (I.range_subset_closure_interior hz) hz)
      (fun i => (hσ.contDiffWithinAt_hamiltonian (F i) x).differentiableWithinAt (by simp))
      (fun i => by
        filter_upwards [extChartAt_target_mem_nhdsWithin x] with y hy
        exact (hσ.isInvertible_flat hy).self_apply_inverse _)
    rw [Fin.sum_univ_three] at key
    simp only [ContMDiffMap.coe_add, Pi.add_apply, LinearMap.mk₂_apply, hB', hB'']
    exact key
  · ext x
    simp [hB', hmul]
    ring

end Manifold

/-- **The bracket of a real symplectic form** is its Poisson bracket. -/
theorem SymplecticForm.isPoissonBracketAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (σ : SymplecticForm I M)
    {f h : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) {b : ℝ} :
    Manifold.IsPoissonBracketAt I σ.toFun f h x b ↔ σ.poissonBracket f h x = b := by
  have hσ : Manifold.IsSymplecticOver I σ.toFun :=
    ⟨σ.contDiffWithinAt, σ.closed, σ.nondegenerate⟩
  obtain ⟨X, hX⟩ := hσ.exists_apply_eq (mfderiv I 𝓘(ℝ, ℝ) f x).toLinearMap
  obtain ⟨Y, hY⟩ := hσ.exists_apply_eq (mfderiv I 𝓘(ℝ, ℝ) h x).toLinearMap
  have hb := (Manifold.isPoissonBracketAt_iff_exists_hamiltonian hσ hf hh).2 ⟨X, Y, hX, hY, rfl⟩
  rw [poissonBracket, ComplementaryLemmas.hamiltonianVectorField_eq σ hX,
    ComplementaryLemmas.hamiltonianVectorField_eq σ hY]
  exact ⟨hb.unique, fun h => h ▸ hb⟩
