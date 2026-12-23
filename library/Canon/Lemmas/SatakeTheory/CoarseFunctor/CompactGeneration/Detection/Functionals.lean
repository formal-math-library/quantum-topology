import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.DualFrame
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.Evaluation

/-!
# Functionals dual to frames

When a twist of a bundle has no first cohomology, the frames of it and of the next twist are dual to
functionals on the sections over a large divisor.  Their determinant is a unit.

## Main results

* `SatakeTheory.CoarseFunctor.Detection.exists_functionals`: the functionals.
* `SatakeTheory.CoarseFunctor.Detection.isUnit_functionalDet`: their determinant.
-/

noncomputable section

universe u

open Matrix TensorProduct
open HopfAlgebra (AffineTorsor IsSelfPairing)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace SatakeTheory.CoarseFunctor.Detection

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {R B : Type u} [CommRing R] [Algebra k R]
  [CommRing B] [Algebra k B] {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C B} {a a' b : ℕ}
  {m m' : ℤ}

/-- **Functionals dual to a frame** on the sections over a large divisor. -/
theorem exists_functionals (hc : FDComod.IsComatrix (k := k) c) (hσ : IsSelfPairing c σ)
    (hT : Function.Surjective (T.cech c (m - 1))) {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : T.IsFrame c m v) {w : Fin b → T.P₀.rows c × T.P₁.rows c} (hw : T.IsFrame c m' w)
    (hm : m' ≤ m) (hm' : m - 1 ≤ m') {d : ℕ} (hd : 2 * m < d) :
    ∃ ρ : Fin b → EvalModule T.P₀ c (Ideal.span {C.t ^ d}) →ₗ[R] R,
      ∀ l i, functionalOnRows T _ (ρ l) (w i).1 = if l = i then 1 else 0 := by
  obtain ⟨r, hr, hrw⟩ := hw.exists_retraction hσ hc
    (ClassicalLanglands.BunG.TwoChartTorsor.surjective_cech_mono hT hm') hv.mem
    (ClassicalLanglands.BunG.TwoChartTorsor.isGenerating_of_isFrame hc hT hv) hm hd
  have := T.P₀.isScalarTower_rows (c := c)
  let π := (EvalModule.mk T.P₀ c (Ideal.span {C.t ^ d})).restrictScalars R
  have hπ : Function.Surjective π := EvalModule.mk_surjective T.P₀ c _
  let φ := (LinearMap.ker π).liftQ r fun p hp ↦ by
    obtain ⟨q, rfl⟩ := EvalModule.mk_span_singleton_eq_zero.1 (LinearMap.mem_ker.1 hp)
    rw [LinearMap.mem_ker, ← hr q]
    simp
  refine ⟨fun l ↦ LinearMap.proj l ∘ₗ φ ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap,
    fun l i ↦ ?_⟩
  have h : (π.quotKerEquivOfSurjective hπ).symm (π (w i).1) = Submodule.Quotient.mk (w i).1 :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  refine (congrArg (fun x ↦ φ x l) h).trans ((congrFun (hrw i) l).trans ?_)
  rw [Pi.single_apply]

variable [Algebra R B] [IsScalarTower k R B]
  {h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R B) T T'} {I : Ideal C.A₀} {j : ℕ}

/-- **The determinant of functionals dual to a frame** is a unit. -/
theorem isUnit_functionalDet (hc : FDComod.IsComatrix (k := k) c) (hσ : IsSelfPairing c σ)
    {τ : C.A₁ →ₗ[k] k} (hτ : IsDualising (C.s ^ j) τ)
    (hT : Function.Surjective (T.cech c (m + j))) {v : Fin a' → T.P₀.rows c × T.P₁.rows c}
    (hv : T.IsFrame c (m + j) v) (hT' : Function.Surjective (T'.cech c m))
    {w : Fin a → T'.P₀.rows c × T'.P₁.rows c} (hw : T'.IsFrame c m w)
    {ρ : Fin a → EvalModule T'.P₀ c I →ₗ[B] B}
    (hρ : ∀ l i, functionalOnRows T' I (ρ l) (w i).1 = if l = i then 1 else 0)
    {r : Fin a → EvalModule T.P₀ c I →ₗ[R] B}
    (hr : ∀ l e, ρ l (EvalModule.map h.hom₀ e) = r l e) : IsUnit (functionalDet hσ τ v r) := by
  have h₁ := isUnit_det_bordered hc hσ hτ hT' hw (h.isFrame hc hT hv) hρ
  have h₂ : (Matrix.of fun l i ↦ functionalOnRows T' I (ρ l) ((h.mapPair ∘ v) i).1) =
      Matrix.of fun l i ↦ r l (EvalModule.mk T.P₀ c I (v i).1) :=
    Matrix.ext fun l i ↦ hr l (EvalModule.mk T.P₀ c I (v i).1)
  rwa [infinityGram_mapPair, h₂] at h₁

end SatakeTheory.CoarseFunctor.Detection
