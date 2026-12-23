import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.Functionals
import Canon.Lemmas.SatakeTheory.Existence.Spinor.LagrangianMinors
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.BaseChange

/-!
# The coordinates of sections in a level frame

Sections of a twist of the bundle of a comatrix have coordinates in a level frame, the entries of a
matrix over the parameters.  If the level frame has high order, the matrix of a frame of the
sections has an invertible minor near every prime.

## Main definitions

* `SatakeTheory.MainEquivalence.IsLevelMatrix`: the matrix.

## Main results

* `SatakeTheory.MainEquivalence.IsLevelMatrix.exists_det_notMem`: invertible minors.
-/

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (IsSelfPairing)
open SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k H R S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] {C : TwoChartCurve k} {n ℓ N a : ℕ} {c : Fin n → Fin n → H}
  {T : TwoChartTorsor H C R} {φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})}
  {v : Fin a → T.P₀.rows c × T.P₁.rows c} {A : Matrix (Fin a) (Fin N × Fin ℓ) R}

/-- The rows of the matrix are the coordinates of the sections `v` in the level frame `φ`. -/
def IsLevelMatrix (φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N}))
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) (A : Matrix (Fin a) (Fin N × Fin ℓ) R) : Prop :=
  ∀ i, EvalModule.mk T.P₀ c (Ideal.span {C.t ^ N}) (v i).1 =
    ∑ p, A i p • ((1 : R) ⊗ₜ[k] C.t ^ (p.1 : ℕ)) • φ p.2

/-- Sections have coordinates in a level frame. -/
theorem IsLevelFrame.existsUnique_isLevelMatrix (hφ : IsLevelFrame T φ)
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) : ∃! A, IsLevelMatrix φ v A := by
  obtain ⟨b, hb⟩ := hφ
  have h (A) : IsLevelMatrix φ v A ↔ ∀ i, b.equivFun
      (EvalModule.mk T.P₀ c (Ideal.span {C.t ^ N}) (v i).1) = A i :=
    forall_congr' fun i ↦ by
      rw [← LinearEquiv.eq_symm_apply, b.equivFun_symm_apply]
      simp only [hb]
  exact ⟨_, (h _).2 fun i ↦ rfl, fun A hA ↦ funext fun i ↦ ((h A).1 hA i).symm⟩

/-- The coordinates after a map of families. -/
theorem IsLevelMatrix.map (hA : IsLevelMatrix φ v A) {f : R →ₐ[k] S} {T' : TwoChartTorsor H C S}
    (h : TwoChartTorsor.Hom f T T') :
    IsLevelMatrix (fun j ↦ EvalModule.map h.hom₀ (φ j)) (h.mapPair ∘ v) (A.map f) := by
  intro i
  refine (congrArg (EvalModule.map h.hom₀) (hA i)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smulₛₗ, EvalModule.map_smul]
  simp

/-- The coordinates of a change of the sections. -/
theorem IsLevelMatrix.changeFrame (hA : IsLevelMatrix φ v A) (U : Matrix (Fin a) (Fin a) R) :
    IsLevelMatrix φ (fun i ↦ ∑ j, T.baseSMul c (U i j) (v j)) (U * A) := by
  intro i
  have h (r : R) (x : T.P₀.rows c × T.P₁.rows c) :
      EvalModule.mk T.P₀ c (Ideal.span {C.t ^ N}) (T.baseSMul c r x).1 =
        r • EvalModule.mk T.P₀ c (Ideal.span {C.t ^ N}) x.1 :=
    map_smul _ _ _
  rw [Prod.fst_sum, map_sum]
  simp only [h, hA _, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- **The matrix of a frame of sections has an invertible minor near every prime**, if the level
frame has high order and there is no first cohomology one twist below. -/
theorem IsLevelMatrix.exists_det_notMem {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) {m : ℤ} (hT : Function.Surjective (T.cech c (m - 1)))
    (hv : T.IsFrame c m v) (hN : 2 * m < N) (hA : IsLevelMatrix φ v A) (q : PrimeSpectrum R) :
    ∃ I : Fin a → Fin N × Fin ℓ, (A.submatrix id I).det ∉ q.asIdeal := by
  obtain ⟨ρ, hρ⟩ := Detection.exists_functionals hc hσ hT hv hv le_rfl (by lia) hN
  let B : Matrix (Fin N × Fin ℓ) (Fin a) R :=
    .of fun p l ↦ ρ l (((1 : R) ⊗ₜ[k] C.t ^ (p.1 : ℕ)) • φ p.2)
  have hAB : A * B = 1 := Matrix.ext fun i l ↦ by
    have h : ρ l (EvalModule.mk T.P₀ c (Ideal.span {C.t ^ N}) (v i).1) = if l = i then 1 else 0 :=
      hρ l i
    rw [hA i, map_sum] at h
    simpa [Matrix.mul_apply, B, Matrix.one_apply, eq_comm] using h
  let f := algebraMap R q.asIdeal.ResidueField
  have hf : A.map f * B.map f = 1 := by rw [← Matrix.map_mul, hAB]; simp
  obtain ⟨I, hI⟩ := exists_det_ne_zero_of_linearIndependent (g := (A.map f).row) <|
    Matrix.vecMul_injective_iff.1 fun x y hxy ↦ by
      simpa [hf] using congrArg (Matrix.vecMul · (B.map f)) hxy
  refine ⟨I, fun h ↦ hI ?_⟩
  rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det, ← Matrix.det_transpose] at h
  exact h

end SatakeTheory.MainEquivalence
