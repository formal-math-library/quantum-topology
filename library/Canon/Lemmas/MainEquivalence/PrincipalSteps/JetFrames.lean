import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.MainEquivalence.PrincipalSteps.LocalJets
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Frames of torsors near a point

A family of torsors under a smooth group on a curve has a section near a point of the curve if it
has one over the point. So each family has one after a smooth cover of the parameters.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.nonempty_jetFrame`: sections near a point.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_jetFrame`: sections after a smooth cover.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCurve)

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k}

section EvalAt

variable (R) {B : Type u} [CommRing B] [Algebra k B] (ε : B →ₐ[k] k)

/-- The value of a function with parameters at a point. -/
abbrev evalAt : R ⊗[k] B →ₐ[k] R :=
  Algebra.TensorProduct.lift (AlgHom.id k R) ((Algebra.ofId k R).comp ε) fun _ _ ↦ .all _ _

variable {R} in
/-- Values change with the parameters. -/
theorem evalAt_map {R' : Type u} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R') {B' : Type u}
    [CommRing B'] [Algebra k B'] (f : B' →ₐ[k] B) (b : R ⊗[k] B') :
    evalAt R' ε (Algebra.TensorProduct.map φ f b) = φ (evalAt R (ε.comp f) b) := by
  have : (evalAt R' ε).comp (Algebra.TensorProduct.map φ f) = φ.comp (evalAt R (ε.comp f)) := by
    ext <;> simp [Algebra.ofId_apply]
  exact DFunLike.congr_fun this b

/-- If functions that vanish at the point are nilpotent, then so are functions with parameters. -/
theorem isNilpotent_ker_evalAt (h : IsNilpotent (RingHom.ker ε.toRingHom)) :
    IsNilpotent (RingHom.ker (evalAt R ε)) := by
  obtain ⟨n, hn⟩ := h
  have h : RingHom.ker (evalAt R ε) = (RingHom.ker ε.toRingHom).map
      (Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B) := by
    have : evalAt R ε = (Algebra.TensorProduct.rid k k R).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k R) ε) := by
      ext <;> simp [Algebra.ofId_apply, Algebra.smul_def]
    refine .trans ?_ (Algebra.TensorProduct.lTensor_ker (A := R) ε
      fun r ↦ ⟨algebraMap k _ r, ε.commutes r⟩)
    ext x
    simp [this, RingHom.mem_ker]
  refine ⟨n, ?_⟩
  rw [h, ← Ideal.map_pow, hn]
  exact Ideal.map_bot

end EvalAt

variable [Algebra.Smooth k H]

/-- **Sections near a point.** -/
theorem nonempty_jetFrame (T : TwoChartTorsor H C R) {e : ℕ} [IsLocalRing (C.Jets e)]
    (ε : C.Jets e →ₐ[k] k) (y : T.P₁ →ₐ[k] R)
    (hy : ∀ b, y (algebraMap _ T.P₁ b) = evalAt R (ε.comp (Ideal.Quotient.mkₐ k _)) b) :
    Nonempty (T.JetFrame e) := by
  let m : R ⊗[k] C.A₁ →ₐ[k] R ⊗[k] C.Jets e :=
    Algebra.TensorProduct.map (AlgHom.id k R) (Ideal.Quotient.mkₐ k _)
  let _ : Algebra (R ⊗[k] C.A₁) (R ⊗[k] C.Jets e) := m.toRingHom.toAlgebra
  let _ : Algebra (R ⊗[k] C.A₁) R := ((evalAt R ε).comp m).toRingHom.toAlgebra
  have := T.P₁.isTorsor.smooth
  let σ := Algebra.FormallySmooth.liftOfSurjective (R := R ⊗[k] C.A₁) (A := T.P₁)
    ({ y with commutes' := fun b ↦ (hy b).trans (evalAt_map ε (AlgHom.id k R) _ b).symm } :
      T.P₁ →ₐ[R ⊗[k] C.A₁] R)
    ({ evalAt R ε with commutes' := fun b ↦ rfl } : R ⊗[k] C.Jets e →ₐ[R ⊗[k] C.A₁] R)
    (fun r ↦ ⟨r ⊗ₜ 1, by simp⟩)
    (isNilpotent_ker_evalAt R ε (MainEquivalence.isNilpotent_ker_jets ε))
  exact ⟨σ.restrictScalars k, σ.commutes⟩

/-- Families of torsors have sections near a point after a smooth cover. -/
theorem exists_jetFrame [IsAlgClosed k] [IsLocalRing (C.Jets 1)] (T : TwoChartTorsor H C R)
    (e : ℕ) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (φ : R →ₐ[k] R'),
      φ.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap φ.toRingHom) ∧
      ∀ T' : TwoChartTorsor H C R', Hom φ T T' → Nonempty (T'.JetFrame e) := by
  obtain ⟨_, ⟨ε⟩⟩ := MainEquivalence.isLocalRing_jets (C := C) e.succ_ne_zero
  let δ := ε.comp (Ideal.Quotient.mkₐ k _)
  let Q := T.P₁.baseChange (evalAt R δ)
  have := Q.isTorsor.faithfullyFlat
  refine ⟨Q.A, inferInstance, inferInstance, IsScalarTower.toAlgHom k R Q.A,
    RingHom.smooth_algebraMap.2 Q.isTorsor.smooth, PrimeSpectrum.comap_surjective_of_faithfullyFlat,
    fun T' h ↦ ?_⟩
  obtain ⟨y, ⟨-, hy⟩, -⟩ := h.hom₁.existsUnique_algHom (T.P₁.baseChangeHom _).toAlgHom
    (evalAt Q.A δ) fun b ↦ ((T.P₁.baseChangeHom _).map_algebraMap b).trans
      (evalAt_map δ (IsScalarTower.toAlgHom k R Q.A) (AlgHom.id k _) b).symm
  obtain ⟨σ⟩ := T'.nonempty_jetFrame ε y fun b ↦ DFunLike.congr_fun hy b
  let π : C.Jets (e + 1) →ₐ[k] C.Jets e := Ideal.Quotient.factorₐ k
    (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e.le_succ))
  refine ⟨(Algebra.TensorProduct.map (AlgHom.id k _) π).comp σ.eval, fun b ↦ ?_⟩
  rw [AlgHom.comp_apply, σ.eval_algebraMap, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  rfl

end ClassicalLanglands.BunG.TwoChartTorsor

end
