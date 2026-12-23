/-
Matrices of tangent vectors, and the adjoint action of a semisimple point.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.PointMatrix

/-!
# Calculations with matrices of tangent vectors

If the entries of a matrix generate the functions on an affine group, then a tangent vector at the
unit is known from its matrix.  The adjoint action of a point is the conjugation with the matrix of
the point, so it is semisimple if this matrix is.

## Main results

* `StatementNotions.CommutingPairs.derivationMatrix_injective`, `derivationMatrix_adjoint`.
* `StatementNotions.CommutingPairs.isSemisimple_adjoint`.
-/

noncomputable section

open AffineGroup HopfAlgebra Polynomial TensorProduct

namespace StatementNotions.CommutingPairs

/-- The inverse of a semisimple map is semisimple. -/
theorem isSemisimple_of_mul_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f g : Module.End K V} (hf : f.IsSemisimple) (hfg : f * g = 1) :
    g.IsSemisimple := by
  have hgf : g * f = 1 := mul_eq_one_comm.1 hfg
  have key : ∀ {f g : Module.End K V}, f * g = 1 → g * f = 1 → ∀ {p}, p ∈ g.invtSubmodule →
      p ∈ f.invtSubmodule := fun {f g} hfg hgf {p} hp x hx ↦ by
    have hi : Function.Injective g := Function.LeftInverse.injective (LinearMap.congr_fun hfg)
    have h1 : p.map g = p := Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 hp)
      (p.equivMapOfInjective g hi).finrank_eq.symm
    obtain ⟨y, hy, rfl⟩ := h1.ge hx
    rwa [Submodule.mem_comap, show f (g y) = y from LinearMap.congr_fun hfg y]
  refine Module.End.isSemisimple_iff.2 fun p hp ↦ ?_
  obtain ⟨q, hq, h⟩ := Module.End.isSemisimple_iff.1 hf p (key hfg hgf hp)
  exact ⟨q, key hgf hfg hq, h⟩

/-- The restriction of a semisimple map to an invariant subspace is semisimple. -/
theorem isSemisimple_of_injective {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {f : Module.End K V} {g : Module.End K W}
    (hg : g.IsSemisimple) {φ : V →ₗ[K] W} (hφ : Function.Injective φ) (h : φ ∘ₗ f = g ∘ₗ φ) :
    f.IsSemisimple := by
  have hp : LinearMap.range φ ∈ g.invtSubmodule := by
    rintro _ ⟨v, rfl⟩
    exact ⟨f v, LinearMap.congr_fun h v⟩
  exact ((LinearEquiv.ofInjective φ hφ).isSemisimple_iff f (g.restrict hp) (LinearMap.ext fun v ↦
    Subtype.ext (LinearMap.congr_fun h v))).2 (hg.restrict hp)

variable {N : ℕ} {H R : Type*} [CommRing H] [HopfAlgebra ℂ H] [CommRing R] [Algebra ℂ R]
  {c : Fin N → Fin N → H}

/-- The matrix of a tangent vector. -/
def derivationMatrix (c : Fin N → Fin N → H) :
    PointDerivation ℂ H →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun ξ := Matrix.of fun i j ↦ PointDerivation.toForm ℂ H ξ (c i j)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem tangentMatrix_tmul (r : R) (ξ : PointDerivation ℂ H) :
    tangentMatrix c (r ⊗ₜ[ℂ] ξ) = r • (derivationMatrix c ξ).map (algebraMap ℂ R) := by
  ext i j
  simp [tangentMatrix, derivationMatrix, value, Algebra.smul_def, mul_comm]

/-- A tangent vector is known from its matrix. -/
theorem derivationMatrix_injective
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤) :
    Function.Injective (derivationMatrix c) := fun ξ η h ↦ PointDerivation.ext fun a ↦ by
  have ha : a ∈ Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) := hgen ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    exact congrFun (congrFun h i) j
  | algebraMap z => simp [Algebra.algebraMap_eq_smul_one, PointDerivation.toForm_one]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [PointDerivation.toForm_mul, PointDerivation.toForm_mul, hx, hy]

/-- **The adjoint action is the conjugation of matrices.** -/
theorem derivationMatrix_adjoint (hc : FDComod.IsComatrix (k := ℂ) c) (s : Points ℂ H ℂ)
    (ξ : PointDerivation ℂ H) : derivationMatrix c (PointDerivation.adjoint s.hom ξ) =
      pointMatrix c s * derivationMatrix c ξ * pointMatrix c s⁻¹ := by
  have h1 : ∀ (φ ψ : WithConv (H →ₗ[ℂ] ℂ)) (i j : Fin N),
      (φ * ψ).ofConv (c i j) = ∑ l, φ.ofConv (c i l) * ψ.ofConv (c l j) := fun φ ψ i j ↦ by
    rw [LinearMap.convMul_apply, hc.1]
    simp
  ext i j
  have h2 := congrArg (fun φ ↦ φ.ofConv (c i j)) (PointDerivation.toConv_toForm_adjoint s.hom ξ)
  simp only [h1] at h2
  simp only [Matrix.mul_apply]
  exact h2

/-- **The adjoint action of a semisimple point is semisimple.** -/
theorem isSemisimple_adjoint (hc : FDComod.IsComatrix (k := ℂ) c)
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤) {s : Points ℂ H ℂ}
    (hs : IsSemisimpleMatrix (pointMatrix c s)) :
    Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) s.hom) := by
  obtain ⟨p, hp, h⟩ := isSemisimpleMatrix_iff.1 hs
  have h1 : pointMatrix c s * pointMatrix c s⁻¹ = 1 := by
    rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
  -- the multiplications with the matrix and its inverse
  let A := Matrix (Fin N) (Fin N) ℂ
  have hl : Module.End.IsSemisimple (LinearMap.mulLeft ℂ (pointMatrix c s)) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
      ((aeval_algHom_apply (Algebra.lmul ℂ A) (pointMatrix c s) p).trans (by rw [h, map_zero]))
  have hr' : ∀ (q : ℂ[X]) (X : A), aeval (LinearMap.mulRight ℂ (pointMatrix c s)) q X =
      X * aeval (pointMatrix c s) q := fun q X ↦ by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add, map_add, LinearMap.add_apply, hq, hr, mul_add]
    | monomial n z =>
      rw [aeval_monomial, aeval_monomial, LinearMap.pow_mulRight, ← Algebra.smul_def,
        ← Algebra.smul_def, LinearMap.smul_apply, LinearMap.mulRight_apply, mul_smul_comm]
  have hr : Module.End.IsSemisimple (LinearMap.mulRight ℂ (pointMatrix c s)) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
      (LinearMap.ext fun X ↦ (hr' p X).trans (by rw [h, mul_zero, LinearMap.zero_apply]))
  have hr1 : Module.End.IsSemisimple (LinearMap.mulRight ℂ (pointMatrix c s⁻¹)) :=
    isSemisimple_of_mul_eq_one hr (LinearMap.ext fun X ↦ by
      change X * pointMatrix c s⁻¹ * pointMatrix c s = X
      rw [mul_assoc, mul_eq_one_comm.1 h1, mul_one])
  refine isSemisimple_of_injective (hl.mul_of_commute (LinearMap.commute_mulLeft_right _ _) hr1)
    (derivationMatrix_injective hgen) (LinearMap.ext fun ξ ↦ ?_)
  exact (derivationMatrix_adjoint hc s ξ).trans (mul_assoc _ _ _)

end StatementNotions.CommutingPairs

end
