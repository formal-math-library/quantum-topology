/-
Equivariant matrices of functions on a torus extend to the group.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.StatementNotions.CartanTorus
import Canon.Lemmas.StatementNotions.CommutingPairs.PointMatrix
import Canon.Lemmas.StatementNotions.GenusOne.FibreFunctions
import Canon.Lemmas.StatementNotions.GenusOne.RegularNormaliser

/-!
# Extension of equivariant matrices

Let a matrix of functions on a maximal torus of a connected group be equivariant for the normaliser
of the torus, with values in the endomorphisms of a representation. Up to a power of a class
function that vanishes at the points that are not regular, it is the restriction of an equivariant
matrix of functions on the group: it is constant on the fibres of the conjugation map.

## Main results

* `StatementNotions.GenusOne.exists_equivariant_extension`
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs TensorProduct
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] {R : RootDatum ι Λ Y}
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} {N : ℕ} {c : Fin N → Fin N → H}

/-- **Equivariant matrices of functions on the torus extend to the group**, up to a power of the
discriminant. -/
theorem exists_equivariant_extension (F : RootDecomposition φ₀ R)
    (hc : FDComod.IsComatrix (k := ℂ) c) {D : H}
    (hD : ∀ x y : Points ℂ H ℂ, (y * x * y⁻¹).hom D = x.hom D)
    (hDr : ∀ τ, (torusPoints φ₀ τ).hom D ≠ 0 → ∀ i, characterValue (R.root i) τ ≠ 1)
    (hDs : ∀ x : Points ℂ H ℂ, x.hom D ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    {β : Matrix (Fin N) (Fin N) H}
    (hβ : ∀ n ∈ torusNormaliser φ₀, ∀ x : Points ℂ H ℂ, β.map (n * x * n⁻¹).hom =
      pointMatrix c n * β.map x.hom * pointMatrix c n⁻¹) :
    ∃ (k : ℕ) (B : Matrix (Fin N) (Fin N) H), (∀ x y : Points ℂ H ℂ,
        B.map (y * x * y⁻¹).hom = pointMatrix c y * B.map x.hom * pointMatrix c y⁻¹) ∧
      ∀ (g : Points ℂ H ℂ) τ, B.map (g * torusPoints φ₀ τ * g⁻¹).hom =
        (torusPoints φ₀ τ).hom D ^ k •
          (pointMatrix c g * β.map (torusPoints φ₀ τ).hom * pointMatrix c g⁻¹) := by
  by_cases hD0 : D = 0
  · refine ⟨1, 0, fun x y => ?_, fun g τ => ?_⟩ <;> ext <;> simp [hD0]
  have : IsDomain H := isDomain_of_connectedSpace ℂ H
  have := HopfAlgebra.smooth_of_finiteType_of_charZero ℂ H
  obtain ⟨_, _⟩ := finiteType_connectedSpace_addMonoidAlgebra ℂ Λ
  have : IsDomain (AddMonoidAlgebra ℂ Λ) := isDomain_of_connectedSpace ℂ _
  have := LanglandsSatake.isDomain_tensorProduct (k := ℂ) H (AddMonoidAlgebra ℂ Λ)
  have : Algebra.FiniteType ℂ (H ⊗[ℂ] AddMonoidAlgebra ℂ Λ) := .trans (S := H) ‹_› inferInstance
  let γ : Points ℂ H (H ⊗[ℂ] AddMonoidAlgebra ℂ Λ) := .of Algebra.TensorProduct.includeLeft
  let t : Points ℂ H (H ⊗[ℂ] AddMonoidAlgebra ℂ Λ) :=
    torusPoints φ₀ (.of Algebra.TensorProduct.includeRight)
  let M := pointMatrix c γ * β.map t.hom * pointMatrix c γ⁻¹
  let p (y : H ⊗[ℂ] AddMonoidAlgebra ℂ Λ →ₐ[ℂ] ℂ) : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ :=
    .of (y.comp Algebra.TensorProduct.includeRight)
  have h1 (y : H ⊗[ℂ] AddMonoidAlgebra ℂ Λ →ₐ[ℂ] ℂ) : Points.map y (γ * t * γ⁻¹) =
      Points.map y γ * torusPoints φ₀ (p y) * (Points.map y γ)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
    rfl
  have h2 (y : H ⊗[ℂ] AddMonoidAlgebra ℂ Λ →ₐ[ℂ] ℂ) : M.map y =
      pointMatrix c (Points.map y γ) * β.map (torusPoints φ₀ (p y)).hom *
        pointMatrix c (Points.map y γ)⁻¹ := by
    rw [← map_inv, pointMatrix_map, pointMatrix_map]
    simp only [M, Matrix.map_mul]
    rfl
  let y₀ (g : Points ℂ H ℂ) (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) :
      H ⊗[ℂ] AddMonoidAlgebra ℂ Λ →ₐ[ℂ] ℂ := Algebra.TensorProduct.productMap g.hom τ.hom
  have hy₀ (g : Points ℂ H ℂ) (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) :
      Points.map (y₀ g τ) γ = g ∧ p (y₀ g τ) = τ :=
    ⟨Points.ext fun a => by simp [γ, y₀], Points.ext fun a => by simp [p, y₀]⟩
  have key (i j) : ∃ (k : ℕ) (b : H), (γ * t * γ⁻¹).hom b = (γ * t * γ⁻¹).hom D ^ k * M i j := by
    refine exists_map_eq_pow_mul (γ * t * γ⁻¹).hom hD0 (fun x hx => ?_) fun y y' hy hyD => ?_
    · obtain ⟨g, τ, h⟩ := hDs (.of x) hx
      refine ⟨y₀ g τ, ?_⟩
      have h3 := h1 (y₀ g τ)
      rw [(hy₀ g τ).1, (hy₀ g τ).2, ← h] at h3
      exact congrArg Points.hom h3
    · have h3 : Points.map y (γ * t * γ⁻¹) = Points.map y' (γ * t * γ⁻¹) := Points.ext fun a =>
        DFunLike.congr_fun hy a
      have h4 : (Points.map y (γ * t * γ⁻¹)).hom D ≠ 0 := hyD
      rw [h3, h1, hD] at h4
      rw [h1, h1] at h3
      have hn : (Points.map y' γ)⁻¹ * Points.map y γ * torusPoints φ₀ (p y) *
          ((Points.map y' γ)⁻¹ * Points.map y γ)⁻¹ = torusPoints φ₀ (p y') := by
        rw [mul_inv_rev, inv_inv]
        calc _ = (Points.map y' γ)⁻¹ * (Points.map y γ * torusPoints φ₀ (p y) *
              (Points.map y γ)⁻¹) * Points.map y' γ := by group
          _ = _ := by rw [h3]; group
      have h5 := hβ _ (mem_torusNormaliser F (hDr _ h4) hn) (torusPoints φ₀ (p y))
      rw [hn] at h5
      have h6 : M.map y = M.map y' := by
        have h7 : pointMatrix c (Points.map y' γ) * pointMatrix c (Points.map y' γ)⁻¹ = 1 := by
          rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
        rw [h2, h2, h5, pointMatrix_mul hc, mul_inv_rev, inv_inv, pointMatrix_mul hc]
        simp only [← Matrix.mul_assoc]
        rw [h7, Matrix.one_mul, Matrix.mul_assoc _ _ (pointMatrix c (Points.map y' γ)⁻¹), h7,
          Matrix.mul_one]
      exact congrFun (congrFun h6 i) j
  choose k b hb using key
  let K := Finset.univ.sup fun q : Fin N × Fin N => k q.1 q.2
  have hK (i j) : k i j ≤ K := Finset.le_sup (f := fun q : Fin N × Fin N => k q.1 q.2)
    (Finset.mem_univ (i, j))
  let B : Matrix (Fin N) (Fin N) H := .of fun i j => D ^ (K - k i j) * b i j
  have hB (g : Points ℂ H ℂ) (τ) : B.map (g * torusPoints φ₀ τ * g⁻¹).hom =
      (torusPoints φ₀ τ).hom D ^ K •
        (pointMatrix c g * β.map (torusPoints φ₀ τ).hom * pointMatrix c g⁻¹) := ?_
  · refine ⟨K, B, fun x y => ?_, hB⟩
    ext i j
    let u : Points ℂ H H := .of (AlgHom.id ℂ H)
    let v : Points ℂ H H := Points.map (Algebra.ofId ℂ H) y
    have h3 (z : Points ℂ H ℂ) : Points.map z.hom (v * u * v⁻¹) = y * z * y⁻¹ := by
      have hu : Points.map z.hom u = z := Points.ext fun a => rfl
      have hv : Points.map z.hom v = y := Points.ext fun a => z.hom.commutes _
      rw [map_mul, map_mul, map_inv, hu, hv]
    let E : Matrix (Fin N) (Fin N) H := B.map (v * u * v⁻¹).hom -
      (pointMatrix c y).map (algebraMap ℂ H) * B * (pointMatrix c y⁻¹).map (algebraMap ℂ H)
    have h4 (z : Points ℂ H ℂ) : E.map z.hom = B.map (y * z * y⁻¹).hom -
        pointMatrix c y * B.map z.hom * pointMatrix c y⁻¹ := by
      have h5 (A : Matrix (Fin N) (Fin N) ℂ) : z.hom.mapMatrix (A.map (algebraMap ℂ H)) = A := by
        ext
        exact z.hom.commutes _
      rw [← h3]
      change z.hom.mapMatrix E = _
      rw [map_sub, map_mul, map_mul, h5, h5]
      rfl
    have h5 : D * E i j = 0 := eq_zero_of_forall_point (k := ℂ) fun z => by
      rw [map_mul]
      by_cases hz : z D = 0
      · rw [hz, zero_mul]
      obtain ⟨g, τ, h⟩ := hDs (.of z) hz
      have h6 := congrFun (congrFun (h4 (.of z)) i) j
      rw [h, show y * (g * torusPoints φ₀ τ * g⁻¹) * y⁻¹ =
        y * g * torusPoints φ₀ τ * (y * g)⁻¹ by group, hB, hB, pointMatrix_mul hc, mul_inv_rev,
        pointMatrix_mul hc, Matrix.mul_smul, Matrix.smul_mul] at h6
      simp only [Matrix.mul_assoc, sub_self, Matrix.zero_apply] at h6
      rw [← h] at h6
      exact mul_eq_zero_of_right _ h6
    have h6 := congrFun (congrFun (h4 x) i) j
    rw [Matrix.map_apply, (mul_eq_zero.1 h5).resolve_left hD0, map_zero] at h6
    exact sub_eq_zero.1 h6.symm
  ext i j
  have h3 : (Points.map (y₀ g τ) (γ * t * γ⁻¹)).hom (b i j) =
      (Points.map (y₀ g τ) (γ * t * γ⁻¹)).hom D ^ k i j * M.map (y₀ g τ) i j := by
    refine (congrArg (y₀ g τ) (hb i j)).trans ?_
    rw [map_mul, map_pow]
    rfl
  rw [h1, h2, (hy₀ g τ).1, (hy₀ g τ).2, hD] at h3
  change (g * torusPoints φ₀ τ * g⁻¹).hom (D ^ (K - k i j) * b i j) = _
  rw [map_mul, map_pow, hD, h3, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (hK i j)]
  rfl

end StatementNotions.GenusOne

end
