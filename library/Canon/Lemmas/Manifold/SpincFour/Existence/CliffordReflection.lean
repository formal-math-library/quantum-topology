/-
Clifford multiplication, reflections and adjoints in dimension four.
-/
import Canon.Lemmas.LinearAlgebra.CliffordFrameFour
import Canon.Lemmas.Manifold.SpincFour.Existence.LocalData
import Canon.Lemmas.Manifold.SpincFour.Existence.PositiveFrame

/-!
# Reflections and adjoints of Clifford multiplication

For a Clifford multiplication `γ : T → Hom(S⁺, S⁻)` at a point the adjoints `γ(v)ᴴ` are one from
`S⁻` to `S⁺` which is positive for the opposite orientation, and composition with the reflection
in a unit vector `u` is `v ↦ -γ(u) γ(v)ᴴ γ(u)`.  So the mirror image of a spin-c structure
exchanges its two spinor bundles.

## Main results

* `Manifold.SpincStructureFour.Existence.clifford_reflection`: the reflection.
* `Manifold.SpincStructureFour.Existence.adjoint_intertwines`: the adjoints intertwine as well.
* `Manifold.SpincStructureFour.Existence.volume_adjoint`: the volume element of the adjoints.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour.Existence

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡
    4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M => TangentSpace (𝓡 4)
      x)} {x : M}
  {γ : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  (hγ : ∀ v, (γ v)ᴴ * γ v = (g.inner x v v : ℂ) • 1)
include hγ

/-- The polarised relation. -/
theorem clifford_add_adjoint (u v : TangentSpace (𝓡 4) x) :
    (γ u)ᴴ * γ v + (γ v)ᴴ * γ u = ((2 * g.inner x u v : ℝ) : ℂ) • 1 := by
  have h := hγ (u + v)
  simp only [map_add, _root_.add_apply, conjTranspose_add, add_mul, mul_add, hγ,
    g.symm x v u] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  push_cast
  module

/-- The relation on the other side. -/
theorem clifford_mul_conjTranspose (v : TangentSpace (𝓡 4) x) :
    γ v * (γ v)ᴴ = (g.inner x v v : ℂ) • 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hq : (g.inner x v v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (g.pos x v hv).ne'
    have h : ((g.inner x v v : ℂ)⁻¹ • (γ v)ᴴ) * γ v = 1 := by
      rw [Matrix.smul_mul, hγ, inv_smul_smul₀ hq]
    have h' := congrArg ((g.inner x v v : ℂ) • ·) (mul_eq_one_comm.1 h)
    simpa [Matrix.mul_smul, smul_inv_smul₀ hq] using h'

/-- **The reflection in a unit vector.** -/
theorem clifford_reflection {u : TangentSpace (𝓡 4) x} (hu : g.inner x u u = 1)
    (v : TangentSpace (𝓡 4) x) :
    γ (v - (2 * g.inner x u v) • u) = -(γ u * (γ v)ᴴ * γ u) := by
  have h := congrArg (γ u * ·) (clifford_add_adjoint hγ u v)
  rw [mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, clifford_mul_conjTranspose hγ, hu,
    Complex.ofReal_one, one_smul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
  rw [map_sub, map_smul, sub_eq_iff_eq_add, show (2 * g.inner x u v : ℝ) • γ u =
    ((2 * g.inner x u v : ℝ) : ℂ) • γ u from (Complex.coe_smul _ _).symm, ← h]
  abel

omit hγ in
/-- **The adjoints of intertwined multiplications are intertwined.** -/
theorem adjoint_intertwines {A B X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 2) ℂ) (hB : B ∈ unitaryGroup (Fin 2) ℂ) (h : X * A = B * Y) :
    Xᴴ * B = A * Yᴴ := by
  have h' := congrArg (fun Z => (Bᴴ * (Z * Aᴴ))ᴴ) h
  have hA' : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hA
  have hB' : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.1 hB
  simp only [Matrix.mul_assoc, hA', Matrix.mul_one, conjTranspose_mul,
    conjTranspose_conjTranspose] at h'
  rw [h']
  simp only [hB', Matrix.mul_one]

/-- **The adjoints are positive for the opposite orientation.** -/
theorem volume_adjoint {o : Orientation (𝓡 4) M}
    (hor : ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
      (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) → IsPositiveBasis o b →
        (γ (b 0))ᴴ * γ (b 1) * (γ (b 2))ᴴ * γ (b 3) = -1)
    {c : Fin 4 → TangentSpace (𝓡 4) x} {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) (hp : IsPositiveBasis o b)
    (h0 : c 0 = -b 0) (hk : ∀ k, k ≠ 0 → c k = b k) :
    γ (c 0) * (γ (c 1))ᴴ * γ (c 2) * (γ (c 3))ᴴ = -1 := by
  have hvol := hor b hb hp
  rw [h0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), map_neg]
  set P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k => γ (b k) with hPdef
  have hP : IsCliffordFrameFour P := ⟨fun k l => by
    rw [hPdef]
    simp only [clifford_add_adjoint hγ, hb]
    by_cases h : k = l <;> simp [h, two_smul, one_add_one_eq_two], hvol⟩
  have hswap : ∀ k l, k ≠ l → (P k)ᴴ * P l = -((P l)ᴴ * P k) := fun k l h =>
    eq_neg_of_add_eq_zero_left ((hP.rel k l).trans (if_neg h))
  have hswap' : ∀ k l, k ≠ l → P k * (P l)ᴴ = -(P l * (P k)ᴴ) := fun k l h => by
    have e := congrArg (fun Z => P l * Z * (P l)ᴴ) (hswap l k (Ne.symm h))
    simp only [← Matrix.mul_assoc, hP.mul_conjTranspose, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul] at e
    rw [e, Matrix.mul_assoc _ (P l), hP.mul_conjTranspose, Matrix.mul_one]
  have h' := congrArg (fun Z => P 0 * Zᴴ * (P 0)ᴴ) hvol
  simp only [conjTranspose_mul, conjTranspose_neg, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one] at h'
  have hprod : P 0 * ((P 3)ᴴ * P 2 * (P 1)ᴴ) = -1 := by
    have h00 : γ (b 0) * (γ (b 0))ᴴ = 1 := hP.mul_conjTranspose 0
    simp only [hPdef, Matrix.mul_assoc, h00, Matrix.mul_one] at h' ⊢
    exact h'
  have hperm : (P 3)ᴴ * P 2 * (P 1)ᴴ = -((P 1)ᴴ * P 2 * (P 3)ᴴ) := by
    rw [hswap 3 2 (by decide), Matrix.neg_mul, Matrix.mul_assoc, hswap' 3 1 (by decide),
      Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hswap 2 1 (by decide), Matrix.neg_mul]
  rw [hperm, Matrix.mul_neg, neg_inj] at hprod
  change -P 0 * (P 1)ᴴ * P 2 * (P 3)ᴴ = -1
  simp only [Matrix.neg_mul, neg_inj, Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using hprod

end Manifold.SpincStructureFour.Existence
