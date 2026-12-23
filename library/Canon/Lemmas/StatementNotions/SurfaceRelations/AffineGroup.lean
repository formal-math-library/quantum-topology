/-
The Lie algebra of an affine group as matrices over a field extension.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.StatementNotions.SurfaceRelations.Extension
import Mathlib.Algebra.DualNumber

/-!
# Matrices of an affine group

Let the entries of a matrix of coefficients generate the coordinate ring of an affine group over a
field `k`.  The values of the linear forms on it carry the Lie algebra and the kernel of the
characters to Lie algebras of matrices.  A point over a field `K` and a derivation of `K` give a
point over the dual numbers, and so the logarithmic derivative of the matrix of the point lies in
the Lie algebra over `K`; conjugation by the matrix preserves the kernel of the characters.

## Main definitions

* `StatementNotions.SurfaceRelations.formMatrix`: the matrix of a linear form.
* `StatementNotions.SurfaceRelations.tangentPoint`: the point given by a point and a derivation at it.
* `StatementNotions.SurfaceRelations.tangentMatrix`: the second part of its matrix.
* `StatementNotions.SurfaceRelations.kernelMatrices`: the kernel of the characters over `K`.

## Main results

* `StatementNotions.SurfaceRelations.logDerivative_mem`: the logarithmic derivatives of a point.
* `StatementNotions.SurfaceRelations.exists_isTangentPair`: the Lie algebras over `K`.
-/

noncomputable section

open AffineGroup TensorProduct Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

variable {N : ℕ} {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The matrix of the values of a linear form on a matrix of coefficients. -/
def formMatrix {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c) :
    WithConv (H →ₗ[k] k) →ₗ⁅k⁆ Matrix (Fin N) (Fin N) k where
  toFun δ := Matrix.of fun i j => δ (c i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {δ δ'} := by
    ext i j
    change LinearMap.mul' k k (TensorProduct.map δ.ofConv δ'.ofConv (Coalgebra.comul (c i j))) -
      LinearMap.mul' k k (TensorProduct.map δ'.ofConv δ.ofConv (Coalgebra.comul (c i j))) = _
    rw [hc.1]
    simp [Ring.lie_def, Matrix.mul_apply]

theorem lie_mem_characterKernel {δ δ' : WithConv (H →ₗ[k] k)} (h : δ ∈ lieAlgebra k H)
    (h' : δ' ∈ characterKernel k H) : ⁅δ, δ'⁆ ∈ characterKernel k H :=
  ⟨(lieAlgebra k H).lie_mem h h'.1, fun χ hχ => by
    change LinearMap.mul' k k (TensorProduct.map δ.ofConv δ'.ofConv (Coalgebra.comul χ)) -
      LinearMap.mul' k k (TensorProduct.map δ'.ofConv δ.ofConv (Coalgebra.comul χ)) = 0
    rw [hχ.comul_eq_tmul_self, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm, sub_self]⟩

/-- A point derivation is zero if it kills matrix coefficients which generate the algebra. -/
theorem eq_zero_of_formMatrix {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin N × Fin N => c p.1 p.2) = ⊤)
    {δ : WithConv (H →ₗ[k] k)} (hδ : δ ∈ lieAlgebra k H) (h : formMatrix hc δ = 0) : δ = 0 := by
  let f : H →ₗ[k] k := δ.ofConv
  have hf (a b : H) : f (a * b) = Coalgebra.counit a * f b + f a * Coalgebra.counit b := hδ a b
  have h₁ : f 1 = 0 := by simpa using hf 1 1
  refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
  have ha : a ∈ Algebra.adjoin k (Set.range fun p : Fin N × Fin N => c p.1 p.2) := hgen ▸ trivial
  change f a = 0
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨p, rfl⟩ := ha
    exact congrFun (congrFun h p.1) p.2
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, h₁, smul_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | mul a b _ _ ha hb => rw [hf, ha, hb, mul_zero, zero_mul, add_zero]

variable {K : Type*} [Field K] [Algebra k K]

/-- The point over the dual numbers given by a point and a derivation at it. -/
def tangentPoint (x : Points k H K) (d : H →ₗ[k] K)
    (hd : ∀ a b, d (a * b) = x.hom a * d b + d a * x.hom b) : Points k H (DualNumber K) :=
  Points.of (AlgHom.ofLinearMap ((TrivSqZeroExt.inlAlgHom k K K).toLinearMap ∘ₗ x.hom.toLinearMap +
    (TrivSqZeroExt.inrHom K K).restrictScalars k ∘ₗ d) (by
      have h := hd 1 1
      ext <;> simp at h ⊢
      exact h) fun a b => by
      ext <;> simp [hd, mul_comm])

theorem snd_tangentPoint (x : Points k H K) (d : H →ₗ[k] K)
    (hd : ∀ a b, d (a * b) = x.hom a * d b + d a * x.hom b) (a : H) :
    ((tangentPoint x d hd).hom a).snd = d a := zero_add _

variable {p : Points k H (DualNumber K)}

/-- The forms given by a point over the dual numbers that lies over the unit. -/
theorem snd_mem_lieAlgebra (hp : Points.map (TrivSqZeroExt.fstHom k K K) p = 1) (φ : K →ₗ[k] k) :
    WithConv.toConv (φ ∘ₗ (TrivSqZeroExt.sndHom K K).restrictScalars k ∘ₗ p.hom.toLinearMap) ∈
      lieAlgebra k H := by
  have hp' (h : H) : (p.hom h).fst = algebraMap k K (Coalgebra.counit h) :=
    congrArg (fun x : Points k H K => x.hom h) hp
  intro a b
  change φ (p.hom (a * b)).snd =
    Coalgebra.counit a * φ (p.hom b).snd + φ (p.hom a).snd * Coalgebra.counit b
  rw [map_mul, TrivSqZeroExt.snd_mul, hp', hp', map_add]
  simp [← Algebra.smul_def, mul_comm]

theorem hom_mul_apply {R : Type*} [CommRing R] [Algebra k R] {χ : H} (hχ : IsGroupLikeElem k χ)
    (x y : Points k H R) : (x * y).hom χ = x.hom χ * y.hom χ := by
  simp [Points.mul_hom, hχ.comul_eq_tmul_self]

theorem map_mul_hom {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c) {R : Type*}
    [CommRing R] [Algebra k R] (x y : Points k H R) :
    (Matrix.of c).map (x * y).hom = (Matrix.of c).map x.hom * (Matrix.of c).map y.hom :=
  HopfAlgebra.map_comatrix_convMul hc x y

/-- A point as a constant point over the dual numbers. -/
def constPoint : Points k H K →* Points k H (DualNumber K) :=
  Points.map (TrivSqZeroExt.inlAlgHom k K K)

theorem constPoint_hom (x : Points k H K) (a : H) :
    (constPoint x).hom a = TrivSqZeroExt.inl (x.hom a) := rfl

/-- The second part of the matrix of a point over the dual numbers. -/
def tangentMatrix (c : Fin N → Fin N → H) (p : Points k H (DualNumber K)) :
    Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j => (p.hom (c i j)).snd

theorem map_fst_constPoint (x : Points k H K) :
    Points.map (TrivSqZeroExt.fstHom k K K) (constPoint x) = x := rfl

theorem map_fst_tangentPoint (x : Points k H K) (d : H →ₗ[k] K)
    (hd : ∀ a b, d (a * b) = x.hom a * d b + d a * x.hom b) :
    Points.map (TrivSqZeroExt.fstHom k K K) (tangentPoint x d hd) = x := by
  ext h
  simp [tangentPoint]

theorem tangentMatrix_constPoint_mul {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c)
    (x : Points k H K) (p : Points k H (DualNumber K)) :
    tangentMatrix c (constPoint x * p) = (Matrix.of c).map x.hom * tangentMatrix c p := by
  ext i j
  have h := congrFun (congrFun (map_mul_hom hc (constPoint x) p) i) j
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply] at h
  simp [tangentMatrix, Matrix.mul_apply, h, constPoint_hom, TrivSqZeroExt.snd_sum]

theorem tangentMatrix_mul_constPoint {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c)
    (x : Points k H K) (p : Points k H (DualNumber K)) :
    tangentMatrix c (p * constPoint x) = tangentMatrix c p * (Matrix.of c).map x.hom := by
  ext i j
  have h := congrFun (congrFun (map_mul_hom hc p (constPoint x)) i) j
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply] at h
  simp [tangentMatrix, Matrix.mul_apply, h, constPoint_hom, TrivSqZeroExt.snd_sum]

theorem inv_val_eq {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c)
    {x : Points k H K} {X : GL (Fin N) K} (hX : X.val = (Matrix.of c).map x.hom) :
    (X⁻¹).val = (Matrix.of c).map (x⁻¹).hom := by
  refine Units.inv_eq_of_mul_eq_one_left ?_
  rw [hX, ← map_mul_hom hc, inv_mul_cancel]
  exact HopfAlgebra.map_comatrix_convOne hc

/-- **The logarithmic derivatives of a point** lie in the Lie algebra over the field. -/
theorem logDerivative_mem {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c)
    {x : Points k H K} {X : GL (Fin N) K} (hX : X.val = (Matrix.of c).map x.hom)
    (D : Derivation k K K) : logDerivative X D ∈ extendScalars K
      (LinearMap.range ((formMatrix hc).comp (lieAlgebra k H).incl).toLinearMap) := by
  have hD (a b : H) : (D.toLinearMap ∘ₗ x.hom.toLinearMap) (a * b) =
      x.hom a * (D.toLinearMap ∘ₗ x.hom.toLinearMap) b +
        (D.toLinearMap ∘ₗ x.hom.toLinearMap) a * x.hom b := by simp [mul_comm]
  let t := tangentPoint x _ hD
  have hp : Points.map (TrivSqZeroExt.fstHom k K K) (constPoint x⁻¹ * t) = 1 := by
    rw [map_mul, map_fst_constPoint, map_fst_tangentPoint, inv_mul_cancel]
  have ht : tangentMatrix c t = X.val.map D := by
    ext i j
    exact (snd_tangentPoint x _ hD _).trans (by simp [hX])
  refine mem_extendScalars_iff.2 fun φ => ⟨⟨_, snd_mem_lieAlgebra hp φ⟩, ?_⟩
  have h := tangentMatrix_constPoint_mul hc x⁻¹ t
  rw [ht, ← inv_val_eq hc hX] at h
  exact congrArg (Matrix.map · φ) h

/-- The Lie algebra of the kernel of the characters over a larger field, as matrices. -/
def kernelMatrices {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c) (K : Type*)
    [Field K] [Algebra k K] : LieSubalgebra K (Matrix (Fin N) (Fin N) K) :=
  extendLie K ((formMatrix hc).comp (characterKernel k H).incl).range

/-- **The Lie algebra of an affine group over a field extension** and the kernel of the characters,
as matrices.  The logarithmic derivatives of points lie in the first, and points preserve the
second. -/
theorem exists_isTangentPair {c : Fin N → Fin N → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin N × Fin N => c p.1 p.2) = ⊤)
    (hH : LieAlgebra.IsKilling k (characterKernel k H)) (K : Type*) [Field K] [Algebra k K] :
    LieAlgebra.IsKilling K (kernelMatrices hc K) ∧
      finrank K (kernelMatrices hc K) = finrank k (characterKernel k H) ∧
      ∃ 𝔤 : Submodule K (Matrix (Fin N) (Fin N) K), IsTangentPair k 𝔤 (kernelMatrices hc K) ∧
        finrank K 𝔤 = finrank k (lieAlgebra k H) ∧
        ∀ (x : Points k H K) (X : GL (Fin N) K), X.val = (Matrix.of c).map x.hom →
          (∀ D : Derivation k K K, logDerivative X D ∈ 𝔤) ∧
          ∀ y ∈ kernelMatrices hc K, (X⁻¹).val * y * X.val ∈ kernelMatrices hc K := by
  let Φ : lieAlgebra k H →ₗ⁅k⁆ Matrix (Fin N) (Fin N) k :=
    (formMatrix hc).comp (lieAlgebra k H).incl
  let Ψ : characterKernel k H →ₗ⁅k⁆ Matrix (Fin N) (Fin N) k :=
    (formMatrix hc).comp (characterKernel k H).incl
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun δ hδ =>
    Subtype.ext (eq_zero_of_formMatrix hc hgen δ.2 hδ)
  have hΨ : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun δ hδ =>
    Subtype.ext (eq_zero_of_formMatrix hc hgen δ.2.1 hδ)
  have hL : LieAlgebra.IsKilling k Ψ.range :=
    LieAlgebra.isKilling_of_equiv (LieEquiv.ofInjective Ψ hΨ)
  let S := extendScalars K (LinearMap.range Φ.toLinearMap)
  let L := extendScalars K Ψ.range.toSubmodule
  refine ⟨isKilling_extendLie K _, (finrank_extendScalars K Ψ.range.toSubmodule).trans
    (LieEquiv.ofInjective Ψ hΨ).toLinearEquiv.finrank_eq.symm, S, ⟨?_, ?_, ?_⟩, ?_,
    fun x X hX => ⟨logDerivative_mem hc hX, fun y hy => ?_⟩⟩
  · refine Submodule.span_mono (Set.image_mono ?_)
    rintro _ ⟨δ, rfl⟩
    exact ⟨⟨δ, δ.2.1⟩, rfl⟩
  · have h (δ : lieAlgebra k H) : L ≤ L.comap (LieAlgebra.ad K _ ((Φ δ).map (algebraMap k K))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨δ', rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨⁅Φ δ, Ψ δ'⁆,
        ⟨⟨⁅δ.1, δ'.1⁆, lie_mem_characterKernel δ.2 δ'.2⟩, ?_⟩, ?_⟩
      · exact (formMatrix hc).map_lie δ.1 δ'.1
      · simp [Ring.lie_def, Matrix.map_mul, Matrix.map_sub]
    have h' {z : Matrix (Fin N) (Fin N) K} (hz : z ∈ L) : S ≤ L.comap (LieAlgebra.ad K _ z) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨δ, rfl⟩, rfl⟩
      have h₁ := L.neg_mem (h δ hz)
      rwa [LieAlgebra.ad_apply, lie_skew] at h₁
    intro y hy z hz
    have h₁ := L.neg_mem (h' hz hy)
    rwa [LieAlgebra.ad_apply, lie_skew] at h₁
  · exact fun D y hy => mem_extendScalars_iff.2 fun φ =>
      mem_extendScalars_iff.1 hy (φ ∘ₗ D.toLinearMap)
  · exact (finrank_extendScalars K _).trans (LinearMap.finrank_range_of_inj hΦ)
  · suffices h : L ≤ L.comap (LinearMap.mulLeftRight K ((X⁻¹).val, X.val)) from h hy
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨δ, rfl⟩, rfl⟩
    have hδ (a b : H) : (Algebra.linearMap k K ∘ₗ δ.1.ofConv) (a * b) =
        (1 : Points k H K).hom a * (Algebra.linearMap k K ∘ₗ δ.1.ofConv) b +
          (Algebra.linearMap k K ∘ₗ δ.1.ofConv) a * (1 : Points k H K).hom b := by
      have h₁ : δ.1.ofConv (a * b) = _ := δ.2.1 a b
      simp [h₁]
    let t := tangentPoint 1 _ hδ
    have ht₀ : Points.map (TrivSqZeroExt.fstHom k K K) t = 1 := map_fst_tangentPoint _ _ hδ
    have hp : Points.map (TrivSqZeroExt.fstHom k K K) (constPoint x⁻¹ * t * constPoint x) = 1 := by
      rw [map_mul, map_mul, map_fst_constPoint, map_fst_constPoint, ht₀, mul_one, inv_mul_cancel]
    have ht : tangentMatrix c t = (Ψ δ).map (algebraMap k K) := by
      ext i j
      exact snd_tangentPoint _ _ hδ _
    refine mem_extendScalars_iff.2 fun φ => ⟨⟨_, snd_mem_lieAlgebra hp φ, fun χ hχ => ?_⟩, ?_⟩
    · have h₁ : δ.1.ofConv χ = 0 := δ.2.2 χ hχ
      have h₂ : ((constPoint x⁻¹ * t * constPoint x).hom χ).snd = 0 := by
        have h₃ : (t.hom χ).snd = 0 := (snd_tangentPoint _ _ hδ χ).trans (by simp [h₁])
        rw [hom_mul_apply hχ, hom_mul_apply hχ]
        simp [constPoint_hom, h₃]
      exact (congrArg φ h₂).trans (map_zero φ)
    · have h := tangentMatrix_mul_constPoint hc x (constPoint x⁻¹ * t)
      rw [tangentMatrix_constPoint_mul hc, ht, ← inv_val_eq hc hX, ← hX] at h
      exact congrArg (Matrix.map · φ) h

end StatementNotions.SurfaceRelations
