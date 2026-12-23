/-
Homotopy equivalent complexes of based free modules have the same torsion up to a unit.
-/
import Canon.Lemmas.Torsion.BasisMatrix
import Canon.Lemmas.Torsion.QuasiIso

/-!
# The torsion of homotopy equivalent complexes of based free modules

Let `h : D' → D` and `h' : D → D'` be inverse homotopy equivalences of complexes of free modules
of finite rank over a commutative ring `R`, with bases, and `ψ : R → Λ`, `ι : Λ → K` ring
homomorphisms, `K` a field.  Over `Λ` the matrices of `h` are those of a map which is bijective on
homology, so the torsions of `K ⊗ D` and `K ⊗ D'` differ by the image of a unit of `Λ`.
-/

open CategoryTheory

namespace Torsion

universe u w v

variable {R : Type w} [CommRing R] {Λ : Type v} [CommRing Λ] {K : Type u} [Field K]
  (ψ : R →+* Λ) (ι : Λ →+* K) {D D' : ChainComplex (ModuleCat.{u} R) ℕ} {N N' : ℕ → ℕ}
  (c : ∀ i, Module.Basis (Fin (N i)) R (D.X i))
  (c' : ∀ i, Module.Basis (Fin (N' i)) R (D'.X i))

/-- **Homotopy equivalent complexes of based free modules have, after a change of scalars to a
field, torsions which differ by a unit.** -/
theorem exists_unit_acyclicTorsion_extendScalars_eq_of_homotopy (h : D' ⟶ D) (h' : D ⟶ D')
    (t : ∀ i, D'.X i →ₗ[R] D'.X (i + 1)) (t' : ∀ i, D.X i →ₗ[R] D.X (i + 1))
    (ht₀ : ∀ x, (h'.f 0).hom ((h.f 0).hom x) = x + (D'.d 1 0).hom (t 0 x))
    (ht : ∀ i x, (h'.f (i + 1)).hom ((h.f (i + 1)).hom x) =
      x + (D'.d (i + 2) (i + 1)).hom (t (i + 1) x) + t i ((D'.d (i + 1) i).hom x))
    (ht₀' : ∀ x, (h.f 0).hom ((h'.f 0).hom x) = x + (D.d 1 0).hom (t' 0 x))
    (ht' : ∀ i x, (h.f (i + 1)).hom ((h'.f (i + 1)).hom x) =
      x + (D.d (i + 2) (i + 1)).hom (t' (i + 1) x) + t' i ((D.d (i + 1) i).hom x))
    (m : ℕ) (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0) :
    ∃ u : Λˣ,
      acyclicTorsion (ExtendScalars.complex (ι.comp ψ) D)
          (fun i => ExtendScalars.basis (ι.comp ψ) (c i)) =
        ι u * acyclicTorsion (ExtendScalars.complex (ι.comp ψ) D')
          (fun i => ExtendScalars.basis (ι.comp ψ) (c' i)) := by
  classical
  set M := fun i => (basisMatrix D c i).map ψ
  set M' := fun i => (basisMatrix D' c' i).map ψ
  set F := fun i => (LinearMap.toMatrix (c' i) (c i) (h.f i).hom).map ψ with hF
  set G := fun i => (LinearMap.toMatrix (c i) (c' i) (h'.f i).hom).map ψ with hG
  set T := fun i => (LinearMap.toMatrix (c' i) (c' (i + 1)) (t i)).map ψ
  set T' := fun i => (LinearMap.toMatrix (c i) (c (i + 1)) (t' i)).map ψ
  have hM : ∀ i, M i * M (i + 1) = 0 := fun i => by
    simp only [M, ← Matrix.map_mul, basisMatrix_mul, Matrix.map_zero _ (map_zero ψ)]
  have hM' : ∀ i, M' i * M' (i + 1) = 0 := fun i => by
    simp only [M', ← Matrix.map_mul, basisMatrix_mul, Matrix.map_zero _ (map_zero ψ)]
  have hMF : ∀ i, M i * F (i + 1) = F i * M' i := fun i => by
    simp only [M, M', F, basisMatrix, ← Matrix.map_mul, ← LinearMap.toMatrix_comp,
      ← ModuleCat.hom_comp, h.comm]
  have hMG : ∀ i, M' i * G (i + 1) = G i * M i := fun i => by
    simp only [M, M', G, basisMatrix, ← Matrix.map_mul, ← LinearMap.toMatrix_comp,
      ← ModuleCat.hom_comp, h'.comm]
  have h₀ : G 0 * F 0 = 1 + M' 0 * T 0 := by
    have e : (h'.f 0).hom ∘ₗ (h.f 0).hom = LinearMap.id + (D'.d 1 0).hom ∘ₗ t 0 :=
      LinearMap.ext ht₀
    simp only [M', T, F, G, basisMatrix, ← Matrix.map_mul, ← LinearMap.toMatrix_comp, e, map_add,
      LinearMap.toMatrix_id, Matrix.map_add _ (map_add ψ),
      Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have hs : ∀ i, G (i + 1) * F (i + 1) = 1 + M' (i + 1) * T (i + 1) + T i * M' i := fun i => by
    have e : (h'.f (i + 1)).hom ∘ₗ (h.f (i + 1)).hom = LinearMap.id +
        (D'.d (i + 2) (i + 1)).hom ∘ₗ t (i + 1) + t i ∘ₗ (D'.d (i + 1) i).hom :=
      LinearMap.ext (ht i)
    simp only [M', T, F, G, basisMatrix, ← Matrix.map_mul, ← LinearMap.toMatrix_comp, e, map_add,
      LinearMap.toMatrix_id, Matrix.map_add _ (map_add ψ),
      Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have h₀' : F 0 * G 0 = 1 + M 0 * T' 0 := by
    have e : (h.f 0).hom ∘ₗ (h'.f 0).hom = LinearMap.id + (D.d 1 0).hom ∘ₗ t' 0 :=
      LinearMap.ext ht₀'
    simp only [M, T', F, G, basisMatrix, ← Matrix.map_mul, ← LinearMap.toMatrix_comp, e, map_add,
      LinearMap.toMatrix_id, Matrix.map_add _ (map_add ψ),
      Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have hs' : ∀ i, F (i + 1) * G (i + 1) = 1 + M (i + 1) * T' (i + 1) + T' i * M i := fun i => by
    have e : (h.f (i + 1)).hom ∘ₗ (h'.f (i + 1)).hom = LinearMap.id +
        (D.d (i + 2) (i + 1)).hom ∘ₗ t' (i + 1) + t' i ∘ₗ (D.d (i + 1) i).hom :=
      LinearMap.ext (ht' i)
    simp only [M, T', F, G, basisMatrix, ← Matrix.map_mul, ← LinearMap.toMatrix_comp, e, map_add,
      LinearMap.toMatrix_id, Matrix.map_add _ (map_add ψ),
      Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  obtain ⟨-, u, hu⟩ := exists_unit_acyclicTorsion_eq_of_quasiIso ι M hM M' hM' F hMF
    (fun x => ⟨(G 0).mulVec x, -(T' 0).mulVec x, by
      rw [Matrix.mulVec_mulVec, h₀', Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec]
      abel⟩)
    (fun y ⟨w, hw⟩ => ⟨(G 1).mulVec w - (T 0).mulVec y, by
      have e := congrArg (Matrix.mulVec · y) h₀
      simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hw] at e
      have e' : (M' 0).mulVec ((G 1).mulVec w) = (G 0).mulVec ((M 0).mulVec w) := by
        rw [Matrix.mulVec_mulVec, hMG, ← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_sub, e', e]
      abel⟩)
    (fun i x hx => ⟨(G (i + 1)).mulVec x, -(T' (i + 1)).mulVec x, by
      rw [Matrix.mulVec_mulVec, hMG, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero], by
      have e := congrArg (Matrix.mulVec · x) (hs' i)
      simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hx,
        Matrix.mulVec_zero] at e
      rw [e, Matrix.mulVec_neg]
      abel⟩)
    (fun i y hy ⟨w, hw⟩ => ⟨(G (i + 2)).mulVec w - (T (i + 1)).mulVec y, by
      have e := congrArg (Matrix.mulVec · y) (hs i)
      simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hy, hw,
        Matrix.mulVec_zero] at e
      have e' : (M' (i + 1)).mulVec ((G (i + 2)).mulVec w) =
          (G (i + 1)).mulVec ((M (i + 1)).mulVec w) := by
        rw [Matrix.mulVec_mulVec, hMG, ← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_sub, e', e]
      abel⟩)
    m hm hm'
  refine ⟨u, ?_⟩
  rw [(acyclicTorsion_extendScalars_eq_matrixComplex (ι.comp ψ) D c m hm).2,
    (acyclicTorsion_extendScalars_eq_matrixComplex (ι.comp ψ) D' c' m hm').2]
  exact hu

end Torsion
