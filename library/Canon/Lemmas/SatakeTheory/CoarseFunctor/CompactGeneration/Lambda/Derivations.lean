/-
Equivariant derivations of a torsor from endomorphisms of an associated bundle.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.Derivation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Basic

/-!
# Endomorphisms of an associated bundle that are derivations of the torsor

An endomorphism of the rows of a torsor for a faithful comatrix has a matrix over the torsor.  If
the matrix consists of the values of a point derivation of the group on the comatrix, then the
endomorphism is the action of exactly one equivariant derivation of the torsor over its base.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.existsUnique_rowMatrix`: the matrix of an endomorphism of rows.
* `SatakeTheory.CoarseFunctor.Lambda.existsUnique_isTorsorDerivation`: the derivation.
* `SatakeTheory.CoarseFunctor.Lambda.exists_atiyah`: derivations on the charts that agree on rows form
  an element of the Atiyah algebra.
-/

noncomputable section

open Matrix TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P : AffineTorsor k H B} {n : ℕ} {c : Fin n → Fin n → H}

/-- Two linear maps that agree on the rows of a torsor agree. -/
theorem linearMap_ext_rows (hc : FDComod.IsComatrix (k := k) c) {M : Type*} [AddCommGroup M]
    [Module P M] {Y Z : (Fin n → P) →ₗ[P] M} (h : ∀ v : P.rows c, Y v = Z v) : Y = Z := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨t, rfl⟩ := (P.isTorsor.bijective_rowsMap hc).2 w
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a v => rw [P.isTorsor.rowsMap_tmul, map_smul, map_smul, h v]

/-- **The matrix of an endomorphism of rows**, which acts on rows from the right. -/
theorem existsUnique_rowMatrix (hc : FDComod.IsComatrix (k := k) c)
    (X : P.rows c →ₗ[B] P.rows c) :
    ∃! M : Matrix (Fin n) (Fin n) P, ∀ v : P.rows c, (v : Fin n → P) ᵥ* M = X v := by
  let e : P ⊗[B] P.rows c ≃ₗ[P] Fin n → P := .ofBijective _ (P.isTorsor.bijective_rowsMap hc)
  have he (a : P) (v : P.rows c) : e (a ⊗ₜ v) = a • (v : Fin n → P) :=
    P.isTorsor.rowsMap_tmul a v
  let Y : (Fin n → P) →ₗ[P] Fin n → P := e ∘ₗ X.baseChange P ∘ₗ e.symm
  have hY (v : P.rows c) : Y v = X v := by
    have h : e.symm (v : Fin n → P) = 1 ⊗ₜ v := by rw [e.symm_apply_eq, he, one_smul]
    simp [Y, h, he]
  refine ⟨(LinearMap.toMatrix' Y)ᵀ, fun v ↦ ?_, fun M hM ↦ ?_⟩
  · rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec, hY]
  · have h : Matrix.toLin' Mᵀ = Y := linearMap_ext_rows hc fun v ↦ by
      rw [Matrix.toLin'_apply, Matrix.mulVec_transpose, hM, hY]
    rw [← h, LinearMap.toMatrix'_toLin', Matrix.transpose_transpose]

/-- The extension of a derivation to functions with values in another algebra. -/
theorem rTensor_derivation_mul (D : Derivation B P P) (z w : P ⊗[k] H) :
    (D.restrictScalars k).toLinearMap.rTensor H (z * w) =
      z * (D.restrictScalars k).toLinearMap.rTensor H w +
        w * (D.restrictScalars k).toLinearMap.rTensor H z := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]; abel
  | tmul a f =>
    induction w with
    | zero => simp
    | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]; abel
    | tmul b g => simp [add_tmul, mul_comm g]

/-- **The derivation of an endomorphism of rows** whose matrix consists of the values of a point
derivation. -/
theorem existsUnique_isTorsorDerivation (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {X : P.rows c →ₗ[B] P.rows c} {ξ : H →ₗ[k] P} (hξ : IsPointedDerivation ξ)
    (h : ∀ v : P.rows c, (v : Fin n → P) ᵥ* (Matrix.of fun i j ↦ ξ (c i j)) = X v) :
    ∃! δ : P →ₗ[k] P, IsTorsorDerivation (AffineTorsor.Hom.id P) 0 δ ∧
      ∀ v : P.rows c, δ ∘ (v : Fin n → P) = X v := by
  let D := P.isAlgebraCoaction.derivationOfForm P.isTorsor.isInvariantOver ξ hξ
  have hD (v : P.rows c) : D ∘ (v : Fin n → P) = X v := funext fun j ↦ by
    rw [← h v, Function.comp_apply, derivationOfForm_apply,
      (mem_equivariantRows _ _).1 v.2 j, map_sum]
    simp [Matrix.vecMul, dotProduct]
  have hP := P.isTorsor.adjoin_entries_eq_top hc htop
  refine ⟨(D.restrictScalars k).toLinearMap, ⟨⟨fun a b ↦ D.leibniz a b, LinearMap.ext fun a ↦ ?_,
    fun b ↦ ?_⟩, hD⟩, fun δ hδ ↦ LinearMap.ext fun a ↦ ?_⟩
  · have ha : a ∈ Algebra.adjoin B _ := hP ▸ Algebra.mem_top
    change (D.restrictScalars k).toLinearMap.rTensor H (P.coaction.coact a) =
      P.coaction.coact (D a)
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨v, hv, j, rfl⟩ := hx
      have h1 i : D (v i) = (X ⟨v, hv⟩ : Fin n → P) i := congrFun (hD ⟨v, hv⟩) i
      rw [(mem_equivariantRows _ _).1 hv j, map_sum, h1,
        (mem_equivariantRows _ _).1 (X ⟨v, hv⟩).2 j]
      simp [h1]
    | algebraMap b => simp [show P.coaction.coact (algebraMap B P b) = _ from
        P.isTorsor.isInvariantOver b]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mul x y _ _ hx hy =>
      rw [P.isAlgebraCoaction.coact_mul, rTensor_derivation_mul, hx, hy, D.leibniz, map_add,
        smul_eq_mul, smul_eq_mul, P.isAlgebraCoaction.coact_mul, P.isAlgebraCoaction.coact_mul]
  · simp
  · have ha : a ∈ Algebra.adjoin B _ := hP ▸ Algebra.mem_top
    change δ a = D a
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨v, hv, j, rfl⟩ := hx
      exact congrFun ((hδ.2 ⟨v, hv⟩).trans (hD ⟨v, hv⟩).symm) j
    | algebraMap b => rw [hδ.1.apply_algebraMap, D.map_algebraMap]; simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [hδ.1.leibniz, hx, hy, D.leibniz]; rfl

/-- **Derivations over the bases of two torsors** commute with a map between the torsors if they do
on rows. -/
theorem apply_toAlgHom_eq {B' : Type u} [CommRing B'] [Algebra k B'] {φ : B →ₐ[k] B'}
    {P' : AffineTorsor k H B'} (g : AffineTorsor.Hom φ P P') (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {δ : P →ₗ[k] P} (hδ : IsTorsorDerivation (AffineTorsor.Hom.id P) 0 δ) {δ' : P' →ₗ[k] P'}
    (hδ' : IsTorsorDerivation (AffineTorsor.Hom.id P') 0 δ')
    (h : ∀ v ∈ P.rows c, ∀ j, δ' (g.toAlgHom (v j)) = g.toAlgHom (δ (v j))) (a : P) :
    δ' (g.toAlgHom a) = g.toAlgHom (δ a) := by
  have ha : a ∈ Algebra.adjoin B _ := P.isTorsor.adjoin_entries_eq_top hc htop ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hv, j, rfl⟩ := hx
    exact h v hv j
  | algebraMap b => simp [g.map_algebraMap, hδ.apply_algebraMap, hδ'.apply_algebraMap]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [map_mul, hδ'.leibniz, hx, hy, hδ.leibniz, map_add, map_mul, map_mul]
    rfl

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

/-- **Derivations over the charts that agree on rows** form an element of the Atiyah algebra. -/
theorem exists_atiyah (T : TwoChartTorsor H C R) (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {δ₀ : T.P₀ →ₗ[k] T.P₀} {δ₁ : T.P₁ →ₗ[k] T.P₁} {δ : T.P →ₗ[k] T.P}
    (hδ₀ : IsTorsorDerivation (AffineTorsor.Hom.id T.P₀) 0 δ₀)
    (hδ₁ : IsTorsorDerivation (AffineTorsor.Hom.id T.P₁) 0 δ₁)
    (hδ : IsTorsorDerivation (AffineTorsor.Hom.id T.P) 0 δ)
    (h₀ : ∀ v ∈ T.P₀.rows c, ∀ j, δ (T.ι₀.toAlgHom (v j)) = T.ι₀.toAlgHom (δ₀ (v j)))
    (h₁ : ∀ v ∈ T.P₁.rows c, ∀ j, δ (T.ι₁.toAlgHom (v j)) = T.ι₁.toAlgHom (δ₁ (v j))) :
    ∃ x : Atiyah T, x.base = 0 ∧ x.map₀ = δ₀ ∧ x.map₁ = δ₁ ∧ x.map = δ :=
  ⟨{ base := 0
     map₀ := δ₀
     map₁ := δ₁
     map := δ
     leibniz := fun a b ↦ by simp
     isDerivation₀ := ⟨hδ₀.leibniz, hδ₀.isEquivariant, fun b ↦ by simp [hδ₀.apply_algebraMap]⟩
     isDerivation₁ := ⟨hδ₁.leibniz, hδ₁.isEquivariant, fun b ↦ by simp [hδ₁.apply_algebraMap]⟩
     isDerivation := ⟨hδ.leibniz, hδ.isEquivariant, fun b ↦ by simp [hδ.apply_algebraMap]⟩
     map_ι₀ := apply_toAlgHom_eq T.ι₀ hc htop hδ₀ hδ h₀
     map_ι₁ := apply_toAlgHom_eq T.ι₁ hc htop hδ₁ hδ h₁ }, rfl, rfl, rfl, rfl⟩

end SatakeTheory.CoarseFunctor.Lambda
