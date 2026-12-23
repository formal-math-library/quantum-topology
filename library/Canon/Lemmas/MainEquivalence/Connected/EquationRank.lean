import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Rows
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of the equations for a connection

The connections on the members of a family of torsors on a two-chart curve solve linear equations
whose coefficients come from the finite model of the scaled Čech map. Their rank at a point over a
field is the number of equations less the dimension of the cokernel of that map.

## Main results

* `LinearMap.rank_add_finrank_quotient_range`: linear maps completed to surjections.
* `ClassicalLanglands.BunG.TwoChartTorsor.rank_add_finrank_coker`: the rank at a point.
-/

noncomputable section

open HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- **The rank of the completing part of a kernel**: a linear map to `W` is completed to a
surjection by `a` vectors; the second components of the kernel have rank `a` less the dimension of
the cokernel of the map. -/
theorem LinearMap.rank_add_finrank_quotient_range {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {d : V →ₗ[K] W} {a p : ℕ}
    {ψ : (Fin a → K) →ₗ[K] W} (h : Function.Surjective (d.coprod ψ))
    (b : Basis (Fin p) K (LinearMap.ker (d.coprod ψ))) :
    (Matrix.of fun i j ↦ (b j).1.2 i).rank + finrank K (W ⧸ LinearMap.range d) = a := by
  let q := (LinearMap.range d).mkQ ∘ₗ ψ
  have hq : Function.Surjective q := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨⟨x, u⟩, rfl⟩ := h y
    exact ⟨u, (Submodule.Quotient.eq _).2 ⟨-x, by simp⟩⟩
  have hk : LinearMap.ker q =
      Submodule.span K (Set.range (Matrix.of fun i j ↦ (b j).1.2 i).col) := by
    have h2 : LinearMap.ker q =
        (⊤ : Submodule K (LinearMap.ker (d.coprod ψ))).map
          (LinearMap.snd K V (Fin a → K) ∘ₗ (LinearMap.ker (d.coprod ψ)).subtype) := by
      ext u
      refine ⟨fun hu => ?_, ?_⟩
      · obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hu)
        exact ⟨⟨(-x, u), by simp [hx]⟩, trivial, rfl⟩
      · rintro ⟨⟨⟨x, u⟩, hx⟩, -, rfl⟩
        refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨-x, ?_⟩)
        rw [map_neg, neg_eq_iff_add_eq_zero]
        exact hx
    rw [h2, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  have h1 := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.2 hq, finrank_top, finrank_fin_fun, hk] at h1
  rw [Matrix.rank_eq_finrank_span_cols, add_comm, h1]

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [Field K] [Algebra k K] {T : TwoChartTorsor H C R} {a p : ℕ}

set_option maxHeartbeats 800000 in -- unifying the module structures on the rows is slow
/-- **The rank of the equations at a point over a field**: it is the number of equations less the
dimension of the cokernel of the scaled Čech map. -/
theorem rank_add_finrank_coker {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    {g : C.Aˣ} {φ : (Fin a → R) →ₗ[R] T.P.rows c}
    (hφ : Function.Surjective ((T.scaledCech c g).coprod φ))
    (w : Basis (Fin p) R (LinearMap.ker ((T.scaledCech c g).coprod φ))) {f : R →ₐ[k] K}
    {T' : TwoChartTorsor H C K} (h : Hom f T T') :
    (Matrix.of fun i j ↦ f ((w j).1.2 i)).rank +
      finrank K (T'.P.rows c ⧸ LinearMap.range (T'.scaledCech c g)) = a := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k R K := .of_algebraMap_eq fun r => (f.commutes r).symm
  have h' : Hom (IsScalarTower.toAlgHom k R K) T T' := h
  obtain ⟨e, he⟩ := h'.exists_scaledKerEquiv hc hφ
  have h1 := LinearMap.rank_add_finrank_quotient_range (h'.surjective_scaledCech_coprod hc hφ)
    ((w.baseChange K).map e)
  have h2 : (Matrix.of fun i j ↦ (((w.baseChange K).map e) j).1.2 i) =
      Matrix.of fun i j ↦ f ((w j).1.2 i) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, Basis.map_apply, Basis.baseChange_apply, he]
    exact one_mul _
  rw [← h2, h1]

end ClassicalLanglands.BunG.TwoChartTorsor

end
