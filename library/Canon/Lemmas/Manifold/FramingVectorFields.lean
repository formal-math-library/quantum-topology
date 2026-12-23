/-
The framings of an oriented manifold are its positive bases of continuous vector fields.
-/
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.Manifold.Framing

/-!
# Framings and vector fields

## Main results

* `Manifold.existsUnique_isFraming_iff`: `n` vector fields on an oriented `n`-manifold are the
  vectors of exactly one framing if and only if they are continuous and form at every point a basis
  of the given orientation.
-/

open Module
open scoped Manifold

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Framings are positive bases of vector fields.**  The vector fields `v 0, …, v (n - 1)` on an
oriented `n`-manifold are the vectors of exactly one framing if and only if they are continuous and
form, in this order, at every point a basis with the orientation of the manifold. -/
theorem existsUnique_isFraming_iff {o : Orientation I M} {v : Fin n → (p : M) → TangentSpace I p} :
    (∃! F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
        IsFraming o F ∧ ∀ i p, F p (EuclideanSpace.single i 1) = v i p) ↔
      (∀ i, Continuous fun p => (⟨p, v i p⟩ : TangentBundle I M)) ∧
        ∀ p, ∃ b : Basis (Fin n) ℝ (TangentSpace I p), (∀ i, b i = v i p) ∧
          (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun p := by
  set e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with he
  have he' : ∀ i, e i = EuclideanSpace.single i 1 := fun i => by simp [he]
  -- the orientation that an isomorphism gives to the tangent space is that of the image basis
  have key : ∀ (p : M) (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p),
      _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
        ((Orientation.euclidean n).toFun 0) =
      ((e.map A).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation :=
    fun p A => by
    have h : (e.map A).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) =
        (e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).map A :=
      Basis.eq_of_apply_eq fun i => by simp
    rw [h, Basis.orientation_map, Basis.orientation_reindex]
    rfl
  constructor
  · rintro ⟨F, ⟨hF, hv⟩, -⟩
    refine ⟨fun i => (hF.1.comp (Continuous.prodMk_left (EuclideanSpace.single i 1))).congr
      fun p => by simp [hv], fun p => ⟨e.map (F p), fun i => by simp [he', hv], ?_⟩⟩
    rw [← key, hF.2]
  · rintro ⟨hc, hb⟩
    choose b hbv hbo using hb
    have hF : ∀ i p, e.equiv (b p) (Equiv.refl _) (EuclideanSpace.single i 1) = v i p :=
      fun i p => by rw [← he', Basis.equiv_apply, Equiv.refl_apply, hbv]
    refine ⟨fun p => e.equiv (b p) (Equiv.refl _), ⟨⟨?_, fun p => ?_⟩, hF⟩, fun G hG => ?_⟩
    · refine (Bundle.continuous_totalSpace_sum_smul Finset.univ continuous_fst
        (fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)
        fun i _ => (hc i).comp continuous_fst).congr fun q => ?_
      congr 1
      conv_rhs => rw [← e.sum_repr q.2, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, he', hF]; rfl
    · rw [key, ← hbo]
      congr 2
      exact Basis.eq_of_apply_eq fun i => by simp
    · exact funext fun p => LinearEquiv.toLinearMap_injective (e.ext fun i => by
        simp [he', hG.2, hF])

end Manifold
