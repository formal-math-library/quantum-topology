import Canon.Lemmas.ClassicalLanglands.BunG.Family

/-!
# Maps of associated bundles

A matrix that intertwines two comatrices of an affine group gives a map of the vector bundles
associated with a torsor. Over an affine scheme the functor of associated bundles is exact, so this
map is onto on sections when the matrix has a left inverse.

## Main definitions

* `HopfAlgebra.AffineTorsor.mulRows`: the map of associated bundles of an intertwiner.

## Main results

* `HopfAlgebra.AffineTorsor.surjective_mulRows`: it is onto for an intertwiner that is onto.
-/

noncomputable section

open TensorProduct RightComodule.IsAlgebraCoaction

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {n m : ℕ} {c : Fin n → Fin n → H} {d : Fin m → Fin m → H}
  {M : Matrix (Fin n) (Fin m) k}

/-- The matrix `M` intertwines the comatrices `c` and `d`. -/
def IsIntertwiner (c : Fin n → Fin n → H) (d : Fin m → Fin m → H) (M : Matrix (Fin n) (Fin m) k) :
    Prop :=
  ∀ i j, ∑ l, M l j • c i l = ∑ l, M i l • d l j

/-- The map of associated bundles of an intertwiner. -/
def mulRows (T : AffineTorsor k H B) (hM : IsIntertwiner c d M) : T.rows c →ₗ[B] T.rows d where
  toFun v := ⟨fun j ↦ ∑ i, M i j • (v : Fin n → T.A) i, (mem_equivariantRows _ _).2 fun j ↦ by
    have hv := (mem_equivariantRows _ _).1 v.2
    calc T.coaction.coact (∑ l, M l j • (v : Fin n → T.A) l)
        = ∑ i, (v : Fin n → T.A) i ⊗ₜ[k] ∑ l, M l j • c i l := by
          simp only [map_sum, map_smul, hv, Finset.smul_sum, tmul_sum, tmul_smul]
          exact Finset.sum_comm
      _ = ∑ l, (∑ i, M i l • (v : Fin n → T.A) i) ⊗ₜ[k] d l j := by
          simp only [hM _ _, tmul_sum, sum_tmul, tmul_smul, smul_tmul']
          exact Finset.sum_comm⟩
  map_add' v w := Subtype.ext (funext fun j ↦ by simp [Finset.sum_add_distrib])
  map_smul' b v := Subtype.ext (funext fun j ↦ by simp [Finset.smul_sum, smul_comm b])

/-- The entries of the image of a row. -/
@[simp]
theorem coe_mulRows (T : AffineTorsor k H B) (hM : IsIntertwiner c d M) (v : T.rows c)
    (j : Fin m) : (T.mulRows hM v : Fin m → T.A) j = ∑ i, M i j • (v : Fin n → T.A) i :=
  rfl

/-- **The functor of associated bundles is exact over an affine base**: an intertwiner that is onto
gives a map of bundles that is onto on sections. -/
theorem surjective_mulRows (T : AffineTorsor k H B) (hc : FDComod.IsComatrix (k := k) c)
    (hd : FDComod.IsComatrix (k := k) d) (hM : IsIntertwiner c d M) {D : Matrix (Fin m) (Fin n) k}
    (hD : D * M = 1) : Function.Surjective (T.mulRows hM) := by
  have := T.isTorsor.faithfullyFlat
  let E : T.A ⊗[B] T.rows c →ₗ[T.A] Fin n → T.A := T.isTorsor.rowsMap c
  let F : T.A ⊗[B] T.rows d →ₗ[T.A] Fin m → T.A := T.isTorsor.rowsMap d
  have hE (a : T.A) (v : T.rows c) : E (a ⊗ₜ v) = a • (v : Fin n → T.A) :=
    T.isTorsor.rowsMap_tmul a v
  have hF (a : T.A) (v : T.rows d) : F (a ⊗ₜ v) = a • (v : Fin m → T.A) :=
    T.isTorsor.rowsMap_tmul a v
  have key (x : T.A ⊗[B] T.rows c) (j : Fin m) :
      F ((T.mulRows hM).lTensor T.A x) j = ∑ i, M i j • E x i := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]
    | tmul a v => simp [hE, hF, Finset.mul_sum]
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective (R := B) (M := T.A) _).1
    fun z ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x, E x = fun i ↦ ∑ j, D j i • F z j := (T.isTorsor.bijective_rowsMap hc).2 _
  refine ⟨x, (show Function.Injective F from (T.isTorsor.bijective_rowsMap hd).1)
    (funext fun j ↦ ?_)⟩
  have hD' (l : Fin m) : ∑ i, D l i * M i j = if l = j then 1 else 0 := by
    rw [← Matrix.mul_apply, hD, Matrix.one_apply]
  calc F ((T.mulRows hM).lTensor T.A x) j = ∑ i, M i j • ∑ l, D l i • F z l := by rw [key, hx]
    _ = ∑ l, (∑ i, D l i * M i j) • F z l := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul, mul_comm]
        exact Finset.sum_comm
    _ = F z j := by simp [hD', ite_smul]

end HopfAlgebra.AffineTorsor

end
