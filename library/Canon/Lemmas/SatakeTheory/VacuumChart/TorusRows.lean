import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.SatakeTheory.VacuumChart.VerticalFields
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightBasis

/-!
# Adjoint rows of the tangent vectors of a torus

Let a torsor be induced from a torsor of a split torus. A tangent vector of the torus gives an
adjoint row whose values on the torsor of the torus are constant. It acts on the rows of a weight by
the value of the weight.

## Main results

* `SatakeTheory.CoarseFunctor.exists_torusRow`: the row of a tangent vector.
* `SatakeTheory.CoarseFunctor.mapRows_torusRow`: its action.
* `SatakeTheory.CoarseFunctor.even_of_weightRows_ne_bot`: degrees of the weights of adjoint rows.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor BorelTorus IsReductive PointDerivation adjointCoact adjointComodule
  antipode)
open LanglandsSpectral (HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Torus

variable {k H Λ B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [CommRing B] [Algebra k B]
  {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : AffineTorsor k H B}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong π (AlgHom.id k B) T U) {m : ℕ}
  {b : Module.Basis (Fin m) k (PointDerivation k H)} {d : Fin m → Fin m → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (l : Λ →+ k)

include hd in
/-- A tangent vector of the torus gives an adjoint row, with constant values on the torsor of the
torus. -/
theorem exists_torusRow : ∃ e : T.rows fun i j ↦ antipode k (d j i), ∀ j,
    r.toAlgHom ((e : Fin m → T) j) = algebraMap k U (b.repr (HopfAlgebra.torusLie π l) j) := by
  have h₀ : HopfAlgebra.torusLie π l ∈ FDComod.weightSpace π (adjointComodule k H) 0 :=
    HopfAlgebra.mem_weightSpace_adjointComodule_iff.2 fun l' ↦ by
      rw [HopfAlgebra.lie_torusLie_torusLie, map_zero, zero_smul]
  have h (i) : ∑ j, b.repr (HopfAlgebra.torusLie π l) j • π (d i j) =
      algebraMap k _ (b.repr (HopfAlgebra.torusLie π l) i) := by
    have h : (π : H →ₗ[k] AddMonoidAlgebra k Λ).lTensor (PointDerivation k H)
        (adjointCoact k H (HopfAlgebra.torusLie π l)) = HopfAlgebra.torusLie π l ⊗ₜ 1 :=
      FDComod.mem_weightSpace.1 h₀
    have h := congrArg (fun z ↦ TensorProduct.lid k _ ((b.coord i).rTensor _ z)) h
    have h' : adjointCoact k H (HopfAlgebra.torusLie π l) =
        ∑ j, b.repr (HopfAlgebra.torusLie π l) j • ∑ i, b i ⊗ₜ d i j := by
      conv_lhs => rw [← b.sum_repr (HopfAlgebra.torusLie π l)]
      simp only [map_sum, map_smul, hd]
    rw [h'] at h
    simpa [Finsupp.single_apply, Algebra.algebraMap_eq_smul_one] using h
  obtain ⟨e, he⟩ := (r.bijective_mapRows (isComatrix_antipode_adjoint hd)).2
    ⟨fun j ↦ algebraMap k U (b.repr (HopfAlgebra.torusLie π l) j),
      (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ by
        have h := congrArg (antipode k) (h j)
        simp only [map_sum, map_smul, ← Hopf.bialgHom_antipode] at h
        simp only [Algebra.algebraMap_eq_smul_one (A := U), smul_tmul, ← tmul_sum, h]
        have h₁ : U.coaction.coact 1 = 1 ⊗ₜ 1 := map_one U.isAlgebraCoaction.algHom
        simp [h₁, Algebra.algebraMap_eq_smul_one]⟩
  exact ⟨e, fun j ↦ congrFun (congrArg Subtype.val he) j⟩

omit [CharZero k] [Module.Free ℤ Λ] in
/-- The row of a tangent vector of the torus acts on the rows of a weight by a scalar. -/
theorem mapRows_torusRow {e : T.rows fun i j ↦ antipode k (d j i)} (he : ∀ j,
    r.toAlgHom ((e : Fin m → T) j) = algebraMap k U (b.repr (HopfAlgebra.torusLie π l) j))
    {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {ψ : Λ} {w : T.rows c}
    (hw : w ∈ weightRows r c ψ) : (adjointDerivation T hd e).2.mapRows w = l ψ • w := by
  refine (r.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦ ?_))
  have h : r.toAlgHom ((adjointDerivation T hd e).1 ((w : Fin n → T) j)) =
      ∑ i, r.toAlgHom ((w : Fin n → T) i) *
        ∑ l, PointDerivation.toForm k H (b l) (c i j) • r.toAlgHom ((e : Fin m → T) l) := by
    rw [adjointDerivation_apply, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 w.2 j]
    simp [formOfRow_apply]
  refine Eq.trans h ?_
  have h' (i) : ∑ l', PointDerivation.toForm k H (b l') (c i j) • r.toAlgHom ((e : Fin m → T) l') =
      algebraMap k U (HopfAlgebra.characterForm l (π (c i j))) := by
    rw [← HopfAlgebra.toForm_torusLie]
    conv_rhs => rw [← b.sum_repr (HopfAlgebra.torusLie π l)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_mul,
      he, Algebra.smul_def, mul_comm]
  have h'' := congrArg (fun z ↦ TensorProduct.rid k _ ((HopfAlgebra.characterForm l).lTensor U z))
    (((RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (r.mapRows w).2 j).symm.trans
      (hw j))
  simp [h', HopfAlgebra.characterForm_single] at h'' ⊢
  simpa [Algebra.smul_def, mul_comm] using h''

end Torus

section Parity

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing B] [Algebra k B] (hG : IsReductive k H) {P : BorelTorus k H Λ}
  {Q : AffineTorsor k H B} {V : AffineTorsor k (AddMonoidAlgebra k Λ) B}
  (r : HomAlong P.torus (AlgHom.id k B) Q V) {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG hd in
/-- The weights of adjoint rows have even degrees if the simple roots have degree two. -/
theorem even_of_weightRows_ne_bot {deg : Λ →+ ℤ} (hdeg : ∀ α ∈ P.simpleRoots, deg α = 2) {ψ : Λ}
    (hψ : weightRows r (fun i j ↦ antipode k (d j i)) ψ ≠ ⊥) : Even (deg ψ) := by
  obtain ⟨ι, _, R, F, β, hβ, -⟩ := P.exists_rootDecomposition hG
  have h {x : Λ} (hx : x ∈ Submodule.span ℤ (R.root '' β.support)) : Even (deg x) := by
    induction hx using Submodule.span_induction with
    | mem x hx => rw [hdeg x (F.simpleRoots_eq hβ ▸ hx)]; exact even_two
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | smul c x _ hx => rw [map_zsmul, smul_eq_mul]; exact hx.mul_left c
  have h {α : Λ} (hα : α ∈ P.positiveRoots) : Even (deg α) := by
    obtain ⟨i, -, rfl⟩ := F.positiveRoots_eq hβ ▸ hα
    exact h (β.root_mem_span_int i)
  rcases mem_positiveRoots_of_weightRows_ne_bot hG r hd hψ with rfl | hψ | hψ
  · simp
  · exact h hψ
  · simpa using h hψ

end Parity

end SatakeTheory.CoarseFunctor

end
