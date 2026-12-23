import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Value
import Canon.Lemmas.MainEquivalence.Nilpotency.BundleMaps

/-!
# The vector of a column at a point of a torsor

A column of functions on a torsor that transforms as a representation requires has a vector of the
representation as value at every point of the torsor.  For the column of a vector of a basis on the
trivial torsor the value at the unit is this vector.  Natural changes of coordinates move it by an
endomorphism of the representation.

## Main results

* `SatakeTheory.MainEquivalence.exists_unitPoint`: the unit as a point of the trivial torsor.
* `SatakeTheory.MainEquivalence.exists_hom_sum_smul_eq`: the vector at the unit.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.TrivialTorsors HopfAlgebra
  SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

/-- Every nonzero vector is in a basis. -/
theorem exists_basis_apply_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] {v : V} (hv : v ≠ 0) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k V) (j : Fin n), b j = v := by
  have h : LinearIndepOn k id {v} := LinearIndepOn.singleton hv
  let b := Module.Basis.extend h
  have := Module.Finite.finite_basis b
  have hm : v ∈ h.extend (Set.subset_univ _) := h.subset_extend _ rfl
  have := Fintype.ofFinite (h.extend (Set.subset_univ {v}))
  let e := Fintype.equivFin (h.extend (Set.subset_univ {v}))
  exact ⟨_, b.reindex e, e ⟨v, hm⟩, by simp [b]⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The unit of the group, as a point of the trivial torsor over the field. -/
theorem exists_unitPoint : ∃ x : (AffineTorsor.trivial k H (origin k H).base).A →ₐ[k] k,
    x.comp (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom =
      Bialgebra.counitAlgHom k H := by
  let e := AffineTorsor.trivialisation k H k
  have h : ∀ c, Algebra.ofId k k c = c := fun c => rfl
  exact ⟨(Bialgebra.counitAlgHom k H).comp (e.inv h).toAlgHom, AlgHom.ext fun a =>
    congrArg (Bialgebra.counitAlgHom k H) (e.inv_apply_apply h a)⟩

/-- The value at the unit of the map to the trivial torsor of a point is the point. -/
theorem comp_toTrivial_eq {x : (AffineTorsor.trivial k H (origin k H).base).A →ₐ[k] k}
    (hx : x.comp (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom =
      Bialgebra.counitAlgHom k H) (T : LocallyTrivialTorsor k H) (p : T.torsor.A →ₐ[k] k) :
    x.comp (T.toTrivial (origin k H) p).map.toAlgHom = p := by
  refine (T.torsor.isAlgebraCoaction.comp_act _ _ _).trans ?_
  refine Eq.trans ?_ (T.torsor.isAlgebraCoaction.act_one p)
  have h₁ : x.comp ((AffineTorsor.trivial k H (origin k H).base).baseMap.comp p) = p :=
    (AlgHom.comp_assoc _ _ _).symm.trans
      ((congrArg (AlgHom.comp · p) (Subsingleton.elim (α := k →ₐ[k] k) _ (AlgHom.id k k))).trans
        (AlgHom.id_comp p))
  have h₂ : WithConv.toConv (Bialgebra.counitAlgHom k H) = 1 :=
    congrArg WithConv.toConv (AlgHom.ext fun _ => rfl)
  exact congrArg₂ T.torsor.isAlgebraCoaction.act h₁ ((congrArg WithConv.toConv hx).trans h₂)

/-- **The value at the unit of the column of a member of a basis**, in other coordinates. -/
theorem exists_hom_sum_smul_eq {V : FDComod.{u, u} k H} {n m : ℕ} (b : Module.Basis (Fin n) k V)
    (b' : Module.Basis (Fin m) k V) (G : torsorColumns (V.coeff b') ⟶ torsorColumns (V.coeff b))
    (hG : ∀ (T : LocallyTrivialTorsor k H) (r : T.base), (G.app T).ring.hom r = r)
    {x : (AffineTorsor.trivial k H (origin k H).base).A →ₐ[k] k}
    (hx : x.comp (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom =
      Bialgebra.counitAlgHom k H) {j : Fin m}
    {y : columnSections (V.coeff b') (AffineTorsor.trivial k H (origin k H).base)}
    (hy : y.1 = fun l => (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom
      (antipode k (V.coeff b' l j)))
    {z : columnSections (V.coeff b) (AffineTorsor.trivial k H (origin k H).base)}
    (hz : (G.app ((torsorClassifyingFunctor k H).obj (origin k H))).map y = z) :
    ∃ g : V ⟶ V, ∑ i, x (z.1 i) • b i = FDComod.Hom.toLinearMap g (b' j) := by
  obtain ⟨g, hg⟩ := exists_hom_of_torsorColumns b' b G hG
  refine ⟨g, ?_⟩
  have hxy (i : Fin m) : x (y.1 i) = if i = j then 1 else 0 := by
    rw [hy]
    exact (DFunLike.congr_fun hx (antipode k (V.coeff b' i j))).trans
      ((HopfAlgebra.counit_antipode _).trans ((V.isComatrix_coeff b').2 i j))
  let L : (AffineTorsor.trivial k H (origin k H).base).A ⊗[k] V.carrier →ₗ[k] V.carrier :=
    TensorProduct.lid k V ∘ₗ x.toLinearMap.rTensor V
  have h₁ : L (∑ i, z.1 i ⊗ₜ[k] b i) = ∑ i, x (z.1 i) • b i := by simp [L]
  have h₂ : L ((FDComod.Hom.toLinearMap g).lTensor _ (∑ i, y.1 i ⊗ₜ[k] b' i)) =
      FDComod.Hom.toLinearMap g (b' j) := by simp [L, hxy]
  exact h₁.symm.trans ((congrArg L
    (hg ((torsorClassifyingFunctor k H).obj (origin k H)) y z hz)).trans h₂)

end SatakeTheory.MainEquivalence

end
