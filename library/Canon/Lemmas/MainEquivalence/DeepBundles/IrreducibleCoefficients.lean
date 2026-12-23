import Canon.Lemmas.Comodule.GradingTwist
import Canon.Lemmas.MainEquivalence.DeepBundles.MaximalLevi
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Coefficients of representations with a highest weight

A representation in coordinates by weights, the first of which is the highest, is a sum of
irreducible representations. Their highest weights are weights of it, so they are smaller on
dominant cocharacters.

## Main results

* `HopfAlgebra.CellDatum.FundamentalRep.mem_closure_coeffMap`: its coefficients are sums of those of
  irreducible representations.
-/

noncomputable section

universe u

open CategoryTheory TensorCat

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} {i : ι} {m : ℕ}

/-- **Coefficients of a representation with a highest weight** are sums of coefficients of
irreducible representations of smaller highest weights. -/
theorem FundamentalRep.mem_closure_coeffMap (hH : IsReductive k H) {T : BorelTorus k H Λ}
    (hT : D.torus = T.torus) (hb : T.positiveRoots = D.P.root '' {i | b.IsPos i})
    (V : D.FundamentalRep b i m) (p q : Fin (m + 1)) :
    V.c p q ∈ AddSubmonoid.closure {c | ∃ (W : FDComod.{u, u} k H) (χ : Λ), Simple W ∧
      T.IsHighestWeight W χ ∧ (∀ κ : Λ →+ ℤ, T.IsDominant κ → κ χ ≤ κ (V.weight 0)) ∧
        ∃ η w, FDComod.coeffMap W η w = c} := by
  have hfin : IsLocallyFinite k (FDComod.{u, u} k H) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : IsSemisimple (FDComod.{u, u} k H) := ⟨fun N => (hH.isActSemisimple N).isSemisimpleObject⟩
  have := hfin.finite_hom
  have : Algebra.Smooth k H := hH.1
  obtain ⟨_, _, _, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus
      hH hξ
  obtain ⟨_, _, -, -, hB⟩ := F.exists_triangularFrame_borelLie
  let M := FDComod.ofMatrix V.c V.isComatrix
  obtain ⟨d⟩ := nonempty_decomposition_out k M
  have key : V.c p q = ∑ j, FDComod.coeffMap (d.idx j).out
      ((LinearMap.proj p : M →ₗ[k] k) ∘ₗ FDComod.Hom.toLinearMap (d.ι j))
        (FDComod.Hom.toLinearMap (d.π j) (Pi.single q 1)) := by
    have h := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap d.total) (Pi.single q 1)
    rw [FDComod.toLinearMap_sum, LinearMap.sum_apply] at h
    have h' : V.c p q = FDComod.coeffMap M (LinearMap.proj p) (Pi.single q 1) := by
      rw [FDComod.coeffMap]
      simp [M, FDComod.matrixCoact_single, Pi.single_apply]
    exact h'.trans ((congrArg (FDComod.coeffMap M (LinearMap.proj p)) h.symm).trans
      ((map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => FDComod.coeffMap_comp (d.ι j) _ _)))
  rw [key]
  refine AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.subset_closure ?_
  obtain ⟨χ, hχ⟩ := (BorelTorus.existsUnique_isHighestWeight hB (d.idx j).out).exists
  refine ⟨_, χ, inferInstance, hχ, fun κ hκ => ?_, _, _, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, V.weight p = χ := by
    obtain ⟨L, hL, hle⟩ := hχ
    have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := k) (by rw [hL.1]; exact one_pos)
    obtain ⟨v, hv, hv0⟩ := L.ne_bot_iff.1 ((Submodule.nontrivial_iff_ne_bot).1 this)
    by_contra! h
    have h₀ : FDComod.Hom.toLinearMap (d.ι j) v = 0 := funext fun p =>
      V.apply_eq_zero (FDComod.map_mem_weightSpace D.torus (d.ι j) (hT ▸ hle hv)) (h p)
    refine hv0 ((LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap (d.ι_π j)) v).symm.trans ?_)
    exact (congrArg (FDComod.Hom.toLinearMap (d.π j)) h₀).trans (map_zero _)
  obtain rfl | hp0 := eq_or_ne p 0
  · rw [hp]
  · obtain ⟨n, -, hn⟩ := V.exists_eq_add p hp0
    rw [hn, hp, map_add, map_sum]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => ?_)
    rw [map_nsmul]
    exact nsmul_nonneg (hκ _ (hb ▸ ⟨j, b.isPos_of_mem_support hj, rfl⟩)) _

end HopfAlgebra.CellDatum

end
