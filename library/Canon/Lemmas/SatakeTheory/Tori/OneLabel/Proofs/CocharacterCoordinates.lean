import Canon.ClassicalLanglands.BorelTorus
import Canon.Lemmas.SatakeTheory.Tori.Proofs.Coordinates

/-!
# Cocharacters are determined by their pairings with coordinates

## Main results

* `SatakeTheory.Tori.exists_pairing`: a cocharacter pairs with a character to an integer.
* `SatakeTheory.Tori.cocharacter_ext`.
-/

noncomputable section

universe u

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}

/-- A cocharacter pairs with a character to an integer. -/
theorem exists_pairing (l : Λ →+ ℤ) (χ : AddMonoidAlgebra k ℤ →ₐc[k] H) :
    ∃ n, P.cocharacterHom l (χ (.single 1 1)) = AddMonoidAlgebra.single n 1 := by
  obtain ⟨n, hn⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1
    (((AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (1 : ℤ)).map χ).map
      (P.cocharacterHom l))
  exact ⟨n, hn.symm⟩

/-- **Cocharacters with the same pairings with coordinates are equal.** -/
theorem cocharacter_ext {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {l l' : Λ →+ ℤ}
    (h : ∀ i, P.cocharacterHom l (coordinate e i (.single 1 1)) =
      P.cocharacterHom l' (coordinate e i (.single 1 1))) : l = l' := by
  let F (l : Λ →+ ℤ) : AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] LaurentPolynomial k :=
    (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k).comp
      (e.symm : AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] H)
  let G (l : Λ →+ ℤ) : (Fin r → ℤ) →+ Additive (LaurentPolynomial k) :=
    MonoidHom.toAdditiveRight ((F l : _ →* LaurentPolynomial k).comp (AddMonoidAlgebra.of k _))
  have hG : G l = G l' := AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int (by
    have hc : coordinate e i (.single 1 1) = e.symm (.single (Pi.single i 1) 1) :=
      congrArg e.symm (AddMonoidAlgebra.mapDomain_single ..)
    have := h i
    rw [hc] at this
    exact this)
  have hF : F l = F l' := AddMonoidAlgebra.algHom_ext (fun x => DFunLike.congr_fun hG x)
    (Subsingleton.elim _ _)
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨y, hy⟩ := P.torus_surjective (.single x 1)
  have hP (l : Λ →+ ℤ) : F l (e y) = AddMonoidAlgebra.single (l x) 1 :=
    (congrArg (P.cocharacterHom l) (e.symm_apply_apply y)).trans
      ((congrArg (AddMonoidAlgebra.mapDomainBialgHom k l) hy).trans
        (AddMonoidAlgebra.mapDomain_single ..))
  exact AddMonoidAlgebra.single_left_injective one_ne_zero
    ((hP l).symm.trans ((AlgHom.congr_fun hF (e y)).trans (hP l')))

end SatakeTheory.Tori

end
