import Canon.Lemmas.Soergel.ExtensionWords
import Canon.Lemmas.Soergel.Symmetrizer.Invertible

/-!
# Adding a variable: contractible complexes and the Bott–Samelson model

The functor `M ↦ M[y]` that adds a variable to a complex of graded bimodules over the polynomial
ring (`Soergel.BimoduleComplex.extend`) keeps contractible complexes contractible and commutes
with the model `Bfun i j X` of the tensor product `B ⊗ X` with the Bott–Samelson bimodule of two
old strands.

## Main results

* `Soergel.BimoduleComplex.Contractible.extend`: if `M` is contractible, so is `M[y]`.
* `Soergel.BimoduleComplex.HtpyEquiv.extend_Bfun`: `(Bfun i j X)[y] ≅ Bfun i j (X[y])`.
* `Soergel.contractible_soergel_tensor_extend`: if `B_i ⊗ K` is contractible then so is
  `B_i ⊗ K[y]`, for the Bott–Samelson bimodule of the same crossing on one more strand.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Adding a variable to a contractible complex gives a contractible complex: the contraction
acts on the coefficients. -/
theorem Contractible.extend {M : BimoduleComplex k n} (h : Contractible M) :
    Contractible M.extend := by
  obtain ⟨c, hc, hm⟩ := h
  refine ⟨Finsupp.mapRange.linearMap c, hc.extend, fun u => Finsupp.ext fun m => ?_⟩
  exact hm ((show ℕ →₀ M.carrier from u) m)

section Model

variable (i j : Fin n) (X : BimoduleComplex k n)

/-- The comparison map `(Bfun i j X)[y] → Bfun i j (X[y])`, coefficient by coefficient. -/
def extendBfunHom :
    (Bfun i j X).extend.carrier →ₗ[k] (Bfun i.castSucc j.castSucc X.extend).carrier :=
  LinearMap.prod (Finsupp.mapRange.linearMap (Bfun.fst (i := i) (j := j) (X := X)))
    (Finsupp.mapRange.linearMap (Bfun.snd (i := i) (j := j) (X := X)))

/-- The inverse comparison map `Bfun i j (X[y]) → (Bfun i j X)[y]`. -/
def extendBfunInv :
    (Bfun i.castSucc j.castSucc X.extend).carrier →ₗ[k] (Bfun i j X).extend.carrier :=
  Finsupp.mapRange.linearMap (Bfun.inl (i := i) (j := j) (X := X)) ∘ₗ
      Bfun.fst (i := i.castSucc) (j := j.castSucc) (X := X.extend) +
    Finsupp.mapRange.linearMap (Bfun.inr (i := i) (j := j) (X := X)) ∘ₗ
      Bfun.snd (i := i.castSucc) (j := j.castSucc) (X := X.extend)

/-- The first coefficient of the comparison map. -/
theorem fst_extendBfunHom (u : (Bfun i j X).extend.carrier) :
    Bfun.fst (extendBfunHom i j X u) =
      Finsupp.mapRange.linearMap (Bfun.fst (i := i) (j := j)) u :=
  rfl

/-- The second coefficient of the comparison map. -/
theorem snd_extendBfunHom (u : (Bfun i j X).extend.carrier) :
    Bfun.snd (extendBfunHom i j X u) =
      Finsupp.mapRange.linearMap (Bfun.snd (i := i) (j := j)) u :=
  rfl

/-- An element of `Bfun i j X` is the sum of its two components. -/
theorem Bfun.inl_fst_add (u : (Bfun i j X).carrier) :
    Bfun.inl (Bfun.fst u) + Bfun.inr (Bfun.snd u) = u := by
  refine Bfun.ext ?_ ?_
  · rw [map_add, Bfun.fst_inl, Bfun.fst_inr, add_zero]
  · rw [map_add, Bfun.snd_inl, Bfun.snd_inr, zero_add]

/-- Adding a variable commutes with the model of the tensor product with the Bott–Samelson
bimodule of two old strands, as an isomorphism of modules. -/
def extendBfunEquiv :
    (Bfun i j X).extend.carrier ≃ₗ[k] (Bfun i.castSucc j.castSucc X.extend).carrier :=
  LinearEquiv.ofLinearMap (extendBfunHom i j X) (extendBfunInv i j X)
    (LinearMap.ext fun v => Bfun.ext
      (Finsupp.ext fun m => by
        show Bfun.fst (i := i) (j := j) (Bfun.inl _ + Bfun.inr _) = _
        rw [map_add, Bfun.fst_inl, Bfun.fst_inr, add_zero]
        rfl)
      (Finsupp.ext fun m => by
        show Bfun.snd (i := i) (j := j) (Bfun.inl _ + Bfun.inr _) = _
        rw [map_add, Bfun.snd_inl, Bfun.snd_inr, zero_add]
        rfl))
    (LinearMap.ext fun u => Finsupp.ext fun m =>
      Bfun.inl_fst_add i j X ((show ℕ →₀ (Bfun i j X).carrier from u) m))

/-- The comparison map `(Bfun i j X)[y] → Bfun i j (X[y])` is a degree-preserving bimodule
map. -/
theorem extendBfunHom_isBimodHom :
    IsBimodHom (Bfun i j X).extend (Bfun i.castSucc j.castSucc X.extend) 0 0
      (extendBfunHom i j X) where
  xl p u := by
    induction p using Fin.lastCases with
    | last =>
      refine Bfun.ext ?_ ?_
      · rw [Bfun.fst_xl, eps_castSucc_last, zero_smul, add_zero, fst_extendBfunHom,
          fst_extendBfunHom, extend_xl_last, extend_xl_last]
        exact (mulVar_mapRange Bfun.fst u).symm
      · rw [Bfun.snd_xl, eps_castSucc_last, zero_smul, add_zero, snd_extendBfunHom,
          snd_extendBfunHom, extend_xl_last, extend_xl_last]
        exact (mulVar_mapRange Bfun.snd u).symm
    | cast p =>
      refine Bfun.ext ?_ ?_
      · rw [Bfun.fst_xl, eps_castSucc_castSucc, fst_extendBfunHom, fst_extendBfunHom,
          snd_extendBfunHom]
        simp only [extend_xl_castSucc]
        exact Finsupp.ext fun m =>
          Bfun.fst_xl p ((show ℕ →₀ (Bfun i j X).carrier from u) m)
      · rw [Bfun.snd_xl, eps_castSucc_castSucc, fst_extendBfunHom, snd_extendBfunHom,
          snd_extendBfunHom]
        simp only [extend_xl_castSucc]
        exact Finsupp.ext fun m =>
          Bfun.snd_xl p ((show ℕ →₀ (Bfun i j X).carrier from u) m)
  xr p u := by
    induction p using Fin.lastCases with
    | last =>
      refine Bfun.ext ?_ ?_
      · rw [Bfun.fst_xr, fst_extendBfunHom, fst_extendBfunHom, extend_xr_last, extend_xr_last]
        exact (mulVar_mapRange Bfun.fst u).symm
      · rw [Bfun.snd_xr, snd_extendBfunHom, snd_extendBfunHom, extend_xr_last, extend_xr_last]
        exact (mulVar_mapRange Bfun.snd u).symm
    | cast p =>
      refine Bfun.ext ?_ ?_
      · rw [Bfun.fst_xr, fst_extendBfunHom, fst_extendBfunHom]
        simp only [extend_xr_castSucc]
        exact Finsupp.ext fun m =>
          Bfun.fst_xr p ((show ℕ →₀ (Bfun i j X).carrier from u) m)
      · rw [Bfun.snd_xr, snd_extendBfunHom, snd_extendBfunHom]
        simp only [extend_xr_castSucc]
        exact Finsupp.ext fun m =>
          Bfun.snd_xr p ((show ℕ →₀ (Bfun i j X).carrier from u) m)
  mem a b u hu := by
    rw [add_zero, add_zero, Bfun.mem_piece_iff, fst_extendBfunHom, snd_extendBfunHom]
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have h := ((Bfun.mem_piece_iff _ _ _).mp (hu m)).1
      rwa [show a - 2 * (m : ℤ) + 1 = a + 1 - 2 * m from sub_add_eq_add_sub _ _ _] at h
    · have h := ((Bfun.mem_piece_iff _ _ _).mp (hu m)).2
      rwa [show a - 2 * (m : ℤ) - 1 = a - 1 - 2 * m from sub_right_comm _ _ _] at h

/-- The comparison map `(Bfun i j X)[y] → Bfun i j (X[y])` commutes with the differentials. -/
theorem extendBfunHom_d (u : (Bfun i j X).extend.carrier) :
    extendBfunHom i j X ((Bfun i j X).extend.d u) =
      (Bfun i.castSucc j.castSucc X.extend).d (extendBfunHom i j X u) := by
  refine Bfun.ext ?_ ?_
  · rw [Bfun.fst_d, fst_extendBfunHom, fst_extendBfunHom]
    exact Finsupp.ext fun m => Bfun.fst_d ((show ℕ →₀ (Bfun i j X).carrier from u) m)
  · rw [Bfun.snd_d, snd_extendBfunHom, snd_extendBfunHom]
    exact Finsupp.ext fun m => Bfun.snd_d ((show ℕ →₀ (Bfun i j X).carrier from u) m)

/-- Adding a variable commutes with the model of the tensor product with the Bott–Samelson
bimodule of two old strands. -/
theorem HtpyEquiv.extend_Bfun :
    HtpyEquiv (Bfun i j X).extend (Bfun i.castSucc j.castSucc X.extend) :=
  ⟨HtpyData.ofEquiv' (extendBfunEquiv i j X) (extendBfunHom_isBimodHom i j X)
    (extendBfunHom_d i j X)⟩

end Model

end BimoduleComplex

open BimoduleComplex

/-- If the Bott–Samelson bimodule of a crossing kills a complex, the Bott–Samelson bimodule of
the same crossing on one more strand kills the complex with a variable added. -/
theorem contractible_soergel_tensor_extend {k : Type} [CommRing k] {n : ℕ} (i : Fin (n - 1))
    {K : BimoduleComplex k n} (h : Contractible ((soergel k n i).tensor K)) :
    Contractible ((soergel k (n + 1) ⟨i.val, by omega⟩).tensor K.extend) :=
  Contractible.of_htpyEquiv (htpyEquiv_Bfun_soergel_tensor _ K.extend)
    (Contractible.of_htpyEquiv (HtpyEquiv.extend_Bfun (lo n i) (hi n i) K)
      (Contractible.of_htpyEquiv (htpyEquiv_Bfun_soergel_tensor i K).symm h).extend)

end Soergel
