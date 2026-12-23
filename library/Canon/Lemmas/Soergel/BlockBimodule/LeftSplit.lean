import Canon.Lemmas.Soergel.BlockBimodule.Absorption
import Canon.Lemmas.Soergel.BlockBimodule.FactorsThrough
import Canon.Lemmas.Soergel.Symmetrizer.BfunAdjunction
import Canon.Lemmas.Soergel.Symmetrizer.Invertible

/-!
# `B_i ⊗ X` splits into two shifts of a complex with a descent

For a descent `D` of `X` along the transposition of a crossing, the identity of `B_i ⊗ X` is the
sum of the composite of the multiplication with the section attached to `D`, and of minus the
composite of the map attached to `D` with the inclusion of the twisted copy
(`Soergel.BimoduleComplex.IsDescent.factorsThrough_soergel_tensor`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

namespace IsDescent

variable {i j : Fin n} {X : BimoduleComplex k n} {D : X.carrier →ₗ[k] X.carrier}

/-- A descent is linear over the polynomials that are symmetric in the two variables. -/
theorem isSymHom (h : IsDescent i j X D) (hij : i ≠ j) : IsSymHom i j X X (-2) 0 D where
  xr := h.isRHom.xr
  xl_of_ne _ hi hj w := h.xl_of_ne hi hj w
  xl_add w := by
    rw [h.xl_left hij, h.xl_right hij]
    abel
  xl_mul w := by
    rw [h.xl_left hij, h.xl_right hij, map_sub, X.xl_comm_apply j i]
    abel
  mem := h.isRHom.mem

/-- The involution of a descent is linear over the polynomials that are symmetric in the two
variables. -/
theorem isSymHom_untwist (h : IsDescent i j X D) (hij : i ≠ j) :
    IsSymHom i j X X 0 0 (untwist i j D) where
  xr := h.untwist_isRHom.xr
  xl_of_ne _ hi hj w := h.untwist_xl_of_ne hi hj w
  xl_add w := by
    rw [h.untwist_xl_left hij, h.untwist_xl_right hij, add_comm]
  xl_mul w := by
    rw [h.untwist_xl_left hij, h.untwist_xl_right hij, X.xl_comm_apply j i]
  mem := h.untwist_isRHom.mem

/-- The model `Bfun i j X` of `B ⊗ X` factors through `X`. -/
theorem factorsThrough_Bfun (h : IsDescent i j X D) (hij : i ≠ j) :
    FactorsThrough (Bfun i j X) X := by
  have hid : IsSymHom i j X X 0 0 LinearMap.id :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun p q w hw => by
      rwa [add_zero, add_zero]⟩
  have hπ : IsChainMap (Bfun i j X) X 1 0 (Bfun.homOut i j LinearMap.id) :=
    IsChainMap.of_comm ((hid.isBimodHom_homOut hij).congr_deg (by norm_num) rfl) fun u => by
      simp only [Bfun.homOut_apply, LinearMap.id_coe, id_eq, Bfun.fst_d, Bfun.snd_d, map_add,
        X.d_xl_apply]
  have hρ : IsChainMap (Bfun i j X) X (-1) 0 (Bfun.homOut i j D) :=
    IsChainMap.of_comm (((h.isSymHom hij).isBimodHom_homOut hij).congr_deg (by norm_num) rfl)
      fun u => by
      simp only [Bfun.homOut_apply, Bfun.fst_d, Bfun.snd_d, map_add, X.d_xl_apply, h.d]
  have hδ₁ : IsChainMap X (Bfun i j X) (-1) 0 (Bfun.homIn i j D) :=
    IsChainMap.of_comm (((h.isSymHom hij).isBimodHom_homIn hij).congr_deg (by norm_num) rfl)
      fun w => by
      refine Bfun.ext ?_ ?_
      · simp only [Bfun.fst_homIn, Bfun.fst_d, ← X.d_xl_apply, h.d, map_neg]
      · simp only [Bfun.snd_homIn, Bfun.snd_d, h.d]
  have hδ₂ : IsChainMap X (Bfun i j X) 1 0 (Bfun.homIn i j (untwist i j D)) :=
    IsChainMap.of_comm (((h.isSymHom_untwist hij).isBimodHom_homIn hij).congr_deg (by norm_num)
      rfl) fun w => by
      refine Bfun.ext ?_ ?_
      · simp only [Bfun.fst_homIn, Bfun.fst_d, ← X.d_xl_apply, h.untwist_d, map_neg]
      · simp only [Bfun.snd_homIn, Bfun.snd_d, h.untwist_d]
  have key : Bfun.homIn i j D ∘ₗ Bfun.homOut i j LinearMap.id -
      Bfun.homIn i j (untwist i j D) ∘ₗ Bfun.homOut i j D = LinearMap.id := by
    refine LinearMap.ext fun u => Bfun.ext ?_ ?_
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, Bfun.fst_homIn,
        Bfun.homOut_apply, LinearMap.id_coe, id_eq, map_add, h.xl_left hij, h.xl_right hij,
        h.untwist_xl_right hij, untwist_apply, h.sq, map_zero, X.xl_comm_apply j i]
      abel
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, Bfun.snd_homIn,
        Bfun.homOut_apply, LinearMap.id_coe, id_eq, map_add, h.xl_left hij, untwist_apply, h.sq,
        map_zero]
      abel
  have hmem := sub_mem
    (comp_mem_factoredMaps (M := Bfun i j X) (N := X) (add_neg_cancel (1 : ℤ)) hπ hδ₁)
    (comp_mem_factoredMaps (M := Bfun i j X) (N := X) (neg_add_cancel (1 : ℤ)) hρ hδ₂)
  rwa [key] at hmem

/-- For a descent of `X` along the transposition of a crossing, `B_i ⊗ X` factors through
`X`. -/
theorem factorsThrough_soergel_tensor {i : Fin (n - 1)}
    (h : IsDescent (lo n i) (hi n i) X D) : FactorsThrough ((soergel k n i).tensor X) X :=
  (FactorsThrough.of_htpyEquiv (htpyEquiv_Bfun_soergel_tensor i X).symm).trans
    (h.factorsThrough_Bfun (lo_ne_hi n i))

end IsDescent

end BimoduleComplex

end Soergel
