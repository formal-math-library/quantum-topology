/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Sector.Extend
import Canon.Lemmas.Sector.Star

/-!
# Extended functors into star sectors are unitary

Let `Φ : D ⥤ Sect ℂ N₀` be a functor into the sectors of an algebra with an involution and `E` an
extension of `Φ` along a homomorphism `j : N₀ → N` that commutes with the involutions, such that
every extended sector is a star sector. The matrices of the extended functor are those of `Φ`
with entries mapped through `j`, so a conjugate transpose relation between two matrices of `Φ`
persists. Consequently the composite of the extended functor with the bimodule functor of
sectors is unitary for the inner products of the bimodules of star sectors: if the matrix of
`Φ g'` is the conjugate transpose of that of `Φ g`, the map of bimodules of `g'` is the adjoint
of that of `g`; and if the matrices of the inverses of the tensorator and of the unit of `Φ` are
the conjugate transposes of those of the tensorator and the unit, then the tensorator and the
unit of the composite preserve the inner products.

## Main results

* `Subfactor.Sect.Extension.functor_map_mat_conjTranspose`: conjugate transposes of matrices
  persist in the extended functor.
* `Subfactor.Sect.Extension.adjoint_functor_comp_bim_map`: adjoints of the maps of bimodules.
* `Subfactor.Sect.Extension.form_functor_comp_bim_μ`,
  `Subfactor.Sect.Extension.form_functor_comp_bim_ε`: the tensorator and the unit of the
  composite with the bimodule functor preserve the inner products.
-/

universe u u' v₁ u₁

open CategoryTheory MonoidalCategory Matrix

namespace Subfactor

namespace Sect

namespace Extension

variable {N₀ : Type u} [Ring N₀] [Algebra ℂ N₀] [StarRing N₀] {N : Type u'} [Ring N]
  [Algebra ℂ N] [StarRing N] {D : Type u₁} [Category.{v₁} D] {Φ : D ⥤ Sect ℂ N₀}
  {j : N₀ →ₐ[ℂ] N} (E : Sect.Extension Φ j)

/-- If the matrix of `Φ g'` is the conjugate transpose of the matrix of `Φ g` and `j` commutes
with the involutions, the same holds for the extended functor. -/
theorem functor_map_mat_conjTranspose (hj : ∀ x, j (star x) = star (j x)) {c d : D}
    {g : c ⟶ d} {g' : d ⟶ c} (h : (Φ.map g').mat = (Φ.map g).matᴴ) :
    (E.functor.map g').mat = (E.functor.map g).matᴴ := by
  rw [functor_map_mat, functor_map_mat, h]
  exact conjTranspose_map j hj

variable (hstar : ∀ c, (E.functor.obj c).IsStar)

include hstar in
/-- If the matrix of `Φ g'` is the conjugate transpose of the matrix of `Φ g`, the image of `g'`
under the extended functor is the conjugate transpose of the image of `g`. -/
theorem functor_map_conjTranspose (hj : ∀ x, j (star x) = star (j x)) {c d : D} {g : c ⟶ d}
    {g' : d ⟶ c} (h : (Φ.map g').mat = (Φ.map g).matᴴ) :
    (E.functor.map g).conjTranspose (hstar c) (hstar d) = E.functor.map g' :=
  hom_ext (E.functor_map_mat_conjTranspose hj h).symm

/-- If the matrix of `Φ g'` is the conjugate transpose of the matrix of `Φ g`, the map of
bimodules of `g'` is the adjoint of the map of bimodules of `g`, for the inner products of the
bimodules of the extended star sectors. -/
theorem adjoint_functor_comp_bim_map (hj : ∀ x, j (star x) = star (j x)) {c d : D} {g : c ⟶ d}
    {g' : d ⟶ c} (h : (Φ.map g').mat = (Φ.map g).matᴴ) :
    BimodPairing.adjoint ((E.functor.obj c).form (hstar c)) ((E.functor.obj d).form (hstar d))
        ((E.functor ⋙ Sect.bim).map g) =
      (E.functor ⋙ Sect.bim).map g' := by
  rw [Functor.comp_map, Functor.comp_map, adjoint_bim_map (hstar c) (hstar d),
    E.functor_map_conjTranspose hstar hj h]

section Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable [MonoidalCategory D] [Φ.Monoidal]

omit [StarRing N₀] [StarRing N] in
/-- The matrix of the inverse of the unit morphism of the extended functor. -/
theorem functor_η_mat : (η E.functor).mat = ((η Φ).mat).map j :=
  rfl

omit [StarRing N₀] [StarRing N] in
/-- The matrix of the inverse of the tensorator of the extended functor. -/
theorem functor_δ_mat (c d : D) : (δ E.functor c d).mat = ((δ Φ c d).mat).map j :=
  rfl

include hstar in
/-- If the matrices of the inverses of the tensorator of `Φ` are the conjugate transposes of
those of the tensorator, the tensorator of the composite of the extended functor with the
bimodule functor preserves the inner products. -/
theorem form_functor_comp_bim_μ (hj : ∀ x, j (star x) = star (j x))
    (hδ : ∀ c d, (δ Φ c d).mat = (μ Φ c d).matᴴ) (c d : D)
    (s t : bimodTensor (E.functor.obj c).bimod (E.functor.obj d).bimod) :
    (E.functor.obj (c ⊗ d)).form (hstar (c ⊗ d)) ((μ (E.functor ⋙ Sect.bim) c d).hom s)
        ((μ (E.functor ⋙ Sect.bim) c d).hom t) =
      BimodPairing.tensor ((E.functor.obj c).form (hstar c)) ((E.functor.obj d).form (hstar d))
        s t := by
  have hXY : (E.functor.obj c ⊗ E.functor.obj d).IsStar := (hstar c).tensorObj (hstar d)
  have hmat : (δ E.functor c d).mat = (μ E.functor c d).matᴴ := by
    rw [functor_δ_mat, functor_μ_mat, hδ]
    exact conjTranspose_map j hj
  have hct : (μ E.functor c d).conjTranspose hXY (hstar (c ⊗ d)) = δ E.functor c d :=
    hom_ext hmat.symm
  have hiso : μ E.functor c d ≫ (μ E.functor c d).conjTranspose hXY (hstar (c ⊗ d)) = 𝟙 _ := by
    rw [hct]
    exact Functor.Monoidal.μ_δ E.functor c d
  rw [← form_bim_μ (hstar c) (hstar d) s t,
    ← form_map_of_comp_conjTranspose hXY (hstar (c ⊗ d)) (μ E.functor c d) hiso]
  rfl

include hstar in
/-- If the matrix of the inverse of the unit morphism of `Φ` is the conjugate transpose of that
of the unit morphism, the unit morphism of the composite of the extended functor with the
bimodule functor preserves the inner products. -/
theorem form_functor_comp_bim_ε (hj : ∀ x, j (star x) = star (j x))
    (hη : (η Φ).mat = (ε Φ).matᴴ) (a b : regularBimod ℂ N) :
    (E.functor.obj (𝟙_ D)).form (hstar (𝟙_ D)) ((ε (E.functor ⋙ Sect.bim)).hom a)
        ((ε (E.functor ⋙ Sect.bim)).hom b) =
      BimodPairing.unit N a b := by
  have hmat : (η E.functor).mat = (ε E.functor).matᴴ := by
    rw [functor_η_mat, functor_ε_mat, hη]
    exact conjTranspose_map j hj
  have hct : (ε E.functor).conjTranspose isStar_tensorUnit (hstar (𝟙_ D)) = η E.functor :=
    hom_ext hmat.symm
  have hiso : ε E.functor ≫ (ε E.functor).conjTranspose isStar_tensorUnit (hstar (𝟙_ D)) =
      𝟙 _ := by
    rw [hct]
    exact Functor.Monoidal.ε_η E.functor
  rw [← form_bim_ε a b,
    ← form_map_of_comp_conjTranspose isStar_tensorUnit (hstar (𝟙_ D)) (ε E.functor) hiso]
  rfl

end Monoidal

end Extension

end Sect

end Subfactor
