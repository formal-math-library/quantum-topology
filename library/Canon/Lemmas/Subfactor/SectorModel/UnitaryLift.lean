import Canon.Lemmas.Sector.ExtendStar
import Canon.Lemmas.Subfactor.SectorModel.BimFunctor
import Canon.Lemmas.Subfactor.SectorModel.Dagger
import Canon.Lemmas.Subfactor.UnitaryLift
import Canon.Subfactor.UnitaryBimodFunctor

/-!
# The bimodule functor of the model of a subfactor is unitary

Let `S` be an algebraic model of a subfactor (`Subfactor.SectorModel`) for a fusion category `D`
with a dagger, realised on the Hilbert space of tracial data `T`, with the small factor `N` and
the large factor `R`. The involution of `N`, as a subalgebra of `R`, is the adjoint of operators.
The homomorphism of `N₀` into `N` commutes with the involutions, and the extended sectors of `N`
are star sectors. When the functor of `S` to the sectors of `N₀` is compatible with the dagger
(`Subfactor.SectorCore.IsDagger`), the inner products of the bimodules of the extended sectors
form a unitary lift of the bimodule functor of the model.

## Main results

* `Subfactor.Sect.Extension.nonempty_unitaryLift`: the bimodule functor of an extension into star
  sectors of a functor into sectors that is unitary in the sense of matrices has a unitary lift.
* `Subfactor.SectorModel.clHom_star`: the homomorphism of `N₀` into `N` commutes with the
  involutions.
* `Subfactor.SectorModel.isStar_extension_obj`: the extended sectors are star sectors.
* `Subfactor.SectorModel.nonempty_unitaryLift_bimFunctor`: the bimodule functor of the model has
  a unitary lift.
-/

universe w u u' v₁ u₁ v v'

open CategoryTheory MonoidalCategory Matrix

namespace Subfactor

/-- **The bimodule functor of an extension of a unitary functor into sectors is unitary.** Let
`Φ` be a monoidal functor into the sectors of `N₀` for which the matrix of the dagger of a
morphism is the conjugate transpose of its matrix and the matrices of the inverses of the
tensorator and of the unit morphism are the conjugate transposes of their matrices. For an
extension of `Φ` into star sectors of `N`, along a homomorphism that commutes with the
involutions, the inner products of the bimodules of the extended sectors form a unitary lift of
the composition of the extended functor with the bimodule functor of sectors. -/
theorem Sect.Extension.nonempty_unitaryLift {N₀ : Type u} [Ring N₀] [Algebra ℂ N₀] [StarRing N₀]
    {N : Type u'} [Ring N] [Algebra ℂ N] [StarRing N] {D : Type u₁} [Category.{v₁} D]
    [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [TensorCat.DaggerCategory D]
    {Φ : D ⥤ Sect ℂ N₀} [Φ.Monoidal] {j : N₀ →ₐ[ℂ] N} (E : Sect.Extension Φ j)
    (hj : ∀ x, j (star x) = star (j x)) (hstar : ∀ c, (E.functor.obj c).IsStar)
    (hmap : ∀ {c d : D} (g : c ⟶ d),
      (Φ.map (TensorCat.DaggerCategory.dagger g)).mat = ((Φ.map g).mat)ᴴ)
    (hδ : ∀ c d : D,
      (Functor.OplaxMonoidal.δ Φ c d).mat = ((Functor.LaxMonoidal.μ Φ c d).mat)ᴴ)
    (hη : (Functor.OplaxMonoidal.η Φ).mat = ((Functor.LaxMonoidal.ε Φ).mat)ᴴ) :
    Nonempty (UnitaryLift (E.functor ⋙ Sect.bim (k := ℂ) (N := N))) :=
  ⟨{ form := fun c => (E.functor.obj c).form (hstar c)
     map_dagger := fun {c d} g y x => by
        rw [← E.adjoint_functor_comp_bim_map hstar hj (hmap g)]
        exact BimodPairing.adjoint_apply_left _ _ _ y x
     μ_isometry := E.form_functor_comp_bim_μ hstar hj hδ
     ε_isometry := E.form_functor_comp_bim_ε hstar hj hη }⟩

namespace SectorModel

set_option maxSynthPendingDepth 3

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a] {dim : D → ℝ} (S : SectorModel.{v₁, u₁, v, v'} D a dim)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : TracialData K) (π : S.R₀ ≃⋆ₐ[ℂ] T.alg)

/-- The homomorphism of `N₀` into `N` commutes with the involutions, the involution of `N`
being the adjoint of operators. -/
theorem clHom_star (x : S.N₀) :
    S.clHom T π (star x) = (comapStarRing (S.vnN T π) (T.subAlg ⊤)).star (S.clHom T π x) :=
  S.opHom_injective T π <| by
    show S.opHom T π (S.clHom T π (star x)) = star (S.opHom T π (S.clHom T π x))
    rw [opHom_clHom, opHom_clHom, map_star, map_star, TracialData.rep_star]

/-- The extended sectors of the model are star sectors of `N`, for the adjoint of operators. -/
theorem isStar_extension_obj (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) :
    @Sect.IsStar (S.algN T π) _ _ (comapStarRing (S.vnN T π) (T.subAlg ⊤))
      ((S.extension T π hπ).functor.obj c) :=
  fun y => Matrix.ext fun j l => S.opHom_injective T π
    (S.extension_ext_star T π hπ c y ((comapStarRing (S.vnN T π) (T.subAlg ⊤)).star y) rfl j l)

/-- **The bimodule functor of the model is unitary.** When the functor of the model to the
sectors of `N₀` is compatible with the dagger of `D`, the inner products of the bimodules of the
extended sectors form a unitary lift of the bimodule functor of the model, for the adjoint of
operators as the involution of `N`. -/
theorem nonempty_unitaryLift_bimFunctor [TensorCat.DaggerCategory D]
    (hπ : ∀ x, T.tr (π x) = S.τ x) (hS : S.toSectorCore.IsDagger) :
    Nonempty (@UnitaryLift D _ _ _ _ _ (S.algN T π) _ _
      (comapStarRing (S.vnN T π) (T.subAlg ⊤)) (S.bimFunctor T π hπ) _) :=
  @Sect.Extension.nonempty_unitaryLift _ _ _ _ (S.algN T π) _ _
    (comapStarRing (S.vnN T π) (T.subAlg ⊤)) D _ _ _ _ _ _ _ _ (S.extension T π hπ)
    (S.clHom_star T π) (S.isStar_extension_obj T π hπ) hS.map_dagger_mat hS.δ_mat hS.η_mat

end SectorModel

end Subfactor
