import Canon.Lemmas.Subfactor.SectorModel.Model
import Canon.Lemmas.VonNeumann.TracialAF.Compactness

/-!
# The closure of the algebraic model of a subfactor

Let `S` be an algebraic model of a subfactor (`Subfactor.SectorModel`), with dense algebras
`N₀ → R₀`, and let the large algebra `R₀` be realised as the algebra of the data `T` of a
Gelfand–Naimark–Segal construction of a tracial state, by a star-isomorphism `π`. The large
factor of the model is the von Neumann algebra `T.subAlg ⊤` of the whole algebra, and the small
one is the von Neumann algebra of the image of `N₀`.

## Main definitions

* `Subfactor.SectorModel.dense`: the image of `N₀` in the algebra of `T`.
* `Subfactor.SectorModel.vnN`: the von Neumann algebra `N` of the image of `N₀`.
* `Subfactor.SectorModel.algN`: `N` as a subalgebra of the algebra `R = T.subAlg ⊤`, the base
  ring of the bimodules of the subfactor.
* `Subfactor.SectorModel.clHom`: the homomorphism of `N₀` into `N`.
-/

universe w v₁ u₁ v v'

open CategoryTheory MonoidalCategory

namespace Subfactor

namespace SectorModel

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a] {dim : D → ℝ} (S : SectorModel.{v₁, u₁, v, v'} D a dim)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : TracialData K) (π : S.R₀ ≃⋆ₐ[ℂ] T.alg)

/-- The dense algebra of `N` inside the algebra of the tracial data: the image of `N₀`. -/
noncomputable def dense : StarSubalgebra ℂ T.alg :=
  ((π : S.R₀ →⋆ₐ[ℂ] T.alg).comp S.ι).range

variable {S T π} in
/-- The elements of the dense algebra of `N` are the images of the elements of `N₀`. -/
theorem mem_dense_iff {b : T.alg} : b ∈ S.dense T π ↔ ∃ x : S.N₀, π (S.ι x) = b :=
  Iff.rfl

/-- The image of an element of `N₀` lies in the dense algebra of `N`. -/
theorem apply_mem_dense (x : S.N₀) : π (S.ι x) ∈ S.dense T π :=
  ⟨x, rfl⟩

/-- The von Neumann algebra `N` of the model: the von Neumann algebra of the image of `N₀`. -/
noncomputable def vnN : VonNeumannAlgebra T.Space :=
  T.subAlg (S.dense T π)

/-- The operator of an element of `N₀` lies in `N`. -/
theorem rep_apply_mem_vnN (x : S.N₀) : T.rep (π (S.ι x)) ∈ S.vnN T π :=
  TracialData.rep_mem_subAlg (S.apply_mem_dense T π x)

/-- `N` as a subalgebra of the algebra `R = T.subAlg ⊤`: the base ring of the bimodules of the
subfactor `N ≤ R`. -/
noncomputable abbrev algN : Subalgebra ℂ (T.subAlg ⊤).toSubalgebra :=
  Subalgebra.comap (T.subAlg ⊤).toSubalgebra.val (S.vnN T π).toSubalgebra

/-- The homomorphism of the dense algebra `N₀` into `N`: an element goes to the operator of its
image in the algebra of the tracial data. -/
noncomputable def clHom : S.N₀ →ₐ[ℂ] S.algN T π :=
  ((((T.repHom.toAlgHom.comp (π : S.R₀ →⋆ₐ[ℂ] T.alg).toAlgHom).comp S.ι.toAlgHom).codRestrict
    (T.subAlg ⊤).toSubalgebra fun x => TracialData.rep_mem_subAlg (b := π (S.ι x))
      (B := ⊤) trivial).codRestrict (S.algN T π) fun x => S.rep_apply_mem_vnN T π x)

/-- `N` is contained in `R`, the von Neumann algebra of the whole algebra. -/
theorem vnN_le_vnR : S.vnN T π ≤ T.subAlg ⊤ :=
  TracialData.subAlg_mono le_top

/-- The operator of an element of the subalgebra `N` of `R`, as a homomorphism of algebras. -/
noncomputable def opHom : S.algN T π →ₐ[ℂ] (T.Space →L[ℂ] T.Space) :=
  (T.subAlg ⊤).toSubalgebra.val.comp (S.algN T π).val

/-- An element of the subalgebra `N` of `R` is determined by its operator. -/
theorem opHom_injective : Function.Injective (S.opHom T π) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

/-- The operator of an element of the subalgebra `N` of `R` lies in `N`. -/
theorem opHom_mem_vnN (y : S.algN T π) : S.opHom T π y ∈ S.vnN T π :=
  y.2

/-- The operator of the image of an element of `N₀` in `N`. -/
theorem opHom_clHom (x : S.N₀) : S.opHom T π (S.clHom T π x) = T.rep (π (S.ι x)) :=
  rfl

/-- An operator of `N`, as an element of the subalgebra `N` of `R`. -/
noncomputable def ofMem (x : T.Space →L[ℂ] T.Space) (hx : x ∈ S.vnN T π) : S.algN T π :=
  ⟨⟨x, S.vnN_le_vnR T π hx⟩, hx⟩

/-- The operator of `Subfactor.SectorModel.ofMem`. -/
theorem opHom_ofMem (x : T.Space →L[ℂ] T.Space) (hx : x ∈ S.vnN T π) :
    S.opHom T π (S.ofMem T π x hx) = x :=
  rfl

/-- If the trace of the data is faithful, the homomorphism of `N₀` into `N` is injective. -/
theorem clHom_injective (hfaith : ∀ x : T.alg, T.tr (star x * x) = 0 → x = 0) :
    Function.Injective (S.clHom T π) := by
  intro x y h
  have h1 : T.rep (π (S.ι x)) = T.rep (π (S.ι y)) := congrArg (S.opHom T π) h
  have h2 : T.vec (π (S.ι x)) = T.vec (π (S.ι y)) := by rw [← T.rep_Ω, h1, T.rep_Ω]
  exact S.ι_injective (π.injective (TracialData.vec_injective hfaith h2))

end SectorModel

end Subfactor
