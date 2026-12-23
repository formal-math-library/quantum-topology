import Canon.Lemmas.Subfactor.SectorModel.Extension

/-!
# The bimodule functor of the algebraic model of a subfactor

Let `S` be an algebraic model of a subfactor (`Subfactor.SectorModel`), realised by tracial data
`T` through a star-isomorphism `π` of `R₀` onto the algebra of `T` that carries the trace, and
let `N ≤ R` be the von Neumann algebras of the model. The functor of the model to the sectors of
the dense algebra `N₀` extends to a monoidal functor to the sectors of `N`, seen as a subalgebra
of `R`, and the bimodules of these sectors give a monoidal functor from the category of the model
to the bimodules over `N`.

Instance search on the subalgebra `N` of `R` needs nested instance problems to be solved during
unification; the files that work with it raise `maxSynthPendingDepth`.

## Main definitions

* `Subfactor.SectorModel.extension`: the extension data of the sector functor to `N`.
* `Subfactor.SectorModel.bimFunctor`: the bimodule functor of the model; it is monoidal,
  additive and linear.

## Main statements

* `Subfactor.SectorModel.extension_tendsto`: the extended sectors are continuous at the trace
  vector.
* `Subfactor.SectorModel.bimFunctor_faithful`: the bimodule functor is faithful when the trace
  is faithful.
-/

universe w v₁ u₁ v v'

open CategoryTheory MonoidalCategory Matrix
open Filter Topology

namespace Subfactor

namespace SectorModel

set_option maxSynthPendingDepth 3

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a] {dim : D → ℝ} (S : SectorModel.{v₁, u₁, v, v'} D a dim)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : TracialData K) (π : S.R₀ ≃⋆ₐ[ℂ] T.alg)

/-! ### The sector functor and the bimodule functor on `N` -/

/-- Every operator of `N` is the operator of an element of the subalgebra `N` of `R`. -/
theorem exists_opHom_eq {x : T.Space →L[ℂ] T.Space} (hx : x ∈ S.vnN T π) :
    ∃ y : S.algN T π, S.opHom T π y = x :=
  ⟨S.ofMem T π x hx, S.opHom_ofMem T π x hx⟩

/-- The extension data of the sector functor of the model to the closure `N`, as a subalgebra of
`R`: the extended homomorphisms are the continuous extensions of the sectors of the objects. -/
noncomputable def extension (hπ : ∀ x, T.tr (π x) = S.τ x) :
    Sect.Extension (N := S.algN T π) S.Φ (S.clHom T π) :=
  S.extensionOf T π (A := S.algN T π) (S.opHom T π) hπ (S.opHom_injective T π)
    (S.opHom_mem_vnN T π) (fun _ hx => S.exists_opHom_eq T π hx) (S.clHom T π)
    (S.opHom_clHom T π)

/-- The operators of the entries of the extended sectors. -/
theorem extension_ext_map_opHom (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) (y : S.algN T π) :
    ((S.extension T π hπ).ext c y).map (S.opHom T π) = S.extFun T π hπ c (S.opHom T π y) :=
  S.extOf_map T π (S.opHom T π) hπ (S.opHom_injective T π) (S.opHom_mem_vnN T π)
    (fun _ hx => S.exists_opHom_eq T π hx) c y

/-- The extended sectors respect adjoints: if the operator of `y'` is the adjoint of the operator
of `y`, then the matrix of operators of the extended sector at `y'` is the conjugate transpose of
that at `y`. -/
theorem extension_ext_star (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) (y y' : S.algN T π)
    (hy : S.opHom T π y' = star (S.opHom T π y)) (j l : (S.Φ.obj c).J) :
    S.opHom T π ((S.extension T π hπ).ext c y' j l) =
      star (S.opHom T π ((S.extension T π hπ).ext c y l j)) := by
  have h1 : S.opHom T π ((S.extension T π hπ).ext c y' j l) =
      S.extFun T π hπ c (S.opHom T π y') j l :=
    congrFun (congrFun (S.extension_ext_map_opHom T π hπ c y') j) l
  have h2 : S.opHom T π ((S.extension T π hπ).ext c y l j) =
      S.extFun T π hπ c (S.opHom T π y) l j :=
    congrFun (congrFun (S.extension_ext_map_opHom T π hπ c y) l) j
  have h3 : S.extFun T π hπ c (star (S.opHom T π y)) j l =
      star (S.extFun T π hπ c (S.opHom T π y) l j) :=
    congrFun (congrFun (S.extFun_star T π hπ c (S.opHom_mem_vnN T π y)) j) l
  exact h1.trans ((congrArg (fun x => S.extFun T π hπ c x j l) hy).trans
    (h3.trans (congrArg star h2.symm)))

/-- Continuity of the extended sectors at the trace vector: if the vectors of `b n ∈ N₀`
converge to `y Ω` for an element `y` of `N`, then the vectors of the entries of the sector of an
object at `b n` converge to the vectors of the entries of the extended sector at `y`. -/
theorem extension_tendsto (hπ : ∀ x, T.tr (π x) = S.τ x) (c : D) (y : S.algN T π)
    (b : ℕ → S.N₀)
    (hb : Tendsto (fun n => T.vec (π (S.ι (b n)))) atTop
      (𝓝 (((y : (T.subAlg ⊤).toSubalgebra) : T.Space →L[ℂ] T.Space) T.Ω)))
    (j l : (S.Φ.obj c).J) :
    Tendsto (fun n => T.vec (π (S.ι ((S.Φ.obj c).toFun (b n) j l)))) atTop
      (𝓝 ((((S.extension T π hπ).ext c y j l : (T.subAlg ⊤).toSubalgebra) :
        T.Space →L[ℂ] T.Space) T.Ω)) :=
  S.tendsto_vec_extOf T π (S.opHom T π) hπ (S.opHom_injective T π) (S.opHom_mem_vnN T π)
    (fun _ hx => S.exists_opHom_eq T π hx) c y b hb j l

/-- The bimodule functor of the model: an object goes to the bimodule over `N` of its extended
sector. -/
noncomputable def bimFunctor (hπ : ∀ x, T.tr (π x) = S.τ x) : D ⥤ BimodCatB ℂ (S.algN T π) :=
  (S.extension T π hπ).functor ⋙ Sect.bim

/-- The functor `S.bimFunctor T π hπ` is monoidal. -/
noncomputable instance (hπ : ∀ x, T.tr (π x) = S.τ x) : (S.bimFunctor T π hπ).Monoidal :=
  (inferInstance : ((S.extension T π hπ).functor ⋙ Sect.bim).Monoidal)

/-- The functor `S.bimFunctor T π hπ` is additive. -/
instance (hπ : ∀ x, T.tr (π x) = S.τ x) : (S.bimFunctor T π hπ).Additive :=
  (inferInstance : ((S.extension T π hπ).functor ⋙ Sect.bim).Additive)

/-- The functor `S.bimFunctor T π hπ` is linear over `ℂ`. -/
instance (hπ : ∀ x, T.tr (π x) = S.τ x) : (S.bimFunctor T π hπ).Linear ℂ :=
  (inferInstance : ((S.extension T π hπ).functor ⋙ Sect.bim).Linear ℂ)

/-- The bimodule functor of the model is faithful when the trace of the data is faithful. -/
theorem bimFunctor_faithful (hπ : ∀ x, T.tr (π x) = S.τ x)
    (hfaith : ∀ x : T.alg, T.tr (star x * x) = 0 → x = 0) :
    (S.bimFunctor T π hπ).Faithful :=
  have : (S.extension T π hπ).functor.Faithful :=
    (S.extension T π hπ).functor_faithful (S.clHom_injective T π hfaith)
  Functor.Faithful.comp _ _

end SectorModel



end Subfactor
