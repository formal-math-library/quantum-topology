import Canon.Lemmas.Soergel.Rasmussen.Tower
import Canon.Lemmas.Soergel.ExtendSoergel

/-!
# Towers of Bott–Samelson functors and the added variable

Adding a variable to a complex of graded bimodules commutes with the towers of Bott–Samelson
functors of the old braid generators: for a list `u` of generators of the braid group on `n`
strands and a complex `W` over `n` variables, `Soergel.BimoduleComplex.bsOnExtendEquiv u W` is
an isomorphism of modules from `(bsOn u W).extend` onto the tower `bsOn (u.map liftGen)
W.extend` of the same generators read on `n + 1` strands. It commutes with the left and the right
multiplications by all the `n + 1` variables (`bsOnExtendEquiv_xl`, `bsOnExtendEquiv_xr`).

The isomorphism is built letter by letter, from `Soergel.BimoduleComplex.extendBfunEquiv` for the
outermost letter and the isomorphism `Soergel.BimoduleComplex.Bfun.mapEquiv` that an isomorphism
induces on the models of the tensor products with a Soergel bimodule.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Functor

variable (i j : Fin n) {A X : BimoduleComplex k n}

/-- The isomorphism induced by an isomorphism of modules on the models of the tensor products
with a Soergel bimodule: the map `Bfun.map` of the isomorphism, with the map of its inverse as
inverse. -/
def Bfun.mapEquiv (e : A.carrier ≃ₗ[k] X.carrier) :
    (Bfun i j A).carrier ≃ₗ[k] (Bfun i j X).carrier :=
  LinearEquiv.ofLinearMap (Bfun.map i j e.toLinearMap) (Bfun.map i j e.symm.toLinearMap)
    (LinearMap.ext fun u => Bfun.ext
      (by
        rw [LinearMap.comp_apply, Bfun.fst_map, Bfun.fst_map]
        exact e.apply_symm_apply _)
      (by
        rw [LinearMap.comp_apply, Bfun.snd_map, Bfun.snd_map]
        exact e.apply_symm_apply _))
    (LinearMap.ext fun u => Bfun.ext
      (by
        rw [LinearMap.comp_apply, Bfun.fst_map, Bfun.fst_map]
        exact e.symm_apply_apply _)
      (by
        rw [LinearMap.comp_apply, Bfun.snd_map, Bfun.snd_map]
        exact e.symm_apply_apply _))

/-- The induced isomorphism acts by the isomorphism on the coefficient of `1 ⊗ 1`. -/
theorem Bfun.fst_mapEquiv (e : A.carrier ≃ₗ[k] X.carrier) (u : (Bfun i j A).carrier) :
    Bfun.fst (Bfun.mapEquiv i j e u) = e (Bfun.fst u) := rfl

/-- The induced isomorphism acts by the isomorphism on the coefficient of `x_i ⊗ 1`. -/
theorem Bfun.snd_mapEquiv (e : A.carrier ≃ₗ[k] X.carrier) (u : (Bfun i j A).carrier) :
    Bfun.snd (Bfun.mapEquiv i j e u) = e (Bfun.snd u) := rfl

/-- The isomorphism induced by an isomorphism that commutes with all the left multiplications
commutes with all the left multiplications. -/
theorem Bfun.mapEquiv_xl {e : A.carrier ≃ₗ[k] X.carrier}
    (he : ∀ (p : Fin n) (a : A.carrier), e (A.xl p a) = X.xl p (e a)) (p : Fin n)
    (u : (Bfun i j A).carrier) :
    Bfun.mapEquiv i j e ((Bfun i j A).xl p u) = (Bfun i j X).xl p (Bfun.mapEquiv i j e u) := by
  refine Bfun.ext ?_ ?_
  · rw [Bfun.fst_mapEquiv, Bfun.fst_xl, Bfun.fst_xl, Bfun.fst_mapEquiv, Bfun.snd_mapEquiv]
    simp only [map_add, map_smul, map_sub, map_neg, he]
  · rw [Bfun.snd_mapEquiv, Bfun.snd_xl, Bfun.snd_xl, Bfun.fst_mapEquiv, Bfun.snd_mapEquiv]
    simp only [map_add, map_smul, he]

/-- The isomorphism induced by an isomorphism that commutes with a right multiplication commutes
with that right multiplication. -/
theorem Bfun.mapEquiv_xr {e : A.carrier ≃ₗ[k] X.carrier} {p : Fin n}
    (he : ∀ a : A.carrier, e (A.xr p a) = X.xr p (e a)) (u : (Bfun i j A).carrier) :
    Bfun.mapEquiv i j e ((Bfun i j A).xr p u) = (Bfun i j X).xr p (Bfun.mapEquiv i j e u) := by
  refine Bfun.ext ?_ ?_
  · rw [Bfun.fst_mapEquiv, Bfun.fst_xr, Bfun.fst_xr, Bfun.fst_mapEquiv, he]
  · rw [Bfun.snd_mapEquiv, Bfun.snd_xr, Bfun.snd_xr, Bfun.snd_mapEquiv, he]

end Functor

/-- Adding a variable commutes with the towers of the old generators: the isomorphism
`extendBfunEquiv` for the outermost letter, followed by the isomorphism induced by that of the
rest of the list. -/
def bsOnExtendEquiv (u : List (Fin (n - 1))) (W : BimoduleComplex k n) :
    (bsOn u W).extend.carrier ≃ₗ[k] (bsOn (u.map liftGen) W.extend).carrier :=
  match u with
  | [] => LinearEquiv.refl k W.extend.carrier
  | i :: u =>
    (extendBfunEquiv (lo n i) (hi n i) (bsOn u W)).trans
      (Bfun.mapEquiv (lo n i).castSucc (hi n i).castSucc (bsOnExtendEquiv u W))

/-- The isomorphism for a list that begins with a generator. -/
theorem bsOnExtendEquiv_cons (i : Fin (n - 1)) (u : List (Fin (n - 1))) (W : BimoduleComplex k n)
    (x : (bsOn (i :: u) W).extend.carrier) :
    bsOnExtendEquiv (i :: u) W x =
      Bfun.mapEquiv (lo n i).castSucc (hi n i).castSucc (bsOnExtendEquiv u W)
        (extendBfunHom (lo n i) (hi n i) (bsOn u W) x) := rfl

/-- The isomorphism between the tower with a variable added and the tower over the complex with
a variable added commutes with the left multiplications by all the variables. -/
theorem bsOnExtendEquiv_xl (u : List (Fin (n - 1))) (W : BimoduleComplex k n) (p : Fin (n + 1))
    (x : (bsOn u W).extend.carrier) :
    bsOnExtendEquiv u W ((bsOn u W).extend.xl p x) =
      (bsOn (u.map liftGen) W.extend).xl p (bsOnExtendEquiv u W x) := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih =>
    rw [bsOnExtendEquiv_cons, bsOnExtendEquiv_cons]
    exact ((congrArg _ ((extendBfunHom_isBimodHom (lo n i) (hi n i) (bsOn u W)).xl p x)).trans
      (Bfun.mapEquiv_xl _ _ (fun q a => ih q a) p _))

/-- The isomorphism between the tower with a variable added and the tower over the complex with
a variable added commutes with the right multiplications by all the variables. -/
theorem bsOnExtendEquiv_xr (u : List (Fin (n - 1))) (W : BimoduleComplex k n) (p : Fin (n + 1))
    (x : (bsOn u W).extend.carrier) :
    bsOnExtendEquiv u W ((bsOn u W).extend.xr p x) =
      (bsOn (u.map liftGen) W.extend).xr p (bsOnExtendEquiv u W x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [bsOnExtendEquiv_cons, bsOnExtendEquiv_cons]
    exact ((congrArg _ ((extendBfunHom_isBimodHom (lo n i) (hi n i) (bsOn u W)).xr p x)).trans
      (Bfun.mapEquiv_xr _ _ (fun a => ih a) _))

end BimoduleComplex

end Soergel
