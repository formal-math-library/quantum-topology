import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.SingleObj

/-!
# The edge that a vertex traces under a simplicial homotopy

A homotopy `H` between two maps `f g : X ⟶ Y` of simplicial sets is a map `X ⊗ Δ[1] ⟶ Y`. The
combinatorial homotopy attached to it sends a vertex `x` of `X` to the `1`-simplex
`H.toSimplicialObjectHomotopy.h 0 x` of `Y`, which goes from `f x` to `g x`. This file computes
that `1`-simplex.

## Main results

* `SSet.Homotopy.yonedaEquiv_symm_h_zero`: the `1`-simplex is the restriction of the homotopy to
  `{x} × Δ[1]`.
* `SSet.Homotopy.h_zero_of_h_eq_fst_comp`: for a constant homotopy it is the degenerate
  `1`-simplex.
* `HigherCat.nerveHomotopy_h_zero`: for the homotopy of nerves attached to a natural
  transformation `α` it is the morphism `α.app c`, where `c` is the object that the vertex is.
* `HigherCat.homEquiv_eq_of_edge_eq`: an edge of a nerve whose `1`-simplex is the arrow of a
  morphism corresponds to that morphism.
* `HigherCat.nonempty_invStruct_iff_isIso_homEquiv`: an edge of a nerve has an inverse exactly
  when its morphism is an isomorphism.
* `HigherCat.nonempty_invStruct_iff_isIso_app`: an edge with that `1`-simplex has an inverse
  exactly when `α.app c` is an isomorphism.
* `HigherCat.toOne`: the natural transformation from the identity functor of `Fin 2` to the
  constant functor at `1`; it is invertible at `1` and not at `0`.
* `HigherCat.exists_compStruct_of_comp_eq_id`: an edge of a nerve whose `1`-simplex is the
  arrow of a morphism with an inverse on one side has an inverse on that side.
* `HigherCat.succTrans`: the successor map as a loop of the one-object category of the monoid
  of maps `ℕ → ℕ`; the predecessor map is an inverse on one side, and it is not invertible.
* `HigherCat.scaling`: multiplication by an integer `k` as a natural transformation of the
  identity functor of the one-object category of the monoid `ℤ`; it is invertible exactly when
  `k` is a unit.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet

variable {X Y : SSet.{u}}

/-- The second of the three monotone maps `Fin 2 → Fin 2` is the identity: the simplex
`objMk₁ 1` of `Δ[1]` is the nondegenerate edge. -/
theorem stdSimplex.objMk₁_one :
    stdSimplex.objMk₁.{u} (n := 1) 1 = yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
  have h : yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := rfl
  rw [h]
  ext j
  fin_cases j <;> rfl

/-- The constant map `Δ[1] ⟶ X` at a vertex `x` is the degenerate edge at `x`. -/
theorem yonedaEquiv_const_one (x : X _⦋0⦌) :
    yonedaEquiv (const (X := Δ[1]) x) = X.σ 0 x := by
  have h : (⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 = SimplexCategory.σ 0 :=
    Subsingleton.elim _ _
  change X.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op x = X.map (SimplexCategory.σ 0).op x
  rw [h]

/-- The edge `{x} × Δ[1]` of `X ⊗ Δ[1]` is the pair of the degenerate edge at `x` and the
nondegenerate edge of `Δ[1]`. -/
theorem yonedaEquiv_lift_const_id (x : X _⦋0⦌) :
    yonedaEquiv (lift (const x) (𝟙 Δ[1])) = (X.σ 0 x, stdSimplex.objMk₁ 1) :=
  Prod.ext (yonedaEquiv_const_one x) stdSimplex.objMk₁_one.symm

namespace Homotopy

variable {f g : X ⟶ Y}

/-- The `1`-simplex that a vertex `x` traces under a homotopy `H` is the value of the map
`X ⊗ Δ[1] ⟶ Y` on the edge `{x} × Δ[1]`. -/
theorem h_zero_apply (H : Homotopy f g) (x : X _⦋0⦌) :
    H.toSimplicialObjectHomotopy.h (n := 0) 0 x =
      H.h.app (op ⦋1⦌) (X.σ 0 x, stdSimplex.objMk₁ 1) :=
  rfl

/-- The `1`-simplex that a vertex `x` traces under a homotopy `H`, as a map `Δ[1] ⟶ Y`, is the
restriction of `H` to `{x} × Δ[1]`. -/
theorem yonedaEquiv_symm_h_zero (H : Homotopy f g) (x : X _⦋0⦌) :
    yonedaEquiv.symm (H.toSimplicialObjectHomotopy.h (n := 0) 0 x) =
      lift (const x) (𝟙 Δ[1]) ≫ H.h := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_lift_const_id]
  rfl

/-- Under a homotopy from a map `f` to itself that does not depend on the coordinate in `Δ[1]`,
a vertex `x` traces the degenerate `1`-simplex at `f x`. -/
theorem h_zero_of_h_eq_fst_comp {f : X ⟶ Y} (H : Homotopy f f) (hH : H.h = fst X Δ[1] ≫ f)
    (x : X _⦋0⦌) :
    H.toSimplicialObjectHomotopy.h (n := 0) 0 x = Y.σ 0 (f.app _ x) := by
  rw [h_zero_apply, hH]
  exact SSet.σ_naturality_apply f 0 x

end Homotopy

end SSet

namespace HigherCat

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F G : C ⥤ D}

/-- Under the homotopy of nerves attached to a natural transformation `α : F ⟶ G`, the vertex
of an object `c` traces the morphism `α.app c`. -/
theorem nerveHomotopy_h_zero (α : F ⟶ G) (x : ComposableArrows C 0) :
    (nerveHomotopy α).toSimplicialObjectHomotopy.h (n := 0) 0 x =
      ComposableArrows.mk₁ (α.app (nerveEquiv x)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
  have key : ∀ (h : (0 : Fin 2) ⟶ 1) (c : C) (k : c ⟶ c), k = 𝟙 c →
      (natTransCylinder α).map (X := (0, c)) (Y := (1, c)) (h, k) = α.app c := by
    intro h c k hk
    subst hk
    simp only [natTransCylinder, Functor.uncurry_obj_map]
    change α.app c ≫ G.map (𝟙 c) = α.app c
    rw [G.map_id, Category.comp_id]
  refine key _ _ _ ?_
  exact (congrArg x.map (Subsingleton.elim _ _)).trans (x.map_id _)

/-- An edge of the nerve whose `1`-simplex is the arrow of a morphism `φ` corresponds to `φ`
under the bijection between edges and morphisms. -/
theorem homEquiv_eq_of_edge_eq {a b : ComposableArrows D 0} (e : (nerve D).Edge a b)
    (φ : nerveEquiv a ⟶ nerveEquiv b) (he : e.edge = ComposableArrows.mk₁ φ) :
    nerve.homEquiv e = φ := by
  have h : e = nerve.homEquiv.symm φ := SSet.Edge.ext he
  rw [h, Equiv.apply_symm_apply]

/-- An edge of the nerve of a category has an inverse exactly when the morphism that it
corresponds to is an isomorphism. -/
theorem nonempty_invStruct_iff_isIso_homEquiv {a b : ComposableArrows D 0}
    (e : (nerve D).Edge a b) : Nonempty e.InvStruct ↔ IsIso (nerve.homEquiv e) := by
  refine (nerve.nonempty_invStruct_iff e).trans ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact Iff.rfl

/-- An edge of the nerve whose `1`-simplex is the one that the vertex of an object `c` traces
under the homotopy attached to `α` has an inverse exactly when `α.app c` is an isomorphism. -/
theorem nonempty_invStruct_iff_isIso_app (α : F ⟶ G) (x : ComposableArrows C 0)
    {a b : ComposableArrows D 0} (e : (nerve D).Edge a b)
    (he : e.edge = (nerveHomotopy α).toSimplicialObjectHomotopy.h (n := 0) 0 x) :
    Nonempty e.InvStruct ↔ IsIso (α.app (nerveEquiv x)) := by
  rw [nerve.nonempty_invStruct_iff, he, nerveHomotopy_h_zero]
  rfl

/-- An edge of the nerve whose `1`-simplex is the arrow of a morphism `φ` has an inverse on one
side as soon as `φ` has one: if `φ ≫ ψ = 𝟙`, the edge of `ψ` composes with it to the identity
edge. -/
theorem exists_compStruct_of_comp_eq_id {a b : ComposableArrows D 0} (e : (nerve D).Edge a b)
    (φ : nerveEquiv a ⟶ nerveEquiv b) (ψ : nerveEquiv b ⟶ nerveEquiv a)
    (he : e.edge = ComposableArrows.mk₁ φ) (h : φ ≫ ψ = 𝟙 _) :
    ∃ inv : (nerve D).Edge b a,
      Nonempty (SSet.Edge.CompStruct e inv (SSet.Edge.id (X := nerve D) a)) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain rfl : e = nerve.edgeMk φ := SSet.Edge.ext he
  refine ⟨nerve.edgeMk ψ, ?_⟩
  rw [← nerve.edgeMk_id]
  exact (nerve.nonempty_compStruct_iff φ ψ (𝟙 a)).2 h

/-- The natural transformation from the identity functor of `Fin 2` to the constant functor at
`1`: its value at `i` is the morphism `i ⟶ 1`. -/
def toOne : 𝟭 (Fin 2) ⟶ (Functor.const (Fin 2)).obj 1 where
  app i := homOfLE (Fin.le_last i)
  naturality _ _ _ := Subsingleton.elim _ _

/-- The transformation `toOne` is invertible at the object `1`. -/
theorem isIso_toOne_app_one : IsIso (toOne.app 1) := by
  have h : toOne.app 1 = 𝟙 (1 : Fin 2) := Subsingleton.elim _ _
  rw [h]
  infer_instance

/-- The transformation `toOne` is not invertible at the object `0`: no morphism goes from `1`
to `0`. -/
theorem not_isIso_toOne_app_zero : ¬ IsIso (toOne.app 0) := fun h =>
  absurd (leOfHom (inv (toOne.app 0))) (by decide)

/-- Multiplication by an integer `k`, as a natural transformation from the identity functor of
the one-object category of the multiplicative monoid `ℤ` to itself: its value at the object is
the loop `k`, and it is natural because `ℤ` is commutative. -/
def scaling (k : ℤ) : 𝟭 (SingleObj ℤ) ⟶ 𝟭 (SingleObj ℤ) :=
  SingleObj.natTrans (SingleObj.toEnd ℤ k) fun a => mul_comm k (a : ℤ)

/-- The transformation `scaling k` is invertible at the object exactly when `k` is a unit of
`ℤ`. -/
theorem isIso_scaling_app_iff (k : ℤ) (c : SingleObj ℤ) :
    IsIso ((scaling k).app c) ↔ IsUnit k :=
  (isUnit_iff_isIso (SingleObj.toEnd ℤ k)).symm.trans (MulEquiv.isUnit_map _)

/-- The successor map, a loop of the one-object category of the monoid of maps `ℕ → ℕ`, as a
natural transformation from the constant functor on `Fin 1` to itself. -/
def succTrans : (Functor.const (Fin 1)).obj (SingleObj.star (Function.End ℕ)) ⟶
    (Functor.const (Fin 1)).obj (SingleObj.star (Function.End ℕ)) :=
  (Functor.const (Fin 1)).map (SingleObj.toEnd (Function.End ℕ) Nat.succ)

/-- The successor map followed by the predecessor map is the identity. -/
theorem succTrans_app_comp_pred (c : Fin 1) :
    succTrans.app c ≫ SingleObj.toEnd (Function.End ℕ) Nat.pred = 𝟙 _ :=
  rfl

/-- The successor map is not invertible: it does not take the value `0`. -/
theorem not_isIso_succTrans_app (c : Fin 1) : ¬ IsIso (succTrans.app c) := fun h => by
  have h1 : Nat.succ ((inv (succTrans.app c) : ℕ → ℕ) 0) = 0 :=
    congrFun (IsIso.inv_hom_id (succTrans.app c)) 0
  exact Nat.succ_ne_zero _ h1

end HigherCat
