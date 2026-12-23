import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Chains

/-!
# The vertex of the empty set

The complex of a cube starts with the vertex of the empty set. So its cycles of degree zero map to
that vertex. An exact functor that sends the vertices with one element to zero makes this map an
isomorphism.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.toEmptyVertex`: the map from the cycles to the vertex.
* `StatementNotions.WebsterWilliamson.Edge.lociHom`: the same for the functions on the loci.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.isIso_map_toEmptyVertex`: when it becomes an isomorphism.
-/

open CategoryTheory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

universe v u v' u'

section

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]
  [CategoryWithHomology A] {m : ℕ}

/-- The cycles of degree zero of the complex of a cube map to the vertex of the empty set. -/
def toEmptyVertex : cubeComplex (A := A) (m := m) ⋙ HomologicalComplex.cyclesFunctor A _ 0 ⟶
    (evaluation _ A).obj ∅ where
  app G := (cubeComplex.obj G).iCycles 0 ≫ biproduct.π (fun T : Layer m 0 ↦ G.obj T.1) ⟨∅, by simp⟩
  naturality G H α := (HomologicalComplex.cyclesMap_i_assoc (cubeComplex.map α) 0 _).trans <|
    (congrArg ((cubeComplex.obj G).iCycles 0 ≫ ·) (biproduct.map_π (fun T : Layer m 0 ↦
      α.app T.1) _)).trans (Category.assoc _ _ _).symm

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The cycles of degree zero of the complex of the functions on the loci map to the functions. -/
def lociHom (P : Finset (Coordinate w) ⥤ A) :
    lociComplex P ⋙ HomologicalComplex.cyclesFunctor A _ 0 ⟶
      (withLoci ⋙ (evaluation _ _).obj ∅) ⋙ P :=
  Functor.whiskerLeft (withLoci ⋙ (Functor.whiskeringRight _ _ _).obj P) toEmptyVertex

theorem lociComplexMap_lociHom {P Q : Finset (Coordinate w) ⥤ A} (t : P ⟶ Q) :
    Functor.whiskerRight (lociComplexMap t) (HomologicalComplex.cyclesFunctor A _ 0) ≫ lociHom Q =
      lociHom P ≫ Functor.whiskerLeft _ t :=
  NatTrans.ext <| funext fun J ↦ toEmptyVertex.naturality
    (((Functor.whiskeringRight _ _ _).map t).app (withLoci.obj J))

end

variable {A : Type u} [Category.{v} A] [Abelian A] [HasFiniteBiproducts A] {m : ℕ} {B : Type u'}
  [Category.{v'} B] [Abelian B] (U : A ⥤ B) [U.Additive] [PreservesFiniteLimits U]

/-- If an exact functor sends the vertices with one element to zero, it sends the cycles of degree
zero to the image of the vertex of the empty set. -/
theorem isIso_map_toEmptyVertex (G : Finset (Fin m) ⥤ A) (h : ∀ b, IsZero (U.obj (G.obj {b}))) :
    IsIso (U.map (toEmptyVertex.app G)) := by
  let K := cubeComplex.obj G
  let f (T : Layer m 0) := G.obj T.1
  let g (T : Layer m 1) := G.obj T.1
  have : Subsingleton (Layer m 0) := ⟨fun T T' ↦ Subtype.ext <|
    (Finset.card_eq_zero.1 (by exact_mod_cast T.2)).trans
      (Finset.card_eq_zero.1 (by exact_mod_cast T'.2)).symm⟩
  have h₁ (T : Layer m 0) : IsIso (biproduct.π f T) := ⟨biproduct.ι f T,
    (Fintype.sum_subsingleton _ T).symm.trans (biproduct.total (f := f)), biproduct.ι_π_self f T⟩
  have h₂ (T : Layer m 1) : IsZero (U.obj (g T)) := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (by exact_mod_cast T.2)
    exact (congrArg (fun T ↦ IsZero (U.obj (G.obj T))) hb).mpr (h b)
  have h₃ : IsZero (U.obj (⨁ g)) := (IsZero.iff_id_eq_zero _).2 <| by
    rw [← U.map_id, ← biproduct.total, U.map_sum]
    exact Finset.sum_eq_zero fun T _ ↦ by
      rw [U.map_comp, (h₂ T).eq_zero_of_tgt (U.map _), zero_comp]
  have h₄ : IsIso (U.map (K.iCycles 0)) := KernelFork.IsLimit.isIso_ι _
    (isLimitForkMapOfIsLimit' U _ (K.cyclesIsKernel 0 1 (by simp))) (h₃.eq_zero_of_tgt _)
  have h₅ (T : Layer m 0) := IsIso.comp_isIso' h₄ (Functor.map_isIso U (biproduct.π f T))
  exact (U.map_comp (K.iCycles 0) (biproduct.π f ⟨∅, by simp⟩)).symm ▸ h₅ _

end StatementNotions.WebsterWilliamson.Edge
