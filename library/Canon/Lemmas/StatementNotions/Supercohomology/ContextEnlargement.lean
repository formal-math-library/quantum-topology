import Canon.Lemmas.StatementNotions.Supercohomology.EnlargedContexts
import Canon.Lemmas.StatementNotions.Supercohomology.EnlargedRestriction
import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleWittCover
import Canon.Lemmas.StatementNotions.Supercohomology.Towers

/-!
# The enlargement of contexts of super vector spaces

The completed products with a context of super vector spaces on one object are enlargements of the
contexts of super vector spaces with invertible morphisms.

## Main definitions

* `BimoduleContext.enlargeReindex hV h f`: restriction along `f` commutes with the enlargement.
* `StatementNotions.enlargement hV h`: the enlargement of the simplicial category of contexts.
-/

universe u

open CategoryTheory HigherFusion TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification.BimoduleContext

open RelativeProduct (isCompletedDelooping)

section

variable {k : Type u} [Field k] {n : ℕ} {X Y Z X' Y' : BimoduleContext k n}

theorem hom_heq (hX : X = X') (hY : Y = Y') {Φ : X ⟶ Y} {Ψ : X' ⟶ Y'} (h : Φ.1 ≍ Ψ.1) :
    Φ ≍ Ψ := by
  subst hX hY
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

/-- An isomorphism under a context. -/
def isoMk (Φ : X ⟶ Y) (Ψ : X ⟶ Z) (e : Y.toCentralCat ≅ Z.toCentralCat) (h : Φ.1 ≫ e.hom = Ψ.1) :
    Y ≅ Z where
  hom := ⟨e.hom, isWeakEquivalence_of_comp Φ h⟩
  inv := ⟨e.inv, isWeakEquivalence_of_comp Ψ (e.eq_comp_inv.2 h).symm⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

theorem hasInvertible_map (Φ : X ⟶ Y) (hX : hasInvertible X) : hasInvertible Y :=
  ⟨fun i => (isEquivalence_central_iff (.of_hom Φ) i).1 (hX.1 i), fun i j => by
    obtain ⟨x, hx⟩ := hX.2 i j
    exact ⟨_, hx.map Φ.1.functor⟩⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] {V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
  (hV : InvertibleContext k V) (h : ∀ i, (V.central.fn i).IsEquivalence) {l m n : ℕ}
  (g : Fin (l + 1) → Fin (m + 1)) (f : Fin (m + 1) → Fin (n + 1)) (T : BimoduleContext k n)

/-- Restriction commutes with the enlargement. -/
noncomputable def enlargeReindex : reindex f ⋙ enlarge hV h m ≅ enlarge hV h n ⋙ reindex f :=
  NatIso.ofComponents (fun T => isoMk ((toEnlarge hV h m).app ((reindex f).obj T))
    ((reindex f).map ((toEnlarge hV h n).app T))
    (restrictEnlarged (fun _ => 0) f (isCompletedDelooping hV h) T.toCentralCat)
    (toEnlarged_restrictEnlarged (fun _ => 0) f (isCompletedDelooping hV h) T.toCentralCat))
    fun Φ => Subtype.ext
      (restrictEnlarged_naturality (fun _ => 0) f (isCompletedDelooping hV h) Φ.1)

theorem toEnlarge_enlargeReindex :
    (toEnlarge hV h m).app ((reindex f).obj T) ≫ (enlargeReindex hV h f).hom.app T =
      (reindex f).map ((toEnlarge hV h n).app T) :=
  Subtype.ext
    (toEnlarged_restrictEnlarged (fun _ => 0) f (isCompletedDelooping hV h) T.toCentralCat)

theorem enlargeReindex_id :
    (enlargeReindex hV h id).hom.app T ≍ 𝟙 ((enlarge hV h n).obj T) := by
  have e := reindex_id (k := k) n
  refine hom_heq (congrArg (enlarge hV h n).obj (Functor.congr_obj e T)) (Functor.congr_obj e _) ?_
  exact restrictEnlarged_id (fun _ => 0) (isCompletedDelooping hV h) T.toCentralCat

theorem enlargeReindex_comp :
    (enlargeReindex hV h (f ∘ g)).hom.app T ≍ (enlargeReindex hV h g).hom.app ((reindex f).obj T) ≫
      (reindex g).map ((enlargeReindex hV h f).hom.app T) := by
  have e := reindex_comp (k := k) g f
  refine hom_heq (congrArg (enlarge hV h l).obj (Functor.congr_obj e T)) (Functor.congr_obj e _) ?_
  exact restrictEnlarged_comp (fun _ => 0) f (isCompletedDelooping hV h) T.toCentralCat g

end FurtherProofs.MultifusionClassification.BimoduleContext

namespace StatementNotions

open FurtherProofs.MultifusionClassification BimoduleContext

theorem heq_of_hom_heq {C : Type*} [Category* C] {P : ObjectProperty C}
    {X Y X' Y' : P.FullSubcategory} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : f.hom ≍ g.hom) : f ≍ g := by
  subst hX hY
  exact heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq h))

variable {V : CentralCat.{0, 0} ℂ (Fin 1) (SuperVec ℂ).1} (hV : InvertibleContext ℂ V)
  (h : ∀ i, (V.central.fn i).IsEquivalence)

/-- The enlargement of the contexts of super vector spaces with invertible morphisms. -/
noncomputable def enlargeInvertible (n : SimplexCategoryᵒᵖ) :
    (invertibleContexts.obj n).carrier ⥤ (invertibleContexts.obj n).carrier :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ enlarge hV h n.unop.len)
    fun T => hasInvertible_map ((toEnlarge hV h n.unop.len).app T.1) T.2

/-- **The enlargement of contexts of super vector spaces**: the completed products with one. -/
noncomputable def enlargement : SimplicialEnlargement invertibleContexts where
  functor := enlargeInvertible hV h
  restrict φ := NatIso.ofComponents
    (fun T => ObjectProperty.isoMk _ ((enlargeReindex hV h φ.unop.toOrderHom).app T.1))
    fun Φ => ObjectProperty.hom_ext _ ((enlargeReindex hV h φ.unop.toOrderHom).hom.naturality Φ.hom)
  restrict_id {n} T := by
    have e : (invertibleContexts.map (𝟙 n)).1 = 𝟭 _ :=
      congrArg Subtype.val (invertibleContexts.map_id n)
    exact heq_of_hom_heq (congrArg (enlargeInvertible hV h n).obj (Functor.congr_obj e T))
      (Functor.congr_obj e _) (enlargeReindex_id hV h T.1)
  restrict_comp {l m n} φ ψ T := by
    have e : (invertibleContexts.map (φ ≫ ψ)).1 =
        (invertibleContexts.map φ).1 ⋙ (invertibleContexts.map ψ).1 :=
      congrArg Subtype.val (invertibleContexts.map_comp φ ψ)
    exact heq_of_hom_heq (congrArg (enlargeInvertible hV h n).obj (Functor.congr_obj e T))
      (Functor.congr_obj e ((enlargeInvertible hV h l).obj T))
      (enlargeReindex_comp hV h ψ.unop.toOrderHom φ.unop.toOrderHom T.1)
  unit n :=
    { app T := ObjectProperty.homMk ((toEnlarge hV h n.unop.len).app T.1)
      naturality _ _ Φ := ObjectProperty.hom_ext _ ((toEnlarge hV h n.unop.len).naturality Φ.hom) }
  unit_restrict φ T := ObjectProperty.hom_ext _
    (toEnlarge_enlargeReindex hV h φ.unop.toOrderHom T.1)

end StatementNotions
