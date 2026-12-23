import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscBoxes
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.DiscSystem

/-!
# The values of a system of discs on boxes

A system of discs gives a functor on the boxes of a power of the space, a box having the value at
its union of discs pulled back to the power of the group indexed by the coordinates. All its maps
are isomorphisms, so it is a local system on the boxes.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace Canon

universe v w u

open AlgebraicRep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {n : ℕ} {M : Type u}
  [TopologicalSpace M] {I : Type u} {E : Type w} [Category.{v} E] (T : DiscSystem G n M E)

/-- A Hausdorff space in which every point has a neighbourhood homeomorphic to `ℝⁿ`: an
`n`-manifold without boundary, of any cardinality. -/
class IsHausdorffLocallyEuclidean (n : ℕ) (M : Type u) [TopologicalSpace M] : Prop where
  t2Space : T2Space M
  exists_disc (x : M) :
    ∃ A : Opens M, x ∈ A ∧ Nonempty ((A : Set M) ≃ₜ EuclideanSpace ℝ (Fin n))

/-- In a Hausdorff locally Euclidean space the boxes are a directed cover. -/
theorem DiscBox.isDownDirectedCover' [IsHausdorffLocallyEuclidean n M] [Finite I] :
    IsDownDirectedCover (DiscBox.box : DiscBox n M I → Opens (I → M)) :=
  have := IsHausdorffLocallyEuclidean.t2Space (n := n) (M := M)
  DiscBox.isDownDirectedCover IsHausdorffLocallyEuclidean.exists_disc

namespace DiscSystem

/-- The value of a system of discs on representations of a power, pulled back along a map of the
index type to the discs. -/
abbrev pulled (b : DiscBox n M I) : AlgebraicRep (groupFunctorPi k G I) ⥤ E :=
  restrict (groupFunctorPiMap G b.index) ⋙ T.app b.disc

/-- The transition between the values at two boxes. -/
def boxMap {a b : DiscBox n M I} (h : a ≤ b) : T.pulled a ⟶ T.pulled b :=
  Functor.whiskerLeft (restrict (groupFunctorPiMap G a.index)) (T.iso h.fst).inv ≫
    eqToHom (congrArg (fun q => restrict (groupFunctorPiMap G q) ⋙ T.app b.disc) h.snd)

/-- The transition between two boxes on components. -/
theorem boxMap_app {a b : DiscBox n M I} (h : a ≤ b)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (T.boxMap h).app W = (T.iso h.fst).inv.app ((restrict (groupFunctorPiMap G a.index)).obj W) ≫
      eqToHom (congrArg (fun q => (T.app b.disc).obj ((restrict (groupFunctorPiMap G q)).obj W))
        h.snd) := by
  simp only [boxMap, NatTrans.comp_app, Functor.whiskerLeft_app]
  exact congrArg _ (eqToHom_app _ W)

/-- The inverse of the isomorphism of an identical inclusion. -/
theorem iso_inv_refl (U : DiscOpens n M) (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (T.iso (le_refl U)).inv.app W =
      eqToHom (congrArg (fun L => (T.app U).obj (Functor.obj L W))
        (discRestrict_refl G n M U)).symm := by
  rw [← cancel_epi ((T.iso (le_refl U)).hom.app W), Iso.hom_inv_id_app, T.iso_refl]
  simp

/-- The inverse of the isomorphism of a composite inclusion. -/
theorem iso_inv_trans {U V V' : DiscOpens n M} (h : U ≤ V) (h' : V ≤ V')
    (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (T.iso (h.trans h')).inv.app W =
      (T.iso h).inv.app W ≫ (T.iso h').inv.app ((discRestrict G n M h).obj W) ≫
        eqToHom (congrArg (fun L => (T.app V').obj (Functor.obj L W))
          (discRestrict_trans G n M h h')).symm := by
  refine ((cancel_epi ((T.iso (h.trans h')).hom.app W)).1 ?_).symm
  rw [Iso.hom_inv_id_app, T.iso_trans h h']
  simp only [Category.assoc]
  erw [(T.iso h).hom_inv_id_app_assoc W,
      (T.iso h').hom_inv_id_app_assoc ((discRestrict G n M h).obj W)]
  exact eqToHom_trans _ _

/-- The values of a system of discs on the boxes. -/
@[simps obj]
def boxFunctor (I : Type u) : DiscBox n M I ⥤ (AlgebraicRep (groupFunctorPi k G I) ⥤ E) where
  obj := T.pulled
  map h := T.boxMap (leOfHom h)
  map_id a := by
    ext W
    rw [boxMap_app, iso_inv_refl]
    exact eqToHom_trans _ _
  map_comp {a b c} h h' := by
    ext W
    obtain ⟨U, p⟩ := a
    obtain ⟨V, q⟩ := b
    obtain ⟨V', r⟩ := c
    obtain ⟨hab', eb⟩ := leOfHom h
    obtain ⟨hbc', ec⟩ := leOfHom h'
    have hab : U ≤ V := hab'
    have hbc : V ≤ V' := hbc'
    change DiscOpens.componentsMap hab ∘ p = q at eb
    subst eb
    change DiscOpens.componentsMap hbc ∘ (DiscOpens.componentsMap hab ∘ p) = r at ec
    subst ec
    rw [NatTrans.comp_app, boxMap_app, boxMap_app, boxMap_app, T.iso_inv_trans hab hbc]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.id_comp _).symm

instance {a b : DiscBox n M I} (h : a ⟶ b) : IsIso ((T.boxFunctor I).map h) :=
  show IsIso (T.boxMap (leOfHom h)) from
    have : IsIso (Functor.whiskerLeft (restrict (groupFunctorPiMap G a.index))
        (T.iso (leOfHom h).fst).inv) :=
      (Functor.isoWhiskerLeft (restrict (groupFunctorPiMap G a.index))
        (T.iso (leOfHom h).fst).symm).isIso_hom
    IsIso.comp_isIso' this (eqToIso (congrArg
        (fun q => restrict (groupFunctorPiMap G q) ⋙ T.app b.disc) (leOfHom h).snd)).isIso_hom


end DiscSystem

end Canon

end
