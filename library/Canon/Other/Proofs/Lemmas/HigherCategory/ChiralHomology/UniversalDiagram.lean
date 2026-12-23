import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ActiveSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.GoodColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.OfNerveSection

/-!
# The diagram of an algebra on the discs over a tuple

An algebra over little discs is a section on the full part of discs and families spanned by the
families of discs. Its diagram on the discs over a tuple of members has a colimit in the value at
the index of the tuple, kept by every map of the diagram of a good symmetric monoidal
quasicategory, as soon as the active discs over the tuple are sifted and weakly contractible.

## Main definitions

* `Canon.DiscsAndFamilies.discPartialSection`

## Main results

* `Canon.DiscsAndFamilies.exists_isColimitCylinder_discSlice`
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite

universe u

namespace Canon.DiscsAndFamilies

open coherentNerve RelativeExtension

variable {n : ℕ} {m : SimplexCategoryᵒᵖ}

/-- Maps of families of discs as maps of little discs. -/
noncomputable def toRectilinear (X Y : SegalGamma) :
    homSpace n (.inl X) (.inl Y) ⟶ LittleDiscs.homSpace n X Y where
  app _ := ↾fun f ↦ match f with | .discs f => f
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun f ↦ by cases f; rfl

/-- Little discs among discs and families are all simplices on families of discs. -/
theorem exists_inclDiscs (σ : (nerve n).obj m)
    (h : ∀ i : Fin (m.unop.len + 1), IsDiscs (objAt σ ⟨⟨i⟩⟩)) :
    ∃ w, (inclDiscs n).app m w = σ := by
  obtain ⟨o, f, hid, hcomp⟩ := σ
  obtain ⟨X, rfl⟩ : ∃ X : _ → SegalGamma, o = fun x ↦
      ForgetEnrichment.of SSet.{0} (DiscsAndFamilies.of (.inl (X x)) : DiscsAndFamilies n) := by
    refine ⟨fun x ↦ (ForgetEnrichment.to SSet.{0} (o x)).obj.getLeft (h x.as.down),
      funext fun x ↦ ?_⟩
    exact (Sum.inl_getLeft _ (h x.as.down)).symm
  refine ⟨{
    obj := fun x ↦ ForgetEnrichment.of SSet.{0} (LittleDiscs.of (X x) : LittleDiscs n)
    map := fun x y ↦ f x y ≫ toRectilinear (X x) (X y)
    map_id := fun x ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hid x)).trans
      (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)))
    map_comp := fun x y z ↦ (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hcomp x y z)).trans (NatTrans.ext (funext fun L ↦
        ConcreteCategory.hom_ext _ _ fun p ↦ by
          show (toRectilinear (X x) (X z)).app L
              (DiscsAndFamiliesHom.comp ((f x y).app L p.1) ((f y z).app L p.2)) =
            RectilinearFamily.comp ((toRectilinear (X x) (X y)).app L ((f x y).app L p.1))
              ((toRectilinear (X y) (X z)).app L ((f y z).app L p.2))
          generalize (f x y).app L p.1 = a, (f y z).app L p.2 = b
          cases a; cases b; rfl))) }, ?_⟩
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans
    (NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  show DiscsAndFamiliesHom.discs ((toRectilinear (X x) (X y)).app L ((f x y).app L p)) =
    (f x y).app L p
  generalize (f x y).app L p = a
  cases a
  rfl

/-- Little discs include injectively into discs and families. -/
theorem inclDiscs_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((inclDiscs n).app m) := fun σ τ h ↦ by
  obtain ⟨o, f, hid, hcomp⟩ := σ
  obtain ⟨o', f', hid', hcomp'⟩ := τ
  obtain rfl : o = o' := funext fun x ↦ Sum.inl_injective
    (congr_arg (fun s ↦ (ForgetEnrichment.to SSet.{0} (s.obj x)).obj) h)
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans
    (NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
  have hmap : HEq (DiscsAndFamiliesHom.discs (n := n) ((f x y).app L p))
      (DiscsAndFamiliesHom.discs (n := n) ((f' x y).app L p)) :=
    (congr_arg_heq (fun s ↦ (s.map x y).app L p) h :)
  exact DiscsAndFamiliesHom.discs.inj (eq_of_heq hmap)

/-- The families of discs as a property of vertices, in the universe of the values. -/
def IsDiscVertex (v : (SSet.uliftFunctor.{u, 0}.obj (nerve n)) _⦋0⦌) : Prop :=
  IsDiscs (point v.down)

theorem exists_inclDiscs_of_mem (σ : (SSet.uliftFunctor.{u, 0}.obj (nerve n)).obj m)
    (h : σ ∈ ((SSet.uliftFunctor.{u, 0}.obj (nerve n)).fullSubcomplex_o IsDiscVertex).obj m) :
    ∃ w, (inclDiscs n).app m w = σ.down :=
  exists_inclDiscs σ.down fun i ↦ h i

variable {S : SymmetricMonoidalQuasicategory.{u + 1}}

/-- An algebra over little discs as a section on the families of discs. -/
noncomputable def discPartialSection (D : DiscAlgebra n S) :
    PartialSection (upMap.{u + 1} (toGamma n).toNerve) S.diagram fun {m} σ ↦
      σ ∈ ((SSet.uliftFunctor.{u + 1, 0}.obj (nerve n)).fullSubcomplex_o IsDiscVertex).obj m :=
  PartialSection.ofNerveSection (p₀ := (toGamma n).toNerve) (j := inclDiscs n) D.toSection
    inclDiscs_injective exists_inclDiscs_of_mem

/-- A tuple as a vertex, in the universe of the values. -/
noncomputable abbrev tuplePoint (T : FamilyTuple n) :
    (SSet.uliftFunctor.{u, 0}.obj (nerve n)) _⦋0⦌ :=
  ⟨tupleVertex T⟩

/-- A vertex which is no family of discs is a tuple. -/
theorem exists_eq_tuplePoint (v : (SSet.uliftFunctor.{u, 0}.obj (nerve n)) _⦋0⦌)
    (h : ¬ IsDiscVertex v) : ∃ T, v = tuplePoint T := by
  obtain ⟨v⟩ := v
  obtain ⟨X, hX⟩ | ⟨T, hT⟩ : (∃ X, (point v).obj = .inl X) ∨ ∃ T, (point v).obj = .inr T := by
    rcases (point v).obj with X | T
    exacts [Or.inl ⟨X, rfl⟩, Or.inr ⟨T, rfl⟩]
  · exact (h (show (point v).obj.isLeft by rw [hX]; rfl)).elim
  · exact ⟨T, congrArg ULift.up (vertex_ext hT)⟩

/-- The active discs over a tuple, in the universe of the values, in all discs over it. -/
noncomputable abbrev activeIncl (T : FamilyTuple n) :
    SSet.uliftFunctor.{u, 0}.obj (activeSlice T : SSet.{0}) ⟶
      (RelativeExtension.slice IsDiscVertex (tuplePoint.{u} T) : SSet.{u}) :=
  SSet.uliftFunctor.{u, 0}.map (SSet.Subcomplex.homOfLE (activeSlice_le T)) ≫
    sliceUp (fun v ↦ IsDiscs (point v)) (tupleVertex T)

theorem rightAnodyne_activeIncl (T : FamilyTuple n) :
    SSet.rightAnodyne (activeIncl.{u} T) := by
  have : IsIso (sliceUp.{u} (fun v ↦ IsDiscs (point v)) (tupleVertex T)) := isIso_sliceUp _ _
  have h := SSet.rightAnodyne.of_isIso
    (sliceUp.{u} (fun v ↦ IsDiscs (point v)) (tupleVertex T))
  exact SSet.rightAnodyne.comp_mem _ _
    (SSet.rightAnodyne_uliftFunctor_map (rightAnodyne_activeSlice T)) h

open SSet in
/-- In a good symmetric monoidal quasicategory the diagram of an algebra on the discs over a
tuple has a colimit kept by every map of the diagram, if the active discs over it are sifted and
weakly contractible. -/
theorem exists_isColimitCylinder_discSlice (hS : S.IsGood) (D : DiscAlgebra n S)
    (T : FamilyTuple n)
    (hK : IsSifted_o (SSet.uliftFunctor.{u, 0}.obj (activeSlice T : SSet.{0})))
    (hK' : IsWeakEquivalence (terminal.from (activeSlice T : SSet.{0}))) :
    ∃ k z, ι₀ ≫ k = sliceDiagram _ (discPartialSection D) (tuplePoint T) (𝟙 _) ∧
      ∀ c (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (tuplePoint T) ⟶ c),
        IsColimitCylinder (k ≫ S.diagram.map h) ((S.diagram.map h).app _ z) := by
  have := S.isQuasicategory
  let d := sliceDiagram _ (discPartialSection D) (tuplePoint T) (𝟙 _)
  obtain ⟨η, hη⟩ := hS.exists_isColimitCocone_level (m := T.index.card) hK (activeIncl T ≫ d)
  obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
  rw [← hH] at hη
  have : Mono (activeIncl.{u + 1} T) := by
    have := rightAnodyne_activeIncl.{u + 1} T
    exact rightAnodyne_le_monomorphisms _ this
  obtain ⟨k, hk₀, hk₁, hk⟩ := exists_cylinder_extension_rightAnodyne (activeIncl T)
    (rightAnodyne_activeIncl T) d H.h₀ H.h₁
  refine ⟨k, η.apex, hk₀, fun c h ↦ ?_⟩
  have hc := hS.preservesColimitOf_map hK hK' h (activeIncl T ≫ d) H.h η.apex H.h₀
    ((isColimitCylinder_iff H).2 hη)
  refine (IsColimitCylinder.precomp_iff_rightAnodyne ?_ (activeIncl T)
    (rightAnodyne_activeIncl T)).1 ?_
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hk₁)).trans (const_comp _ _)
  · exact (congrArg (fun f ↦ IsColimitCylinder f _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ S.diagram.map h) hk))).mpr hc

end Canon.DiscsAndFamilies
