import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Canon.Other.Proofs.Lemmas.Category.RightExactBifunctor.Rigid
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageBundled
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageProductCollage
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.InterchangeCollage

/-!
# Products of diagrams of the Morita 3-category exist

Over a perfect field any two collages that are diagrams of the Morita 3-category have a product
which is one, and is a Deligne product on every category of cells with the pairs as an extension
base: over a point every simple object is a summand of a pair, so the diagonal categories are
rigid, and compositions are universal by interchange.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.17; Douglas, Schommer-Pries, Snyder,
*Dualizable tensor categories*, Theorem 2.2.17.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

/-- A functor isomorphic to a base of transformations is one. -/
theorem IsTransformationBase.of_iso {k : Type*} [CommRing k] {E P : Type*} [Category E] [Category P]
    [Abelian P] [Linear k P] {b b' : E ⥤ P} (i : b ≅ b') (hb : IsTransformationBase k b) :
    IsTransformationBase k b' where
  bijective A _ _ _ G G' hG hG' := by
    refine ⟨fun η θ h ↦ hb.natTrans_ext hG hG' fun x ↦ ?_, fun θ ↦ ?_⟩
    · rw [← cancel_mono (G'.map (i.hom.app x)), ← η.naturality, ← θ.naturality]
      exact congrArg (G.map (i.hom.app x) ≫ ·) (congr_app h x)
    · obtain ⟨η, hη⟩ := hb.exists_natTrans hG hG'
        (Functor.whiskerRight i.hom G ≫ θ ≫ Functor.whiskerRight i.inv G')
      refine ⟨η, NatTrans.ext (funext fun x ↦ ?_)⟩
      change η.app (b'.obj x) = θ.app x
      rw [← cancel_epi (G.map (i.hom.app x)), η.naturality, hη]
      simp [← Functor.map_comp]

/-- A functor isomorphic to an extension base is one. -/
theorem IsExtensionBase.of_iso {k : Type*} [CommRing k] {E P : Type*} [Category E] [Category P]
    [Abelian P] [Linear k P] {b b' : E ⥤ P} (i : b ≅ b') (hb : IsExtensionBase k b) :
    IsExtensionBase k b' where
  toIsTransformationBase := hb.toIsTransformationBase.of_iso i
  presentation Z := by
    obtain ⟨x, y, g, π, hw, ⟨hc⟩⟩ := hb.presentation Z
    have hw' : (i.inv.app x ≫ g ≫ i.hom.app y) ≫ i.inv.app y ≫ π = 0 := by
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc, hw, comp_zero]
    have : Epi π := Cofork.IsColimit.epi hc
    have : Epi (i.inv.app y ≫ π) := epi_comp _ _
    exact ⟨x, y, i.inv.app x ≫ g ≫ i.hom.app y, i.inv.app y ≫ π, hw',
      ⟨CokernelCofork.IsColimit.ofπ' _ hw' fun {Q} u hu ↦
        have hu' : g ≫ i.hom.app y ≫ u = 0 := by
          rw [← cancel_epi (i.inv.app x), comp_zero, ← hu, Category.assoc, Category.assoc]
        let d := CokernelCofork.IsColimit.desc' hc (i.hom.app y ≫ u) hu'
        ⟨d.1, by
          rw [Category.assoc, show π ≫ d.1 = i.hom.app y ≫ u from d.2,
            Iso.inv_hom_id_app_assoc]⟩⟩⟩

variable {k : Type w} [Field k] {P : Type} [Preorder P] {A B : Collage k P}

namespace CollageBases

variable (D : CollageBases A B)

theorem isExtensionBase_pairs (i j : P) (h : i ≤ j) :
    IsExtensionBase k (D.product.pairs i j h) :=
  (D.isBase i j h).of_iso (Functor.currying.counitIso.app (D.box i j h)).symm

/-- The product of two diagrams of the Morita 3-category is one. -/
theorem isMoritaDiagram [PerfectField k] (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram) :
    D.collage.IsMoritaDiagram where
  universal h h' := CollageProduct.isRelativeTensor (Φ := D.product) hA hB
    D.isDeligneProduct D.isExtensionBase_pairs h h'
  rigid i := by
    let := A.monoidal i
    let := B.monoidal i
    let := D.collage.monoidal i
    have := D.collage.monoidalPreadditive i
    have : ∀ Y : D.collage.Cell i i le_rfl, PreservesFiniteColimits (tensorLeft Y) :=
      fun Y ↦ (D.rightExactLinear_left le_rfl le_rfl Y).preservesFiniteColimits
    have : ∀ Y : D.collage.Cell i i le_rfl, PreservesFiniteColimits (tensorRight Y) :=
      fun Y ↦ (D.rightExactLinear_right le_rfl le_rfl Y).preservesFiniteColimits
    let : RigidCategory (A.Cell i i le_rfl) := (hA.rigid i).some
    let : RigidCategory (B.Cell i i le_rfl) := (hB.rigid i).some
    let : RigidCategory (A.Cell i i le_rfl × B.Cell i i le_rfl) := prodRigidCategory
    let := D.product.pairsMonoidal i
    refine nonempty_rigidCategory_of_monoidal (D.product.pairs i i le_rfl)
      (fun Z ↦ IsLocallyFinite.hasFiniteLength (k := k) Z)
      (D.isExtensionBase_pairs i i le_rfl).presentation fun Z hZ ↦ ?_
    obtain ⟨x, ι, π, h⟩ := D.exists_retract i i le_rfl Z hZ
    exact ⟨x, ι, π, h⟩

end CollageBases

/-- Two diagrams of the Morita 3-category over a perfect field have a product which is one and
which is a Deligne product on every category of cells, its pairs forming extension bases. -/
theorem exists_collageProduct [PerfectField k] (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram) :
    ∃ (C : Collage k P) (Φ : CollageProduct A B C), C.IsMoritaDiagram ∧
      (∀ i j h, IsDeligneProduct k (Φ.functor i j h)) ∧
        ∀ i j h, IsExtensionBase k (Φ.pairs i j h) := by
  obtain ⟨D⟩ := nonempty_collageBases A B
  exact ⟨D.collage, D.product, D.isMoritaDiagram hA hB, D.isDeligneProduct,
    D.isExtensionBase_pairs⟩

end Canon

end
