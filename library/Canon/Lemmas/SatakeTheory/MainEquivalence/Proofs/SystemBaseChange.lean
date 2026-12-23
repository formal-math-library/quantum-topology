/-
Edges between the points of affine families, and base change.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SystemFamilies

/-!
# Maps of local systems are base changes

An edge between the points of two affine families in a prestack makes one of them a base change of
the other.  So this is true for families of local systems and maps of torsors with connection.

## Main results

* `SatakeTheory.MainEquivalence.AffineFamily.exists_isBaseChange`
* `SatakeTheory.MainEquivalence.AffineFamily.IsGivenBy.exists_isBaseChange`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite CartesianMonoidalCategory
  ClassicalLanglands LanglandsStatement DerivedGeometry InfinityCat SSet SatakeTheory.CoarseFunctor
  DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence.AffineFamily

/-- A functor maps endomorphisms of an object to those of its value. -/
private theorem exists_ringHom_end {C D : Type*} [Category* C] [Preadditive C] [Category* D]
    [Preadditive D] (G : C ⥤ D) [G.Additive] {c : C} {d : D} (h : G.obj c = d) :
    ∃ θ : End c →+* End d, ∀ a, G.map a ≍ θ a := by
  subst h
  exact ⟨{ G.mapEnd c with
    map_zero' := G.map_zero _ _
    map_add' := fun _ _ => G.map_add }, fun _ => HEq.rfl⟩

variable {k : Type u} [Field k] [CharZero k] {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R']

section Edges

variable {Y : Prestack k} (F : AffineFamily Y R) (F' : AffineFamily Y R')
  (e : Edge ((Hom.points F.map).app _ F.point) ((Hom.points F'.map).app _ F'.point))

/-- **An edge between the points of two families** is given by a map of the spectra. -/
theorem exists_baseMap :
    ∃ (g : F'.base ⟶ F.base) (l : Edge F.point ((Hom.points g).app _ F'.point)),
      F.base.proj.app _ l.edge = Y.proj.app _ e.edge ∧
        Nonempty (hoPull F.map ⋙ hoPull g ≅ hoPull F'.map) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hq : leftFibrations Y.proj := Y.property
  have hp {B : Prestack k} (f : B ⟶ Y) (b : B.points _⦋0⦌) :
      Y.proj.app _ ((Hom.points f).app _ b) = B.proj.app _ b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj f) (op ⦋0⦌)) b
  obtain ⟨v, hv, l, hl⟩ := LeftClass.exists_edge_from F.base.property rfl
    ((e.map Y.proj).ofEq (hp _ _) (hp _ _))
  obtain ⟨g₀, hg₀, rfl⟩ := F.base.property.exists_map_of_isStronglyInitial F'.base.proj
    F'.isStronglyInitial_point v hv
  let g : F'.base ⟶ F.base := ObjectProperty.homMk (Over.homMk g₀ hg₀)
  obtain ⟨-, H, H₀, H₁, hH, -⟩ := hq.areNaturallyEquivalentOver_of_vertex F'.point
    (F := Hom.points (g ≫ F.map)) (G := Hom.points F'.map)
    (yonedaEquiv_symm_zero F'.point ▸ F'.isStronglyInitial_point.leftAnodyne)
    ((Hom.points_proj _).trans (Hom.points_proj _).symm)
    (hq.areNaturallyEquivalentOver_of_edges (l.map (Hom.points F.map)) e
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj F.map) (op ⦋1⦌)) _).trans
        hl))
  have hH' := hH.trans (congrArg (fst _ _ ≫ ·) (Hom.points_proj _))
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh F'.base) (F := underlyingPullback (g ≫ F.map))
    (G := underlyingPullback F'.map) ⟨pullbackHomotopy H hH',
      lift_const_pullbackHomotopy _ H hH' _ H₀, lift_const_pullbackHomotopy _ H hH' _ H₁,
      isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k) H hH'⟩
  exact ⟨g, l, hl, ⟨hoPullComp rfl ≪≫ i⟩⟩

include e in
/-- **An edge between the points of two families** makes one a base change of the other. -/
theorem exists_isBaseChange : ∃ _ : Algebra R R', F.IsBaseChange F' := by
  obtain ⟨g, -, -, hg⟩ := F.exists_baseMap F' e
  obtain ⟨θ, hθ⟩ := exists_ringHom_end (hoPull g) (hoPull_obj_unitObject g)
  exact ⟨((F'.functions.symm.toRingEquiv.toRingHom.comp θ).comp
    F.functions.toRingEquiv.toRingHom).toAlgebra, g, hg,
    fun r => (hθ _).trans (heq_of_eq (F'.functions.apply_symm_apply _).symm)⟩

end Edges

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}

/-- **Maps of torsors with connection** make the families of local systems base changes. -/
theorem IsGivenBy.exists_isBaseChange {φ : SystemMap H X BG}
    {F : AffineFamily (localSystems X BG) R} {F' : AffineFamily (localSystems X BG) R'}
    {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (h : F.IsGivenBy φ A)
    (h' : F'.IsGivenBy φ A') (m : A ⟶ A') : ∃ _ : Algebra R R', F.IsBaseChange F' := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations (localSystems X BG).proj := (localSystems X BG).property
  have := hq.innerFibration
  have : Quasicategory (localSystems X BG).points :=
    quasicategory_of_innerFibration (localSystems X BG).proj
  obtain ⟨E, -⟩ := h
  obtain ⟨-, D, -⟩ := h'
  let M := (nerve.edgeMk (ObjectProperty.homMk m : (⟨A, trivial⟩ :
    (⊤ : ObjectProperty (LocalSystemPoint X _)).FullSubcategory) ⟶ ⟨A', trivial⟩)).map φ.left
  obtain ⟨e, -⟩ := TwoCells.exists_homMk_eq (edgeClass E ≫ edgeClass M ≫ edgeClass D)
  exact F.exists_isBaseChange F' e

end SatakeTheory.MainEquivalence.AffineFamily
