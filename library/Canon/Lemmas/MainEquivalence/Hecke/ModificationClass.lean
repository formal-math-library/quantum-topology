import Canon.Lemmas.LanglandsStatement.Hecke.Modification
import Canon.Lemmas.MainEquivalence.Hecke.GluedClass
import Canon.Lemmas.MainEquivalence.Hecke.PointCharts

/-!
# Modifications at a moving point and the affine Grassmannian

Let a bundle have a section on the disc at a point of an affine open with a coordinate.  A
modification of the bundle at the point, over an algebra under the parameters, then has a class in
the affine Grassmannian.  One modification is the inverse image of another exactly when their
parameters and classes correspond, and every class occurs.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.4.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PointSection.modificationClass`: the class.
* `SatakeTheory.MainEquivalence.PointSection.isPush_iff`: inverse images.
* `SatakeTheory.MainEquivalence.PointSection.exists_modification`: every class occurs.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Discs

/-- The map of punctured discs of a base change of the point. -/
def discMapOff {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {x : testScheme R ⟶ X} {y : testScheme S ⟶ X}
    (h : y = testHom φ ≫ x) : allPunctured (pointDisc x) ⟶ allPunctured (pointDisc y) where
  map := φ
  exists_eq := (PointSection.discMap φ h).exists_eq
  mem_punctured p hp := Or.inl (Finset.mem_singleton.2 (by
    rw [Finset.mem_singleton.1 hp, h]))

theorem discMapOff_comp [IsProper X.hom] {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {x : testScheme R ⟶ X}
    {y : testScheme S ⟶ X} (h : y = testHom φ ≫ x) :
    functionsTestHom X (discMapOff φ h) ≫ functionsTestHom X (puncture (pointDisc x)) =
      functionsTestHom X (puncture (pointDisc y)) ≫
        functionsTestHom X (PointSection.discMap φ h) :=
  (ChainPoint.functionsTestHom_comp _ _ (puncture (pointDisc x) ≫ discMapOff φ h) rfl).trans
    ((ChainPoint.functionsTestHom_congr (g := PointSection.discMap φ h ≫ puncture (pointDisc y))
      ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm)

end Discs

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X}
  {I : Type u} [Fintype I] {y : I → (testScheme P.algebra ⟶ X)} {A B : CommAlgCat.{u} k}

variable (x) in
/-- The point over an algebra under that of the bundle. -/
abbrev movedPoint (φ : P.algebra →ₐ[k] A) : testScheme A ⟶ X :=
  testHom (CommAlgCat.ofHom φ : P.algebra ⟶ A) ≫ x

variable [Nonempty I] (hy : ∀ i, y i = x)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Fintype I] [Nonempty I] in
include hy in
theorem paramTuple_eq_movedPoint (φ : P.algebra →ₐ[k] A) (i : I) :
    paramTuple y φ i = movedPoint x φ :=
  congrArg (_ ≫ ·) (hy i)

namespace PointSection

variable (σ : PointSection P x)

/-- The section of a bundle off the point. -/
def bandSection (φ : P.algebra →ₐ[k] A) :
    testScheme (functionsFunctor.obj (allPunctured (pointDisc (movedPoint x φ)))) ⟶
      (P.torsor.pullback (offToBase y φ)).tot :=
  (P.torsor.isPullback_pullbackFst (offToBase y φ)).lift
    (functionsTestHom X (puncture (pointDisc (movedPoint x φ))) ≫
      functionsTestHom X (discMap (CommAlgCat.ofHom φ) rfl) ≫ σ.hom)
    (pointBand (paramTuple_eq_movedPoint hy φ)) (by
      rw [Category.assoc, Category.assoc, discMap_comp _ rfl σ.isDiscToCurve
        (isDiscToCurve_pointDiscι (movedPoint x φ)), offToBase,
        (isPullback_pointBand (paramTuple_eq_movedPoint hy φ)).w_assoc]
      rfl)

theorem bandSection_fst (φ : P.algebra →ₐ[k] A) :
    σ.bandSection hy φ ≫ P.torsor.pullbackFst (offToBase y φ) =
      functionsTestHom X (puncture (pointDisc (movedPoint x φ))) ≫
        functionsTestHom X (discMap (CommAlgCat.ofHom φ) rfl) ≫ σ.hom :=
  IsPullback.lift_fst _ _ _ _

theorem bandSection_proj (φ : P.algebra →ₐ[k] A) :
    σ.bandSection hy φ ≫ (P.torsor.pullback (offToBase y φ)).proj =
      pointBand (paramTuple_eq_movedPoint hy φ) :=
  IsPullback.lift_snd _ _ _ _

section Change

variable {φ : P.algebra →ₐ[k] A} {ψ : P.algebra →ₐ[k] B} {f : A ⟶ B} (h : f.hom.comp φ = ψ)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
include h in
variable (x) in
theorem movedPoint_eq : movedPoint x ψ = testHom f ≫ movedPoint x φ := by
  rw [movedPoint, movedPoint, ← Category.assoc, ← PuncturedDiscData.testHom_comp, ← h]
  rfl

theorem pointBand_complementMap : pointBand (paramTuple_eq_movedPoint hy ψ) ≫ complementMap y h =
    functionsTestHom X (discMapOff f (movedPoint_eq x h)) ≫
      pointBand (paramTuple_eq_movedPoint hy φ) := by
  have h₀ : complementMap y h ≫ graphsComplementι (paramTuple y φ) =
    graphsComplementι (paramTuple y ψ) ≫ X ◁ testHom f := complementMap_ι y h
  have h₂ : functionsTestHom X (discMapOff f (movedPoint_eq x h)) ≫
      functionsTestHom X (puncture (pointDisc (movedPoint x φ))) ≫ pointDiscι (movedPoint x φ) =
      functionsTestHom X (puncture (pointDisc (movedPoint x ψ))) ≫
        pointDiscι (movedPoint x ψ) ≫ X ◁ testHom f := by
    rw [← Category.assoc, discMapOff_comp, Category.assoc,
      discMap_comp f _ (isDiscToCurve_pointDiscι _) (isDiscToCurve_pointDiscι _)]
  have h₁ : (pointBand (paramTuple_eq_movedPoint hy ψ) ≫ complementMap y h) ≫
      graphsComplementι (paramTuple y φ) =
      (functionsTestHom X (discMapOff f (movedPoint_eq x h)) ≫
        pointBand (paramTuple_eq_movedPoint hy φ)) ≫ graphsComplementι (paramTuple y φ) := by
    rw [Category.assoc, h₀, ← Category.assoc,
      (isPullback_pointBand (paramTuple_eq_movedPoint hy ψ)).w, Category.assoc, Category.assoc,
      (isPullback_pointBand (paramTuple_eq_movedPoint hy φ)).w]
    exact h₂.symm
  exact graphsComplement.hom_ext h₁

theorem bandSection_offMap : σ.bandSection hy ψ ≫ (offMap y P.torsor h).hom =
    functionsTestHom X (discMapOff f (movedPoint_eq x h)) ≫ σ.bandSection hy φ := by
  have h₀ : (offMap y P.torsor h).hom ≫ P.torsor.pullbackFst (offToBase y φ) =
    P.torsor.pullbackFst (offToBase y ψ) := offMap_hom_fst h
  have hd : functionsTestHom X (discMap f (movedPoint_eq x h)) ≫
      functionsTestHom X (discMap (CommAlgCat.ofHom φ : P.algebra ⟶ A) rfl) =
        functionsTestHom X (discMap (CommAlgCat.ofHom ψ : P.algebra ⟶ B) rfl) :=
    ChainPoint.functionsTestHom_comp _ _ _ (CommAlgCat.hom_ext h)
  have h₁ : (σ.bandSection hy ψ ≫ (offMap y P.torsor h).hom) ≫
      P.torsor.pullbackFst (offToBase y φ) =
        (functionsTestHom X (discMapOff f (movedPoint_eq x h)) ≫ σ.bandSection hy φ) ≫
          P.torsor.pullbackFst (offToBase y φ) := by
    rw [Category.assoc, Category.assoc, h₀, bandSection_fst, bandSection_fst, ← Category.assoc
      (functionsTestHom X (discMapOff f _)), discMapOff_comp, Category.assoc, ← Category.assoc
      (functionsTestHom X (discMap f _)), hd]
  have h₂ : (σ.bandSection hy ψ ≫ (offMap y P.torsor h).hom) ≫
      (P.torsor.pullback (offToBase y φ)).proj =
        (functionsTestHom X (discMapOff f (movedPoint_eq x h)) ≫ σ.bandSection hy φ) ≫
          (P.torsor.pullback (offToBase y φ)).proj := by
    rw [Category.assoc, Category.assoc, (offMap y P.torsor h).isPullback.w, bandSection_proj,
      ← Category.assoc, bandSection_proj, pointBand_complementMap hy h]
  exact (P.torsor.isPullback_pullbackFst (offToBase y φ)).hom_ext h₁ h₂

end Change

/-- A modification near the point, with the section of the bundle off the point. -/
abbrev nearPoint (M : Modification A y P.torsor) : TrivialisedTorsor (hopfGroup k H)
    (functionsTestHom X (puncture (pointDisc (movedPoint x M.map)))) :=
  .ofPart M.source (pointDiscι (movedPoint x M.map)) _ (σ.bandSection hy M.map ≫ M.off.hom)
    (TrivialisedTorsor.comp_hom_proj (isPullback_pointBand (paramTuple_eq_movedPoint hy M.map)).w
      (σ.bandSection_proj hy M.map) M.off)

variable {M : Modification A y P.torsor} {M' : Modification B y P.torsor} {f : A ⟶ B}
  (hg : f.hom.comp M.map = M'.map) (m : MapOver (X ◁ testHom f) M'.source M.source)
  (h : M'.off.hom ≫ m.hom = (offMap y P.torsor hg).hom ≫ M.off.hom)

include h in
theorem bandSection_off : (σ.bandSection hy M'.map ≫ M'.off.hom) ≫ m.hom =
    functionsTestHom X (discMapOff f (movedPoint_eq x hg)) ≫
      σ.bandSection hy M.map ≫ M.off.hom := by
  rw [Category.assoc, h, ← Category.assoc, bandSection_offMap, Category.assoc]

include h in
theorem toClass_nearPoint : (σ.nearPoint hy M').toClass = (σ.nearPoint hy M).toClass.pullback
    (functionsTestHom X (discMap f (movedPoint_eq x hg)))
    (functionsTestHom X (discMapOff f (movedPoint_eq x hg)))
    (discMapOff_comp f (movedPoint_eq x hg)) :=
  TrivialisedTorsor.toClass_ofPart m
    (discMap_comp f _ (isDiscToCurve_pointDiscι _) (isDiscToCurve_pointDiscι _)) _ _ _
    (σ.bandSection_off hy hg m h)

variable {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- **The class of a modification** in the affine Grassmannian. -/
def modificationClass (M : Modification A y P.torsor) :
    (torsorGrassmannian (hopfGroup k H)).obj A :=
  have hD : IsDiscIn V (pointDisc (movedPoint x M.map)) :=
    isDiscIn_pointDisc (fun _ _ => hx trivial)
  seriesClass hV hs hD (σ.nearPoint hy M).toClass

include h in
theorem map_modificationClass_of_map :
    (torsorGrassmannian (hopfGroup k H)).map f (σ.modificationClass hy hV hs hx M) =
      σ.modificationClass hy hV hs hx M' := by
  have hD : IsDiscIn V (pointDisc (movedPoint x M.map)) := isDiscIn_pointDisc fun _ _ => hx trivial
  have hE : IsDiscIn V (pointDisc (movedPoint x M'.map)) := isDiscIn_pointDisc fun _ _ => hx trivial
  have e := seriesClass_pullback hV hs hD hE (σ.nearPoint hy M).toClass
    (discMap f (movedPoint_eq x hg)) (discMapOff f (movedPoint_eq x hg)) rfl
    (discMapOff_comp f (movedPoint_eq x hg))
  rw [← σ.toClass_nearPoint hy hg m h] at e
  exact e.symm

theorem map_modificationClass (h : M.IsPush f.hom M') :
    (torsorGrassmannian (hopfGroup k H)).map f (σ.modificationClass hy hV hs hx M) =
      σ.modificationClass hy hV hs hx M' :=
  let ⟨hg, m, h⟩ := h
  σ.map_modificationClass_of_map hy hg m h hV hs hx

theorem exists_mapOver_of_class_eq [Algebra.FinitePresentation k H] {φ : P.algebra →ₐ[k] A}
    {S S' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
    (a : MapOver (graphsComplementι (paramTuple y φ)) (P.torsor.pullback (offToBase y φ)) S)
    (a' : MapOver (graphsComplementι (paramTuple y φ)) (P.torsor.pullback (offToBase y φ)) S')
    (h : σ.modificationClass hy hV hs hx ⟨φ, S, a⟩ = σ.modificationClass hy hV hs hx ⟨φ, S', a'⟩) :
    ∃ m : MapOver (𝟙 _) S' S, a'.hom ≫ m.hom = a.hom := by
  have hc := (exists_pointCharts (paramTuple_eq_movedPoint hy φ)
    (isDiscToCurve_pointDiscι (movedPoint x φ))).1
  have hD : IsDiscIn V (pointDisc (movedPoint x φ)) := isDiscIn_pointDisc fun _ _ => hx trivial
  have e := (bijective_seriesClass hV hs hD).1 h
  exact TrivialisedTorsor.exists_mapOver_of_toClass_eq hc
    (isPullback_pointBand (paramTuple_eq_movedPoint hy φ)) (σ.bandSection_proj hy φ) a a' e

theorem exists_modification [Algebra.FinitePresentation k H] (φ : P.algebra →ₐ[k] A)
    (c : (torsorGrassmannian (hopfGroup k H)).obj A) :
    ∃ (S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A))
      (a : MapOver (graphsComplementι (paramTuple y φ)) (P.torsor.pullback (offToBase y φ)) S),
      σ.modificationClass hy hV hs hx ⟨φ, S, a⟩ = c := by
  have hc := (exists_pointCharts (paramTuple_eq_movedPoint hy φ)
    (isDiscToCurve_pointDiscι (movedPoint x φ))).1
  have hD : IsDiscIn V (pointDisc (movedPoint x φ)) := isDiscIn_pointDisc fun _ _ => hx trivial
  have : CompactSpace (X ⊗ testScheme A).left := by
    have : CompactSpace (testScheme A).left := inferInstanceAs (CompactSpace (Spec (.of A)))
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.hom (testScheme A).hom)
  obtain ⟨c', rfl⟩ := (bijective_seriesClass hV hs hD).2 c
  obtain ⟨S, a, rfl⟩ := TrivialisedTorsor.exists_toClass_ofPart_eq hc
    (isPullback_pointBand (paramTuple_eq_movedPoint hy φ)) (σ.bandSection_proj hy φ) c'
  exact ⟨S, a, rfl⟩

theorem isPush_id [Algebra.FinitePresentation k H] {M M' : Modification A y P.torsor}
    (h : M.map = M'.map)
    (hc : σ.modificationClass hy hV hs hx M = σ.modificationClass hy hV hs hx M') :
    M.IsPush (AlgHom.id k A) M' := by
  obtain ⟨φ, S, a⟩ := M
  obtain ⟨φ', S', a'⟩ := M'
  obtain rfl : φ = φ' := h
  obtain ⟨m, hm⟩ := σ.exists_mapOver_of_class_eq hy hV hs hx a a' hc
  have e : (offMap y P.torsor (AlgHom.id_comp φ)).hom = 𝟙 _ := Modification.offMap_id _
  exact ⟨AlgHom.id_comp _, (MapOver.idMap S' Modification.whiskerLeft_algHomEquivSpec_id).compOver m
    (Category.comp_id _), (congrArg (a'.hom ≫ ·) (Category.id_comp m.hom)).trans
      (hm.trans ((Category.id_comp _).symm.trans (congrArg (· ≫ a.hom) e.symm)))⟩

/-- **One modification is the inverse image of another** exactly when the parameters and the classes
correspond. -/
theorem isPush_iff [Algebra.FinitePresentation k H] : M.IsPush f.hom M' ↔
    f.hom.comp M.map = M'.map ∧
      (torsorGrassmannian (hopfGroup k H)).map f (σ.modificationClass hy hV hs hx M) =
        σ.modificationClass hy hV hs hx M' := by
  refine ⟨fun h => ⟨h.1, σ.map_modificationClass hy hV hs hx h⟩, fun ⟨h, hc⟩ => ?_⟩
  have h₁ : M.IsPush f.hom (M.push f.hom) := M.isPush_push f.hom
  exact h₁.comp (σ.isPush_id hy hV hs hx (M := M.push f.hom) h
    ((σ.map_modificationClass hy hV hs hx h₁).symm.trans hc))

end PointSection

end SatakeTheory.MainEquivalence

end
