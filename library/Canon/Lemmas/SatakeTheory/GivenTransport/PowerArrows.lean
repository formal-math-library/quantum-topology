import Canon.Lemmas.LanglandsTheory.Family.UniversalHomotopy
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators
import Canon.Lemmas.SatakeTheory.PowerFamily.FunctorFamilies

/-!
# Natural transformations between functors to sections at parts

A natural transformation between functors from `L` to the sections at the parts of a chain is an
arrow between sections at these parts of the family of functors from `L`.

## Main results

* `SatakeTheory.exists_powerArrow`
* `SatakeTheory.isUniversalValue_of_iso`
* `SatakeTheory.exists_iso_valueHom_powerValue`: the values at the objects of `L`.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- A map of simplicial sets keeps the agreement of two arrows up to an isomorphism over an
identity. -/
theorem exists_iso_map_heq {X Y : SSet.{w}} {r : Y ⟶ X} {D : Type*} [Category* D]
    {P : ((truncation 2).obj X).HomotopyCategory ⥤ D}
    {Q : ((truncation 2).obj Y).HomotopyCategory ⥤ D}
    (hr : mapHomotopyCategory ((truncation 2).map r) ⋙ P = Q) {a b x : Y _⦋0⦌} {a' b' x' : X _⦋0⦌}
    (ha : a' = r.app _ a) (hb : b' = r.app _ b) (hx : x' = r.app _ x)
    {v : HomotopyCategory.mk (V := (truncation 2).obj Y) a ⟶ HomotopyCategory.mk b}
    {θ : HomotopyCategory.mk (V := (truncation 2).obj Y) x ⟶ HomotopyCategory.mk b}
    {v' : HomotopyCategory.mk (V := (truncation 2).obj X) a' ⟶ HomotopyCategory.mk b'}
    {θ' : HomotopyCategory.mk (V := (truncation 2).obj X) x' ⟶ HomotopyCategory.mk b'}
    (hv' : v' ≍ (mapHomotopyCategory ((truncation 2).map r)).map v)
    (hθ : θ' ≍ (mapHomotopyCategory ((truncation 2).map r)).map θ)
    (h : ∃ ξ : HomotopyCategory.mk (V := (truncation 2).obj Y) a ≅ HomotopyCategory.mk x,
      (∃ e, Q.map ξ.hom = eqToHom e) ∧ v ≍ ξ.hom ≫ θ) :
    ∃ ξ : HomotopyCategory.mk (V := (truncation 2).obj X) a' ≅ HomotopyCategory.mk x',
      (∃ e, P.map ξ.hom = eqToHom e) ∧ v' ≍ ξ.hom ≫ θ' := by
  subst hr ha hb hx
  obtain ⟨ξ, hξ, hv⟩ := h
  refine ⟨(mapHomotopyCategory ((truncation 2).map r)).mapIso ξ, hξ, ?_⟩
  rw [eq_of_heq hv', eq_of_heq hθ, eq_of_heq hv]
  exact heq_of_eq ((mapHomotopyCategory ((truncation 2).map r)).map_comp _ _)

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W L : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {x y : SubOperation π σ} {f : x ⟶ y}

/-- The positions of a map of parts start at those of its source. -/
theorem partsPositions_zero (f : x ⟶ y) :
    (partsPositions (partEdge f)).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      positionsVertex x :=
  congrArg ((nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app _)
    ((yonedaEquiv_symm_app_zero _).trans (nerve.edgeMk f).src_eq)

/-- They end at those of its target. -/
theorem partsPositions_one (f : x ⟶ y) :
    (partsPositions (partEdge f)).app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      positionsVertex y :=
  congrArg ((nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app _)
    ((yonedaEquiv_symm_app_one _).trans (nerve.edgeMk f).tgt_eq)

/-- **Natural transformations are arrows** between sections of the family of functors. -/
theorem exists_powerArrow [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
    (t : PartTransport ω β f) {u : (sectionsOn (powerProj p L) (partSpace.base ω β x)) _⦋0⦌}
    {v : (sectionsOn (powerProj p L) (partSpace.base ω β y)) _⦋0⦌}
    (hu : pointedSetAt _ _ u = positionsVertex x) (hv : pointedSetAt _ _ v = positionsVertex y)
    (Φ : L ⊗ Δ[1] ⟶ sectionsOn p (partSpace.base ω β x))
    (hΦ : Φ ≫ coCartesianSectionsProj p _ = snd _ _ ≫ partsPositions (partEdge f))
    (h₀ : ι₀ ≫ Φ = functorAt hp u) (h₁ : ι₁ ≫ Φ = functorAt hp v ≫ t.restrict p) :
    ∃ e : Edge u ((t.restrict (powerProj p L)).app _ v),
      (PartSections.index ω β (powerProj p L) x).IsHomLift ((SubOperation.toFinPtd σ).map f)
        (HomotopyCategory.homMk e.toTruncated :
          (HomotopyCategory.mk u : PartSections ω β (powerProj p L) x) ⟶
            (t.pullFunctor (powerProj p L)).obj (HomotopyCategory.mk v)) ∧
      ∀ l : L _⦋0⦌, (sectionsAtObject _ hp l).app _ e.edge =
        SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ Φ) := by
  obtain ⟨e, he, hl⟩ := exists_edge_functorAt hp Φ (partsPositions (partEdge f)) hΦ h₀
    (h₁.trans (functorAt_sectionsPullback hp _ _ v).symm) ((partsPositions_zero f).trans hu.symm)
    ((partsPositions_one f).trans (hv.symm.trans (pointedSetAt_sectionsPullback _ _ v).symm))
  exact ⟨e, isHomLift_homMk _ e _ (he.trans (yonedaEquiv_partsPositions f)), hl⟩

/-- A value that is universal up to an isomorphism over the identity is universal. -/
theorem isUniversalValue_of_iso {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
    (h : PartTransport ω β f) {a : PartSections ω β p x} {b : PartSections ω β p y}
    (hb : valueObj hs y = b) (ξ : valueObj hs x ≅ a)
    (hξ : ∃ e, (PartSections.index ω β p x).map ξ.hom = eqToHom e)
    {θ : a ⟶ (h.pullFunctor p).obj b} (hθ : h.valueHom hs ≍ ξ.hom ≫ θ) {m : FinPtd.{w}}
    {ψ : (SubOperation.toFinPtd σ).obj y ⟶ m}
    (hu : IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p y)
      (h.pullFunctor p) ((SubOperation.toFinPtd σ).map f) ψ θ) : IsUniversalValue hs f ψ := by
  subst hb
  obtain ⟨e, hξ⟩ := hξ
  have h₁ := h.isHomLift_valueHom hs
  have hx := IsHomLift.domain_eq (PartSections.index ω β p x)
    ((SubOperation.toFinPtd σ).map f) (h.valueHom hs)
  have hy : (PartSections.index ω β p y).obj (valueObj hs y) = (SubOperation.toFinPtd σ).obj y :=
    IsHomLift.codomain_eq (PartSections.index ω β p x)
      ((SubOperation.toFinPtd σ).map f) (h.valueHom hs)
  have : (PartSections.index ω β p x).IsHomLift (𝟙 _) ξ.hom :=
    IsHomLift.of_fac' _ _ _ hx (e.symm.trans hx) (by rw [hξ]; simp)
  have : (PartSections.index ω β p y).IsHomLift (𝟙 _) (𝟙 (valueObj hs y)) := IsHomLift.id hy
  exact ⟨h, (isUniversalOver_iff_of_square ξ.hom (𝟙 _) (by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact eq_of_heq hθ)).2 hu⟩

/-- The arrow of a transport at an object of `L` agrees with the value there of an arrow that agrees
with that of the section with values in functors from `L`. -/
theorem exists_iso_valueHom_powerValue [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) {s : partPoints ω σ ⟶ relativeDiagrams p L}
    (hs : IsCorrespondenceSection ω β (powerProj p L) σ s) (l : L _⦋0⦌)
    (hl : IsCorrespondenceSection ω β p σ (s ≫ powerValue p l)) (h : PartTransport ω β f)
    {u : (sectionsOn (powerProj p L) (partSpace.base ω β x)) _⦋0⦌}
    {v : (sectionsOn (powerProj p L) (partSpace.base ω β y)) _⦋0⦌}
    (hv : SSet.yonedaEquiv (partValue y hs) = v) (e : Edge u ((h.restrict (powerProj p L)).app _ v))
    (he : ∃ ξ : valueObj hs x ≅ HomotopyCategory.mk u,
      (∃ d, (PartSections.index ω β (powerProj p L) x).map ξ.hom = eqToHom d) ∧
      h.valueHom hs ≍ ξ.hom ≫ HomotopyCategory.homMk e.toTruncated)
    {u' : (sectionsOn p (partSpace.base ω β x)) _⦋0⦌}
    {v' : (sectionsOn p (partSpace.base ω β y)) _⦋0⦌}
    (hu' : u' = (sectionsAtObject _ hp l).app _ u) (hv' : v' = (sectionsAtObject _ hp l).app _ v)
    (e' : Edge u' ((h.restrict p).app _ v'))
    (he' : (sectionsAtObject _ hp l).app _ e.edge = e'.edge) :
    valueObj hl y = HomotopyCategory.mk v' ∧ ∃ ξ : valueObj hl x ≅ HomotopyCategory.mk u',
      (∃ d, (PartSections.index ω β p x).map ξ.hom = eqToHom d) ∧
      h.valueHom hl ≍ ξ.hom ≫ HomotopyCategory.homMk e'.toTruncated := by
  subst hv
  have hend := partValue_powerValue hp hs l hl y
  obtain rfl : v' = SSet.yonedaEquiv (partValue y hl) := hv'.trans hend.symm
  refine ⟨rfl, ?_⟩
  refine exists_iso_map_heq (r := sectionsAtObject (partSpace.base ω β x ▷ NFin.{w}) hp l)
    (b := (h.restrict (powerProj p L)).app _ (SSet.yonedaEquiv (partValue y hs)))
    ((mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg (indexFunctor (D := FinPtd.{w})) (sectionsAtObject_proj hp l)))
    (partValue_powerValue hp hs l hl x) ?_ hu' ?_ ?_ he
  · exact (congrArg ((h.restrict p).app _) hend).trans
      (sectionsPullback_app_sectionsAtObject hp h.target h.target_base l _)
  · exact valueHom_powerValue hp hs l hl h
  · exact homMk_heq_of_edge_eq _ e e' he'

end SatakeTheory

end
