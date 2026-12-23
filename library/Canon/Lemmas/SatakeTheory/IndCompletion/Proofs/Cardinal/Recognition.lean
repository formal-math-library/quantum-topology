import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.SatakeTheory.IndCompletion.Proofs.Cardinal.MapSpaces
import Canon.SatakeTheory.CardinalIndCompletion

/-!
# Recognition of `Ind_κ(C)`

Let `j : C ⟶ I` exhibit `I` as the completion of `C` under small `κ`-filtered colimits, and let
`F : I ⟶ D` be a `κ`-continuous extension of `f : C ⟶ D`.  If `f` is fully faithful with
`κ`-compact values, so is `F` fully faithful; and `F` is an equivalence exactly when `f` exhibits
such a completion as well.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.11.

## Main results

* `SatakeTheory.IndCompletion.isFullyFaithful_of_isCardinalContinuous`: the first part.
* `SatakeTheory.IndCompletion.isEquivalence_iff_isCardinalIndCompletion`: the second part.
-/

universe w u

open CategoryTheory Simplicial Opposite Cardinal
open SSet hiding Homotopy IsFullyFaithful fullSubcomplex
open InfinityCat
open FoundationalLemmas.FullyFaithful (isFullyFaithful_iff_infinityCat)

namespace SatakeTheory.IndCompletion

variable {κ : Cardinal.{w}} {C I D : SSet.{u}} [Quasicategory D] {j : C ⟶ I} {F : I ⟶ D}

/-- A `κ`-continuous functor out of a completion of `C` under small `κ`-filtered colimits is fully
faithful if its restriction to `C` is fully faithful with `κ`-compact values. -/
theorem isFullyFaithful_of_isCardinalContinuous (hκ : ℵ₀ ≤ κ) (hj : IsCardinalIndCompletion κ j)
    (hF : IsCardinalContinuous κ F) (hjF : IsFullyFaithful (j ≫ F))
    (hc : ∀ x : C _⦋0⦌, SSet.IsCardinalCompact κ (F.app _ (j.app _ x))) : IsFullyFaithful F := by
  obtain ⟨_, _, -, hff, hjc, hgen⟩ := hj
  rw [isFullyFaithful_iff_infinityCat] at hff
  have hgen₂ : ∀ x y : C _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap F (j.app _ x) (j.app _ y)) := fun x y ↦ by
    have := kanComplex_homSpace_of_quasicategory (X := I) (j.app _ x) (j.app _ y)
    have := kanComplex_homSpace_of_quasicategory (X := D) (F.app _ (j.app _ x))
      (F.app _ (j.app _ y))
    let M : homSpace I (j.app _ x) (j.app _ y) ⟶
      homSpace D (F.app _ (j.app _ x)) (F.app _ (j.app _ y)) := mapSpaceMap F _ _
    obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := isFullyFaithful_iff.1 hff x y
    obtain ⟨g', ⟨H₁'⟩, ⟨H₂'⟩⟩ := isFullyFaithful_iff.1 hjF x y
    refine Export.isHomotopyEquivalence_of_isWeakEquivalence (f := M)
      ((Canon.IsWeakEquivalence.comp_iff_right
        (Canon.IsWeakEquivalence.of_homotopy_inverse (mapSpaceMap j x y) g H₁ H₂)).1 ?_)
    exact (mapSpaceMap_comp_eq j F x y).symm ▸
      Canon.IsWeakEquivalence.of_homotopy_inverse _ g' H₁' H₂'
  have hgen₁ : ∀ (x : C _⦋0⦌) (y : I _⦋0⦌), InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap F (j.app _ x) y) := fun x ↦
    hgen (fun y ↦ InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F (j.app _ x) y))
      (Set.forall_mem_range.2 (hgen₂ x))
      fun K hKs p c hK hcol hk ↦ isHomotopyEquivalence_mapSpaceMap_of_isCardinalCompact hκ F _
        (hjc x) (hc x) hKs hK hcol (hF K hKs p c hK hcol) hk
  exact isFullyFaithful_iff.2 fun x y ↦
    hgen (fun x ↦ InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y))
    (Set.forall_mem_range.2 fun x ↦ hgen₁ x y) (fun K hKs p c hK hcol hk ↦
      isHomotopyEquivalence_mapSpaceMap_coconeApex F hcol (hF K hKs p c hK hcol) y hk) x

/-- A class of objects that is stable under small `κ`-filtered colimits is stable under isomorphism
in the homotopy category. -/
theorem mem_of_vertexIso {P : Set (D _⦋0⦌)}
    (hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ D)
      (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
        (∀ k : K _⦋0⦌, p.app _ k ∈ P) → coconeApex c ∈ P)
    {a b : D _⦋0⦌} (h : D.VertexIso a b) (ha : a ∈ P) : b ∈ P := by
  obtain ⟨m⟩ := h
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso m
  obtain ⟨c, hc, rfl⟩ := exists_isColimitCocone_point he
  have : ∀ n, Subsingleton ((Δ[0] : SSet.{u}).obj n) := fun n ↦
    ⟨fun x y ↦ SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  exact hP _ (fun n ↦ inferInstance) _ c (isCardinalFiltered_point _) hc fun k ↦ by
    rwa [SSet.const_app_vertex]

/-- The essential image of a fully faithful `κ`-continuous functor out of an infinity-category that
admits small `κ`-filtered colimits is stable under small `κ`-filtered colimits. -/
theorem coconeApex_mem_imageClosure [Quasicategory I] (hI : HasCardinalFilteredColimits κ I)
    (hF : IsCardinalContinuous κ F) (hff : IsFullyFaithful F) {K : SSet.{u}}
    (hKs : ∀ n, Small.{w} (K.obj n)) {p : K ⟶ D} {c : (coconeSpace p) _⦋0⦌}
    (hK : SSet.IsCardinalFiltered κ K) (hc : SSet.IsColimitCocone c)
    (hk : ∀ k : K _⦋0⦌, p.app _ k ∈ imageClosure F) : coconeApex c ∈ imageClosure F := by
  let ι := (fullSubcomplex D (imageClosure F)).ι
  let F₀ := toImageClosure F
  have hF₀ : IsEquivalence F₀ := by
    refine isEquivalence_of_isFullyFaithful_of_essSurj (isFullyFaithful_of_fullInclusion
      (isFullInclusion_infinityCat_fullSubcomplex _) (by rwa [toImageClosure_ι])) fun d ↦ ?_
    obtain ⟨a, ha⟩ := (vertex_mem_fullSubcomplex_iff (X := D) _).1 d.2
    obtain ⟨m⟩ := vertexIso_fullSubcomplex (a := F₀.app _ a) (b := d) ha
    exact ⟨a, exists_isInvertibleEdge_of_iso m⟩
  obtain ⟨-, -, G, -, hG⟩ := hF₀
  let p₀ : K ⟶ (fullSubcomplex D (imageClosure F) : SSet.{u}) :=
    Subcomplex.lift p (range_le_fullSubcomplex p hk)
  have hp : AreNaturallyEquivalent ((p₀ ≫ G) ≫ F) p := by
    have h := (hG.comp_right ι).comp_left p₀
    simp only [F₀, ι, p₀, Category.assoc, toImageClosure_ι, Category.id_comp,
      Subcomplex.lift_ι] at h
    rwa [Category.assoc]
  obtain ⟨c', hc'⟩ := hI K hKs hK (p₀ ≫ G)
  have h₁ : IsColimitCocone (coconeCylinder c' ≫ F) (F.app _ (coconeApex c')) := by
    have h := isColimitCocone_of_sset ((mapsToColimit_iff F c').1 (hF K hKs _ c' hK hc'))
    rwa [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap] at h
  obtain ⟨h', hh', hcol'⟩ := exists_isColimitCocone_of_areNaturallyEquivalent h₁
    (p := p) (by rwa [← Category.assoc, ι₀_coconeCylinder])
  obtain ⟨e, he⟩ := hcol'.exists_isInvertibleEdge (isColimitCocone_of_sset hc)
    (by rw [hh', ι₀_coconeCylinder])
  exact ⟨coconeApex c', nonempty_hoIso_of_edge e he⟩

/-- **Recognition of `Ind_κ(C)`.**  A `κ`-continuous extension of `f : C ⟶ D` to a completion of `C`
under small `κ`-filtered colimits is an equivalence exactly when `f` exhibits such a completion. -/
theorem isEquivalence_iff_isCardinalIndCompletion (hκ : ℵ₀ ≤ κ) (hj : IsCardinalIndCompletion κ j)
    (hD : HasCardinalFilteredColimits κ D) (hF : IsCardinalContinuous κ F) {f : C ⟶ D}
    (he : AreNaturallyEquivalent (j ≫ F) f) :
    IsEquivalence F ↔ IsCardinalIndCompletion κ f := by
  obtain ⟨_, _, hI, hff, hjc, hgen⟩ := id hj
  rw [isFullyFaithful_iff_infinityCat] at hff
  have hiso : ∀ x : C _⦋0⦌, D.VertexIso (F.app _ (j.app _ x)) (f.app _ x) := fun x ↦
    vertexIso_app_of_areNaturallyEquivalent he x
  have hiso' : ∀ x : C _⦋0⦌, D.VertexIso (f.app _ x) (F.app _ (j.app _ x)) := fun x ↦
    vertexIso_app_of_areNaturallyEquivalent he.symm x
  constructor
  · intro h
    have hjF : IsFullyFaithful (j ≫ F) := isFullyFaithful_iff_isHomEquivalence.2
      ((isFullyFaithful_iff_isHomEquivalence.1 hff).comp
        (isFullyFaithful_iff_isHomEquivalence.1 h.isFullyFaithful))
    refine ⟨inferInstance, inferInstance, hD,
      (isFullyFaithful_iff_infinityCat f).2 (hjF.of_areNaturallyEquivalent he), fun x ↦
      isCardinalCompact_of_vertexIso (hiso' x) (h.isCardinalCompact_app (hjc x)),
      fun P hP hcl d ↦ ?_⟩
    obtain ⟨-, -, G, -, h₂⟩ := h
    refine mem_of_vertexIso hcl (vertexIso_app_of_areNaturallyEquivalent h₂ d)
      (hgen (fun x ↦ P (F.app _ x))
        (Set.forall_mem_range.2 fun x ↦ mem_of_vertexIso hcl (hiso' x) (hP _ ⟨x, rfl⟩))
        (fun K hKs p c hK hc hk ↦ ?_) _)
    have h := hcl K hKs (p ≫ F) _ hK ((mapsToColimit_iff F c).1 (hF K hKs p c hK hc)) hk
    rwa [coconeApex_coconeSpaceMap] at h
  · rintro ⟨_, _, -, hf, hfc, hfg⟩
    have hFf : IsFullyFaithful F := isFullyFaithful_of_isCardinalContinuous hκ hj hF
      (((isFullyFaithful_iff_infinityCat f).1 hf).of_areNaturallyEquivalent he.symm) fun x ↦
        isCardinalCompact_of_vertexIso (hiso x) (hfc x)
    refine isEquivalence_of_isFullyFaithful_of_essSurj hFf fun d ↦ ?_
    obtain ⟨a, ⟨m⟩⟩ := hfg (· ∈ imageClosure F)
      (Set.forall_mem_range.2 fun x ↦ ⟨j.app _ x, hiso x⟩)
      (fun K hKs p c hK hc hk ↦ coconeApex_mem_imageClosure hI hF hFf hKs hK hc hk) d
    exact ⟨a, exists_isInvertibleEdge_of_iso m⟩

end SatakeTheory.IndCompletion
