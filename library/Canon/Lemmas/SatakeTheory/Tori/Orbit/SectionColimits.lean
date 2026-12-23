import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.InfinityCat.RelativeColimitTransport
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Colimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FibreSections

/-!
# Colimits of sections over one object

Let `p : E ⟶ T` be a coCartesian fibration and `t : T ⟶ S`.  If the fibres of `p` over the fibre of
`t` at `s` have colimits of a shape and the transports between them preserve these, the sections of
`p` along `t` over `s` have such colimits, computed value by value.

See more: Lurie, *Higher topos theory*, Proposition 5.1.2.2.

## Main results

* `SatakeTheory.SectionFamily.isCocomplete_fibre`: the sections have small colimits.
* `SatakeTheory.SectionFamily.preservesSmallColimits_fibreValue`: the values preserve them.
* `SatakeTheory.SectionFamily.preservesSmallColimits_of_fibreValue`: functors to the sections.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace SatakeTheory.SectionFamily

variable {S T E L : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {s : S _⦋0⦌}
  [Quasicategory (fibre t s : SSet.{u})] (hp : IsCoCartesianFibration p)

section Shape

variable (hL : ∀ a : (fibre t s : SSet.{u}) _⦋0⦌,
    HasColimitsOfShape L (fibre p ((fibre t s).ι.app _ a) : SSet.{u}))
  (hF : ∀ {a b : (fibre t s : SSet.{u}) _⦋0⦌} (f : Edge a b),
    ∃ F, IsAssociatedFunctor p (f.map (fibre t s).ι) F ∧ PreservesColimitsOfShape L F)

include hp hL hF

/-- Colimits of all sections of the base change to the fibre. -/
theorem exists_colimits_sections : HasColimitsOfShape L (fibre (proj t p) s : SSet.{u}) ∧
    ∀ a, PreservesColimitsOfShape L (fibreValue (t := t) (p := p) (s := s) a) := by
  let sq := IsPullback.of_hasPullback p (fibre t s).ι
  let p' := pullback.snd p (fibre t s).ι
  have hp' : IsCoCartesianFibration p' := .of_isPullback sq hp
  have hT := fun c hc => relativeCones.isColimitInFibre_of_isCoCartesianPath (L := L) hp'
    (fun {a b} f => by
      obtain ⟨F, hFf, hFL⟩ := hF f
      exact ⟨_, hFf.of_isPullback sq, hFL.iso_comp_iso _ (fibreIsoOfIsPullback sq b).symm⟩) c hc
  have hw := relativeCones.exists_isColimitInFibre (q := p') (L := L) fun a =>
    (hL a).of_iso (fibreIsoOfIsPullback sq a).symm
  let P : Set (((ihom (fibre t s : SSet.{u})).obj (pullback p (fibre t s).ι)) _⦋0⦌) := Set.univ
  have hP : ∀ v ∈ (sections p' (𝟙 _)).obj (op ⦋0⦌), (v ∈ P ↔ ∀ e ∈ (∅ : Set _),
      IsCoCartesianEdge p' (((homVertexEquiv _ _).symm v).app _ e)) := fun v _ =>
    iff_of_true trivial fun _ h => absurd h (Set.notMem_empty _)
  let i : (fullSections p' (𝟙 _) P : SSet.{u}) ≅ (sections p' (𝟙 _) : SSet.{u}) :=
    Subcomplex.eqToIso (inf_eq_left.2 fun _ _ _ _ => trivial)
  refine ⟨?_, fun a => ?_⟩
  · refine HasColimitsOfShape.of_iso (i ≪≫ (sectionsIso sq).symm) fun d => ?_
    obtain ⟨h, x, hd, hh, -⟩ := exists_isColimitCocone_fullSections hp' hT hw hP d
    exact ⟨h, x, hd, hh⟩
  · obtain ⟨φ, hφ⟩ := exists_fibreValue_eq sq a
    rw [hφ]
    exact (preservesColimitsOfShape_fullSectionsValue hp' hT hw hP a).iso_comp_iso
      (sectionsIso sq ≪≫ i.symm) φ

end Shape

variable (hfib : ∀ a : (fibre t s : SSet.{u}) _⦋0⦌,
    SSet.IsCocomplete.{w} (fibre p ((fibre t s).ι.app _ a) : SSet.{u}))
  (hF : ∀ {a b : (fibre t s : SSet.{u}) _⦋0⦌} (f : Edge a b),
    ∃ F, IsAssociatedFunctor p (f.map (fibre t s).ι) F ∧ SSet.PreservesSmallColimits.{w} F)

include hp hfib hF

/-- Colimits of a small shape. -/
theorem exists_smallColimits_sections (hL : ∀ n, Small.{w} (L.obj n)) :
    HasColimitsOfShape L (fibre (proj t p) s : SSet.{u}) ∧
      ∀ a, PreservesColimitsOfShape L (fibreValue (t := t) (p := p) (s := s) a) := by
  have := hp.1
  have := quasicategory_fibre p
  refine exists_colimits_sections hp (fun a => hasColimitsOfShape_of_isCocomplete (hfib a) hL)
    fun f => ?_
  obtain ⟨F, hFf, hFc⟩ := hF f
  exact ⟨F, hFf, (preservesSmallColimits_iff F).1 hFc L hL⟩

/-- **The sections over a vertex have small colimits.** -/
theorem isCocomplete_fibre [Quasicategory (fibre (proj t p) s : SSet.{u})] :
    SSet.IsCocomplete.{w} (fibre (proj t p) s : SSet.{u}) :=
  isCocomplete_of_hasColimitsOfShape fun _ hL => (exists_smallColimits_sections hp hfib hF hL).1

/-- **The values of sections preserve small colimits.** -/
theorem preservesSmallColimits_fibreValue [Quasicategory (fibre (proj t p) s : SSet.{u})]
    (a : (fibre t s : SSet.{u}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{w} (fibreValue (t := t) (p := p) (s := s) a) := by
  have := hp.1
  have := quasicategory_fibre p
  exact (preservesSmallColimits_iff _).2 fun L hL =>
    (exists_smallColimits_sections hp hfib hF hL).2 a

omit hp hfib hF [Quasicategory (fibre t s : SSet.{u})] in
/-- **A functor to the sections over an object preserves small colimits** if all its values do. -/
theorem preservesSmallColimits_of_fibreValue {O D : Type u} [Category.{0} O] [Category.{0} D]
    {π : D ⥤ O} [π.IsFibered] {q : E ⟶ nerve D} (hq : IsCoCartesianFibration q)
    {s : (nerve O) _⦋0⦌}
    (hfib : ∀ a : (fibre (nerveMap π) s : SSet.{u}) _⦋0⦌,
      SSet.IsCocomplete.{w} (fibre q ((fibre (nerveMap π) s).ι.app _ a) : SSet.{u}))
    (hF : ∀ {a b : (fibre (nerveMap π) s : SSet.{u}) _⦋0⦌} (f : Edge a b),
      ∃ F, IsAssociatedFunctor q (f.map (fibre (nerveMap π) s).ι) F ∧
        SSet.PreservesSmallColimits.{w} F) {C : SSet.{u}} [Quasicategory C]
    {f : C ⟶ (fibre (proj (nerveMap π) q) s : SSet.{u})}
    (hf : ∀ a, SSet.PreservesSmallColimits.{w} (f ≫ fibreValue a)) :
    SSet.PreservesSmallColimits.{w} f := by
  have := hq.1
  have := quasicategory_fibre q
  have := innerFibration_nerveMap π
  have := innerFibration_proj (π := π) hq.1
  have := quasicategory_fibre (nerveMap π) s
  have := quasicategory_fibre (proj (nerveMap π) q) s
  exact preservesSmallColimits_of_jointlyConservative (fun a => fibreValue a)
    (fun e he => isInvertibleEdge_of_fibreValue hq e he) (isCocomplete_fibre hq hfib hF)
    (fun a => preservesSmallColimits_fibreValue hq hfib hF a) hf

end SatakeTheory.SectionFamily
