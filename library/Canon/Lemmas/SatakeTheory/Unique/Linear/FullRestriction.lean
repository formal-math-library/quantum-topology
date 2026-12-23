import Canon.Lemmas.InfinityCat.FullyFaithfulOntoFull
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.PresentableTensor.Reflects
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Squares

/-!
# Trivial fibrations between full subcategories

A map that restricts to a trivial fibration from a full subcategory of its source to a full
subcategory of its target is fully faithful on the former: the mapping spaces, equivalences and
commutative squares there are those of the values.

## Main results

* `SatakeTheory.exists_filler_mapSpace_of_full`: spheres in mapping spaces are filled if those of the
  values are.
* `SatakeTheory.exists_edge_of_full`: edges between the values lift.
* `SatakeTheory.isInvertibleEdge_of_full`, `SatakeTheory.isSquare_of_full`: the map reflects invertible
  edges and commutative squares.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace SatakeTheory

/-- Equivalences reflect commutative squares. -/
theorem isSquare_of_isEquivalence {Z Y : SSet.{w}} {F : Z ⟶ Y} (hF : IsEquivalence F)
    {x y z w : Z _⦋0⦌} (p : Edge x y) (q : Edge y w) (r : Edge x z) (s : Edge z w)
    (h : IsSquare (F.app _ p.edge) (F.app _ q.edge) (F.app _ r.edge) (F.app _ s.edge)) :
    IsSquare p.edge q.edge r.edge s.edge := by
  have := hF.1
  have := hF.2.1
  have := isEquivalence_hoFunctor_map hF
  exact (isSquare_iff p q r s).2 ((hoFunctor.map F).toFunctor.map_injective
    ((Functor.map_comp _ _ _).trans (((isSquare_iff (p.map F) (q.map F) (r.map F) (s.map F)).1
      h).trans (Functor.map_comp _ _ _).symm)))

variable {S S' : SSet.{w}} {F : S ⟶ S'} {G : Set (S _⦋0⦌)} {G' : Set (S' _⦋0⦌)}
  {g : (InfinityCat.fullSubcomplex S G : SSet.{w}) ⟶ (InfinityCat.fullSubcomplex S' G' : SSet.{w})}
  (hg : g ≫ (InfinityCat.fullSubcomplex S' G').ι = (InfinityCat.fullSubcomplex S G).ι ≫ F)
  (hg' : (MorphismProperty.monomorphisms SSet.{w}).rlp g)
include hg hg'

/-- Maps into the mapping spaces lift. -/
theorem exists_lift_mapSpaceMap_of_full {y z : S _⦋0⦌} (hy : y ∈ G) (hz : z ∈ G) {L : SSet.{w}}
    (K : L.Subcomplex) (a : (K : SSet.{w}) ⟶ S.mapSpace y z)
    (b : L ⟶ S'.mapSpace (F.app _ y) (F.app _ z)) (h : a ≫ mapSpaceMap F y z = K.ι ≫ b) :
    ∃ t : L ⟶ S.mapSpace y z, K.ι ≫ t = a ∧ t ≫ mapSpaceMap F y z = b := by
  obtain ⟨y, rfl⟩ : ∃ y' : (InfinityCat.fullSubcomplex S G : SSet.{w}) _⦋0⦌,
      (InfinityCat.fullSubcomplex S G).ι.app _ y' = y :=
    ⟨⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z' : (InfinityCat.fullSubcomplex S G : SSet.{w}) _⦋0⦌,
      (InfinityCat.fullSubcomplex S G).ι.app _ z' = z :=
    ⟨⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩, rfl⟩
  obtain ⟨a', -, ha'⟩ := exists_lift_mapSpaceMap (𝟙 _) (Category.id_comp _)
    (fun _ _ => inferInstance) y z (⊥ : (K : SSet.{w}).Subcomplex)
    ((Subcomplex.isInitialBot).to _) a ((Subcomplex.isInitialBot).hom_ext _ _)
  have hc : ∀ {Z : SSet.{w}} (t : Z ⟶ SSet.mapSpace _ y z),
      (t ≫ mapSpaceMap (InfinityCat.fullSubcomplex S G).ι y z) ≫ mapSpaceMap F _ _ =
        t ≫ mapSpaceMap ((InfinityCat.fullSubcomplex S G).ι ≫ F) y z := fun t =>
    mapSpace.hom_ext (by
      rw [arrows_comp_mapSpaceMap, arrows_comp_mapSpaceMap]
      exact (Category.assoc _ _ _).trans (arrows_comp_mapSpaceMap _ _).symm)
  obtain ⟨t, ht, ht'⟩ := exists_lift_mapSpaceMap g hg (fun i hi => hg' i hi) y z K a' b
    ((hc a').symm.trans ((congrArg (· ≫ mapSpaceMap F _ _) ha').trans h))
  refine ⟨t ≫ mapSpaceMap _ y z, ?_, (hc t).trans ht'⟩
  rw [reassoc_of% ht, ha']

/-- Spheres in the mapping spaces are filled if those between the values are. -/
theorem exists_filler_mapSpace_of_full {y z : S _⦋0⦌} (hy : y ∈ G) (hz : z ∈ G) {n : ℕ}
    (h : ∀ β : (∂Δ[n] : SSet.{w}) ⟶ S'.mapSpace (F.app _ y) (F.app _ z),
      ∃ σ : Δ[n] ⟶ S'.mapSpace (F.app _ y) (F.app _ z), ∂Δ[n].ι ≫ σ = β)
    (β : (∂Δ[n] : SSet.{w}) ⟶ S.mapSpace y z) :
    ∃ σ : Δ[n] ⟶ S.mapSpace y z, ∂Δ[n].ι ≫ σ = β := by
  obtain ⟨σ, hσ⟩ := h (β ≫ mapSpaceMap F y z)
  exact (exists_lift_mapSpaceMap_of_full hg hg' hy hz ∂Δ[n] β σ hσ.symm).imp fun _ h => h.1

/-- Edges between the values lift. -/
theorem exists_edge_of_full {y z : S _⦋0⦌} (hy : y ∈ G) (hz : z ∈ G)
    (e : Edge (F.app _ y) (F.app _ z)) : ∃ e' : Edge y z, F.app _ e'.edge = e.edge := by
  obtain ⟨b, rfl⟩ := mapSpace.edge_bijective.2 e
  obtain ⟨t, -, rfl⟩ := exists_lift_mapSpaceMap_of_full hg hg' hy hz
    (⊥ : (Δ[0] : SSet.{w}).Subcomplex) ((Subcomplex.isInitialBot).to _) b
    ((Subcomplex.isInitialBot).hom_ext _ _)
  refine ⟨mapSpace.edge t, ?_⟩
  change _ = SSet.yonedaEquiv (lift (𝟙 Δ[1]) _ ≫ mapSpace.arrows (t ≫ mapSpaceMap F y z))
  rw [arrows_comp_mapSpaceMap, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

variable [Quasicategory S] [Quasicategory S']

/-- Edges are invertible if those between the values are. -/
theorem isInvertibleEdge_of_full {e : S _⦋1⦌} (h₁ : S.δ 1 e ∈ G) (h₀ : S.δ 0 e ∈ G)
    (he : S'.IsInvertibleEdge (F.app _ e)) : S.IsInvertibleEdge e := by
  have hF := isEquivalence_of_trivialFibration g fun n => hg' _ (.infer_property _)
  let E : (InfinityCat.fullSubcomplex S G : SSet.{w}) _⦋1⦌ :=
    ⟨e, mem_fullSubcomplex_of_edge (Edge.mk' e) h₁ h₀⟩
  have hE : (g.app _ E).1 = F.app _ e :=
    congrArg (fun f : (InfinityCat.fullSubcomplex S G : SSet.{w}) ⟶ S' => f.app _ E) hg
  obtain ⟨I⟩ := (isInvertibleEdge_fullSubcomplex (g.app _ E)
    (CobordismGeneral.Localisation.isInvertibleEdge_mk' (hE ▸ he))).nonempty_invStruct
  exact LocalizationExistence.isInvertibleEdge_app (InfinityCat.fullSubcomplex S G).ι
    (hF.isInvertibleEdge_of_app (e := E) ⟨I.ofEq rfl⟩)

/-- Squares commute if those of the values do. -/
theorem isSquare_of_full {x y z w : S _⦋0⦌} (hx : x ∈ G) (hy : y ∈ G) (hz : z ∈ G) (hw : w ∈ G)
    (p : Edge x y) (q : Edge y w) (r : Edge x z) (s : Edge z w)
    (h : IsSquare (F.app _ p.edge) (F.app _ q.edge) (F.app _ r.edge) (F.app _ s.edge)) :
    IsSquare p.edge q.edge r.edge s.edge := by
  have hF := isEquivalence_of_trivialFibration g fun n => hg' _ (.infer_property _)
  have hm : ∀ {a : S _⦋0⦌}, a ∈ G → a ∈ (InfinityCat.fullSubcomplex S G).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2
  let E : ∀ {a b : S _⦋0⦌} (ha : a ∈ G) (hb : b ∈ G) (e : Edge a b), Edge
      (X := (InfinityCat.fullSubcomplex S G : SSet.{w})) ⟨a, hm ha⟩ ⟨b, hm hb⟩ := fun ha hb e =>
    Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e ha hb⟩ (Subtype.ext e.src_eq)
      (Subtype.ext e.tgt_eq)
  have hE : ∀ {a b : S _⦋0⦌} (ha : a ∈ G) (hb : b ∈ G) (e : Edge a b),
      (g.app _ (E ha hb e).edge).1 = F.app _ e.edge := fun ha hb e =>
    congrArg (fun f : (InfinityCat.fullSubcomplex S G : SSet.{w}) ⟶ S' => f.app _ (E ha hb e).edge)
      hg
  obtain ⟨σ, τ, h₁, h₂, h₃, h₄, h₅⟩ := h
  have hm' : ∀ {a b : S _⦋0⦌} (ha : a ∈ G) (hb : b ∈ G) (e : Edge a b) {f : S' _⦋1⦌},
      f = F.app _ e.edge → f ∈ (InfinityCat.fullSubcomplex S' G').obj (op ⦋1⦌) :=
    fun ha hb e _ hf => Set.mem_of_eq_of_mem (hf.trans (hE ha hb e).symm) (g.app _ _).2
  exact (isSquare_of_isEquivalence hF (E hx hy p) (E hy hw q) (E hx hz r) (E hz hw s)
    ⟨⟨σ, CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero G' σ (hm' hx hy p h₁)
        (hm' hy hw q h₂)⟩,
      ⟨τ, CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero G' τ (hm' hx hz r h₃)
        (hm' hz hw s h₄)⟩,
      Subtype.ext (h₁.trans (hE hx hy p).symm), Subtype.ext (h₂.trans (hE hy hw q).symm),
      Subtype.ext (h₃.trans (hE hx hz r).symm), Subtype.ext (h₄.trans (hE hz hw s).symm),
      Subtype.ext h₅⟩).map (InfinityCat.fullSubcomplex S G).ι

end SatakeTheory
