import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FunctionMaps
import Canon.Lemmas.MainEquivalence.DirectImage.VerticalPaths

/-!
# Direct images do not see homotopies

Two maps over `V` that are joined by a homotopy over `V` pull functions back in the same way, so
they give one map of the direct images of the structure sheaves. In particular a map from an affine
prestack is known, for this purpose, from the image of its universal point.

## Main result

* `SatakeTheory.MainEquivalence.directImageMap_eq_of_edge`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {V P P' : Prestack k} {π : P ⟶ V}
  (hπ : leftFibrations (Hom.points π)) {π' : P' ⟶ V}
  {G : ColoursQCoh hm P ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm π ⊣ G)
  {G' : ColoursQCoh hm P' ⥤ ColoursQCoh hm V} (adj' : pullbackColourMap hm π' ⊣ G')

theorem directImageMap_congr {h h' : P' ⟶ P} (e : h = h') (w : h ≫ π = π') (w' : h' ≫ π = π') :
    directImageMap adj adj' h w = directImageMap adj adj' h' w' := by
  subst e
  rfl

/-- The two ends of the paths over `V` give one map of direct images. -/
theorem directImageMap_start {Q : ColoursQCoh hm (verticalPaths π hπ) ⥤ ColoursQCoh hm V}
    (a : pullbackColourMap hm (verticalPaths.start π hπ ≫ π) ⊣ Q) :
    directImageMap adj a (verticalPaths.start π hπ) rfl =
      directImageMap adj a (verticalPaths.finish π hπ) (verticalPaths.start_comp π hπ).symm := by
  have hc : verticalPaths.refl π hπ ≫ verticalPaths.start π hπ ≫ π = π := by
    rw [← Category.assoc, verticalPaths.refl_start, Category.id_comp]
  have key : ∀ (r : verticalPaths π hπ ⟶ P) (hr : r ≫ π = verticalPaths.start π hπ ≫ π),
      verticalPaths.refl π hπ ≫ r = 𝟙 P →
      directImageMap adj a r hr ≫ directImageMap a adj (verticalPaths.refl π hπ) hc = 𝟙 _ :=
    fun r hr hcr => (directImageMap_comp adj a adj r hr _ hc
      (by rw [hcr, Category.id_comp])).symm.trans
        ((directImageMap_congr adj adj hcr _ _).trans (directImageMap_id adj))
  have := isIso_directImageMap adj a _ rfl (verticalPaths.isEquivalence_start π hπ)
  have h := key _ rfl (verticalPaths.refl_start π hπ)
  have h' := key _ (verticalPaths.start_comp π hπ).symm (verticalPaths.refl_finish π hπ)
  have : IsIso (directImageMap a adj (verticalPaths.refl π hπ) hc) := by
    rw [IsIso.eq_inv_of_hom_inv_id h]
    infer_instance
  exact (cancel_mono (directImageMap a adj (verticalPaths.refl π hπ) hc)).1 (h.trans h'.symm)

variable (hm) in
theorem exists_adjunction_start {G : ColoursQCoh hm P ⥤ ColoursQCoh hm V}
    (adj : pullbackColourMap hm π ⊣ G) :
    ∃ Q, Nonempty (pullbackColourMap hm (verticalPaths.start π hπ ≫ π) ⊣ Q) := by
  have : (pullbackColourMap hm (verticalPaths.start π hπ)).IsEquivalence :=
    isEquivalence_pullbackColourMap hm _ (verticalPaths.isEquivalence_start π hπ)
  exact ⟨_, ⟨(adj.comp (pullbackColourMap hm (verticalPaths.start π hπ)).asEquivalence.toAdjunction
    ).ofNatIsoLeft (pullbackColourMapComp hm _ π)⟩⟩

/-- The two ends of a family of paths over `V` give one map of direct images. -/
theorem directImageMap_comp_start (H : P' ⟶ verticalPaths π hπ)
    (w : (H ≫ verticalPaths.start π hπ) ≫ π = π')
    (w' : (H ≫ verticalPaths.finish π hπ) ≫ π = π') :
    directImageMap adj adj' (H ≫ verticalPaths.start π hπ) w =
      directImageMap adj adj' (H ≫ verticalPaths.finish π hπ) w' := by
  obtain ⟨Q, ⟨a⟩⟩ := exists_adjunction_start hm hπ adj
  have hH : H ≫ verticalPaths.start π hπ ≫ π = π' := by rw [← Category.assoc, w]
  rw [directImageMap_comp adj a adj' _ rfl H hH, directImageMap_comp adj a adj' _
    (verticalPaths.start_comp π hπ).symm H hH, directImageMap_start]

include hπ

/-- Homotopic maps over `V` give one map of direct images. -/
theorem directImageMap_eq_of_homotopy (h h' : P' ⟶ P) (w : h ≫ π = π') (w' : h' ≫ π = π')
    (H : P'.points ⊗ Δ[1] ⟶ P.points) (h₀ : ι₀ ≫ H = Hom.points h) (h₁ : ι₁ ≫ H = Hom.points h')
    (hH : H ≫ Hom.points π = fst _ _ ≫ Hom.points π') :
    directImageMap adj adj' h w = directImageMap adj adj' h' w' := by
  let c := VerticalPath.curry (Hom.points π) H hH
  have hc₀ : c ≫ VerticalPath.source (Hom.points π) = Hom.points h := by
    rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, h₀]
  have hc₁ : c ≫ VerticalPath.target (Hom.points π) = Hom.points h' := by
    rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, h₁]
  let F : P' ⟶ verticalPaths π hπ := ObjectProperty.homMk (Over.homMk c (by
    change c ≫ VerticalPath.source (Hom.points π) ≫ P.proj = P'.proj
    rw [← Category.assoc, hc₀, Hom.points_proj]))
  have e₀ : F ≫ verticalPaths.start π hπ = h :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hc₀)
  have e₁ : F ≫ verticalPaths.finish π hπ = h' :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hc₁)
  exact (directImageMap_congr adj adj' e₀.symm w (by rw [e₀, w])).trans
    ((directImageMap_comp_start hπ adj adj' F _ (by rw [e₁, w'])).trans
      (directImageMap_congr adj adj' e₁ _ w'))

/-- **Direct images do not see homotopies**: maps over `V` that carry a strongly initial point to
points joined by an edge over an identity give one map of direct images. -/
theorem directImageMap_eq_of_edge (h h' : P' ⟶ P) (w : h ≫ π = π') (w' : h' ≫ π = π')
    {x : P'.points _⦋0⦌} (hx : IsStronglyInitial x)
    (e : Edge ((Hom.points h).app _ x) ((Hom.points h').app _ x))
    (he : (Hom.points π).app _ e.edge = V.points.σ 0 ((Hom.points π').app _ x)) :
    directImageMap adj adj' h w = directImageMap adj adj' h' w' := by
  obtain ⟨y, hs, ht⟩ := VerticalPath.exists_of_edge e he
  have hp : leftFibrations (VerticalPath.proj (Hom.points π)) := by
    rw [← VerticalPath.source_comp]
    exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.antitone_rlp (fun _ _ i hi => leftAnodyne_le_monomorphisms i
        (leftHornInclusions_le_leftAnodyne i hi)) _ hπ.rlp_monomorphisms_source) hπ
  have hy : (VerticalPath.proj (Hom.points π)).app _ y = (Hom.points π').app _ x := by
    rw [← VerticalPath.source_comp]
    exact (congrArg ((Hom.points π).app _) hs).trans (congrArg (fun f => (Hom.points f).app _ x) w)
  obtain ⟨F, hF, hFx⟩ := hp.exists_map_of_isStronglyInitial (Hom.points π') hx y hy
  have hF₀ : (F ≫ VerticalPath.source (Hom.points π)) ≫ Hom.points π = Hom.points π' := by
    rw [Category.assoc, VerticalPath.source_comp, hF]
  have hF₁ : (F ≫ VerticalPath.target (Hom.points π)) ≫ Hom.points π = Hom.points π' := by
    rw [Category.assoc, VerticalPath.target_comp, hF]
  let F' : P' ⟶ verticalPaths π hπ := ObjectProperty.homMk (Over.homMk F (by
    change F ≫ VerticalPath.source (Hom.points π) ≫ P.proj = P'.proj
    rw [← Hom.points_proj π, ← Hom.points_proj π', ← hF₀]
    rfl))
  have w₀ : (F' ≫ verticalPaths.start π hπ) ≫ π = π' :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hF₀)
  have w₁ : (F' ≫ verticalPaths.finish π hπ) ≫ π = π' :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hF₁)
  have key : ∀ (g g' : P' ⟶ P) (v : g ≫ π = π') (v' : g' ≫ π = π'),
      (Hom.points g).app _ x = (Hom.points g').app _ x →
      directImageMap adj adj' g v = directImageMap adj adj' g' v' := fun g g' v v' hg => by
    have hv : Hom.points g ≫ Hom.points π = Hom.points π' := congrArg Hom.points v
    obtain ⟨H, h₀, h₁, hH⟩ := hπ.exists_homotopy_of_isStronglyInitial hx (Hom.points g)
      (Hom.points g') (hv.trans (congrArg Hom.points v').symm) hg
    exact directImageMap_eq_of_homotopy hπ adj adj' g g' v v' H h₀ h₁ (hv ▸ hH)
  refine (key h _ w w₀ ?_).trans ((directImageMap_comp_start hπ adj adj' F' w₀ w₁).trans
    (key _ h' w₁ w' ?_))
  · exact hs.symm.trans (congrArg _ hFx.symm)
  · exact (congrArg _ hFx).trans ht

end SatakeTheory.MainEquivalence

end
