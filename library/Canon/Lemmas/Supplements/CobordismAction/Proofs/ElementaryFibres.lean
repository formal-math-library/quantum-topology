import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Fibres
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Generated
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Predicates
import Canon.Lemmas.Supplements.CobordismAction.Proofs.PathDetection

/-!
# Homotopy fibres over elementary subdiagrams

Let `η : A ⟶ Z` be a natural map of constructions of spaces with countable support.  Its homotopy
fibres over a subdiagram onto which countable diagrams retract map to those over the whole diagram,
and these maps detect paths.  A map from a small space to a homotopy fibre comes from every
subdiagram above a small one.

## Main results

* `Supplements.detectsPaths_fibre`
* `Supplements.exists_support`, `Supplements.exists_support_fibre`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat CobordismLurie.AnyUniverse

noncomputable section

namespace Supplements

variable {J : Type} [SmallCategory J]

section Detection

variable {A Z : (J ⥤ SSet.{u}) ⥤ SSet.{u}} (η : A ⟶ Z)

/-- Boundaries of simplices are countable. -/
theorem countable_boundary_obj (l : ℕ) (m : SimplexCategoryᵒᵖ) :
    Countable ((∂Δ[l] : SSet.{u}).obj m) :=
  have := countable_stdSimplex_obj.{u} ⦋l⦌ m
  inferInstanceAs (Countable {x : (Δ[l] : SSet.{u}).obj m // x ∈ (∂Δ[l]).obj m})

/-- **Homotopy fibres over elementary subdiagrams detect paths.** -/
theorem detectsPaths_fibre (hA : IsCountablySupportedSpace A) (hZ : IsCountablySupportedSpace Z)
    {X : J ⥤ SSet.{u}} {Y : SubDiagram X} (hY : RetractsCountable Y)
    {z : (Δ[0] : SSet.{u}) ⟶ Z.obj Y.diagram} {z' : (Δ[0] : SSet.{u}) ⟶ Z.obj X}
    (hz : z ≫ Z.map Y.incl = 𝟙 _ ≫ z') :
    DetectsPaths (hoPullback.map (f := η.app Y.diagram) (g := z) (f' := η.app X) (g' := z')
      (A.map Y.incl) (𝟙 _) (Z.map Y.incl) (η.naturality Y.incl).symm hz) := by
  intro l a b p ha hb
  have hT : IsCountablySupportedSpace (fibres η) := .hoPullback _ _ hA hZ hZ
  let K : SSet.{u} := ∂Δ[l]
  have hK : ∀ m, Countable (K.obj m) := countable_boundary_obj l
  have hC : ∀ m, Countable ((Δ[1] ⊗ K : SSet.{u}).obj m) := fun m ↦
    have := countable_stdSimplex_obj.{u} ⦋1⦌ m
    have := hK m
    inferInstanceAs (Countable ((Δ[1] : SSet.{u}).obj m × K.obj m))
  let HK := fibres η ⋙ coyoneda.obj (op K)
  let HC := fibres η ⋙ coyoneda.obj (op (Δ[1] ⊗ K))
  let HZ := Z ⋙ coyoneda.obj (op (Δ[0] : SSet.{u}))
  have hHK : IsCountablySupported HK := hT.hom K hK
  have hHB : IsCountablySupported (Z ⋙ coyoneda.obj (op (Δ[1] ⊗ K))) := hZ.hom _ hC
  let F := FunctorToTypes.prod (FunctorToTypes.prod HK HK) HZ
  let t : (Δ[1] ⊗ K : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  -- being joined by paths over a point is a supported predicate
  have hP : IsSupportedPred (F := F) fun X x ↦ ∃ s : HC.obj X,
      (pathSpace.incl K 0 ≫ s : K ⟶ (fibres η).obj X) = x.1.1 ∧
      (pathSpace.incl K 1 ≫ s : K ⟶ (fibres η).obj X) = x.1.2 ∧
      (s ≫ fibresBase η X : (Δ[1] ⊗ K : SSet.{u}) ⟶ Z.obj X) = t ≫ x.2 := by
    refine .exists_ (hT.hom _ hC) _ (.and ?_ (.and ?_ ?_))
    · exact .eq (F := FunctorToTypes.prod F HC) hHK
        (fun X x ↦ (pathSpace.incl K 0 ≫ x.2 : K ⟶ (fibres η).obj X)) (fun _ x ↦ x.1.1.1)
        (fun _ _ ↦ (Category.assoc _ _ _).symm) fun _ _ ↦ rfl
    · exact .eq (F := FunctorToTypes.prod F HC) hHK
        (fun X x ↦ (pathSpace.incl K 1 ≫ x.2 : K ⟶ (fibres η).obj X)) (fun _ x ↦ x.1.1.2)
        (fun _ _ ↦ (Category.assoc _ _ _).symm) fun _ _ ↦ rfl
    · refine .eq (F := FunctorToTypes.prod F HC) hHB
        (fun X x ↦ (x.2 ≫ fibresBase η X : (Δ[1] ⊗ K : SSet.{u}) ⟶ Z.obj X))
        (fun X x ↦ (t ≫ x.1.2 : (Δ[1] ⊗ K : SSet.{u}) ⟶ Z.obj X)) (fun f x ↦ ?_)
        fun _ _ ↦ (Category.assoc _ _ _).symm
      exact (Category.assoc _ _ _).trans ((congrArg (x.2 ≫ ·) (map_fibresBase η f)).trans
        (Category.assoc _ _ _).symm)
  have hF : IsCountablySupported F :=
    (hHK.prod hHK).prod (hZ.hom _ (countable_stdSimplex_obj ⦋0⦌))
  let y : F.obj Y.diagram := ((a ≫ toFibres η z, b ≫ toFibres η z), z)
  obtain ⟨s, hs₀, hs₁, hs⟩ := hP.of_incl hF hY y (by
    refine ⟨MonoidalClosed.uncurry p ≫ toFibres η z', ?_, ?_, ?_⟩
    · change pathSpace.incl K 0 ≫ _ ≫ _ = (a ≫ toFibres η z) ≫ (fibres η).map Y.incl
      rw [← Category.assoc, ← pathSpace.comp_ev, ← ha, Category.assoc, Category.assoc,
        map_comp_toFibres]
    · change pathSpace.incl K 1 ≫ _ ≫ _ = (b ≫ toFibres η z) ≫ (fibres η).map Y.incl
      rw [← Category.assoc, ← pathSpace.comp_ev, ← hb, Category.assoc, Category.assoc,
        map_comp_toFibres]
    · refine (comp_toFibres_base η _).trans ?_
      change _ = t ≫ z ≫ Z.map Y.incl
      rw [hz, Category.id_comp, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ hoPullback.snd _ _) t])
  refine ⟨MonoidalClosed.curry (ofFibres η s t hs), ?_, ?_⟩ <;>
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry] <;>
    refine toFibres_cancel η ?_ <;>
    rw [Category.assoc, ofFibres_comp]
  exacts [hs₀.symm, hs₁.symm]

end Detection

section Support

/-- Injective maps of cospans induce injective maps of homotopy fibre products. -/
theorem mono_hoPullback_map {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') [Mono α] [Mono β] [Mono γ]
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') : Mono (hoPullback.map α β γ hf hg) := by
  refine ⟨fun s t h ↦ hoPullback.hom_ext ?_ ?_ ?_⟩
  · rw [← cancel_mono α, Category.assoc, Category.assoc, ← hoPullback.map_fst _ _ _ hf hg,
      reassoc_of% h]
  · rw [← cancel_mono β, Category.assoc, Category.assoc, ← hoPullback.map_snd _ _ _ hf hg,
      reassoc_of% h]
  · rw [← cancel_mono ((ihom Δ[1]).map γ), Category.assoc, Category.assoc,
      ← hoPullback.map_path _ _ _ hf hg, reassoc_of% h]

/-- Levelwise homotopy fibre products keep injective maps. -/
theorem mono_hoPullbackFunctor_map {F G H : (J ⥤ SSet.{u}) ⥤ SSet.{u}} (f : F ⟶ H) (g : G ⟶ H)
    {X X' : J ⥤ SSet.{u}} (φ : X ⟶ X') [Mono (F.map φ)] [Mono (G.map φ)] [Mono (H.map φ)] :
    Mono ((hoPullbackFunctor f g).map φ) :=
  mono_hoPullback_map _ _ _ (f.naturality φ).symm (g.naturality φ).symm

variable {G A Z : (J ⥤ SSet.{u}) ⥤ SSet.{u}} {X : J ⥤ SSet.{u}}

/-- **Small support**: a map from a small simplicial set to the value of a construction with
countable support comes from every subdiagram above a small one. -/
theorem exists_support (hG : IsCountablySupportedSpace G)
    (hm : ∀ Y : SubDiagram X, Mono (G.map Y.incl)) {K : SSet.{u}}
    (hK : ∀ m, Small.{0} (K.obj m)) (s : K ⟶ G.obj X) :
    ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y : SubDiagram X, T ≤ Y →
      ∃ s' : K ⟶ G.obj Y.diagram, s' ≫ G.map Y.incl = s := by
  choose W f b hW hb using fun p : Σ m, K.obj m ↦ (hG p.1).exists_preimage X (s.app p.1 p.2)
  have := hK
  refine ⟨⨆ p, SubDiagram.range (f p), isSmall_iSup fun p ↦ isSmall_range _ fun K m ↦
    have := hW p K m
    inferInstance, fun Y hY ↦ ?_⟩
  have hr : ∀ p, SubDiagram.range (f p) ≤ Y := fun p ↦
    (le_iSup (fun p ↦ SubDiagram.range (f p)) p).trans hY
  let g : ∀ p, W p ⟶ Y.diagram := fun p ↦ SubDiagram.toRange (f p) ≫ SubDiagram.mapLe (hr p)
  have hg : ∀ p, g p ≫ Y.incl = f p := fun p ↦ by
    rw [Category.assoc, SubDiagram.mapLe_incl, SubDiagram.toRange_incl]
  let v : ∀ m, K.obj m → (G.obj Y.diagram).obj m := fun m x ↦ (G.map (g ⟨m, x⟩)).app m (b ⟨m, x⟩)
  have hv : ∀ m x, (G.map Y.incl).app m (v m x) = s.app m x := fun m x ↦ by
    rw [← hb ⟨m, x⟩, ← hg ⟨m, x⟩]
    exact (Functor.map_comp_apply (G ⋙ (evaluation _ _).obj m) (g ⟨m, x⟩) Y.incl _).symm
  have hi : ∀ m, Function.Injective ((G.map Y.incl).app m) := fun m ↦ by
    have := hm Y
    exact (mono_iff_injective _).1 inferInstance
  let s' : K ⟶ G.obj Y.diagram :=
    { app := fun m ↦ ↾v m
      naturality := fun m m' φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hi m' <|
        (hv m' _).trans ((NatTrans.naturality_apply s φ x).trans
          ((congrArg _ (hv m x).symm).trans (NatTrans.naturality_apply (G.map Y.incl) φ _).symm)) }
  exact ⟨s', SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hv m x⟩

/-- **Small support in homotopy fibres.** -/
theorem exists_support_fibre (η : A ⟶ Z) (hA : IsCountablySupportedSpace A)
    (hZ : IsCountablySupportedSpace Z) (hAm : ∀ Y : SubDiagram X, Mono (A.map Y.incl))
    (hZm : ∀ Y : SubDiagram X, Mono (Z.map Y.incl)) {z' : (Δ[0] : SSet.{u}) ⟶ Z.obj X}
    {K : SSet.{u}} (hK : ∀ m, Small.{0} (K.obj m)) (s : K ⟶ hoPullback (η.app X) z') :
    ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y : SubDiagram X, T ≤ Y →
      ∀ (z : (Δ[0] : SSet.{u}) ⟶ Z.obj Y.diagram) (hz : z ≫ Z.map Y.incl = 𝟙 _ ≫ z'),
        ∃ s' : K ⟶ hoPullback (η.app Y.diagram) z, s' ≫ hoPullback.map (A.map Y.incl) (𝟙 _)
          (Z.map Y.incl) (η.naturality Y.incl).symm hz = s := by
  obtain ⟨T, hT, h⟩ := exists_support (G := fibres η) (X := X) (.hoPullback _ _ hA hZ hZ)
    (fun Y ↦ by
      have := hAm Y
      have := hZm Y
      exact mono_hoPullbackFunctor_map _ _ _) hK (s ≫ toFibres η z')
  refine ⟨T, hT, fun Y hY z hz ↦ ?_⟩
  obtain ⟨t, ht⟩ := h Y hY
  have := hZm Y
  have hb : t ≫ fibresBase η Y.diagram = SSet.stdSimplex.isTerminalObj₀.from _ ≫ z := by
    rw [← cancel_mono (Z.map Y.incl), Category.assoc, Category.assoc, ← map_fibresBase,
      reassoc_of% ht, toFibres_base, hz, Category.id_comp, ← Category.assoc]
    congr 1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨ofFibres η t _ hb, toFibres_cancel η ?_⟩
  rw [Category.assoc, map_comp_toFibres, ← Category.assoc, ofFibres_comp, ht]

end Support

end Supplements

end
