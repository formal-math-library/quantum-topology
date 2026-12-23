import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.PartChange
import Canon.Lemmas.SatakeTheory.Existence.Middle.Transport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.PartPaths

/-!
# Universal values along paths

A section over the operations has an arrow between its values for every space of points with paths
over a map of parts.  Such an arrow is universal when the value of the section over this map is and
the space has the sections of the points over the first part.  A functor that is bijective on the
arrows from an object to values keeps universal arrows.

## Main definitions and results

* `MainEquivalence.mapPath`: images of paths.
* `MainEquivalence.valueHom_comp_map`: arrows of pulled back sections.
* `MainEquivalence.isUniversalOver_valueHom`: universal values along paths.
* `MainEquivalence.isUniversalOver_map_of_existsUnique`
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

section Paths

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W W' K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
  {x y : SubOperation π σ} {f : x ⟶ y}

/-- Equal edges have equal classes. -/
theorem homMk_heq {X : SSet.{w}} {x y x' y' : X _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (h : e.edge = e'.edge) :
    HomotopyCategory.homMk e.toTruncated ≍ HomotopyCategory.homMk e'.toTruncated := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  obtain rfl : e = e' := SSet.Edge.ext h
  rfl

/-- The starts of restricted paths. -/
theorem comp_source_eq {d : K ⟶ partSpace ω x} (G : PartPath β a f d) {K' : SSet.{w}} {a' : K' ⟶ B}
    {v : K' ⟶ K} {d' : K' ⟶ partSpace ω x} (G' : PartPath β a' f d')
    (h : v ▷ Δ[1] ≫ G.path = G'.path) : v ≫ d = d' := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [← G'.ι₀_path, ← h, ι₀_comp_assoc, G.ι₀_path, Category.assoc]

/-- The images of paths under a map of spaces. -/
def mapPath (g : W' ⟶ W) (hω : g ≫ ω = ω') (hβ : g ≫ β = β') {d' : K ⟶ partSpace ω' x}
    (G' : PartPath β' a f d') : PartPath β a f (d' ≫ operationPointsMap hω _) where
  target := G'.target ≫ operationPointsMap hω _
  path := G'.path ≫ g
  path_toOperation := by rw [Category.assoc, hω, G'.path_toOperation]
  path_base := by rw [Category.assoc, hβ, G'.path_base]
  ι₀_path := by
    rw [← Category.assoc, G'.ι₀_path, Category.assoc, Category.assoc, operationPointsMap_snd]
  ι₁_path := by
    rw [← Category.assoc, G'.ι₁_path, Category.assoc, Category.assoc, operationPointsMap_snd]

/-- **The arrow of paths of a pulled back section** is that of their images. -/
theorem valueHom_comp_map (g : W' ⟶ W) (hω : g ≫ ω = ω') (hβ : g ≫ β = β')
    {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s) {d' : K ⟶ partSpace ω' x}
    (G' : PartPath β' a f d') :
    G'.valueHom (hs.comp_map p g hω hβ) ≍ (mapPath g hω hβ G').valueHom hs := by
  let G := mapPath g hω hβ G'
  refine homMk_heq (G'.valueEdge _) (G.valueEdge hs) (congrArg SSet.yonedaEquiv ?_)
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [uncurry_partsValue, uncurry_partsValue, ← Category.assoc]
    refine congrArg (· ≫ s) (pullback.hom_ext ?_ ?_)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (pullback.lift_snd _ _ _)).trans ?_)))
      exact (pullback.lift_snd _ _ _).symm
  · rw [partsValue_proj, partsValue_proj]

/-- The arrow of paths lies over the map of positions. -/
theorem isHomLift_valueHom {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
    {d : K ⟶ partSpace ω x} (G : PartPath β a f d) :
    (sectionsIndex p a).IsHomLift ((SubOperation.toFinPtd σ).map f) (G.valueHom hs) := by
  refine isHomLift_homMk _ (G.valueEdge hs) _ ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv
    (partsValue_proj (partEdge f) G.path G.path_toOperation _ G.path_base hs)).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The value of a pulled back section. -/
theorem valueObj_comp_map [Quasicategory (B ⊗ NFin.{w})] (g : W' ⟶ W) (hω : g ≫ ω = ω')
    (hβ : g ≫ β = β') {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
    (x : SubOperation π σ) :
    valueObj (hs.comp_map p g hω hβ) x =
      (sectionsFunctor p (operationPointsMap hω _) (operationPointsMap_base hω hβ _)).obj
        (valueObj hs x) := by
  have hΦ : partPoints.map g hω σ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (𝟭 _) :=
    pullback.lift_fst _ _ _
  have hΦβ : partPoints.map g hω σ ≫ pullback.snd _ _ ≫ β = pullback.snd _ _ ≫ β' :=
    (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hβ))
  have e : partChange (partPoints.map g hω σ) (𝟭 _) hΦ x = operationPointsMap hω _ := by
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    refine (congrArg (toPoints _ σ x ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ g) (pullback.lift_snd _ _ _)
  refine (congrArg HomotopyCategory.mk (partValue_partChange _ (𝟭 _) hΦ hΦβ rfl
    (hs.comp_map p g hω hβ) hs rfl x)).symm.trans ?_
  exact Functor.congr_obj (sectionsFunctor_congr p e
    (partChange_base _ (𝟭 _) hΦ hΦβ x) _) (valueObj hs x)

/-- **Universal values along paths**: the arrow of paths on a space that contains the points of a
part, and has the same sections, is universal when the value is. -/
theorem isUniversalOver_valueHom {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
    {d : K ⟶ partSpace ω x} (G : PartPath β a f d) {K₀ : SSet.{w}} (i : K₀ ≅ partSpace ω x)
    {a₀ : K₀ ⟶ B} (hi : i.hom ≫ partSpace.base ω β x = a₀) {κ : K₀ ⟶ K} (hκ : κ ≫ a = a₀)
    [(sectionsFunctor p κ hκ).Full] [(sectionsFunctor p κ hκ).Faithful] {T : PartTransport ω β f}
    (h : κ ▷ Δ[1] ≫ G.path = i.hom ▷ Δ[1] ≫ T.path) {c : FinPtd.{w}}
    {ψ : (SubOperation.toFinPtd σ).obj y ⟶ c}
    (hT : IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p y)
      (T.pullFunctor p) ((SubOperation.toFinPtd σ).map f) ψ (T.valueHom hs)) :
    IsUniversalOver (sectionsIndex p a) (PartSections.index ω β p y)
      (sectionsFunctor p G.target G.target_base) ((SubOperation.toFinPtd σ).map f) ψ
      (G.valueHom hs) := by
  have := isEquivalence_sectionsFunctor_of_iso p i hi
  let G₀ := PartPath.ofTransport i.hom T hi
  have e₁ := G.map_valueHom hs hκ G₀ h
  have e₂ := PartPath.valueHom_ofTransport hs T hi
  have e₃ := G.comp_target_eq G₀ h
  have e₄ := comp_source_eq G G₀ h
  have h₁ := (IsUniversalOver.map_iff (sectionsFunctor_index p i.hom hi)).2 hT
  have h₂ : IsUniversalOver (sectionsIndex p a₀) (PartSections.index ω β p y)
      (sectionsFunctor p G.target G.target_base ⋙ sectionsFunctor p κ hκ)
      ((SubOperation.toFinPtd σ).map f) ψ ((sectionsFunctor p κ hκ).map (G.valueHom hs)) :=
    (isUniversalOver_congr (R := T.pullFunctor p ⋙ sectionsFunctor p i.hom hi)
      (θ := (sectionsFunctor p i.hom hi).map (T.valueHom hs))
      ((sectionsFunctor_comp_eq _ _ G₀.target_base e₃).trans
        (sectionsFunctor_comp_eq _ _ G₀.target_base rfl).symm)
      (Functor.congr_obj (sectionsFunctor_comp_eq G.source_base hκ hi e₄) _).symm
      (e₂.symm.trans e₁.symm)).1 h₁
  exact (IsUniversalOver.map_iff (sectionsFunctor_index p κ hκ)).1 h₂

end Paths

section Detected

variable {C C' C₁ D : Type*} [Category* C] [Category* C'] [Category* C₁] [Category* D] {P : C ⥤ D}
  {P' : C' ⥤ D} {P₁ : C₁ ⥤ D} {R : C' ⥤ C} {E : C ⥤ C₁}

/-- A functor that is bijective on the arrows from an object to values keeps universal arrows. -/
theorem isUniversalOver_map_of_existsUnique (hR : R ⋙ P = P') {a b c : D} {φ : a ⟶ b} {ψ : b ⟶ c}
    {x : C} {y : C'} {θ : x ⟶ R.obj y} (hθ : P.IsHomLift φ θ) (hu : IsUniversalOver P P' R φ ψ θ)
    (h : ∀ ⦃W : C'⦄ (g : E.obj x ⟶ E.obj (R.obj W)), P₁.IsHomLift (φ ≫ ψ) g →
      ∃! r : x ⟶ R.obj W, P.IsHomLift (φ ≫ ψ) r ∧ E.map r = g) :
    IsUniversalOver P₁ P' (R ⋙ E) φ ψ (E.map θ) := by
  subst hR
  intro W g hg
  obtain ⟨r, ⟨hr, rfl⟩, hr'⟩ := h g hg
  obtain ⟨f, ⟨hf, rfl⟩, hf'⟩ := hu r hr
  refine ⟨f, ⟨hf, (E.map_comp _ _).symm⟩, fun f' ⟨h₁, h₂⟩ =>
    hf' f' ⟨h₁, hr' _ ⟨?_, (E.map_comp _ _).trans h₂⟩⟩⟩
  have : P.IsHomLift ψ (R.map f') := isHomLift_map_of_comp R P ψ f'
  infer_instance

end Detected

end MainEquivalence

end
