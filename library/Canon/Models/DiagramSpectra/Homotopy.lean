import Canon.Models.DiagramSpectra.Weq

/-!
# Elementary properties of stable equivalences of diagram spectra

Level equivalences are stable equivalences, stable equivalences compose and cancel, and a stable
equivalence between Ω-spectra is inverted in the level homotopy category, so it is bijective on
path components at every level.  A spectrum with one point at every level is a zero object of the
level homotopy category.
-/

open CategoryTheory MonoidalCategory Limits KTop KTopStar Topology DiagramSpectra

noncomputable section

namespace DiagramSpectraModels

universe w

variable {D : Type w} [Category.{0} D] [∀ d e : D, TopologicalSpace (d ⟶ e)] [MonoidalCategory D]
  {S : DMonoid D} (ι : Discrete ℕ ⥤ D) [ι.Monoidal] (θ : S.space.obj (ι.obj ⟨1⟩) ≅ circle)
  {X Y Z : Spectra S}

/-- A level equivalence is a stable equivalence. -/
theorem isStableEquivalence_of_level {f : X ⟶ Y} (hf : levelEquivalences ι f) :
    IsStableEquivalence ι θ f := fun E _ => by
  have : IsIso ((levelEquivalences (S := S) ι).Q.map f) :=
    (levelEquivalences (S := S) ι).Q_inverts f hf
  exact ((asIso ((levelEquivalences (S := S) ι).Q.map f)).homFromEquiv
    (Z := (levelEquivalences (S := S) ι).Q.obj E)).symm.bijective

omit [ι.Monoidal] in
/-- Precomposition with a composite. -/
theorem precomp_comp (f : X ⟶ Y) (g : Y ⟶ Z) (E : Spectra S) :
    (fun u : levelHom ι Z E => (levelEquivalences (S := S) ι).Q.map (f ≫ g) ≫ u) =
      (fun u : levelHom ι Y E => (levelEquivalences (S := S) ι).Q.map f ≫ u) ∘
        fun u : levelHom ι Z E => (levelEquivalences (S := S) ι).Q.map g ≫ u :=
  funext fun u => by rw [Functor.map_comp, Category.assoc]; rfl

/-- A composite of stable equivalences is one. -/
theorem isStableEquivalence_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsStableEquivalence ι θ f)
    (hg : IsStableEquivalence ι θ g) : IsStableEquivalence ι θ (f ≫ g) := fun E hE => by
  rw [precomp_comp]
  exact (hf E hE).comp (hg E hE)

/-- Stable equivalences cancel on the left. -/
theorem isStableEquivalence_of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsStableEquivalence ι θ f) (hfg : IsStableEquivalence ι θ (f ≫ g)) :
    IsStableEquivalence ι θ g := fun E hE => by
  have h := hfg E hE
  rw [precomp_comp] at h
  exact (Function.Bijective.of_comp_iff' (hf E hE) _).1 h

/-- Stable equivalences cancel on the right. -/
theorem isStableEquivalence_of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsStableEquivalence ι θ g) (hfg : IsStableEquivalence ι θ (f ≫ g)) :
    IsStableEquivalence ι θ f := fun E hE => by
  have h := hfg E hE
  rw [precomp_comp] at h
  exact (Function.Bijective.of_comp_iff _ (hg E hE)).1 h

/-- A stable equivalence between Ω-spectra is an isomorphism of the level homotopy category. -/
theorem isIso_of_isStableEquivalence {f : X ⟶ Y} (hf : IsStableEquivalence ι θ f)
    (hX : IsOmegaSpectrum ι θ X) (hY : IsOmegaSpectrum ι θ Y) :
    IsIso ((levelEquivalences (S := S) ι).Q.map f) := by
  obtain ⟨g, hg⟩ := (hf X hX).2 (𝟙 _)
  refine ⟨g, hg, (hf Y hY).1 ?_⟩
  change _ ≫ (g ≫ _) = _ ≫ 𝟙 _
  rw [← Category.assoc]
  exact (congrArg (· ≫ _) hg).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The path components of the `n`-th level. -/
def levelComponents (n : ℕ) : Spectra S ⥤ Type where
  obj X := ZerothHomotopy (level ι X n).obj.right
  map f := ↾(levelMap ι f n).onPathComponents
  map_id _ := by
    ext a
    exact Quotient.inductionOn a fun _ => rfl
  map_comp _ _ := by
    ext a
    exact Quotient.inductionOn a fun _ => rfl

omit [ι.Monoidal] in
/-- Level equivalences induce bijections on path components. -/
theorem levelEquivalences_isInvertedBy (n : ℕ) :
    (levelEquivalences (S := S) ι).IsInvertedBy (levelComponents ι n) := fun _ _ _ hf =>
  (isIso_iff_bijective _).2 (hf n).1

omit [ι.Monoidal] in
/-- The extension of the path components to the level homotopy category has the given values. -/
theorem lift_levelComponents_map (n : ℕ) (f : X ⟶ Y) :
    (Localization.Construction.lift _ (levelEquivalences_isInvertedBy (S := S) ι n)).map
      ((levelEquivalences (S := S) ι).Q.map f) = (levelComponents ι n).map f :=
  (Functor.congr_hom (Localization.Construction.fac (levelComponents (S := S) ι n)
    (levelEquivalences_isInvertedBy ι n)) f).trans
    ((Category.id_comp _).trans (Category.comp_id _))

omit [ι.Monoidal] in
/-- Maps with one image in the level homotopy category agree on path components at every
level. -/
theorem onPathComponents_eq {f g : X ⟶ Y}
    (h : (levelEquivalences (S := S) ι).Q.map f = (levelEquivalences (S := S) ι).Q.map g)
    (n : ℕ) : (levelMap ι f n).onPathComponents = (levelMap ι g n).onPathComponents := by
  have h' := congrArg
    (fun u => (Localization.Construction.lift _ (levelEquivalences_isInvertedBy (S := S) ι n)).map u)
    h
  simp only [lift_levelComponents_map] at h'
  exact funext fun a => congrArg (fun u : (levelComponents ι n).obj X ⟶ _ => u a) h'

/-- A stable equivalence between Ω-spectra is bijective on path components at every level. -/
theorem bijective_onPathComponents {f : X ⟶ Y} (hf : IsStableEquivalence ι θ f)
    (hX : IsOmegaSpectrum ι θ X) (hY : IsOmegaSpectrum ι θ Y) (n : ℕ) :
    Function.Bijective (levelMap ι f n).onPathComponents := by
  have := isIso_of_isStableEquivalence ι θ hf hX hY
  let L := Localization.Construction.lift _ (levelEquivalences_isInvertedBy (S := S) ι n)
  have h : IsIso (L.map ((levelEquivalences (S := S) ι).Q.map f)) := inferInstance
  rw [lift_levelComponents_map] at h
  exact (isIso_iff_bijective _).1 h

/-- The one-point based space. -/
abbrev pointObj : TObj.{0} :=
  ⟨ofPt (kify PUnit.{1}) (toK PUnit.unit), isWH_kify_of_t2 PUnit.unit⟩

/-- The one-point based space has one point. -/
instance subsingleton_pointObj : Subsingleton pointObj.obj.right :=
  ⟨fun _ _ => (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := PUnit.{1})).injective
    (Subsingleton.elim _ _)⟩

variable (S) in
/-- The spectrum with one point at every object. -/
def pointSpectrum : Spectra S where
  space := (Functor.const D).obj pointObj
  isDSpace := ⟨fun _ _ => continuous_of_const fun _ _ => subsingleton_pointObj.elim _ _,
    fun _ _ => subsingleton_pointObj⟩
  σ _ _ := bmk (fun _ => toK PUnit.unit) continuous_const rfl
  σ_natural _ _ _ _ := subsingleton_pointObj.elim _ _
  σ_one _ _ := subsingleton_pointObj.elim _ _
  σ_assoc _ _ _ _ _ _ := subsingleton_pointObj.elim _ _

/-- The constant map at the base points. -/
def zeroMap (X Y : Spectra S) : X ⟶ Y where
  app :=
    { app := fun d => ObjectProperty.homMk
        (bmk (fun _ => base (Y.space.obj d).obj) continuous_const rfl)
      naturality := fun _ _ f => ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
        (hom_ext' fun _ => (ap_base (Y.space.map f).hom).symm)) }
  comm d e _ _ := (congrArg (ap (Y.σ d e).right) (smk_base_left _)).trans (ap_base (Y.σ d e))

/-- A map followed by the constant map is constant. -/
theorem comp_zeroMap (f : X ⟶ Y) (Z : Spectra S) : f ≫ zeroMap Y Z = zeroMap X Z :=
  Spectra.Hom.ext (NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _
    (Under.UnderMorphism.ext (hom_ext' fun _ => rfl))))

/-- The constant map followed by a map is constant. -/
theorem zeroMap_comp (X : Spectra S) (f : Y ⟶ Z) : zeroMap X Y ≫ f = zeroMap X Z :=
  Spectra.Hom.ext (NatTrans.ext (funext fun d => ObjectProperty.hom_ext _
    (Under.UnderMorphism.ext (hom_ext' fun _ => ap_base (f.app.app d).hom))))

/-- The identity of a spectrum with one point at every object is constant. -/
theorem id_eq_zeroMap (h : ∀ d, Subsingleton (Z.space.obj d).obj.right) : 𝟙 Z = zeroMap Z Z :=
  Spectra.Hom.ext (NatTrans.ext (funext fun d => ObjectProperty.hom_ext _
    (Under.UnderMorphism.ext (hom_ext' fun _ => (h d).elim _ _))))

omit [ι.Monoidal] in
/-- There is one class of maps out of a spectrum with one point at every object. -/
theorem subsingleton_levelHom_from (h : ∀ d, Subsingleton (Z.space.obj d).obj.right)
    (Y : Spectra S) : Subsingleton (levelHom ι Z Y) := by
  let W := levelEquivalences (S := S) ι
  let τ : (Functor.const W.Localization).obj (W.Q.obj Z) ⟶ 𝟭 _ :=
    Localization.Construction.natTransExtension
      { app := fun A => W.Q.map (zeroMap Z A)
        naturality := fun A B φ => by
          change 𝟙 _ ≫ W.Q.map (zeroMap Z B) = W.Q.map (zeroMap Z A) ≫ W.Q.map φ
          rw [Category.id_comp, ← W.Q.map_comp, zeroMap_comp] }
  have e : ∀ A, τ.app (W.Q.obj A) = W.Q.map (zeroMap Z A) := fun A =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) A
  have k : ∀ u : levelHom ι Z Y, u = W.Q.map (zeroMap Z Y) := fun u => by
    have hn := τ.naturality u
    erw [e, e, Category.id_comp] at hn
    rw [hn, ← id_eq_zeroMap h, W.Q.map_id]
    exact (Category.id_comp u).symm
  exact ⟨fun u v => by rw [k u, k v]⟩

omit [ι.Monoidal] in
/-- There is one class of maps into a spectrum with one point at every object. -/
theorem subsingleton_levelHom_to (h : ∀ d, Subsingleton (Z.space.obj d).obj.right)
    (Y : Spectra S) : Subsingleton (levelHom ι Y Z) := by
  let W := levelEquivalences (S := S) ι
  let τ : 𝟭 _ ⟶ (Functor.const W.Localization).obj (W.Q.obj Z) :=
    Localization.Construction.natTransExtension
      { app := fun A => W.Q.map (zeroMap A Z)
        naturality := fun A B φ => by
          change W.Q.map φ ≫ W.Q.map (zeroMap B Z) = W.Q.map (zeroMap A Z) ≫ 𝟙 _
          rw [Category.comp_id, ← W.Q.map_comp, comp_zeroMap] }
  have e : ∀ A, τ.app (W.Q.obj A) = W.Q.map (zeroMap A Z) := fun A =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) A
  have k : ∀ u : levelHom ι Y Z, u = W.Q.map (zeroMap Y Z) := fun u => by
    have hn := τ.naturality u
    erw [e, e, Category.comp_id] at hn
    rw [← hn, ← id_eq_zeroMap h, W.Q.map_id]
    exact (Category.comp_id u).symm
  exact ⟨fun u v => by rw [k u, k v]⟩

/-- The spectrum with one point at every object is an Ω-spectrum. -/
theorem isOmegaSpectrum_pointSpectrum : IsOmegaSpectrum ι θ (pointSpectrum S) := fun n => by
  have : Subsingleton (level ι (pointSpectrum S) n).obj.right := subsingleton_pointObj
  have : Subsingleton (Loops ι (pointSpectrum S) (n + 1)) :=
    ⟨fun φ ψ => Subtype.ext (ContinuousMap.ext fun _ => subsingleton_pointObj.elim _ _)⟩
  exact isWeakHomotopyEquiv_of_subsingleton _ (base _)

omit [ι.Monoidal] in
/-- If a spectrum has two path components at a level, its identity is not the constant class. -/
theorem Q_zeroMap_ne_id {E : Spectra S} (n : ℕ) (x : (level ι E n).obj.right)
    (hx : ¬ Joined (base (level ι E n).obj) x) :
    (levelEquivalences (S := S) ι).Q.map (zeroMap E E) ≠ 𝟙 _ := fun h =>
  hx (Quotient.exact (congrFun
    (onPathComponents_eq ι (h.trans ((levelEquivalences (S := S) ι).Q.map_id E).symm) n)
    (ZerothHomotopy.mk x)))

/-- If an Ω-spectrum has two path components at a level, then neither map between it and the
point spectrum is a stable equivalence. -/
theorem not_isStableEquivalence_zeroMap {E : Spectra S} (hE : IsOmegaSpectrum ι θ E) (n : ℕ)
    (x : (level ι E n).obj.right) (hx : ¬ Joined (base (level ι E n).obj) x) :
    ¬ IsStableEquivalence ι θ (zeroMap (pointSpectrum S) E) ∧
      ¬ IsStableEquivalence ι θ (zeroMap E (pointSpectrum S)) := by
  let W := levelEquivalences (S := S) ι
  have hp : ∀ d, Subsingleton ((pointSpectrum S).space.obj d).obj.right :=
    fun _ => subsingleton_pointObj
  have hne : W.Q.map (zeroMap E E) ≠ 𝟙 _ := Q_zeroMap_ne_id ι n x hx
  constructor
  · intro h
    have := subsingleton_levelHom_from ι hp E
    exact hne ((h E hE).1 (Subsingleton.elim _ _))
  · intro h
    obtain ⟨g, hg⟩ := (h E hE).2 (𝟙 _)
    have := subsingleton_levelHom_from ι hp E
    refine hne (Eq.trans ?_ hg)
    rw [← zeroMap_comp E (zeroMap (pointSpectrum S) E), W.Q.map_comp]
    exact congrArg₂ (· ≫ ·) rfl (Subsingleton.elim _ _)

end DiagramSpectraModels
