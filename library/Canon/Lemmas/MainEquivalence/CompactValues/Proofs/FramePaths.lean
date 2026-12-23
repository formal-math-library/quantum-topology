import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelOfDictionary
import Canon.Lemmas.MainEquivalence.CompactValues.FrameSystems
import Canon.Lemmas.MainEquivalence.Isogeny.ConstantPaths

/-!
# The paths of local systems

Let `v : BM ⟶ BL` be a map of prestacks and `σ` a family of local systems with values in `BM`.  The
local systems with an isomorphism of their image in `BL` with that of `σ` are a base change of the
paths of local systems with values in `BL`.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_pathsEnds`: pairs of points with a path between their
  images are a base change of paths.
* `SatakeTheory.MainEquivalence.exists_framePaths`: the paths of local systems.
-/

universe u

open CategoryTheory Limits SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsTheory
  LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Pairs of points with a path between their images** are the base change of paths. -/
theorem isPullback_pathsEnds {k : Type u} [CommRing k] {Y U V : Prestack k} {f : Y ⟶ V} {g : U ⟶ V}
    {q : fibreProduct f g ⟶ fibreProduct (𝟙 V) (𝟙 V)}
    (h₁ : q ≫ fibreProduct.fst (𝟙 V) (𝟙 V) = fibreProduct.fst f g ≫ f)
    (h₂ : q ≫ fibreProduct.snd (𝟙 V) (𝟙 V) = fibreProduct.snd f g ≫ g)
    (h₃ : q.hom.left ≫ fibreProduct.path (𝟙 V) (𝟙 V) = fibreProduct.path f g) :
    IsPullback (Hom.points q)
      (Hom.points (Prestack.prod.lift (fibreProduct.fst f g) (fibreProduct.snd f g)))
      (Hom.points (pathsEnds V)) (Hom.points (Prestack.prod.map f g)) := by
  have w : q ≫ pathsEnds V = Prestack.prod.lift (fibreProduct.fst f g) (fibreProduct.snd f g) ≫
      Prestack.prod.map f g := by
    refine toProd_ext ?_ ?_
    · rw [Category.assoc, pathsEnds_fst, h₁, Category.assoc, Prestack.prod.map_fst, lift_fst_comp]
    · rw [Category.assoc, pathsEnds_snd, h₂, Category.assoc, Prestack.prod.map_snd, lift_snd_comp]
  have hl₁ : Hom.points (Prestack.prod.lift (fibreProduct.fst f g) (fibreProduct.snd f g)) ≫
      Hom.points (Prestack.prod.fst Y U) = Hom.points (fibreProduct.fst f g) :=
    fibreProduct.left_congr (lift_component_fst _ _)
  have hl₂ : Hom.points (Prestack.prod.lift (fibreProduct.fst f g) (fibreProduct.snd f g)) ≫
      Hom.points (Prestack.prod.snd Y U) = Hom.points (fibreProduct.snd f g) :=
    fibreProduct.left_congr (lift_component_snd _ _)
  refine IsPullback.mk' (fibreProduct.left_congr w) (fun T φ φ' hq hl => ?_) fun T α β h => ?_
  · refine fibreProduct.hom_ext_left ?_ ?_ ?_
    · exact (congrArg (φ ≫ ·) hl₁.symm).trans ((congrArg (· ≫ _) hl).trans
        (congrArg (φ' ≫ ·) hl₁))
    · exact (congrArg (φ ≫ ·) hl₂.symm).trans ((congrArg (· ≫ _) hl).trans
        (congrArg (φ' ≫ ·) hl₂))
    · rw [← h₃]
      exact congrArg (· ≫ fibreProduct.path (𝟙 V) (𝟙 V)) hq
  · have hm₁ : Hom.points (Prestack.prod.map f g) ≫ Hom.points (Prestack.prod.fst V V) =
        Hom.points (Prestack.prod.fst Y U) ≫ Hom.points f :=
      fibreProduct.left_congr (Prestack.prod.map_fst f g)
    have hm₂ : Hom.points (Prestack.prod.map f g) ≫ Hom.points (Prestack.prod.snd V V) =
        Hom.points (Prestack.prod.snd Y U) ≫ Hom.points g :=
      fibreProduct.left_congr (Prestack.prod.map_snd f g)
    have hα₁ : α ≫ (fibreProduct.fst (𝟙 V) (𝟙 V)).hom.left =
        β ≫ Hom.points (Prestack.prod.fst Y U) ≫ Hom.points f :=
      (congrArg (· ≫ Hom.points (Prestack.prod.fst V V)) h).trans (congrArg (β ≫ ·) hm₁)
    have hα₂ : α ≫ (fibreProduct.snd (𝟙 V) (𝟙 V)).hom.left =
        β ≫ Hom.points (Prestack.prod.snd Y U) ≫ Hom.points g :=
      (congrArg (· ≫ Hom.points (Prestack.prod.snd V V)) h).trans (congrArg (β ≫ ·) hm₂)
    obtain ⟨φ, e₁, e₂, e₃⟩ := fibreProduct.exists_liftLeft f g
      (β ≫ Hom.points (Prestack.prod.fst Y U)) (β ≫ Hom.points (Prestack.prod.snd Y U))
      (α ≫ fibreProduct.path (𝟙 V) (𝟙 V))
      (congrArg (β ≫ ·) ((Over.w (Prestack.prod.fst Y U).hom).trans
        (Over.w (Prestack.prod.snd Y U).hom).symm))
      ((congrArg (α ≫ ·) (fibreProduct.path_source (𝟙 V) (𝟙 V))).trans hα₁)
      ((congrArg (α ≫ ·) (fibreProduct.path_target (𝟙 V) (𝟙 V))).trans hα₂)
    refine ⟨φ, fibreProduct.hom_ext_left ?_ ?_ ?_, pullback.hom_ext ?_ ?_⟩
    · exact (congrArg (φ ≫ ·) (fibreProduct.left_congr h₁)).trans
        ((congrArg (· ≫ Hom.points f) e₁).trans hα₁.symm)
    · exact (congrArg (φ ≫ ·) (fibreProduct.left_congr h₂)).trans
        ((congrArg (· ≫ Hom.points g) e₂).trans hα₂.symm)
    · exact (congrArg (φ ≫ ·) h₃).trans e₃
    · exact (congrArg (φ ≫ ·) hl₁).trans e₁
    · exact (congrArg (φ ≫ ·) hl₂).trans e₂

/-- Constant paths stay constant. -/
theorem lift_comp_eq_comp_incl {k : Type u} [CommRing k] {T Y U V : Prestack k} {f : Y ⟶ V}
    {g : U ⟶ V} {q : fibreProduct f g ⟶ fibreProduct (𝟙 V) (𝟙 V)}
    (h₁ : q ≫ fibreProduct.fst (𝟙 V) (𝟙 V) = fibreProduct.fst f g ≫ f)
    (h₂ : q ≫ fibreProduct.snd (𝟙 V) (𝟙 V) = fibreProduct.snd f g ≫ g)
    (h₃ : q.hom.left ≫ fibreProduct.path (𝟙 V) (𝟙 V) = fibreProduct.path f g)
    {a : T ⟶ Y} {b : T ⟶ U} (h : a ≫ f = b ≫ g) :
    fibreProduct.lift a b h ≫ q = (a ≫ f) ≫ pathReplacement.incl (𝟙 V) := by
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, h₁, fibreProduct.lift_fst_assoc, Category.assoc]
    exact ((congrArg ((a ≫ f) ≫ ·) (fibreProduct.lift_fst (𝟙 V) (𝟙 V) rfl)).trans
      (Category.comp_id _)).symm
  · rw [Category.assoc, h₂, fibreProduct.lift_snd_assoc, Category.assoc, ← h]
    exact ((congrArg ((a ≫ f) ≫ ·) (pathReplacement.incl_snd (𝟙 V))).trans
      (Category.comp_id _)).symm
  · have e : (fibreProduct.lift (𝟙 V) (𝟙 V) rfl).hom.left ≫ fibreProduct.path (𝟙 V) (𝟙 V) =
        SSet.VerticalPath.refl V.obj.hom :=
      (fibreProduct.lift_path (𝟙 V) (𝟙 V) rfl).trans (Category.id_comp _)
    have e' : (fibreProduct.lift a b h ≫ q).hom.left ≫ fibreProduct.path (𝟙 V) (𝟙 V) =
        (fibreProduct.lift a b h).hom.left ≫ q.hom.left ≫ fibreProduct.path (𝟙 V) (𝟙 V) := rfl
    rw [e', h₃, fibreProduct.lift_path, ← e]
    rfl

/-- **The paths of local systems**, with constant paths `c`, ends `e` and the second end `s`, and
the paths `p` of frames. -/
theorem exists_framePaths {k : Type u} [Field k]
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {BM BL S : Prestack k} {v : BM ⟶ BL}
    {σ : S ⟶ localSystems X BM} (hL : HasAffineDiagonal (localSystems X BL).proj)
    {w : prod (localSystems X BM) S ⟶ localSystems X (prod BL BL)}
    (hw : w ≫ localSystemsMap X (prod.fst BL BL) = prod.fst _ _ ≫ localSystemsMap X v)
    (hw' : w ≫ localSystemsMap X (prod.snd BL BL) = prod.snd _ _ ≫ σ ≫ localSystemsMap X v)
    {ρ : fibreProduct (localSystemsMap X v) (σ ≫ localSystemsMap X v) ⟶ prod (localSystems X BM) S}
    (hρ : ρ = Prestack.prod.lift (fibreProduct.fst _ _) (fibreProduct.snd _ _)) :
    ∃ (D : Prestack k) (c : localSystems X BL ⟶ D) (s : D ⟶ localSystems X BL)
      (e : D ⟶ localSystems X (prod BL BL)) (p : localSystems X (fibreProduct v (𝟙 BL)) ⟶ D),
      IsPointwiseEquivalence c ∧ c ≫ s = 𝟙 _ ∧
      c ≫ e = localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL)) ∧
      e ≫ localSystemsMap X (prod.snd BL BL) = s ∧
      leftFibrations (Hom.points e) ∧ IsAffineMorphism (Hom.points e) ∧
      localSystemsMap X (constantFrame v) ≫ p = localSystemsMap X v ≫ c ∧
      p ≫ s = localSystemsMap X (fibreProduct.snd v (𝟙 BL)) ∧
      p ≫ e ≫ localSystemsMap X (prod.fst BL BL) =
        localSystemsMap X (fibreProduct.fst v (𝟙 BL) ≫ v) ∧
      IsPullback (Hom.points (frameSystems v σ ≫ p)) (Hom.points ρ) (Hom.points e)
        (Hom.points w) := by
  let Λ := localSystems X BL
  let f := localSystemsMap X v
  let g := localSystemsMap X (𝟙 BL)
  have hg : g = 𝟙 Λ := localSystemsMap_id X
  obtain ⟨q, hq₁, hq₂, hq₃⟩ : ∃ q : fibreProduct f g ⟶ fibreProduct (𝟙 Λ) (𝟙 Λ),
      q ≫ fibreProduct.fst (𝟙 Λ) (𝟙 Λ) = fibreProduct.fst f g ≫ f ∧
      q ≫ fibreProduct.snd (𝟙 Λ) (𝟙 Λ) = fibreProduct.snd f g ≫ g ∧
      q.hom.left ≫ fibreProduct.path (𝟙 Λ) (𝟙 Λ) = fibreProduct.path f g := by
    refine ⟨fibreProduct.mapLeft f (Category.comp_id f) ≫
      fibreProduct.mapRight (𝟙 Λ) g (Category.comp_id g), ?_, ?_, ?_⟩
    · rw [Category.assoc, fibreProduct.mapRight_fst, fibreProduct.mapLeft_fst]
    · rw [Category.assoc, fibreProduct.mapRight_snd, fibreProduct.mapLeft_snd_assoc]
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibreProduct.mapRight_path g _)).trans
        (fibreProduct.mapLeft_path f _))
  obtain ⟨i, hi⟩ : ∃ i : localSystems X (prod BL BL) ≅ prod Λ Λ,
      ∀ (T : Prestack k) (a b : T ⟶ BL), localSystemsMap X (Prestack.prod.lift a b) ≫ i.hom =
        Prestack.prod.lift (localSystemsMap X a) (localSystemsMap X b) :=
    ⟨localSystemsProdIso X BL BL, fun T a b => (lift_localSystemsMap X a b).symm⟩
  have hi' : i.hom = Prestack.prod.lift (localSystemsMap X (prod.fst BL BL))
      (localSystemsMap X (prod.snd BL BL)) := by
    rw [← hi, show Prestack.prod.lift (prod.fst BL BL) (prod.snd BL BL) = 𝟙 _ from
      toProd_ext ((lift_component_fst _ _).trans (Category.id_comp _).symm)
        ((lift_component_snd _ _).trans (Category.id_comp _).symm), localSystemsMap_id,
      Category.id_comp]
  have hi₁ : i.inv ≫ localSystemsMap X (prod.fst BL BL) = prod.fst _ _ := by
    rw [Iso.inv_comp_eq, hi', lift_component_fst]
  have hi₂ : i.inv ≫ localSystemsMap X (prod.snd BL BL) = prod.snd _ _ := by
    rw [Iso.inv_comp_eq, hi', lift_component_snd]
  let e : (prod Λ Λ).obj.left ≅ (localSystems X (prod BL BL)).obj.left :=
    (ObjectProperty.ι _ ⋙ Over.forget _).mapIso i.symm
  refine ⟨fibreProduct (𝟙 Λ) (𝟙 Λ), pathReplacement.incl (𝟙 Λ), fibreProduct.snd (𝟙 Λ) (𝟙 Λ),
    pathsEnds Λ ≫ i.inv, (localSystemsFibreProductIso X v (𝟙 BL)).hom ≫ q, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact isPointwiseEquivalence_of_section (pathReplacement.incl_snd (𝟙 Λ))
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id (𝟙 Λ : Λ ⟶ Λ).hom Λ.property)
  · exact pathReplacement.incl_snd (𝟙 Λ)
  · rw [← Category.assoc, incl_pathsEnds, Iso.comp_inv_eq, hi, localSystemsMap_id]
  · rw [Category.assoc, hi₂, pathsEnds_snd]
  · exact leftHornInclusions.rlp.comp_mem _ _ (pathFibreProduct.leftFibrations_pairs
      (𝟙 Λ.obj) (𝟙 Λ.obj) Λ.property) (MorphismProperty.of_isIso _ e.hom)
  · have := animatedAlgebras.quasicategory k
    have := pointSlice.quasicategory_base (Prestack.prod Λ Λ)
    have := pointSlice.quasicategory_base (localSystems X (prod BL BL))
    exact (isAffineMorphism_pathsEnds hL).comp (isAffineMorphism_of_iso e)
  · have h₀ : localSystemsMap X (𝟙 BM) ≫ f = f :=
      (congrArg (· ≫ f) (localSystemsMap_id X)).trans (Category.id_comp f)
    rw [← Category.assoc, localSystemsMap_lift_localSystemsFibreProductIso X _
      (h₀.trans ((congrArg (f ≫ ·) hg).trans (Category.comp_id f)).symm),
      lift_comp_eq_comp_incl hq₁ hq₂ hq₃, h₀]
  · rw [Category.assoc, hq₂, ← Category.assoc, localSystemsFibreProductIso_hom_snd, hg]
    exact Category.comp_id _
  · rw [Category.assoc, Category.assoc, hi₁, pathsEnds_fst, hq₁, ← Category.assoc,
      localSystemsFibreProductIso_hom_fst, localSystemsMap_comp]
  · obtain ⟨r, hr, h₁, h₂, h₃⟩ : ∃ r : fibreProduct f (σ ≫ f) ⟶ fibreProduct (𝟙 Λ) (𝟙 Λ),
        frameSystems v σ ≫ (localSystemsFibreProductIso X v (𝟙 BL)).hom ≫ q = r ∧
        r ≫ fibreProduct.fst (𝟙 Λ) (𝟙 Λ) = fibreProduct.fst f (σ ≫ f) ≫ f ∧
        r ≫ fibreProduct.snd (𝟙 Λ) (𝟙 Λ) = fibreProduct.snd f (σ ≫ f) ≫ σ ≫ f ∧
        r.hom.left ≫ fibreProduct.path (𝟙 Λ) (𝟙 Λ) = fibreProduct.path f (σ ≫ f) := by
      have h : (σ ≫ f) ≫ g = σ ≫ f := (congrArg (_ ≫ ·) hg).trans (Category.comp_id _)
      refine ⟨fibreProduct.mapRight f (σ ≫ f) h ≫ q, ?_, ?_, ?_, ?_⟩
      · rw [frameSystems, Category.assoc, Iso.inv_hom_id_assoc]
      · rw [Category.assoc, hq₁, fibreProduct.mapRight_fst_assoc]
      · rw [Category.assoc, hq₂, fibreProduct.mapRight_snd_assoc, h]
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq₃).trans
          (fibreProduct.mapRight_path (σ ≫ f) h))
    have hw'' : w = Prestack.prod.map f (σ ≫ f) ≫ i.inv := by
      rw [Iso.eq_comp_inv, hi']
      refine toProd_ext ?_ ?_
      · rw [Category.assoc, lift_component_fst, hw, Prestack.prod.map_fst]
      · rw [Category.assoc, lift_component_snd, hw', Prestack.prod.map_snd]
    rw [hr, hρ, hw'']
    exact (isPullback_pathsEnds h₁ h₂ h₃).of_iso (.refl _) (.refl _) (.refl _) e
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
      (Category.id_comp _).symm

end SatakeTheory.MainEquivalence
