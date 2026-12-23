import Canon.Lemmas.MainEquivalence.Deformations.FiltrationTraces
import Canon.Lemmas.MainEquivalence.HorizontalSections.RestrictedCovectors

/-!
# Traces of sections along monoidal transformations

A section of an associated object gives maps between associated objects.  A monoidal transformation
carries them to the maps of the image of the section, so their traces agree.  This is applied to the
objects associated to the pullbacks of a torsor with a reduction to a subgroup.

## Main results

* `SatakeTheory.MainEquivalence.coefficientTrace_sectionMap_eq`: traces along a transformation.
* `SatakeTheory.MainEquivalence.restrictVector_comp_inv_comp_map`: restrictions of sections.
* `SatakeTheory.MainEquivalence.exists_pulled_iso`: functors with pullbacks.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Maps

variable {B B' C : Type*} [Category* B] [MonoidalCategory B] [Category* B'] [MonoidalCategory B']
  [Category* C] [MonoidalCategory C]

/-- Sections of the image of an object. -/
theorem sectionMap_comp_whiskerRight {W : B ⥤ C} [W.LaxMonoidal] {N N' V V' : B}
    (s : 𝟙_ C ⟶ W.obj N) (i : N ⟶ N') (t : N' ⊗ V ⟶ V') :
    sectionMap (s ≫ W.map i) t = sectionMap s (i ▷ V ≫ t) := by
  simp [sectionMap]

/-- Maps given by sections along a monoidal transformation. -/
theorem sectionMap_comp_transformation {W : B ⥤ C} [W.LaxMonoidal] {R : B ⥤ B'} [R.LaxMonoidal]
    {W' : B' ⥤ C} [W'.LaxMonoidal] (θ : W ⟶ R ⋙ W') [NatTrans.IsMonoidal θ] {N V V' : B}
    (s : 𝟙_ C ⟶ W.obj N) (t : N ⊗ V ⟶ V') : sectionMap s t ≫ θ.app V' =
      θ.app V ≫ sectionMap (W := W') (s ≫ θ.app N) (μ R N V ≫ R.map t) := by
  let a : W.obj N ⟶ W'.obj (R.obj N) := θ.app N
  let b : W.obj V ⟶ W'.obj (R.obj V) := θ.app V
  have h : μ W N V ≫ θ.app (N ⊗ V) = (a ⊗ₘ b) ≫ μ W' _ _ ≫ W'.map (μ R N V) :=
    NatTrans.IsMonoidal.tensor N V
  have h' : W.map t ≫ θ.app V' = θ.app (N ⊗ V) ≫ W'.map (R.map t) := θ.naturality t
  change sectionMap s t ≫ θ.app V' = b ≫ sectionMap (W := W') (s ≫ a) (μ R N V ≫ R.map t)
  simp only [sectionMap, assoc, h', reassoc_of% h, Functor.map_comp, comp_whiskerRight,
    tensorHom_def]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc]

/-- **Traces along a monoidal transformation.** -/
theorem coefficientTrace_sectionMap_eq [BraidedCategory C] {W : B ⥤ C} [W.LaxMonoidal] {R : B ⥤ B'}
    [R.LaxMonoidal] {W' : B' ⥤ C} [W'.LaxMonoidal] (θ : W ≅ R ⋙ W') [NatTrans.IsMonoidal θ.hom]
    {N V : B} {s : 𝟙_ C ⟶ W.obj N} {M : B'} {s' : 𝟙_ C ⟶ W'.obj M} {i : M ⟶ R.obj N}
    (h : s ≫ θ.hom.app N = s' ≫ W'.map i) (t : N ⊗ V ⟶ V) {L : C} {x : W.obj V ⟶ W.obj V ⊗ L}
    {x' : W'.obj (R.obj V) ⟶ W'.obj (R.obj V) ⊗ L}
    (hx : x ≫ θ.hom.app V ▷ L = θ.hom.app V ≫ x') (Y Y' : C) [ExactPairing (W.obj V) Y]
    [ExactPairing (W'.obj (R.obj V)) Y'] : coefficientTrace Y (sectionMap s t ≫ x) =
      coefficientTrace Y' (sectionMap s' (i ▷ R.obj V ≫ μ R N V ≫ R.map t) ≫ x') := by
  let e : W.obj V ≅ W'.obj (R.obj V) := θ.app V
  refine coefficientTrace_eq_of_iso Y Y' e ?_
  have h₁ := sectionMap_comp_transformation θ.hom s t
  rw [h, sectionMap_comp_whiskerRight] at h₁
  exact (assoc _ _ _).trans ((congrArg _ hx).trans ((assoc _ _ _).symm.trans
    ((congrArg (· ≫ x') h₁).trans (assoc _ _ _))))

end Maps

section Pullbacks

variable {𝒮 : Type*} [Category* 𝒮] {𝒜 : 𝒮 → Type*} [∀ A, Category* (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {B Z T E O O₀ : 𝒮} {f : Z ⟶ B} {ι : O₀ ⟶ O} {D : O ⟶ Z} {d : O ⟶ B} (hd : D ≫ f = d)

/-- Restrictions of vectors are natural. -/
theorem restrictVector_comp_map_map {g : E ⟶ Z} {u : O₀ ⟶ E} {l : O₀ ⟶ Z} (hu : u ≫ g = l)
    {X Y : 𝒜 Z} (z : 𝟙_ _ ⟶ (F.map g).obj X) (c : X ⟶ Y) :
    restrictVector F hu (z ≫ (F.map g).map c) = restrictVector F hu z ≫ (F.map l).map c := by
  have h := (F.comp hu).hom.naturality c
  dsimp only [Functor.comp_map] at h
  simp [restrictVector, h]

/-- **Restrictions of vectors, followed by a map** of pulled back objects. -/
theorem restrictVector_comp_inv_comp_map {m : T ⟶ B} {g : E ⟶ Z} {v : E ⟶ T} (hv : v ≫ m = g ≫ f)
    {u : O₀ ⟶ E} (hu : u ≫ g = ι ≫ D) {q : O₀ ⟶ T} (hq : u ≫ v = q) (hqd : q ≫ m = ι ≫ d) {X : 𝒜 B}
    (s : 𝟙_ _ ⟶ (F.map m).obj X) {Y : 𝒜 Z} (c : (F.map f).obj X ⟶ Y) :
    (restrictVector F hqd s ≫ (F.comp rfl).inv.app X) ≫
        (F.map ι).map ((F.comp hd).inv.app X ≫ (F.map D).map c) =
      restrictVector F hu ((restrictVector F hv s ≫ (F.comp rfl).inv.app X) ≫ (F.map g).map c) ≫
        (F.comp rfl).inv.app Y := by
  have w : (ι ≫ D) ≫ f = ι ≫ d := by rw [assoc, hd]
  let z := restrictVector F hv s ≫ (F.comp (rfl : g ≫ f = _)).inv.app X
  have h₁ : restrictVector F hu z ≫ (F.comp w).hom.app X = restrictVector F hqd s := by
    have h := _root_.MainEquivalence.restrictVector_comp_map F (𝟙 ((F.map f).obj X)) hu
      (rfl : g ≫ f = _) w (by rw [reassoc_of% hu, hd]) z
    simpa [z, restrictVector_restrictVector F hq hv _ hqd] using h
  have h₂ := restrictVector_comp_map_map F hu z c
  have h₃ : (F.comp (rfl : ι ≫ d = _)).inv.app X ≫ (F.map ι).map ((F.comp hd).inv.app X) =
      (F.comp w).inv.app X ≫ (F.comp (rfl : ι ≫ D = _)).inv.app ((F.map f).obj X) := by
    have h : (F.map ι).mapIso ((F.comp hd).app X) ≪≫ (F.comp (rfl : ι ≫ d = _)).app X =
        (F.comp (rfl : ι ≫ D = _)).app ((F.map f).obj X) ≪≫ (F.comp w).app X :=
      Iso.ext (F.comp_assoc rfl hd rfl w X)
    exact congrArg Iso.inv h
  have h₄ := (F.comp (rfl : ι ≫ D = _)).inv.naturality c
  dsimp only [Functor.comp_map] at h₄
  rw [h₂, ← h₁, Functor.map_comp, assoc, reassoc_of% h₃, assoc, Iso.hom_inv_id_app_assoc, assoc, h₄]

/-- Monoidal functors with pullbacks. -/
theorem exists_pulled_iso {A A' : Type*} [Category* A] [Category* A'] [MonoidalCategory A]
    [MonoidalCategory A'] {W : A ⥤ 𝒜 B} [W.Monoidal] {W' : A' ⥤ 𝒜 Z} [W'.Monoidal] {R : A ⥤ A'}
    [R.Monoidal] (e : W ⋙ F.map f ≅ R ⋙ W') [NatTrans.IsMonoidal e.hom] (ι : O₀ ⟶ O) :
    ∃ θ : W ⋙ F.map d ⋙ F.map ι ≅ R ⋙ W' ⋙ F.map D ⋙ F.map ι, NatTrans.IsMonoidal θ.hom ∧
      ∀ V, θ.hom.app V = (F.map ι).map ((F.comp hd).inv.app (W.obj V) ≫
        (F.map D).map (e.hom.app V)) := by
  let J := F.map ι
  let P := F.map D
  let θ := Functor.isoWhiskerLeft W (Functor.isoWhiskerRight (F.comp hd).symm J ≪≫
    Functor.associator (F.map f) P J) ≪≫ (Functor.associator W (F.map f) (P ⋙ J)).symm ≪≫
      Functor.isoWhiskerRight e (P ⋙ J) ≪≫ Functor.associator R W' (P ⋙ J)
  refine ⟨θ, inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft W
    (Functor.whiskerRight (F.comp hd).inv J ≫ (Functor.associator (F.map f) P J).hom) ≫
      (Functor.associator W (F.map f) (P ⋙ J)).inv ≫ Functor.whiskerRight e.hom (P ⋙ J) ≫
        (Functor.associator R W' (P ⋙ J)).hom)), fun V => ?_⟩
  simp [θ, J, P]

include hd in
/-- **Traces of restricted sections** that come from a smaller object after a monoidal
transformation. -/
theorem coefficientTrace_eq_zero_of_lift {A A' : Type*} [Category* A] [Category* A']
    [MonoidalCategory A] [MonoidalCategory A'] {W : A ⥤ 𝒜 B} [W.Monoidal] {W' : A' ⥤ 𝒜 Z}
    [W'.Monoidal] {R : A ⥤ A'} [R.Monoidal] (e : W ⋙ F.map f ≅ R ⋙ W') [NatTrans.IsMonoidal e.hom]
    {m : T ⟶ B} {g : E ⟶ Z} {v : E ⟶ T} (hv : v ≫ m = g ≫ f) {u : O₀ ⟶ E} (hu : u ≫ g = ι ≫ D)
    {q : O₀ ⟶ T} (hq : u ≫ v = q) (hqd : q ≫ m = ι ≫ d) {N V : A}
    (s : 𝟙_ _ ⟶ (F.map m).obj (W.obj N)) {M M' : A'} {i : M ⟶ R.obj N} {p : R.obj N ⟶ M'}
    [Preadditive (𝒜 O₀)]
    (hs : restrictVector F hu ((restrictVector F hv s ≫ (F.comp rfl).inv.app _) ≫
      (F.map g).map (e.hom.app N ≫ W'.map p)) = 0)
    (hi : ∀ z : 𝟙_ _ ⟶ (F.map (ι ≫ D)).obj (W'.obj (R.obj N)),
      z ≫ (F.map (ι ≫ D)).map (W'.map p) = 0 → ∃ z', z' ≫ (F.map (ι ≫ D)).map (W'.map i) = z)
    (t : N ⊗ V ⟶ V) {L : 𝒜 O₀} (κ : F.map ι ⟶ F.map ι ⋙ tensorRight L)
    (hM : ∀ (s' : 𝟙_ _ ⟶ (W' ⋙ F.map D ⋙ F.map ι).obj M) (t' : M ⊗ R.obj V ⟶ R.obj V) (Y : 𝒜 O₀)
      [ExactPairing ((W' ⋙ F.map D ⋙ F.map ι).obj (R.obj V)) Y],
      coefficientTrace Y (sectionMap s' t' ≫ κ.app _) = 0)
    (Y : 𝒜 O₀) [ExactPairing ((W ⋙ F.map d ⋙ F.map ι).obj V) Y] :
    coefficientTrace Y (sectionMap (W := W ⋙ F.map d ⋙ F.map ι)
      (restrictVector F hqd s ≫ (F.comp rfl).inv.app _) t ≫ κ.app _) = 0 := by
  obtain ⟨θ, _, hθ⟩ := exists_pulled_iso F hd e ι
  have h₁ := restrictVector_comp_inv_comp_map F hd hv hu hq hqd s (e.hom.app N)
  rw [Functor.map_comp, ← assoc, restrictVector_comp_map_map] at hs
  obtain ⟨z', hz'⟩ := hi _ hs
  let s' : 𝟙_ _ ⟶ (W' ⋙ F.map D ⋙ F.map ι).obj M := z' ≫ (F.comp rfl).inv.app _
  have h₃ : (restrictVector F hqd s ≫ (F.comp rfl).inv.app _) ≫ θ.hom.app N =
      s' ≫ (W' ⋙ F.map D ⋙ F.map ι).map i := by
    have h := (F.comp (rfl : ι ≫ D = _)).inv.naturality (W'.map i)
    rw [hθ]
    refine h₁.trans ?_
    rw [← hz', assoc]
    exact (congrArg (z' ≫ ·) h).trans (assoc _ _ _).symm
  let a : (W ⋙ F.map d ⋙ F.map ι).obj V ≅ (W' ⋙ F.map D ⋙ F.map ι).obj (R.obj V) := θ.app V
  let := exactPairingCongrLeft (Y := Y) a.symm
  refine (coefficientTrace_sectionMap_eq θ h₃ t ?_ Y Y).trans (hM s' _ Y)
  rw [hθ]
  exact (κ.naturality _).symm

end Pullbacks

end SatakeTheory.MainEquivalence
