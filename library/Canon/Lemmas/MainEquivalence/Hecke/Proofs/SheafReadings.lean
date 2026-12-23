import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparisonMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Maps of sheaves, read on spaces with points

Modules with labels are sheaves on spaces with points and are read there.  For two such families of
modules, maps from the sheaves of one to pullbacks of those of the other are maps of readings, and
they commute with maps of modules over a map of labels if the readings do.

## Main definitions and results

* `SatakeTheory.MainEquivalence.BundleRead.sheafReading`: the map of readings of a map of sheaves.
* `SatakeTheory.MainEquivalence.BundleRead.existsUnique_sheafReading`: all maps of readings are these.
* `SatakeTheory.MainEquivalence.BundleRead.sheafHom_comp_of_square`: squares of readings are squares
  of sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement InfinityCat
  InfinityCat.Operators LanglandsSpectral
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence.BundleRead

open BaseSlots (relabelObjects moduleAlone)
open CommonSlots (changeLabels)

section Functors

variable {C D : Type*} [Category* C] [Category* D]

/-- Squares of the values of two functors, after a third one. -/
theorem square_of_heq {A₁ A₂ : Type*} [Category* A₁] [Category* A₂] {F₁ : A₁ ⥤ C} {F₂ : A₂ ⥤ C}
    {V : C ⥤ D} {G₁ : A₁ ⥤ D} {G₂ : A₂ ⥤ D} (h₁ : G₁ = F₁ ⋙ V) (h₂ : G₂ = F₂ ⋙ V) {x₁ y₁ : A₁}
    {x₂ y₂ : A₂} {p₁ : x₁ ⟶ y₁} {p₂ : x₂ ⟶ y₂} {c : F₁.obj x₁ ⟶ F₂.obj x₂}
    {d : F₁.obj y₁ ⟶ F₂.obj y₂} (e : F₁.map p₁ ≫ d = c ≫ F₂.map p₂) {c' : G₁.obj x₁ ⟶ G₂.obj x₂}
    {d' : G₁.obj y₁ ⟶ G₂.obj y₂} (hc : c' ≍ V.map c) (hd : d' ≍ V.map d) :
    G₁.map p₁ ≫ d' = c' ≫ G₂.map p₂ := by
  subst h₁ h₂
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hd
  exact (V.map_comp _ _).symm.trans ((congrArg V.map e).trans (V.map_comp _ _))

end Functors

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {𝒵₁ 𝒵₂ : Type*} [Category* 𝒵₁] [Category* 𝒵₂]
  {Q₁ : 𝒵₁ ⥤ HeckeActionOperad.{u + 1}} {Q₂ : 𝒵₂ ⥤ HeckeActionOperad.{u + 1}}
  {S₁ S₂ : PointedSpaces X} {ℰ₁ ℳ₁ ℰ₂ ℳ₂ : ℕ → Type*} [∀ n, Category* (ℰ₁ n)]
  [∀ n, Category* (ℰ₂ n)] {Z₁ : ∀ n, ℰ₁ n ⥤ FinPtd.{u + 1}} {Z₂ : ∀ n, ℰ₂ n ⥤ FinPtd.{u + 1}}
  [∀ n, Category* (ℳ₁ n)] [∀ n, Category* (ℳ₂ n)] {I₁ : ∀ n, ℳ₁ n ⥤ sheafColours (S₁.space n)}
  {I₂ : ∀ n, ℳ₂ n ⥤ sheafColours (S₂.space n)} {T₁ : BundleRead S₁ Q₁ Z₁ I₁}
  {T₂ : BundleRead S₂ Q₂ Z₂ I₂} {m n : ℕ}

/-- The reading of a map of modules over a map of labels is its map of sheaves. -/
theorem read_map_labelled {M : ℳ₁ m} {N : ℳ₁ n} {φ : Fin m → Fin n}
    {f : (T₁.module m).obj M ⟶ (T₁.module n).obj N} (hf : Q₁.IsHomLift (changeLabels φ).1 f) :
    (T₁.read n).map (labelled hf) ≍ (T₁.sheaf n).functor.map (sheafHom hf).1 := by
  have h : ((T₁.read n).map (𝟙 _) ≫ eqToHom (T₁.read_relabel_point φ M)) ≫
      (T₁.sheaf n).functor.map (sheafHom hf).1 =
        (T₁.read n).map (labelled hf) ≫ eqToHom (T₁.read_point N) := ofModule_labelled hf
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact (CategoryTheory.comp_eqToHom_heq _ _).symm.trans ((heq_of_eq h.symm).trans
    (CategoryTheory.eqToHom_comp_heq _ _))

variable {F : ∀ n, S₁.space n ⟶ S₂.space n} {U : ∀ n, ℰ₂ n ⥤ ℰ₁ n}
  (hU : ∀ n, (T₂.sheaf n).functor ⋙ U n =
    (ofSymMon (isSymmetricMonoidalFunctor_pullback (F n))).functor ⋙ (T₁.sheaf n).functor)

section Read

variable {B : ℳ₁ n} {A : ℳ₂ n}

include hU in
theorem read_point_of_comp (A : ℳ₂ n) : (U n).obj ((T₂.read n).obj ((T₂.point n).obj A)) =
    (T₁.sheaf n).functor.obj ((colourPullback (F n)).obj ((I₂ n).obj A)).1 :=
  (congrArg (U n).obj (T₂.read_point A)).trans (Functor.congr_obj (hU n) _)

/-- The map of readings of a map of sheaves. -/
def sheafReading (s : (I₁ n).obj B ⟶ (colourPullback (F n)).obj ((I₂ n).obj A)) :
    (T₁.read n).obj ((T₁.point n).obj B) ⟶ (U n).obj ((T₂.read n).obj ((T₂.point n).obj A)) :=
  eqToHom (T₁.read_point B) ≫ (T₁.sheaf n).functor.map s.1 ≫ eqToHom (read_point_of_comp hU A).symm

theorem sheafReading_heq (s : (I₁ n).obj B ⟶ (colourPullback (F n)).obj ((I₂ n).obj A)) :
    sheafReading hU s ≍ (T₁.sheaf n).functor.map s.1 :=
  (CategoryTheory.eqToHom_comp_heq _ _).trans (CategoryTheory.comp_eqToHom_heq _ _)

theorem existsUnique_sheafReading
    {g : (T₁.read n).obj ((T₁.point n).obj B) ⟶ (U n).obj ((T₂.read n).obj ((T₂.point n).obj A))}
    (hg : (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) g) : ∃! s, sheafReading hU s = g := by
  have h : (Z₁ n).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (eqToHom (T₁.read_point B).symm ≫ g ≫
      eqToHom (read_point_of_comp hU A)) := inferInstance
  obtain ⟨s, hs, hu⟩ := T₁.bijective_sheaf.existsUnique
    (⟨_, h⟩ : (T₁.readings n).obj ((I₁ n).obj B) ⟶
      (T₁.readings n).obj ((colourPullback (F n)).obj ((I₂ n).obj A)))
  have key (s : (I₁ n).obj B ⟶ (colourPullback (F n)).obj ((I₂ n).obj A)) :
      sheafReading hU s = g ↔ (T₁.sheaf n).functor.map s.1 =
        eqToHom (T₁.read_point B).symm ≫ g ≫ eqToHom (read_point_of_comp hU A) := by
    rw [sheafReading]
    exact ⟨fun h => h ▸ (by simp), fun h => h ▸ (by simp)⟩
  exact ⟨s, (key s).2 (congrArg Subtype.val hs), fun s' h => hu s' (Subtype.ext ((key s').1 h))⟩

end Read

variable {φ : Fin m → Fin n}
  (w : colourPullback (F m) ⋙ S₁.pullSheaves φ = S₂.pullSheaves φ ⋙ colourPullback (F n))

section Squares

variable {B : ℳ₁ m} {A : ℳ₂ m} {B' : ℳ₁ n} {A' : ℳ₂ n}
  {g₁ : (T₁.module m).obj B ⟶ (T₁.module n).obj B'}
  {g₂ : (T₂.module m).obj A ⟶ (T₂.module n).obj A'}
  (hg₁ : Q₁.IsHomLift (changeLabels φ).1 g₁) (hg₂ : Q₂.IsHomLift (changeLabels φ).1 g₂)
  {s : (I₁ m).obj B ⟶ (colourPullback (F m)).obj ((I₂ m).obj A)}
  {t : (I₁ n).obj B' ⟶ (colourPullback (F n)).obj ((I₂ n).obj A')}

/-- **Squares of readings are squares of sheaves.** -/
theorem sheafHom_comp_eq
    {c : (T₁.read n).obj ((relabelObjects Q₁ φ).obj ((T₁.point m).obj B)) ⟶
      (U n).obj ((T₂.read n).obj ((relabelObjects Q₂ φ).obj ((T₂.point m).obj A)))}
    (hc : c ≍ (T₁.sheaf n).functor.map ((S₁.pullSheaves φ).map s).1)
    (e : (T₁.read n).map (labelled hg₁) ≫ sheafReading hU t =
      c ≫ (U n).map ((T₂.read n).map (labelled hg₂))) :
    sheafHom hg₁ ≫ t = squareArrow w s ≫ (colourPullback (F n)).map (sheafHom hg₂) := by
  have h₁ := T₁.read_relabel_point φ B
  have h₂ := T₁.read_point B'
  have h₃ := read_point_of_comp hU A'
  have h₄ : (U n).obj ((T₂.read n).obj ((relabelObjects Q₂ φ).obj ((T₂.point m).obj A))) =
      (T₁.sheaf n).functor.obj
        ((colourPullback (F n)).obj ((S₂.pullSheaves φ).obj ((I₂ m).obj A))).1 :=
    (congrArg (U n).obj (T₂.read_relabel_point φ A)).trans (Functor.congr_obj (hU n) _)
  have hs : (T₁.sheaf n).functor.map ((S₁.pullSheaves φ).map s).1 ≍
      (T₁.sheaf n).functor.map (squareArrow w s).1 := by
    have : ∀ {B C D : sheafColours (S₁.space n)} (x : B ⟶ C) (h : C = D),
        (T₁.sheaf n).functor.map x.1 ≍ (T₁.sheaf n).functor.map (x ≫ eqToHom h).1 := by
      rintro _ _ _ x rfl
      rw [eqToHom_refl, Category.comp_id]
    exact this _ _
  have hg : (U n).map ((T₂.sheaf n).functor.map (sheafHom hg₂).1) ≍
      (T₁.sheaf n).functor.map ((colourPullback (F n)).map (sheafHom hg₂)).1 :=
    Functor.hcongr_hom (hU n) (sheafHom hg₂).1
  have l := heq_comp h₁ h₂ h₃ (read_map_labelled hg₁) (sheafReading_heq hU t)
  have l' := heq_comp h₁ h₄ h₃ (hc.trans hs) ((map_heq (U n) (T₂.read_relabel_point φ A)
    (T₂.read_point A') (read_map_labelled hg₂)).trans hg)
  refine T₁.bijective_sheaf.1 (Subtype.ext ?_)
  refine ((T₁.sheaf n).functor.map_comp _ _).trans (Eq.trans (eq_of_heq ?_)
    ((T₁.sheaf n).functor.map_comp _ _).symm)
  exact l.symm.trans ((heq_of_eq e).trans l')

/-- An object that is a module, as a map to it. -/
abbrev toPoint {z : 𝒵₁} (h : Q₁.obj z = moduleObject m) (i : z ≅ (T₁.module m).obj B)
    (hi : Q₁.IsHomLift (𝟙 (moduleObject.{u + 1} m)) i.hom) :
    (⟨moduleAlone m, z, h⟩ : BaseChange (BaseSlots.forget (Fin m)) Q₁) ⟶ (T₁.point m).obj B :=
  ⟨𝟙 _, i.hom, hi⟩

theorem isIso_toPoint {z : 𝒵₁} (h : Q₁.obj z = moduleObject m) (i : z ≅ (T₁.module m).obj B)
    (hi : Q₁.IsHomLift (𝟙 (moduleObject.{u + 1} m)) i.hom) : IsIso (toPoint h i hi) :=
  ⟨⟨𝟙 _, i.inv, IsHomLift.lift_id_inv Q₁ (moduleObject.{u + 1} m) i⟩,
    BaseChange.Hom.ext (Category.comp_id _) i.hom_inv_id,
    BaseChange.Hom.ext (Category.comp_id _) i.inv_hom_id⟩

variable (hU' : (T₂.pull φ).functor ⋙ U n = U m ⋙ (T₁.pull φ).functor) {z₁ y₁ : 𝒵₁} {z₂ y₂ : 𝒵₂}
  {h₁ : Q₁.obj z₁ = moduleObject m} {h₂ : Q₂.obj z₂ = moduleObject m}
  {k₁ : Q₁.obj y₁ = moduleObject n} {k₂ : Q₂.obj y₂ = moduleObject n}
  {c : (T₁.read m).obj ⟨moduleAlone m, z₁, h₁⟩ ⟶
    (U m).obj ((T₂.read m).obj ⟨moduleAlone m, z₂, h₂⟩)}
  {c' : (T₁.read n).obj ((relabelObjects Q₁ φ).obj ⟨moduleAlone m, z₁, h₁⟩) ⟶
    (U n).obj ((T₂.read n).obj ((relabelObjects Q₂ φ).obj ⟨moduleAlone m, z₂, h₂⟩))}
  (hc : c' ≍ (T₁.pull φ).functor.map c)
  {d : (T₁.read n).obj ⟨moduleAlone n, y₁, k₁⟩ ⟶
    (U n).obj ((T₂.read n).obj ⟨moduleAlone n, y₂, k₂⟩)}
  {b₁ : z₁ ⟶ y₁} {b₂ : z₂ ⟶ y₂} (hb₁ : Q₁.IsHomLift (changeLabels φ).1 b₁)
  (hb₂ : Q₂.IsHomLift (changeLabels φ).1 b₂)
  (e : (T₁.read n).map (⟨BaseSlots.changeLabels φ, b₁, hb₁⟩ :
      (relabelObjects Q₁ φ).obj ⟨moduleAlone m, z₁, h₁⟩ ⟶ ⟨moduleAlone n, y₁, k₁⟩) ≫ d =
    c' ≫ (U n).map ((T₂.read n).map (⟨BaseSlots.changeLabels φ, b₂, hb₂⟩ :
      (relabelObjects Q₂ φ).obj ⟨moduleAlone m, z₂, h₂⟩ ⟶ ⟨moduleAlone n, y₂, k₂⟩)))
  {i₁ : z₁ ≅ (T₁.module m).obj B} {i₂ : z₂ ≅ (T₂.module m).obj A}
  {j₁ : y₁ ≅ (T₁.module n).obj B'} {j₂ : y₂ ≅ (T₂.module n).obj A'}
  {hi₁ : Q₁.IsHomLift (𝟙 (moduleObject.{u + 1} m)) i₁.hom}
  {hi₂ : Q₂.IsHomLift (𝟙 (moduleObject.{u + 1} m)) i₂.hom}
  {hj₁ : Q₁.IsHomLift (𝟙 (moduleObject.{u + 1} n)) j₁.hom}
  {hj₂ : Q₂.IsHomLift (𝟙 (moduleObject.{u + 1} n)) j₂.hom}
  (hs : (T₁.read m).map (toPoint h₁ i₁ hi₁) ≫ sheafReading hU s =
    c ≫ (U m).map ((T₂.read m).map (toPoint h₂ i₂ hi₂)))
  (ht : (T₁.read n).map (toPoint k₁ j₁ hj₁) ≫ sheafReading hU t =
    d ≫ (U n).map ((T₂.read n).map (toPoint k₂ j₂ hj₂)))
  (e₁ : i₁.hom ≫ g₁ = b₁ ≫ j₁.hom) (e₂ : i₂.hom ≫ g₂ = b₂ ≫ j₂.hom)

include hU hU' hc hb₁ hb₂ e hs ht e₁ e₂ in
/-- **Squares of the readings of objects that are modules.** -/
theorem sheafHom_comp_of_square :
    sheafHom hg₁ ≫ t = squareArrow w s ≫ (colourPullback (F n)).map (sheafHom hg₂) := by
  have q₁ : (T₁.read n).obj ((relabelObjects Q₁ φ).obj ((T₁.point m).obj B)) =
      (T₁.pull φ).functor.obj ((T₁.read m).obj ((T₁.point m).obj B)) :=
    Functor.congr_obj (T₁.relabel_read φ) _
  have r₂ : relabelObjects Q₂ φ ⋙ T₂.read n ⋙ U n = (T₂.read m ⋙ U m) ⋙ (T₁.pull φ).functor :=
    (congrArg (· ⋙ U n) (T₂.relabel_read φ)).trans (congrArg (T₂.read m ⋙ ·) hU')
  let c'' : (T₁.read n).obj ((relabelObjects Q₁ φ).obj ((T₁.point m).obj B)) ⟶
      (U n).obj ((T₂.read n).obj ((relabelObjects Q₂ φ).obj ((T₂.point m).obj A))) :=
    eqToHom q₁ ≫ (T₁.pull φ).functor.map (sheafReading hU s) ≫
      eqToHom (Functor.congr_obj r₂ _).symm
  have hc'' : c'' ≍ (T₁.pull φ).functor.map (sheafReading hU s) :=
    (CategoryTheory.eqToHom_comp_heq _ _).trans (CategoryTheory.comp_eqToHom_heq _ _)
  have sq := square_of_heq (T₁.relabel_read φ) r₂ hs hc hc''
  refine sheafHom_comp_eq hU w hg₁ hg₂ (c := c'') (hc''.trans ?_) ?_
  · exact (map_heq _ (T₁.read_point B) (read_point_of_comp hU A) (sheafReading_heq hU s)).trans
      (Functor.hcongr_hom (T₁.sheaf_pull φ) s.1)
  · have l₁ : (relabelObjects Q₁ φ).map (toPoint h₁ i₁ hi₁) ≫ labelled hg₁ =
        (⟨BaseSlots.changeLabels φ, b₁, hb₁⟩ : (relabelObjects Q₁ φ).obj ⟨moduleAlone m, z₁, h₁⟩ ⟶
          ⟨moduleAlone n, y₁, k₁⟩) ≫ toPoint k₁ j₁ hj₁ :=
      BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) e₁
    have l₂ : (relabelObjects Q₂ φ).map (toPoint h₂ i₂ hi₂) ≫ labelled hg₂ =
        (⟨BaseSlots.changeLabels φ, b₂, hb₂⟩ : (relabelObjects Q₂ φ).obj ⟨moduleAlone m, z₂, h₂⟩ ⟶
          ⟨moduleAlone n, y₂, k₂⟩) ≫ toPoint k₂ j₂ hj₂ :=
      BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) e₂
    have := isIso_toPoint h₁ i₁ hi₁
    have : IsIso ((T₁.read n).map ((relabelObjects Q₁ φ).map (toPoint h₁ i₁ hi₁))) :=
      inferInstance
    rw [← cancel_epi ((T₁.read n).map ((relabelObjects Q₁ φ).map (toPoint h₁ i₁ hi₁)))]
    have l₁' := congrArg (T₁.read n).map l₁
    have l₂' := congrArg (U n).map (congrArg (T₂.read n).map l₂)
    rw [Functor.map_comp, Functor.map_comp] at l₁'
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp] at l₂'
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sheafReading hU t) l₁').trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
          ((congrArg (c' ≫ ·) l₂').symm.trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) sq.symm).trans (Category.assoc _ _ _))))))))))

end Squares

end SatakeTheory.MainEquivalence.BundleRead

end
