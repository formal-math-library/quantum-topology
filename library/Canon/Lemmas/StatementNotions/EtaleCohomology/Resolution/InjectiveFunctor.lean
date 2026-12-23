import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Injective functors to abelian groups

An injective functor from a category to abelian groups stays injective on the objects under an
object `A`. So it has a retraction, natural in the objects under `A`, whenever it embeds its values
into other values of it. Its values are divisible.
-/

universe v u

open CategoryTheory

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C] {A : C}

section

open Classical

variable (Q : Under A ⥤ AddCommGrpCat.{v})

/-- The map of sums over the maps from `A` that belongs to a map `g`. -/
noncomputable def sumUnderMap {D D' : C} (g : D ⟶ D') :
    (Π₀ φ : A ⟶ D, Q.obj (Under.mk φ)) →+ Π₀ φ : A ⟶ D', Q.obj (Under.mk φ) :=
  DFinsupp.liftAddHom fun φ ↦
    (DFinsupp.singleAddHom (fun φ : A ⟶ D' ↦ Q.obj (Under.mk φ)) (φ ≫ g)).comp
      (Q.map (Under.homMk g : Under.mk φ ⟶ Under.mk (φ ≫ g))).hom

lemma sumUnderMap_single {D D' : C} {g : D ⟶ D'} {φ : A ⟶ D} {ψ : A ⟶ D'} (h : φ ≫ g = ψ)
    (x : Q.obj (Under.mk φ)) :
    sumUnderMap Q g (.single φ x) =
      .single ψ (Q.map (Under.homMk g h : Under.mk φ ⟶ Under.mk ψ) x) := by
  subst h
  simp [sumUnderMap]

/-- The sum, over all maps from `A`, of the values of a functor on the objects under `A`. -/
noncomputable def sumUnder : C ⥤ AddCommGrpCat.{v} where
  obj D := .of (Π₀ φ : A ⟶ D, Q.obj (Under.mk φ))
  map g := AddCommGrpCat.ofHom (sumUnderMap Q g)
  map_id D := by
    refine AddCommGrpCat.hom_ext (DFinsupp.addHom_ext fun φ x ↦ ?_)
    have : (Under.homMk (𝟙 D) (Category.comp_id φ) : Under.mk φ ⟶ Under.mk φ) = 𝟙 _ := by
      ext; simp
    simp [sumUnderMap_single Q (Category.comp_id φ), this]
  map_comp {D D' D''} g g' := by
    refine AddCommGrpCat.hom_ext (DFinsupp.addHom_ext fun φ x ↦ ?_)
    have h := Category.assoc φ g g'
    have : (Under.homMk (g ≫ g') : Under.mk φ ⟶ Under.mk (φ ≫ g ≫ g')) =
        (Under.homMk g : Under.mk φ ⟶ Under.mk (φ ≫ g)) ≫
          (Under.homMk g' h : Under.mk (φ ≫ g) ⟶ Under.mk (φ ≫ g ≫ g')) := by
      ext; simp
    simp [sumUnderMap_single Q (rfl : φ ≫ g ≫ g' = _), sumUnderMap_single Q (rfl : φ ≫ g = _),
      sumUnderMap_single Q h, this]

lemma sumUnderMap_mapRange {Q P : Under A ⥤ AddCommGrpCat.{v}} (i : Q ⟶ P) {D D' : C}
    (g : D ⟶ D') :
    (DFinsupp.mapRange.addMonoidHom fun φ ↦ (i.app (Under.mk φ)).hom).comp (sumUnderMap Q g) =
      (sumUnderMap P g).comp
        (DFinsupp.mapRange.addMonoidHom fun φ ↦ (i.app (Under.mk φ)).hom) := by
  refine DFinsupp.addHom_ext fun φ x ↦ ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, sumUnderMap_single Q rfl,
    DFinsupp.mapRange.addMonoidHom_apply, DFinsupp.mapRange_single,
    DFinsupp.mapRange.addMonoidHom_apply, DFinsupp.mapRange_single, sumUnderMap_single P rfl]
  exact congr_arg _ (NatTrans.naturality_apply i (Under.homMk g : Under.mk φ ⟶ Under.mk (φ ≫ g)) x)

/-- The map of sums that belongs to a map of functors. -/
noncomputable def sumUnderHom {Q P : Under A ⥤ AddCommGrpCat.{v}} (i : Q ⟶ P) :
    sumUnder Q ⟶ sumUnder P where
  app _ := AddCommGrpCat.ofHom (DFinsupp.mapRange.addMonoidHom fun φ ↦ (i.app (Under.mk φ)).hom)
  naturality _ _ g := AddCommGrpCat.hom_ext (sumUnderMap_mapRange i g)

instance {Q P : Under A ⥤ AddCommGrpCat.{v}} (i : Q ⟶ P) [Mono i] : Mono (sumUnderHom i) := by
  have (D : C) : Mono ((sumUnderHom i).app D) := by
    rw [AddCommGrpCat.mono_iff_injective]
    exact (DFinsupp.mapRange_injective _ fun _ ↦ map_zero _).2 fun φ ↦
      (AddCommGrpCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance _)
  exact NatTrans.mono_of_mono_app _

variable {Q} {I : C ⥤ AddCommGrpCat.{v}} (g : Q ⟶ Under.forget A ⋙ I)

/-- The component of a map of functors at an object under `A`. -/
def componentAt {D : C} (φ : A ⟶ D) : Q.obj (Under.mk φ) →+ I.obj D := (g.app (Under.mk φ)).hom

lemma componentAt_map {D D' : C} (f : D ⟶ D') (φ : A ⟶ D) (x : Q.obj (Under.mk φ)) :
    componentAt g (φ ≫ f) (Q.map (Under.homMk f : Under.mk φ ⟶ Under.mk (φ ≫ f)) x) =
      I.map f (componentAt g φ x) :=
  NatTrans.naturality_apply g (Under.homMk f : Under.mk φ ⟶ Under.mk (φ ≫ f)) x

/-- The map out of the sum that belongs to a map of functors on the objects under `A`. -/
noncomputable def sumUnderDesc : sumUnder Q ⟶ I where
  app D := AddCommGrpCat.ofHom (DFinsupp.liftAddHom fun φ ↦ componentAt g φ)
  naturality D D' f := by
    have : (DFinsupp.liftAddHom fun φ ↦ componentAt g φ).comp (sumUnderMap Q f) =
        (I.map f).hom.comp (DFinsupp.liftAddHom fun φ ↦ componentAt g φ) := by
      refine DFinsupp.addHom_ext fun φ x ↦ ?_
      simp [sumUnderMap_single Q rfl, componentAt_map]
    exact AddCommGrpCat.hom_ext this

/-- An injective functor to abelian groups stays injective on the objects under an object `A`. -/
lemma injective_under (I : C ⥤ AddCommGrpCat.{v}) [Injective I] :
    Injective (Under.forget A ⋙ I) where
  factors {Q P} g i _ := by
    let h := Injective.factorThru (sumUnderDesc g) (sumUnderHom i)
    refine ⟨{ app E := AddCommGrpCat.ofHom ((h.app E.right).hom.comp
                (DFinsupp.singleAddHom (fun φ : A ⟶ E.right ↦ P.obj (Under.mk φ)) E.hom))
              naturality E E' f := ?_ }, ?_⟩
    · ext x
      have h1 := NatTrans.naturality_apply h f.right (.single E.hom x)
      have h2 : (sumUnder P).map f.right (.single E.hom x) = .single E'.hom (P.map f x) :=
        sumUnderMap_single P (Under.w f) x
      rw [h2] at h1
      exact h1
    · ext E x
      have h1 : sumUnderHom i ≫ h = sumUnderDesc g := Injective.comp_factorThru _ _
      have h2 := ConcreteCategory.congr_hom (congr_app h1 E.right) (.single E.hom x)
      have h3 : (sumUnderHom i).app E.right (.single E.hom x) = .single E.hom (i.app E x) :=
        DFinsupp.mapRange_single (hf := fun _ ↦ map_zero _)
      have h4 : (sumUnderDesc g).app E.right (.single E.hom x) = g.app E x :=
        DFinsupp.liftAddHom_apply_single (fun φ ↦ componentAt g φ) E.hom x
      exact (congr_arg (h.app E.right) h3).symm.trans (h2.trans h4)

end

variable (I : C ⥤ AddCommGrpCat.{v}) [Injective I]

/-- If an injective functor `I` embeds its values into those at `T`, naturally in the objects under
`A`, then it has a natural retraction. -/
lemma exists_natural_retraction {T : Under A ⥤ C} (i : Under.forget A ⟶ T)
    (hi : ∀ E, Function.Injective (I.map (i.app E))) :
    ∃ ρ : T ⋙ I ⟶ Under.forget A ⋙ I, Functor.whiskerRight i I ≫ ρ = 𝟙 _ := by
  have := injective_under (A := A) I
  have (E : Under A) : Mono ((Functor.whiskerRight i I).app E) :=
    (AddCommGrpCat.mono_iff_injective _).2 (hi E)
  have : Mono (Functor.whiskerRight i I) := NatTrans.mono_of_mono_app _
  exact ⟨Injective.factorThru (𝟙 _) (Functor.whiskerRight i I), Injective.comp_factorThru _ _⟩

/-- The values of an injective functor to abelian groups are divisible. -/
lemma exists_nsmul_eq_of_injective {N : ℕ} (hN : N ≠ 0) (x : I.obj A) : ∃ y, N • y = x := by
  have := injective_under (A := A) I
  let Z : Under A ⥤ AddCommGrpCat.{v} := (Functor.const _).obj (.of (ULift.{v} ℤ))
  let g : Z ⟶ Under.forget A ⋙ I :=
    { app E := AddCommGrpCat.ofHom
        ((zmultiplesHom (I.obj E.right) (I.map E.hom x)).comp AddEquiv.ulift.toAddMonoidHom)
      naturality E E' f := by
        ext m
        have h : I.map E'.hom x = I.map f.right (I.map E.hom x) := by
          rw [← ConcreteCategory.comp_apply, ← I.map_comp, Under.w]
        change m.down • I.map E'.hom x = I.map f.right (m.down • I.map E.hom x)
        rw [map_zsmul, h] }
  let n : Z ⟶ Z := (Functor.const _).map (AddCommGrpCat.ofHom (nsmulAddMonoidHom N))
  have : Mono n := by
    have (E : Under A) : Mono (n.app E) := (AddCommGrpCat.mono_iff_injective _).2 fun a b h ↦
      ULift.ext _ _ <| nsmul_right_injective hN (congr_arg ULift.down (h : N • a = N • b))
    exact NatTrans.mono_of_mono_app _
  have h := ConcreteCategory.congr_hom (congr_app (Injective.comp_factorThru g n)
    (Under.mk (𝟙 A))) (ULift.up 1)
  refine ⟨(Injective.factorThru g n).app (Under.mk (𝟙 A)) (ULift.up 1), ?_⟩
  have h1 : g.app (Under.mk (𝟙 A)) (ULift.up 1) = x := by
    change (1 : ℤ) • I.map (𝟙 A) x = x
    simp
  exact (map_nsmul ((Injective.factorThru g n).app (Under.mk (𝟙 A))).hom N (ULift.up 1)).symm.trans
    (h.trans h1)

end StatementNotions.EtaleCohomology
