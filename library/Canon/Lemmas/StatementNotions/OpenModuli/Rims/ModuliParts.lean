/-
Unions of components of the moduli spaces of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.FillingCategories
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Parts
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.SmoothIso

/-!
# Parts of moduli spaces

A property of surfaces that does not change under isomorphisms and pullbacks defines a union of
components of the space of surfaces, of that of surfaces with chains of filling systems and of that
of chains of filling systems.  The functors between these categories respect such parts.

## Main definitions

* `StatementNotions.OpenModuli.GluingSystem.Part`: a property of families that defines a part.
* `StatementNotions.OpenModuli.ModuliPart`: a property of surfaces that defines a part.

## Main results

* `StatementNotions.OpenModuli.ModuliPart.flaggedSurfacesToSurfaces_mem_iff`,
  `StatementNotions.OpenModuli.ModuliPart.flaggedSurfacesToFlags_mem_iff`: the functors.
-/

open CategoryTheory Simplicial ChainFactorization

universe u v w

noncomputable section

namespace StatementNotions.OpenModuli

namespace GluingSystem

variable {L : Type u} {α β : OpenBoundary L}

/-- A property of the families between two objects that does not change under isomorphisms,
pullbacks and reversal. -/
structure Part {C : Type*} [Category* C] (S : GluingSystem.{u, v} C L) (α β : OpenBoundary L) where
  /-- The families in the part. -/
  mem : ∀ {c : C}, S.Family α β c → Prop
  mem_of_iso : ∀ {c : C} {x y : S.Family α β c}, S.iso _ _ _ x y → mem x → mem y
  mem_pull_iff : ∀ {c c' : C} (θ : c ⟶ c') (x : S.Family α β c'), mem (S.pull θ x) ↔ mem x
  mem_reverse_iff : ∀ {c : C} (x : S.Family α β c), mem (S.reverse x) ↔ mem x

namespace Part

/-- The families of a part over the values of a functor. -/
def restrict {C C' : Type*} [Category* C] [Category* C'] {S : GluingSystem.{u, v} C L}
    (I : S.Part α β) (F : C' ⥤ C) : (S.restrict F).Part α β where
  mem := I.mem
  mem_of_iso := I.mem_of_iso
  mem_pull_iff θ := I.mem_pull_iff (F.map θ)
  mem_reverse_iff := I.mem_reverse_iff

/-- The components of a part. -/
def components {D : Type*} [Category* D] {S : GluingSystem.{u, v} (SimplexCategory × D) L}
    (I : S.Part α β) : S.components.Part α β where
  mem := I.mem
  mem_of_iso {d x y} h := by
    suffices I.mem x ↔ I.mem y from this.1
    induction h with
    | rel x y h =>
      obtain ⟨z, hx, hy⟩ := h
      exact ⟨fun h => I.mem_of_iso ((S.iso _ _ _).symm hy) ((I.mem_pull_iff _ z).2
          ((I.mem_pull_iff _ z).1 (I.mem_of_iso hx h))),
        fun h => I.mem_of_iso ((S.iso _ _ _).symm hx) ((I.mem_pull_iff _ z).2
          ((I.mem_pull_iff _ z).1 (I.mem_of_iso hy h)))⟩
    | refl x => exact .rfl
    | symm x y _ h => exact h.symm
    | trans x y z _ _ h h' => exact h.trans h'
  mem_pull_iff θ := I.mem_pull_iff _
  mem_reverse_iff := I.mem_reverse_iff

variable {S : GluingSystem.{u, v} SimplexCategory L} (I : S.Part α β) {n : ℕ}

theorem exists_cls_iff {x : S.Family α β ⦋n⦌} : (∃ y, I.mem y ∧ S.cls y = S.cls x) ↔ I.mem x :=
  ⟨fun ⟨_, hy, h⟩ => I.mem_of_iso (S.cls_eq_cls.1 h) hy, fun h => ⟨x, h, rfl⟩⟩

/-- The classes of the families of a part. -/
def classes : (S.hom α β).Part where
  mem {n} σ := ∃ x : S.Family α β ⦋n⦌, I.mem x ∧ S.cls x = σ
  mem_map_iff θ σ := by
    obtain ⟨x, rfl⟩ := S.cls_surjective σ
    rw [S.map_cls, I.exists_cls_iff, I.exists_cls_iff, I.mem_pull_iff]
  mem_reverse_iff σ := by
    obtain ⟨x, rfl⟩ := S.cls_surjective σ
    rw [S.reverse_cls, I.exists_cls_iff, I.exists_cls_iff, I.mem_reverse_iff]

theorem mem_classes_iff {x : S.Family α β ⦋n⦌} : I.classes.mem (S.cls x) ↔ I.mem x :=
  I.exists_cls_iff

/-- Maps of families that respect two parts respect their classes. -/
theorem mem_classes_map_iff {S' : GluingSystem.{u, w} SimplexCategory L} (I' : S'.Part α β)
    (F : S.FamilyMap S') (h : ∀ {c} (x : S.Family α β c), I'.mem (F.map x) ↔ I.mem x)
    (σ : (S.hom α β).simplices _⦋n⦌) :
    I'.classes.mem ((F.functor.map α β).toFun n σ) ↔ I.classes.mem σ := by
  obtain ⟨x, rfl⟩ := S.cls_surjective σ
  rw [I.mem_classes_iff, ← h, ← I'.mem_classes_iff, ← F.classMap_cls]
  rfl

end Part

end GluingSystem

variable {L : Type u}

/-- A property of surfaces that does not change under isomorphisms and pullbacks. -/
structure ModuliPart (α β : OpenClosedBoundary L) where
  /-- The surfaces in the part. -/
  mem : ∀ {n : ℕ}, SurfaceFamily α β n → Prop
  mem_of_isSmoothIso : ∀ {n : ℕ} {X Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier}, X.IsSmoothIso Y φ → mem Y → mem X
  mem_comap_iff : ∀ {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (X : SurfaceFamily α β n),
    mem (X.comap θ) ↔ mem X

namespace ModuliPart

/-- The surfaces in two parts. -/
instance (α β : OpenClosedBoundary L) : Min (ModuliPart α β) where
  min P Q :=
    { mem X := P.mem X ∧ Q.mem X
      mem_of_isSmoothIso h := .imp (P.mem_of_isSmoothIso h) (Q.mem_of_isSmoothIso h)
      mem_comap_iff θ X := and_congr (P.mem_comap_iff θ X) (Q.mem_comap_iff θ X) }

variable {α β : OpenBoundary L} (P Q : ModuliPart α.1 β.1) (T : OrientationTheory L)

/-- The surfaces of a part with orientations. -/
def oriented : (orientedSystem T).Part α β where
  mem x := P.mem x.1
  mem_of_iso := fun h hx => by
    obtain ⟨_, h', -⟩ := ((orientedSystem T).iso _ _ _).symm h
    exact P.mem_of_isSmoothIso h'.isSmoothIso hx
  mem_pull_iff _ _ := P.mem_comap_iff _ _
  mem_reverse_iff _ := .rfl

/-- The surfaces of a part with orientations and chains of filling systems. -/
def flagged : (flagSystem T).Part α β where
  mem x := P.mem x.surface
  mem_of_iso := fun ⟨_, h⟩ hx => by
    obtain ⟨_, h', -⟩ := h.exists_symm
    exact P.mem_of_isSmoothIso h'.isSmoothIso hx
  mem_pull_iff _ _ := P.mem_comap_iff _ _
  mem_reverse_iff _ := .rfl

/-- A part in the category of surfaces. -/
abbrev surfaceClasses : ((orientedSystem T).category.hom α β).Part := (P.oriented T).classes

/-- A part in the category of surfaces with chains of filling systems. -/
abbrev flaggedClasses : ((flaggedSurfaces T).hom α β).Part := ((P.flagged T).restrict _).classes

/-- A part in the category of chains of filling systems. -/
abbrev fillingClasses : ((fillingFlags T).hom α β).Part :=
  ((P.flagged T).components.restrict _).classes

theorem flaggedSurfacesToSurfaces_mem_iff {n : ℕ}
    (σ : ((flaggedSurfaces T).hom α β).simplices _⦋n⦌) :
    (P.surfaceClasses T).mem (((flaggedSurfacesToSurfaces T).map α β).toFun n σ) ↔
      (P.flaggedClasses T).mem σ :=
  GluingSystem.Part.mem_classes_map_iff _ _ _ (fun _ => .rfl) σ

theorem flaggedSurfacesToFlags_mem_iff {n : ℕ}
    (σ : ((flaggedSurfaces T).hom α β).simplices _⦋n⦌) :
    (P.fillingClasses T).mem (((flaggedSurfacesToFlags T).map α β).toFun n σ) ↔
      (P.flaggedClasses T).mem σ :=
  GluingSystem.Part.mem_classes_map_iff _ _ _ (fun x => (P.flagged T).mem_pull_iff _ x) σ

end ModuliPart

end StatementNotions.OpenModuli
