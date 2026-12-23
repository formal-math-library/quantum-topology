import Canon.ClassicalLanglands.BunSemistable
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred
import Canon.Lemmas.StatementNotions.AmpleGenerator.SchemeModule
import Canon.Lemmas.StatementNotions.AmpleGenerator.Sections
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.LineBundle
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.Lemmas.StatementNotions.InducedBundle.BunIso
import Canon.Lemmas.StatementNotions.ModuliSpace.SEquivalence
import Canon.StatementNotions.AmpleGenerator

/-!
# Bundles on the empty scheme

All bundles on the empty scheme are isomorphic and semistable, so the stack is a point.

## Main results

* `StatementNotions.isAmpleGenerator_of_isEmpty`: the structure sheaf is an ample generator.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open ClassicalLanglands StackModule

namespace StatementNotions

section Over

variable {B : Scheme.{u}} {X Y : Over B}

/-- A map to an empty scheme over the base is an isomorphism. -/
theorem isIso_of_isEmpty_left (f : X ⟶ Y) [IsEmpty Y.left] : IsIso f :=
  have : IsIso ((Over.forget B).map f) := inferInstanceAs (IsIso f.left)
  isIso_of_reflects_iso f (Over.forget B)

/-- Maps from an empty scheme over the base agree. -/
theorem eq_of_isEmpty_left (f g : X ⟶ Y) [IsEmpty X.left] : f = g :=
  Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)

end Over

section Bundles

variable {B : Scheme.{u}} {C G : Over B} [GrpObj G] [IsEmpty C.left]

/-- A product with the empty scheme is empty. -/
theorem isEmpty_tensor_left (S : Over B) : IsEmpty (C ⊗ S).left :=
  Function.isEmpty (fst C S).left

/-- A bundle on the empty scheme is empty. -/
theorem isEmpty_tot_left {S : Over B} (P : SchemeTorsor G (C ⊗ S)) : IsEmpty P.tot.left :=
  have := isEmpty_tensor_left (C := C) S
  Function.isEmpty P.proj.left

/-- A family of bundles on the empty scheme over the base itself is universal. -/
def isTerminalOfIsEmpty (P : SchemeTorsor G (C ⊗ 𝟙_ (Over B))) :
    IsTerminal (⟨𝟙_ (Over B), P⟩ : Bun C G) := by
  have hC := isEmpty_tensor_left (C := C)
  refine IsTerminal.ofUniqueHom (fun a => ⟨toUnit a.base, ?_⟩) fun a m => ?_
  · have := hC a.base
    have := hC (𝟙_ (Over B))
    have := isEmpty_tot_left a.torsor
    have := isIso_of_isEmpty_left a.torsor.proj
    have := isIso_of_isEmpty_left P.proj
    have : IsEmpty (a.torsor.tot ⊗ G).left := Function.isEmpty (fst a.torsor.tot G).left
    exact ⟨a.torsor.proj ≫ (C ◁ toUnit a.base) ≫ inv P.proj,
      IsPullback.of_vert_isIso ⟨by simp⟩, eq_of_isEmpty_left _ _⟩
  · have := isEmpty_tot_left a.torsor
    exact Bun.Hom.ext' (toUnit_unique _ _) (eq_of_isEmpty_left _ _)

end Bundles

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsEmpty C.left] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

attribute [local instance] flat_asOver locallyOfFinitePresentation_asOver

/-- All bundles on the empty scheme are semistable. -/
theorem isSemistable_of_isEmpty
    (a : Bun C ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)))) : a.IsSemistable := by
  intro K _ _ _ _ s _
  let X := (Over.pullback (Spec (.of K) ↘ Spec (.of k))).obj C
  have : IsEmpty X.left := isEmpty_tensor_left (C := C) (Over.mk (Spec (.of K) ↘ Spec (.of k)))
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  exact isEmptyElim (Classical.arbitrary X.left)

variable (C A) in
/-- The semistable bundles. -/
abbrev semistableBundles :
    ObjectProperty (Bun C ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)))) :=
  Bun.IsSemistable

variable (C A) in
/-- The universal bundle on the empty scheme. -/
def emptyBundle : (semistableBundles C A).FullSubcategory :=
  ⟨⟨𝟙_ _, SchemeTorsor.trivial _ _⟩, isSemistable_of_isEmpty _⟩

variable (C A) in
/-- The universal bundle on the empty scheme is universal. -/
def isTerminalEmptyBundle : IsTerminal (emptyBundle C A) :=
  IsTerminal.ofUniqueHom (fun a => ObjectProperty.homMk ((isTerminalOfIsEmpty _).from a.obj))
    fun _ _ => ObjectProperty.hom_ext _ ((isTerminalOfIsEmpty _).hom_ext _ _)

variable (C A) in
/-- The base field is the moduli space of bundles on the empty scheme. -/
theorem isModuliSpace_of_isEmpty : IsModuliSpace (coconeOfDiagramTerminal
    (isTerminalEmptyBundle C A) ((semistableBundles C A).ι ⋙ Bun.toBase)) where
  nonempty_isColimit := ⟨colimitOfDiagramTerminal _ _⟩
  exists_lift K _ _ b p :=
    ⟨⟨⟨Over.mk b, SchemeTorsor.trivial _ _⟩, isSemistable_of_isEmpty _⟩, Iso.refl _,
      toUnit_unique _ _⟩
  eq_iff K _ _ b x y _ _ := by
    have h {z z' : (semistableBundles C A).FullSubcategory} (f : z ⟶ z') :
        ((semistableBundles C A).ι ⋙ Bun.toBase).IsStronglyCartesian
          (((semistableBundles C A).ι ⋙ Bun.toBase).map f) f :=
      isStronglyCartesian_ι_comp f
    let t := isTerminalEmptyBundle C A
    exact iff_of_true (toUnit_unique _ _)
      (isSEquivalent_of_eq (t.from x.left) (t.from y.left) (toUnit_unique _ _))

omit [IsAlgClosed k] [CharZero k] in
/-- A line bundle over a field has a non-zero section. -/
theorem exists_ne_zero_of_field {M : (Spec (CommRingCat.of k)).Modules}
    (hM : Scheme.Modules.IsLocallyFreeOfRank 1 M) : ∃ s : Γ(M, ⊤), s ≠ 0 := by
  obtain ⟨e⟩ := nonempty_iso_of_field (isLocallyFreeOfRank_one_structureModule _) hM
  exact exists_ne_zero_of_iso e (exists_structureModule_ne_zero _)

/-- **On the empty curve the structure sheaf is an ample generator.** -/
theorem isAmpleGenerator_of_isEmpty : IsAmpleGenerator (semistableBundles C A)
    (StackModule.const Bun.toBase (Scheme.Modules.structureModule (Spec (CommRingCat.of k)))) := by
  have hO := isLocallyFreeOfRank_one_structureModule (Spec (CommRingCat.of k))
  have hB := isLineBundle_const (Bun.toBase (C := C) (G :=
    (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)))) hO
  have ht := isTerminalOfIsEmpty (C := C) (SchemeTorsor.trivial
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))) _)
  refine ⟨hB, fun L hL => ⟨0, Or.inl ?_⟩, ⟨_, (emptyBundle C A).property,
    inferInstanceAs (Nonempty (Spec (CommRingCat.of k)))⟩,
    fun _ => ⟨⊤, fun _ => iff_of_true (isSemistable_of_isEmpty _) rfl⟩, _, 1,
    Scheme.Modules.structureModule _,
    isModuliSpace_of_isEmpty C A, one_pos, (sections_ne_bot_iff ht).2 ?_,
    isAmple_of_isAffine (X := Spec (CommRingCat.of k))
      (isInvertible_of_rank_one hO), ?_⟩
  · exact (nonempty_iso_iff_of_isTerminal ht).2
      (nonempty_iso_of_field (k := k) (hL.isLocallyFree _) (hB.isLocallyFree _))
  · exact exists_ne_zero_of_field (k := k) ((hB.tensorPow 1).isLocallyFree _)
  · have h₁ := isLineBundle_ofScheme (coconeOfDiagramTerminal (isTerminalEmptyBundle C A)
      ((semistableBundles C A).ι ⋙ Bun.toBase)).w hO
    have h₂ := (hB.tensorPow 1).pullback_coherent (semistableBundles C A).ι
    exact (nonempty_iso_iff_of_isTerminal (isTerminalEmptyBundle C A)).2
      (nonempty_iso_of_field (k := k) (h₁.isLocallyFree _) (h₂.isLocallyFree _))

end StatementNotions

end
