import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.WordClasses

/-!
# The maps of the letters on hypercohomology

The graded pieces of the extension of a word are built letter by letter from the maps of the
sections supported in a closed set and of the restriction to it. On the hypercohomology of the
constant sheaf the former maps are injective and the latter surjective.

## Main results

* `WebsterWilliamson.OpenBraid.splits_signedWalls`.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace StatementNotions.WebsterWilliamson

/-- A property of all shifts of an object, in other degrees. -/
theorem of_shift {C : Type*} [Category* C] [HasShift C ℤ] {E : C} (Q : C → Prop) {r : ℤ}
    (h : ∀ s : ℤ, Q (E⟦s + r⟧)) (s : ℤ) : Q (E⟦s⟧) := by
  have h := h (s - r)
  rwa [sub_add_cancel] at h

theorem BundleStep.ClosedPart.epi {D D' : Type*} [Category* D] [Category* D'] [Preadditive D]
    [HasBinaryBiproducts D] {n : ℕ} {K : OperatorFamily D n} {K' : OperatorFamily D' n}
    {P : D' ⥤ D} {i j : Fin n} {S : BundleStep K K' P i j} {Γ : D' ⥤ D'} {γ : 𝟭 D' ⟶ Γ}
    (O : S.ClosedPart Γ γ) (s : ℤ) : Epi (P.map (γ.app (K'.obj s))) :=
  have := O.isIso s
  epi_of_epi (S.v s) _

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

attribute [local instance] HasDerivedCategory.standard sheafLinear endGRing endGAlgebra
  directImagePlusCommShift

section Sum

variable {C : Type*} [Category* C] [Preadditive C] {F G : C ⥤ ModuleCat.{0} ℂ} (τ : F ⟶ G)
  {A B Y : C} {p : Y ⟶ A} {i : A ⟶ Y} {q : Y ⟶ B} {j : B ⟶ Y} (h : p ≫ i + q ≫ j = 𝟙 Y)

include h

/-- If the values of a natural map are monomorphisms at the summands of an object, they are so at
the object. -/
theorem mono_app_of_sum [F.Additive] (hA : Mono (τ.app A)) (hB : Mono (τ.app B)) :
    Mono (τ.app Y) := by
  refine Preadditive.mono_of_cancel_zero _ fun {P} x hx ↦ ?_
  have h' {Z : C} (p : Y ⟶ Z) (hZ : Mono (τ.app Z)) : x ≫ F.map p = 0 := by
    rw [← cancel_mono (τ.app Z), Category.assoc, τ.naturality, reassoc_of% hx, zero_comp, zero_comp]
  rw [← Category.comp_id x, ← F.map_id, ← h, F.map_add, F.map_comp, F.map_comp,
    Preadditive.comp_add, reassoc_of% h' _ hA, reassoc_of% h' _ hB, zero_comp, zero_comp, add_zero]

/-- If the values of a natural map are epimorphisms at the summands of an object, they are so at
the object. -/
theorem epi_app_of_sum [G.Additive] (hA : Epi (τ.app A)) (hB : Epi (τ.app B)) : Epi (τ.app Y) := by
  refine Preadditive.epi_of_cancel_zero _ fun {P} x hx ↦ ?_
  have h' {Z : C} (p : Z ⟶ Y) (hZ : Epi (τ.app Z)) : G.map p ≫ x = 0 := by
    rw [← cancel_epi (τ.app Z), ← τ.naturality_assoc, hx, comp_zero, comp_zero]
  rw [← Category.id_comp x, ← G.map_id, ← h, G.map_add, G.map_comp, G.map_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, h' _ hA, h' _ hB, comp_zero, comp_zero,
    add_zero]

end Sum

section Splits

variable {X X' : TopCat.{0}} {t : ℤ} {E E' : DPlus ℂ X} {L : List (Closeds X × Bool)}

/-- The hypercohomology in degree `t` of the term of degree `c` of the complex of a list. -/
abbrev pieceGroup (t : ℤ) (L : List (Closeds X × Bool)) (c : ℤ) :
    DPlus ℂ X ⥤ ModuleCat.{0} ℂ :=
  (pieceComplex L ⋙ (hypercohomologyPlus X t).mapHomologicalComplex _) ⋙
    HomologicalComplex.eval _ _ c

variable (t E) in
/-- On the hypercohomology groups in degree `t` that come from `E`, the map of every set with the
sign `true` in the list is injective, and the map of every set with the sign `false` surjective. -/
inductive Splits : List (Closeds X × Bool) → Prop
  | nil : Splits []
  | cons_true {Z : Closeds X} {L : List (Closeds X × Bool)} (hL : Splits L)
      (h : ∀ c, Mono ((pieceGroup t L c).map ((supportPlusMap ℂ Z).app E))) :
      Splits ((Z, true) :: L)
  | cons_false {Z : Closeds X} {L : List (Closeds X × Bool)} (hL : Splits L)
      (h : ∀ c, Epi ((pieceGroup t L c).map ((cutClosedPlusMap ℂ Z).app E))) :
      Splits ((Z, false) :: L)

namespace Splits

theorem of_sum {A B : DPlus ℂ X} (hA : Splits t A L) (hB : Splits t B L) {p : E ⟶ A}
    {i : A ⟶ E} {q : E ⟶ B} {j : B ⟶ E} (h : p ≫ i + q ≫ j = 𝟙 E) : Splits t E L := by
  induction hA with
  | nil => exact .nil
  | cons_true hA hA' ih =>
    obtain _ | ⟨hB, hB'⟩ := hB
    exact .cons_true (ih hB) fun c ↦ mono_app_of_sum
      (Functor.whiskerRight (supportPlusMap ℂ _) (pieceGroup t _ c)) h (hA' c) (hB' c)
  | cons_false hA hA' ih =>
    obtain _ | _ | ⟨hB, hB'⟩ := hB
    exact .cons_false (ih hB) fun c ↦ epi_app_of_sum
      (Functor.whiskerRight (cutClosedPlusMap ℂ _) (pieceGroup t _ c)) h (hA' c) (hB' c)

theorem of_isIso_desc {A B : DPlus ℂ X} (hA : Splits t A L) (hB : Splits t B L) {f : A ⟶ E}
    {g : B ⟶ E} (h : IsIso (biprod.desc f g)) : Splits t E L :=
  hA.of_sum hB (p := inv (biprod.desc f g) ≫ biprod.fst) (q := inv (biprod.desc f g) ≫ biprod.snd)
    (by rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← biprod.desc_eq,
      IsIso.inv_hom_id])

theorem of_iso (h : Splits t E L) (i : E ≅ E') : Splits t E' L :=
  h.of_sum h (p := i.inv) (i := i.hom) (q := 0) (j := 0) (by simp)

variable [T2Space X'] {π : X' ⟶ X} (hπ : IsClosedMap π) (hc : ∀ x, IsCompact (π ⁻¹' {x}))

variable (t L) in
/-- The hypercohomology groups of the terms of the complex of a list of preimages. -/
def pieceGroupIso (c : ℤ) :
    pieceGroup t (L.map (Prod.map (Closeds.preimage · π.hom.continuous) id)) c ≅
      directImagePlus ℂ π ⋙ pieceGroup t L c :=
  Functor.isoWhiskerRight (preimageIso (hypercohomologyPlus X t) (hypercohomologyPlus X' t) hπ hc
    (OpenBraid.hypercohomologyImageIso π t) L) (HomologicalComplex.eval _ _ c)

include hπ hc

theorem preimage {E : DPlus ℂ X'} (h : Splits t ((directImagePlus ℂ π).obj E) L) :
    Splits t E (L.map (Prod.map (Closeds.preimage · π.hom.continuous) id)) := by
  induction h with
  | nil => exact .nil
  | @cons_true Z L hL h ih =>
    refine .cons_true ih fun c ↦ ?_
    have h₁ := RespectsClosed.supportIso_supportPlusMap (directImageAdjunction ℂ π)
      (respectsClosed_inverseImagePlus π Z) E
    have h₂ := h c
    rw [← NatIso.naturality_2 (pieceGroupIso t L hπ hc c), Functor.comp_map]
    erw [← h₁]
    rw [Functor.map_comp]
    infer_instance
  | @cons_false Z L hL h ih =>
    refine .cons_false ih fun c ↦ ?_
    have h₁ := (respectsClosed_directImagePlus hπ hc Z).cutClosedPlusMap_cutIso E
    have h₂ := h c
    rw [← NatIso.naturality_2 (pieceGroupIso t L hπ hc c), Functor.comp_map]
    erw [← h₁]
    rw [Functor.map_comp]
    infer_instance

variable {A B : DPlus ℂ X'} (f : A ⟶ B) (c : ℤ)

theorem mono_preimage (h : Mono ((directImagePlus ℂ π).map f)) :
    Mono ((pieceGroup t (L.map (Prod.map (Closeds.preimage · π.hom.continuous) id)) c).map f) := by
  have := isSplitMono_of_mono ((directImagePlus ℂ π).map f)
  rw [← NatIso.naturality_2 (pieceGroupIso t L hπ hc c), Functor.comp_map]
  infer_instance

theorem epi_preimage (h : Epi ((directImagePlus ℂ π).map f)) :
    Epi ((pieceGroup t (L.map (Prod.map (Closeds.preimage · π.hom.continuous) id)) c).map f) := by
  have := isSplitEpi_of_epi ((directImagePlus ℂ π).map f)
  rw [← NatIso.naturality_2 (pieceGroupIso t L hπ hc c), Functor.comp_map]
  infer_instance

end Splits

end Splits

namespace OpenBraid

variable {n : ℕ} {x : CohomologyClass ℂ (TopCat.of Line) 2}
  (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)

include hx

theorem mono_map_supportPlusMap (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (s : ℤ) :
    Mono ((directImagePlus ℂ (TopCat.ofHom (tail (l := l)))).map
      ((supportPlusMap ℂ (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w)).app
        ((constantPlus ℂ (TopCat.of (OpenBraid (l :: w))))⟦s⟧))) :=
  of_shift (fun X ↦ Mono ((directImagePlus ℂ (TopCat.ofHom (tail (l := l)))).map
    ((supportPlusMap ℂ (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w)).app X)))
      (openPart hx l w 0).mono s

theorem epi_map_cutClosedPlusMap (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (s : ℤ) :
    Epi ((directImagePlus ℂ (TopCat.ofHom (tail (l := l)))).map
      ((cutClosedPlusMap ℂ (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w)).app
        ((constantPlus ℂ (TopCat.of (OpenBraid (l :: w))))⟦s⟧))) :=
  of_shift (fun X ↦ Epi ((directImagePlus ℂ (TopCat.ofHom (tail (l := l)))).map
    ((cutClosedPlusMap ℂ (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w)).app X)))
      (closedPart hx l w 0).epi s

/-- **The maps of the letters** on the hypercohomology of the shifts of the constant sheaf are
injective for positive signs and surjective for negative ones. -/
theorem splits_signedWalls (t s : ℤ) (w : List (Fin (n - 1) × Bool)) (ε : Fin w.length → Bool) :
    Splits t ((constantPlus ℂ (TopCat.of (OpenBraid w)))⟦s⟧) (signedWalls ε) := by
  induction w generalizing s with
  | nil => exact .nil
  | cons l w ih =>
    have h₁ : Splits t ((constantPlus ℂ (TopCat.of (OpenBraid (l :: w))))⟦s⟧)
        ((signedWalls fun a ↦ ε a.succ).map (Prod.map (Closeds.preimage · tail.continuous) id)) :=
      .preimage isClosedMap_tail isCompact_tail_fibre (.of_isIso_desc (ih s _) (ih (s - 2) _)
        (isIso_desc_shiftUnit (directImagePlus ℂ (TopCat.ofHom tail)) _ (classStep hx l w).isIso
          (sub_add_cancel s 2)))
    rw [signedWalls_cons]
    obtain h | h := (ε 0).eq_false_or_eq_true
    · rw [h]
      exact .cons_true h₁ fun c ↦ Splits.mono_preimage isClosedMap_tail isCompact_tail_fibre _ c
        (mono_map_supportPlusMap hx _ w s)
    · rw [h]
      exact .cons_false h₁ fun c ↦ Splits.epi_preimage isClosedMap_tail isCompact_tail_fibre _ c
        (epi_map_cutClosedPlusMap hx _ w s)

end OpenBraid

end WebsterWilliamson
