import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientProjection
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.GeneratingProducts

/-!
# Finite powers of maps of prestacks

A property of maps of prestacks that products keep holds for the finite powers of a map.  This is
applied to affine maps, and to maps along which sheaves on all products pull back fully faithfully.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main definitions and results

* `MainEquivalence.mem_of_isLimit_fan`: finite powers.
* `MainEquivalence.isAffineMorphism_of_isLimit_fan`: powers of affine maps.
* `MainEquivalence.universallyFaithful`, `MainEquivalence.universallyFaithful_of_isLimit_fan`: fully
  faithful pullback of sheaves.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor
open Limits (Fan IsLimit BinaryFan)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- **Powers of maps**: a property of maps of prestacks that products keep holds for the finite
powers of a map. -/
theorem mem_of_isLimit_fan {P : MorphismProperty (Prestack k)} [P.RespectsIso]
    (h₀ : P (𝟙 (point k)))
    (hP : ∀ {A B A' B' : Prestack k} {f : A ⟶ B} {g : A' ⟶ B'}, P f → P g → P (prod.map f g))
    {Y Z : Prestack k} {f : Y ⟶ Z} (hf : P f) {J : Type*} [Finite J] {A B : Prestack k}
    {a : J → (A ⟶ Y)} {b : J → (B ⟶ Z)} (hA : IsLimit (Fan.mk A a)) (hB : IsLimit (Fan.mk B b))
    {g : A ⟶ B} (hg : ∀ j, g ≫ b j = a j ≫ f) : P g := by
  have key : ∀ n : ℕ, ∃ (A B : Prestack k) (a : Fin n → (A ⟶ Y)) (b : Fin n → (B ⟶ Z))
      (_ : IsLimit (Fan.mk A a)) (_ : IsLimit (Fan.mk B b)) (g : A ⟶ B),
      (∀ j, g ≫ b j = a j ≫ f) ∧ P g := fun n => by
    induction n with
    | zero =>
      have h (Y : Prestack k) : IsLimit (Fan.mk (point k) fun j : Fin 0 =>
          j.elim0 (α := point k ⟶ Y)) :=
        Fan.IsLimit.mk _ (fun s => toPoint _) (fun s j => j.elim0) fun s m _ => toPoint_ext _ _
      exact ⟨_, _, _, _, h Y, h Z, 𝟙 _, fun j => j.elim0, h₀⟩
    | succ n ih =>
      obtain ⟨A, B, a, b, hA, hB, g, hg, h⟩ := ih
      have e (Y A : Prestack k) : IsLimit (BinaryFan.mk (prod.fst Y A) (prod.snd Y A)) :=
        BinaryFan.isLimitMk (fun s => prod.lift s.fst s.snd) (fun _ => prod.lift_fst _ _)
          (fun _ => prod.lift_snd _ _) fun s m h₁ h₂ => prod.hom_ext
            (h₁.trans (prod.lift_fst _ _).symm) (h₂.trans (prod.lift_snd _ _).symm)
      refine ⟨_, _, _, _, extendFanIsLimit (fun _ => Y) hA (e Y A),
        extendFanIsLimit (fun _ => Z) hB (e Z B), prod.map f g,
        Fin.cases (prod.map_fst _ _) fun j => ?_, hP hf h⟩
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b j) (prod.map_snd f g))).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hg j)).trans (Category.assoc _ _ _).symm))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨A', B', a', b', hA', hB', g', hg', h⟩ := key n
  let eA := (Fan.isLimitEquivOfEquiv e.symm _ hA).conePointUniqueUpToIso hA'
  let eB := (Fan.isLimitEquivOfEquiv e.symm _ hB).conePointUniqueUpToIso hB'
  refine (P.arrow_mk_iso_iff (Arrow.isoMk eA eB (Fan.IsLimit.hom_ext hB' _ _ fun j => ?_))).2 h
  change (eA.hom ≫ g') ≫ b' j = (g ≫ eB.hom) ≫ b' j
  have h₁ : eA.hom ≫ a' j = a (e.symm j) := IsLimit.conePointUniqueUpToIso_hom_comp _ hA' ⟨j⟩
  have h₂ : eB.hom ≫ b' j = b (e.symm j) := IsLimit.conePointUniqueUpToIso_hom_comp _ hB' ⟨j⟩
  rw [Category.assoc, hg', ← Category.assoc, h₁, Category.assoc, h₂, hg]

/-- A property of maps that composites and products with prestacks keep is kept by products. -/
theorem prodMap_mem {P : MorphismProperty (Prestack k)} [P.RespectsIso]
    [P.IsStableUnderComposition]
    (hP : ∀ (Z : Prestack k) {A B : Prestack k} {f : A ⟶ B}, P f → P (prod.map (𝟙 Z) f))
    {A B A' B' : Prestack k} {f : A ⟶ B} {g : A' ⟶ B'} (hf : P f) (hg : P g) :
    P (prod.map f g) := by
  have h : prod.map f (𝟙 A') = (prodSwap A A').hom ≫ prod.map (𝟙 A') f ≫ (prodSwap A' B).hom := by
    refine prod.hom_ext ?_ ?_ <;> simp only [prodSwap, Category.assoc, prod.lift_fst, prod.lift_snd,
      prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_snd.{u}, Category.comp_id]
  rw [show prod.map f g = prod.map f (𝟙 A') ≫ prod.map (𝟙 B) g by
    rw [prodMap_comp_prodMap, Category.id_comp, Category.comp_id], h]
  exact P.comp_mem _ _ ((P.cancel_left_of_respectsIso _ _).2
    ((P.cancel_right_of_respectsIso _ _).2 (hP A' hf))) (hP B hg)

/-- Isomorphisms of prestacks are affine. -/
theorem isAffineMorphism_points_of_isIso {A B : Prestack k} (e : A ⟶ B) [IsIso e] :
    IsAffineMorphism (Hom.points e) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations A.property
  have : IsIso (Hom.points e) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e))
  exact isAffineMorphism_of_isEquivalence (InfinityCat.isEquivalence_of_isIso _)

/-- The products of finite powers of affine maps with prestacks are affine. -/
theorem isAffineMorphism_of_isLimit_fan {Y Z A B : Prestack k} {f : Y ⟶ Z}
    (hf : IsAffineMorphism (Hom.points f)) {J : Type*} [Finite J] {a : J → (A ⟶ Y)}
    {b : J → (B ⟶ Z)} (hA : IsLimit (Fan.mk A a)) (hB : IsLimit (Fan.mk B b)) {g : A ⟶ B}
    (hg : ∀ j, g ≫ b j = a j ≫ f) (R : Prestack k) :
    IsAffineMorphism (Hom.points (prod.map g (𝟙 R))) := by
  have := animatedAlgebras.quasicategory k
  have (A : Prestack k) := quasicategory_of_leftFibrations A.property
  let P : MorphismProperty (Prestack k) := fun _ _ f => IsAffineMorphism (Hom.points f)
  have : P.IsStableUnderComposition := ⟨fun _ _ hf hg => hf.comp hg⟩
  have hP : MorphismProperty.isomorphisms _ ≤ P := fun _ _ e (_ : IsIso e) =>
    isAffineMorphism_points_of_isIso e
  have : P.RespectsIso := MorphismProperty.respectsIso_of_isStableUnderComposition hP
  have h {A B A' B' : Prestack k} {f : A ⟶ B} {g : A' ⟶ B'} : P f → P g → P (prod.map f g) :=
    prodMap_mem fun Z A B f hf => hf.of_isPullback (isPullback_prodMap_id Z f).flip
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ Z.property)
  exact h (mem_of_isLimit_fan (P := P) (hP _ (.infer_property _)) h hf hA hB hg)
    (hP _ (.infer_property _))

variable [CharZero k]

variable (k) in
/-- Pullback of sheaves along the products of the map with all prestacks is fully faithful. -/
def universallyFaithful : MorphismProperty (Prestack k) :=
  fun _ _ f => ∀ Z : Prestack k, Nonempty (sheafPullback (prod.map (𝟙 Z) f)).FullyFaithful

theorem isomorphisms_le_universallyFaithful :
    MorphismProperty.isomorphisms _ ≤ universallyFaithful k := fun A B e (_ : IsIso e) Z => by
  have : IsIso (prod.map (𝟙 Z) e) := ⟨prod.map (𝟙 Z) (inv e), by
    rw [prod.map_id_comp, IsIso.hom_inv_id, prod.map_id_id], by
    rw [prod.map_id_comp, IsIso.inv_hom_id, prod.map_id_id]⟩
  have := isEquivalence_sheafPullback_of_isIso (prod.map (𝟙 Z) e)
  exact ⟨.ofFullyFaithful _⟩

instance : (universallyFaithful k).IsStableUnderComposition := ⟨fun f g hf hg Z => by
  obtain ⟨hf⟩ := hf Z
  obtain ⟨hg⟩ := hg Z
  rw [← prod.map_id_comp, sheafPullback_comp]
  exact ⟨hg.comp hf⟩⟩

instance : (universallyFaithful k).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition isomorphisms_le_universallyFaithful

/-- Products of such maps. -/
theorem universallyFaithful_prodMap {A B A' B' : Prestack k} {f : A ⟶ B} {g : A' ⟶ B'}
    (hf : universallyFaithful k f) (hg : universallyFaithful k g) :
    universallyFaithful k (prod.map f g) := by
  refine prodMap_mem (P := universallyFaithful k) (fun Y A B f hf Z => ?_) hf hg
  have h : prod.map (𝟙 Z) (prod.map (𝟙 Y) f) =
      (prodAssoc Z Y A).inv ≫ prod.map (𝟙 (prod Z Y)) f ≫ (prodAssoc Z Y B).hom := by
    refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;> simp only [prodAssoc, Category.assoc,
      prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_fst.{u},
      reassoc_of% @prod.lift_snd.{u}, reassoc_of% @prod.map_fst.{u}, Category.comp_id,
      Category.id_comp]
  obtain ⟨hf⟩ := hf (prod Z Y)
  have := isEquivalence_sheafPullback_of_isIso (prodAssoc Z Y A).inv
  have := isEquivalence_sheafPullback_of_isIso (prodAssoc Z Y B).hom
  rw [h, sheafPullback_comp, sheafPullback_comp]
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful _).comp hf).comp (.ofFullyFaithful _)⟩

/-- The products of finite powers of such maps with prestacks. -/
theorem universallyFaithful_of_isLimit_fan {Y Z A B : Prestack k} {f : Y ⟶ Z}
    (hf : universallyFaithful k f) {J : Type*} [Finite J] {a : J → (A ⟶ Y)} {b : J → (B ⟶ Z)}
    (hA : IsLimit (Fan.mk A a)) (hB : IsLimit (Fan.mk B b)) {g : A ⟶ B}
    (hg : ∀ j, g ≫ b j = a j ≫ f) (R : Prestack k) :
    universallyFaithful k (prod.map g (𝟙 R)) := by
  have h (R : Prestack k) : universallyFaithful k (𝟙 R) :=
    isomorphisms_le_universallyFaithful (𝟙 R) (inferInstanceAs (IsIso (𝟙 R)))
  exact universallyFaithful_prodMap (mem_of_isLimit_fan (P := universallyFaithful k) (h (point k))
    universallyFaithful_prodMap hf hA hB hg) (h R)

end MainEquivalence
