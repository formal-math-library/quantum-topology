import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.Sections
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# The triangles of symmetric powers

In a closed symmetric monoidal triangulated category over the rational numbers let `q : C ⟶ C'` be
the cofibre of a map `φ` from the unit to `C`.  If the objects on which the coordinate given by `φ`
has a section detect zero, then the cofibre of the multiplication with `φ` from a symmetric power of
`C` to the next one is the symmetric power of `C'`.

The maps to an object with a section see this as a short exact sequence: they are the invariant maps
from tensor powers, the multiplication becomes the contraction of a letter, and a map killed by all
contractions comes from the tensor power of `C'`.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsSymExact`: the triangles of symmetric powers.

## Main results

* `SatakeTheory.CoarseFunctor.eq_zero_of_tensorPowMap_comp`,
  `SatakeTheory.CoarseFunctor.exists_tensorPowMap_comp_eq`: the maps from tensor powers of the cofibre
  to a class of objects.
* `SatakeTheory.CoarseFunctor.isSymExact_of_detect`: the triangles exist.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated Equiv

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Closed

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalClosed D] {C C' Y : D} {q : C ⟶ C'}

theorem eq_zero_of_tensorHom_comp {A A' : D} {r : A ⟶ A'}
    (hr : ∀ f : A' ⟶ (ihom C').obj Y, r ≫ f = 0 → f = 0)
    (hq : ∀ f : C' ⊗ A ⟶ Y, q ▷ A ≫ f = 0 → f = 0) {f : C' ⊗ A' ⟶ Y} (hf : (q ⊗ₘ r) ≫ f = 0) :
    f = 0 := by
  have h : MonoidalClosed.curry f = 0 := hr _ (by
    rw [← MonoidalClosed.curry_natural_left, hq _ ((tensorHom_def_assoc q r f).symm.trans hf),
      MonoidalClosed.curry_eq, Functor.map_zero, comp_zero])
  rw [← MonoidalClosed.uncurry_curry f, h, MonoidalClosed.uncurry_eq,
    MonoidalPreadditive.whiskerLeft_zero, zero_comp]

/-- **Maps from a power of `C'`** to the objects of a class are determined on the power of `C` if
this is so for one letter. -/
theorem eq_zero_of_tensorPowMap_comp {S : D → Prop} (hS' : ∀ Y, S Y → S ((ihom C').obj Y))
    (hq : ∀ Y, S Y → ∀ (n : ℕ) (f : C' ⊗ tensorPow C n ⟶ Y), q ▷ tensorPow C n ≫ f = 0 → f = 0)
    (n : ℕ) (hY : S Y) (f : tensorPow C' n ⟶ Y) (hf : tensorPowMap q n ≫ f = 0) : f = 0 := by
  induction n generalizing Y with
  | zero => exact (Category.id_comp f).symm.trans hf
  | succ n ih => exact eq_zero_of_tensorHom_comp (ih (hS' Y hY)) (hq Y hY n) hf

end Closed

section Triangles

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Maps from the third object of a distinguished triangle are determined on the second one if the
maps from the first object to a shift extend to the second one. -/
theorem eq_zero_of_mor₂_comp {T : Triangle D} (hT : T ∈ distTriang D) {Y : D}
    (h : ∀ f : T.obj₁ ⟶ Y⟦(-1 : ℤ)⟧, ∃ g, T.mor₁ ≫ g = f) {f : T.obj₃ ⟶ Y}
    (hf : T.mor₂ ≫ f = 0) : f = 0 := by
  obtain ⟨g, rfl⟩ := T.yoneda_exact₃ hT f hf
  obtain ⟨g', hg'⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (g ≫ (shiftNegShift Y (1 : ℤ)).inv)
  obtain ⟨g'', rfl⟩ := h g'
  have : g = T.mor₁⟦(1 : ℤ)⟧' ≫ g''⟦(1 : ℤ)⟧' ≫ (shiftNegShift Y (1 : ℤ)).hom := by
    rw [← Functor.map_comp_assoc, hg', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [this, reassoc_of% comp_distTriang_mor_zero₃₁ _ hT, zero_comp]

/-- A sequence of two maps is part of a distinguished triangle if maps to enough objects make it a
short exact sequence. -/
theorem exists_distinguished_of_detect {A B E : D} {m : A ⟶ B} {p : B ⟶ E} (h0 : m ≫ p = 0)
    {S : D → Prop} (hS : ∀ Y, S Y → S (Y⟦(-1 : ℤ)⟧))
    (h1 : ∀ Y, S Y → ∀ f : A ⟶ Y, ∃ g, m ≫ g = f)
    (h2 : ∀ Y, S Y → ∀ g : B ⟶ Y, m ≫ g = 0 → ∃ h, p ≫ h = g)
    (h3 : ∀ Y, S Y → ∀ h : E ⟶ Y, p ≫ h = 0 → h = 0)
    (hD : ∀ K : D, (∀ Y, S Y → ∀ f : K ⟶ Y, f = 0) → IsZero K) :
    ∃ δ, Triangle.mk m p δ ∈ distTriang D := by
  obtain ⟨Q, r, d, h⟩ := distinguished_cocone_triangle m
  have hr : m ≫ r = 0 := comp_distTriang_mor_zero₁₂ _ h
  obtain ⟨u, rfl⟩ : ∃ u : Q ⟶ E, p = r ≫ u := Triangle.yoneda_exact₂ _ h p h0
  obtain ⟨K, v, w, hK⟩ := distinguished_cocone_triangle u
  have hv : u ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hK
  have hu (Y : D) (hY : S Y) (g : Q ⟶ Y) : ∃ g', u ≫ g' = g := by
    obtain ⟨g', hg'⟩ := h2 Y hY (r ≫ g) (by rw [← Category.assoc, hr, zero_comp])
    refine ⟨g', sub_eq_zero.1 (eq_zero_of_mor₂_comp h (h1 _ (hS Y hY)) ?_)⟩
    change r ≫ (u ≫ g' - g) = 0
    rw [Preadditive.comp_sub, ← Category.assoc, hg', sub_self]
  have : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hK).1 (hD K fun Y hY f =>
    eq_zero_of_mor₂_comp hK (hu _ (hS Y hY)) (h3 Y hY _ (by
      change (r ≫ u) ≫ v ≫ f = 0
      rw [Category.assoc, ← Category.assoc u, hv, zero_comp, comp_zero])))
  refine ⟨inv u ≫ d, isomorphic_distinguished _ h _ (Triangle.isoMk _ _ (Iso.refl A) (Iso.refl B)
    (asIso u).symm ((Category.comp_id m).trans (Category.id_comp m).symm) ?_ ?_)⟩
  · change (r ≫ u) ≫ inv u = 𝟙 B ≫ r
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change (inv u ≫ d) ≫ (𝟙 A)⟦(1 : ℤ)⟧' = inv u ≫ d
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

variable [MonoidalCategory D] [SymmetricCategory D] [∀ M : D, (tensorRight M).CommShift ℤ]
  [∀ M : D, (tensorRight M).IsTriangulated]
  {C C' Y : D} {φ : 𝟙_ D ⟶ C} {q : C ⟶ C'} {δ : C' ⟶ (𝟙_ D)⟦(1 : ℤ)⟧}
  (hT : Triangle.mk φ q δ ∈ distTriang D)

include hT

omit [SymmetricCategory D] in
theorem exists_whiskerRight_comp_eq {W : D} {f : C ⊗ W ⟶ Y} (hf : insertFirst φ W ≫ f = 0) :
    ∃ g, q ▷ W ≫ g = f := by
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ ((tensorRight W).map_distinguished _ hT) f
    (show φ ▷ W ≫ f = 0 by simpa [insertFirst] using hf)
  exact ⟨g, hg.symm⟩

theorem HasSection.eq_zero_of_whiskerRight_comp (hY : HasSection φ Y) {W : D} {f : C' ⊗ W ⟶ Y}
    (hf : q ▷ W ≫ f = 0) : f = 0 := by
  refine eq_zero_of_mor₂_comp ((tensorRight W).map_distinguished _ hT) (fun g => ?_) hf
  obtain ⟨s, hs⟩ := (hY.shift (-1)).exists_section
  let g' : 𝟙_ D ⊗ W ⟶ Y⟦(-1 : ℤ)⟧ := g
  have h := insertFirst_naturality_assoc φ ((λ_ W).inv ≫ g') s
  rw [hs, Category.comp_id, insertFirst, Category.assoc, cancel_epi] at h
  exact ⟨C ◁ ((λ_ W).inv ≫ g') ≫ s, h⟩

variable [MonoidalClosed D]

omit [SymmetricCategory D] in
theorem exists_tensorHom_comp_eq {A A' : D} {r : A ⟶ A'} (hr : ∀ f : A' ⟶ Y, r ≫ f = 0 → f = 0)
    {f : C ⊗ A ⟶ Y} (hf : insertFirst φ A ≫ f = 0) {g : A' ⟶ (ihom C).obj Y}
    (hg : r ≫ g = MonoidalClosed.curry f) : ∃ g, (q ⊗ₘ r) ≫ g = f := by
  have h : C ◁ r ≫ MonoidalClosed.uncurry g = f := by
    rw [← MonoidalClosed.uncurry_natural_left, hg, MonoidalClosed.uncurry_curry]
  obtain ⟨g', hg'⟩ := exists_whiskerRight_comp_eq hT (f := MonoidalClosed.uncurry g) (hr _ (by
    rw [← insertFirst_naturality_assoc, h, hf]))
  exact ⟨g', by rw [tensorHom_def', Category.assoc, hg', h]⟩

variable [MonoidalPreadditive D]

/-- **A map from a power of `C`** that vanishes after every insertion of `φ` factors over the power
of the cofibre. -/
theorem exists_tensorPowMap_comp_eq {S : D → Prop} (hS : ∀ Y, S Y → S ((ihom C).obj Y))
    (hS' : ∀ Y, S Y → S ((ihom C').obj Y))
    (hq : ∀ Y, S Y → ∀ (n : ℕ) (f : C' ⊗ tensorPow C n ⟶ Y), q ▷ tensorPow C n ≫ f = 0 → f = 0)
    (n : ℕ) (hY : S Y) {f : tensorPow C (n + 1) ⟶ Y}
    (hf : ∀ σ, insertPow φ n ≫ (permPow C (n + 1) σ).hom ≫ f = 0) :
    ∃ g, tensorPowMap q (n + 1) ≫ g = f := by
  have h1 {m : ℕ} {Z : D} {f : tensorPow C (m + 1) ⟶ Z}
      (hf : ∀ σ, insertPow φ m ≫ (permPow C (m + 1) σ).hom ≫ f = 0) :
      insertPow φ m ≫ f = 0 := by
    have h := hf 1
    rw [map_one] at h
    exact (congrArg _ (Category.id_comp f).symm).trans h
  have h2 {A A' B Z : D} {g : A ⟶ A'} {h : A' ⟶ B} {f : C ⊗ B ⟶ Z} (hf : C ◁ g ≫ C ◁ h ≫ f = 0) :
      g ≫ h ≫ MonoidalClosed.curry f = 0 := by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, hf,
      MonoidalClosed.curry_eq, Functor.map_zero, comp_zero]
  induction n generalizing Y with
  | zero =>
    exact exists_tensorHom_comp_eq hT (eq_zero_of_tensorPowMap_comp hS' hq 0 hY) (h1 hf)
      (Category.id_comp _)
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih (hS Y hY) (f := MonoidalClosed.curry (A := C) f) fun τ => by
      have h3 := hf (Perm.decomposeFin.symm (0, τ) * swap 0 1)
      rw [map_mul, permPow_decomposeFin, permPow_swap] at h3
      exact h2 ((congrArg (· ≫ _) (whiskerLeft_insertFirst_eq φ (tensorPow C n))).trans
        ((Category.assoc _ _ _).trans ((congrArg _ (Category.assoc _ _ _).symm).trans h3)))
    exact exists_tensorHom_comp_eq hT (eq_zero_of_tensorPowMap_comp hS' hq (n + 1) hY) (h1 hf) hg

theorem HasSection.eq_zero_of_tensorPowMap_comp (hY : HasSection φ Y) {n : ℕ}
    {f : tensorPow C' n ⟶ Y} (hf : tensorPowMap q n ≫ f = 0) : f = 0 :=
  SatakeTheory.CoarseFunctor.eq_zero_of_tensorPowMap_comp (fun _ h => h.ihom_obj C')
    (fun _ h _ _ => h.eq_zero_of_whiskerRight_comp hT) n hY f hf

theorem HasSection.exists_tensorPowMap_comp_eq (hY : HasSection φ Y) {n : ℕ}
    {f : tensorPow C (n + 1) ⟶ Y}
    (hf : ∀ σ, insertPow φ n ≫ (permPow C (n + 1) σ).hom ≫ f = 0) :
    ∃ g, tensorPowMap q (n + 1) ≫ g = f :=
  SatakeTheory.CoarseFunctor.exists_tensorPowMap_comp_eq hT (fun _ h => h.ihom_obj C)
    (fun _ h => h.ihom_obj C') (fun _ h _ _ => h.eq_zero_of_whiskerRight_comp hT) n hY hf

end Triangles

section Powers

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [SymmetricCategory D]
  [Linear ℚ D] [IsIdempotentComplete D]

omit [IsIdempotentComplete D] in
theorem average_naturality (χ : ℤˣ →* ℤˣ) {X Y : D} (f : X ⟶ Y) (n : ℕ) :
    average χ X n ≫ tensorPowMap f n = tensorPowMap f n ≫ average χ Y n := by
  simp [average, permPow_naturality, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The map of symmetric powers that multiplies with a map from the unit. -/
def symInsert {C : D} (φ : 𝟙_ D ⟶ C) (n : ℕ) : symPow C n ⟶ symPow C (n + 1) :=
  (λ_ _).inv ≫ φ ▷ _ ≫ C ◁ charPow.ι 1 C n ≫ charPow.π 1 C (n + 1)

theorem symInsert_eq {C : D} (φ : 𝟙_ D ⟶ C) (n : ℕ) : symInsert φ n =
    charPow.ι 1 C n ≫ insertPow φ n ≫ charPow.π 1 C (n + 1) :=
  ((Category.assoc _ _ _).trans (by rfl)).symm.trans (insertFirst_naturality_assoc φ _ _)

/-- The map of symmetric or exterior powers given by a map. -/
def charPowMap (χ : ℤˣ →* ℤˣ) {C C' : D} (q : C ⟶ C') (n : ℕ) : charPow χ C n ⟶ charPow χ C' n :=
  charPow.ι χ C n ≫ tensorPowMap q n ≫ charPow.π χ C' n

/-- The map of symmetric powers given by a map. -/
abbrev symPowMap {C C' : D} (q : C ⟶ C') (n : ℕ) : symPow C n ⟶ symPow C' n :=
  charPowMap 1 q n

theorem π_charPowMap (χ : ℤˣ →* ℤˣ) {C C' : D} (q : C ⟶ C') (n : ℕ) :
    charPow.π χ C n ≫ charPowMap χ q n = tensorPowMap q n ≫ charPow.π χ C' n := by
  rw [charPowMap, ← Category.assoc, charPow.π_ι, ← Category.assoc, average_naturality,
    Category.assoc, ← charPow.π_ι, Category.assoc, charPow.ι_π, Category.comp_id]

variable [MonoidalPreadditive D] {C C' : D} {φ : 𝟙_ D ⟶ C} {q : C ⟶ C'} (h : φ ≫ q = 0) (n : ℕ)
include h

omit [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D] in
/-- Words with the letter `φ` are killed by maps that kill `φ`. -/
theorem insertPow_comp_tensorPowMap : insertPow φ n ≫ tensorPowMap q (n + 1) = 0 := by
  change insertFirst φ (tensorPow C n) ≫ (q ⊗ₘ tensorPowMap q n) = 0
  rw [tensorHom_def, insertFirst, Category.assoc, ← comp_whiskerRight_assoc, h]
  simp

theorem symInsert_comp_symPowMap : symInsert φ n ≫ symPowMap q (n + 1) = 0 := by
  rw [symInsert_eq, Category.assoc, Category.assoc, π_charPowMap, ← Category.assoc (insertPow φ n),
    insertPow_comp_tensorPowMap h, zero_comp, comp_zero]

end Powers

section SymExact

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D]

/-- The cofibre of the multiplication with a map from the unit on symmetric powers is the next
symmetric power of the cofibre of this map. -/
def IsSymExact {C C' : D} (φ : 𝟙_ D ⟶ C) (q : C ⟶ C') : Prop :=
  ∀ n, ∃ δ, Triangle.mk (symInsert φ n) (symPowMap q (n + 1)) δ ∈ distTriang D

variable [MonoidalPreadditive D] {C C' Y : D} {φ : 𝟙_ D ⟶ C} {q : C ⟶ C'}

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
theorem HasSection.exists_symInsert_comp_eq (hY : HasSection φ Y) (n : ℕ) (f : symPow C n ⟶ Y) :
    ∃ g, symInsert φ n ≫ g = f := by
  obtain ⟨s, hs⟩ := hY.exists_section
  have hf : charPow.π 1 C n ≫ f ∈ (letterRep C Y 1 n).invariants :=
    mem_invariants_letterRep_iff.2 fun σ => by
      rw [← Category.assoc, permPow_comp_π, Preadditive.zsmul_comp]
  obtain ⟨y, hy, h⟩ := exists_contract_eq (V := fun n => tensorPow C n ⟶ Y)
    (insertLetter_letterRep 1 s) (removeLetter_letterRep 1 φ)
    (fun _ => removeLetter_insertLetter hs) (removeLetter_swap_insertLetter 1) (by simp) hf
  have hy' : average 1 C (n + 1) ≫ y = y :=
    map_average_comp 1 (𝟭 D) (mem_invariants_letterRep_iff.1 hy)
  refine ⟨charPow.ι 1 C (n + 1) ≫ y, ?_⟩
  have h' : insertPow φ n ≫ y = charPow.π 1 C n ≫ f := h
  rw [symInsert_eq, Category.assoc, Category.assoc, ← Category.assoc (charPow.π _ _ _),
    charPow.π_ι, hy', h', ← Category.assoc, charPow.ι_π, Category.id_comp]

variable [MonoidalClosed D] [∀ M : D, (tensorRight M).CommShift ℤ]
  [∀ M : D, (tensorRight M).IsTriangulated] {δ : C' ⟶ (𝟙_ D)⟦(1 : ℤ)⟧}
  (hT : Triangle.mk φ q δ ∈ distTriang D)
include hT

theorem HasSection.exists_symPowMap_comp_eq (hY : HasSection φ Y) {n : ℕ}
    {g : symPow C (n + 1) ⟶ Y} (hg : symInsert φ n ≫ g = 0) :
    ∃ h, symPowMap q (n + 1) ≫ h = g := by
  have hf : charPow.π 1 C (n + 1) ≫ g ∈ (letterRep C Y 1 (n + 1)).invariants :=
    mem_invariants_letterRep_iff.2 fun σ => by
      rw [← Category.assoc, permPow_comp_π, Preadditive.zsmul_comp]
  have h1 : average 1 C n ≫ insertPow φ n ≫ charPow.π 1 C (n + 1) ≫ g =
      insertPow φ n ≫ charPow.π 1 C (n + 1) ≫ g :=
    map_average_comp 1 (𝟭 D) (mem_invariants_letterRep_iff.1
      (contract_mem_invariants (ρ := letterRep C Y 1) (removeLetter_letterRep 1 φ) hf))
  have h2 : insertPow φ n ≫ charPow.π 1 C (n + 1) ≫ g = 0 := by
    rw [symInsert_eq, Category.assoc, Category.assoc] at hg
    rw [← h1, ← charPow.π_ι, Category.assoc, hg, comp_zero]
  obtain ⟨h, hh⟩ := hY.exists_tensorPowMap_comp_eq hT (f := charPow.π 1 C (n + 1) ≫ g)
    fun σ => by
      rw [mem_invariants_letterRep_iff.1 hf σ, Preadditive.comp_zsmul, h2, smul_zero]
  refine ⟨charPow.ι 1 C' (n + 1) ≫ h, ?_⟩
  have hf' : average 1 C (n + 1) ≫ charPow.π 1 C (n + 1) ≫ g = charPow.π 1 C (n + 1) ≫ g :=
    map_average_comp 1 (𝟭 D) (mem_invariants_letterRep_iff.1 hf)
  rw [symPowMap, charPowMap, Category.assoc, Category.assoc, ← Category.assoc (charPow.π _ _ _),
    charPow.π_ι, ← Category.assoc (tensorPowMap q _), ← average_naturality, Category.assoc, hh, hf',
    ← Category.assoc, charPow.ι_π, Category.id_comp]

theorem HasSection.eq_zero_of_symPowMap_comp (hY : HasSection φ Y) {n : ℕ}
    {h : symPow C' n ⟶ Y} (hh : symPowMap q n ≫ h = 0) : h = 0 := by
  rw [← Category.id_comp h, ← charPow.ι_π, Category.assoc,
    hY.eq_zero_of_tensorPowMap_comp hT (f := charPow.π 1 C' n ≫ h) (by
      rw [← Category.assoc, ← π_charPowMap, Category.assoc, hh, comp_zero]), comp_zero]

/-- **The triangles of symmetric powers.** If objects are detected by the maps to the objects on
which the coordinate has a section, the cofibre of the multiplication with a map from the unit on
symmetric powers is a symmetric power of the cofibre. -/
theorem isSymExact_of_detect
    (hD : ∀ K : D, (∀ Y, HasSection φ Y → ∀ f : K ⟶ Y, f = 0) → IsZero K) : IsSymExact φ q :=
  fun n => exists_distinguished_of_detect
    (symInsert_comp_symPowMap (comp_distTriang_mor_zero₁₂ _ hT) n) (fun _ hY => hY.shift (-1))
    (fun _ hY => hY.exists_symInsert_comp_eq n) (fun _ hY _ => hY.exists_symPowMap_comp_eq hT)
    (fun _ hY _ => hY.eq_zero_of_symPowMap_comp hT) hD

end SymExact

end SatakeTheory.CoarseFunctor

end
