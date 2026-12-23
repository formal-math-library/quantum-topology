/-
Two splittings of one monad are equivalent when idempotent 2-morphisms split.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Uniqueness of splittings of monads

Let `l : a ⟶ c`, `r : c ⟶ a` and `l' : a ⟶ c'`, `r' : c' ⟶ a` come with counits that have
sections and let an isomorphism `l' ≫ r' ≅ l ≫ r` respect the multiplications that the counits
give.  Then `r ≫ l'` carries an idempotent, the tensor product over the monad, and its image is an
equivalence `c ⟶ c'`.  Only the splitting of idempotent 2-morphisms is needed, no linearity.

## Main results

* `FarTopology.Fusion.splittingIdempotent`: the idempotent.
* `FarTopology.Fusion.SplitsThrough.nonempty_equivalence_of_idempotentComplete`: uniqueness.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

open HigherFusion

variable {B : Type u} [Bicategory.{w, v} B] {a c c' : B} {l : a ⟶ c} {r : c ⟶ a} {l' : a ⟶ c'}
  {r' : c' ⟶ a}

/-- The multiplication that a counit gives. -/
def counitMul (ε : r ≫ l ⟶ 𝟙 c) : (l ≫ r) ≫ l ≫ r ⟶ l ≫ r :=
  𝟙 _ ⊗≫ l ◁ ε ▷ r ⊗≫ 𝟙 _

/-- The idempotent on `r ≫ l'` of an identification of two monads. -/
def splittingIdempotent (s : 𝟙 c ⟶ r ≫ l) (ε' : r' ≫ l' ⟶ 𝟙 c') (φ : l' ≫ r' ≅ l ≫ r) :
    r ≫ l' ⟶ r ≫ l' :=
  𝟙 _ ⊗≫ s ▷ (r ≫ l') ⊗≫ r ◁ φ.inv ▷ l' ⊗≫ (r ≫ l') ◁ ε' ⊗≫ 𝟙 _

/-- Identifications of the monads respect the multiplications in both directions. -/
theorem counitMul_symm {ε : r ≫ l ⟶ 𝟙 c} {ε' : r' ≫ l' ⟶ 𝟙 c'} (φ : l' ≫ r' ≅ l ≫ r)
    (h : counitMul ε' ≫ φ.hom = φ.hom ▷ (l' ≫ r') ≫ (l ≫ r) ◁ φ.hom ≫ counitMul ε) :
    counitMul ε ≫ φ.inv = φ.inv ▷ (l ≫ r) ≫ (l' ≫ r') ◁ φ.inv ≫ counitMul ε' := by
  rw [← cancel_mono φ.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h]
  rw [whisker_exchange_assoc φ.hom φ.inv, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

variable {ε : r ≫ l ⟶ 𝟙 c} {s : 𝟙 c ⟶ r ≫ l} {ε' : r' ≫ l' ⟶ 𝟙 c'} {s' : 𝟙 c' ⟶ r' ≫ l'}
  (hs : s ≫ ε = 𝟙 (𝟙 c)) (hs' : s' ≫ ε' = 𝟙 (𝟙 c')) (φ : l' ≫ r' ≅ l ≫ r)
  (h : counitMul ε' ≫ φ.hom = φ.hom ▷ (l' ≫ r') ≫ (l ≫ r) ◁ φ.hom ≫ counitMul ε)

include hs h in
/-- The idempotent is idempotent. -/
theorem splittingIdempotent_idem :
    splittingIdempotent s ε' φ ≫ splittingIdempotent s ε' φ = splittingIdempotent s ε' φ := by
  have h' := counitMul_symm φ h
  calc _ = 𝟙 _ ⊗≫ s ▷ (r ≫ l') ⊗≫
        (𝟙 c ◁ (r ◁ φ.inv ▷ l' ⊗≫ (r ≫ l') ◁ ε' ⊗≫ 𝟙 (r ≫ l')) ≫ s ▷ (r ≫ l')) ⊗≫
          r ◁ φ.inv ▷ l' ⊗≫ (r ≫ l') ◁ ε' ⊗≫ 𝟙 _ := by
        simp only [splittingIdempotent]; bicategory
    _ = 𝟙 _ ⊗≫ s ▷ (r ≫ l') ⊗≫ s ▷ (r ≫ (l ≫ r) ≫ l') ⊗≫ (r ≫ l ≫ r) ◁ φ.inv ▷ l' ⊗≫
        ((r ≫ (l ≫ r) ≫ l') ◁ ε' ≫ (r ◁ φ.inv ▷ l') ▷ 𝟙 c') ⊗≫ (r ≫ l') ◁ ε' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ s ▷ (r ≫ l') ⊗≫ s ▷ (r ≫ (l ≫ r) ≫ l') ⊗≫
        r ◁ ((l ≫ r) ◁ φ.inv ≫ φ.inv ▷ (l' ≫ r')) ▷ l' ⊗≫
          (r ≫ l') ◁ ((r' ≫ l') ◁ ε' ≫ ε' ▷ 𝟙 c') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ s ▷ (r ≫ l') ⊗≫ s ▷ (r ≫ (l ≫ r) ≫ l') ⊗≫
        r ◁ (φ.inv ▷ (l ≫ r) ≫ (l' ≫ r') ◁ φ.inv ≫ counitMul ε') ▷ l' ⊗≫
          (r ≫ l') ◁ ε' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; simp only [counitMul]; bicategory
    _ = 𝟙 _ ⊗≫ s ▷ (r ≫ l') ⊗≫ s ▷ (r ≫ (l ≫ r) ≫ l') ⊗≫
        r ◁ (counitMul ε ≫ φ.inv) ▷ l' ⊗≫ (r ≫ l') ◁ ε' ⊗≫ 𝟙 _ := by rw [h']
    _ = 𝟙 _ ⊗≫ s ▷ (r ≫ l') ⊗≫ (s ▷ (r ≫ l) ≫ (r ≫ l) ◁ ε) ▷ (r ≫ l') ⊗≫
        r ◁ φ.inv ▷ l' ⊗≫ (r ≫ l') ◁ ε' ⊗≫ 𝟙 _ := by simp only [counitMul]; bicategory
    _ = 𝟙 _ ⊗≫ (s ≫ ε) ▷ (r ≫ l') ⊗≫ s ▷ (r ≫ l') ⊗≫
        r ◁ φ.inv ▷ l' ⊗≫ (r ≫ l') ◁ ε' ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hs]; simp only [splittingIdempotent]; bicategory

/-- A counit followed by a section, read in the other order. -/
theorem counit_section (s : 𝟙 c ⟶ r ≫ l) (ε : r ≫ l ⟶ 𝟙 c) :
    ε ≫ s = 𝟙 _ ⊗≫ s ▷ (r ≫ l) ⊗≫ (r ≫ l) ◁ ε ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (𝟙 c ◁ ε ≫ s ▷ 𝟙 c) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The idempotent on `r ≫ l ≫ r ≫ l` of two counits next to each other. -/
def counitIdempotent (s : 𝟙 c ⟶ r ≫ l) (ε : r ≫ l ⟶ 𝟙 c) :
    r ≫ (l ≫ r) ≫ l ⟶ r ≫ (l ≫ r) ≫ l :=
  𝟙 _ ⊗≫ ε ▷ (r ≫ l) ⊗≫ s ▷ (r ≫ l) ⊗≫ 𝟙 _

/-- The transported section of the other monad. -/
def otherSection (s' : 𝟙 c' ⟶ r' ≫ l') (φ : l' ≫ r' ≅ l ≫ r) : l ≫ r ⟶ (l ≫ r) ≫ l ≫ r :=
  φ.inv ⊗≫ l' ◁ s' ▷ r' ⊗≫ φ.hom ▷ (l' ≫ r') ≫ (l ≫ r) ◁ φ.hom

include hs' h in
/-- The transported section is a section of the multiplication. -/
theorem otherSection_mul : otherSection s' φ ≫ counitMul ε = 𝟙 _ := by
  calc _ = φ.inv ⊗≫ l' ◁ s' ▷ r' ⊗≫
        (φ.hom ▷ (l' ≫ r') ≫ (l ≫ r) ◁ φ.hom ≫ counitMul ε) := by
        simp only [otherSection]; bicategory
    _ = φ.inv ⊗≫ l' ◁ s' ▷ r' ⊗≫ (counitMul ε' ≫ φ.hom) := by rw [h]
    _ = φ.inv ⊗≫ l' ◁ (s' ≫ ε') ▷ r' ⊗≫ φ.hom := by simp only [counitMul]; bicategory
    _ = φ.inv ≫ φ.hom := by rw [hs']; bicategory
    _ = _ := φ.inv_hom_id

include h in
/-- The transported section is linear on the right. -/
theorem mul_otherSection :
    counitMul ε ≫ otherSection s' φ =
      otherSection s' φ ▷ (l ≫ r) ⊗≫ (l ≫ r) ◁ counitMul ε := by
  have h' := counitMul_symm φ h
  calc _ = (counitMul ε ≫ φ.inv) ⊗≫ l' ◁ s' ▷ r' ⊗≫
        (φ.hom ▷ (l' ≫ r') ≫ (l ≫ r) ◁ φ.hom) := by simp only [otherSection]; bicategory
    _ = φ.inv ▷ (l ≫ r) ≫ (l' ≫ r') ◁ φ.inv ⊗≫ l' ◁ (ε' ≫ s') ▷ r' ⊗≫
          (φ.hom ▷ (l' ≫ r') ≫ (l ≫ r) ◁ φ.hom) := by
      rw [h']; simp only [counitMul]; bicategory
    _ = φ.inv ▷ (l ≫ r) ≫ (l' ≫ r') ◁ φ.inv ⊗≫ l' ◁ s' ▷ r' ▷ (l' ≫ r') ⊗≫
        ((l' ≫ r') ◁ counitMul ε' ≫ φ.hom ▷ (l' ≫ r')) ≫ (l ≫ r) ◁ φ.hom := by
      rw [counit_section s' ε']; simp only [counitMul]; bicategory
    _ = φ.inv ▷ (l ≫ r) ≫ ((l' ≫ r') ◁ φ.inv ≫ (𝟙 _ ⊗≫ l' ◁ s' ▷ r' ⊗≫
          φ.hom ▷ (l' ≫ r')) ▷ (l' ≫ r')) ⊗≫ (l ≫ r) ◁ (counitMul ε' ≫ φ.hom) := by
      rw [whisker_exchange]; bicategory
    _ = φ.inv ▷ (l ≫ r) ≫ (𝟙 _ ⊗≫ l' ◁ s' ▷ r' ⊗≫ φ.hom ▷ (l' ≫ r')) ▷ (l ≫ r) ⊗≫
        (l ≫ r) ◁ ((l' ≫ r') ◁ φ.inv ≫ φ.hom ▷ (l' ≫ r')) ⊗≫
          (l ≫ r) ◁ (l ≫ r) ◁ φ.hom ⊗≫ (l ≫ r) ◁ counitMul ε := by
      rw [h, whisker_exchange]; bicategory
    _ = φ.inv ▷ (l ≫ r) ≫ (𝟙 _ ⊗≫ l' ◁ s' ▷ r' ⊗≫ φ.hom ▷ (l' ≫ r')) ▷ (l ≫ r) ⊗≫
        (l ≫ r) ◁ φ.hom ▷ (l ≫ r) ⊗≫ (l ≫ r) ◁ (l ≫ r) ◁ (φ.inv ≫ φ.hom) ⊗≫
          (l ≫ r) ◁ counitMul ε := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [φ.inv_hom_id]; simp only [otherSection]; bicategory

/-- The idempotent of the second counit, in the coordinates of the first monad. -/
def otherIdempotent (s' : 𝟙 c' ⟶ r' ≫ l') (ε : r ≫ l ⟶ 𝟙 c) (φ : l' ≫ r' ≅ l ≫ r) :
    r ≫ (l ≫ r) ≫ l ⟶ r ≫ (l ≫ r) ≫ l :=
  r ◁ otherSection s' φ ▷ l ⊗≫ (r ≫ (l ≫ r) ≫ l) ◁ ε ⊗≫ 𝟙 _

include hs in
/-- The idempotent of two counits is idempotent. -/
theorem counitIdempotent_idem :
    counitIdempotent s ε ≫ counitIdempotent s ε = counitIdempotent s ε := by
  calc _ = 𝟙 _ ⊗≫ ε ▷ (r ≫ l) ⊗≫ (s ≫ ε) ▷ (r ≫ l) ⊗≫ s ▷ (r ≫ l) ⊗≫ 𝟙 _ := by
        simp only [counitIdempotent]; bicategory
    _ = _ := by rw [hs]; simp only [counitIdempotent]; bicategory

include h in
/-- In coordinates, the two idempotents next to each other. -/
theorem idempotents_coordinates :
    (splittingIdempotent s ε' φ ▷ (r' ≫ l) ≫ (r ≫ l') ◁ splittingIdempotent s' ε φ.symm) ⊗≫
        r ◁ φ.hom ▷ l =
      𝟙 _ ⊗≫ r ◁ φ.hom ▷ l ≫ counitIdempotent s ε ≫ otherIdempotent s' ε φ := by
  have h' := counitMul_symm φ h
  have h₁ : φ.inv ▷ (l' ≫ r') ≫ counitMul ε' ≫ φ.hom = (l ≫ r) ◁ φ.hom ≫ counitMul ε := by
    rw [h, ← comp_whiskerRight_assoc, φ.inv_hom_id, id_whiskerRight, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ splittingIdempotent s ε' φ ▷ (r' ≫ l) ⊗≫ r ◁ l' ◁ s' ▷ (r' ≫ l) ⊗≫
        r ◁ ((l' ≫ r') ◁ φ.hom) ▷ l ⊗≫
          ((r ≫ (l' ≫ r') ≫ l) ◁ ε ≫ (r ◁ φ.hom ▷ l) ▷ 𝟙 c) ⊗≫ 𝟙 _ := by
        simp only [splittingIdempotent, Iso.symm_inv]; bicategory
    _ = 𝟙 _ ⊗≫ splittingIdempotent s ε' φ ▷ (r' ≫ l) ⊗≫ r ◁ l' ◁ s' ▷ (r' ≫ l) ⊗≫
        r ◁ ((l' ≫ r') ◁ φ.hom ≫ φ.hom ▷ (l ≫ r)) ▷ l ⊗≫
          (r ≫ (l ≫ r) ≫ l) ◁ ε ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ splittingIdempotent s ε' φ ▷ (r' ≫ l) ⊗≫ r ◁ (φ.hom ≫ φ.inv) ▷ l ⊗≫
        r ◁ l' ◁ s' ▷ (r' ≫ l) ⊗≫ r ◁ (φ.hom ▷ (l' ≫ r') ≫ (l ≫ r) ◁ φ.hom) ▷ l ⊗≫
          (r ≫ (l ≫ r) ≫ l) ◁ ε ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, φ.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ s ▷ (r ≫ l' ≫ r' ≫ l) ⊗≫
        r ◁ (φ.inv ▷ (l' ≫ r') ≫ counitMul ε' ≫ φ.hom) ▷ l ⊗≫ otherIdempotent s' ε φ := by
      simp only [splittingIdempotent, otherIdempotent, otherSection, counitMul]; bicategory
    _ = 𝟙 _ ⊗≫ s ▷ (r ≫ l' ≫ r' ≫ l) ⊗≫ r ◁ ((l ≫ r) ◁ φ.hom ≫ counitMul ε) ▷ l ⊗≫
        otherIdempotent s' ε φ := by rw [h₁]
    _ = 𝟙 _ ⊗≫ (s ▷ (r ≫ (l' ≫ r') ≫ l) ≫ (r ≫ l) ◁ (r ◁ φ.hom ▷ l)) ⊗≫
        r ◁ counitMul ε ▷ l ⊗≫ otherIdempotent s' ε φ := by bicategory
    _ = 𝟙 _ ⊗≫ r ◁ φ.hom ▷ l ⊗≫ (s ▷ (r ≫ l) ≫ (r ≫ l) ◁ ε) ▷ (r ≫ l) ⊗≫
        otherIdempotent s' ε φ := by
      rw [← whisker_exchange]; simp only [counitMul]; bicategory
    _ = 𝟙 _ ⊗≫ r ◁ φ.hom ▷ l ⊗≫ (𝟙 c ◁ ε ≫ s ▷ 𝟙 c) ▷ (r ≫ l) ⊗≫
        otherIdempotent s' ε φ := by rw [whisker_exchange]
    _ = _ := by simp only [counitIdempotent]; bicategory

include hs hs' h in
/-- The counit is split by the two sections followed by the second idempotent. -/
theorem section_otherIdempotent_counit :
    (s ⊗≫ s ▷ (r ≫ l) ⊗≫ otherIdempotent s' ε φ) ≫ (𝟙 _ ⊗≫ (r ≫ l) ◁ ε ⊗≫ ε) = 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ s ⊗≫ s ▷ (r ≫ l) ⊗≫ r ◁ otherSection s' φ ▷ l ⊗≫
        (r ≫ l) ◁ ((r ≫ l) ◁ ε ≫ ε ▷ 𝟙 c) ⊗≫ ε := by
        simp only [otherIdempotent]; bicategory
    _ = 𝟙 _ ⊗≫ s ⊗≫ s ▷ (r ≫ l) ⊗≫ r ◁ (otherSection s' φ ≫ counitMul ε) ▷ l ⊗≫
        (r ≫ l) ◁ ε ⊗≫ ε := by
      rw [whisker_exchange]; simp only [counitMul]; bicategory
    _ = 𝟙 _ ⊗≫ s ⊗≫ (s ▷ (r ≫ l) ≫ (r ≫ l) ◁ ε) ⊗≫ ε := by
      rw [otherSection_mul hs' φ h]; bicategory
    _ = 𝟙 _ ⊗≫ (s ≫ ε) ⊗≫ (s ≫ ε) := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hs]; bicategory

include hs h in
/-- The two counits followed by the section are the product of the idempotents. -/
theorem counit_section_otherIdempotent :
    (𝟙 _ ⊗≫ (r ≫ l) ◁ ε ⊗≫ ε) ≫ s ⊗≫ s ▷ (r ≫ l) ⊗≫ otherIdempotent s' ε φ =
      counitIdempotent s ε ≫ otherIdempotent s' ε φ := by
  calc _ = 𝟙 _ ⊗≫ ((r ≫ l) ◁ ε ≫ ε ▷ 𝟙 c) ⊗≫ s ⊗≫ s ▷ (r ≫ l) ⊗≫
        otherIdempotent s' ε φ := by bicategory
    _ = 𝟙 _ ⊗≫ ε ▷ (r ≫ l) ⊗≫ (ε ≫ s) ⊗≫ s ▷ (r ≫ l) ⊗≫
        otherIdempotent s' ε φ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ε ▷ (r ≫ l) ⊗≫ s ▷ (r ≫ l) ⊗≫
        (𝟙 c ◁ ((r ≫ l) ◁ ε ⊗≫ 𝟙 (r ≫ l)) ≫ s ▷ (r ≫ l)) ⊗≫
          otherIdempotent s' ε φ := by
      rw [counit_section s ε]; bicategory
    _ = 𝟙 _ ⊗≫ ε ▷ (r ≫ l) ⊗≫ s ▷ (r ≫ l) ⊗≫ s ▷ ((r ≫ l) ≫ r ≫ l) ⊗≫
        ((r ≫ (l ≫ r) ≫ l) ◁ ε ≫ (r ◁ otherSection s' φ ▷ l) ▷ 𝟙 c) ⊗≫
          (r ≫ (l ≫ r) ≫ l) ◁ ε ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; simp only [otherIdempotent]; bicategory
    _ = 𝟙 _ ⊗≫ ε ▷ (r ≫ l) ⊗≫ s ▷ (r ≫ l) ⊗≫ s ▷ ((r ≫ l) ≫ r ≫ l) ⊗≫
        r ◁ (otherSection s' φ ▷ (l ≫ r)) ▷ l ⊗≫
          (r ≫ (l ≫ r) ≫ l) ◁ ((r ≫ l) ◁ ε ≫ ε ▷ 𝟙 c) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ε ▷ (r ≫ l) ⊗≫ s ▷ (r ≫ l) ⊗≫ s ▷ ((r ≫ l) ≫ r ≫ l) ⊗≫
        r ◁ (otherSection s' φ ▷ (l ≫ r) ⊗≫ (l ≫ r) ◁ counitMul ε) ▷ l ⊗≫
          (r ≫ (l ≫ r) ≫ l) ◁ ε ⊗≫ 𝟙 _ := by
      rw [whisker_exchange ε ε]; simp only [counitMul]; bicategory
    _ = 𝟙 _ ⊗≫ ε ▷ (r ≫ l) ⊗≫ s ▷ (r ≫ l) ⊗≫ (s ▷ (r ≫ l) ≫ (r ≫ l) ◁ ε) ▷ (r ≫ l) ⊗≫
        otherIdempotent s' ε φ := by
      rw [← mul_otherSection φ h]; simp only [counitMul, otherIdempotent]; bicategory
    _ = counitIdempotent s ε ≫ counitIdempotent s ε ≫ otherIdempotent s' ε φ := by
      rw [← whisker_exchange]; simp only [counitIdempotent]; bicategory
    _ = _ := by rw [← Category.assoc, counitIdempotent_idem hs]

include hs hs' h in
/-- The images of the two idempotents compose to the identity. -/
theorem nonempty_iso_id_of_images {g : c ⟶ c'} {i : g ⟶ r ≫ l'} {p : r ≫ l' ⟶ g} (hg : i ≫ p = 𝟙 g)
    (hp : p ≫ i = splittingIdempotent s ε' φ) {g' : c' ⟶ c} {i' : g' ⟶ r' ≫ l}
    {p' : r' ≫ l ⟶ g'} (hg' : i' ≫ p' = 𝟙 g')
    (hp' : p' ≫ i' = splittingIdempotent s' ε φ.symm) : Nonempty (g ≫ g' ≅ 𝟙 c) := by
  let J : (r ≫ l') ≫ r' ≫ l ≅ r ≫ (l ≫ r) ≫ l :=
    α_ r l' (r' ≫ l) ≪≫ whiskerLeftIso r ((α_ l' r' l).symm ≪≫ whiskerRightIso φ l)
  obtain ⟨I, hI⟩ : ∃ I : g ≫ g' ⟶ (r ≫ l') ≫ r' ≫ l, I = i ▷ g' ≫ (r ≫ l') ◁ i' := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (r ≫ l') ≫ r' ≫ l ⟶ g ≫ g', P = p ▷ (r' ≫ l) ≫ g ◁ p' := ⟨_, rfl⟩
  let e : (r ≫ l') ≫ r' ≫ l ⟶ (r ≫ l') ≫ r' ≫ l :=
    splittingIdempotent s ε' φ ▷ (r' ≫ l) ≫ (r ≫ l') ◁ splittingIdempotent s' ε φ.symm
  have hIP : I ≫ P = 𝟙 (g ≫ g') := by
    simp only [hI, hP, Category.assoc]
    rw [whisker_exchange_assoc p i', ← Bicategory.whiskerLeft_comp, hg', Bicategory.whiskerLeft_id,
      Category.comp_id, ← comp_whiskerRight, hg, id_whiskerRight]
  have hPI : P ≫ I = e := by
    simp only [hI, hP, e, ← hp, ← hp', Category.assoc, comp_whiskerRight,
      Bicategory.whiskerLeft_comp]
    rw [whisker_exchange_assoc i p']
  have hJ : e ≫ J.hom = J.hom ≫ counitIdempotent s ε ≫ otherIdempotent s' ε φ := by
    have h₀ := idempotents_coordinates (s := s) (s' := s') φ h
    simpa [e, J, bicategoricalComp, BicategoricalCoherence.iso] using h₀
  refine ⟨⟨I ≫ J.hom ≫ (𝟙 _ ⊗≫ (r ≫ l) ◁ ε ⊗≫ ε),
    (s ⊗≫ s ▷ (r ≫ l) ⊗≫ otherIdempotent s' ε φ) ≫ J.inv ≫ P, ?_, ?_⟩⟩
  · simp only [Category.assoc]
    rw [reassoc_of% counit_section_otherIdempotent hs φ h, ← reassoc_of% hJ, J.hom_inv_id_assoc,
      ← hPI]
    rw [Category.assoc, reassoc_of% hIP, hIP]
  · simp only [Category.assoc]
    rw [reassoc_of% hPI, reassoc_of% hJ, J.inv_hom_id_assoc]
    simp only [← Category.assoc]
    have e₁ : (s ⊗≫ s ▷ (r ≫ l) ⊗≫ otherIdempotent s' ε φ) ≫
        counitIdempotent s ε ≫ otherIdempotent s' ε φ =
      s ⊗≫ s ▷ (r ≫ l) ⊗≫ otherIdempotent s' ε φ := by
      rw [← counit_section_otherIdempotent hs φ h, ← Category.assoc,
        section_otherIdempotent_counit hs hs' φ h, Category.id_comp]
    simp only [Category.assoc] at e₁ ⊢
    rw [reassoc_of% e₁, section_otherIdempotent_counit hs hs' φ h]

/-- Two objects through which one monad splits are equivalent, when idempotent 2-morphisms
between them split. -/
theorem SplitsThrough.nonempty_equivalence_of_idempotentComplete {t : a ⟶ a} {m : t ≫ t ⟶ t}
    [IsIdempotentComplete (c ⟶ c')] [IsIdempotentComplete (c' ⟶ c)]
    (h : SplitsThrough t m c) (h' : SplitsThrough t m c') :
    Nonempty (Bicategory.Equivalence c c') := by
  obtain ⟨l, r, adj, ⟨s, hs⟩, ψ, hψ⟩ := h
  obtain ⟨l', r', adj', ⟨s', hs'⟩, ψ', hψ'⟩ := h'
  let φ := ψ' ≪≫ ψ.symm
  have e₁ : counitMul adj.counit = adjunctionMul adj := by
    simp only [counitMul, adjunctionMul]; bicategory
  have e₂ : counitMul adj'.counit = adjunctionMul adj' := by
    simp only [counitMul, adjunctionMul]; bicategory
  have hφ : counitMul adj'.counit ≫ φ.hom =
      φ.hom ▷ (l' ≫ r') ≫ (l ≫ r) ◁ φ.hom ≫ counitMul adj.counit := by
    rw [e₁, e₂, Iso.trans_hom, reassoc_of% hψ', ← cancel_mono ψ.hom]
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, hψ,
      comp_whiskerRight, Bicategory.whiskerLeft_comp]
    rw [← whisker_exchange_assoc ψ.inv ψ'.hom, whisker_exchange_assoc ψ.hom ψ.inv,
      ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      Category.id_comp, ← comp_whiskerRight_assoc ψ.inv, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  have hφ' := counitMul_symm φ hφ
  obtain ⟨g, i, p, hg, hp⟩ := IsIdempotentComplete.idempotents_split (r ≫ l')
    (splittingIdempotent s adj'.counit φ) (splittingIdempotent_idem hs φ hφ)
  obtain ⟨g', i', p', hg', hp'⟩ := IsIdempotentComplete.idempotents_split (r' ≫ l)
    (splittingIdempotent s' adj.counit φ.symm) (splittingIdempotent_idem hs' φ.symm hφ')
  obtain ⟨η⟩ := nonempty_iso_id_of_images hs hs' φ hφ hg hp hg' hp'
  obtain ⟨ζ⟩ := nonempty_iso_id_of_images hs' hs φ.symm hφ' hg' hp' hg
    (show p ≫ i = splittingIdempotent s adj'.counit φ.symm.symm from hp)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ζ⟩

end FarTopology.Fusion
