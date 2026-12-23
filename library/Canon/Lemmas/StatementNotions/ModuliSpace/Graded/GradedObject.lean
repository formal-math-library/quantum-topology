/-
The graded object of a filtration in an abelian category.
-/
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The graded object of a filtration

A finite filtration of an object of an abelian category has a graded object, the sum of its
quotients.  A property of objects that passes from the middle of an exact sequence to the sum of its
ends passes from an object to the graded objects of its filtrations.

## Main definition

* `StatementNotions.IsGradedObject`

## Main result

* `StatementNotions.IsGradedObject.of_forall`
-/

universe v u

open CategoryTheory Limits

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C} {M G : C}

/-- `G` is the **graded object** of a finite filtration of `M` whose quotients have the property
`P`: it is the sum of these quotients. -/
inductive IsGradedObject (P : ObjectProperty C) : C → C → Prop
  | zero {M G : C} (hM : IsZero M) (hG : IsZero G) : IsGradedObject P M G
  | extension {S : ShortComplex C} (hS : S.ShortExact) (h₃ : P S.X₃) {G : C}
      (h₁ : IsGradedObject P S.X₁ G) : IsGradedObject P S.X₂ (G ⊞ S.X₃)

/-- A summand that is added to an exact sequence. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.biprod {S : ShortComplex C}
    (hS : S.ShortExact) (N : C) :
    (ShortComplex.mk (biprod.map S.f (𝟙 N)) (biprod.fst ≫ S.g) (by simp)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hm : Mono (biprod.map S.f (𝟙 N)) := ⟨fun a b h ↦ by
    have h₁ := h =≫ biprod.fst
    have h₂ := h =≫ biprod.snd
    simp only [Category.assoc, biprod.map_fst, biprod.map_snd, Category.comp_id] at h₁ h₂
    exact biprod.hom_ext _ _ ((cancel_mono S.f).1 (by simpa using h₁)) h₂⟩
  refine { mono_f := hm, epi_g := epi_comp _ _, exact := ShortComplex.exact_of_f_is_kernel _ ?_ }
  refine KernelFork.IsLimit.ofι' _ _ fun t ht ↦
    ⟨biprod.lift (hS.exact.lift (t ≫ biprod.fst) (by simpa using ht)) (t ≫ biprod.snd), ?_⟩
  ext <;> simp

/-- Properties of split extensions hold for graded objects. -/
theorem IsGradedObject.of_splitting (h : IsGradedObject P M G) {Q : ObjectProperty C}
    (h0 : ∀ N, IsZero N → Q N)
    (hQ : ∀ S : ShortComplex C, S.Splitting → P S.X₃ → Q S.X₁ → Q S.X₂) : Q G := by
  induction h with
  | zero _ hG => exact h0 _ hG
  | extension _ h₃ _ ih => exact hQ _ (.ofHasBinaryBiproduct _ _) h₃ ih

/-- A property that passes from the middle of an exact sequence to the sum of its ends passes from
an object to the **graded objects of its filtrations**. -/
theorem IsGradedObject.of_forall (h : IsGradedObject P M G) {Q : ObjectProperty C}
    [Q.IsClosedUnderIsomorphisms]
    (hQ : ∀ S : ShortComplex C, S.ShortExact → P S.X₃ → Q S.X₂ → Q (S.X₁ ⊞ S.X₃)) (hM : Q M) :
    Q G := by
  suffices key : ∀ N, Q (M ⊞ N) → Q (G ⊞ N) from
    have h0 := isZero_zero C
    Q.prop_of_iso (isoBiprodZero h0).symm (key _ (Q.prop_of_iso (isoBiprodZero h0) hM))
  clear hM
  induction h with
  | zero hM hG => exact fun N ↦ Q.prop_of_iso ((isoZeroBiprod hM).symm ≪≫ isoZeroBiprod hG)
  | @extension S hS h₃ G _ ih =>
    refine fun N hN ↦ Q.prop_of_iso ?_ (ih (N ⊞ S.X₃) (Q.prop_of_iso (biprod.associator _ _ _)
      (hQ _ (hS.biprod N) h₃ hN)))
    exact biprod.mapIso (.refl G) (biprod.braiding _ _) ≪≫ (biprod.associator _ _ _).symm

end StatementNotions
