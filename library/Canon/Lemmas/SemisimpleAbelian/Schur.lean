/-
Recognition of semisimple abelian categories: regular morphisms and split idempotents,
Schur classes of objects, and the simple objects of a category of their direct sums.
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Categories of direct sums of a Schur class are abelian

The file has three parts.

* Regular morphisms: a preadditive category in which every morphism is von Neumann regular
  and idempotents split has kernels and cokernels, its monomorphisms and epimorphisms
  split, and with finite products it is abelian (`exists_abelian_of_regular`).
* Schur classes: if every object is covered by finitely many objects of a class among
  which every non-zero morphism is an isomorphism, the hypotheses of the first part hold
  (`exists_regular_of_schur`, `isIdempotentComplete_of_schur`, `exists_abelian_of_schur`).
* Simple objects: they are the non-zero objects of the class, up to isomorphism
  (`simple_of_schur`, `exists_iso_of_simple`).

These are lemmas over Mathlib alone; no definitions are made.
-/

universe v u

/-!
## Regular morphisms and split idempotents give an abelian category

A morphism `f : X ⟶ Y` of a category is (von Neumann) regular when `f ≫ g ≫ f = f` for
some `g : Y ⟶ X`. This part works in a preadditive category `C` under the two hypotheses

* `hreg`: every morphism of `C` is regular;
* `IsIdempotentComplete C`: every idempotent endomorphism splits.

Under them every monomorphism and every epimorphism splits, every morphism has a kernel
and a cokernel, every monomorphism is a kernel and every epimorphism is a cokernel. If
`C` moreover has finite products, the given preadditive structure is that of an abelian
category, in which every object is projective and injective.

These are lemmas for recognising semisimple abelian categories; no definitions are made.
-/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

section Split

variable {X Y : C}

/-- A regular monomorphism is split: if `f` is mono and `f ≫ g ≫ f = f` then `g` is a
retraction of `f`. -/
theorem comp_eq_id_of_mono {f : X ⟶ Y} [Mono f] {g : Y ⟶ X} (h : f ≫ g ≫ f = f) :
    f ≫ g = 𝟙 X := by
  rw [← cancel_mono f, Category.assoc, h, Category.id_comp]

/-- If `f` is epi and `f ≫ g ≫ f = f` then `g` is a section of `f`. -/
theorem comp_eq_id_of_epi {f : X ⟶ Y} [Epi f] {g : Y ⟶ X} (h : f ≫ g ≫ f = f) :
    g ≫ f = 𝟙 Y := by
  rw [← cancel_epi f, h, Category.comp_id]

/-- In a category whose morphisms are all regular, every monomorphism has a retraction. -/
theorem exists_retraction_of_mono
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (f : X ⟶ Y) [Mono f] : ∃ g : Y ⟶ X, f ≫ g = 𝟙 X := by
  obtain ⟨g, hg⟩ := hreg f
  exact ⟨g, comp_eq_id_of_mono hg⟩

/-- In a category whose morphisms are all regular, every epimorphism has a section. -/
theorem exists_section_of_epi
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (f : X ⟶ Y) [Epi f] : ∃ g : Y ⟶ X, g ≫ f = 𝟙 Y := by
  obtain ⟨g, hg⟩ := hreg f
  exact ⟨g, comp_eq_id_of_epi hg⟩

/-- In a category whose morphisms are all regular, a morphism that is both mono and epi
is an isomorphism. -/
theorem isIso_of_mono_of_epi
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (f : X ⟶ Y) [Mono f] [Epi f] : IsIso f := by
  obtain ⟨g, hg⟩ := hreg f
  exact ⟨g, comp_eq_id_of_mono hg, comp_eq_id_of_epi hg⟩

/-- If every morphism is regular, every object is projective. -/
theorem projective_of_regular
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) (P : C) :
    Projective P :=
  ⟨fun f e _ => by
    obtain ⟨s, hs⟩ := exists_section_of_epi hreg e
    exact ⟨f ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩⟩

/-- If every morphism is regular, the category has enough projectives: each object
presents itself. -/
theorem enoughProjectives_of_regular (C : Type u) [Category.{v} C]
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) :
    EnoughProjectives C :=
  ⟨fun X => ⟨{ p := X, projective := projective_of_regular hreg X, f := 𝟙 X }⟩⟩

end Split

section Preadditive

variable [Preadditive C] {X Y : C}

/-- A morphism with a retraction is the kernel of `𝟙 - r ≫ f`. -/
theorem nonempty_normalMono_of_retraction (f : X ⟶ Y) (r : Y ⟶ X) (h : f ≫ r = 𝟙 X) :
    Nonempty (NormalMono f) := by
  have w : f ≫ (𝟙 Y - r ≫ f) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, h, Category.id_comp, sub_self]
  refine ⟨⟨Y, 𝟙 Y - r ≫ f, w, KernelFork.IsLimit.ofι f w (fun g' _ => g' ≫ r) ?_ ?_⟩⟩
  · intro W' g' eq'
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at eq'
    rw [Category.assoc, ← eq']
  · intro W' g' _ m hm
    rw [← hm, Category.assoc, h, Category.comp_id]

/-- A morphism with a section is the cokernel of `𝟙 - f ≫ s`. -/
theorem nonempty_normalEpi_of_section (f : X ⟶ Y) (s : Y ⟶ X) (h : s ≫ f = 𝟙 Y) :
    Nonempty (NormalEpi f) := by
  have w : (𝟙 X - f ≫ s) ≫ f = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, h, Category.comp_id, sub_self]
  refine ⟨⟨X, 𝟙 X - f ≫ s, w, CokernelCofork.IsColimit.ofπ f w (fun g' _ => s ≫ g') ?_ ?_⟩⟩
  · intro Z' g' eq'
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, Category.assoc] at eq'
    exact eq'.symm
  · intro Z' g' _ m hm
    rw [← hm, ← Category.assoc, h, Category.id_comp]

/-- A regular morphism has a kernel as soon as the idempotent `𝟙 - f ≫ g` splits: the
inclusion of the image of that idempotent is a kernel of `f`. -/
theorem hasKernel_of_regular [IsIdempotentComplete C] (f : X ⟶ Y) (g : Y ⟶ X)
    (h : f ≫ g ≫ f = f) : HasKernel f := by
  have he : (𝟙 X - f ≫ g) ≫ (𝟙 X - f ≫ g) = 𝟙 X - f ≫ g := by
    apply Idempotents.idem_of_id_sub_idem
    rw [Category.assoc, ← Category.assoc g, ← Category.assoc, ← Category.assoc,
      Category.assoc f g f, h]
  obtain ⟨K, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X _ he
  have hie : i ≫ (𝟙 X - f ≫ g) = i := by
    rw [← hpi, ← Category.assoc, hip, Category.id_comp]
  have w : i ≫ f = 0 := by
    rw [← hie, Category.assoc, Preadditive.sub_comp, Category.id_comp, Category.assoc, h,
      sub_self, comp_zero]
  refine HasLimit.mk ⟨KernelFork.ofι i w,
    KernelFork.IsLimit.ofι i w (fun g' _ => g' ≫ p) ?_ ?_⟩
  · intro W' g' eq'
    rw [Category.assoc, hpi, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, eq',
      zero_comp, sub_zero]
  · intro W' g' _ m hm
    rw [← hm, Category.assoc, hip, Category.comp_id]

/-- A regular morphism has a cokernel as soon as the idempotent `𝟙 - g ≫ f` splits: the
projection onto the image of that idempotent is a cokernel of `f`. -/
theorem hasCokernel_of_regular [IsIdempotentComplete C] (f : X ⟶ Y) (g : Y ⟶ X)
    (h : f ≫ g ≫ f = f) : HasCokernel f := by
  have he : (𝟙 Y - g ≫ f) ≫ (𝟙 Y - g ≫ f) = 𝟙 Y - g ≫ f := by
    apply Idempotents.idem_of_id_sub_idem
    rw [Category.assoc, h]
  obtain ⟨Q, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split Y _ he
  have hep : (𝟙 Y - g ≫ f) ≫ p = p := by
    rw [← hpi, Category.assoc, hip, Category.comp_id]
  have w : f ≫ p = 0 := by
    rw [← hep, ← Category.assoc, Preadditive.comp_sub, Category.comp_id, h, sub_self,
      zero_comp]
  refine HasColimit.mk ⟨CokernelCofork.ofπ p w,
    CokernelCofork.IsColimit.ofπ p w (fun g' _ => i ≫ g') ?_ ?_⟩
  · intro Z' g' eq'
    rw [← Category.assoc, hpi, Preadditive.sub_comp, Category.id_comp, Category.assoc, eq',
      comp_zero, sub_zero]
  · intro Z' g' _ m hm
    rw [← hm, ← Category.assoc, hip, Category.id_comp]

variable (C)

/-- Regular morphisms and split idempotents: every morphism has a kernel. -/
theorem hasKernels_of_regular [IsIdempotentComplete C]
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) : HasKernels C :=
  ⟨fun f => by obtain ⟨g, hg⟩ := hreg f; exact hasKernel_of_regular f g hg⟩

/-- Regular morphisms and split idempotents: every morphism has a cokernel. -/
theorem hasCokernels_of_regular [IsIdempotentComplete C]
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) : HasCokernels C :=
  ⟨fun f => by obtain ⟨g, hg⟩ := hreg f; exact hasCokernel_of_regular f g hg⟩

/-- If every morphism is regular, every monomorphism is a kernel. -/
theorem isNormalMonoCategory_of_regular
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) :
    IsNormalMonoCategory C :=
  ⟨fun f _ => by
    obtain ⟨r, hr⟩ := exists_retraction_of_mono hreg f
    exact nonempty_normalMono_of_retraction f r hr⟩

/-- If every morphism is regular, every epimorphism is a cokernel. -/
theorem isNormalEpiCategory_of_regular
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) :
    IsNormalEpiCategory C :=
  ⟨fun f _ => by
    obtain ⟨s, hs⟩ := exists_section_of_epi hreg f
    exact nonempty_normalEpi_of_section f s hs⟩

/-- A preadditive category with finite products, split idempotents and only regular
morphisms is abelian, for the preadditive structure it was given. -/
theorem exists_abelian_of_regular [HasFiniteProducts C] [IsIdempotentComplete C]
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) :
    ∃ a : Abelian C, a.toPreadditive = ‹Preadditive C› :=
  ⟨{ toPreadditive := ‹Preadditive C›
     toIsNormalMonoCategory := isNormalMonoCategory_of_regular C hreg
     toIsNormalEpiCategory := isNormalEpiCategory_of_regular C hreg
     has_finite_products := inferInstance
     has_kernels := hasKernels_of_regular C hreg
     has_cokernels := hasCokernels_of_regular C hreg }, rfl⟩

end Preadditive

end SemisimpleAbelian

/-!
## Direct sums of a Schur class form an abelian category

Let `C` be a preadditive category and `P` a class of its objects such that every
non-zero morphism between objects of `P` is an isomorphism (a *Schur class*; the objects
of `P` behave like pairwise non-isomorphic or isomorphic simple objects). Suppose every
object `X` is covered by finitely many objects of `P`: there are `S a` in `P` with maps
`ι a : S a ⟶ X`, `π a : X ⟶ S a` and `∑ a, π a ≫ ι a = 𝟙 X`. A finite direct sum
decomposition of `X` into objects of `P` is such a cover.

Then every morphism of `C` is von Neumann regular (`exists_regular_of_schur`, by
Gaussian elimination), and if `C` has a zero object and binary biproducts every
idempotent splits (`isIdempotentComplete_of_schur`, peeling off one summand at a time).
By `SemisimpleAbelian.exists_abelian_of_regular` the category is abelian
(`exists_abelian_of_schur`).

No field of scalars and no finiteness of the class `P` is used; the endomorphism rings of
the objects of `P` may be arbitrary division rings.
-/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Cover

variable {X Y : C} {α : Type*} [Fintype α] {S : α → C}

/-- If the identity of `X` is the sum of the `π a ≫ ι a`, a morphism out of `X` that
vanishes on every `ι a` is zero. -/
theorem eq_zero_of_forall_ι_comp (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a)
    (hX : ∑ a, π a ≫ ι a = 𝟙 X) (f : X ⟶ Y) (h : ∀ a, ι a ≫ f = 0) : f = 0 := by
  rw [← Category.id_comp f, ← hX, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun a _ => by rw [Category.assoc, h, comp_zero]

/-- If the identity of `Y` is the sum of the `π a ≫ ι a`, a morphism into `Y` that
vanishes after every `π a` is zero. -/
theorem eq_zero_of_forall_comp_π (ι : ∀ a, S a ⟶ Y) (π : ∀ a, Y ⟶ S a)
    (hY : ∑ a, π a ≫ ι a = 𝟙 Y) (f : X ⟶ Y) (h : ∀ a, f ≫ π a = 0) : f = 0 := by
  rw [← Category.comp_id f, ← hY, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [← Category.assoc, h, zero_comp]

end Cover

section Regular

variable {X Y : C} {α β : Type*} [Fintype α] [Fintype β] {S : α → C} {T : β → C}

/-- Gaussian elimination: if `X` is covered by objects `S a` and `Y` by objects `T b`,
and every non-zero morphism `S a ⟶ T b` is an isomorphism, then every morphism
`X ⟶ Y` is von Neumann regular. -/
theorem exists_regular_of_cover (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a)
    (hX : ∑ a, π a ≫ ι a = 𝟙 X) (ι' : ∀ b, T b ⟶ Y) (π' : ∀ b, Y ⟶ T b)
    (hY : ∑ b, π' b ≫ ι' b = 𝟙 Y)
    (schur : ∀ a b (t : S a ⟶ T b), t ≠ 0 → IsIso t) (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  classical
  suffices H : ∀ (n : ℕ) (f : X ⟶ Y),
      (Finset.univ.filter fun a => ι a ≫ f ≠ 0).card ≤ n → ∃ g : Y ⟶ X, f ≫ g ≫ f = f from
    H _ f le_rfl
  intro n
  induction n with
  | zero =>
    intro f hf
    have h0 : ∀ a, ι a ≫ f = 0 := by
      intro a
      by_contra h
      have hmem : a ∈ Finset.univ.filter fun a => ι a ≫ f ≠ 0 := by simp [h]
      have := Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    exact ⟨0, by rw [eq_zero_of_forall_ι_comp ι π hX f h0, zero_comp]⟩
  | succ n ih =>
    intro f hf
    by_cases hf0 : f = 0
    · exact ⟨0, by rw [hf0, zero_comp]⟩
    obtain ⟨a, ha⟩ : ∃ a, ι a ≫ f ≠ 0 := by
      by_contra h
      exact hf0 (eq_zero_of_forall_ι_comp ι π hX f fun a => not_not.mp fun ha => h ⟨a, ha⟩)
    obtain ⟨b, hb⟩ : ∃ b, (ι a ≫ f) ≫ π' b ≠ 0 := by
      by_contra h
      exact ha (eq_zero_of_forall_comp_π ι' π' hY (ι a ≫ f) fun b =>
        not_not.mp fun hb => h ⟨b, hb⟩)
    have := schur a b _ hb
    have hinv : (ι a ≫ f) ≫ π' b ≫ inv ((ι a ≫ f) ≫ π' b) = 𝟙 (S a) := by
      rw [← Category.assoc, IsIso.hom_inv_id]
    obtain ⟨v, hv⟩ : ∃ v : T b ⟶ S a, (ι a ≫ f) ≫ π' b ≫ v = 𝟙 (S a) := ⟨_, hinv⟩
    have h1 : ι a ≫ (f - f ≫ (π' b ≫ v ≫ ι a) ≫ f) = 0 := by
      have : ι a ≫ f ≫ (π' b ≫ v ≫ ι a) ≫ f = ((ι a ≫ f) ≫ π' b ≫ v) ≫ ι a ≫ f := by
        simp only [Category.assoc]
      rw [Preadditive.comp_sub, this, hv, Category.id_comp, sub_self]
    have h2 : ∀ a', ι a' ≫ f = 0 → ι a' ≫ (f - f ≫ (π' b ≫ v ≫ ι a) ≫ f) = 0 := by
      intro a' h
      rw [Preadditive.comp_sub, ← Category.assoc (ι a') f, h, zero_comp, sub_zero]
    have hcard : (Finset.univ.filter fun a' =>
        ι a' ≫ (f - f ≫ (π' b ≫ v ≫ ι a) ≫ f) ≠ 0).card ≤ n := by
      have hsub : (Finset.univ.filter fun a' =>
          ι a' ≫ (f - f ≫ (π' b ≫ v ≫ ι a) ≫ f) ≠ 0) ⊆
          (Finset.univ.filter fun a' => ι a' ≫ f ≠ 0).erase a := by
        intro a' ha'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at ha' ⊢
        refine ⟨?_, fun h => ha' (h2 a' h)⟩
        rintro rfl
        exact ha' h1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp [ha])] at hle
      omega
    obtain ⟨g', hg'⟩ := ih _ hcard
    refine ⟨π' b ≫ v ≫ ι a + (𝟙 Y - (π' b ≫ v ≫ ι a) ≫ f) ≫ g' ≫
      (𝟙 X - f ≫ π' b ≫ v ≫ ι a), ?_⟩
    have e1 : f ≫ (𝟙 Y - (π' b ≫ v ≫ ι a) ≫ f) = f - f ≫ (π' b ≫ v ≫ ι a) ≫ f := by
      rw [Preadditive.comp_sub, Category.comp_id]
    have e2 : (𝟙 X - f ≫ π' b ≫ v ≫ ι a) ≫ f = f - f ≫ (π' b ≫ v ≫ ι a) ≫ f := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc]
    calc f ≫ (π' b ≫ v ≫ ι a + (𝟙 Y - (π' b ≫ v ≫ ι a) ≫ f) ≫ g' ≫
          (𝟙 X - f ≫ π' b ≫ v ≫ ι a)) ≫ f
        = f ≫ (π' b ≫ v ≫ ι a) ≫ f + (f ≫ (𝟙 Y - (π' b ≫ v ≫ ι a) ≫ f)) ≫ g' ≫
          ((𝟙 X - f ≫ π' b ≫ v ≫ ι a) ≫ f) := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      _ = f ≫ (π' b ≫ v ≫ ι a) ≫ f + (f - f ≫ (π' b ≫ v ≫ ι a) ≫ f) := by
          rw [e1, e2, hg']
      _ = f := by abel

end Regular

section Idempotent

variable [HasZeroObject C] [HasBinaryBiproducts C]
variable {X : C} {α : Type*} [Fintype α] {S : α → C}

open ZeroObject

/-- Peeling off summands: if `X` is covered by objects `S a` among which every non-zero
morphism is an isomorphism, then every idempotent endomorphism of `X` splits. -/
theorem exists_split_of_cover (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a)
    (hX : ∑ a, π a ≫ ι a = 𝟙 X)
    (schur : ∀ a a' (t : S a ⟶ S a'), t ≠ 0 → IsIso t) (e : X ⟶ X) (he : e ≫ e = e) :
    ∃ (Z : C) (i : Z ⟶ X) (p : X ⟶ Z), i ≫ p = 𝟙 Z ∧ p ≫ i = e := by
  classical
  suffices H : ∀ (n : ℕ) (e : X ⟶ X), e ≫ e = e →
      (Finset.univ.filter fun a => ι a ≫ e ≠ 0).card ≤ n →
      ∃ (Z : C) (i : Z ⟶ X) (p : X ⟶ Z), i ≫ p = 𝟙 Z ∧ p ≫ i = e from H _ e he le_rfl
  have hzero : ∀ e : X ⟶ X, e = 0 →
      ∃ (Z : C) (i : Z ⟶ X) (p : X ⟶ Z), i ≫ p = 𝟙 Z ∧ p ≫ i = e := by
    intro e he0
    exact ⟨0, 0, 0, (isZero_zero C).eq_of_src _ _, by rw [he0, zero_comp]⟩
  intro n
  induction n with
  | zero =>
    intro e _ hcard
    have h0 : ∀ a, ι a ≫ e = 0 := by
      intro a
      by_contra h
      have hmem : a ∈ Finset.univ.filter fun a => ι a ≫ e ≠ 0 := by simp [h]
      have := Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    exact hzero e (eq_zero_of_forall_ι_comp ι π hX e h0)
  | succ n ih =>
    intro e he hcard
    by_cases he0 : e = 0
    · exact hzero e he0
    obtain ⟨a, ha⟩ : ∃ a, ι a ≫ e ≠ 0 := by
      by_contra h
      exact he0 (eq_zero_of_forall_ι_comp ι π hX e fun a => not_not.mp fun ha => h ⟨a, ha⟩)
    obtain ⟨a', ha'⟩ : ∃ a', (ι a ≫ e) ≫ π a' ≠ 0 := by
      by_contra h
      exact ha (eq_zero_of_forall_comp_π ι π hX (ι a ≫ e) fun b =>
        not_not.mp fun hb => h ⟨b, hb⟩)
    have := schur a a' _ ha'
    -- `u` is the image of the summand `S a` under `e`, `ξ` a retraction of it fixed by `e`
    obtain ⟨u, hu⟩ : ∃ u : S a ⟶ X, u = ι a ≫ e := ⟨_, rfl⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ : X ⟶ S a, ξ = e ≫ π a' ≫ inv ((ι a ≫ e) ≫ π a') := ⟨_, rfl⟩
    have hue : u ≫ e = u := by rw [hu, Category.assoc, he]
    have heξ : e ≫ ξ = ξ := by rw [hξ, ← Category.assoc, he]
    have hιξ : ι a ≫ ξ = 𝟙 (S a) := by
      rw [hξ, ← Category.assoc, ← Category.assoc, IsIso.hom_inv_id]
    have huξ : u ≫ ξ = 𝟙 (S a) := by rw [hu, Category.assoc, heξ, hιξ]
    have hue₂ : u ≫ (e - ξ ≫ u) = 0 := by
      rw [Preadditive.comp_sub, hue, ← Category.assoc, huξ, Category.id_comp, sub_self]
    have he₂ξ : (e - ξ ≫ u) ≫ ξ = 0 := by
      rw [Preadditive.sub_comp, heξ, Category.assoc, huξ, Category.comp_id, sub_self]
    have he₂ : (e - ξ ≫ u) ≫ (e - ξ ≫ u) = e - ξ ≫ u := by
      rw [Preadditive.sub_comp, Category.assoc ξ u, hue₂, comp_zero, sub_zero,
        Preadditive.comp_sub, he, ← Category.assoc, heξ]
    have h1 : ι a ≫ (e - ξ ≫ u) = 0 := by
      rw [Preadditive.comp_sub, ← Category.assoc, hιξ, Category.id_comp, hu, sub_self]
    have h2 : ∀ a'', ι a'' ≫ e = 0 → ι a'' ≫ (e - ξ ≫ u) = 0 := by
      intro a'' h
      rw [Preadditive.comp_sub, h, hξ, ← Category.assoc, ← Category.assoc, h, zero_comp,
        zero_comp, sub_zero]
    have hcard₂ : (Finset.univ.filter fun a'' => ι a'' ≫ (e - ξ ≫ u) ≠ 0).card ≤ n := by
      have hsub : (Finset.univ.filter fun a'' => ι a'' ≫ (e - ξ ≫ u) ≠ 0) ⊆
          (Finset.univ.filter fun a'' => ι a'' ≫ e ≠ 0).erase a := by
        intro a'' ha''
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at ha'' ⊢
        refine ⟨?_, fun h => ha'' (h2 a'' h)⟩
        rintro rfl
        exact ha'' h1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp [ha])] at hle
      omega
    obtain ⟨Z₂, i₂, p₂, hip, hpi⟩ := ih _ he₂ hcard₂
    have hi₂ : i₂ ≫ (e - ξ ≫ u) = i₂ := by
      rw [← hpi, ← Category.assoc, hip, Category.id_comp]
    have hp₂ : (e - ξ ≫ u) ≫ p₂ = p₂ := by
      rw [← hpi, Category.assoc, hip, Category.comp_id]
    have hup₂ : u ≫ p₂ = 0 := by rw [← hp₂, ← Category.assoc, hue₂, zero_comp]
    have hi₂ξ : i₂ ≫ ξ = 0 := by rw [← hi₂, Category.assoc, he₂ξ, comp_zero]
    refine ⟨S a ⊞ Z₂, biprod.desc u i₂, biprod.lift ξ p₂, ?_, ?_⟩
    · ext
      · simp [huξ]
      · simp [hup₂]
      · simp [hi₂ξ]
      · simp [hip]
    · rw [biprod.lift_desc, hpi]
      abel

end Idempotent

section Class

variable (P : C → Prop)

/-- If every object is covered by finitely many objects of a Schur class `P`, every
morphism is von Neumann regular. -/
theorem exists_regular_of_schur
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X)
    {X Y : C} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨n, S, ι, π, hS, hX⟩ := hdec X
  obtain ⟨m, T, ι', π', hT, hY⟩ := hdec Y
  exact exists_regular_of_cover ι π hX ι' π' hY (fun a b => schur (hS a) (hT b)) f

variable (C) in
/-- If every object is covered by finitely many objects of a Schur class `P`, and the
category has a zero object and binary biproducts, then every idempotent splits. -/
theorem isIdempotentComplete_of_schur [HasZeroObject C] [HasBinaryBiproducts C]
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X) :
    IsIdempotentComplete C :=
  ⟨fun X e he => by
    obtain ⟨n, S, ι, π, hS, hX⟩ := hdec X
    exact exists_split_of_cover ι π hX (fun a a' => schur (hS a) (hS a')) e he⟩

variable (C) in
/-- A preadditive category with finite biproducts in which every object is covered by
finitely many objects of a Schur class is abelian, for the preadditive structure it was
given. -/
theorem exists_abelian_of_schur [HasFiniteBiproducts C]
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X) :
    ∃ a : Abelian C, a.toPreadditive = ‹Preadditive C› := by
  have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have := isIdempotentComplete_of_schur C P schur hdec
  exact exists_abelian_of_regular C (exists_regular_of_schur P schur hdec)

/-- A finite direct sum decomposition (a bilimit bicone) of an object isomorphic to `X`
into objects of `P` is a cover of `X` by objects of `P`. -/
theorem exists_cover_of_bicone {X : C} {n : ℕ} {S : Fin n → C} (b : Bicone S)
    (hb : b.IsBilimit) (φ : X ≅ b.pt) (hS : ∀ a, P (S a)) :
    ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X := by
  refine ⟨n, S, fun a => b.ι a ≫ φ.inv, fun a => φ.hom ≫ b.π a, hS, ?_⟩
  have : ∑ a, (φ.hom ≫ b.π a) ≫ b.ι a ≫ φ.inv = φ.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ φ.inv := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [Category.assoc]
  rw [this, IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

end Class

end SemisimpleAbelian

/-!
## Simple objects in a category of direct sums of a Schur class

In the setting of the previous part (a preadditive category `C`, a
class `P` of objects among which every non-zero morphism is an isomorphism, every object
covered by finitely many objects of `P`):

* `simple_of_schur`: a non-zero object of `P` is simple;
* `exists_iso_of_simple`: every simple object is isomorphic to an object of `P`;
* `eq_zero_or_isIso_of_simple`: Schur's lemma, a morphism between simple objects is zero
  or an isomorphism.
-/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] (P : C → Prop)

/-- A non-zero object of a Schur class that covers every object is simple. -/
theorem simple_of_schur
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X)
    {S : C} (hS : P S) (h0 : ¬ IsZero S) : Simple S := by
  refine ⟨fun {Y} f _ => ⟨?_, fun hf => ?_⟩⟩
  · intro hiso hf
    apply h0
    have h1 : inv f ≫ f = 𝟙 S := IsIso.inv_hom_id f
    have h2 : inv f ≫ f = 0 := by
      have h3 : inv f ≫ f = inv f ≫ 0 := congrArg (fun t => inv f ≫ t) hf
      rw [h3, comp_zero]
    rw [IsZero.iff_id_eq_zero, ← h1, h2]
  · obtain ⟨g, hg⟩ := exists_regular_of_schur P schur hdec f
    have hfg : f ≫ g = 𝟙 Y := comp_eq_id_of_mono hg
    have hne : g ≫ f ≠ 0 := by
      intro h
      apply hf
      rw [← hg, h, comp_zero]
    have := schur hS hS _ hne
    have hidem : (g ≫ f) ≫ g ≫ f = g ≫ f := by
      rw [Category.assoc, ← Category.assoc f, hfg, Category.id_comp]
    have hgf : g ≫ f = 𝟙 S := by
      rw [← cancel_mono (g ≫ f), hidem, Category.id_comp]
    exact ⟨g, hfg, hgf⟩

/-- Every simple object is isomorphic to an object of a Schur class that covers every
object. -/
theorem exists_iso_of_simple
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X)
    (X : C) [Simple X] : ∃ S : C, P S ∧ Nonempty (S ≅ X) := by
  obtain ⟨n, S, ι, π, hS, hX⟩ := hdec X
  obtain ⟨a, ha⟩ : ∃ a, ι a ≠ 0 := by
    by_contra h
    apply id_nonzero X
    rw [← hX]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [not_not.mp fun ha => h ⟨a, ha⟩, comp_zero]
  obtain ⟨g, hg⟩ := exists_regular_of_schur P schur hdec (ι a)
  have hne : ι a ≫ g ≠ 0 := by
    intro h
    apply ha
    rw [← hg, ← Category.assoc, h, zero_comp]
  have := schur (hS a) (hS a) _ hne
  have hidem : (ι a ≫ g) ≫ ι a ≫ g = ι a ≫ g := by
    rw [Category.assoc, ← Category.assoc g, ← Category.assoc, ← Category.assoc,
      Category.assoc (ι a) g, hg]
  have hιg : ι a ≫ g = 𝟙 (S a) := by
    rw [← cancel_mono (ι a ≫ g), hidem, Category.id_comp]
  have : Mono (ι a) := mono_of_mono_fac hιg
  have := isIso_of_mono_of_nonzero ha
  exact ⟨S a, hS a, ⟨asIso (ι a)⟩⟩

/-- Schur's lemma in a category covered by a Schur class: a morphism between simple
objects is zero or an isomorphism. -/
theorem eq_zero_or_isIso_of_simple
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X)
    {X Y : C} [Simple X] [Simple Y] (f : X ⟶ Y) : f = 0 ∨ IsIso f := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · right
    obtain ⟨S, hS, ⟨φ⟩⟩ := exists_iso_of_simple P schur hdec X
    obtain ⟨T, hT, ⟨ψ⟩⟩ := exists_iso_of_simple P schur hdec Y
    have hne : φ.hom ≫ f ≫ ψ.inv ≠ 0 := by
      intro h
      apply hf
      rw [← cancel_epi φ.hom, ← cancel_mono ψ.inv, Category.assoc, h, comp_zero, zero_comp]
    have := schur hS hT _ hne
    have h1 : IsIso (f ≫ ψ.inv) := IsIso.of_isIso_comp_left φ.hom (f ≫ ψ.inv)
    exact IsIso.of_isIso_comp_right f ψ.inv

end SemisimpleAbelian
