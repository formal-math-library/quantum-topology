import Canon.TensorCat.DiagonalComponent
import Canon.TensorCat.Basic
import Canon.Lemmas.TensorCat.UnitComponentSimple
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.Component
import Canon.Lemmas.Grothendieck.BasedRing
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The components of the unit object and the simple objects

Let `𝟙_i` be a component of the unit object of a monoidal category, with idempotent `p_i`.

* General facts: `𝟙_i` is not zero; different components have orthogonal idempotents; if `p_i`
  acts on `X` as zero then `𝟙_i ⊗ X` is zero, and if it acts as the identity then
  `𝟙_i ⊗ X ≅ X`; on a simple object `p_i` acts as zero or as the identity.
* In a semisimple locally finite category there are finitely many components, with pairwise
  orthogonal idempotents of sum the identity (`TensorCat.exists_fin_unitComponent`), and at
  least two with different idempotents unless the unit object is zero or simple.
* In such a category, for instance in a multifusion category, `p_i` acts as the identity on
  the left of `X` and `p_j` on the right if and only if every simple object `S` with a non-zero
  morphism to `X` has `𝟙_i ⊗ S ≠ 0` and `S ⊗ 𝟙_j ≠ 0`
  (`TensorCat.componentSubcategory_iff_forall_simple`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace UnitComponent

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The inclusion of a component followed by its projection is the identity. -/
theorem ι_comp_π (c : UnitComponent C) : c.ι ≫ c.π = 𝟙 c.obj :=
  c.retract.retract

/-- A component of the unit object is not a zero object. -/
theorem not_isZero_obj (c : UnitComponent C) : ¬ IsZero c.obj := fun h =>
  c.idem_ne_zero (by rw [← c.π_comp_ι, h.eq_of_tgt c.π 0, zero_comp])

/-- The product of the idempotent of a component with an idempotent endomorphism of the unit
object is zero or the idempotent of the component. -/
theorem idem_comp_eq_zero_or_eq (c : UnitComponent C) (g : 𝟙_ C ⟶ 𝟙_ C) (hg : g ≫ g = g) :
    c.idem ≫ g = 0 ∨ c.idem ≫ g = c.idem := by
  have hcomm : g ≫ c.idem = c.idem ≫ g := unit_end_comm _ _
  have hee := c.idem_comp_idem
  have h1 : (c.idem ≫ g) ≫ (c.idem ≫ g) = c.idem ≫ g :=
    calc (c.idem ≫ g) ≫ (c.idem ≫ g) = c.idem ≫ (g ≫ c.idem) ≫ g := by
          simp only [Category.assoc]
      _ = (c.idem ≫ c.idem) ≫ (g ≫ g) := by rw [hcomm]; simp only [Category.assoc]
      _ = c.idem ≫ g := by rw [hee, hg]
  have h2 : (c.idem ≫ g) ≫ c.idem = c.idem ≫ g := by
    rw [Category.assoc, hcomm, ← Category.assoc, hee]
  have h3 : c.idem ≫ (c.idem ≫ g) = c.idem ≫ g := by rw [← Category.assoc, hee]
  rcases c.eq_zero_or_eq_zero (c.idem ≫ g) (c.idem - c.idem ≫ g) h1
      (by simp only [Preadditive.sub_comp, Preadditive.comp_sub, hee, h1, h2, h3]; abel)
      (by simp only [Preadditive.comp_sub, h1, h2, sub_self])
      (by simp only [Preadditive.sub_comp, h1, h3, sub_self])
      (by abel) with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h).symm

/-- Components with different idempotents are orthogonal: the product of their idempotents is
zero. -/
theorem idem_comp_idem_eq_zero_of_ne (c d : UnitComponent C) (h : c.idem ≠ d.idem) :
    c.idem ≫ d.idem = 0 := by
  rcases c.idem_comp_eq_zero_or_eq d.idem d.idem_comp_idem with h1 | h1
  · exact h1
  · rcases d.idem_comp_eq_zero_or_eq c.idem c.idem_comp_idem with h2 | h2
    · rw [unit_end_comm, h2]
    · exact absurd (h1.symm.trans ((unit_end_comm _ _).trans h2)) h

/-- If the idempotent of a component acts as zero on the left of `X`, then `𝟙_i ⊗ X` is
zero. -/
theorem isZero_tensor_of_idem_whiskerRight_eq_zero (c : UnitComponent C) {X : C}
    (h : c.idem ▷ X = 0) : IsZero (c.obj ⊗ X) := by
  rw [IsZero.iff_id_eq_zero]
  have h1 : c.ι ▷ X ≫ c.π ▷ X = 𝟙 (c.obj ⊗ X) := by
    rw [← comp_whiskerRight, c.ι_comp_π, id_whiskerRight]
  have h2 : c.π ▷ X ≫ c.ι ▷ X = 0 := by rw [← comp_whiskerRight, c.π_comp_ι, h]
  calc 𝟙 (c.obj ⊗ X) = (c.ι ▷ X ≫ c.π ▷ X) ≫ (c.ι ▷ X ≫ c.π ▷ X) := by
        rw [h1, Category.id_comp]
    _ = c.ι ▷ X ≫ (c.π ▷ X ≫ c.ι ▷ X) ≫ c.π ▷ X := by simp only [Category.assoc]
    _ = 0 := by rw [h2, zero_comp, comp_zero]

/-- If the idempotent of a component acts as zero on the right of `X`, then `X ⊗ 𝟙_i` is
zero. -/
theorem isZero_tensor_of_whiskerLeft_idem_eq_zero (c : UnitComponent C) {X : C}
    (h : X ◁ c.idem = 0) : IsZero (X ⊗ c.obj) := by
  rw [IsZero.iff_id_eq_zero]
  have h1 : X ◁ c.ι ≫ X ◁ c.π = 𝟙 (X ⊗ c.obj) := by
    rw [← MonoidalCategory.whiskerLeft_comp, c.ι_comp_π, MonoidalCategory.whiskerLeft_id]
  have h2 : X ◁ c.π ≫ X ◁ c.ι = 0 := by
    rw [← MonoidalCategory.whiskerLeft_comp, c.π_comp_ι, h]
  calc 𝟙 (X ⊗ c.obj) = (X ◁ c.ι ≫ X ◁ c.π) ≫ (X ◁ c.ι ≫ X ◁ c.π) := by
        rw [h1, Category.id_comp]
    _ = X ◁ c.ι ≫ (X ◁ c.π ≫ X ◁ c.ι) ≫ X ◁ c.π := by simp only [Category.assoc]
    _ = 0 := by rw [h2, zero_comp, comp_zero]

/-- If the idempotent of a component acts as the identity on the left of `X`, then
`𝟙_i ⊗ X ≅ X`. -/
theorem nonempty_tensor_iso_of_idem_whiskerRight_eq_id (c : UnitComponent C) {X : C}
    (h : c.idem ▷ X = 𝟙 _) : Nonempty (c.obj ⊗ X ≅ X) :=
  ⟨⟨c.ι ▷ X ≫ (λ_ X).hom, (λ_ X).inv ≫ c.π ▷ X,
    componentSubcategory_leftUnitor_hom_inv c.retract X, by
      rw [Category.assoc, ← comp_whiskerRight_assoc, c.π_comp_ι, h, Category.id_comp,
        Iso.inv_hom_id]⟩⟩

/-- If the idempotent of a component acts as the identity on the right of `X`, then
`X ⊗ 𝟙_i ≅ X`. -/
theorem nonempty_tensor_iso_of_whiskerLeft_idem_eq_id (c : UnitComponent C) {X : C}
    (h : X ◁ c.idem = 𝟙 _) : Nonempty (X ⊗ c.obj ≅ X) :=
  ⟨⟨X ◁ c.ι ≫ (ρ_ X).hom, (ρ_ X).inv ≫ X ◁ c.π,
    componentSubcategory_rightUnitor_hom_inv c.retract X, by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, c.π_comp_ι, h,
        Category.id_comp, Iso.inv_hom_id]⟩⟩

variable [HasKernels C]

omit [MonoidalCategory C] in
/-- An idempotent endomorphism of a simple object is zero or the identity. -/
theorem eq_zero_or_eq_id_of_simple {S : C} [Simple S] (e : S ⟶ S) (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 S := by
  by_cases h : e = 0
  · exact Or.inl h
  · have : IsIso e := isIso_of_hom_simple h
    exact Or.inr ((cancel_epi e).1 (by rw [he, Category.comp_id]))

/-- The idempotent of a component acts on the left of a simple object as zero or as the
identity. -/
theorem idem_whiskerRight_eq_zero_or_eq_id (c : UnitComponent C) (S : C) [Simple S] :
    c.idem ▷ S = 0 ∨ c.idem ▷ S = 𝟙 _ := by
  have he : ((λ_ S).inv ≫ c.idem ▷ S ≫ (λ_ S).hom) ≫ (λ_ S).inv ≫ c.idem ▷ S ≫ (λ_ S).hom =
      (λ_ S).inv ≫ c.idem ▷ S ≫ (λ_ S).hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, c.idem_comp_idem]
  rcases eq_zero_or_eq_id_of_simple _ he with h | h
  · left
    rw [← cancel_epi (λ_ S).inv, ← cancel_mono (λ_ S).hom, Category.assoc, h, comp_zero,
      zero_comp]
  · right
    rw [← cancel_epi (λ_ S).inv, ← cancel_mono (λ_ S).hom, Category.assoc, h, Category.comp_id,
      Iso.inv_hom_id]

/-- The idempotent of a component acts on the right of a simple object as zero or as the
identity. -/
theorem whiskerLeft_idem_eq_zero_or_eq_id (c : UnitComponent C) (S : C) [Simple S] :
    S ◁ c.idem = 0 ∨ S ◁ c.idem = 𝟙 _ := by
  have he : ((ρ_ S).inv ≫ S ◁ c.idem ≫ (ρ_ S).hom) ≫ (ρ_ S).inv ≫ S ◁ c.idem ≫ (ρ_ S).hom =
      (ρ_ S).inv ≫ S ◁ c.idem ≫ (ρ_ S).hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, c.idem_comp_idem]
  rcases eq_zero_or_eq_id_of_simple _ he with h | h
  · left
    rw [← cancel_epi (ρ_ S).inv, ← cancel_mono (ρ_ S).hom, Category.assoc, h, comp_zero,
      zero_comp]
  · right
    rw [← cancel_epi (ρ_ S).inv, ← cancel_mono (ρ_ S).hom, Category.assoc, h, Category.comp_id,
      Iso.inv_hom_id]

/-- If `𝟙_i ⊗ S` is not zero for a simple object `S`, the idempotent of the component acts on
the left of `S` as the identity. -/
theorem idem_whiskerRight_eq_id_of_not_isZero (c : UnitComponent C) {S : C} [Simple S]
    (h : ¬ IsZero (c.obj ⊗ S)) : c.idem ▷ S = 𝟙 _ :=
  (c.idem_whiskerRight_eq_zero_or_eq_id S).resolve_left fun h0 =>
    h (c.isZero_tensor_of_idem_whiskerRight_eq_zero h0)

/-- If `S ⊗ 𝟙_i` is not zero for a simple object `S`, the idempotent of the component acts on
the right of `S` as the identity. -/
theorem whiskerLeft_idem_eq_id_of_not_isZero (c : UnitComponent C) {S : C} [Simple S]
    (h : ¬ IsZero (S ⊗ c.obj)) : S ◁ c.idem = 𝟙 _ :=
  (c.whiskerLeft_idem_eq_zero_or_eq_id S).resolve_left fun h0 =>
    h (c.isZero_tensor_of_whiskerLeft_idem_eq_zero h0)

end Preadditive

end UnitComponent

section Family

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a semisimple locally finite category the unit object has finitely many components: there
is a finite family of components, with pairwise orthogonal idempotents of sum the identity,
and the idempotent of every component is one of theirs. -/
theorem exists_fin_unitComponent [IsLocallyFinite k C] [IsSemisimple C] :
    ∃ (n : ℕ) (c : Fin n → UnitComponent C),
      (∀ a b, a ≠ b → (c a).idem ≫ (c b).idem = 0) ∧ ∑ a, (c a).idem = 𝟙 (𝟙_ C) ∧
        ∀ d : UnitComponent C, ∃ a, (c a).idem = d.idem := by
  classical
  let := IsLocallyFinite.toAbelian k C
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k (𝟙_ C)
  have hιπ : ∀ a, b.ι a ≫ b.π a = 𝟙 (S a) := fun a => by simp
  have hιπ0 : ∀ a a', a ≠ a' → b.ι a ≫ b.π a' = 0 := fun a a' haa' => by
    have h := b.ι_π a a'
    rwa [dif_neg haa'] at h
  -- the idempotents of the decomposition
  let P : Fin n → (𝟙_ C ⟶ 𝟙_ C) := fun a => e.hom ≫ b.π a ≫ b.ι a ≫ e.inv
  have hPP : ∀ a, P a ≫ P a = P a := fun a => by
    simp only [P, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (hιπ a)]
  have hP0 : ∀ a a', a ≠ a' → P a ≫ P a' = 0 := fun a a' haa' => by
    simp only [P, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (hιπ0 a a' haa'), zero_comp, comp_zero, comp_zero]
  have hsum : ∑ a, P a = 𝟙 (𝟙_ C) := by
    have h := IsBilimit.total hb
    calc ∑ a, P a = e.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.inv := by
          simp only [P, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 (𝟙_ C) := by rw [h, Category.id_comp, Iso.hom_inv_id]
  have hcomp : ∀ a, (b.ι a ≫ e.inv) ≫ (e.hom ≫ b.π a) = 𝟙 (S a) := fun a => by
    rw [Category.assoc, Iso.inv_hom_id_assoc, hιπ a]
  have hPne : ∀ a, P a ≠ 0 := fun a h0 => by
    have h1 : (b.ι a ≫ e.inv) ≫ P a ≫ (e.hom ≫ b.π a) = 0 := by rw [h0, zero_comp, comp_zero]
    simp only [P, Category.assoc, Iso.inv_hom_id_assoc, hιπ a, Category.comp_id] at h1
    exact id_nonzero (S a) h1
  -- each of them is primitive
  have hprim : ∀ a (x y : 𝟙_ C ⟶ 𝟙_ C), x ≫ x = x → y ≫ y = y → x ≫ y = 0 → y ≫ x = 0 →
      x + y = P a → x = 0 ∨ y = 0 := by
    intro a x y hx hy hxy hyx hsumxy
    have hxP : x ≫ P a = x := by rw [← hsumxy, Preadditive.comp_add, hx, hxy, add_zero]
    have hPx : P a ≫ x = x := by rw [← hsumxy, Preadditive.add_comp, hx, hyx, add_zero]
    have hyP : y ≫ P a = y := by rw [← hsumxy, Preadditive.comp_add, hy, hyx, zero_add]
    have hPy : P a ≫ y = y := by rw [← hsumxy, Preadditive.add_comp, hy, hxy, zero_add]
    -- the endomorphisms of the simple summand cut out by `x` and `y`
    set X' : S a ⟶ S a := (b.ι a ≫ e.inv) ≫ x ≫ (e.hom ≫ b.π a) with hX'
    have hback : ∀ z : 𝟙_ C ⟶ 𝟙_ C, P a ≫ z ≫ P a =
        (e.hom ≫ b.π a) ≫ ((b.ι a ≫ e.inv) ≫ z ≫ (e.hom ≫ b.π a)) ≫ (b.ι a ≫ e.inv) := by
      intro z
      simp only [P, Category.assoc]
    have hX'X' : X' ≫ X' = X' := by
      have h1 : X' ≫ X' = (b.ι a ≫ e.inv) ≫ (x ≫ P a ≫ x) ≫ (e.hom ≫ b.π a) := by
        simp only [hX', P, Category.assoc]
      rw [h1, hPx, hx]
    rcases UnitComponent.eq_zero_or_eq_id_of_simple X' hX'X' with h0 | h1
    · left
      have h2 := hback x
      rw [hxP, hPx, ← hX', h0, zero_comp, comp_zero] at h2
      exact h2
    · right
      have hY' : (b.ι a ≫ e.inv) ≫ y ≫ (e.hom ≫ b.π a) = 0 := by
        have h3 : (b.ι a ≫ e.inv) ≫ (x + y) ≫ (e.hom ≫ b.π a) = 𝟙 (S a) := by
          rw [hsumxy]
          simp only [P, Category.assoc, Iso.inv_hom_id_assoc, hιπ a, Category.comp_id]
        rw [Preadditive.add_comp, Preadditive.comp_add, ← hX', h1] at h3
        exact (add_eq_left (a := 𝟙 (S a))).1 h3
      have h2 := hback y
      rw [hyP, hPy, hY', zero_comp, comp_zero] at h2
      exact h2
  -- the components
  let c : Fin n → UnitComponent C := fun a =>
    { idem := P a
      idem_comp_idem := hPP a
      idem_ne_zero := hPne a
      eq_zero_or_eq_zero := hprim a
      obj := S a
      π := e.hom ≫ b.π a
      ι := b.ι a ≫ e.inv
      epi_π := (IsSplitEpi.mk' ⟨b.ι a ≫ e.inv, hcomp a⟩).epi
      mono_ι := (IsSplitMono.mk' ⟨e.hom ≫ b.π a, hcomp a⟩).mono
      π_comp_ι := by simp only [P, Category.assoc] }
  refine ⟨n, c, fun a a' haa' => hP0 a a' haa', hsum, fun d => ?_⟩
  -- every component is one of them
  have hex : ∃ a, d.idem ≫ P a ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply d.idem_ne_zero
    calc d.idem = d.idem ≫ ∑ a, P a := by rw [hsum, Category.comp_id]
      _ = 0 := by rw [Preadditive.comp_sum]; exact Finset.sum_eq_zero fun a _ => hall a
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_⟩
  have h1 : d.idem ≫ P a = d.idem :=
    (d.idem_comp_eq_zero_or_eq (P a) (hPP a)).resolve_left ha
  have h2 : P a ≫ d.idem = P a := by
    rcases (c a).idem_comp_eq_zero_or_eq d.idem d.idem_comp_idem with h | h
    · exact absurd ((unit_end_comm _ _).trans h) ha
    · exact h
  exact (h2.symm.trans ((unit_end_comm _ _).trans h1))

/-- In a semisimple locally finite category whose unit object is neither zero nor simple,
there are two components of the unit object with different idempotents. -/
theorem exists_unitComponent_idem_ne [IsLocallyFinite k C] [IsSemisimple C]
    (h0 : ¬ IsZero (𝟙_ C)) (h1 : ¬ Simple (𝟙_ C)) :
    ∃ c d : UnitComponent C, c.idem ≠ d.idem := by
  obtain ⟨n, c, horth, hsum, -⟩ := exists_fin_unitComponent k (C := C)
  by_contra hall
  simp only [not_exists, not_not] at hall
  obtain _ | n := n
  · exact h0 ((IsZero.iff_id_eq_zero _).2 (by rw [← hsum]; exact Finset.sum_empty))
  · have h2 : ∀ a, (c a).idem = (c 0).idem := fun a => hall (c a) (c 0)
    obtain _ | n := n
    · have h3 : (c 0).idem = 𝟙 (𝟙_ C) := by
        rw [← hsum, Fin.sum_univ_one]
      have h4 : (c 0).π ≫ (c 0).ι = 𝟙 (𝟙_ C) := by rw [(c 0).π_comp_ι, h3]
      have : Simple (c 0).obj := (c 0).simple_obj k
      exact h1 (Simple.of_iso (⟨(c 0).π, (c 0).ι, h4, (c 0).ι_comp_π⟩ : 𝟙_ C ≅ (c 0).obj))
    · have h3 := horth 0 1 (by simp)
      rw [h2 1, (c 0).idem_comp_idem] at h3
      exact (c 0).idem_ne_zero h3

end Family

section Semisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a semisimple locally finite category, for instance in a multifusion category, the
idempotent `p_i` acts as the identity on the left of `X` and `p_j` on the right if and only if
every simple object `S` with a non-zero morphism to `X` has `𝟙_i ⊗ S ≠ 0` and
`S ⊗ 𝟙_j ≠ 0`. -/
theorem componentSubcategory_iff_forall_simple [IsLocallyFinite k C] [IsSemisimple C]
    (c d : UnitComponent C) (X : C) :
    componentSubcategory c.idem d.idem X ↔
      ∀ (S : C) (f : S ⟶ X), Simple S → f ≠ 0 →
        ¬ IsZero (c.obj ⊗ S) ∧ ¬ IsZero (S ⊗ d.obj) := by
  let := IsLocallyFinite.toAbelian k C
  constructor
  · intro h S f hS hf
    have : Mono f := mono_of_nonzero_from_simple hf
    have hSm := componentSubcategory_of_mono f h
    obtain ⟨e1⟩ := c.nonempty_tensor_iso_of_idem_whiskerRight_eq_id hSm.1
    obtain ⟨e2⟩ := d.nonempty_tensor_iso_of_whiskerLeft_idem_eq_id hSm.2
    exact ⟨fun hz => Simple.not_isZero S (hz.of_iso e1.symm),
      fun hz => Simple.not_isZero S (hz.of_iso e2.symm)⟩
  · intro h
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    have hιπ : ∀ a, b.ι a ≫ b.π a = 𝟙 (S a) := fun a => by simp
    have hmem : ∀ a, componentSubcategory c.idem d.idem (S a) := fun a => by
      have := hS a
      have hne : b.ι a ≫ e.inv ≠ 0 := fun h0 => by
        have h1 : (b.ι a ≫ e.inv) ≫ e.hom ≫ b.π a = 0 := by rw [h0, zero_comp]
        rw [Category.assoc, Iso.inv_hom_id_assoc, hιπ a] at h1
        exact id_nonzero (S a) h1
      obtain ⟨hl, hr⟩ := h (S a) (b.ι a ≫ e.inv) (hS a) hne
      exact ⟨c.idem_whiskerRight_eq_id_of_not_isZero hl,
        d.whiskerLeft_idem_eq_id_of_not_isZero hr⟩
    have hpt : componentSubcategory c.idem d.idem b.pt :=
      (componentSubcategory c.idem d.idem).prop_of_isLimit hb.isLimit fun j => hmem j.as
    exact (componentSubcategory c.idem d.idem).prop_of_iso e.symm hpt

end Semisimple

end TensorCat
