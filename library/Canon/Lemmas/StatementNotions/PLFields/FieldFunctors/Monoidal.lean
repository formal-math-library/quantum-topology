import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.Compatible

/-!
# Fields on disjoint unions

The functors of fields are compatible with disjoint unions of manifolds and products of sets as
symmetric monoidal structures: the empty manifold has one field, and the pairs of fields on a
disjoint union are symmetric and associative.  They are compatible with boundary conditions and with
products with an interval.

See more: Morrison and Walker, *Blob homology*, Section 2.1.

## Main results

* `PLBlob.FieldFunctors.nonempty_unique_field`, `PLBlob.FieldFunctors.sum_of_isEmpty`,
  `PLBlob.FieldFunctors.sum_swap`, `PLBlob.FieldFunctors.sum_assoc`: the monoidal structure.
* `PLBlob.FieldFunctors.exists_equiv_boundary`: fields with given boundary values.
* `PLBlob.FieldFunctors.sum_product`, `PLBlob.FieldFunctors.restricts_bd_product`: product fields.
-/

open Set

noncomputable section

namespace PLBlob.FieldFunctors

variable {n k : ℕ} (F : FieldFunctors n)

/-- The empty manifold has exactly one field. -/
theorem nonempty_unique_field (X : Manifold k) [IsEmpty X] (hk : k ≤ n) :
    Nonempty (Unique (F.Field X)) := by
  obtain ⟨x⟩ := F.nonempty_field X hk ‹_›
  have h : Manifold.IsSum (id : X → X) id := ⟨isPL_id, isPL_id, Function.injective_id,
    Function.injective_id, .of_eq (Set.ext isEmptyElim) (Set.ext isEmptyElim)⟩
  have h' (y : F.Field X) := F.restricts_sum_symm h (x, y)
  exact ⟨⟨x⟩, fun y => F.restricts_unique (h' y).2 (h' y).1⟩

section

variable {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)

/-- The union with a field on the empty manifold is the field itself. -/
theorem sum_of_isEmpty [IsEmpty Y] {e : X.Homeo Z} (he : i = e) (z : F.Field Z) :
    F.map e (F.sum h z).1 = z :=
  F.restricts_homeo_iff.1 (he ▸ .left h z)

/-- The pairs of fields on a disjoint union are symmetric. -/
theorem sum_swap (h' : Manifold.IsSum j i) (z : F.Field Z) : F.sum h' z = (F.sum h z).swap :=
  (F.sum_eq_iff h').2 ⟨.right h z, .left h z⟩

/-- The pairs of fields on a disjoint union are associative. -/
theorem sum_assoc {A B C : Manifold k} {a : A → X} {b : B → X} (hX : Manifold.IsSum a b)
    {b' : B → Y} {c : C → Y} (hY : Manifold.IsSum b' c) {j' : C → Z} (h₁ : Manifold.IsSum i j')
    {i' : A → Z} (h₂ : Manifold.IsSum i' j) (ha : i ∘ a = i') (hb : i ∘ b = j ∘ b')
    (hc : j ∘ c = j') (z : F.Field Z) : (F.sum h₂ z).1 = (F.sum hX (F.sum h₁ z).1).1 ∧
      F.sum hY (F.sum h₂ z).2 = ((F.sum hX (F.sum h₁ z).1).2, (F.sum h₁ z).2) := by
  refine ⟨F.restricts_unique (.left h₂ z) (ha ▸ (FieldMaps.Restricts.left h₁ z).comp (.left hX _)),
    (F.sum_eq_iff hY).2 ⟨.of_comp hY.isPL_left (.right h₂ z) ?_,
      .of_comp hY.isPL_right (.right h₂ z) (hc ▸ .right h₁ z)⟩⟩
  exact hb ▸ (FieldMaps.Restricts.left h₁ z).comp (.right hX _)

end

/-- The fields on a disjoint union with given boundary values are the pairs of fields with given
boundary values. -/
theorem exists_equiv_boundary {X Y Z : Manifold (k + 1)} {i : X → Z} {j : Y → Z}
    (h : Manifold.IsSum i j) {i' : X.boundary → Z.boundary} {j' : Y.boundary → Z.boundary}
    (h' : Manifold.IsSum i' j') (hi : Z.incl ∘ i' = i ∘ X.incl) (hj : Z.incl ∘ j' = j ∘ Y.incl)
    (c : F.Field X.boundary) (d : F.Field Y.boundary) :
    ∃ e : {z // F.bd z = (F.sum h').symm (c, d)} ≃ {x // F.bd x = c} × {y // F.bd y = d},
      ∀ z, ((e z).1.1, (e z).2.1) = F.sum h z.1 := by
  refine ⟨((F.sum h).subtypeEquiv fun z => ?_).trans (Equiv.subtypeProdEquivProd
    (p := fun x => F.bd x = c) (q := fun y => F.bd y = d)), fun z => rfl⟩
  rw [Equiv.eq_symm_apply, F.sum_bd h h' hi hj]
  exact Prod.mk_inj

/-- Product fields are compatible with disjoint unions. -/
theorem sum_product {l : ℕ} {Y Y₁ Y₂ : Manifold k} {i : Y₁ → Y} {j : Y₂ → Y}
    (h : Manifold.IsSum i j) {E E₁ E₂ : Manifold l} {i' : E₁ → E} {j' : E₂ → E}
    (h' : Manifold.IsSum i' j') {π : E → Y} {π₁ : E₁ → Y₁} {π₂ : E₂ → Y₂} {hπ : IsProduct π}
    {h₁ : IsProduct π₁} {h₂ : IsProduct π₂} (hi : π ∘ i' = i ∘ π₁) (hj : π ∘ j' = j ∘ π₂)
    {y : F.Field Y} {x : F.Field E} {x₁ x₂} (hx : x ∈ F.product hπ y)
    (hx₁ : x₁ ∈ F.product h₁ (F.sum h y).1) (hx₂ : x₂ ∈ F.product h₂ (F.sum h y).2) :
    F.sum h' x = (x₁, x₂) :=
  (F.sum_eq_iff h').2 ⟨F.restricts_product h'.isPL_left hi hx (.left h y) hx₁,
    F.restricts_product h'.isPL_right hj hx (.right h y) hx₂⟩

/-- On the sides `∂Y × I` of `Y × I`, a product field is the product of the boundary value. -/
theorem restricts_bd_product {l : ℕ} {Y : Manifold (k + 1)} {E : Manifold (l + 1)} {π : E → Y}
    {hπ : IsProduct π} {D : Manifold l} {δ : D → Y.boundary} {hδ : IsProduct δ}
    {s : D → E.boundary} (hs : IsPL s) (h : π ∘ E.incl ∘ s = Y.incl ∘ δ) {y : F.Field Y}
    {x : F.Field E} (hx : x ∈ F.product hπ y) {d} (hd : d ∈ F.product hδ (F.bd y)) :
    F.Restricts s (F.bd x) d :=
  (F.restricts_incl_comp_iff hs).1
    (F.restricts_product (E.isPL_incl.comp hs) h hx (.boundary y) hd)

end PLBlob.FieldFunctors

end
