import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Fintype.BigOperators

/-!
# Direct summands of finite sums of given objects

An object of a preadditive category is a direct summand of a finite sum of objects of a class when
its identity is a finite sum of maps through objects of the class. This needs no biproducts and is
transitive.

## Main statements

* `Canon.IsSummandOfSum.trans`: the condition is transitive.
* `Canon.IsSummandOfSum.map`: additive functors preserve it.
* `Canon.IsSummandOfSum.map₂`: so do operations that are biadditive on morphisms.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The identity of `M` is a finite sum of maps through objects of `s`: in an idempotent complete
additive category, `M` is a direct summand of a finite direct sum of objects of `s`. -/
def IsSummandOfSum (s : C → Prop) (M : C) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → C) (u : ∀ i, M ⟶ Y i) (v : ∀ i, Y i ⟶ M),
    (∀ i, s (Y i)) ∧ ∑ i, u i ≫ v i = 𝟙 M

namespace IsSummandOfSum

variable {s t : C → Prop} {M : C}

/-- An object of the class is a summand. -/
lemma of_mem (h : s M) : IsSummandOfSum s M :=
  ⟨Unit, inferInstance, fun _ => M, fun _ => 𝟙 M, fun _ => 𝟙 M, fun _ => h, by simp⟩

/-- An object isomorphic to an object of the class is a summand. -/
lemma of_iso {N : C} (e : M ≅ N) (h : s N) : IsSummandOfSum s M :=
  ⟨Unit, inferInstance, fun _ => N, fun _ => e.hom, fun _ => e.inv, fun _ => h, by simp⟩

/-- Maps indexed by a finite set that add up to the identity make a summand. -/
lemma of_finset {κ : Type} (r : Finset κ) {Y : κ → C} (u : ∀ i, M ⟶ Y i) (v : ∀ i, Y i ⟶ M)
    (hY : ∀ i ∈ r, s (Y i)) (h : ∑ i ∈ r, u i ≫ v i = 𝟙 M) : IsSummandOfSum s M :=
  ⟨r, inferInstance, fun i => Y i, fun i => u i, fun i => v i, fun i => hY i i.2,
    (Finset.sum_coe_sort r fun i => u i ≫ v i).trans h⟩

/-- The condition is transitive. -/
lemma trans (h : IsSummandOfSum s M) (h' : ∀ N, s N → IsSummandOfSum t N) :
    IsSummandOfSum t M := by
  obtain ⟨ι, _, Y, u, v, hY, hsum⟩ := h
  choose κ hκ Z u' v' hZ hsum' using fun i => h' (Y i) (hY i)
  let := hκ
  refine ⟨Σ i, κ i, inferInstance, fun p => Z p.1 p.2, fun p => u p.1 ≫ u' p.1 p.2,
    fun p => v' p.1 p.2 ≫ v p.1, fun p => hZ p.1 p.2, ?_⟩
  rw [Fintype.sum_sigma]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc (u' i _), ← Preadditive.sum_comp, hsum', Category.id_comp]

/-- The condition grows with the class. -/
lemma mono (h : IsSummandOfSum s M) (h' : ∀ N, s N → t N) : IsSummandOfSum t M :=
  h.trans fun N hN => of_mem (h' N hN)

/-- An additive functor preserves the condition. -/
lemma map {D : Type*} [Category D] [Preadditive D] {t : D → Prop} (F : C ⥤ D) [F.Additive]
    (h : IsSummandOfSum s M) (h' : ∀ N, s N → t (F.obj N)) : IsSummandOfSum t (F.obj M) := by
  obtain ⟨ι, _, Y, u, v, hY, hsum⟩ := h
  exact ⟨ι, inferInstance, fun i => F.obj (Y i), fun i => F.map (u i), fun i => F.map (v i),
    fun i => h' _ (hY i), by simp only [← F.map_comp, ← F.map_sum, hsum, F.map_id]⟩

/-- An operation on pairs of morphisms that is biadditive and functorial preserves the
condition. -/
lemma map₂ {A D : Type*} [Category A] [Preadditive A] [Category D] [Preadditive D]
    {t : A → Prop} {r : D → Prop} (obj : C → A → D)
    (hom : ∀ {M M' : C} {N N' : A}, (M ⟶ M') → (N ⟶ N') → (obj M N ⟶ obj M' N'))
    (hom_id : ∀ M N, hom (𝟙 M) (𝟙 N) = 𝟙 (obj M N))
    (hom_comp : ∀ {M M' M'' : C} {N N' N'' : A} (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N')
      (g' : N' ⟶ N''), hom (f ≫ f') (g ≫ g') = hom f g ≫ hom f' g')
    (hom_add_left : ∀ {M M' : C} {N N' : A} (f f' : M ⟶ M') (g : N ⟶ N'),
      hom (f + f') g = hom f g + hom f' g)
    (hom_add_right : ∀ {M M' : C} {N N' : A} (f : M ⟶ M') (g g' : N ⟶ N'),
      hom f (g + g') = hom f g + hom f g')
    {N : A} (hM : IsSummandOfSum s M) (hN : IsSummandOfSum t N)
    (h' : ∀ X Y, s X → t Y → r (obj X Y)) : IsSummandOfSum r (obj M N) := by
  obtain ⟨ι, _, X, u, v, hX, hsum⟩ := hM
  obtain ⟨κ, _, Y, u', v', hY, hsum'⟩ := hN
  refine ⟨ι × κ, inferInstance, fun p => obj (X p.1) (Y p.2), fun p => hom (u p.1) (u' p.2),
    fun p => hom (v p.1) (v' p.2), fun p => h' _ _ (hX p.1) (hY p.2), ?_⟩
  let φ : ∀ j, (M ⟶ M) →+ (obj M N ⟶ obj M N) := fun j =>
    AddMonoidHom.mk' (fun f => hom f (u' j ≫ v' j)) fun f f' => hom_add_left f f' _
  let ψ : (N ⟶ N) →+ (obj M N ⟶ obj M N) :=
    AddMonoidHom.mk' (fun g => hom (𝟙 M) g) fun g g' => hom_add_right _ g g'
  calc ∑ p : ι × κ, hom (u p.1) (u' p.2) ≫ hom (v p.1) (v' p.2)
      = ∑ j, ∑ i, φ j (u i ≫ v i) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          (hom_comp _ _ _ _).symm
    _ = ∑ j, ψ (u' j ≫ v' j) := Finset.sum_congr rfl fun j _ => by
        rw [← map_sum, hsum]; rfl
    _ = 𝟙 (obj M N) := by rw [← map_sum, hsum']; exact hom_id M N

end IsSummandOfSum

end Canon
