import Canon.Lemmas.SatakeTheory.Existence.SimpleTransformations
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Natural products on a semisimple monoidal category

A natural family of maps from the values of a functor of two variables to those of a functor at
tensor products is given by its composites with maps to simple objects, for simple arguments.
Families of maps in three variables agree from some level on as soon as they do so for simple
arguments.

## Main results

* `SatakeTheory.existsUnique_hom_of_simple`: maps to a value.
* `SatakeTheory.existsUnique_product_of_simple`: natural products.
* `SatakeTheory.exists_forall_eq_of_simple`: associativity from some level on.
* `SatakeTheory.exists_forall_eq_zero_of_simple`: injectivity from some level on.
-/

universe w v u v' u'

open CategoryTheory TensorCat MonoidalCategory

namespace SatakeTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'}
  [Category.{v'} D] [Preadditive D] {Q : C ⥤ D} [Q.Additive]

omit k [Field k] in
/-- Maps to a value are seen by the values of projections whose sum is the identity. -/
theorem eq_of_comp_map_sum {X : C} {Y : D} {J : Type*} [Fintype J] {Z : J → C} {p : ∀ j, X ⟶ Z j}
    {i : ∀ j, Z j ⟶ X} (h : ∑ j, p j ≫ i j = 𝟙 X) {f g : Y ⟶ Q.obj X}
    (hfg : ∀ j, f ≫ Q.map (p j) = g ≫ Q.map (p j)) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← Q.map_id, ← h, Q.map_sum,
    Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Q.map_comp, reassoc_of% hfg]

variable [IsAlgClosed k] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]

omit [IsAlgClosed k] in
include k in
/-- Maps to a value are seen by the values of maps to simple objects. -/
theorem eq_of_comp_map_simple {X : C} {Y : D} {f g : Y ⟶ Q.obj X}
    (h : ∀ (c : SimpleClass C) (p : X ⟶ c.out), f ≫ Q.map p = g ≫ Q.map p) : f = g := by
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  obtain ⟨d⟩ := nonempty_decomposition_out k X
  exact eq_of_comp_map_sum d.total fun _ => h _ _

/-- **Maps to a value** are given by their composites with the values of maps to simple objects. -/
theorem existsUnique_hom_of_simple {X : C} {Y : D}
    (Φ : ∀ c : SimpleClass C, (X ⟶ c.out) →+ (Y ⟶ Q.obj c.out))
    (hΦ : ∀ c p (r : k), Φ c (r • p) = Φ c p ≫ Q.map (r • 𝟙 c.out)) :
    ∃! μ : Y ⟶ Q.obj X, ∀ c (p : X ⟶ c.out), μ ≫ Q.map p = Φ c p := by
  have hfin := IsLocallyFinite.finite_hom (k := k) (C := C)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have h {a c : SimpleClass C} (p : X ⟶ a.out) (f : a.out ⟶ c.out) :
      Φ a p ≫ Q.map f = Φ c (p ≫ f) := by
    by_cases h : a = c
    · subst h
      obtain ⟨r, rfl⟩ := endomorphism_simple_eq_smul_id k f
      simp [hΦ]
    · simp [SimpleClass.homOrthogonal_out.eq_zero h f]
  obtain ⟨d⟩ := nonempty_decomposition_out k X
  have h' (c) (p : X ⟶ c.out) : (∑ j, Φ _ (d.π j) ≫ Q.map (d.ι j)) ≫ Q.map p = Φ c p := by
    simp only [Preadditive.sum_comp, Category.assoc, ← Q.map_comp, h]
    rw [← map_sum]
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, d.total, Category.id_comp]
  exact ⟨_, h', fun μ hμ => eq_of_comp_map_sum d.total fun j => (hμ _ _).trans (h' _ _).symm⟩

variable [MonoidalCategory C] [MonoidalPreadditive C]

omit k [Field k] [IsAlgClosed k] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] in
theorem additive_tensorValue :
    (curriedTensor C ⋙ (Functor.whiskeringRight C C D).obj Q).Additive where
  map_add := by
    intros
    ext
    simp

/-- **Natural products are given on simple objects.** -/
theorem existsUnique_product_of_simple [MonoidalLinear k C] {B : C ⥤ C ⥤ D} [B.Additive]
    [∀ A, (B.obj A).Additive] (Φ : ∀ a b c : SimpleClass C,
      (a.out ⊗ b.out ⟶ c.out) →+ ((B.obj a.out).obj b.out ⟶ Q.obj c.out))
    (hΦ : ∀ a b c p (r : k), Φ a b c (r • p) = Φ a b c p ≫ Q.map (r • 𝟙 c.out))
    (hB : ∀ a b c p (r : k), (B.map (r • 𝟙 a.out)).app b.out ≫ Φ a b c p = Φ a b c (r • p))
    (hB' : ∀ a b c p (r : k), (B.obj a.out).map (r • 𝟙 b.out) ≫ Φ a b c p = Φ a b c (r • p)) :
    ∃! μ : B ⟶ curriedTensor C ⋙ (Functor.whiskeringRight C C D).obj Q,
      ∀ a b c (p : a.out ⊗ b.out ⟶ c.out), (μ.app a.out).app b.out ≫ Q.map p = Φ a b c p := by
  choose μ hμ hμ' using fun a b => existsUnique_hom_of_simple k (Φ a b) (hΦ a b)
  have key {a b : SimpleClass C} {f : (B.obj a.out).obj b.out ⟶ (B.obj a.out).obj b.out} {r : k}
      (hf : ∀ c p, f ≫ Φ a b c p = Φ a b c (r • p)) :
      f ≫ μ a b = μ a b ≫ Q.map (r • 𝟙 (a.out ⊗ b.out)) :=
    eq_of_comp_map_simple k fun c p => by
      rw [Category.assoc, Category.assoc, hμ, hf, ← Q.map_comp, Linear.smul_comp,
        Category.id_comp, hμ]
  choose η hη hη' using fun a : SimpleClass C => existsUnique_natTrans_of_simple (k := k)
    (F := B.obj a.out) (G := (curriedTensor C).obj a.out ⋙ Q) (μ a) fun b r =>
      (key fun c p => hB' a b c p r).trans (congrArg (μ a b ≫ Q.map ·) (by simp))
  have := additive_tensorValue (C := C) (Q := Q)
  obtain ⟨θ, hθ, hθ'⟩ := existsUnique_natTrans_of_simple (k := k) (F := B)
    (G := curriedTensor C ⋙ (Functor.whiskeringRight C C D).obj Q) η fun a r =>
      Ocneanu.natTrans_ext_of_app_out k fun b => by
        have h := (key fun c p => hB a b c p r).trans (congrArg (μ a b ≫ Q.map ·)
          (show r • 𝟙 (a.out ⊗ b.out) = (r • 𝟙 a.out) ▷ b.out by simp))
        rw [← hη] at h
        exact h
  exact ⟨θ, fun a b c p => by rw [hθ, hη, hμ], fun θ₁ h => hθ' θ₁ fun a => hη' a _ fun b =>
    hμ' a b _ (h a b)⟩

omit [IsAlgClosed k] in
include k in
/-- **Associativity from some level on**: natural families of maps in three variables agree from
some level on when they do so, after maps to simple objects, for simple arguments. -/
theorem exists_forall_eq_of_simple {L : Type*} {W : ℕ → Set L} (hW : Antitone W) {T : C → C → C → D}
    {μ ν : L → ∀ X Y Z, T X Y Z ⟶ Q.obj ((X ⊗ Y) ⊗ Z)}
    (hnat : ∀ {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
      ∃ t : T X Y Z ⟶ T X' Y' Z', ∀ l, t ≫ μ l X' Y' Z' = μ l X Y Z ≫ Q.map ((f ⊗ₘ g) ⊗ₘ h) ∧
        t ≫ ν l X' Y' Z' = ν l X Y Z ≫ Q.map ((f ⊗ₘ g) ⊗ₘ h))
    (h : ∀ (a b c d : SimpleClass C) {J J' : Type} [Fintype J] [Fintype J'] (m : J → SimpleClass C)
      (p : ∀ j, a.out ⊗ b.out ⟶ (m j).out) (q : ∀ j, (m j).out ⊗ c.out ⟶ d.out)
      (m' : J' → SimpleClass C) (p' : ∀ j, b.out ⊗ c.out ⟶ (m' j).out)
      (q' : ∀ j, a.out ⊗ (m' j).out ⟶ d.out),
      ∑ j, p j ▷ c.out ≫ q j = (α_ _ _ _).hom ≫ ∑ j, a.out ◁ p' j ≫ q' j →
        ∃ n, ∀ l ∈ W n, ∑ j, μ l a.out b.out c.out ≫ Q.map (p j ▷ c.out ≫ q j) =
          ∑ j, ν l a.out b.out c.out ≫ Q.map ((α_ _ _ _).hom ≫ a.out ◁ p' j ≫ q' j))
    (X Y Z : C) : ∃ n, ∀ l ∈ W n, μ l X Y Z = ν l X Y Z := by
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have key (a b c : SimpleClass C) :
      ∃ n, ∀ l ∈ W n, μ l a.out b.out c.out = ν l a.out b.out c.out := by
    obtain ⟨d⟩ := nonempty_decomposition_out k ((a.out ⊗ b.out) ⊗ c.out)
    obtain ⟨d₁⟩ := nonempty_decomposition_out k (a.out ⊗ b.out)
    obtain ⟨d₂⟩ := nonempty_decomposition_out k (b.out ⊗ c.out)
    have h₁ (x) : ∑ j, d₁.π j ▷ c.out ≫ d₁.ι j ▷ c.out ≫ d.π x = d.π x := by
      simp only [← comp_whiskerRight_assoc]
      rw [← Preadditive.sum_comp, ← sum_whiskerRight, d₁.total, id_whiskerRight, Category.id_comp]
    have h₂ (x) : (α_ _ _ _).hom ≫ ∑ j, a.out ◁ d₂.π j ≫ a.out ◁ d₂.ι j ≫ (α_ _ _ _).inv ≫ d.π x =
        d.π x := by
      simp only [← whiskerLeft_comp_assoc]
      rw [← Preadditive.sum_comp, ← whiskerLeft_sum, d₂.total, whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc]
    choose n hn using fun x => h a b c (d.idx x) d₁.idx d₁.π (fun j => d₁.ι j ▷ c.out ≫ d.π x)
      d₂.idx d₂.π (fun j => a.out ◁ d₂.ι j ≫ (α_ _ _ _).inv ≫ d.π x) ((h₁ x).trans (h₂ x).symm)
    refine ⟨Finset.univ.sup n, fun l hl => eq_of_comp_map_sum d.total fun x => ?_⟩
    have h₃ := hn x l (hW (Finset.le_sup (Finset.mem_univ x)) hl)
    rwa [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Q.map_sum, ← Q.map_sum,
      ← Preadditive.comp_sum, h₁, h₂] at h₃
  obtain ⟨d₁⟩ := nonempty_decomposition_out k X
  obtain ⟨d₂⟩ := nonempty_decomposition_out k Y
  obtain ⟨d₃⟩ := nonempty_decomposition_out k Z
  choose n hn using fun j : Fin d₁.n × Fin d₂.n × Fin d₃.n =>
    key (d₁.idx j.1) (d₂.idx j.2.1) (d₃.idx j.2.2)
  refine ⟨Finset.univ.sup n, fun l hl => eq_of_comp_map_sum (J := Fin d₁.n × Fin d₂.n × Fin d₃.n)
    (p := fun j => (d₁.π j.1 ⊗ₘ d₂.π j.2.1) ⊗ₘ d₃.π j.2.2)
    (i := fun j => (d₁.ι j.1 ⊗ₘ d₂.ι j.2.1) ⊗ₘ d₃.ι j.2.2) ?_ fun j => ?_⟩
  · simp only [tensorHom_comp_tensorHom, Fintype.sum_prod_type, ← tensor_sum, d₃.total, d₂.total,
      ← sum_tensor, d₁.total, id_tensorHom_id]
  · obtain ⟨t, ht⟩ := hnat (d₁.π j.1) (d₂.π j.2.1) (d₃.π j.2.2)
    rw [← (ht l).1, ← (ht l).2, hn j l (hW (Finset.le_sup (Finset.mem_univ j)) hl)]

omit [IsAlgClosed k] in
include k in
/-- **Injectivity from some level on**: natural families of maps in two variables keep maps apart
from some level on when they do so for simple objects. -/
theorem exists_forall_eq_zero_of_simple {L : Type*} {W : ℕ → Set L} (hW : Antitone W)
    {T : C → C → D} {μ : L → ∀ X Y, T X Y ⟶ Q.obj (X ⊗ Y)}
    (hnat : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      ∃ t : T X Y ⟶ T X' Y', ∀ l, t ≫ μ l X' Y' = μ l X Y ≫ Q.map (f ⊗ₘ g))
    (h : ∀ a b c : SimpleClass C, ∃ n, ∀ l ∈ W n, ∀ p : a.out ⊗ b.out ⟶ c.out,
      μ l a.out b.out ≫ Q.map p = 0 → p = 0)
    (X Y : C) : ∃ n, ∀ l ∈ W n, ∀ {Z : C} (e : X ⊗ Y ⟶ Z), μ l X Y ≫ Q.map e = 0 → e = 0 := by
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have key (a b : SimpleClass C) : ∃ n, ∀ l ∈ W n, ∀ {Z : C} (e : a.out ⊗ b.out ⟶ Z),
      μ l a.out b.out ≫ Q.map e = 0 → e = 0 := by
    obtain ⟨d⟩ := nonempty_decomposition_out k (a.out ⊗ b.out)
    choose n hn using fun x => h a b (d.idx x)
    refine ⟨Finset.univ.sup n, fun l hl Z e he => eq_of_comp_map_simple k (Q := 𝟭 C) fun c p => ?_⟩
    have hp : μ l a.out b.out ≫ Q.map (e ≫ p) = 0 := by
      rw [Q.map_comp, reassoc_of% he, Limits.zero_comp]
    rw [Limits.zero_comp]
    by_cases hc : ∃ x, d.idx x = c
    · obtain ⟨x, rfl⟩ := hc
      exact hn x l (hW (Finset.le_sup (Finset.mem_univ x)) hl) _ hp
    · rw [Functor.id_map, ← Category.id_comp (e ≫ p), ← d.total, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun x _ => by
        rw [Category.assoc, SimpleClass.homOrthogonal_out.eq_zero (fun hx => hc ⟨x, hx⟩)
          (d.ι x ≫ e ≫ p), Limits.comp_zero]
  obtain ⟨d₁⟩ := nonempty_decomposition_out k X
  obtain ⟨d₂⟩ := nonempty_decomposition_out k Y
  choose n hn using fun j : Fin d₁.n × Fin d₂.n => key (d₁.idx j.1) (d₂.idx j.2)
  refine ⟨Finset.univ.sup n, fun l hl Z e he => ?_⟩
  have hj (j : Fin d₁.n × Fin d₂.n) : (d₁.ι j.1 ⊗ₘ d₂.ι j.2) ≫ e = 0 := by
    obtain ⟨t, ht⟩ := hnat (d₁.ι j.1) (d₂.ι j.2)
    refine hn j l (hW (Finset.le_sup (Finset.mem_univ j)) hl) _ ?_
    rw [Q.map_comp, ← reassoc_of% ht, he, Limits.comp_zero]
  have ht : ∑ j : Fin d₁.n × Fin d₂.n, (d₁.π j.1 ⊗ₘ d₂.π j.2) ≫ (d₁.ι j.1 ⊗ₘ d₂.ι j.2) =
      𝟙 (X ⊗ Y) := by
    simp only [tensorHom_comp_tensorHom, Fintype.sum_prod_type, ← tensor_sum, d₂.total,
      ← sum_tensor, d₁.total, id_tensorHom_id]
  rw [← Category.id_comp e, ← ht, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc, hj, Limits.comp_zero]

end SatakeTheory
