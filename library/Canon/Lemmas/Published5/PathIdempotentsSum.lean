/-
Path idempotents of a direct sum of copies of the unit object.
-/
import Canon.Lemmas.Published5.HeckeTower
import Mathlib.Combinatorics.Quiver.SingleObj

/-!
# Path idempotents of a direct sum of copies of the unit object

Let the object `X` of a linear monoidal category be the direct sum of copies of the unit object, one
for each element `i` of a finite set, and let the unit object have only scalar endomorphisms. The
graph with one vertex and one arrow for each `i` describes the tensor powers of `X`: a path with `m`
arrows is a sequence of `m` elements of the set, and it belongs to a summand of `X^{⊗m}`.

* `Published5.KazhdanWenzl.exists_pathIdempotents_of_sum`: `X` has a system of path idempotents for
  this graph.
-/

namespace Published5.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep FrobeniusSchur Quiver

universe w v u

namespace SumOfUnits

section Vectors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} {ι : Type*}
  (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C))

/-- The morphism from the unit object to a tensor power of `X` that belongs to a path. -/
def vec : ∀ {x : SingleObj ι} (t : Path (SingleObj.star ι) x) {m : ℕ},
    t.length = m → (𝟙_ C ⟶ tensorPow X m)
  | _, .nil, 0, _ => 𝟙 _
  | _, .cons t i, m + 1, h =>
    (λ_ (𝟙_ C)).inv ≫ (vec t (Nat.succ.inj h) ⊗ₘ a i) ≫ (tensorPowShift X m).hom

/-- The morphism from a tensor power of `X` to the unit object that belongs to a path. -/
def covec : ∀ {x : SingleObj ι} (t : Path (SingleObj.star ι) x) {m : ℕ},
    t.length = m → (tensorPow X m ⟶ 𝟙_ C)
  | _, .nil, 0, _ => 𝟙 _
  | _, .cons t i, m + 1, h =>
    (tensorPowShift X m).inv ≫ (covec t (Nat.succ.inj h) ⊗ₘ b i) ≫ (λ_ (𝟙_ C)).hom

/-- The idempotent of a path that is longer by one arrow. -/
theorem covec_comp_vec_cons {x y : SingleObj ι} (t : Path (SingleObj.star ι) x) (i : x ⟶ y) {m : ℕ}
    (ht : t.length = m) (h : (t.cons i).length = m + 1) :
    covec b (t.cons i) h ≫ vec a (t.cons i) h =
      (tensorPowShift X m).inv ≫ ((covec b t ht ≫ vec a t ht) ⊗ₘ (b i ≫ a i)) ≫
        (tensorPowShift X m).hom := by
  change ((tensorPowShift X m).inv ≫ (covec b t ht ⊗ₘ b i) ≫ (λ_ (𝟙_ C)).hom) ≫
    (λ_ (𝟙_ C)).inv ≫ (vec a t ht ⊗ₘ a i) ≫ (tensorPowShift X m).hom = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc]

/-- A vector and the covector of the same path. -/
theorem vec_comp_covec_self (h : ∀ i, a i ≫ b i = 𝟙 _) {x : SingleObj ι}
    (t : Path (SingleObj.star ι) x) {m : ℕ} (ht : t.length = m) :
    vec a t ht ≫ covec b t ht = 𝟙 (𝟙_ C) := by
  induction t generalizing m with
  | nil =>
    subst ht
    exact Category.comp_id _
  | @cons y z t i ih =>
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨t.length, ht.symm⟩
    change ((λ_ (𝟙_ C)).inv ≫ (vec a t _ ⊗ₘ a i) ≫ (tensorPowShift X m).hom) ≫
      (tensorPowShift X m).inv ≫ (covec b t _ ⊗ₘ b i) ≫ (λ_ (𝟙_ C)).hom = _
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc,
      ih (Nat.succ.inj ht), h i, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

/-- A vector and the covector of another path. -/
theorem vec_comp_covec_of_ne [Preadditive C] [MonoidalPreadditive C]
    (h0 : ∀ i j, i ≠ j → a i ≫ b j = 0) {x y : SingleObj ι} (s : Path (SingleObj.star ι) x)
    (t : Path (SingleObj.star ι) y) (hst : ¬ HEq s t) {m : ℕ} (hs : s.length = m)
    (ht : t.length = m) : vec a s hs ≫ covec b t ht = 0 := by
  induction s generalizing m y with
  | nil =>
    subst hs
    cases t with
    | nil => exact absurd HEq.rfl hst
    | cons t j => exact absurd ht (Nat.succ_ne_zero _)
  | @cons z z' s i ih =>
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨s.length, hs.symm⟩
    cases t with
    | nil => exact absurd ht.symm (Nat.succ_ne_zero _)
    | @cons y' _ t j =>
      obtain rfl : z = y' := SingleObj.ext
      obtain rfl : z' = y := SingleObj.ext
      change ((λ_ (𝟙_ C)).inv ≫ (vec a s _ ⊗ₘ a i) ≫ (tensorPowShift X m).hom) ≫
        (tensorPowShift X m).inv ≫ (covec b t _ ⊗ₘ b j) ≫ (λ_ (𝟙_ C)).hom = _
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc]
      by_cases hij : i = j
      · subst hij
        rw [ih t (fun h => hst (by rw [eq_of_heq h])) (Nat.succ.inj hs) (Nat.succ.inj ht),
          MonoidalPreadditive.zero_tensor]
        simp
      · rw [h0 i j hij, MonoidalPreadditive.tensor_zero]
        simp

end Vectors

end SumOfUnits

open SumOfUnits in
/-- **Path idempotents of a sum of copies of the unit object.** Let `X` be the direct sum of copies
of the unit object, one for each `i`, and let the unit object be simple, with only scalar
endomorphisms. Then `X` has a system of path idempotents for the graph with one vertex and one arrow
for each `i`. With an arrow `i` more, the idempotent of a path is multiplied by the projection onto
the summand `i` of the new factor. -/
theorem exists_pathIdempotents_of_sum {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] {X : C}
    (h1 : 𝟙 (𝟙_ C) ≠ 0) (hk : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C)) {ι : Type*} [Fintype ι]
    [∀ x : SingleObj ι, Fintype (Star x)] (a : ι → (𝟙_ C ⟶ X)) (b : ι → (X ⟶ 𝟙_ C))
    (h : ∀ i, a i ≫ b i = 𝟙 _) (h0 : ∀ i j, i ≠ j → a i ≫ b j = 0) (hab : ∑ i, b i ≫ a i = 𝟙 X) :
    ∃ P : PathIdempotents k X (SingleObj.star ι), ∀ {x y : SingleObj ι}
      (t : Path (SingleObj.star ι) x) (i : x ⟶ y) {m : ℕ} (ht : t.length = m),
        P.idem (t.cons i) (congrArg (· + 1) ht) =
          (tensorPowShift X m).inv ≫ (P.idem t ht ⊗ₘ (b i ≫ a i)) ≫ (tensorPowShift X m).hom := by
  refine ⟨{
    idem := fun t _ ht => covec b t ht ≫ vec a t ht
    idem_nil := Category.comp_id _
    addStrand_idem := fun {x} t m ht => ?_
    idem_comp_self := fun t m ht => ?_
    idem_ne_zero := fun t m ht h2 => h1 ?_
    idem_comp_of_ne := fun {x s t} hst m hs ht => ?_
    exists_eq_smul := fun t m ht f => ?_
    equivalent := fun {x} s t m hs ht => ?_
    idem_comp_comp_of_ne := fun hxy => absurd SingleObj.ext hxy }, fun t i m ht =>
      covec_comp_vec_cons a b t i ht _⟩
  · let e : ι ≃ Star x := ⟨fun i => ⟨x, i⟩, fun p => p.2, fun _ => rfl, fun p => by
      obtain ⟨y, i⟩ := p
      obtain rfl : x = y := SingleObj.ext
      rfl⟩
    have key : ∀ {P Q : C} (s : P ⊗ X ≅ Q) (f : P ⟶ P),
        s.inv ≫ f ▷ X ≫ s.hom = ∑ i, s.inv ≫ (f ⊗ₘ (b i ≫ a i)) ≫ s.hom := by
      intro P Q s f
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← tensor_sum, hab, tensorHom_id]
    refine (key (tensorPowShift X m) (covec b t ht ≫ vec a t ht)).trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (e.sum_comp _)
    exact (covec_comp_vec_cons a b t _ ht _).symm
  · rw [Category.assoc, ← Category.assoc (vec a t ht), vec_comp_covec_self a b h, Category.id_comp]
  · have h3 := congrArg (fun f => vec a t ht ≫ f ≫ covec b t ht) h2
    simpa only [Category.assoc, vec_comp_covec_self a b h, Category.comp_id, Limits.zero_comp,
      Limits.comp_zero] using h3
  · rw [Category.assoc, ← Category.assoc (vec a s hs),
      vec_comp_covec_of_ne a b h0 s t (fun h => hst (eq_of_heq h)), Limits.zero_comp,
      Limits.comp_zero]
  · obtain ⟨c, hc⟩ := hk (vec a t ht ≫ f ≫ covec b t ht)
    refine ⟨c, ?_⟩
    have h2 : (covec b t ht ≫ vec a t ht) ≫ f ≫ covec b t ht ≫ vec a t ht =
        covec b t ht ≫ (vec a t ht ≫ f ≫ covec b t ht) ≫ vec a t ht := by
      simp only [Category.assoc]
    rw [h2, hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  · refine ⟨covec b s hs ≫ vec a t ht, covec b t ht ≫ vec a s hs, ?_, ?_⟩
    · rw [Category.assoc, ← Category.assoc (vec a t ht), vec_comp_covec_self a b h,
        Category.id_comp]
    · rw [Category.assoc, ← Category.assoc (vec a s hs), vec_comp_covec_self a b h,
        Category.id_comp]

end Published5.KazhdanWenzl
