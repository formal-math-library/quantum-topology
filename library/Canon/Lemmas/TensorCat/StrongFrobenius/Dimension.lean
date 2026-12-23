/-
Normalised Frobenius–Perron dimensions on a module category: first properties.
-/
import Canon.TensorCat.StrongFrobenius
import Canon.Lemmas.TensorCat.StrongFrobenius.Core

/-!
# Normalised Frobenius–Perron dimensions on a module category

Let `d` be a function on the objects of a module category `M` over a fusion category `C` with
`TensorCat.IsNormalizedFPdim k C M d`.

* `IsNormalizedFPdim.intro`, `IsNormalizedFPdim.pos`, `IsNormalizedFPdim.add`,
  `IsNormalizedFPdim.actionObj`, `IsNormalizedFPdim.sum_sq`: the four clauses of the definition.
* `IsNormalizedFPdim.eq_of_iso`, `IsNormalizedFPdim.of_isZero`,
  `IsNormalizedFPdim.add_binaryBicone`: `d` takes the same value on isomorphic objects,
  vanishes on zero objects and is additive on binary direct sums.
* `IsNormalizedFPdim.nonneg`, `IsNormalizedFPdim.le_of_hom_ne_zero`: in a semisimple locally
  finite `M` the function `d` is not negative, and `d s ≤ d y` when the simple object `s` has a
  non-zero morphism to `y`.
* `IsNormalizedFPdim.sum_sq_eq`: the normalisation as a finite sum.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

namespace IsNormalizedFPdim

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [MonoidalLeftAction C M] {d : M → ℝ}

/-- A function with the four properties of a normalised Frobenius–Perron dimension is one. -/
theorem intro (pos : ∀ m : M, Simple m → 0 < d m)
    (add : ∀ (n : ℕ) (S : Fin n → M) (b : Bicone S), b.IsBilimit → d b.pt = ∑ i, d (S i))
    (actionObj : ∀ (X : C) (m : M), d (X ⊙ₗ m) = FPdim X * d m)
    (sum_sq : ∑ᶠ a : SimpleClass M, d a.out ^ 2 = FPdimCat k C) : IsNormalizedFPdim k C M d :=
  And.intro pos (And.intro add (And.intro actionObj sum_sq))

/-- A normalised Frobenius–Perron dimension is positive on simple objects. -/
theorem pos (h : IsNormalizedFPdim k C M d) (m : M) (hm : Simple m) : 0 < d m :=
  (And.left h) m hm

/-- A normalised Frobenius–Perron dimension is additive on finite direct sums. -/
theorem add (h : IsNormalizedFPdim k C M d) {n : ℕ} {S : Fin n → M} (b : Bicone S)
    (hb : b.IsBilimit) : d b.pt = ∑ i, d (S i) :=
  (And.left (And.right h)) n S b hb

/-- A normalised Frobenius–Perron dimension multiplies with the Frobenius–Perron dimension of
the acting object. -/
theorem actionObj (h : IsNormalizedFPdim k C M d) (X : C) (m : M) :
    d (X ⊙ₗ m) = FPdim X * d m :=
  (And.left (And.right (And.right h))) X m

/-- The squares of the values of a normalised Frobenius–Perron dimension at the simple
objects, one for each class, add up to the Frobenius–Perron dimension of the acting
category. -/
theorem sum_sq (h : IsNormalizedFPdim k C M d) :
    ∑ᶠ a : SimpleClass M, d a.out ^ 2 = FPdimCat k C :=
  And.right (And.right (And.right h))

/-- A normalised Frobenius–Perron dimension takes the same value on isomorphic objects. -/
theorem eq_of_iso (h : IsNormalizedFPdim k C M d) {m n : M} (e : m ≅ n) : d n = d m := by
  let b : Bicone (fun _ : Fin 1 => m) :=
    { pt := n
      π := fun _ => e.inv
      ι := fun _ => e.hom
      ι_π := fun i j => by
        have hij : i = j := Subsingleton.elim i j
        subst hij
        simp }
  have hb : b.IsBilimit := isBilimitOfTotal b (by simp [b])
  simpa [b] using h.add b hb

/-- A normalised Frobenius–Perron dimension vanishes on zero objects. -/
theorem of_isZero (h : IsNormalizedFPdim k C M d) {m : M} (hm : IsZero m) : d m = 0 := by
  let b : Bicone (fun i : Fin 0 => (i.elim0 : M)) :=
    { pt := m
      π := fun i => i.elim0
      ι := fun i => i.elim0
      ι_π := fun i => i.elim0 }
  have hb : b.IsBilimit := isBilimitOfTotal b (by
    simpa [b] using ((IsZero.iff_id_eq_zero m).1 hm).symm)
  simpa [b] using h.add b hb

/-- A normalised Frobenius–Perron dimension is additive on binary direct sums. -/
theorem add_binaryBicone (h : IsNormalizedFPdim k C M d) {p q : M} (b : BinaryBicone p q)
    (hb : b.IsBilimit) : d b.pt = d p + d q := by
  obtain ⟨c, hc, ⟨hc'⟩⟩ := exists_bicone_fin_two_of_binaryBicone b hb
  rw [← hc, h.add c hc', Fin.sum_univ_two]
  rfl

variable (k) in
/-- In a semisimple locally finite module category a normalised Frobenius–Perron dimension is
not negative. -/
theorem nonneg [Linear k M] [IsLocallyFinite k M] [IsSemisimple M]
    (h : IsNormalizedFPdim k C M d) (m : M) : 0 ≤ d m := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k m
  rw [← h.eq_of_iso e, h.add b hb]
  exact Finset.sum_nonneg fun i _ => (h.pos (S i) (hS i)).le

variable (k) in
/-- In a semisimple locally finite module category, if a simple object `s` has a non-zero
morphism to an object `y`, then `d s ≤ d y` for a normalised Frobenius–Perron dimension `d`:
the object `s` is isomorphic to one of the simple summands of `y`. -/
theorem le_of_hom_ne_zero [Linear k M] [IsLocallyFinite k M] [IsSemisimple M]
    (h : IsNormalizedFPdim k C M d) {s y : M} [Simple s] (f : s ⟶ y) (hf : f ≠ 0) :
    d s ≤ d y := by
  obtain ⟨n, S, b, i, hS, ⟨hb⟩, ⟨e⟩, ⟨ei⟩⟩ := exists_bicone_simple_of_hom_ne_zero k f hf
  rw [← h.eq_of_iso e, h.add b hb, ← h.eq_of_iso ei]
  exact Finset.single_le_sum (fun j _ => (h.pos (S j) (hS j)).le) (Finset.mem_univ i)

/-- The normalisation of a normalised Frobenius–Perron dimension, as a sum over the finitely
many classes of simple objects. -/
theorem sum_sq_eq [Fintype (SimpleClass M)] (h : IsNormalizedFPdim k C M d) :
    ∑ a : SimpleClass M, d a.out ^ 2 = FPdimCat k C := by
  rw [← h.sum_sq, finsum_eq_sum_of_fintype]

end IsNormalizedFPdim

end TensorCat
