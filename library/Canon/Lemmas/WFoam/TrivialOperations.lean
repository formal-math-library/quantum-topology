/-
Algebraic structures with and without the operations that act as the identity.
-/
import Canon.WFoam.AlgStructure

/-!
# Operations that act as the identity

A signature may list operation symbols that act as the identity. Leaving them out changes neither
the powers of the augmentation ideal nor the morphisms of algebraic structures.

## Main definitions

* `AlgStructure.restrict O P`: the structure `O` with the operations in `P` alone.
* `AlgStructure.IsTrivialOp O β`: the operation `β` acts as the identity.

## Main results

* `AlgStructure.augPow_restrict_iff`: the powers of the augmentation ideal.
* `AlgStructure.isHom_restrict_iff`: the morphisms.
-/

universe u w x y

/-- The signature with the operation symbols in `P` alone. -/
def AlgSignature.restrict (S : AlgSignature.{u}) (P : Set S.Op) : AlgSignature.{u} :=
  .mk S.Kind P (fun β => S.dom β) fun β => S.cod β

namespace AlgStructure

variable {S : AlgSignature.{u}} (O : AlgStructure.{u, w} S)

/-- The algebraic structure with the operations in `P` alone. -/
def restrict (P : Set S.Op) : AlgStructure.{u, w} (S.restrict P) :=
  ⟨O.Obj, fun β => O.op β.1⟩

/-- The operation `β` **acts as the identity**: it has one input, which is its output. -/
def IsTrivialOp (β : S.Op) : Prop :=
  ∀ a, ∃ i : Fin (S.dom β).length, (∀ j, j = i) ∧ S.cod β = (S.dom β).get i ∧ O.op β a ≍ a i

variable {O} {k : Type x} [CommRing k] {P : Set S.Op}

/-- On formal combinations, too, an operation that acts as the identity returns its input, or one of
its inputs is a combination of no objects. -/
theorem IsTrivialOp.opLin {β : S.Op} (h : O.IsTrivialOp β)
    (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k) :
    O.opLin k β f = 0 ∨ ∃ i : Fin (S.dom β).length, (∀ j, j = i) ∧
      S.cod β = (S.dom β).get i ∧ O.opLin k β f ≍ f i := by
  rcases isEmpty_or_nonempty (∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i)) with he | ⟨⟨a⟩⟩
  · exact Or.inl (Finset.sum_eq_zero fun a _ => he.elim a)
  obtain ⟨i, hi, hc, -⟩ := h a
  have ho (b) : O.op β b ≍ b i := by
    obtain ⟨j, -, -, hj⟩ := h b
    rwa [hi j] at hj
  refine Or.inr ⟨i, hi, hc, ?_⟩
  have key : ∀ {t : S.Kind} (φ : (∀ l, O.Obj ((S.dom β).get l)) → O.Obj t),
      t = (S.dom β).get i → (∀ b, φ b ≍ b i) →
        (∑ b ∈ Fintype.piFinset fun l => (f l).support,
          (∏ l, f l (b l)) • Finsupp.single (φ b) (1 : k)) ≍ f i := by
    rintro _ φ rfl hφ
    obtain rfl : φ = fun b => b i := funext fun b => eq_of_heq (hφ b)
    let : Unique (Fin (S.dom β).length) := ⟨⟨i⟩, hi⟩
    refine heq_of_eq (Eq.trans ?_ (f i).sum_single)
    refine Finset.sum_bij' (fun b _ => b i) (fun x _ => uniqueElim x)
      (fun b hb => Fintype.mem_piFinset.1 hb i)
      (fun x hx => Fintype.mem_piFinset.2 (Unique.forall_iff.2 hx))
      (fun b _ => funext (Unique.forall_iff.2 rfl)) (fun x _ => rfl) fun b _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg _ (Fintype.prod_unique _)
  exact key _ hc ho

/-- Fewer operations give smaller powers of the augmentation ideal. -/
theorem AugPow.of_restrict {m : ℕ} {α : (S.restrict P).Kind} {f : (O.restrict P).Obj α →₀ k}
    (h : AugPow (O.restrict P) k m α f) : AugPow O k m α f := by
  induction h with
  | zero m α => exact .zero (O := O) m α
  | all α f => exact .all (O := O) α f
  | aug α f h => exact .aug (O := O) α f h
  | op β m f _ ih => exact .op (O := O) β.1 m f ih
  | add m α f g _ _ ihf ihg => exact .add (O := O) m α f g ihf ihg
  | smul m α c f _ ih => exact .smul (O := O) m α c f ih
  | anti m α f _ ih => exact .anti (O := O) m α f ih

/-- **The powers of the augmentation ideal do not need the operations that act as the identity.** -/
theorem augPow_restrict_iff (hP : ∀ β ∉ P, O.IsTrivialOp β) {m : ℕ} {α : S.Kind}
    {f : O.Obj α →₀ k} : AugPow (O.restrict P) k m α f ↔ AugPow O k m α f := by
  refine ⟨AugPow.of_restrict, fun h => ?_⟩
  induction h with
  | zero m α => exact .zero (O := O.restrict P) m α
  | all α f => exact .all (O := O.restrict P) α f
  | aug α f h => exact .aug (O := O.restrict P) α f h
  | op β m f _ ih =>
    by_cases hβ : β ∈ P
    · exact .op (O := O.restrict P) ⟨β, hβ⟩ m f ih
    rcases (hP β hβ).opLin f with e | ⟨i, hi, hc, e⟩
    · rw [e]
      exact .zero (O := O.restrict P) _ _
    let : Unique (Fin (S.dom β).length) := ⟨⟨i⟩, hi⟩
    rw [Fintype.sum_unique]
    have key : ∀ {t : S.Kind} (g : O.Obj t →₀ k), t = (S.dom β).get i → g ≍ f i →
        AugPow (O.restrict P) k (m i) t g := by
      rintro _ g rfl hg
      exact eq_of_heq hg ▸ ih i
    exact key _ hc e
  | add m α f g _ _ ihf ihg => exact .add (O := O.restrict P) m α f g ihf ihg
  | smul m α c f _ ih => exact .smul (O := O.restrict P) m α c f ih
  | anti m α f _ ih => exact .anti (O := O.restrict P) m α f ih

/-- **A map of algebraic structures commutes with the operations that act as the identity** as soon
as it commutes with the others. -/
theorem isHom_restrict_iff {O' : AlgStructure.{u, y} S} (hP : ∀ β ∉ P, O.IsTrivialOp β)
    (hP' : ∀ β ∉ P, O'.IsTrivialOp β) (Z : ∀ α, O.Obj α → O'.Obj α) :
    IsHom (O.restrict P) (O'.restrict P) Z ↔ IsHom O O' Z := by
  refine ⟨fun h β a => ?_, fun h β a => h β.1 a⟩
  by_cases hβ : β ∈ P
  · exact h ⟨β, hβ⟩ a
  obtain ⟨i, hi, hc, e⟩ := hP β hβ a
  obtain ⟨j, -, -, e'⟩ := hP' β hβ fun l => Z _ (a l)
  obtain rfl := hi j
  have key : ∀ {t : S.Kind} (x : O.Obj t), t = (S.dom β).get j → x ≍ a j → Z t x ≍ Z _ (a j) := by
    rintro _ x rfl hx
    rw [eq_of_heq hx]
  exact eq_of_heq ((key _ hc e).trans e'.symm)

end AlgStructure
