import Canon.Other.Proofs.Category.SplitGrothendieckGroup
import Canon.Other.Proofs.Lemmas.Category.SummandOfSum
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Exactness of split Grothendieck groups at a class of objects

In an idempotent complete additive category let `s` be a class of objects. If two objects become
isomorphic when the maps through `s` are neglected, then their classes differ by classes of
summands of sums of objects of `s`: the mutual inverses extend to a split epimorphism onto one of
them from the sum of the other and finitely many objects of `s`, and its kernel is such a summand.
So no idempotent has to be lifted.

## Main definitions

* `Canon.IsSumThrough`: a map is a finite sum of maps through objects of the class.

## Main statements

* `Canon.SplitK0.of_sub_of_mem_closure`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The map `f` is a finite sum of maps through objects of `s`. For an identity this is
`IsSummandOfSum`. -/
def IsSumThrough (s : C → Prop) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Z : ι → C) (u : ∀ i, X ⟶ Z i) (v : ∀ i, Z i ⟶ Y),
    (∀ i, s (Z i)) ∧ ∑ i, u i ≫ v i = f

namespace IsSumThrough

variable {s : C → Prop} {W X Y : C} {f g : X ⟶ Y}

lemma add (hf : IsSumThrough s f) (hg : IsSumThrough s g) : IsSumThrough s (f + g) := by
  obtain ⟨ι, _, Z, u, v, hZ, rfl⟩ := hf
  obtain ⟨κ, _, Z', u', v', hZ', rfl⟩ := hg
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim Z Z',
      fun i => match i with | .inl i => u i | .inr i => u' i,
    fun i => match i with | .inl i => v i | .inr i => v' i, Sum.rec hZ hZ', by simp⟩

lemma comp_left (h : IsSumThrough s f) (a : W ⟶ X) : IsSumThrough s (a ≫ f) := by
  obtain ⟨ι, _, Z, u, v, hZ, rfl⟩ := h
  exact ⟨ι, inferInstance, Z, fun i => a ≫ u i, v, hZ, by simp [Preadditive.comp_sum]⟩

lemma comp_right (h : IsSumThrough s f) (b : Y ⟶ W) : IsSumThrough s (f ≫ b) := by
  obtain ⟨ι, _, Z, u, v, hZ, rfl⟩ := h
  exact ⟨ι, inferInstance, Z, u, fun i => v i ≫ b, hZ, by simp [Preadditive.sum_comp]⟩

/-- A map through a summand of a sum of objects of the class is a sum of maps through them. -/
lemma of_factor {M : C} (hM : IsSummandOfSum s M) (a : X ⟶ M) (b : M ⟶ Y) :
    IsSumThrough s (a ≫ b) := by
  have h : IsSumThrough s (𝟙 M) := hM
  simpa using (h.comp_left a).comp_right b

end IsSumThrough

namespace SplitK0

variable [HasFiniteBiproducts C] [IsIdempotentComplete C]

/-- If `f : X ⟶ Y` and `g : Y ⟶ X` are inverse to each other up to sums of maps through objects
of `s`, then `[X] - [Y]` lies in the subgroup of the classes of summands of sums of objects
of `s`. -/
theorem of_sub_of_mem_closure {s : C → Prop} {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : IsSumThrough s (𝟙 X - f ≫ g)) (hgf : IsSumThrough s (𝟙 Y - g ≫ f)) :
    of X - of Y ∈ AddSubgroup.closure {z | ∃ M : C, IsSummandOfSum s M ∧ of M = z} := by
  have := hasBinaryBiproducts_of_finite_biproducts C
  obtain ⟨ι, _, Z, a, b, hZ, hab⟩ := hgf
  have hE : IsSummandOfSum s (⨁ Z) :=
    ⟨ι, inferInstance, Z, biproduct.π Z, biproduct.ι Z, hZ, biproduct.total⟩
  let π : X ⊞ ⨁ Z ⟶ Y := biprod.desc f (biproduct.desc b)
  let σ : Y ⟶ X ⊞ ⨁ Z := biprod.lift g (biproduct.lift a)
  have hσπ : σ ≫ π = 𝟙 Y := by
    simp [σ, π, biprod.lift_desc, biproduct.lift_desc, hab]
  obtain ⟨K, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split (X ⊞ ⨁ Z) (𝟙 _ - π ≫ σ)
    (by simp [reassoc_of% hσπ])
  have hiπ : i ≫ π = 0 := by
    calc i ≫ π = (i ≫ q) ≫ i ≫ π := by rw [hiq, Category.id_comp]
      _ = i ≫ (𝟙 _ - π ≫ σ) ≫ π := by rw [← hqi]; simp only [Category.assoc]
      _ = 0 := by simp [hσπ]
  have hσq : σ ≫ q = 0 := by
    calc σ ≫ q = σ ≫ q ≫ i ≫ q := by rw [hiq, Category.comp_id]
      _ = σ ≫ (𝟙 _ - π ≫ σ) ≫ q := by rw [← hqi]; simp only [Category.assoc]
      _ = 0 := by simp [reassoc_of% hσπ]
  have hK : IsSummandOfSum s K := by
    have key : IsSumThrough s (𝟙 _ - π ≫ σ) := by
      have e : 𝟙 _ - π ≫ σ = biprod.fst ≫ (𝟙 X - f ≫ g) ≫ biprod.inl +
          (biprod.fst ≫ (-f ≫ biproduct.lift a)) ≫ biprod.inr +
            biprod.snd ≫ (biprod.inr ≫ (𝟙 _ - π ≫ σ)) := by
        conv_lhs => rw [← Category.id_comp (𝟙 _ - π ≫ σ), ← biprod.total, Preadditive.add_comp]
        simp [π, σ]
        ext <;> simp
      rw [e]
      exact (((hfg.comp_right _).comp_left _).add (IsSumThrough.of_factor hE _ _)).add
        (IsSumThrough.of_factor hE _ _)
    have hid : 𝟙 K = i ≫ (𝟙 _ - π ≫ σ) ≫ q := by
      rw [← hqi]; simp [hiq]
    show IsSumThrough s (𝟙 K)
    rw [hid]
    exact (key.comp_right q).comp_left i
  let w : BinaryBicone Y K :=
    { pt := X ⊞ ⨁ Z, fst := π, snd := q, inl := σ, inr := i
      inl_fst := hσπ, inl_snd := hσq, inr_fst := hiπ, inr_snd := hiq }
  have hw := of_bicone w (isBinaryBilimitOfTotal w (by
    show π ≫ σ + q ≫ i = 𝟙 _
    rw [hqi, add_sub_cancel]))
  have hw' : of X + of (⨁ Z) = of Y + of K := (of_biprod X (⨁ Z)).symm.trans hw
  have e : of X - of Y = of K - of (⨁ Z) := by
    rw [eq_sub_iff_add_eq.2 hw']; abel
  rw [e]
  exact sub_mem (AddSubgroup.subset_closure ⟨K, hK, rfl⟩)
    (AddSubgroup.subset_closure ⟨_, hE, rfl⟩)

end SplitK0

end Canon
