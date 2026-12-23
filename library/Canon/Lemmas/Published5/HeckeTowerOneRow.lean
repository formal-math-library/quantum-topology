/-
Hecke towers with at most one row.
-/
import Canon.Lemmas.Published5.HeckeCharacter
import Canon.Lemmas.Published5.HeckeTower

/-!
# Hecke towers with one row

* `Published5.KazhdanWenzl.HeckeTower.ofScalars`: if all tensor powers of an object `X` have only
  scalar endomorphisms, then the Hecke algebras act through the character that sends all generators
  to `q`, and this is a Hecke tower with at most one row.
* `Published5.KazhdanWenzl.HeckeTower.op_eq_smul`, `nonempty_one_iff`: there are no others.
-/

namespace Published5.KazhdanWenzl.HeckeTower

open CategoryTheory MonoidalCategory BraidRep HeckeAlgebraB.Seminormal

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {q : k}

/-- If all tensor powers of `X` have only scalar endomorphisms, then `X` has a Hecke tower with at
most one row. -/
noncomputable def ofScalars (hq : IsGeneric q)
    (h0 : ∀ m, 𝟙 (tensorPow X m) ≠ 0)
    (h : ∀ (m : ℕ) (f : tensorPow X m ⟶ tensorPow X m), ∃ c : k, f = c • 𝟙 (tensorPow X m)) :
    HeckeTower hq 1 X :=
  ofHom
    { hom := q • 𝟙 _
      inv := q⁻¹ • 𝟙 _
      hom_inv_id := by simp [smul_smul, hq.1]
      inv_hom_id := by simp [smul_smul, hq.1] }
    (rootAction X (row_root q))
    (fun m i => by rw [rootAction_apply, atPair_of_smul _ q rfl, rootCharacter_T])
    (fun m f => by
      obtain ⟨c, rfl⟩ := h m f
      exact ⟨algebraMap k _ c, by rw [rootAction_apply, AlgHom.commutes]; rfl⟩)
    fun m x => by
      rw [seminormalRep_of_row_eq_zero_iff, rootAction_apply]
      exact smul_eq_zero_iff_left (h0 m)

/-- In a Hecke tower with at most one row the Hecke algebras act through the character that sends
all generators to `q`. -/
theorem hom_eq_smul {hq : IsGeneric q} (H : HeckeTower hq 1 X) (m : ℕ)
    (x : HeckeAlgebraB k (q - 1) q m) :
    H.hom m x = rootCharacter (row_root q) m x • 𝟙 (tensorPow X m) := by
  have h : H.hom m (x - algebraMap k _ (rootCharacter (row_root q) m x)) = 0 := by
    rw [H.hom_eq_zero_iff, seminormalRep_of_row_eq_zero_iff, map_sub, AlgHom.commutes]
    exact sub_self _
  rw [map_sub, H.hom_algebraMap, sub_eq_zero] at h
  exact h

/-- In a Hecke tower with at most one row the automorphism of `X ⊗ X` is the scalar `q`. -/
theorem op_eq_smul {hq : IsGeneric q} (H : HeckeTower hq 1 X) :
    H.op.hom = q • 𝟙 (X ⊗ X) := by
  have h := H.hom_two.symm.trans (H.hom_eq_smul 2 _)
  rw [rootCharacter_T] at h
  have key : ∀ {P Q : C} (e : P ≅ Q) (f : Q ⟶ Q), e.hom ≫ f ≫ e.inv = q • 𝟙 P → f = q • 𝟙 Q := by
    intro P Q e f h
    have h1 := congrArg (fun g => e.inv ≫ g ≫ e.hom) h
    simpa using h1
  exact key (whiskerLeftIso X (ρ_ X)) _ h

/-- The objects with a Hecke tower with at most one row are those all of whose tensor powers are not
zero and have only scalar endomorphisms. -/
theorem nonempty_one_iff (hq : IsGeneric q) :
    Nonempty (HeckeTower hq 1 X) ↔ ∀ m, 𝟙 (tensorPow X m) ≠ 0 ∧
      ∀ f : tensorPow X m ⟶ tensorPow X m, ∃ c : k, f = c • 𝟙 (tensorPow X m) := by
  constructor
  · rintro ⟨H⟩ m
    refine ⟨H.id_tensorPow_ne_zero le_rfl m, fun f => ?_⟩
    obtain ⟨x, rfl⟩ := H.surjective m f
    exact ⟨_, H.hom_eq_smul m x⟩
  · exact fun h => ⟨ofScalars hq (fun m => (h m).1) fun m => (h m).2⟩

end Published5.KazhdanWenzl.HeckeTower
