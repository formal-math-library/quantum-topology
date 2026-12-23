import Canon.Other.Proofs.Category.LinearTensor.Linear
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Linear
import Canon.Other.Proofs.Lemmas.Category.Mat.Linear
import Canon.Other.Proofs.Lemmas.Category.Split.MatKaroubi
import Canon.Other.Proofs.Lemmas.Category.Splitting.Inverse
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The completed tensor product of split categories

If linear categories `C` and `D` are split by families `s` and `t`, then the idempotent completion
of the additive envelope of their tensor product is split by the pairs of `s i` and `t j`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open scoped TensorProduct

namespace Canon.LinearTensor

universe w v₁ v₂ u₁ u₂ w₁ w₂

attribute [local instance] karoubiLinear Mat_.linear

variable (k : Type w) [Field k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- The embedding of the tensor product in the idempotent completion of its additive envelope. -/
noncomputable def toCompletion : LinearTensor k C D ⥤ Karoubi (Mat_ (LinearTensor k C D)) :=
  Mat_.embedding _ ⋙ toKaroubi _

instance : (toCompletion k C D).Additive :=
  inferInstanceAs (Mat_.embedding _ ⋙ toKaroubi _).Additive

instance : (toCompletion k C D).Full :=
  inferInstanceAs (Mat_.embedding _ ⋙ toKaroubi _).Full

instance : (toCompletion k C D).Faithful :=
  inferInstanceAs (Mat_.embedding _ ⋙ toKaroubi _).Faithful

instance : (toKaroubi (Mat_ (LinearTensor k C D))).Linear k where
  map_smul _ _ := Karoubi.hom_ext _ _ rfl

instance : (Mat_.embedding (LinearTensor k C D)).Linear k where
  map_smul _ _ := rfl

instance : (toCompletion k C D).Linear k where
  map_smul _ _ := Karoubi.hom_ext _ _ rfl

variable {k C D} {ι : Type w₁} {ι' : Type w₂} {s : ι → C} {t : ι' → D}

/-- Between distinct pairs of members there are no morphisms, and the endomorphisms of a pair are
scalars. -/
theorem pair_orthogonal (hs : IsSplittingFamily k s) (ht : IsSplittingFamily k t)
    (p q : ι × ι')
    (f : (LinearTensor.mk (s p.1) (t p.2) : LinearTensor k C D) ⟶ ⟨s q.1, t q.2⟩) :
    (p ≠ q → f = 0) ∧ ∀ e : q = p, ∃ c : k, f = c • eqToHom (by rw [e]) := by
  induction f using hom_induction with
  | zero => exact ⟨fun _ => rfl, fun e => ⟨0, by simp⟩⟩
  | homMk a b =>
    refine ⟨fun hpq => ?_, fun e => ?_⟩
    · by_cases h1 : p.1 = q.1
      · rw [ht.eq_zero _ _ (fun h2 => hpq (Prod.ext h1 h2)) b]
        exact TensorProduct.tmul_zero _ a
      · rw [hs.eq_zero _ _ h1 a]
        exact TensorProduct.zero_tmul _ b
    · subst e
      obtain ⟨c, rfl⟩ := hs.exists_smul _ a
      obtain ⟨c', rfl⟩ := ht.exists_smul _ b
      exact ⟨c * c', TensorProduct.smul_tmul_smul c c' _ _⟩
  | add a b ha hb =>
    refine ⟨fun h => by rw [ha.1 h, hb.1 h, add_zero], fun e => ?_⟩
    obtain ⟨c, rfl⟩ := ha.2 e
    obtain ⟨c', rfl⟩ := hb.2 e
    exact ⟨c + c', (add_smul c c' _).symm⟩

/-- The identity of a pair of nonzero objects is nonzero. -/
theorem id_pair_ne_zero {X : C} {Y : D} (hX : 𝟙 X ≠ 0) (hY : 𝟙 Y ≠ 0) :
    𝟙 (LinearTensor.mk X Y : LinearTensor k C D) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hX
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k hY
  intro h
  refine mul_ne_zero hφ hψ ?_
  have := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ φ ψ)) h
  simpa [id_eq, homMk] using this

/-- The pairs of members of two splitting families split the tensor product. -/
theorem isSplittingFamily (hs : IsSplittingFamily k s) (ht : IsSplittingFamily k t) :
    IsSplittingFamily k fun p : ι × ι' =>
      (LinearTensor.mk (s p.1) (t p.2) : LinearTensor k C D) where
  eq_zero p q hpq f := (pair_orthogonal hs ht p q f).1 hpq
  exists_smul p f := by
    obtain ⟨c, rfl⟩ := (pair_orthogonal hs ht p p f).2 rfl
    exact ⟨c, by rw [eqToHom_refl]⟩
  id_ne_zero p := id_pair_ne_zero (hs.id_ne_zero p.1) (ht.id_ne_zero p.2)
  id_mem_span X := by
    obtain ⟨m, i, p, q, hX⟩ := hs.exists_sum_eq_id X.fst
    obtain ⟨n, j, p', q', hY⟩ := ht.exists_sum_eq_id X.snd
    have : 𝟙 X = ∑ a, ∑ b, homMk (Y := ⟨s (i a), t (j b)⟩) (p a) (p' b) ≫ homMk (q a) (q' b) := by
      simp only [homMk_comp_homMk]
      rw [id_eq, ← hX, ← hY]
      exact (TensorProduct.sum_tmul _ _ _).trans
        (Finset.sum_congr rfl fun _ _ => TensorProduct.tmul_sum _ _ _)
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.subset_span ⟨(i a, j b), _, _, rfl⟩

/-- The pairs of members split the completed tensor product. -/
theorem isSplittingFamily_completion (hs : IsSplittingFamily k s) (ht : IsSplittingFamily k t) :
    IsSplittingFamily k fun p : ι × ι' => (toCompletion k C D).obj ⟨s p.1, t p.2⟩ :=
  (isSplittingFamily hs ht).matKaroubi

end Canon.LinearTensor
