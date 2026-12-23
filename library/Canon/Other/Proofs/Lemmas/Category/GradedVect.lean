import Canon.Other.Proofs.Category.GradedVect
import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple

/-!
# The simple objects of based graded vector spaces

The one-dimensional spaces `single i` split `GradedVect k ι`; hence that category is semisimple
with simple classes in bijection with `ι`.
-/

universe v u

namespace Canon.GradedVect

open CategoryTheory Limits

variable {k : Type v} [Field k] {ι : Type u}

/-- A morphism between one-dimensional spaces is the scalar that is its only entry. -/
theorem hom_single_eq_smul (i : ι) (f : (single i : GradedVect k ι) ⟶ single i) :
    f = matrix f PUnit.unit PUnit.unit • 𝟙 _ := by
  classical
  ext ⟨⟩ ⟨⟩
  simp [matrix_id]

/-- The one-dimensional spaces form a splitting family. -/
theorem isSplittingFamily_single :
    IsSplittingFamily k (fun i : ι => (single i : GradedVect k ι)) where
  eq_zero i j hij f := by
    ext ⟨⟩ ⟨⟩
    exact matrix_eq_zero f hij
  exists_smul i f := ⟨_, hom_single_eq_smul i f⟩
  id_ne_zero i h := by
    classical
    have := congrArg (fun f : (single i : GradedVect k ι) ⟶ single i =>
      matrix f PUnit.unit PUnit.unit) h
    simp [matrix_id] at this
  id_mem_span X := by
    classical
    let u : ∀ s : X.Index, X ⟶ single (X.degree s) := fun s =>
      homMk (fun t _ => if t = s then 1 else 0) fun t _ h => if_neg fun e => h (by rw [e])
    let w : ∀ s : X.Index, (single (X.degree s) : GradedVect k ι) ⟶ X := fun s =>
      homMk (fun _ t => if t = s then 1 else 0) fun _ t h => if_neg fun e => h (by rw [e])
    have : 𝟙 X = ∑ s, u s ≫ w s := by
      ext a b
      simp [matrix_id, matrix_sum, Matrix.sum_apply, Matrix.mul_apply, u, w, Matrix.one_apply,
        eq_comm]
    rw [this]
    exact Submodule.sum_mem _ fun s _ => Submodule.subset_span ⟨_, u s, w s, rfl⟩

/-- Based graded spaces form a semisimple category. -/
theorem isSemisimpleCategory : IsSemisimpleCategory (GradedVect k ι) where
  isSemisimpleObject X := by
    obtain ⟨n, idx, b, ⟨hb⟩, hpt⟩ := (isSplittingFamily_single (k := k)).exists_fin_bicone X
    exact ⟨n, fun a => single (idx a), fun a => isSplittingFamily_single.simple (idx a), b, ⟨hb⟩,
      ⟨eqToIso hpt.symm⟩⟩

/-- The simple class of a one-dimensional space. -/
noncomputable def simpleClassSingle (i : ι) : SimpleClass (GradedVect k ι) :=
  haveI := (isSplittingFamily_single (k := k)).simple i
  SimpleClass.mk (single i)

/-- Every simple class is that of exactly one `single i`. -/
theorem bijective_simpleClassSingle :
    Function.Bijective (simpleClassSingle : ι → SimpleClass (GradedVect k ι)) := by
  refine ⟨fun i j h => ?_, fun s => ?_⟩
  · by_contra hij
    haveI := (isSplittingFamily_single (k := k)).simple i
    haveI := (isSplittingFamily_single (k := k)).simple j
    exact ((isSplittingFamily_single (k := k)).isEmpty_iso hij).false
      (SimpleClass.mk_eq_mk_iff.1 h).some
  · obtain ⟨X, hX, rfl⟩ := s.mk_surjective
    obtain ⟨i, ⟨e⟩⟩ := (isSplittingFamily_single (k := k)).exists_iso_of_simple X
    haveI := (isSplittingFamily_single (k := k)).simple i
    exact ⟨i, SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩

end Canon.GradedVect
