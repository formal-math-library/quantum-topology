import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations

/-!
# Increasing unions of affine parts

A prestack in groupoids can be an increasing union of closed affine parts of finite type, as far as
its points over reduced algebras are concerned.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.AffineStages`
* `SatakeTheory.CoarseFunctor.AffineStages.exists_common_source`
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **A prestack as an increasing union of closed affine parts** of finite type, on its points over
reduced algebras: each part has a point with one map to every reduced point of the part. -/
structure AffineStages {k : Type u} [Field k] (Z : ClassicalPrestack k) where
  /-- The parts. -/
  part : ℕ → Set Z.obj
  /-- The points off the parts. -/
  off : ℕ → Set Z.obj
  /-- The universal points of the parts. -/
  point : ℕ → Z.obj
  finiteType_point n : Algebra.FiniteType k (Z.p.obj (point n))
  part_subset n : part n ⊆ part (n + 1)
  off_subset n : off (n + 1) ⊆ off n
  cutOut n : LanglandsTheory.Kashiwara.CutOut Z (part n) (off n)
  exists_mem_part a : _root_.IsReduced (Z.p.obj a) → ∃ n, a ∈ part n
  mem_part_iff n a : _root_.IsReduced (Z.p.obj a) → (a ∈ part n ↔ Nonempty (point n ⟶ a))
  subsingleton_hom n a : _root_.IsReduced (Z.p.obj a) → Subsingleton (point n ⟶ a)

/-- Two reduced points over one reduced point come from a third one of finite type. -/
theorem AffineStages.exists_common_source {k : Type u} [Field k] {Z : ClassicalPrestack k}
    (T : AffineStages Z) {a b z : Z.obj} (φ : a ⟶ z) (χ : b ⟶ z)
    (ha : _root_.IsReduced (Z.p.obj a)) (hb : _root_.IsReduced (Z.p.obj b))
    (hz : _root_.IsReduced (Z.p.obj z)) :
    ∃ (c : Z.obj) (i : c ⟶ a) (j : c ⟶ b), Algebra.FiniteType k (Z.p.obj c) ∧ i ≫ φ = j ≫ χ := by
  have hmono : Monotone T.part := monotone_nat_of_le_succ T.part_subset
  obtain ⟨m, hm⟩ := T.exists_mem_part a ha
  obtain ⟨n, hn⟩ := T.exists_mem_part b hb
  obtain ⟨i⟩ := (T.mem_part_iff (max m n) a ha).1 (hmono (le_max_left m n) hm)
  obtain ⟨j⟩ := (T.mem_part_iff (max m n) b hb).1 (hmono (le_max_right m n) hn)
  exact ⟨_, i, j, T.finiteType_point _, (T.subsingleton_hom _ z hz).elim _ _⟩

end SatakeTheory.CoarseFunctor
