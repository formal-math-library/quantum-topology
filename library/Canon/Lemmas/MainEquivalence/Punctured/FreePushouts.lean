import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras

/-!
# Pushouts of free extensions

## Main result

* `BunUnipotent.IsFreeExtension.of_isPushout`
-/

universe u

open CategoryTheory

namespace BunUnipotent

/-- Free extensions pass to pushouts. -/
theorem IsFreeExtension.of_isPushout {k : Type u} [CommRing k] {A B A' B' : CommAlgCat.{u} k}
    {f : A ⟶ A'} {j : A ⟶ B} {i : A' ⟶ B'} {g : B ⟶ B'} {n : ℕ} {x : Fin n → B}
    (hx : IsFreeExtension j x) (h : IsPushout f j i g) : IsFreeExtension i fun t => g (x t) := by
  intro C i' y
  obtain ⟨l, ⟨hl, hy⟩, hu⟩ := hx C (f ≫ i') y
  refine ⟨h.desc i' l hl.symm, ⟨h.inl_desc _ _ _, fun t => ?_⟩, fun l' ⟨hl', hy'⟩ =>
    h.hom_ext (hl'.trans (h.inl_desc _ _ _).symm) ((hu _ ⟨?_, hy'⟩).trans (h.inr_desc _ _ _).symm)⟩
  · exact (congrArg (fun f => f (x t)) (h.inr_desc i' l hl.symm)).trans (hy t)
  · rw [← reassoc_of% h.w, hl']

end BunUnipotent
