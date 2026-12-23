import Canon.Lemmas.CategoryTheory.Triangulated.CompactGluing

/-!
# Objects built from a finite cover

Finitely many localisations of a triangulated category that jointly detect zero objects, each
preserving what the others kill, build every object from pushed forward ones by extensions.

## Main results

* `CategoryTheory.Triangulated.mem_of_family`: the theorem, with control of the objects that occur.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Triangulated

open Limits Pretriangulated CompactThick

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {ι : Type*} {B : ι → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  [∀ i, HasShift (B i) ℤ] [∀ i, HasZeroObject (B i)]
  [∀ i, ∀ n : ℤ, (shiftFunctor (B i) n).Additive] [∀ i, Pretriangulated (B i)]
  {l : ∀ i, T ⥤ B i} [∀ i, (l i).CommShift ℤ] [∀ i, (l i).IsTriangulated]
  {r : ∀ i, B i ⥤ T} (adj : ∀ i, l i ⊣ r i) [∀ i, (r i).Full] [∀ i, (r i).Faithful]
  (hcover : ∀ M, (∀ i, IsZero ((l i).obj M)) → IsZero M)
  (hcomm : ∀ i j M, IsZero ((l j).obj M) → IsZero ((l j).obj ((r i).obj ((l i).obj M))))

include hcover hcomm in
/-- **Objects are built from a finite cover** by extensions.  Here `A n` is any condition that
survives `n` steps. -/
theorem mem_of_family [Finite ι] (P : ObjectProperty T) [P.IsClosedUnderIsomorphisms]
    [P.ContainsZero] [P.IsTriangulatedClosed₂] (A : ℕ → ObjectProperty T)
    (hA : ∀ n i F K (a : K ⟶ F) δ, Triangle.mk a ((adj i).unit.app F) δ ∈ distTriang T →
      A n F → A (n + 1) K)
    (hP : ∀ n i F, n < Nat.card ι → A n F → P ((r i).obj ((l i).obj F))) {M : T} (hM : A 0 M) :
    P M := by
  have := Fintype.ofFinite ι
  suffices main : ∀ (t : List ι) (n : ℕ) (F : T), n + t.length ≤ Nat.card ι → A n F →
      (∀ i, i ∉ t → IsZero ((l i).obj F)) → P F from
    main Finset.univ.toList 0 M (by simp [Nat.card_eq_fintype_card]) hM fun i hi =>
      absurd (by simp) hi
  intro t
  induction t with
  | nil => exact fun n F _ _ h => P.prop_of_isZero (hcover F fun i => h i List.not_mem_nil)
  | cons j t ih =>
    intro n F hn hF h
    rw [List.length_cons] at hn
    obtain ⟨K, a, δ, hT, hK⟩ := exists_fibre_triangle (adj j) F
    refine P.ext_of_isTriangulatedClosed₂ _ hT (ih (n + 1) K (by lia) (hA n j F K a δ hT hF)
      fun i hi => ?_) (hP n j F (by lia) hF)
    rcases eq_or_ne i j with rfl | hij
    · exact hK
    · have h' : IsZero ((l i).obj F) := h i (by simp [hi, hij])
      exact Triangle.isZero₁_of_isZero₂₃ _ ((l i).map_distinguished _ hT) h' (hcomm j i F h')

end CategoryTheory.Triangulated
