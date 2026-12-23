import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushColours
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Linear combinations of vectors in exterior products

Products of vectors in the fibres of exterior products are multilinear, and maps between the factors
of exterior products act on them factor by factor.

## Main results

* `SatakeTheory.CoarseFunctor.exteriorVector_map`: maps of exterior products.
* `SatakeTheory.CoarseFunctor.exteriorVector_sum`: products of linear combinations.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {I : Type*} {𝒜 : I → Type*} [∀ i, Category* (𝒜 i)] {D E : Type*} [Category* D]
  [MonoidalCategory D] [Category* E] [MonoidalCategory E] {F : ∀ i, 𝒜 i ⥤ D} {G : D ⥤ E}
  [G.LaxMonoidal]

/-- **Maps of exterior products** on vectors. -/
theorem exteriorVector_map {C C' : ∀ i, 𝒜 i} (f : C ⟶ C') (l : List I)
    (v : ∀ i, 𝟙_ E ⟶ G.obj ((F i).obj (C i))) :
    exteriorVector G v l ≫ G.map ((exteriorProduct F l).map f) =
      exteriorVector G (fun i => v i ≫ G.map ((F i).map (f i))) l := by
  induction l with
  | nil => exact (congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)
  | cons i l ih => exact (vectorMul_map _ _ _ _).trans (congrArg (vectorMul G _) ih)

variable {k : Type*} [Field k] [DecidableEq I] [Preadditive E] [MonoidalPreadditive E]
  [Linear k E] [MonoidalLinear k E] {C : ∀ i, 𝒜 i} {l : List I}

/-- Products of vectors are linear in every factor. -/
theorem exists_linearMap_exteriorVector (v : ∀ i, 𝟙_ E ⟶ G.obj ((F i).obj (C i))) (hl : l.Nodup)
    {i : I} (hi : i ∈ l) : ∃ Λ : (𝟙_ E ⟶ G.obj ((F i).obj (C i))) →ₗ[k]
      (𝟙_ E ⟶ G.obj ((exteriorProduct F l).obj C)),
        ∀ x, exteriorVector G (Function.update v i x) l = Λ x := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    obtain rfl | h := eq_or_ne i j
    · exact ⟨vectorMulHom _ k (exteriorVector G v l), fun x => congrArg₂ (vectorMul G)
        (Function.update_self i x v) (exteriorVector_congr G fun a ha =>
          Function.update_of_ne (fun h : a = i => hj (h ▸ ha)) x v)⟩
    · obtain ⟨Λ, hΛ⟩ := ih hl ((List.mem_cons.1 hi).resolve_left h)
      let M : (𝟙_ E ⟶ G.obj ((exteriorProduct F l).obj C)) →ₗ[k] _ :=
        { toFun y := vectorMul G (v j) y
          map_add' x y := by simp [vectorMul, MonoidalPreadditive.tensor_add]
          map_smul' t y := vectorMul_smul _ t y }
      exact ⟨M ∘ₗ Λ, fun x => congrArg₂ (vectorMul G) (Function.update_of_ne h.symm x v) (hΛ x)⟩

variable [Fintype I]

/-- **Products of vectors are multilinear.** -/
theorem exteriorVector_sum (hl : l.Nodup) (hl' : ∀ i, i ∈ l) {P : Type*} {s : I → Finset P}
    {a : I → P → k} {v : ∀ i, P → (𝟙_ E ⟶ G.obj ((F i).obj (C i)))} :
    exteriorVector G (fun i => ∑ p ∈ s i, a i p • v i p) l =
      ∑ p ∈ Fintype.piFinset s, (∏ i, a i (p i)) • exteriorVector G (fun i => v i (p i)) l := by
  let M : MultilinearMap k (fun i => 𝟙_ E ⟶ G.obj ((F i).obj (C i)))
      (𝟙_ E ⟶ G.obj ((exteriorProduct F l).obj C)) :=
    .mk' (fun v => exteriorVector G v l)
      (fun v i x y => by
        obtain ⟨Λ, h⟩ := exists_linearMap_exteriorVector (k := k) v hl (hl' i)
        simp [h])
      fun v i t x => by
        obtain ⟨Λ, h⟩ := exists_linearMap_exteriorVector (k := k) v hl (hl' i)
        simp [h]
  exact (M.map_sum_finset _ _).trans (Finset.sum_congr rfl fun p _ => M.map_smul_univ _ _)

end SatakeTheory.CoarseFunctor

end
