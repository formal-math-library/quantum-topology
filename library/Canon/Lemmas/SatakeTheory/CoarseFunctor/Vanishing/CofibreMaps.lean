import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Cofibres without maps to the shifts of an object

If the maps from `C` to the shifts of an object `O` are given by arbitrary coordinates along
finitely many maps `A ⟶ C`, then the cofibre of the map to `C` from the sum of copies of `A` has no
maps to the shifts of `O`.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_cofibre`
-/

universe v u

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasFiniteBiproducts D]

/-- **A cofibre without maps** to the shifts of an object: maps from `C` to these shifts are given
by arbitrary coordinates along maps from `A`. -/
theorem subsingleton_hom_cofibre {I : Type*} [Finite I] {A C G O : D} {c : I → (A ⟶ C)}
    (h : ∀ n : ℤ, Function.Bijective fun (f : C ⟶ O⟦n⟧) i => c i ≫ f) {q : C ⟶ G} {d : _}
    (hT : Triangle.mk (biproduct.desc c) q d ∈ distTriang D) (n : ℤ) :
    Subsingleton (G ⟶ O⟦n⟧) := by
  refine subsingleton_of_forall_eq 0 fun f => ?_
  have h₁ : biproduct.desc c ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h₂ : d ≫ (biproduct.desc c)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have h₀ : q ≫ f = 0 := (h n).1 (funext fun i => by
    change c i ≫ q ≫ f = c i ≫ 0
    rw [← biproduct.ι_desc c i, Category.assoc, reassoc_of% h₁, zero_comp, comp_zero, comp_zero])
  obtain ⟨g, rfl⟩ : ∃ g : (⨁ fun _ : I => A)⟦(1 : ℤ)⟧ ⟶ O⟦n⟧, f = d ≫ g :=
    Triangle.yoneda_exact₃ _ hT f h₀
  let e := (shiftFunctorAdd' D (n - 1) 1 n (by lia)).app O
  obtain ⟨g', hg'⟩ : ∃ g' : (⨁ fun _ : I => A) ⟶ O⟦n - 1⟧, g'⟦(1 : ℤ)⟧' = g ≫ e.hom :=
    (shiftFunctor D (1 : ℤ)).map_surjective _
  obtain ⟨l, hl⟩ := (h (n - 1)).2 fun i => biproduct.ι (fun _ : I => A) i ≫ g'
  have h₃ : biproduct.desc c ≫ l = g' := biproduct.hom_ext' _ _ fun i => by
    rw [biproduct.ι_desc_assoc]
    exact congrFun hl i
  rw [← cancel_mono e.hom, Category.assoc, ← hg', ← h₃, Functor.map_comp, reassoc_of% h₂,
    zero_comp, zero_comp]

end SatakeTheory.CoarseFunctor

end
