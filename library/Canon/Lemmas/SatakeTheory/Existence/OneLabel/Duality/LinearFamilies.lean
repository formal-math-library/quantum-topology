import Canon.Lemmas.CategoryTheory.StableSystem.Extend
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Linear choices of families of maps

The maps of two stable systems over a field come from a linear choice of compatible families.  If
they are of finite dimension, then all families of the choice are compatible from one level on,
and every member of a high level determines the map.

## Main results

* `CategoryTheory.StableSystemCat.exists_linear_family`
-/

universe w v u

namespace CategoryTheory.StableSystemCat

open StableSystem

variable {k : Type w} [Field k] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear k (C n)] (F : ∀ n, C n ⥤ C (n + 1))
  [∀ n, (F n).Additive] [∀ n, (F n).Linear k] (A B : StableSystemCat k F)

/-- **Maps of stable systems have a linear choice of families**, injective at every high level if
the maps are of finite dimension. -/
theorem exists_linear_family [Module.Finite k (A ⟶ B)] :
    ∃ rep : (A ⟶ B) →ₗ[k] compatibleFamilies k A B, (∀ f, Hom.mk (rep f) = f) ∧
      ∃ n, ∀ c, n ≤ c → Function.Injective fun f => (rep f).1 c := by
  let q : compatibleFamilies k A B →ₗ[k] (A ⟶ B) := (eventuallyZero k A B).mkQ
  obtain ⟨rep, hrep⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 Hom.mk_surjective)
  have h (f) : Hom.mk (rep f) = f := LinearMap.congr_fun hrep f
  refine ⟨rep, h, ?_⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := A ⟶ B)
  choose m hm using fun f : A ⟶ B => (rep f).2
  have key (f : A ⟶ B) : CompatibleFrom A B (s.sup m) (rep f).1 := by
    induction (hs ▸ Submodule.mem_top : f ∈ Submodule.span k (s : Set (A ⟶ B))) using
      Submodule.span_induction with
    | mem f hf => exact fun n hn => hm f n ((Finset.le_sup hf).trans hn)
    | zero => exact fun n _ _ _ => by simp
    | add f g _ _ hf hg => exact fun n hn hA hB => by simp [hf n hn hA hB, hg n hn hA hB]
    | smul c f _ hf => exact fun n hn hA hB => by simp [hf n hn hA hB]
  refine ⟨max (s.sup m) (max (StableSystem.start A) (StableSystem.start B)), fun c hc f g hfg => ?_⟩
  rw [← h f, ← h g]
  exact germ_eq_of_eq ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
    (fun n hn => key f n (((le_max_left _ _).trans hc).trans hn))
    (fun n hn => key g n (((le_max_left _ _).trans hc).trans hn)) hfg

end CategoryTheory.StableSystemCat
