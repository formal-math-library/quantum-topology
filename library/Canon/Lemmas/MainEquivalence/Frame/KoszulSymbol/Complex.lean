import Canon.Lemmas.ClassicalLanglands.DeRham.Koszul
import Canon.Lemmas.MainEquivalence.Frame.KoszulSymbol.Deriv
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The Koszul complex in terms of cochains

The Koszul complex of commuting endomorphisms of a module is exact in a degree where all cocycles
are coboundaries.

## Main results

* `Koszul.koszulProj_d`: the differential in coordinates.
* `Koszul.exactAt_koszulComplex`: exactness.
-/

noncomputable section

open CategoryTheory

universe u v

namespace Koszul

variable {A : Type u} [CommRing A] {N : ModuleCat.{v} A} {n : ℕ} (f : Fin n → (N ⟶ N))
  (h : ∀ i j, f i ≫ f j = f j ≫ f i)

/-- The differential of the Koszul complex in terms of chains. -/
theorem koszulProj_d (m : ℤ) (x : (CochainComplex.koszulComplex n f h).X m) :
    (fun t => CochainComplex.koszulProj n f h (m + 1) t
      ((CochainComplex.koszulComplex n f h).d m (m + 1) x)) =
      deriv (fun i => (f i).hom) fun s => CochainComplex.koszulProj n f h m s x := by
  ext t
  have := congr($(CochainComplex.koszul_d_proj n f h m t).hom x)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply] at this
  rw [deriv_apply]
  exact this

/-- The Koszul complex is exact in a degree where the cycles among the Koszul chains are
boundaries. -/
theorem exactAt_koszulComplex {m : ℤ} (hex : ∀ c : Finset (Fin n) → N,
    (∀ t : Finset (Fin n), (t.card : ℤ) ≠ m + n → c t = 0) →
      deriv (fun i => (f i).hom) c = 0 → ∃ b, deriv (fun i => (f i).hom) b = c) :
    (CochainComplex.koszulComplex n f h).ExactAt m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  let K := CochainComplex.koszulComplex n f h
  let pr := CochainComplex.koszulProj n f h
  let inc := CochainComplex.koszulIncl n f h
  have key : ∀ x : K.X (m + 1), K.d (m + 1) (m + 1 + 1) x = 0 → ∃ y, K.d m (m + 1) y = x := by
    intro x hx
    obtain ⟨b, hb⟩ := hex (fun s => pr (m + 1) s x)
      (fun t ht => congr($(CochainComplex.koszulProj_eq_zero n f h (m + 1) t ht).hom x))
      (by rw [← koszulProj_d]
          ext t
          exact (congrArg (pr (m + 1 + 1) t) hx).trans (map_zero _))
    let s₀ := Finset.univ.filter fun s : Finset (Fin n) => (s.card : ℤ) = m + n
    refine ⟨∑ s ∈ s₀, inc m s (b s), ?_⟩
    have hy : ∀ t, pr m t (∑ s ∈ s₀, inc m s (b s)) = if (t.card : ℤ) = m + n then b t else 0 := by
      intro t
      rw [map_sum]
      have h1 : ∀ s ∈ s₀, pr m t (inc m s (b s)) = if s = t then b s else 0 := fun s hs => by
        have := congr($(CochainComplex.koszulIncl_proj n f h m s t (Finset.mem_filter.1 hs).2).hom
          (b s))
        rw [ModuleCat.hom_comp, LinearMap.comp_apply] at this
        refine this.trans ?_
        split_ifs <;> rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      simp [s₀]
    have hext : ∀ y : K.X (m + 1), (∀ t, pr (m + 1) t y = pr (m + 1) t x) → y = x := by
      intro y hy
      have e : ∀ z : K.X (m + 1), z = ∑ s, inc (m + 1) s (pr (m + 1) s z) := fun z => by
        have := congr($(CochainComplex.sum_koszulProj_incl n f h (m + 1)).hom z)
        simp only [ModuleCat.hom_comp, ModuleCat.hom_sum, LinearMap.comp_apply,
          LinearMap.sum_apply] at this
        exact this.symm
      rw [e y, e x]
      exact Finset.sum_congr rfl fun s _ => by rw [hy s]
    refine hext _ fun t => ?_
    refine (congrFun (koszulProj_d f h m _) t).trans ?_
    rw [← congrFun hb t, deriv_apply, deriv_apply]
    by_cases ht : (t.card : ℤ) = m + 1 + n
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [hy, if_pos]
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.2 ⟨i, hi⟩
      omega
    · have h0 := congrFun hb t
      have h2 : pr (m + 1) t x = 0 :=
        congr($(CochainComplex.koszulProj_eq_zero n f h (m + 1) t ht).hom x)
      rw [deriv_apply, h2] at h0
      rw [h0]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hy, if_neg, map_zero, smul_zero]
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.2 ⟨i, hi⟩
      omega
  rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  exact key
end Koszul

end
