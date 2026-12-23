import Canon.Lemmas.Soergel.Rasmussen.Pages
import Canon.Lemmas.KhovanovRozansky.Rasmussen.BigradedFiltered

/-!
# The bigraded filtered complex of a balanced complex of bimodules

For a complex `M` of graded bimodules that is balanced for the exponent `N + 1`, the homology
`HomologyPlus` of the Koszul differential with the differential `differentialN` and the
filtrations `filtrationN` is a bigraded filtered complex in the form of Rasmussen's spectral
sequence, once the three indices are shifted: `M.rasBFC N h t₀ u₀ q₀`. Homotopy equivalent
complexes give filtered complexes joined by a map that is an isomorphism on the second page.

* `Soergel.BimoduleComplex.rasBFC`: the bigraded filtered complex.
* `Soergel.BimoduleComplex.HomotopyEquivalent.e2Equiv_rasBFC`: invariance under homotopy
  equivalence.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

open KhovanovRozansky.Rasmussen

variable {k : Type} [CommRing k] {n : ℕ}

/-- The bigraded filtered complex of a complex `M` of graded bimodules that is balanced for the
exponent `N + 1`: the homology of the Koszul differential with the differential induced by
`dTotal N`; the step `p` of the filtration at the bidegree `(i, j)` consists of the classes of
the cycles of total degree `i + t₀`, weight `j + u₀` and filtration degree at least `p + q₀`. -/
def rasBFC (M : BimoduleComplex k n) (N : ℕ) (h : M.IsBalanced N) (t₀ u₀ q₀ : ℤ) : BFC k where
  V := M.HomologyPlus
  D := M.differentialN N h
  F i j p := M.filtrationN N (i + t₀) (j + u₀) (p + q₀)

/-- The bigraded filtered complex of a balanced complex of bimodules satisfies the laws of a
filtered complex. -/
theorem isComplex_rasBFC (M : BimoduleComplex k n) (N : ℕ) (h : M.IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    (M.rasBFC N h t₀ u₀ q₀).IsComplex := by
  refine ⟨M.differentialN_comp_differentialN N h, fun i j p => ?_, fun i j p => ?_⟩
  · exact M.filtrationN_le N _ _ (by omega)
  · have h1 := M.differentialN_filtrationN_le N h (i + t₀) (j + u₀) (p + q₀)
    rwa [show i + t₀ + 1 = i + 1 + t₀ by ring] at h1

variable {M M' : BimoduleComplex k n}

/-- Homotopy equivalent balanced complexes of bimodules have bigraded filtered complexes joined
by a map that is an isomorphism on the second page. -/
theorem HomotopyEquivalent.e2Equiv_rasBFC (e : M.HomotopyEquivalent M') (N : ℕ)
    (hM : M.IsBalanced N) (hM' : M'.IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv (M.rasBFC N hM t₀ u₀ q₀) (M'.rasBFC N hM' t₀ u₀ q₀) := by
  obtain ⟨F, hF, hle, hbij⟩ := e.exists_pageMap_bijective N hM hM'
  refine BFC.E2Equiv.hom ⟨F, hF, fun i j p => hle _ _ _⟩ (M.isComplex_rasBFC N hM t₀ u₀ q₀)
    (M'.isComplex_rasBFC N hM' t₀ u₀ q₀) fun i j p => ?_
  rw [BFC.Hom.pageMap_eq]
  exact hbij (fun p => p + q₀) (fun a b hab => by simp only; omega) 2 (by norm_num) (i - 1 + t₀)
    (i + t₀) (i + 1 + t₀) (j + u₀) p (by ring) (by ring)

end BimoduleComplex

end Soergel
