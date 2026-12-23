import Canon.Lemmas.Soergel.Rasmussen.Functor
import Canon.Lemmas.Homology.PageComparison

/-!
# Homotopy equivalent complexes of bimodules have isomorphic pages

A homotopy equivalence between two balanced complexes of bimodules induces a filtered homotopy
equivalence between their deformed Koszul complexes `(HomologyPlus, differentialN, filtrationN)`.
A filtered homotopy equivalence is bijective on every term `E_r^p` of the spectral sequences
with `r ≥ 1`, so the two complexes have isomorphic pages from the first on.

* `Soergel.BimoduleComplex.HomotopyEquivalent.exists_pageMap_bijective`: the map and its
  bijectivity on the pages, for every increasing reindexing of the filtration degrees.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M M' : BimoduleComplex k n}

/-- A homotopy equivalence between balanced complexes of bimodules induces a map between the
homologies of their Koszul differentials that commutes with the induced differentials, preserves
the filtrations and is bijective on every term `E_r^q` of the spectral sequences, `r ≥ 1`, at
three consecutive total degrees `tA`, `tB`, `tC` and every weight `u`, for every increasing
reindexing `σ` of the filtration degrees. -/
theorem HomotopyEquivalent.exists_pageMap_bijective (e : M.HomotopyEquivalent M') (N : ℕ)
    (hM : M.IsBalanced N) (hM' : M'.IsBalanced N) :
    ∃ (F : M.HomologyPlus →ₗ[k] M'.HomologyPlus)
      (hF : F ∘ₗ M.differentialN N hM = M'.differentialN N hM' ∘ₗ F)
      (hle : ∀ t u q : ℤ, M.filtrationN N t u q ≤ (M'.filtrationN N t u q).comap F),
      ∀ σ : ℤ → ℤ, Monotone σ → ∀ r : ℤ, 1 ≤ r → ∀ tA tB tC u q : ℤ, tA + 1 = tB → tB + 1 = tC →
        Function.Bijective
          (FilteredComplex.pageMap (M.differentialN N hM) (M.differentialN N hM)
            (M'.differentialN N hM') (M'.differentialN N hM')
            (fun q => M.filtrationN N tA u (σ q)) (fun q => M.filtrationN N tB u (σ q))
            (fun q => M.filtrationN N tC u (σ q)) (fun q => M'.filtrationN N tA u (σ q))
            (fun q => M'.filtrationN N tB u (σ q)) (fun q => M'.filtrationN N tC u (σ q))
            F F F hF hF (fun q => hle tA u (σ q)) (fun q => hle tB u (σ q))
            (fun q => hle tC u (σ q)) r q) := by
  obtain ⟨F, G, H, H', hF, hG, hFle, hGle, hHle, hH'le, hGF, hFG⟩ :=
    e.exists_filtered_homotopyEquiv N hM hM'
  have hFle' : ∀ t u q : ℤ, M.filtrationN N t u q ≤ (M'.filtrationN N t u q).comap F :=
    fun t u q => Submodule.map_le_iff_le_comap.mp (hFle t u q)
  have hGle' : ∀ t u q : ℤ, M'.filtrationN N t u q ≤ (M.filtrationN N t u q).comap G :=
    fun t u q => Submodule.map_le_iff_le_comap.mp (hGle t u q)
  have hHle' : ∀ t u q : ℤ, M.filtrationN N t u q ≤ (M.filtrationN N (t - 1) u q).comap H :=
    fun t u q => Submodule.map_le_iff_le_comap.mp (hHle t u q)
  have hH'le' : ∀ t u q : ℤ, M'.filtrationN N t u q ≤ (M'.filtrationN N (t - 1) u q).comap H' :=
    fun t u q => Submodule.map_le_iff_le_comap.mp (hH'le t u q)
  have hGF' : G ∘ₗ F = LinearMap.id + M.differentialN N hM ∘ₗ H + H ∘ₗ M.differentialN N hM := by
    rw [add_assoc, ← hGF]
    abel
  have hFG' : F ∘ₗ G =
      LinearMap.id + M'.differentialN N hM' ∘ₗ H' + H' ∘ₗ M'.differentialN N hM' := by
    rw [add_assoc, ← hFG]
    abel
  refine ⟨F, hF, hFle', fun σ hσ r hr tA tB tC u q hA hC => ?_⟩
  subst hA hC
  have e1 : ∀ q, M.filtrationN N (tA + 1) u q ≤ (M.filtrationN N tA u q).comap H := by
    intro q
    have := hHle' (tA + 1) u q
    rwa [add_sub_cancel_right] at this
  have e2 : ∀ q, M'.filtrationN N (tA + 1) u q ≤ (M'.filtrationN N tA u q).comap H' := by
    intro q
    have := hH'le' (tA + 1) u q
    rwa [add_sub_cancel_right] at this
  have e3 : ∀ q, M.filtrationN N (tA + 1 + 1) u q ≤ (M.filtrationN N (tA + 1) u q).comap H := by
    intro q
    have := hHle' (tA + 1 + 1) u q
    rwa [add_sub_cancel_right] at this
  have e4 : ∀ q, M'.filtrationN N (tA + 1 + 1) u q ≤
      (M'.filtrationN N (tA + 1) u q).comap H' := by
    intro q
    have := hH'le' (tA + 1 + 1) u q
    rwa [add_sub_cancel_right] at this
  exact FilteredComplex.pageMap_bijective_of_homotopy (M.differentialN N hM) (M.differentialN N hM)
    (fun q => M.filtrationN N tA u (σ q)) (fun q => M.filtrationN N (tA + 1) u (σ q))
    (fun q => M.filtrationN N (tA + 1 + 1) u (σ q))
    (M'.differentialN N hM') (M'.differentialN N hM')
    (fun q => M'.filtrationN N tA u (σ q)) (fun q => M'.filtrationN N (tA + 1) u (σ q))
    (fun q => M'.filtrationN N (tA + 1 + 1) u (σ q))
    F F F G G G H H H' H' (M.differentialN_comp_differentialN N hM)
    (M'.differentialN_comp_differentialN N hM') hF hF hG hG hGF' hFG'
    (fun _ _ h => M.filtrationN_le N _ u (hσ h)) (fun _ _ h => M.filtrationN_le N _ u (hσ h))
    (fun _ _ h => M'.filtrationN_le N _ u (hσ h)) (fun _ _ h => M'.filtrationN_le N _ u (hσ h))
    (fun q => hFle' tA u (σ q)) (fun q => hFle' (tA + 1) u (σ q))
    (fun q => hFle' (tA + 1 + 1) u (σ q)) (fun q => hGle' tA u (σ q))
    (fun q => hGle' (tA + 1) u (σ q)) (fun q => hGle' (tA + 1 + 1) u (σ q))
    (fun q => e1 (σ q)) (fun q => e3 (σ q)) (fun q => e2 (σ q)) (fun q => e4 (σ q)) hr q

end BimoduleComplex

end Soergel
