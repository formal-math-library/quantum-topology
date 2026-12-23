/-
The cores of two families of annuli and Möbius bands with the same bands.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Skein.SameBands.AnnulusCore
import Canon.Lemmas.Skein.SameBands.MoebiusCore

/-!
# The cores of two families with the same bands

Two families of annuli and Möbius bands in an oriented three-manifold whose bands are the same
sets have, up to the directions of the cores, the same cores up to isotopy: there is a family of
core systems (`Skein.Fibred.IsCoreFamily`) from the cores of the first family to the cores of the
second, each run in one of its two directions.

Each core moves on its own, inside an open set which contains its band and misses the other
sets (`Skein.exists_pairwise_disjoint_isOpen_of_isCompact`): the core of an annulus inside the
annulus (`Skein.IsTwistedBandFamily.exists_isCorePath_of_periodic`), the core of a Möbius band
through a tube along the band (`Skein.IsTwistedBandFamily.exists_isCorePath_of_anti`).

## Main results

* `Skein.exists_pairwise_disjoint_isOpen_of_isCompact`: finitely many pairwise disjoint compact
  sets in a Hausdorff space have pairwise disjoint open neighbourhoods.
* `Skein.IsTwistedBandFamily.exists_isCorePath_of_band_eq`: the cores of two parametrisations
  of one band are joined by a family of embedded closed curves in a given open set containing
  the band, up to the direction of the second core.
* `Skein.IsTwistedBandFamily.exists_isCoreFamily_of_band_eq`: the cores of two families with the
  same bands are joined by a family of core systems, up to the directions of the cores.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- Finitely many pairwise disjoint compact sets in a Hausdorff space have pairwise disjoint
open neighbourhoods. -/
theorem exists_pairwise_disjoint_isOpen_of_isCompact {X ι : Type*} [TopologicalSpace X]
    [T2Space X] [Finite ι] {K : ι → Set X} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise (Disjoint on K)) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, K i ⊆ W i) ∧ Pairwise (Disjoint on W) := by
  have key : ∀ i j, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧ K j ⊆ V ∧
      (i ≠ j → Disjoint U V) := fun i j => by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => absurd hij h⟩
    · obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
      exact ⟨U, V, hU, hV, hKU, hKV, fun _ => hUV⟩
  choose U V hU hV hKU hKV hUV using key
  refine ⟨fun i => ⋂ j, U i j ∩ V j i,
    fun i => isOpen_iInter_of_finite fun j => (hU i j).inter (hV j i),
    fun i => subset_iInter fun j => subset_inter (hKU i j) (hKV j i), fun i j hij => ?_⟩
  exact (hUV i j hij).mono ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

namespace IsTwistedBandFamily

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- **The cores of two parametrisations of a band.**  If the `i`-th band of `b`, in an oriented
three-manifold, is as a set the `i'`-th band of `b'`, and `W` is an open set containing it, the
core of the first parametrisation moves to the core of the second, run in one of its two
directions, through embedded closed curves inside `W`. -/
theorem exists_isCorePath_of_band_eq (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i')
    {W : Set M} (hW : IsOpen W) (hbW : band b i ⊆ W) :
    ∃ (ε : Bool) (c : ℝ → ℝ → M), IsCorePath I W c ∧ (∀ s, c 0 s = b i (s, 0)) ∧
      ∀ s, c 1 s = b' i' (Diagram.PlaneDiagram.flipParam ε s, 0) := by
  obtain ⟨κ, c, hκ, hc, hc0, hc1⟩ : ∃ (κ : ℝ) (c : ℝ → ℝ → M), (κ = 1 ∨ κ = -1) ∧
      IsCorePath I W c ∧ (∀ s, c 0 s = b i (s, 0)) ∧ ∀ s, c 1 s = b' i' (κ * s, 0) := by
    rcases hb.2.1 i with hper | hanti
    · obtain ⟨κ, c, hκ, hc, hc0, hc1⟩ := hb.exists_isCorePath_of_periodic hb' h hper
      exact ⟨κ, c, hκ, hc.mono hbW, hc0, hc1⟩
    · exact hb.exists_isCorePath_of_anti o hE hb' h hanti hW hbW
  rcases hκ with rfl | rfl
  · exact ⟨false, c, hc, hc0, fun s => by rw [hc1]; simp [Diagram.PlaneDiagram.flipParam]⟩
  · exact ⟨true, c, hc, hc0, fun s => by rw [hc1]; simp [Diagram.PlaneDiagram.flipParam]⟩

/-- **The cores of two families with the same bands.**  Let `b` and `b'` be two families of
annuli and Möbius bands in an oriented three-manifold such that the `i`-th bands of the two
families are the same set, for every `i`.  Then there is a family of core systems from the cores
of `b` to the cores of `b'`, each run in one of its two directions. -/
theorem exists_isCoreFamily_of_band_eq (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {b' : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') (h : ∀ i, band b i = band b' i) :
    ∃ (ε : Fin n → Bool) (C : ℝ → Fin n → ℝ → M),
      Fibred.IsCoreFamily I (fun u i s => C u i (2 * Real.pi * s)) ∧
      (∀ i s, C 0 i s = b i (s, 0)) ∧
      ∀ i s, C 1 i s = b' i (Diagram.PlaneDiagram.flipParam (ε i) s, 0) := by
  obtain ⟨W, hW, hbW, hWd⟩ :=
    exists_pairwise_disjoint_isOpen_of_isCompact hb.isCompact_band hb.pairwise_disjoint_band
  choose ε c hc hc0 hc1 using fun i =>
    hb.exists_isCorePath_of_band_eq o hE hb' (h i) (hW i) (hbW i)
  exact ⟨ε, fun u i s => c i u s, isCoreFamily_of_isCorePath hWd hc, hc0, hc1⟩

end IsTwistedBandFamily

end Skein
