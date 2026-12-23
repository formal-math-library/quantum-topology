/-
The crossings left by the Whitney moves of all pairs.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.Count
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Move

/-!
# The crossings left by all Whitney moves

The signed counts of crossed families with dual classes are plus or minus the identity matrix.
When neighbourhoods of whole Whitney discs for all pairs of crossings but one for each index are
embedded in an open set, the moves across them leave, after a homeomorphism with compact support
there away from the surviving crossings, one common point of each dual pair of cores and none of
the others.

## Main results

* `SimplyConnectedFour.signedCount_of_dual`: the counts.
* `SimplyConnectedFour.exists_homeomorph_of_whitneyDiscs`: the moves.
-/

open Set Function Topology Metric Manifold AlgebraicTopology SingularHomology
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : ClosedFour} {ι : Type} [DecidableEq ι] {F G : ι → SphereModel → M.carrier}

/-- **The signed counts of families with dual classes.** -/
theorem signedCount_of_dual (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hH' : ∀ j, Subsingleton (integralH1 ↥(sphereCore (G j))ᶜ))
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {γ : H₂ S2} (hγ : ∀ y, ∃ k : ℤ, y = k • γ)
    (hd : ∀ i j, Q (push₂ (hF i).coreMap γ) (push₂ (hG j).coreMap γ) = if i = j then 1 else 0)
    (i j : ι) (o o' : S2) (hN : F i (-o, 0) ∉ sphereCore (G j)) (P : Finset ℂ)
    (hP : ∀ z, chartTube (F i) o (z, 0) ∈ sphereCore (G j) ↔ z ∈ P)
    (hr : ∀ z ∈ P, chartTube (F i) o (z, 0) ∈ range (chartTube (G j) o')) (D : ℂ → ℂ →L[ℝ] ℂ)
    (hD : ∀ z ∈ P, HasFDerivAt (fun w => crossingNormal (F i) (G j) o o' (w, 0)) (D z) z)
    (hdet : ∀ z ∈ P, (D z).det ≠ 0) :
    (i = j → (∑ z ∈ P, planeSign (D z)).natAbs = 1) ∧
      (i ≠ j → ∑ z ∈ P, planeSign (D z) = 0) := by
  obtain ⟨ε, hε, he⟩ := (hF i).sum_planeSign_eq_form (hG j) (hH' j) hQ hγ hN hP hr hD hdet
  rw [he, hd i j]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos h, mul_one]
    exact Int.isUnit_iff_natAbs_eq.1 hε
  · rw [if_neg h, mul_zero]

omit [DecidableEq ι] in
/-- **All Whitney moves at once**: if `q k` embeds a neighbourhood `N k` of the whole disc into
`O`, reading the two unions of cores as the sheets, and the crossings off the corners are one for
each index, a homeomorphism with compact support in `O` away from these leaves only them. -/
theorem exists_homeomorph_of_whitneyDiscs {O : Set M.carrier}
    (hFd : Pairwise fun i j => Disjoint (sphereCore (F i)) (sphereCore (F j)))
    (hGd : Pairwise fun i j => Disjoint (sphereCore (G i)) (sphereCore (G j)))
    {κ : Type*} [Finite κ] {q : κ → ℂ × ℂ → M.carrier} {N : κ → Set (ℂ × ℂ)}
    (hN : ∀ k, IsOpen (N k)) (hD : ∀ k, whitneyDisc ×ˢ ({0} : Set ℂ) ⊆ N k)
    (hq : ∀ k, IsOpenEmbedding ((N k).domRestrict (q k)))
    (hA : ∀ k, ∀ z ∈ N k, (q k z ∈ ⋃ i, sphereCore (F i) ↔ z ∈ sheet))
    (hB : ∀ k, ∀ z ∈ N k, (q k z ∈ ⋃ j, sphereCore (G j) ↔ z ∈ sheet'))
    (hqO : ∀ k, MapsTo (q k) (N k) O) (hdisj : Pairwise (Disjoint on fun k => q k '' N k))
    {p : ι → S2} (hp : ∀ i, F i (p i, 0) ∈ sphereCore (G i))
    (hleft : ((⋃ i, sphereCore (F i)) ∩ ⋃ j, sphereCore (G j)) \
      ⋃ k, q k '' {((-1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))} = range fun i => F i (p i, 0)) :
    ∃ (φ : M.carrier ≃ₜ M.carrier) (C : Set M.carrier), IsCompact C ∧ C ⊆ O ∧ EqOn φ id Cᶜ ∧
      (∀ i, ∃ x : S2, F i (x, 0) ∈ sphereCore (G i) ∧ F i (x, 0) ∉ C ∧
        sphereCore (F i) ∩ φ '' sphereCore (G i) = {F i (x, 0)}) ∧
      Pairwise fun i j => Disjoint (sphereCore (F i)) (φ '' sphereCore (G j)) := by
  obtain ⟨φ, ⟨K, hK, hKsub, hfix⟩, hmeet⟩ := exists_homeomorph_whitneyMove hN hD hq hA hB hdisj
  rw [hleft] at hmeet
  have hcore : ∀ i, F i (p i, 0) ∈ sphereCore (F i) := fun i => ⟨_, rfl, rfl⟩
  have hoff : ∀ i, F i (p i, 0) ∉ K := fun i hiK => by
    obtain ⟨k, z, hz, he⟩ := mem_iUnion.1 (hKsub hiK)
    have hzz : z ∈ sheet ∩ sheet' :=
      ⟨(hA k z hz).1 (he ▸ mem_iUnion.2 ⟨i, hcore i⟩),
        (hB k z hz).1 (he ▸ mem_iUnion.2 ⟨i, hp i⟩)⟩
    rw [DiscEmbedding.sheet_inter_sheet'] at hzz
    exact (hleft.symm.subset (mem_range_self i)).2 (mem_iUnion.2 ⟨k, z, hzz, he⟩)
  -- a common point of two cores after the move
  have hcommon : ∀ i j x, x ∈ sphereCore (F i) → x ∈ φ '' sphereCore (G j) →
      j = i ∧ x = F i (p i, 0) := by
    intro i j x hxF hxG
    obtain ⟨i', rfl⟩ : x ∈ range fun i => F i (p i, 0) := hmeet.subset
      ⟨mem_iUnion.2 ⟨i, hxF⟩, image_mono (subset_iUnion (fun j => sphereCore (G j)) j) hxG⟩
    obtain rfl : i' = i := by
      by_contra h
      exact disjoint_left.1 (hFd h) (hcore i') hxF
    obtain ⟨y, hy, hyx⟩ := hxG
    have hy' : y = F i' (p i', 0) := φ.injective (hyx.trans (hfix _ (hoff i')).symm)
    refine ⟨?_, rfl⟩
    by_contra h
    exact disjoint_left.1 (hGd h) hy (hy' ▸ hp i')
  refine ⟨φ, K, hK, hKsub.trans (iUnion_subset fun k => (hqO k).image_subset), hfix, fun i =>
    ⟨p i, hp i, hoff i, Subset.antisymm (fun x hx => (hcommon i i x hx.1 hx.2).2) ?_⟩,
    fun i j hij => disjoint_left.2 fun x hx hx' => hij (hcommon i j x hx hx').1.symm⟩
  rintro x (rfl : x = _)
  exact ⟨hcore i, _, hp i, hfix _ (hoff i)⟩

end SimplyConnectedFour

end
