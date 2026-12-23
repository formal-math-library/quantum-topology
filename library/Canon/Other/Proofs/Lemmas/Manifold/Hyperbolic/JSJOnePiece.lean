import Canon.Other.Proofs.Lemmas.Manifold.GeometricDecomposition
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.JSJSum
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Manifold.Hyperbolic.JSJVolume

/-!
# The volume of a space that needs no cutting

When the empty family is a geometric decomposition it is the only minimal one, so the total volume
of a connected hyperbolic space is its hyperbolic volume and that of a sum of two is the sum.

## Main results

* `Canon.hasJSJVolume_iff_of_isHyperbolicPiece`
* `Canon.hasJSJVolume_iff_hasHyperbolicVolume`
* `Canon.hasJSJVolume_sum_iff_of_isHyperbolicPiece`
-/

open Set

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- If the empty family is a geometric decomposition, it is the only minimal one. -/
theorem IsMinimalGeometricDecomposition.eq_empty {T : Set (Set M)}
    (hT : IsMinimalGeometricDecomposition T) (h : IsGeometricDecomposition (∅ : Set (Set M))) :
    T = ∅ :=
  subset_empty_iff.1 (hT.2 h (empty_subset T))

/-- If the empty family is a geometric decomposition, the total volumes are the sums of the
volumes of the components. -/
theorem hasJSJVolume_iff_of_isGeometricDecomposition_empty
    (h : IsGeometricDecomposition (∅ : Set (Set M))) {v : ℝ} :
    HasJSJVolume M v ↔ ∃ (pieces : Finset (Set M)) (vol : Set M → ℝ),
      ↑pieces = decompositionPieces (∅ : Set (Set M)) ∧
      (∀ P ∈ pieces, IsSeifertFibred P → vol P = 0) ∧
      (∀ P ∈ pieces, ¬IsSeifertFibred P → HasHyperbolicVolume (manifoldInterior 3 P) (vol P)) ∧
      v = ∑ P ∈ pieces, vol P := by
  constructor
  · rintro ⟨T, hT, hv⟩
    obtain rfl := hT.eq_empty h
    exact hv
  · exact fun hv => ⟨∅, ⟨h, fun y _ _ => empty_subset y⟩, hv⟩

/-- For a connected hyperbolic space that is not Seifert fibred the total volume is exactly the
hyperbolic volume of its interior. -/
theorem hasJSJVolume_iff_of_isHyperbolicPiece [ConnectedSpace M]
    (hh : IsHyperbolicThreeManifold (manifoldInterior 3 (univ : Set M)))
    (hs : ¬IsSeifertFibred (univ : Set M)) {v : ℝ} :
    HasJSJVolume M v ↔ HasHyperbolicVolume (manifoldInterior 3 (univ : Set M)) v := by
  rw [hasJSJVolume_iff_of_isGeometricDecomposition_empty
    (isGeometricDecomposition_empty_iff.2 (Or.inr hh)), decompositionPieces_empty_eq]
  constructor
  · rintro ⟨pieces, vol, hp, -, h₁, rfl⟩
    obtain rfl : pieces = {univ} := Finset.coe_injective (by simpa using hp)
    simpa using h₁ univ (Finset.mem_singleton_self _) hs
  · intro hv
    refine ⟨{univ}, fun _ => v, Finset.coe_singleton _, fun P hP h => ?_, fun P hP _ => ?_,
      by simp⟩
    · rw [Finset.mem_singleton.1 hP] at h
      exact absurd h hs
    · rwa [Finset.mem_singleton.1 hP]

/-- A hyperbolic manifold that is not Seifert fibred has for total volume its hyperbolic volume,
and no other. -/
theorem hasJSJVolume_iff_hasHyperbolicVolume (hM : IsHyperbolicThreeManifold M)
    (hs : ¬IsSeifertFibred M) {v : ℝ} : HasJSJVolume M v ↔ HasHyperbolicVolume M v := by
  obtain ⟨Γ, hΓ⟩ := hM
  have := hΓ.connectedSpace
  have hu : manifoldInterior 3 (univ : Set M) = univ :=
    (hΓ.congr (Homeomorph.Set.univ M).symm).manifoldInterior_eq_univ
  let e : manifoldInterior 3 (univ : Set M) ≃ₜ M :=
    ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _)).trans (Homeomorph.Set.univ M)
  rw [hasJSJVolume_iff_of_isHyperbolicPiece ⟨Γ, hΓ.congr e.symm⟩
    fun h => hs (h.of_homeomorph (Homeomorph.Set.univ M))]
  exact ⟨fun h => h.congr e, fun h => h.congr e.symm⟩

/-- For two connected hyperbolic spaces that are not Seifert fibred the total volumes of the sum
are exactly the sums of their hyperbolic volumes. -/
theorem hasJSJVolume_sum_iff_of_isHyperbolicPiece [ConnectedSpace M] [ConnectedSpace N]
    (hM : IsHyperbolicThreeManifold (manifoldInterior 3 (univ : Set M)))
    (hM' : ¬IsSeifertFibred (univ : Set M))
    (hN : IsHyperbolicThreeManifold (manifoldInterior 3 (univ : Set N)))
    (hN' : ¬IsSeifertFibred (univ : Set N)) {x : ℝ} :
    HasJSJVolume (M ⊕ N) x ↔ ∃ v w : ℝ, HasHyperbolicVolume (manifoldInterior 3 (univ : Set M)) v ∧
      HasHyperbolicVolume (manifoldInterior 3 (univ : Set N)) w ∧ x = v + w := by
  classical
  set l := (range Sum.inl : Set (M ⊕ N))
  set r := (range Sum.inr : Set (M ⊕ N))
  let el : (univ : Set M) ≃ₜ l := (Homeomorph.Set.univ M).trans inlHomeomorph
  let er : (univ : Set N) ≃ₜ r := (Homeomorph.Set.univ N).trans inrHomeomorph
  have hne : l ≠ r := range_inl_ne_range_inr
  have hl : ¬IsSeifertFibred l := fun h => hM' (h.of_homeomorph el.symm)
  have hr : ¬IsSeifertFibred r := fun h => hN' (h.of_homeomorph er.symm)
  have he : IsGeometricDecomposition (∅ : Set (Set (M ⊕ N))) :=
    ⟨finite_empty, pairwiseDisjoint_empty, by simp, by
      rw [decompositionPieces_empty_sum]
      rintro P (rfl | rfl)
      exacts [Or.inr (IsHyperbolicThreeManifold.congr hM (manifoldInteriorHomeomorph 3 el)),
        Or.inr (IsHyperbolicThreeManifold.congr hN (manifoldInteriorHomeomorph 3 er))]⟩
  rw [hasJSJVolume_iff_of_isGeometricDecomposition_empty he, decompositionPieces_empty_sum]
  constructor
  · rintro ⟨pieces, vol, hp, -, h₁, rfl⟩
    obtain rfl : pieces = {l, r} := Finset.coe_injective (by simpa [l, r] using hp)
    exact ⟨vol l, vol r, (h₁ l (by simp) hl).congr (manifoldInteriorHomeomorph 3 el.symm),
      (h₁ r (by simp) hr).congr (manifoldInteriorHomeomorph 3 er.symm), Finset.sum_pair hne⟩
  · rintro ⟨v, w, hv, hw, rfl⟩
    refine ⟨{l, r}, fun P => if P = l then v else w, by simp [l, r], fun P hP h => ?_,
      fun P hP _ => ?_, by simp [Finset.sum_pair hne, hne.symm]⟩
    · rcases Finset.mem_insert.1 hP with rfl | hP
      · exact absurd h hl
      · obtain rfl := Finset.mem_singleton.1 hP
        exact absurd h hr
    · rcases Finset.mem_insert.1 hP with rfl | hP
      · simpa using hv.congr (manifoldInteriorHomeomorph 3 el)
      · obtain rfl := Finset.mem_singleton.1 hP
        simpa [hne.symm] using hw.congr (manifoldInteriorHomeomorph 3 er)

end Canon
