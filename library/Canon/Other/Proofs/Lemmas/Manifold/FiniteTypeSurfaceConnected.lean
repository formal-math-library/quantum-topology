import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Skein.Curves

/-!
# Surfaces of finite type are connected

A surface of finite type is a closed connected surface without finitely many points, so it is
connected: finitely many points do not separate a surface and do not exhaust it.
-/

noncomputable section

open Set

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A finite set does not exhaust a non-empty manifold modelled on a non-trivial space. -/
lemma compl_nonempty_of_finite (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [T1Space S] [Nonempty S] {V : Set S}
    (hV : V.Finite) : Vᶜ.Nonempty := by
  by_contra h
  obtain ⟨x⟩ := ‹Nonempty S›
  have : Finite S := by
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact Set.finite_univ_iff.1 (h ▸ hV)
  have hx : IsOpen ({x} : Set S) := isOpen_discrete _
  have := (chartAt E x).isOpen_image_of_subset_source hx
    (singleton_subset_iff.2 (mem_chart_source E x))
  rw [image_singleton] at this
  exact not_isOpen_singleton _ this

/-- A surface of finite type is connected. -/
theorem IsFiniteTypeSurface.connectedSpace (h : IsFiniteTypeSurface I F) : ConnectedSpace F := by
  obtain ⟨-, S, _, _, -, ht, hc, -, V, ⟨φ⟩⟩ := h
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have : Nonempty S := hc.toNonempty
  have hpre : IsPreconnected ((V : Set S)ᶜ) := by
    rw [compl_eq_univ_sdiff]
    exact isPreconnected_diff_finite hrank isOpen_univ isPreconnected_univ V.finite_toSet
  have : ConnectedSpace ↥((V : Set S)ᶜ) := isConnected_iff_connectedSpace.1
    ⟨compl_nonempty_of_finite (EuclideanSpace ℝ (Fin 2)) V.finite_toSet, hpre⟩
  exact φ.symm.surjective.connectedSpace φ.symm.continuous

end Canon
