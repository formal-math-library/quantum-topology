/-
Listed presentations of finitely presented groups.
-/
import Canon.Lemmas.LowDimensionalTopology.Presentation.Basic
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Listed presentations and finite presentability

A group is finitely presented exactly when it is the group of a listed presentation.

## Main results

* `LowDimensionalTopology.isFinitelyPresented_iff_exists_listed`.
-/

open NormalSurfaces.Conjugacy (GenWord relatorSet)

namespace LowDimensionalTopology

/-- The group of a listed presentation is finitely presented. -/
theorem isFinitelyPresented_listedGroup (P : Presentation) :
    Group.IsFinitelyPresented (listedGroup P) := by
  let φ : FreeGroup (Fin P.1) →* listedGroup P :=
    (PresentedGroup.mk _).comp (FreeGroup.map Fin.val)
  let s : FreeGroup ℕ →* FreeGroup (Fin P.1) :=
    FreeGroup.lift fun k => if h : k < P.1 then FreeGroup.of ⟨k, h⟩ else 1
  have hφs : φ.comp s = PresentedGroup.mk (relations P) := FreeGroup.ext_hom _ _ fun k => by
    by_cases h : k < P.1
    · simp [φ, s, h]
    · simpa [φ, s, h] using (PresentedGroup.one_of_mem (rels := relations P)
        (x := FreeGroup.of k) (Or.inr ⟨k, not_lt.1 h, rfl⟩)).symm
  have hsφ : s.comp (FreeGroup.map Fin.val) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun i => by simp [s]
  refine ⟨P.1, φ, fun g => ?_, s '' relatorSet P.2, ?_, le_antisymm ?_ fun y hy => ?_⟩
  · obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ g
    exact ⟨s y, DFunLike.congr_fun hφs y⟩
  · exact (List.finite_toSet _).image _
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨r, hr, rfl⟩
    exact (DFunLike.congr_fun hφs r).trans (PresentedGroup.one_of_mem (Or.inl hr))
  · have hy' : FreeGroup.map Fin.val y ∈ Subgroup.normalClosure (relations P) :=
      PresentedGroup.mk_eq_one_iff.1 hy
    have hle : relations P ⊆ (Subgroup.normalClosure (s '' relatorSet P.2)).comap s := by
      rintro r (hr | ⟨k, hk, rfl⟩)
      · exact Subgroup.subset_normalClosure ⟨r, hr, rfl⟩
      · simp [s, not_lt.2 hk]
    have h := Subgroup.normalClosure_le_normal hle hy'
    rwa [Subgroup.mem_comap, ← MonoidHom.comp_apply, hsφ] at h

/-- **A group is finitely presented exactly when it is the group of a listed presentation.** -/
theorem isFinitelyPresented_iff_exists_listed {G : Type*} [Group G] :
    Group.IsFinitelyPresented G ↔ ∃ P : Presentation, Nonempty (listedGroup P ≃* G) := by
  refine ⟨fun h => ?_, fun ⟨P, ⟨e⟩⟩ =>
    have := isFinitelyPresented_listedGroup P
    Group.IsFinitelyPresented.equiv e⟩
  obtain ⟨n, φ, hφ, S, hS, hker⟩ := h.out
  let L : List GenWord := hS.toFinset.toList.map fun r => (FreeGroup.map Fin.val r).toWord
  let f : FreeGroup ℕ →* G :=
    FreeGroup.lift fun k => φ (if h : k < n then FreeGroup.of ⟨k, h⟩ else 1)
  have hf : ∀ y, f (FreeGroup.map Fin.val y) = φ y := DFunLike.congr_fun
    (FreeGroup.ext_hom (f.comp (FreeGroup.map Fin.val)) φ fun i => by simp [f])
  have hrel : ∀ r ∈ relations (n, L), f r = 1 := by
    rintro r (hr | ⟨k, hk, rfl⟩)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
      rw [FreeGroup.mk_toWord, hf]
      exact MonoidHom.mem_ker.1
        (hker ▸ Subgroup.subset_normalClosure (hS.mem_toFinset.1 (Finset.mem_toList.1 ht)))
    · simp [f, not_lt.2 (show n ≤ k from hk)]
  refine ⟨(n, L), ⟨MulEquiv.ofBijective (PresentedGroup.toGroup hrel) ⟨?_, fun g => ?_⟩⟩⟩
  · rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ g
    let z : FreeGroup (Fin n) :=
      FreeGroup.lift (fun k => if h : k < n then FreeGroup.of ⟨k, h⟩ else 1) y
    have hz : PresentedGroup.mk (relations (n, L)) (FreeGroup.map Fin.val z) =
        PresentedGroup.mk _ y := DFunLike.congr_fun (FreeGroup.ext_hom
      (((PresentedGroup.mk (relations (n, L))).comp (FreeGroup.map Fin.val)).comp
        (FreeGroup.lift fun k => if h : k < n then FreeGroup.of ⟨k, h⟩ else 1))
      (PresentedGroup.mk _) fun k => by
        by_cases hk : k < n
        · simp [hk]
        · simpa [hk] using (PresentedGroup.one_of_mem (rels := relations (n, L))
            (x := FreeGroup.of k) (Or.inr ⟨k, not_lt.1 hk, rfl⟩)).symm) y
    rw [← hz]
    have hle : Subgroup.normalClosure S ≤ ((PresentedGroup.mk (relations (n, L))).comp
        (FreeGroup.map Fin.val)).ker := Subgroup.normalClosure_le_normal fun r hr =>
      PresentedGroup.one_of_mem (Or.inl (List.mem_map.2 ⟨_, List.mem_map.2
        ⟨r, Finset.mem_toList.2 (hS.mem_toFinset.2 hr), rfl⟩, FreeGroup.mk_toWord⟩))
    have hfz : φ z = 1 := (DFunLike.congr_fun (FreeGroup.ext_hom
      (φ.comp (FreeGroup.lift fun k => if h : k < n then FreeGroup.of ⟨k, h⟩ else 1)) f
      fun k => by simp [f]) y).trans hg
    exact hle (hker ▸ MonoidHom.mem_ker.2 hfz)
  · obtain ⟨y, rfl⟩ := hφ g
    exact ⟨PresentedGroup.mk _ (FreeGroup.map Fin.val y), hf y⟩

end LowDimensionalTopology
