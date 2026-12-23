/-
The petal at a boundary point of a disc.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Collar
import Canon.Lemmas.Jordan.ArcOffFinite

/-!
# The petal at a boundary point of a disc

* `MarkedSurface.IsDisk.exists_petal`: at a point `p` of the boundary circle of a closed disc
  there is a smaller closed disc in it, bounded by an arc of the circle from `p` and a crosscut,
  which meets a given closed set at most in `p`, provided that set meets the circle in finitely
  many points.

The disc is parametrised by the closed unit disc; there the petal is the closed Jordan domain
between an arc of the unit circle and the inner side of its collar
(`MarkedSurface.exists_outer_collar`), which the picture of the closed set meets at most in
the picture of `p`.
-/

open Set Topology Metric

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- **The petal.**  Let `p` be a point of the boundary circle `C` of a closed disc `B`, and let
the closed set `K₀` meet `C` in finitely many points.  Then there are an arc `γ` of `C` from `p`
to a point `b` and a crosscut `β` of `B` from `p` to `b` such that `γ ∪ β` bounds a closed disc
`E` in `B`, the petal, which meets `K₀` at most in `p`. -/
theorem IsDisk.exists_petal {B C K₀ : Set S} {p : S} (hB : IsDisk B C) (hp : p ∈ C)
    (hK₀ : IsClosed K₀) (hfin : (K₀ ∩ C).Finite) :
    ∃ (γ β E : Set S) (b : S), Jordan.IsArc γ p b ∧ γ ⊆ C ∧ Jordan.IsArc β p b ∧ β ⊆ B ∧
      β ∩ C = {p, b} ∧ IsDisk E (γ ∪ β) ∧ E ⊆ B ∧ E ∩ K₀ ⊆ {p} := by
  obtain ⟨φ, ψ, hφ, hψ, hψφ, hφψ, hψB, hφB, hφC, -⟩ := hB.exists_param
  have hCB : C ⊆ B := by
    rw [← hφC, ← hφB]
    exact image_mono sphere_subset_closedBall
  have hpB : p ∈ B := hCB hp
  have hψC : ∀ x ∈ B, (x ∈ C ↔ ψ x ∈ sphere (0 : ℂ) 1) := by
    intro x hx
    constructor
    · intro hxC
      rw [← hφC] at hxC
      obtain ⟨z, hz, rfl⟩ := hxC
      rwa [hψφ z (sphere_subset_closedBall hz)]
    · intro h
      rw [← hφC]
      exact ⟨ψ x, h, hφψ x hx⟩
  have hφinj : InjOn φ (closedBall 0 1) := fun z hz w hw h => by
    rw [← hψφ z hz, ← hψφ w hw, h]
  -- the picture of `K₀` in the closed unit disc
  have hBc : IsCompact B := hφB ▸ (isCompact_closedBall 0 1).image_of_continuousOn hφ
  have hKcl : IsClosed (ψ '' (K₀ ∩ B)) :=
    ((hBc.inter_left hK₀).image_of_continuousOn (hψ.mono inter_subset_right)).isClosed
  -- an arc of the unit circle from the picture of `p`, off the picture of `K₀`
  obtain ⟨γ', Γ', z₁, hγ', hΓ', hun, hint, hγF⟩ :=
    (Jordan.isJordanCurve_sphere one_pos).exists_arcs_of_finite ((hψC p hpB).1 hp)
      (hfin.image ψ)
  have hKγ : ψ '' (K₀ ∩ B) ∩ γ' ⊆ {ψ p} := by
    rintro z ⟨⟨x, ⟨hxK, hxB⟩, rfl⟩, hzγ⟩
    have hxC : x ∈ C := (hψC x hxB).2 (hun ▸ Or.inl hzγ)
    exact hγF ⟨hzγ, x, ⟨hxK, hxC⟩, rfl⟩
  have hz₁K : z₁ ∉ ψ '' (K₀ ∩ B) := fun h => hγ'.ne (hKγ ⟨h, hγ'.right_mem⟩).symm
  -- the collar of this arc
  obtain ⟨α', τ, e, hα', hα'in, -, -, hKcell⟩ := exists_outer_collar hKcl hγ' hΓ' hint
    ((finite_singleton _).subset hKγ) (fun x hx hxa _ => (hxa (hKγ hx)).elim)
  rw [hun, Jordan.inside_sphere one_pos] at hα'in
  have hγs : γ' ⊆ sphere (0 : ℂ) 1 := hun ▸ subset_union_left
  have hα'cl : α' ⊆ closedBall (0 : ℂ) 1 := fun z hz => by
    rcases hα'in hz with h | h
    · exact ball_subset_closedBall h
    · rcases h with rfl | rfl
      · exact sphere_subset_closedBall (hγs hγ'.left_mem)
      · exact sphere_subset_closedBall (hγs hγ'.right_mem)
  have hα's : ∀ z ∈ α', z ∈ sphere (0 : ℂ) 1 → z ∈ ({ψ p, z₁} : Set ℂ) := fun z hz hzs => by
    rcases hα'in hz with h | h
    · exact absurd (mem_sphere_iff_norm.1 hzs) (by
        have := mem_ball_zero_iff.1 h
        rw [sub_zero]
        exact this.ne)
    · exact h
  have hint' : γ' ∩ α' = {ψ p, z₁} := by
    apply Subset.antisymm
    · rintro z ⟨hzγ, hzα⟩
      exact hα's z hzα (hγs hzγ)
    · rintro z (rfl | rfl)
      · exact ⟨hγ'.left_mem, hα'.left_mem⟩
      · exact ⟨hγ'.right_mem, hα'.right_mem⟩
  have hJ' : Jordan.IsJordanCurve (γ' ∪ α') := hγ'.isJordanCurve_union hα'.symm hint'
  have hcut : Jordan.IsCut (sphere (0 : ℂ) 1) γ' Γ' α' (ψ p) z₁ :=
    ⟨Jordan.isJordanCurve_sphere one_pos, hγ', hΓ', hun, hint, hα',
      by rw [Jordan.inside_sphere one_pos]; exact hα'in⟩
  have hcell : Jordan.cell (γ' ∪ α') ⊆ closedBall (0 : ℂ) 1 := by
    have := hcut.cell_left_subset
    rwa [cell_sphere] at this
  have hKc : ψ '' (K₀ ∩ B) ∩ Jordan.cell (γ' ∪ α') ⊆ {ψ p} := by
    intro z hz
    rcases hKcell hz with h | h
    · obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 h
      exact absurd (Or.inl (hKγ hx.1)) hx.2
    · rcases h with rfl | rfl
      · rfl
      · exact absurd hz.1 hz₁K
  have hφp : φ (ψ p) = p := hφψ p hpB
  refine ⟨φ '' γ', φ '' α', φ '' Jordan.cell (γ' ∪ α'), φ z₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hγ'.image (hφ.mono (hγs.trans sphere_subset_closedBall))
      (hφinj.mono (hγs.trans sphere_subset_closedBall))
    rwa [hφp] at this
  · rw [← hφC]
    exact image_mono hγs
  · have := hα'.image (hφ.mono hα'cl) (hφinj.mono hα'cl)
    rwa [hφp] at this
  · rw [← hφB]
    exact image_mono hα'cl
  · apply Subset.antisymm
    · rintro _ ⟨⟨z, hz, rfl⟩, hxC⟩
      have h1 : z ∈ sphere (0 : ℂ) 1 := by
        have := (hψC _ (hφB ▸ mem_image_of_mem φ (hα'cl hz))).1 hxC
        rwa [hψφ z (hα'cl hz)] at this
      rcases hα's z hz h1 with rfl | rfl
      · exact Or.inl hφp
      · exact Or.inr rfl
    · rintro x (rfl | rfl)
      · exact ⟨⟨ψ x, hα'.left_mem, hφp⟩, hp⟩
      · exact ⟨mem_image_of_mem φ hα'.right_mem, hφC ▸ mem_image_of_mem φ (hγs hγ'.right_mem)⟩
  · have := (isDisk_cell hJ').image_of_injOn (hφ.mono hcell) (hφinj.mono hcell)
    rwa [image_union] at this
  · rw [← hφB]
    exact image_mono hcell
  · rintro _ ⟨⟨z, hz, rfl⟩, hxK⟩
    have hzB : φ z ∈ B := hφB ▸ mem_image_of_mem φ (hcell hz)
    have h1 : z ∈ ψ '' (K₀ ∩ B) := ⟨φ z, ⟨hxK, hzB⟩, hψφ z (hcell hz)⟩
    rw [hKc ⟨h1, hz⟩]
    exact hφp

end MarkedSurface
