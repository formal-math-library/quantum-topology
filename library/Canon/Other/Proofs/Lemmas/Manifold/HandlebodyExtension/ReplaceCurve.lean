import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabSides
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.ThinSlabs

/-!
# Replacing one curve of a system of slabs

Let slabs cut a body into balls, let `γ` be a banded circle of the surface off their middle rims,
and let a closed part `P` of the surface, with frontier among `γ` and the middle rims, lie on one
side of the middle rim `c j`. Then a slab with middle rim `γ` may take the place of the slab of
`c j`: once it is added, the two faces of the old slab are in different balls.

## Main results

* `SlabsInBody.exists_insert_separating`, `SlabsInBody.exists_replace_band`,
  `SlabsInBody.exists_replace`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ} {e : Fin m → Slab → X}
  {U F : Set X} {c : Fin m → Set X}

namespace SlabsInBody

variable (h : SlabsInBody e U F)
include h

/-- A banded circle bounding, with some of the middle rims, a region on one side of `c j`, and
missing the rims of all slabs, gives a further slab with this band which puts the two faces of
the slab of `c j` into different balls. -/
theorem exists_insert_separating
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i)
    {a : E2 × ℝ → X} (ha : ContinuousOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hai : InjOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (haF : MapsTo a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) F)
    (hoff : ∀ q ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ l (w : Slab), ‖(w.1 : E2)‖ = 1 →
      a q ≠ e l w)
    {P O : Set X} (hP : IsClosed P) (hO : IsOpen O)
    (hOP : O ∩ F = P \ ((fun u => a (u, 0)) '' sphere 0 1 ∪ ⋃ i, c i))
    {j : Fin m} (hjP : c j ⊆ P) (hin : (c j ∩ closure (P \ c j)).Nonempty)
    (hout : (c j ∩ closure (F \ P)).Nonempty) :
    ∃ s : Slab → X, SlabsInBody (Fin.cons s e : Fin (m + 1) → Slab → X) U F ∧
      (∀ z ∈ slabComplement (Fin.cons s e : Fin (m + 1) → Slab → X) U,
        Nonempty (connectedComponentIn (slabComplement (Fin.cons s e) U) z ≃ₜ
          closedBall (0 : E3) 1)) ∧
      (∀ w : Slab, ‖(w.1 : E2)‖ = 1 → s w = a ((w.1 : E2), (w.2 : ℝ) / 2)) ∧
      ∀ z w, slabFace (Fin.cons s e : Fin (m + 1) → Slab → X) (j.succ, false) w ∉
        connectedComponentIn (slabComplement (Fin.cons s e) U)
          (slabFace (Fin.cons s e : Fin (m + 1) → Slab → X) (j.succ, true) z) := by
  classical
  obtain ⟨s, h₂, hsa, hball₂⟩ := h.exists_insert hball ha hai haF hoff
  have hs := image_middleRim_eq hsa
  set γ := (fun u => a (u, 0)) '' sphere (0 : E2) 1
  have hc₂ : ∀ k, (Fin.cons s e : Fin (m + 1) → Slab → X) k ''
      {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = (Fin.cons γ c : Fin (m + 1) → Set X) k :=
    Fin.cases (by simpa using hs) fun k => by simpa using hc k
  have hU : ⋃ k, (Fin.cons γ c : Fin (m + 1) → Set X) k = γ ∪ ⋃ i, c i := by
    ext x
    simp
  have hOP₂ : O ∩ F = P \ ⋃ k, (Fin.cons γ c : Fin (m + 1) → Set X) k := hU ▸ hOP
  have hiff := h₂.sideRim_subset_iff_not hc₂ hP hO hOP₂ j.succ (by simpa using hjP)
    (by simpa using hin) (by simpa using hout)
  refine ⟨s, h₂, hball₂, hsa, fun z w hm => ?_⟩
  have := h₂.sideRim_subset_iff_of_mem_component hc₂ hP hO hOP₂ hball₂ hm
  tauto

/-- A banded circle bounding, with some of the middle rims, a region on one side of `c j`, and
missing the rims of all slabs, gives a slab with this band which may take the place of that of
`c j`. -/
theorem exists_replace_band
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i)
    {a : E2 × ℝ → X} (ha : ContinuousOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hai : InjOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (haF : MapsTo a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) F)
    (hoff : ∀ q ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ l (w : Slab), ‖(w.1 : E2)‖ = 1 →
      a q ≠ e l w)
    {P O : Set X} (hP : IsClosed P) (hO : IsOpen O)
    (hOP : O ∩ F = P \ ((fun u => a (u, 0)) '' sphere 0 1 ∪ ⋃ i, c i))
    {j : Fin m} (hjP : c j ⊆ P) (hin : (c j ∩ closure (P \ c j)).Nonempty)
    (hout : (c j ∩ closure (F \ P)).Nonempty) :
    ∃ s : Slab → X, SlabsInBody (update e j s) U F ∧
      (∀ z ∈ slabComplement (update e j s) U,
        Nonempty (connectedComponentIn (slabComplement (update e j s) U) z ≃ₜ
          closedBall (0 : E3) 1)) ∧
      ∀ w : Slab, ‖(w.1 : E2)‖ = 1 → s w = a ((w.1 : E2), (w.2 : ℝ) / 2) := by
  classical
  obtain ⟨s, h₂, hball₂, hsa, hsep⟩ :=
    h.exists_insert_separating hball hc ha hai haF hoff hP hO hOP hjP hin hout
  obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  have hmerge := h₂.forall_nonempty_homeomorph_of_merge hball₂ (i₀ := j.succ)
    (hsep ⟨θ, sphere_subset_closedBall hθ⟩ ⟨θ, sphere_subset_closedBall hθ⟩)
  -- the new slab takes the number of the old one
  set σ : Fin m → Fin (m + 1) := fun k => if k = j then 0 else k.succ with hσ
  have hσi : Injective σ := fun k l hkl => by
    simp only [hσ] at hkl
    split_ifs at hkl with hk hl hl
    · exact hk.trans hl.symm
    · exact absurd hkl.symm (Fin.succ_ne_zero _)
    · exact absurd hkl (Fin.succ_ne_zero _)
    · exact Fin.succ_injective _ hkl
  have hσr : range σ = range j.succ.succAbove := by
    rw [Fin.range_succAbove]
    ext k
    simp only [mem_range, mem_compl_iff, mem_singleton_iff, hσ]
    constructor
    · rintro ⟨l, rfl⟩
      split_ifs with hl
      · exact (Fin.succ_ne_zero j).symm
      · exact fun h' => hl (Fin.succ_injective _ h')
    · intro hk
      cases k using Fin.cases with
      | zero => exact ⟨j, if_pos rfl⟩
      | succ l => exact ⟨l, if_neg fun h' => hk (congrArg Fin.succ h')⟩
  have hupd : update e j s = (Fin.cons s e : Fin (m + 1) → Slab → X) ∘ σ := funext fun k => by
    rcases eq_or_ne k j with rfl | hk <;> simp [σ, *]
  refine ⟨s, hupd ▸ h₂.comp hσi, ?_, hsa⟩
  rw [hupd, slabComplement_comp_eq hσr]
  exact hmerge

/-- A banded circle bounding, with some of the middle rims, a region on one side of `c j` may
take the place of `c j`. -/
theorem exists_replace
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i)
    {a : E2 × ℝ → X} (ha : ContinuousOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hai : InjOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (haF : MapsTo a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) F)
    (hac : ∀ i, Disjoint (a '' (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1)) (c i))
    {P O : Set X} (hP : IsClosed P) (hO : IsOpen O)
    (hOP : O ∩ F = P \ ((fun u => a (u, 0)) '' sphere 0 1 ∪ ⋃ i, c i))
    {j : Fin m} (hjP : c j ⊆ P) (hin : (c j ∩ closure (P \ c j)).Nonempty)
    (hout : (c j ∩ closure (F \ P)).Nonempty) :
    ∃ e' : Fin m → Slab → X, SlabsInBody e' U F ∧
      (∀ z ∈ slabComplement e' U,
        Nonempty (connectedComponentIn (slabComplement e' U) z ≃ₜ closedBall (0 : E3) 1)) ∧
      ∀ i, e' i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
        update c j ((fun u => a (u, 0)) '' sphere 0 1) i := by
  classical
  obtain ⟨e₁, h₁, hball₁, hc₁, hthin⟩ := h.exists_thin hball hc
    (((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn ha) hac
  obtain ⟨s, h', hball', hsa⟩ := h₁.exists_replace_band hball₁ hc₁ ha hai haF
    (fun q hq l w hw heq => hthin l w hw ⟨q, hq, heq⟩) hP hO hOP hjP hin hout
  refine ⟨_, h', hball', fun k => ?_⟩
  rcases eq_or_ne k j with rfl | hk
  · rw [update_self, update_self]
    exact image_middleRim_eq hsa
  · rw [update_of_ne hk, update_of_ne hk]
    exact hc₁ k

end SlabsInBody

end Canon
