/-
The value of a state sum on a loop that the rest of the diagram crosses.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.LoopCrossed
import Canon.Lemmas.MarkedSurface.DiskTangle.Sweep

/-!
# A loop crossed by the rest of the diagram

A state sum takes the value `-2` on a loop that bounds a disc without marked points which the
rest of the diagram does not meet.  This file removes the proviso: the rest `K₀` of the diagram
may cross the disc in any way, transversally to the loop `C`.  The loop is swept across the
disc onto the boundary of a small triangle at a point of `C` off `K₀`, which `K₀` does not meet.

## Main results

* `MarkedSurface.IsStateSum.loop_of_crosses`: the value `-2` of a crossed loop.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

variable {N : Set S → StateModule M}

/-- **A crossed loop.**  A state sum takes the value `-2` on a loop `C` that bounds a disc
without marked points, also when the rest `K₀` of the diagram crosses the disc, transversally to
`C`: the loop is swept onto the boundary of a small triangle of the disc, on `C` and off `K₀`. -/
theorem IsStateSum.loop_of_crosses (hN : IsStateSum M N) (hM : M.Finite)
    {B C K₀ : Set S} (hB : IsDisk B C) (hBo : IsOpen (B \ C)) (hBM : B ∩ M = ∅)
    (hK₀ : IsClosed K₀) (hcross : ∀ x ∈ K₀ ∩ C, CrossesAt K₀ C x)
    (hd₀ : IsCurveDiagram M K₀) (hd : IsCurveDiagram M (K₀ ∪ C)) :
    N (K₀ ∪ C) = (-2 : ℤ) • N K₀ := by
  have hCB : C ⊆ B := hB.boundary_subset
  have hBM' : ∀ x ∈ B, x ∉ M := fun x hx hxM => (eq_empty_iff_forall_notMem.1 hBM) x ⟨hx, hxM⟩
  -- a point of the loop off the rest of the diagram
  obtain ⟨c, hcC, hcK⟩ : ∃ c ∈ C, c ∉ K₀ := by
    by_contra hnot
    have hall : ∀ c ∈ C, c ∈ K₀ := fun c hc => by_contra fun h => hnot ⟨c, hc, h⟩
    obtain ⟨x, hx⟩ : C.Nonempty := by
      obtain ⟨f, -, -, rfl⟩ := hB
      exact ⟨f ⟨1, by simp⟩, ⟨1, by simp⟩, by simp, rfl⟩
    obtain ⟨e, hxe, hx0, hKe, hCe⟩ := hcross x ⟨hall x hx, hx⟩
    rw [image_inter_source_eq_iff] at hKe hCe
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target 0 (hx0 ▸ e.map_source hxe)
    have hz : ((r / 2 : ℝ) : ℂ) * Complex.I ∈ e.target := by
      refine hrt (mem_ball_zero_iff.2 ?_)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hys : e.symm (((r / 2 : ℝ) : ℂ) * Complex.I) ∈ e.source := e.map_target hz
    have hyC : e.symm (((r / 2 : ℝ) : ℂ) * Complex.I) ∈ C := by
      rw [hCe _ hys, e.right_inv hz]
      simp
    have h0 := (hKe _ hys).1 (hall _ hyC)
    rw [e.right_inv hz] at h0
    have h1 : r / 2 = 0 := by simpa using h0
    linarith
  have hline : PlanarAt C c {z | z.im = 0} :=
    hB.planarAt_line_of_crosses (F := ∅) hK₀ (fun x hx _ => hcross x hx) hd hcC
      (notMem_empty c) (hBM' c (hCB hcC))
  -- the triangle
  obtain ⟨E, γ, β, a, b, hE, hEB, hEK, hγ, hβ, hγC, hβC, hflat⟩ :=
    hB.exists_triangle hBo hcC hline hK₀.isOpen_compl hcK
  have hγE : γ ⊆ E := subset_union_left.trans hE.boundary_subset
  have hβE : β ⊆ E := subset_union_right.trans hE.boundary_subset
  have hEc : IsClosed E := IsDisk.isClosed_disc hE
  have hEK' : ∀ x ∈ E, x ∉ K₀ := fun x hx => hEK hx
  have hγβ : ∀ x, x ∈ γ → x ∈ β → x = a ∨ x = b := fun x hxγ hxβ => by
    have hx : x ∈ β ∩ C := ⟨hxβ, hγC hxγ⟩
    rw [hβC] at hx
    exact hx
  have hdiag : IsCurveDiagram M (K₀ ∪ (γ ∪ β)) := by
    refine hd₀.union_of_planarAt (hγ.isCompact.union hβ.isCompact) ?_ ?_ hflat
    · rw [Set.disjoint_left]
      exact fun x hxK hx => hEK' x (hx.elim (fun h => hγE h) fun h => hβE h) hxK
    · rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hx, hxM⟩
      exact hBM' x (hEB (hx.elim (fun h => hγE h) fun h => hβE h)) hxM
  -- the sweep across the rest of the disc
  have main : ∀ α B' : Set S, Jordan.IsArc α a b → γ ∪ α = C → γ ∩ α = {a, b} →
      IsDisk B' (β ∪ α) → IsOpen (B' \ (β ∪ α)) → B' ⊆ B → γ ∩ B' ⊆ β →
      N (K₀ ∪ C) = (-2 : ℤ) • N K₀ := by
    intro α B' hα hγα hγα' hB' hB'o hB'B hγB'
    have hαC : α ⊆ C := hγα ▸ subset_union_right
    have hsw : IsSweep M B' (K₀ ∪ γ) α β a b := by
      refine ⟨union_comm β α ▸ hB', union_comm β α ▸ hB'o,
        fun x hx => (hBM' x (hB'B hx.1) hx.2).elim, hα, hβ, ?_, hK₀.union hγ.isClosed, ?_, ?_, ?_⟩
      · ext x
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hxα, hxβ⟩
          have hx : x ∈ β ∩ C := ⟨hxβ, hαC hxα⟩
          rw [hβC] at hx
          exact hx
        · rintro (rfl | rfl)
          · exact ⟨hα.left_mem, hβ.left_mem⟩
          · exact ⟨hα.right_mem, hβ.right_mem⟩
      · rintro x ⟨hxK, hx⟩ hxa hxb
        have hxγ : x ∉ γ := by
          intro hxγ
          rcases hx with hxα | hxβ
          · have hx' : x ∈ γ ∩ α := ⟨hxγ, hxα⟩
            rw [hγα'] at hx'
            exact hx'.elim hxa hxb
          · exact (hγβ x hxγ hxβ).elim hxa hxb
        have hxK₀ : x ∈ K₀ := hxK.resolve_right hxγ
        have hxE : x ∉ E := fun hxE => hEK' x hxE hxK₀
        have hxα : x ∈ α := hx.resolve_right fun hxβ => hxE (hβE hxβ)
        refine (hcross x ⟨hxK₀, hαC hxα⟩).of_inter_eq hEc.isOpen_compl hxE ?_ ?_
        · ext y
          simp only [mem_inter_iff, mem_union, mem_compl_iff]
          constructor
          · rintro ⟨hy, hyE⟩
            exact ⟨Or.inl hy, hyE⟩
          · rintro ⟨hy | hy, hyE⟩
            · exact ⟨hy, hyE⟩
            · exact (hyE (hγE hy)).elim
        · rw [← hγα]
          ext y
          simp only [mem_inter_iff, mem_union, mem_compl_iff]
          constructor
          · rintro ⟨hy | hy, hyE⟩
            · exact (hyE (hγE hy)).elim
            · exact ⟨Or.inl hy, hyE⟩
          · rintro ⟨hy | hy, hyE⟩
            · exact ⟨Or.inr hy, hyE⟩
            · exact (hyE (hβE hy)).elim
      · rw [union_assoc, hγα]
        exact hd
      · rw [union_assoc]
        exact hdiag
    have hcorner : ∀ p q : S, p ∈ γ → ({a, b} : Set S) = {p, q} →
        ∃ U ∈ 𝓝 p, (K₀ ∪ γ) ∩ B' ∩ U ⊆ {p} := by
      intro p q hp hpq
      have hpK : p ∉ K₀ := hEK' p (hγE hp)
      refine ⟨K₀ᶜ ∩ {q}ᶜ, ?_, ?_⟩
      · refine IsOpen.mem_nhds (hK₀.isOpen_compl.inter isOpen_compl_singleton) ⟨hpK, ?_⟩
        intro hpq'
        have hab : a ≠ b := hγ.ne
        rw [mem_singleton_iff.1 hpq', pair_eq_singleton] at hpq
        have ha : a ∈ ({q} : Set S) := hpq ▸ mem_insert a {b}
        have hb : b ∈ ({q} : Set S) := hpq ▸ mem_insert_of_mem a (mem_singleton b)
        exact hab ((mem_singleton_iff.1 ha).trans (mem_singleton_iff.1 hb).symm)
      · rintro x ⟨⟨hx, hxB'⟩, hxK, hxq⟩
        have hxγ : x ∈ γ := hx.resolve_left hxK
        have hx' : x ∈ ({a, b} : Set S) := hγβ x hxγ (hγB' ⟨hxγ, hxB'⟩)
        rw [hpq] at hx'
        exact hx'.resolve_right hxq
    have h1 := hN.sweep hM hsw (fun _ => hcorner a b hγ.left_mem rfl)
      fun _ => hcorner b a hγ.right_mem (pair_comm a b)
    rw [union_assoc, hγα, union_assoc] at h1
    rw [h1]
    exact hN.loop _ _ hdiag hd₀ ⟨E, γ ∪ β, hE, rfl, by
      rw [eq_empty_iff_forall_notMem]
      exact fun x hx => hEK' x hx.1 hx.2, by
      rw [eq_empty_iff_forall_notMem]
      exact fun x hx => hBM' x (hEB hx.1) hx.2, empty_inter _⟩
  -- the two arcs of the loop between the corners of the triangle
  obtain ⟨Γ₁, Γ₂, E₁, E₂, hΓ₁, hΓ₂, hΓ, hΓ', hE₁, hE₂, hEE, hEE', hE₁o, hE₂o⟩ :=
    hB.exists_isDisk_of_crosscut hBo hβ (hβE.trans hEB) hβC
  have hE₁B : E₁ ⊆ B := hEE ▸ subset_union_left
  have hE₂B : E₂ ⊆ B := hEE ▸ subset_union_right
  rcases hΓ₁.eq_or_eq_of_subset_union hΓ₂ hΓ' hγ (hΓ ▸ hγC) with rfl | rfl
  · refine main Γ₂ E₂ hΓ₂ hΓ hΓ' hE₂ hE₂o hE₂B fun x hx => ?_
    have hx' : x ∈ E₁ ∩ E₂ := ⟨hE₁.boundary_subset (Or.inr hx.1), hx.2⟩
    rwa [hEE'] at hx'
  · refine main Γ₁ E₁ hΓ₁ (union_comm Γ₁ _ ▸ hΓ) (inter_comm Γ₁ _ ▸ hΓ') hE₁ hE₁o hE₁B
      fun x hx => ?_
    have hx' : x ∈ E₁ ∩ E₂ := ⟨hx.2, hE₂.boundary_subset (Or.inr hx.1)⟩
    rwa [hEE'] at hx'

end MarkedSurface
