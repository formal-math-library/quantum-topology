/-
The star at the marked point of a diagram whose loop is replaced by a small loop.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.AddRay
import Canon.Lemmas.MarkedSurface.DiskTangle.Monogon.SubStar
import Canon.Lemmas.MarkedSurface.Parallel.FanChart

/-!
# The star of a petal at a marked point

Let `K₀ ∪ C` be a curve diagram, where `C = α ∪ γ` is a loop through the marked point `p`, made
of two arcs from `p` to `b`, and let `β` be an arc from `p` to `b` which meets `K₀ ∪ C` in its
end points only.  Then `K₀ ∪ (γ ∪ β)`, the diagram with the loop `C` replaced by the loop
`γ ∪ β`, is a star at `p`, in a planar or a half-planar chart: the arc `β` is added to the star
chart of `K₀ ∪ C` as one more ray, and the ray of `α` is removed.

## Main results

* `MarkedSurface.exists_star_union_petal_of`: the statement, given that a closed part of a star
  is the star of some of the directions, in both kinds of charts.
* `MarkedSurface.exists_star_union_petal`: the statement.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-- **The star of a petal at a marked point**, given the statement that one of two closed sets
whose union is a star, and which meet in the centre only, is a star off the centre, for planar
charts (`hP`) and for half-planar charts (`hH`).  Let `C = α ∪ γ` be a loop through the marked
point `p` of the curve diagram `K₀ ∪ C`, made of two arcs from `p` to `b`, and let `β` be an arc
from `p` to `b` which meets `C` in its end points only and `K₀` at most in `p`, and whose points
other than `p` have planar charts.  Then `K₀ ∪ (γ ∪ β)` is at `p` a nonempty finite union of
rays in a planar chart, or in a half-planar chart with the rays pointing inwards. -/
theorem exists_star_union_petal_of {C K₀ α γ β : Set S} {p b : S}
    (hP : ∀ (e : OpenPartialHomeomorph S ℂ) (D : Finset ℂ), p ∈ e.source → e p = 0 →
      e.target = ball 0 1 → (∀ u ∈ D, ‖u‖ = 1) → (K₀ ∪ γ) ∩ α ∩ e.source ⊆ {p} →
      (∀ x ∈ e.source, (x ∈ (K₀ ∪ γ) ∪ α ↔ e x ∈ star D)) →
      ∃ D₁ ⊆ D, ∀ x ∈ e.source, x ≠ p → (x ∈ K₀ ∪ γ ↔ e x ∈ star D₁))
    (hH : ∀ (e : OpenPartialHomeomorph S halfPlane) (D : Finset ℂ), p ∈ e.source →
      (e p : ℂ) = 0 → e.target = {z : halfPlane | ‖(z : ℂ)‖ < 1} → (∀ u ∈ D, ‖u‖ = 1) →
      (∀ u ∈ D, 0 < u.im) → (K₀ ∪ γ) ∩ α ∩ e.source ⊆ {p} →
      (∀ x ∈ e.source, (x ∈ (K₀ ∪ γ) ∪ α ↔ (e x : ℂ) ∈ star D)) →
      ∃ D₁ ⊆ D, ∀ x ∈ e.source, x ≠ p → (x ∈ K₀ ∪ γ ↔ (e x : ℂ) ∈ star D₁))
    (hd : IsCurveDiagram M (K₀ ∪ C)) (hpM : p ∈ M) (hKC : (K₀ ∩ C).Finite)
    (hα : Jordan.IsArc α p b) (hγ : Jordan.IsArc γ p b) (hαγ : α ∪ γ = C)
    (hαγi : α ∩ γ = {p, b}) (hβ : Jordan.IsArc β p b) (hβC : β ∩ C = {p, b})
    (hKβ : K₀ ∩ β ⊆ {p})
    (hchart : ∀ x ∈ β, x ≠ p → ∃ f : OpenPartialHomeomorph S ℂ, x ∈ f.source) :
    ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      (PlanarAt (K₀ ∪ (γ ∪ β)) p (star dirs) ∨
        ((∀ u ∈ dirs, 0 < u.im) ∧ HalfPlanarAt (K₀ ∪ (γ ∪ β)) p (star dirs))) := by
  classical
  have hpC : p ∈ C := hαγ ▸ Or.inl hα.left_mem
  -- a neighbourhood of `p` off `b` and off the other points of `K₀ ∩ C`
  obtain ⟨U, hUdef⟩ : ∃ U : Set S, U = (insert b ((K₀ ∩ C) \ {p}))ᶜ := ⟨_, rfl⟩
  have hU : U ∈ 𝓝 p := by
    rw [hUdef]
    refine ((hKC.subset sdiff_subset).insert b).isClosed.isOpen_compl.mem_nhds ?_
    rintro (h | h)
    · exact hα.ne h
    · exact h.2 rfl
  have hbU : ∀ x ∈ U, x ≠ b := fun x hx hxb => by
    rw [hUdef] at hx
    exact hx (Or.inl hxb)
  have hKU : ∀ x ∈ U, x ∈ K₀ → x ∈ C → x = p := fun x hx hxK hxC => by
    rw [hUdef] at hx
    by_contra hxp
    exact hx (Or.inr ⟨⟨hxK, hxC⟩, hxp⟩)
  have hAX : β ∩ (K₀ ∪ C) ∩ U ⊆ {p} := by
    rintro x ⟨⟨hxβ, hxK | hxC⟩, hxU⟩
    · exact hKβ ⟨hxK, hxβ⟩
    · have h1 : x ∈ ({p, b} : Set S) := hβC ▸ ⟨hxβ, hxC⟩
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 (hbU x hxU)
  have hXY : ∀ W : Set S, W ⊆ U → (K₀ ∪ γ) ∩ α ∩ W ⊆ {p} := by
    rintro W hW x ⟨⟨hxK | hxγ, hxα⟩, hxW⟩
    · exact hKU x (hW hxW) hxK (hαγ ▸ Or.inl hxα)
    · have h1 : x ∈ ({p, b} : Set S) := hαγi ▸ ⟨hxα, hxγ⟩
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 (hbU x (hW hxW))
  have hunion : (K₀ ∪ γ) ∪ α = K₀ ∪ C := by
    rw [← hαγ, union_assoc, union_comm γ α]
  obtain ⟨D, -, hD, hch⟩ := hd.marked p (Or.inr hpC) hpM
  rcases hch with hch | ⟨hD', hch⟩
  · -- a planar chart
    obtain ⟨e, u, hpe, hp0, heU, het, hu, -, hstar, hβe⟩ :=
      hch.exists_star_insert hD hβ hU hAX
    obtain ⟨D₁, hD₁, hX⟩ := hP e D hpe hp0 het hD (hXY _ heU) (by rwa [hunion])
    refine ⟨insert u D₁, Finset.insert_nonempty u D₁, fun v hv => ?_, Or.inl ⟨e, hpe, hp0, ?_⟩⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hu
      · exact hD v (hD₁ hv)
    · rw [image_inter_source_eq_iff]
      intro x hx
      rw [mem_star_insert]
      by_cases hxp : x = p
      · rw [hxp, hp0]
        exact iff_of_true (Or.inr (Or.inl hγ.left_mem))
          (Or.inl ⟨u, Finset.mem_singleton_self u, 0, le_rfl, by simp⟩)
      · rw [← hX x hx hxp, ← hβe x hx]
        simp only [mem_union]
        tauto
  · -- a half-planar chart
    obtain ⟨e, u, hpe, hp0, heU, het, hu, hui, -, hstar, hβe⟩ :=
      hch.exists_star_insert hD hD' hβ hU hAX fun x hx hxp => hchart x hx.1 hxp
    obtain ⟨D₁, hD₁, hX⟩ := hH e D hpe hp0 het hD hD' (hXY _ heU) (by rwa [hunion])
    refine ⟨insert u D₁, Finset.insert_nonempty u D₁, fun v hv => ?_,
      Or.inr ⟨fun v hv => ?_, e, hpe, hp0, ?_⟩⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hu
      · exact hD v (hD₁ hv)
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hui
      · exact hD' v (hD₁ hv)
    · rw [image_inter_source_eq_iff]
      intro x hx
      change x ∈ K₀ ∪ (γ ∪ β) ↔ (e x : ℂ) ∈ star (insert u D₁)
      rw [mem_star_insert]
      by_cases hxp : x = p
      · rw [hxp, hp0]
        exact iff_of_true (Or.inr (Or.inl hγ.left_mem))
          (Or.inl ⟨u, Finset.mem_singleton_self u, 0, le_rfl, by simp⟩)
      · rw [← hX x hx hxp, ← hβe x hx]
        simp only [mem_union]
        tauto

/-- **The star of a petal at a marked point.**  Let `C = α ∪ γ` be a loop through the marked
point `p` of the curve diagram `K₀ ∪ C`, made of two arcs from `p` to `b`, with `K₀` closed, and
let `β` be an arc from `p` to `b` which meets `C` in its end points only and `K₀` at most in
`p`, and whose points other than `p` have planar charts.  Then `K₀ ∪ (γ ∪ β)` is at `p` a
nonempty finite union of rays in a planar chart, or in a half-planar chart with the rays
pointing inwards. -/
theorem exists_star_union_petal {C K₀ α γ β : Set S} {p b : S}
    (hd : IsCurveDiagram M (K₀ ∪ C)) (hK₀ : IsClosed K₀) (hpM : p ∈ M)
    (hKC : (K₀ ∩ C).Finite)
    (hα : Jordan.IsArc α p b) (hγ : Jordan.IsArc γ p b) (hαγ : α ∪ γ = C)
    (hαγi : α ∩ γ = {p, b})
    (hβ : Jordan.IsArc β p b) (hβC : β ∩ C = {p, b}) (hKβ : K₀ ∩ β ⊆ {p})
    (hchart : ∀ x ∈ β, x ≠ p → ∃ f : OpenPartialHomeomorph S ℂ, x ∈ f.source) :
    ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      (PlanarAt (K₀ ∪ (γ ∪ β)) p (star dirs) ∨
        ((∀ u ∈ dirs, 0 < u.im) ∧ HalfPlanarAt (K₀ ∪ (γ ∪ β)) p (star dirs))) :=
  exists_star_union_petal_of
    (fun e _ hpe hp0 het hD hXY hstar => exists_subset_star_of_union e hpe hp0 het hD
      (hK₀.union hγ.isClosed) hα.isClosed hXY hstar)
    (fun e _ hpe hp0 het hD hD' hXY hstar => exists_subset_star_of_union_halfPlane e hpe hp0
      het hD hD' (hK₀.union hγ.isClosed) hα.isClosed hXY hstar)
    hd hpM hKC hα hγ hαγ hαγi hβ hβC hKβ hchart

end MarkedSurface
