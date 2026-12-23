import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfArcs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# A regular arc in a link

An open regular arc that lies in a link fills the link round each of its points.

## Main results

* `Canon.Link.eventually_mem_arc`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.Link

/-- Round a point of a regular open arc in a link the component runs inside the arc. -/
theorem eventually_mem_arc (L : Link) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ ∞ γ I) (hsub : γ '' I ⊆ L.image) {t : ℝ} (ht : t ∈ I)
    (hv : deriv γ t ≠ 0) {i : Fin L.numComponents} {u : ℝ} (e : L.curve i u = γ t) :
    ∀ᶠ u' in 𝓝 u, ∃ s ∈ I, L.curve i u' = γ s := by
  obtain ⟨U, hU, τ, hτ, hτU⟩ := (L.componentKnot i).exists_local_parameter u
  rw [componentKnot_curve] at hU hτU
  set O := interior U ∩ (⋃ j : {j // j ≠ i}, range (L.curve j))ᶜ
  have hO : IsOpen O := isOpen_interior.inter
    (isCompact_iUnion fun j : {j // j ≠ i} => L.isCompact_range_curve j).isClosed.isOpen_compl
  have huO : γ t ∈ O := by
    refine e ▸ ⟨mem_interior_iff_mem_nhds.2 hU, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists, mem_range]
    rintro ⟨j, hj⟩ t₁ ht₁
    exact hj (L.eq_imp j i t₁ u ht₁).1
  have hper : ∀ z, L.curve i z ∈ interior U →
      L.curve i (τ (L.curve i z)) = L.curve i z := fun z hz => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq).mp (hτU z (interior_subset hz)))
    rw [show τ (L.curve i z) = z + ((-k : ℤ) : ℝ) by push_cast; simp at hk; linarith]
    simpa using (L.periodic i).int_mul (-k) z
  have hev : ∀ᶠ s in 𝓝 t, s ∈ I ∧ L.curve i (τ (γ s)) = γ s := by
    have hc := hγ.continuousOn.continuousAt (hI.mem_nhds ht)
    filter_upwards [hI.mem_nhds ht, hc.eventually_mem (hO.mem_nhds huO)] with s hs hsO
    refine ⟨hs, ?_⟩
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 (hsub ⟨s, hs, rfl⟩)
    obtain rfl : j = i := by
      by_contra hj
      exact hsO.2 (mem_iUnion.2 ⟨⟨j, hj⟩, z, hz⟩)
    rw [← hz]
    exact hper z (hz.symm ▸ hsO.1)
  set φ := fun s => τ (γ s)
  have hφ : ContDiffAt ℝ ∞ φ t := ContDiffAt.comp t
    ((hτ.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds huO.1))
    (hγ.contDiffAt (hI.mem_nhds ht))
  have hd : deriv φ t ≠ 0 := fun h0 => hv <| by
    have h := ((L.smooth i).differentiable (by simp) (φ t)).hasDerivAt.scomp t
      (hφ.differentiableAt (by simp)).hasDerivAt
    rw [h0, zero_smul] at h
    exact (h.congr_of_eventuallyEq (hev.mono fun s hs => hs.2.symm)).deriv
  have hmap := (hφ.hasStrictDerivAt (by simp)).map_nhds_eq hd
  obtain ⟨k, hk⟩ : ∃ k : ℤ, φ t = u + k := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq).mp (hτU u (mem_of_mem_nhds hU)))
    refine ⟨-k, ?_⟩
    simp at hk
    simp only [φ, ← e]
    push_cast
    linarith
  have hsh : Tendsto (fun u' => u' + (k : ℝ)) (𝓝 u) (𝓝 (φ t)) := by
    rw [hk]
    exact tendsto_id.add_const _
  refine (hsh.eventually (show ∀ᶠ w in 𝓝 (φ t), ∃ s ∈ I, L.curve i w = γ s from ?_)).mono
    fun u' ⟨s, hs, hw⟩ => ⟨s, hs, ?_⟩
  · rw [← hmap, eventually_map]
    exact hev.mono fun s hs => ⟨s, hs.1, hs.2⟩
  · rw [← hw]
    simpa using ((L.periodic i).int_mul k u').symm

end Canon.Link

end
