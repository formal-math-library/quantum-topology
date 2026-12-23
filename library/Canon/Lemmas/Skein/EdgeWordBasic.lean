/-
The word of states over a boundary edge of a stated tangle: existence, uniqueness, and
invariance under isotopy.
-/
import Canon.Lemmas.Skein.EdgeWord

/-!
# The word over a boundary edge of a stated tangle

Let `C` be a boundary edge of a surface `S`, a connected component of its boundary.  Every stated
tangle `T` of `S` has a word of states over `C`, and every word of the same length can be put in
its place (`Skein.StatedTangle.IsRelabelAt`).  The word and the relabelled tangle do not depend
on the parametrisation of `T`.  During an isotopy an end stays over its edge and two ends over
`C` keep the order of their heights, so the list of the ends over `C` does not change: isotopic
tangles have the same word, and their relabellings by one word are isotopic.  This is the form
for any surface and any boundary edge of `Canon/Lemmas/Skein/BigonRightWordBasic.lean`.

## Main statements

* `Skein.StatedTangle.exists_isRelabelAt`: the word exists and can be replaced.
* `Skein.StatedTangle.IsRelabelAt.unique`: uniqueness.
* `Skein.StatedTangle.IsRelabelAt.exists_relabel`: relabelling twice is relabelling once.
* `Skein.edgeEndList_eq_of_deformation`: the ends over `C` along an isotopy.
* `Skein.StatedTangle.IsRelabelAt.isotopicB`: invariance under isotopy.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {C : Set S}

section Relabel

variable [IsManifold I ∞ S]

/-- Every stated tangle of the surface has a word over `C`, and every word of the same length
can be put in its place. -/
theorem StatedTangle.exists_isRelabelAt (C : Set S) (T : StatedSurfaceTangle I S) :
    ∃ μ : List ℤˣ, ∀ s : List ℤˣ, s.length = μ.length →
      ∃ T' : StatedSurfaceTangle I S, StatedTangle.IsRelabelAt C T T' μ s := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  refine ⟨edgeWord C a σ, fun s hs => ⟨⟨(bandSystemSet c a, bandEnds a (relabelAt C a σ s)),
    ⟨n, m, c, a, _, hpar, rfl, rfl⟩⟩, n, m, c, a, σ, hpar, Prod.ext hB he, rfl, hs, rfl⟩⟩

/-- The new word of a relabelling has the length of the word over `C`. -/
theorem StatedTangle.IsRelabelAt.length_eq {T T' : StatedSurfaceTangle I S} {μ s : List ℤˣ}
    (h : StatedTangle.IsRelabelAt C T T' μ s) : s.length = μ.length := by
  obtain ⟨n, m, c, a, σ, -, -, -, hs, -⟩ := h
  exact hs

/-- A relabelled tangle has the new word over `C`, and every word of the same length can be put
in its place: the result is the first tangle relabelled by that word. -/
theorem StatedTangle.IsRelabelAt.exists_relabel {T T' : StatedSurfaceTangle I S}
    {μ s : List ℤˣ} (h : StatedTangle.IsRelabelAt C T T' μ s) (s' : List ℤˣ)
    (hs' : s'.length = s.length) :
    ∃ T'' : StatedSurfaceTangle I S,
      StatedTangle.IsRelabelAt C T' T'' s s' ∧ StatedTangle.IsRelabelAt C T T'' μ s' := by
  obtain ⟨n, m, c, a, σ, hpar, hT, hμ, hs, hT'⟩ := h
  have hlen : s.length = (edgeEndList C a).length := by rw [hs, hμ, edgeWord, List.length_map]
  refine ⟨⟨(bandSystemSet c a, bandEnds a (relabelAt C a σ s')),
    ⟨n, m, c, a, _, hpar, rfl, rfl⟩⟩, ⟨n, m, c, a, relabelAt C a σ s, hpar, hT',
    (edgeWord_relabelAt σ hlen).symm, hs', ?_⟩, ⟨n, m, c, a, σ, hpar, hT, hμ,
    hs'.trans hs, rfl⟩⟩
  rw [relabelAt_relabelAt]

variable [T2Space S]

/-- The word over a boundary edge and the relabelled tangle do not depend on the
parametrisation. -/
theorem StatedTangle.IsRelabelAt.unique
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {T T₁ T₂ : StatedSurfaceTangle I S} {μ₁ μ₂ s₁ s₂ : List ℤˣ}
    (h₁ : StatedTangle.IsRelabelAt C T T₁ μ₁ s₁) (h₂ : StatedTangle.IsRelabelAt C T T₂ μ₂ s₂) :
    μ₁ = μ₂ ∧ (s₁ = s₂ → T₁ = T₂) := by
  obtain ⟨n, m, c, a, σ, hpar, hT, rfl, -, hT₁⟩ := h₁
  obtain ⟨hμ, -, hT₂⟩ := (StatedTangle.isRelabelAt_iff hC hpar hT).1 h₂
  refine ⟨hμ.symm, fun hs => Subtype.ext ?_⟩
  rw [hT₁, hT₂, hs]

end Relabel

/-! ### The ends over a boundary edge along an isotopy -/

section deformation

variable {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → S × ℝ} {a : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- The middle point of an end moves continuously along a deformation. -/
theorem continuousOn_endMid_of_deformation (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (e : Fin m × Bool) :
    ContinuousOn (fun u : ℝ => a u e.1 (endParam e.2, 0)) (Icc 0 1) :=
  (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
    (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩⟩

/-- **An end stays over its edge.**  Along a deformation through stated tangles of the surface,
an end that is over the boundary edge `C` at one time is over `C` at all times: the point under
it moves continuously in the boundary. -/
theorem isEdgeEnd_of_deformation
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S) (c u) (a u))
    (e : Fin m × Bool) {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (he : IsEdgeEnd C (a u₀) e) : IsEdgeEnd C (a u₁) e := by
  have hc : ContinuousOn (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn (continuousOn_endMid_of_deformation hsm e)
  have hsub : (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1 ⊆ I.boundary S := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hpar u hu).end_mem e
  have h := (isPreconnected_Icc.image _ hc).subset_connectedComponentIn
    (mem_image_of_mem _ hu₀) hsub (mem_image_of_mem _ hu₁)
  rw [(hC _ he).2] at h
  exact h

/-- **Two ends over a boundary edge keep the order of their heights** along a deformation
through stated tangles of the surface. -/
theorem endHeight_lt_of_deformation
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S) (c u) (a u))
    {e e' : Fin m × Bool} {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (he : IsEdgeEnd C (a u₀) e) (he' : IsEdgeEnd C (a u₀) e')
    (hlt : endHeight (a u₀) e < endHeight (a u₀) e') :
    endHeight (a u₁) e < endHeight (a u₁) e' := by
  have hne : e ≠ e' := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hc : ContinuousOn (fun u : ℝ => endHeight (a u) e' - endHeight (a u) e) (Icc 0 1) :=
    (continuous_snd.comp_continuousOn (continuousOn_endMid_of_deformation hsm e')).sub
      (continuous_snd.comp_continuousOn (continuousOn_endMid_of_deformation hsm e))
  have hnz : ∀ u ∈ Icc (0 : ℝ) 1, endHeight (a u) e' - endHeight (a u) e ≠ 0 := by
    intro u hu h0
    exact (hpar u hu).snd_ne_snd_of_connectedComponentIn_eq hne
      ((isEdgeEnd_of_deformation hC hsm hpar e hu₀ hu he).connectedComponentIn_eq hC
        (isEdgeEnd_of_deformation hC hsm hpar e' hu₀ hu he'))
      (endMid_mem (a u) e) (endMid_mem (a u) e') (sub_eq_zero.1 h0).symm
  exact sub_pos.1 (pos_of_continuousOn_of_ne_zero hc hnz hu₀ hu₁ (sub_pos.2 hlt))

/-- **The list of the ends over a boundary edge does not change along a deformation** through
stated tangles of the surface. -/
theorem edgeEndList_eq_of_deformation
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S) (c u) (a u)) :
    edgeEndList C (a 0) = edgeEndList C (a 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine eq_edgeEndList hC (hpar 1 h1) (fun e => ?_) ?_
  · rw [mem_edgeEndList]
    exact ⟨isEdgeEnd_of_deformation hC hsm hpar e h0 h1,
      isEdgeEnd_of_deformation hC hsm hpar e h1 h0⟩
  · exact (pairwise_edgeEndList hC (hpar 0 h0)).imp_of_mem fun he he' hlt =>
      endHeight_lt_of_deformation hC hsm hpar h0 h1 (mem_edgeEndList.1 he)
        (mem_edgeEndList.1 he') hlt

end deformation

/-- An isotopy keeps the word over a boundary edge and carries relabelled tangles to relabelled
tangles (an end stays over its edge, and two ends over one edge keep the order of their
heights). -/
theorem StatedTangle.IsRelabelAt.isotopicB [IsManifold I ∞ S] [T2Space S]
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {T T' T₁ T₁' : StatedSurfaceTangle I S} {μ μ' s s' : List ℤˣ} (hT : T.IsotopicB T')
    (h : StatedTangle.IsRelabelAt C T T₁ μ s) (h' : StatedTangle.IsRelabelAt C T' T₁' μ' s') :
    μ = μ' ∧ (s = s' → T₁.IsotopicB T₁') := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT0, hT1⟩ := hT
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hμ, -, hT₁⟩ := (StatedTangle.isRelabelAt_iff hC (hpar 0 h0) hT0).1 h
  obtain ⟨hμ', -, hT₁'⟩ := (StatedTangle.isRelabelAt_iff hC (hpar 1 h1) hT1).1 h'
  have hre := edgeEndList_eq_of_deformation hC hsm hpar
  have hrel : ∀ w : List ℤˣ, relabelAt C (a 1) σ w = relabelAt C (a 0) σ w := by
    intro w
    funext j b
    by_cases he : IsEdgeEnd C (a 0) (j, b)
    · exact (relabelAt_of_isEdgeEnd σ w
        (isEdgeEnd_of_deformation hC hsm hpar (j, b) h0 h1 he)).trans
          (by rw [← hre]; exact (relabelAt_of_isEdgeEnd σ w he).symm)
    · exact (relabelAt_of_not_isEdgeEnd σ w
        (fun h => he (isEdgeEnd_of_deformation hC hsm hpar (j, b) h1 h0 h))).trans
          (relabelAt_of_not_isEdgeEnd σ w he).symm
  refine ⟨by rw [hμ, hμ', edgeWord, edgeWord, hre], fun hs => ?_⟩
  subst hs
  exact ⟨n, m, c, a, relabelAt C (a 0) σ s, hsm, hpar, hT₁, by rw [hT₁', hrel]⟩

end Skein
