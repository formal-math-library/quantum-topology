/-
Links assembled from whole bands and necklaces of rectangles: the total linking integral as a
pairing of arcs.
-/
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Analysis.GaussLinking.Cone
import Canon.Lemmas.Topology.Necklace

/-!
# The total linking integral of a link assembled from necklaces

A framed link in Euclidean 3-space is often given in pieces: some whole bands, and further annuli
each of which is a necklace of rectangles glued cyclically along their short sides.  The long
edges `t = 1` and `t = -1` of the rectangles, run one after the other as a chain, are closed
curves around the two boundary circles of the necklace, so the bands and the necklaces form an
edge presentation of any family of bands sweeping out the link.  The Gauss linking integral of two
chains is the sum of the Gauss double integrals of their arcs; hence the total linking integral of
the link is, up to an integer multiple of `16π`, a finite sum of Gauss double integrals of edges
of bands and of rectangles.

## Main results

* `GaussLinking.chain_zmod_one`: the chain of a single arc.
* `Skein.IsBandFamily.chain_edgeCurve_eq`: an edge of a band, run as a chain of a single arc, is
  a boundary circle of the annulus of the band run with a parameter with stops.
* `Skein.IsBandFamily.isEdgePresentation_necklaces`: bands and necklaces, with the chains of
  their edges, form an edge presentation.
* `Skein.exists_int_pairing_eq_of_necklaces`: the number of bands and the total linking integral
  modulo `16π` of a family of bands sweeping out a link assembled from bands and necklaces.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace GaussLinking

/-- The chain of a single arc: it runs along the arc once per period, stopping on the way. -/
theorem chain_zmod_one (c : ℝ → ℝ × ℝ × ℝ) (s : ℝ) :
    chain (fun _ : ZMod 1 => c) s = c (Real.smoothTransition (2 * (s - ⌊s⌋) - 1)) := by
  simp [chain]

end GaussLinking

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-- The closed curve `s ↦ b i (s, t)` of a band ends where it starts: as an arc over a period it
closes up. -/
theorem IsBandFamily.edgeCurve_one_eq {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n) (t : ℝ) :
    edgeCurve b i t 1 = edgeCurve b i t 0 := by
  simpa using hb.edgeCurve_add_one i t 0

/-- The closed curve `s ↦ b i (s, t)` of a band, run as a chain of a single arc, is the circle at
height `t` of the annulus of the band, run with the parameter with stops `Necklace.param 1`. -/
theorem IsBandFamily.chain_edgeCurve_eq {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    chain (fun _ : ZMod 1 => edgeCurve b i t) s =
      coords3 (hb.annulus i (AnnulusCore.point (Necklace.param 1 s, t))) := by
  have e : Necklace.param 1 s = Real.smoothTransition (2 * (s - ⌊s⌋) - 1) + (⌊s⌋ : ℤ) := by
    simp [Necklace.param]
    ring
  rw [chain_zmod_one, AnnulusCore.point_of_mem _ ht, hb.annulus_exp, e, hb.apply_add_int]
  rfl

/-- **Bands and necklaces as an edge presentation.**  The annuli of a family of bands `bZ`
together with pairwise disjoint embedded annuli `β c`, disjoint from the bands, each a necklace of
rectangles `ρ c q` run through by the parameter with stops `w`, form an edge presentation: the
curves are the chains of the edges `t = 1`, respectively `t = -1`, of the bands and of the
rectangles. -/
theorem IsBandFamily.isEdgePresentation_necklaces {m k : ℕ} {κ : Type*}
    {bZ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hbZ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) bZ)
    (ρ : κ → ZMod k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (β : κ → C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) (w : ℝ → ℝ)
    (hw : Continuous w) (hw1 : ∀ s, w (s + 1) = w s + 1)
    (hβi : ∀ c, Function.Injective (β c))
    (hβw : ∀ c, ∀ s : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, β c (AnnulusCore.point (w s, t)) =
      ρ c ((⌊(k : ℝ) * s⌋ : ℤ) : ZMod k)
        (Real.smoothTransition (2 * (k * s - ⌊(k : ℝ) * s⌋) - 1), t))
    (hj : ∀ c q, ∀ t ∈ Icc (-1 : ℝ) 1, ρ c q (1, t) = ρ c (q + 1) (0, t))
    (hd : ∀ c c', c ≠ c' → Disjoint (range (β c)) (range (β c')))
    (hdZ : ∀ c, Disjoint (range (β c)) (bandSet bZ))
    (hsP : ∀ c q, ContDiff ℝ 2 fun v : ℝ => coords3 (ρ c q (v, 1)))
    (hsN : ∀ c q, ContDiff ℝ 2 fun v : ℝ => coords3 (ρ c q (v, -1))) :
    IsEdgePresentation (Sum.elim (fun j => hbZ.annulus j) β)
      (Sum.elim (fun j => chain fun _ : ZMod 1 => edgeCurve bZ j 1)
        fun c => chain fun q v => coords3 (ρ c q (v, 1)))
      (Sum.elim (fun j => chain fun _ : ZMod 1 => edgeCurve bZ j (-1))
        fun c => chain fun q v => coords3 (ρ c q (v, -1))) := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have hsub : ∀ j, range (hbZ.annulus j) ⊆ bandSet bZ := fun j => by
    rw [← hbZ.iUnion_range_annulus]
    exact subset_iUnion (fun j => range (hbZ.annulus j)) j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (j | c)
    · exact hbZ.annulus_injective j
    · exact hβi c
  · rintro (j | c) (j' | c') hne
    · simp only [Sum.elim_inl]
      rw [hbZ.range_annulus, hbZ.range_annulus]
      exact hbZ.pairwise_disjoint_band fun h => hne (congrArg Sum.inl h)
    · exact ((hdZ c').mono_right (hsub j)).symm
    · exact (hdZ c).mono_right (hsub j')
    · exact hd c c' fun h => hne (congrArg Sum.inr h)
  · rintro (j | c)
    · exact contDiff_chain (n := 2) (fun _ => hbZ.contDiff_edgeCurve_apply j 1 ENat.LEInfty.out)
        fun _ => hbZ.edgeCurve_one_eq j 1
    · exact contDiff_chain (n := 2) (hsP c) fun q => congrArg coords3 (hj c q 1 h1)
  · rintro (j | c)
    · exact contDiff_chain (n := 2)
        (fun _ => hbZ.contDiff_edgeCurve_apply j (-1) ENat.LEInfty.out)
        fun _ => hbZ.edgeCurve_one_eq j (-1)
    · exact contDiff_chain (n := 2) (hsN c) fun q => congrArg coords3 (hj c q (-1) hm1)
  · rintro (j | c)
    · exact ⟨Necklace.param 1, Necklace.continuous_param 1, Necklace.param_add_one 1,
        hbZ.chain_edgeCurve_eq j h1⟩
    · exact ⟨w, hw, hw1, fun s => (congrArg coords3 (hβw c s 1 h1)).symm⟩
  · rintro (j | c)
    · exact ⟨Necklace.param 1, Necklace.continuous_param 1, Necklace.param_add_one 1,
        hbZ.chain_edgeCurve_eq j hm1⟩
    · exact ⟨w, hw, hw1, fun s => (congrArg coords3 (hβw c s (-1) hm1)).symm⟩

/-- **The total linking integral of a link assembled from necklaces.**  Let a set of Euclidean
3-space be the union of the bands of a family `bZ` and of finitely many embedded annuli `β c`,
pairwise disjoint and disjoint from the bands, each annulus being a necklace of `k` rectangles
`ρ c q` (`q` in `ZMod k`) glued cyclically: on the `q`-th of the `k` equal arcs of the circle
`β c` is the rectangle `ρ c q`, and along the parameter with stops `w` it runs through the
rectangles as a chain does.  Assume the long edges `v ↦ ρ c q (v, ±1)` of the rectangles are twice
continuously differentiable in coordinates.  If a family of bands `b'` sweeps out this set, then
`b'` has as many bands as `bZ` has bands and there are necklaces, and the total linking integral
of `b'` is, up to an integer multiple of `16π`, the pairing of all the edges `t = 1` (of the bands
of `bZ`, as closed arcs over a period, and of the rectangles) with all the edges `t = -1`. -/
theorem exists_int_pairing_eq_of_necklaces {m n' k : ℕ} [NeZero k] {κ : Type*} [Fintype κ]
    {bZ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hbZ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) bZ)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (ρ : κ → ZMod k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (β : κ → C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) (w : ℝ → ℝ)
    (hw : Continuous w) (hw1 : ∀ s, w (s + 1) = w s + 1)
    (hβi : ∀ c, Function.Injective (β c))
    (hβq : ∀ c, ∀ q : ℤ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      β c (AnnulusCore.point ((q + u) / k, t)) = ρ c (q : ZMod k) (u, t))
    (hβw : ∀ c, ∀ s : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, β c (AnnulusCore.point (w s, t)) =
      ρ c ((⌊(k : ℝ) * s⌋ : ℤ) : ZMod k)
        (Real.smoothTransition (2 * (k * s - ⌊(k : ℝ) * s⌋) - 1), t))
    (hj : ∀ c q, ∀ t ∈ Icc (-1 : ℝ) 1, ρ c q (1, t) = ρ c (q + 1) (0, t))
    (hd : ∀ c c', c ≠ c' → Disjoint (range (β c)) (range (β c')))
    (hdZ : ∀ c, Disjoint (range (β c)) (bandSet bZ))
    (hsP : ∀ c q, ContDiff ℝ 2 fun v : ℝ => coords3 (ρ c q (v, 1)))
    (hsN : ∀ c q, ContDiff ℝ 2 fun v : ℝ => coords3 (ρ c q (v, -1)))
    (hU : bandSet b' = bandSet bZ ∪ ⋃ c, range (β c)) :
    n' = m + Fintype.card κ ∧ ∃ z : ℤ,
      pairing
          (Sum.elim (fun j => edgeCurve bZ j 1)
            fun p : κ × ZMod k => fun v : ℝ => coords3 (ρ p.1 p.2 (v, 1)))
          (Sum.elim (fun j => edgeCurve bZ j (-1))
            fun p : κ × ZMod k => fun v : ℝ => coords3 (ρ p.1 p.2 (v, -1))) =
        totalLinkingIntegral b' + 16 * Real.pi * z := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have hP := hbZ.isEdgePresentation_necklaces ρ β w hw hw1 hβi hβw hj hd hdZ hsP hsN
  have hU' : ⋃ i, range ((Sum.elim (fun j => hbZ.annulus j) β :
      Fin m ⊕ κ → C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) i) = bandSet b' := by
    rw [hU, iUnion_sum, ← hbZ.iUnion_range_annulus]
    rfl
  have hcard := hP.card_eq hb' hU'
  rw [Fintype.card_sum, Fintype.card_fin] at hcard
  refine ⟨hcard.symm, ?_⟩
  obtain ⟨z, hz⟩ := hP.exists_int_sum_gaussLinking_eq hb' hU'
  refine ⟨z, ?_⟩
  rw [totalLinkingIntegral, ← hz]
  -- the points of the rectangles are points of the annuli
  have hmem : ∀ c (q : ZMod k), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ s : ℝ, β c (AnnulusCore.point (s, t)) = ρ c q (u, t) := by
    intro c q u hu t ht
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective q
    exact ⟨_, hβq c y u hu t ht⟩
  have hZ : ∀ j (s t : ℝ), t ∈ Icc (-1 : ℝ) 1 → bZ j (s, t) ∈ bandSet bZ :=
    fun j s t ht => ⟨j, s, t, abs_le.2 ht, rfl⟩
  -- an edge of a band does not meet an edge of a rectangle
  have hneZκ : ∀ j c (r : ZMod k) (u : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∀ t' ∈ Icc (-1 : ℝ) 1, edgeCurve bZ j t u ≠ coords3 (ρ c r (v, t')) := by
    intro j c r u v hv t ht t' ht' heq
    obtain ⟨s, hs⟩ := hmem c r v hv t' ht'
    have h2 : bZ j (u, t) = ρ c r (v, t') := coords3_injective heq
    exact disjoint_left.1 (hdZ c) ⟨_, hs⟩ (h2 ▸ hZ j u t ht)
  -- an edge `t = 1` of a rectangle does not meet an edge `t = -1` of a rectangle
  have hneκκ : ∀ c c' (q r : ZMod k), ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      coords3 (ρ c q (u, 1)) ≠ coords3 (ρ c' r (v, -1)) := by
    intro c c' q r u hu v hv heq
    obtain ⟨s, hs⟩ := hmem c q u hu 1 h1
    obtain ⟨s', hs'⟩ := hmem c' r v hv (-1) hm1
    have h2 : β c (AnnulusCore.point (s, 1)) = β c' (AnnulusCore.point (s', -1)) := by
      rw [hs, hs']
      exact coords3_injective heq
    by_cases hcc : c = c'
    · subst hcc
      have h3 := (AnnulusCore.point_eq_point h1 hm1 (hβi c h2)).1
      norm_num at h3
    · exact disjoint_left.1 (hd c c' hcc) ⟨_, rfl⟩ ⟨_, h2.symm⟩
  -- the arcs and their joints
  have hcZ : ∀ j (t : ℝ), ∀ _ : ZMod 1, ContDiff ℝ 1 (edgeCurve bZ j t) :=
    fun j t _ => hbZ.contDiff_edgeCurve_apply j t ENat.LEInfty.out
  have hjZ : ∀ j (t : ℝ), ∀ _ : ZMod 1, edgeCurve bZ j t 1 = edgeCurve bZ j t 0 :=
    fun j t _ => hbZ.edgeCurve_one_eq j t
  have hcP : ∀ c q, ContDiff ℝ 1 fun v : ℝ => coords3 (ρ c q (v, 1)) :=
    fun c q => (hsP c q).of_le (by norm_num)
  have hcN : ∀ c q, ContDiff ℝ 1 fun v : ℝ => coords3 (ρ c q (v, -1)) :=
    fun c q => (hsN c q).of_le (by norm_num)
  have hjP : ∀ c q, coords3 (ρ c q (1, 1)) = coords3 (ρ c (q + 1) (0, 1)) :=
    fun c q => congrArg coords3 (hj c q 1 h1)
  have hjN : ∀ c q, coords3 (ρ c q (1, -1)) = coords3 (ρ c (q + 1) (0, -1)) :=
    fun c q => congrArg coords3 (hj c q (-1) hm1)
  -- the Gauss linking integrals of the four kinds of pairs of chains
  have eZZ : ∀ j j', gaussLinking 1 (chain fun _ : ZMod 1 => edgeCurve bZ j 1)
      (chain fun _ : ZMod 1 => edgeCurve bZ j' (-1)) =
      arcPairing (edgeCurve bZ j 1) (edgeCurve bZ j' (-1)) := by
    intro j j'
    rw [gaussLinking_chain (hcZ j 1) (hcZ j' (-1)) (hjZ j 1) (hjZ j' (-1)) fun _ _ u _ v _ =>
      hbZ.edgeCurve_ne (by norm_num) (by norm_num) (Or.inr (by norm_num)) u v]
    simp
  have eZκ : ∀ j c, gaussLinking 1 (chain fun _ : ZMod 1 => edgeCurve bZ j 1)
      (chain fun q v => coords3 (ρ c q (v, -1))) =
      ∑ r, arcPairing (edgeCurve bZ j 1) fun v => coords3 (ρ c r (v, -1)) := by
    intro j c
    rw [gaussLinking_chain (hcZ j 1) (hcN c) (hjZ j 1) (hjN c) fun _ r u _ v hv =>
      hneZκ j c r u v hv 1 h1 (-1) hm1]
    simp
  have eκZ : ∀ c j, gaussLinking 1 (chain fun q v => coords3 (ρ c q (v, 1)))
      (chain fun _ : ZMod 1 => edgeCurve bZ j (-1)) =
      ∑ q, arcPairing (fun v => coords3 (ρ c q (v, 1))) (edgeCurve bZ j (-1)) := by
    intro c j
    rw [gaussLinking_chain (hcP c) (hcZ j (-1)) (hjP c) (hjZ j (-1)) fun q _ u hu v _ =>
      (hneZκ j c q v u hu (-1) hm1 1 h1).symm]
    simp
  have eκκ : ∀ c c', gaussLinking 1 (chain fun q v => coords3 (ρ c q (v, 1)))
      (chain fun q v => coords3 (ρ c' q (v, -1))) =
      ∑ q, ∑ r, arcPairing (fun v => coords3 (ρ c q (v, 1)))
        fun v => coords3 (ρ c' r (v, -1)) := fun c c' =>
    gaussLinking_chain (hcP c) (hcN c') (hjP c) (hjN c') fun q r u hu v hv =>
      hneκκ c c' q r u hu v hv
  simp only [pairing, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    eZZ, eZκ, eκZ, eκκ, Finset.sum_add_distrib]
  congr 2
  · exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  · exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

end Skein
