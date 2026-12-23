/-
Relative framed links of a region of a normed space under maps that are embeddings along them.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Transport
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# Pushing relative framed links forward

A smooth map of a normed space which, along a relative framed link of a region `N`, is injective
with injective differential, keeps the points of the interior of `N` in the interior and fixes
the points on the boundary, carries the link to a relative framed link with the same framed
points.  A smooth one-parameter family of such maps therefore carries the link through an
isotopy.  Nothing is asked of the maps away from the link: they need not preserve the region.

## Main results

* `Skein.IsRelLinkParam.comp_of_injOn`: the pushed parametrisation.
* `Skein.Directed.IsRelLink.relBandIsotopic_of_family`: the isotopy of a family of maps.
* `Skein.Directed.IsRelLink.exists_eq_of_mem_frontier`: a relative framed link meets the boundary of
  the region in the framed points.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : Set V} {k : ℕ}
  {ξ : Fin k → ℝ → V}

/-- **Pushing a parametrisation forward.**  A smooth map `f` which is injective on a relative
framed link of the region `N`, has injective differential at its points, sends its points in the
interior of `N` into the interior of `N` and fixes its points on the boundary of `N`, carries a
parametrisation of the link to a parametrisation of a relative framed link with the same framed
points. -/
theorem IsRelLinkParam.comp_of_injOn {n m : ℕ} {b : Fin n → ℝ × ℝ → V} {a : Fin m → ℝ × ℝ → V}
    (h : IsRelLinkParam 𝓘(ℝ, V) N ξ b a) {f : V → V} (hf : ContDiff ℝ ∞ f)
    (hinj : InjOn f (bandSet b ∪ arcSet a))
    (hd : ∀ x ∈ bandSet b ∪ arcSet a, Function.Injective (fderiv ℝ f x))
    (hint : ∀ x ∈ bandSet b ∪ arcSet a, x ∈ interior N → f x ∈ interior N)
    (hfix : ∀ x ∈ bandSet b ∪ arcSet a, x ∈ frontier N → f x = x) :
    IsRelLinkParam 𝓘(ℝ, V) N ξ (fun i p => f (b i p)) (fun j p => f (a j p)) := by
  obtain ⟨hb, hbi, hsm, hder, hemb, hba, hN, hend, hall⟩ := h
  have hfm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f := hf.contMDiff
  have mb : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ bandSet b ∪ arcSet a := fun i s t ht =>
    Or.inl ⟨i, s, t, ht, rfl⟩
  have ma : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p ∈ bandSet b ∪ arcSet a :=
    fun j p hp => Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have e0 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, f (a j (0, t)) = a j (0, t) := fun j t ht => by
    have hp : ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨le_rfl, zero_le_one⟩, ht⟩
    have hmem := (hN j _ hp).2.2 (Or.inl rfl)
    rw [regionBoundary_eq_frontier] at hmem
    exact hfix _ (ma j _ hp) hmem
  have e1 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, f (a j (1, t)) = a j (1, t) := fun j t ht => by
    have hp : ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨zero_le_one, le_rfl⟩, ht⟩
    have hmem := (hN j _ hp).2.2 (Or.inr rfl)
    rw [regionBoundary_eq_frontier] at hmem
    exact hfix _ (ma j _ hp) hmem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hb.comp_of_injOn hfm (hinj.mono subset_union_left) (fun x hx => ?_)
      (fun x _ => BoundarylessManifold.isInteriorPoint)
    rw [mfderiv_eq_fderiv]
    exact hd x (Or.inl hx)
  · intro i s t ht
    exact hint _ (mb i s t ht) (hbi i s t ht)
  · intro j
    exact hfm.comp_contMDiffOn (hsm j)
  · intro j p hp
    have h0 := hder j p hp
    rw [mfderivWithin_eq_fderivWithin] at h0 ⊢
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) p hp
    have hda : DifferentiableWithinAt ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      ((contMDiffOn_iff_contDiffOn.1 (hsm j)).differentiableOn (by simp)) p hp
    have h3 : fderivWithin ℝ (fun p => f (a j p)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p =
        (fderiv ℝ f (a j p)).comp (fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
      fderiv_comp_fderivWithin p ((hf.differentiable (by simp)) _) hda hu
    rw [h3]
    exact (hd _ (ma j p hp)).comp h0
  · intro j j' p hp p' hp' e
    exact hemb j j' p hp p' hp' (hinj (ma j p hp) (ma j' p' hp') e)
  · intro i j s t ht p hp e
    exact hba i j s t ht p hp (hinj (mb i s t ht) (ma j p hp) e)
  · intro j p hp
    obtain ⟨hmem, hiff⟩ := hN j p hp
    rw [regionBoundary_eq_frontier] at hiff ⊢
    by_cases hfr : a j p ∈ frontier N
    · show f (a j p) ∈ N ∧ (f (a j p) ∈ frontier N ↔ p.1 = 0 ∨ p.1 = 1)
      rw [hfix _ (ma j p hp) hfr]
      exact ⟨hmem, hiff⟩
    · have hi : a j p ∈ interior N := by
        by_contra hni
        exact hfr ⟨subset_closure hmem, hni⟩
      have hi' := hint _ (ma j p hp) hi
      refine ⟨interior_subset hi', fun h => absurd hi' h.2, fun h => absurd (hiff.2 h) hfr⟩
  · intro j
    obtain ⟨i, i', hi⟩ := hend j
    exact ⟨i, i', fun t ht => ⟨(e0 j t ht).trans (hi t ht).1, (e1 j t ht).trans (hi t ht).2⟩⟩
  · intro i
    obtain ⟨j, hj⟩ := hall i
    exact ⟨j, hj.imp (fun h => (e0 j 0 h00).trans h) fun h => (e1 j 0 h00).trans h⟩

/-- **The isotopy of a family of maps.**  Let `F u` be maps of a normed space depending smoothly
on the real parameter `u` jointly with the point.  If for every `u` in `[0, 1]` the map `F u` is
injective on the relative framed link `L` of the region `N`, has injective differential at its
points, sends its points in the interior of `N` into the interior and fixes its points on the
boundary, then the images of `L` under `F 0` and `F 1` are joined by an isotopy of relative
framed links. -/
theorem Directed.IsRelLink.relBandIsotopic_of_family {L : Set V}
    (hL : Directed.IsRelLink 𝓘(ℝ, V) N ξ L)
    (F : ℝ → V → V) (hF : ContDiff ℝ ∞ fun q : ℝ × V => F q.1 q.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (F u) L)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, Function.Injective (fderiv ℝ (F u) x))
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, x ∈ interior N → F u x ∈ interior N)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, x ∈ frontier N → F u x = x) :
    Directed.RelBandIsotopic 𝓘(ℝ, V) N ξ (F 0 '' L) (F 1 '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  have hFu : ∀ u : ℝ, ContDiff ℝ ∞ (F u) := fun u =>
    hF.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨n, m, fun u i p => F u (b i p), fun u j p => F u (a j p), fun i => ?_, fun j => ?_,
    fun u hu => hp.comp_of_injOn (hFu u) (hinj u hu) (hd u hu) (hint u hu) (hfix u hu), ?_, ?_⟩
  · have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1, b i q.2)) :=
      contDiff_fst.prodMk ((contMDiff_iff_contDiff.1 (hp.1.1 i)).comp contDiff_snd)
    exact (hF.comp h2).contMDiff
  · have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1, a j q.2))
        (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
      contDiff_fst.contDiffOn.prodMk
        ((contMDiffOn_iff_contDiffOn.1 (hp.2.2.1 j)).comp contDiff_snd.contDiffOn
          fun q hq => hq.2)
    exact (hF.comp_contDiffOn h2).contMDiffOn
  · rw [image_union, bandSet_comp, arcSet_map]
  · rw [image_union, bandSet_comp, arcSet_map]

/-- The points of a relative framed link on the boundary of the region lie on the framed
points. -/
theorem Directed.IsRelLink.exists_eq_of_mem_frontier {L : Set V}
    (hL : Directed.IsRelLink 𝓘(ℝ, V) N ξ L) {p : V}
    (hp : p ∈ L) (hf : p ∈ frontier N) : ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, p = ξ i t := by
  obtain ⟨n, m, b, a, ⟨-, hbi, -, -, -, -, hN, hend, -⟩, rfl⟩ := hL
  rcases hp with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
  · exact absurd (hbi i s t ht) hf.2
  · have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
    have hmem : (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hs0, hs1⟩, ht'⟩
    have h := (hN j _ hmem).2
    rw [regionBoundary_eq_frontier] at h
    obtain ⟨i, i', he⟩ := hend j
    rcases h.1 hf with h0 | h1
    · have h0' : s = 0 := h0
      subst h0'
      exact ⟨i, -t, ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, (he t ht').1.trans (by simp)⟩
    · have h1' : s = 1 := h1
      subst h1'
      exact ⟨i', t, ht', (he t ht').2⟩

/-- A relative framed link lies in its region. -/
theorem Directed.IsRelLink.subset_region {L : Set V} (hL : Directed.IsRelLink 𝓘(ℝ, V) N ξ L) :
    L ⊆ N := by
  obtain ⟨n, m, b, a, ⟨-, hbi, -, -, -, -, hN, -, -⟩, rfl⟩ := hL
  rintro p (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
  · exact interior_subset (hbi i s t ht)
  · exact (hN j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1

/-- A relative framed link is isotopic to itself. -/
theorem Directed.IsRelLink.relBandIsotopic_refl {L : Set V}
    (hL : Directed.IsRelLink 𝓘(ℝ, V) N ξ L) :
    Directed.RelBandIsotopic 𝓘(ℝ, V) N ξ L L := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  exact ⟨n, m, fun _ => b, fun _ => a, fun i => (hp.1.1 i).comp contDiff_snd.contMDiff,
    fun j => (hp.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
    fun _ _ => hp, rfl, rfl⟩

end Skein
