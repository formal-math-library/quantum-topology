/-
Homotopies between the middle curves of two parametrisations of one band.
-/
import Canon.Lemmas.Skein.SameBands.NormalizedLift
import Canon.Lemmas.Skein.TwistedBandFamily
import Canon.Skein.BoundaryTangle

/-!
# The middle curves of two parametrisations of one band

The middle curves of two parametrisations of one annulus are homotopic as closed curves, up to
the direction.  Two curves with the same ends in one rectangle are homotopic with fixed ends, also
when they are given in two parametrisations of the rectangle.

## Main results

* `Skein.IsBandFamily.exists_middle_homotopy`: the homotopy for an annulus.
* `Skein.exists_rectangle_homotopy`: the homotopy for a rectangle.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- The middle curves of two parametrisations of one annulus are homotopic as closed curves, up to
the direction. -/
theorem IsBandFamily.exists_middle_homotopy (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    {i : Fin n} {i' : Fin n'} (h : band b i = band b' i') :
    ∃ (κ : ℝ) (G : ℝ × ℝ → M), (κ = 1 ∨ κ = -1) ∧ Continuous G ∧
      (∀ t, G (0, t) = b i (t, 0)) ∧ (∀ t, G (1, t) = b' i' (κ * t, 0)) ∧
      ∀ u t, G (u, t + 1) = G (u, t) := by
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hband : ∀ {m : ℕ} (f : Fin m → ℝ × ℝ → M) (j : Fin m),
      band (fun i (x : ℝ × ℝ) => f i (x.1 / (2 * Real.pi), x.2)) j = band f j := by
    intro m f j
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨(p.1 / (2 * Real.pi), p.2), ⟨mem_univ _, hp⟩, rfl⟩
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      refine ⟨(2 * Real.pi * p.1, p.2), ⟨mem_univ _, hp⟩, ?_⟩
      show f j (2 * Real.pi * p.1 / (2 * Real.pi), p.2) = f j p
      rw [mul_div_cancel_left₀ _ hpi]
  obtain ⟨κ, e, ψ, hκ, -, hψ, happ, hper⟩ :=
    hb.isTwistedBandFamily.exists_isStripImmersion hb'.isTwistedBandFamily (i := i) (i' := i')
      (by rw [hband, hband, h])
  have hw : windSign (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) i 1 = 1 := by
    unfold windSign
    rw [if_pos fun s u => ?_]
    show b i ((s + 2 * Real.pi) / (2 * Real.pi), u) = b i (s / (2 * Real.pi), u)
    rw [add_div, div_self hpi, hb.2.1]
  rw [hw] at hper
  have hmem : ∀ t : ℝ, ((2 * Real.pi * t, (0 : ℝ)) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set _) :=
    fun t => ⟨mem_univ _, by norm_num, by norm_num⟩
  have hc : Continuous fun t : ℝ => ψ (2 * Real.pi * t, 0) :=
    hψ.contDiffOn.continuousOn.comp_continuous (by fun_prop) hmem
  have hstep : ∀ x y, b' i' (x + κ, y) = b' i' (x, y) := by
    intro x y
    rcases hκ with rfl | rfl
    · exact hb'.2.1 i' x y
    · rw [← hb'.2.1 i' (x + -1) y, neg_add_cancel_right]
  obtain ⟨g, hgc, hg, hg1⟩ : ∃ g : ℝ → ℝ × ℝ, Continuous g ∧ (∀ t, b' i' (g t) = b i (t, 0)) ∧
      ∀ t, g (t + 1) = ((g t).1 + κ, (g t).2) := by
    refine ⟨fun t => (κ * (ψ (2 * Real.pi * t, 0)).1 / (2 * Real.pi),
      e * (ψ (2 * Real.pi * t, 0)).2), (((continuous_const.mul hc.fst).div_const _).prodMk
        (continuous_const.mul hc.snd)), fun t => ?_, fun t => ?_⟩
    · have h1 := happ (2 * Real.pi * t, 0) (by norm_num)
      simpa only [mul_div_cancel_left₀ _ hpi] using h1
    · have h1 := hper (2 * Real.pi * t, 0) (by norm_num)
      simp only [mul_zero, one_mul] at h1
      simp only [mul_add (2 * Real.pi), mul_one, h1]
      ext
      · field_simp
      · rfl
  refine ⟨κ, fun z => b' i' ((1 - z.1) * (g z.2).1 + z.1 * (κ * z.2), (1 - z.1) * (g z.2).2), hκ,
    (hb'.1 i').continuous.comp (by fun_prop), fun t => ?_, fun t => ?_, fun u t => ?_⟩
  · rw [← hg t]
    simp
  · simp
  · refine Eq.trans (congrArg (b' i') ?_) (hstep _ _)
    rw [hg1]
    ext
    · ring
    · rfl

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Two curves with the same ends in one embedded rectangle are homotopic with fixed ends, also
when they are given in two parametrisations of the rectangle. -/
theorem exists_rectangle_homotopy {a a' : ℝ × ℝ → M} (ha : ContinuousOn a bandRect)
    (ha' : ContinuousOn a' bandRect) (hi : InjOn a' bandRect)
    (h : a '' bandRect ⊆ a' '' bandRect) {ℓ ℓ' : ℝ → ℝ × ℝ} (hℓ : Continuous ℓ)
    (hℓ' : Continuous ℓ') (hm : MapsTo ℓ (Icc 0 1) bandRect) (hm' : MapsTo ℓ' (Icc 0 1) bandRect)
    (h0 : a (ℓ 0) = a' (ℓ' 0)) (h1 : a (ℓ 1) = a' (ℓ' 1)) :
    ∃ G : ℝ × ℝ → M, ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = a (ℓ t)) ∧ (∀ t ∈ Icc (0 : ℝ) 1, G (1, t) = a' (ℓ' t)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = a (ℓ 0) ∧ G (u, 1) = a (ℓ 1) := by
  -- the change of parameters
  obtain ⟨φ, hφc, hφ⟩ : ∃ φ : ℝ × ℝ → ℝ × ℝ, ContinuousOn φ bandRect ∧
      ∀ p ∈ bandRect, φ p ∈ bandRect ∧ a' (φ p) = a p := by
    have hex : ∀ p : bandRect, ∃ q : bandRect, a' q = a p := fun p => by
      obtain ⟨q, hq, hqp⟩ := h (mem_image_of_mem a p.2)
      exact ⟨⟨q, hq⟩, hqp⟩
    choose θ hθ using hex
    have : CompactSpace bandRect := isCompact_iff_compactSpace.1 <| by
      unfold bandRect
      exact isCompact_Icc.prod isCompact_Icc
    have he : Topology.IsEmbedding fun q : bandRect => a' q :=
      ((continuousOn_iff_continuous_domRestrict.1 ha').isClosedEmbedding
        (injOn_iff_injective.1 hi)).isEmbedding
    have hθc : Continuous θ := by
      rw [he.continuous_iff]
      exact (continuousOn_iff_continuous_domRestrict.1 ha).congr fun p => (hθ p).symm
    classical
    refine ⟨fun p => if hp : p ∈ bandRect then θ ⟨p, hp⟩ else 0, ?_, fun p hp => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp hθc).congr fun p => ?_
      simp
    · simp only [dif_pos hp]
      exact ⟨(θ ⟨p, hp⟩).2, hθ _⟩
  have hconv : Convex ℝ bandRect := by
    unfold bandRect
    exact (convex_Icc 0 1).prod (convex_Icc (-1) 1)
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, a (ℓ s) = a' (ℓ' s) → φ (ℓ s) = ℓ' s := fun s hs hsa =>
    hi (hφ _ (hm hs)).1 (hm' hs) ((hφ _ (hm hs)).2.trans hsa)
  refine ⟨fun z => a' ((1 - z.1) • φ (ℓ z.2) + z.1 • ℓ' z.2), ?_, fun t ht => ?_, fun t ht => ?_,
    fun u hu => ?_⟩
  · refine ha'.comp ?_ fun z hz => hconv (hφ _ (hm hz.2)).1 (hm' hz.2) (by linarith [hz.1.2])
      hz.1.1 (by ring)
    have h2 : ContinuousOn (fun z : ℝ × ℝ => φ (ℓ z.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      hφc.comp (hℓ.comp continuous_snd).continuousOn fun z hz => hm hz.2
    exact ((continuousOn_const.sub continuousOn_fst).smul h2).add
      (continuousOn_fst.smul (hℓ'.comp continuous_snd).continuousOn)
  · simp [(hφ _ (hm ht)).2]
  · simp
  · simp only
    rw [hend 0 (by simp) h0, hend 1 (by simp) h1, ← add_smul, ← add_smul, sub_add_cancel, one_smul,
      one_smul, h0, h1]
    exact ⟨rfl, rfl⟩

end Skein
