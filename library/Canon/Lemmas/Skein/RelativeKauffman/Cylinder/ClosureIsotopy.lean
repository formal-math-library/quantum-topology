/-
The relative Kauffman skein module of the cylinder: closures of the two ends of a coned family of
relative links are isotopic framed links.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ClosureWindows
import Canon.Lemmas.Skein.WindowReplacement

/-!
# Closures of a coned family of relative links

A relative link of the cylinder whose rectangles are cones over the framed points near their ends
is closed up by an outer system to a framed link of `ℝ³`.  If two such relative links are the
ends of a family of relative links all coned to one depth, their closures by one outer system are
isotopic: the closure at the time `0` is swept out by bands of which the inner rectangles are
lengthwise windows, and the windows are replaced by the rectangles at the time `u`
(`Skein.WindowReplacement.exists_isBandDeformation`), which agree with those at the time `0` near
their ends, all of them being cones over the same framed points.

## Main results

* `Skein.RelKauffmanCylinder.end_eq_of_isRelFamily`: the ends of the rectangles of a family of
  relative links do not move.
* `Skein.RelKauffmanCylinder.mem_arcSet_of_isOuterSystem`: an outer system meets the cylinder in
  points of the rectangles of every relative link.
* `Skein.RelKauffmanCylinder.isotopic_closure`: closures of the two ends of a coned family are
  isotopic framed links.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- Every point of every framed point lies on the rectangles of a relative link. -/
theorem mem_arcSet_of_isRelLinkParam {k n m : ℕ} {ξ : Fin k → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (i : Fin k) {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    ξ i τ ∈ arcSet a := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9⟩ := h
  obtain ⟨-, -, hξinj, -⟩ := hξ
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨j, hj⟩ := h9 i
  obtain ⟨i₀, i₁, hj'⟩ := h8 j
  rcases hj with hj | hj
  · have h1 := (hj' 0 h0).1
    rw [neg_zero, hj] at h1
    obtain ⟨rfl, -⟩ := hξinj _ _ 0 h0 0 h0 h1
    have h2 := (hj' (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).1
    rw [neg_neg] at h2
    exact ⟨j, 0, -τ, le_rfl, zero_le_one, by rw [abs_neg]; exact abs_le.2 hτ, h2⟩
  · have h1 := (hj' 0 h0).2
    rw [hj] at h1
    obtain ⟨rfl, -⟩ := hξinj _ _ 0 h0 0 h0 h1
    exact ⟨j, 1, τ, zero_le_one, le_rfl, abs_le.2 hτ, (hj' τ hτ).2⟩

/-- A point of an outer system which lies in the cylinder lies on the rectangles of every relative
link. -/
theorem mem_arcSet_of_isOuterSystem {n k m : ℕ} {ξ : Fin (2 * n) → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) {m' : Equiv.Perm (Fin (2 * n))} {ε' : ℝ}
    {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c) {b : Fin k → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) {y : E3}
    (hy : y ∈ arcSet c) (hcyl : y ∈ cyl) : y ∈ arcSet a := by
  obtain ⟨j, s, t, hs0, hs1, ht, rfl⟩ := hy
  obtain ⟨-, -, -, hc4, hc5, -, -⟩ := hc
  have hmem : ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
  obtain ⟨i, hi⟩ := hc5 j
  rcases hc4 j (s, t) hmem hcyl with hs | hs
  · obtain rfl : s = 0 := hs
    rw [(hi t hmem.2).1]
    exact mem_arcSet_of_isRelLinkParam hξ h i hmem.2
  · obtain rfl : s = 1 := hs
    rw [(hi t hmem.2).2]
    exact mem_arcSet_of_isRelLinkParam hξ h (m' i) ⟨by linarith [hmem.2.2], by linarith [hmem.2.1]⟩

/-- In a family of relative links the ends of the rectangles do not move. -/
theorem end_eq_of_isRelFamily {k n m : ℕ} {ξ : Fin k → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) {b : ℝ → Fin n → ℝ × ℝ → E3}
    {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    a u j (0, t) = a 0 j (0, t) ∧ a u j (1, t) = a 0 j (1, t) := by
  obtain ⟨-, hasm, hpar⟩ := h
  obtain ⟨-, -, hξinj, -⟩ := hξ
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcont : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun v : ℝ => a v j (s, 0)) (Icc 0 1) := by
    intro s hs
    have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := (hasm j).continuousOn
    exact h1.comp (f := fun v : ℝ => ((v, s, 0) : ℝ × ℝ × ℝ)) (by fun_prop)
      fun v _ => ⟨mem_univ _, hs, h0⟩
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, (∀ v ∈ Icc (0 : ℝ) 1, ∃ i, a v j (s, 0) = ξ i 0) →
      a u j (s, 0) = a 0 j (s, 0) := by
    intro s hs hmaps
    exact isPreconnected_Icc.constant_of_mapsTo (T := range fun i => ξ i 0)
      (finite_range _).isDiscrete (hcont s hs)
      (fun v hv => by
        obtain ⟨i, hi⟩ := hmaps v hv
        exact ⟨i, hi.symm⟩) hu h01
  obtain ⟨-, -, -, -, -, -, -, h8u, -⟩ := hpar u hu
  obtain ⟨-, -, -, -, -, -, -, h80, -⟩ := hpar 0 h01
  obtain ⟨i₀, i₁, hiu⟩ := h8u j
  obtain ⟨i₀', i₁', hi0⟩ := h80 j
  have e0 : a u j (0, 0) = a 0 j (0, 0) := hconst 0 h01 fun v hv => by
    obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hpar v hv
    obtain ⟨i, _, hi⟩ := h8 j
    exact ⟨i, by rw [(hi 0 h0).1, neg_zero]⟩
  have e1 : a u j (1, 0) = a 0 j (1, 0) := hconst 1 ⟨zero_le_one, le_rfl⟩ fun v hv => by
    obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hpar v hv
    obtain ⟨_, i, hi⟩ := h8 j
    exact ⟨i, (hi 0 h0).2⟩
  rw [(hiu 0 h0).1, (hi0 0 h0).1, neg_zero] at e0
  rw [(hiu 0 h0).2, (hi0 0 h0).2] at e1
  obtain ⟨rfl, -⟩ := hξinj _ _ _ h0 _ h0 e0
  obtain ⟨rfl, -⟩ := hξinj _ _ _ h0 _ h0 e1
  exact ⟨by rw [(hiu t ht).1, (hi0 t ht).1], by rw [(hiu t ht).2, (hi0 t ht).2]⟩

/-- **Closures of the two ends of a coned family are isotopic.** -/
theorem isotopic_closure {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) (m' : Equiv.Perm (Fin (2 * n))) {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c) {L L' : Set E3}
    (h : ConedStep ξ ε L L') {K K' : FramedLink 𝓘(ℝ, E3) E3}
    (hK : (K : Set E3) = L ∪ arcSet c) (hK' : (K' : Set E3) = L' ∪ arcSet c) :
    K.IsotopicB K' := by
  obtain ⟨k, m, b, a, hfam, hcone, rfl, rfl⟩ := h
  have hfam' := hfam
  obtain ⟨hbsm, hasm, hpar⟩ := hfam'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the rectangles, extended to smooth maps of the plane
  have hext : ∀ j, ∃ g : ℝ × ℝ × ℝ → E3, ContDiff ℝ ∞ g ∧
      ∀ v, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g (v, q) = a v j q := fun j =>
    SeeleyExtension.exists_contDiff_extension_rect _ (hasm j)
  choose g hg hga using hext
  -- the closure at the time `0`, with the inner rectangles as windows
  obtain ⟨N, B, hB, hBset, hBwin⟩ :=
    exists_closure_windows ξ hξ m' hε hε' hc (hpar 0 h01) (hcone 0 h01)
  choose ι α w e hw he hwin using hBwin
  -- the time, slowed down so that it stays in `[0, 1]`
  have hst : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hW : ∀ v, (⋃ j, (fun q : ℝ × ℝ => g j (Real.smoothTransition v, q)) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) = arcSet (a (Real.smoothTransition v)) := by
    intro v
    ext y
    simp only [mem_iUnion, mem_image, arcSet, mem_ofPred_eq]
    constructor
    · rintro ⟨j, p, hp, rfl⟩
      exact ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, (hga j _ p hp).symm⟩
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      exact ⟨j, (s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, hga j _ _ ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩⟩
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  -- the windows are replaced by the rectangles at the time `u`
  obtain ⟨G, hG, hGset⟩ := WindowReplacement.exists_isBandDeformation hB
    (fun j q => g j (Real.smoothTransition q.1, q.2))
    (fun j => (hg j).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    hε ι α w e hw he
    (by
      intro j x t hx0 hx1 ht
      show _ = g j (Real.smoothTransition 0, x, t)
      rw [Real.smoothTransition.zero, hga j 0 (x, t) ⟨⟨hx0, hx1⟩, abs_le.1 ht⟩]
      exact hwin j x t hx0 hx1 ht)
    (by
      intro j v x t hx0 hx1 hx ht
      show g j (Real.smoothTransition v, x, t) = g j (Real.smoothTransition 0, x, t)
      have hmem : ((x, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨hx0, hx1⟩, abs_le.1 ht⟩
      rw [Real.smoothTransition.zero, hga j _ _ hmem, hga j _ _ hmem]
      have hends := end_eq_of_isRelFamily hξ hfam (hst v) j hmem.2
      rcases hx with hx | hx
      · rw [(hcone _ (hst v) j x ⟨hx0, hx⟩ t hmem.2).1, (hcone 0 h01 j x ⟨hx0, hx⟩ t hmem.2).1,
          hends.1]
      · have h1 := (hcone _ (hst v) j (1 - x) ⟨by linarith, by linarith⟩ t hmem.2).2
        have h2 := (hcone 0 h01 j (1 - x) ⟨by linarith, by linarith⟩ t hmem.2).2
        rw [sub_sub_cancel] at h1 h2
        rw [h1, h2, hends.2])
    (by
      intro v hv j p hp
      show Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => g j (Real.smoothTransition v, q)) p)
      obtain ⟨-, -, -, h4, -⟩ := hpar _ (hst v)
      have h1 := h4 j p hp
      rw [mfderivWithin_eq_fderivWithin] at h1
      have hgv : ContDiff ℝ ∞ fun q : ℝ × ℝ => g j (Real.smoothTransition v, q) :=
        (hg j).comp (contDiff_const.prodMk contDiff_id)
      rw [← (hgv.differentiable (by simp)).differentiableAt.fderivWithin (hud p hp),
        fderivWithin_congr (fun q hq => hga j _ q hq) (hga j _ p hp)]
      exact h1)
    (by
      intro v hv j j' p hp p' hp' hpp
      obtain ⟨-, -, -, -, h5, -⟩ := hpar _ (hst v)
      have hpp' : g j (Real.smoothTransition v, p) = g j' (Real.smoothTransition v, p') := hpp
      rw [hga j _ p hp, hga j' _ p' hp'] at hpp'
      exact h5 j j' p hp p' hp' hpp')
    (by
      intro v hv j p hp i s t ht hBp
      have hBp' : B i (s, t) = g j (Real.smoothTransition v, p) := hBp
      rw [hga j _ p hp] at hBp'
      have hcyl : B i (s, t) ∈ cyl := by
        obtain ⟨-, -, -, -, -, -, h7, -⟩ := hpar _ (hst v)
        rw [hBp']
        exact (h7 j p hp).1
      have hmem : B i (s, t) ∈ arcSet (a 0) := by
        have h1 : B i (s, t) ∈ bandSet B := ⟨i, s, t, ht, rfl⟩
        rw [hBset] at h1
        rcases h1 with h1 | h1
        · exact h1
        · exact mem_arcSet_of_isOuterSystem hξ hc (hpar 0 h01) h1 hcyl
      obtain ⟨j', s', t', hs0, hs1, ht', h2⟩ := hmem
      refine ⟨j', (s', t'), ⟨⟨hs0, hs1⟩, abs_le.1 ht'⟩, ?_⟩
      show _ = g j' (Real.smoothTransition 0, (s', t'))
      rw [Real.smoothTransition.zero, hga j' 0 _ ⟨⟨hs0, hs1⟩, abs_le.1 ht'⟩, h2])
  -- the annuli of the relative links
  have hGb : IsBandDeformation 𝓘(ℝ, E3) fun v => b (Real.smoothTransition v) := by
    refine ⟨fun i => ?_, fun v _ => (hpar _ (hst v)).1⟩
    rw [contMDiff_iff_contDiff]
    exact (hbsm i).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hdisj : ∀ v ∈ Icc (0 : ℝ) 1,
      Disjoint (bandSet (b (Real.smoothTransition v))) (bandSet (G v)) := by
    intro v hv
    rw [hGset v hv, hW v, hW 0, Real.smoothTransition.zero, hBset, Set.disjoint_left]
    rintro y ⟨i, s, t, ht, rfl⟩ hy
    obtain ⟨-, h2, -, -, -, h6, -⟩ := hpar _ (hst v)
    rcases hy with ⟨hy, hn⟩ | ⟨j, s', t', hs0, hs1, ht', hy⟩
    · rcases hy with hy | hy
      · exact hn hy
      · exact hn (mem_arcSet_of_isOuterSystem hξ hc (hpar 0 h01) hy
          (interior_subset (h2 i s t ht)))
    · exact h6 i j s t ht (s', t') ⟨⟨hs0, hs1⟩, abs_le.1 ht'⟩ hy.symm
  refine ((hGb.append hG hdisj).bandIsotopic ?_ ?_).isotopic
  · rw [hK, bandSet_append, hGset 0 h01, hW 0, Real.smoothTransition.zero, hBset,
      Set.sdiff_union_self]
    ext y
    simp only [mem_union]
    tauto
  · rw [hK', bandSet_append, hGset 1 h11, hW 0, hW 1, Real.smoothTransition.zero,
      Real.smoothTransition.one, hBset]
    ext y
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((hy | hy) | hy)
      · exact Or.inl hy
      · exact Or.inr (Or.inr hy)
      · by_cases h0 : y ∈ arcSet (a 0)
        · obtain ⟨j, s, t, hs0, hs1, ht, rfl⟩ := h0
          obtain ⟨-, -, -, -, -, -, h7, -⟩ := hpar 0 h01
          exact Or.inr (Or.inr (mem_arcSet_of_isOuterSystem hξ hc (hpar 1 h11) hy
            (h7 j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1))
        · exact Or.inr (Or.inl ⟨Or.inr hy, h0⟩)
    · rintro (hy | ⟨hy | hy, hn⟩ | hy)
      · exact Or.inl (Or.inl hy)
      · exact absurd hy hn
      · exact Or.inr hy
      · exact Or.inl (Or.inr hy)

end RelKauffmanCylinder

end Skein
