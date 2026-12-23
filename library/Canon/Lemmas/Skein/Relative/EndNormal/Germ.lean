/-
A rectangle of a relative framed link, read from an end.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Update
import Canon.Lemmas.Skein.Relative.Narrow

/-!
# A rectangle of a relative framed link, read from an end

The rectangle `a j` of a parametrised relative framed link, read from one of its ends by
`Skein.endGerm`, is again a smooth embedded rectangle which meets the boundary of the region
exactly in its two end lines and misses the closed bands and the other rectangles.  For a family
of links, a set of points which lie on the rectangle `j` at all times has a neighbourhood which
misses the closed bands and the other rectangles at all times
(`Skein.IsRelFamily.exists_isOpen_forall_notMem`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

omit [TopologicalSpace W] in
/-- A rectangle read from an end, at a point. -/
theorem endGerm_apply (a : ℝ × ℝ → W) (e : Bool) (q : ℝ × ℝ) :
    endGerm a e q = a (endFlip e q) := by
  rw [endGerm_eq_comp_endFlip, Function.comp_apply]

/-- A smooth family of rectangles, read from an end, is a smooth family. -/
theorem contMDiffOn_endGerm_family {a : ℝ → ℝ × ℝ → W} (e : Bool)
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => endGerm (a q.1) e q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1, endFlip e q.2) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk ((contDiff_endFlip e).comp contDiff_snd)
  have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ => ((q.1, endFlip e q.2) : ℝ × ℝ × ℝ))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    fun q hq => ⟨mem_univ _, endFlip_mem hq.2⟩
  have h := ha.comp hρ.contMDiff.contMDiffOn hmaps
  refine h.congr fun q _ => ?_
  rw [endGerm_apply]
  rfl

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- A rectangle of a relative framed link, read from an end, is smooth. -/
theorem IsRelLinkParam.contMDiffOn_endGerm (h : IsRelLinkParam I N ξ b a) (j : Fin m)
    (e : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (endGerm (a j) e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [endGerm_eq_comp_endFlip]
  exact (h.2.2.1 j).comp (contDiff_endFlip e).contMDiff.contMDiffOn fun q hq => endFlip_mem hq

/-- A rectangle of a relative framed link, read from an end, is injective. -/
theorem IsRelLinkParam.injOn_endGerm (h : IsRelLinkParam I N ξ b a) (j : Fin m) (e : Bool) :
    InjOn (endGerm (a j) e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  intro p hp p' hp' heq
  rw [endGerm_apply, endGerm_apply] at heq
  have h1 := (h.2.2.2.2.1 j j _ (endFlip_mem hp) _ (endFlip_mem hp') heq).2
  have h2 := congrArg (endFlip e) h1
  rwa [endFlip_endFlip, endFlip_endFlip] at h2

/-- A rectangle of a relative framed link, read from an end, is immersed. -/
theorem IsRelLinkParam.injective_mfderivWithin_endGerm (h : IsRelLinkParam I N ξ b a)
    (j : Fin m) (e : Bool) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (endGerm (a j) e)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  rw [endGerm_eq_comp_endFlip]
  exact KRel.injective_mfderivWithin_comp_of_within (h.2.2.1 j) hD
    (fun q hq => endFlip_mem hq) hp
    (((contDiff_endFlip e).differentiable (by simp)) p).differentiableWithinAt
    (injective_fderivWithin_endFlip e (hD p hp)) (h.2.2.2.1 j _ (endFlip_mem hp))

/-- A rectangle of a relative framed link, read from an end, meets the boundary of the region
exactly in its two end lines. -/
theorem IsRelLinkParam.endGerm_mem_regionBoundary_iff (h : IsRelLinkParam I N ξ b a)
    (j : Fin m) (e : Bool) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    endGerm (a j) e p ∈ regionBoundary I N ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [endGerm_apply]
  exact ((h.2.2.2.2.2.2.1 j _ (endFlip_mem hp)).2).trans (endFlip_fst_eq_iff e p)

/-- The closed bands of a relative framed link miss a rectangle read from an end. -/
theorem IsRelLinkParam.band_ne_endGerm (h : IsRelLinkParam I N ξ b a) (i : Fin n) (j : Fin m)
    (e : Bool) (s t : ℝ) (ht : |t| ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : b i (s, t) ≠ endGerm (a j) e p := by
  rw [endGerm_apply]
  exact h.2.2.2.2.2.1 i j s t ht _ (endFlip_mem hp)

/-- The other rectangles of a relative framed link miss a rectangle read from an end. -/
theorem IsRelLinkParam.arc_ne_endGerm (h : IsRelLinkParam I N ξ b a) {j j' : Fin m}
    (hj : j' ≠ j) (e : Bool) {p' p : ℝ × ℝ} (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : a j' p' ≠ endGerm (a j) e p := by
  rw [endGerm_apply]
  exact fun heq => hj (h.2.2.2.2.1 j' j _ hp' _ (endFlip_mem hp) heq).1

/-- **A neighbourhood which misses the rest of the link at all times.**  Let `(b u, a u)` be a
family of relative framed links and `Λ` a set of points which at every time of `[0, 1]` lie on
the rectangle `j`.  Then `Λ` has an open neighbourhood which at all times of `[0, 1]` misses
the closed bands and the other rectangles. -/
theorem IsRelFamily.exists_isOpen_forall_notMem {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (h : IsRelFamily I N ξ b a) (j : Fin m) {Λ : Set W}
    (hΛ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Λ, ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a u j p = x) :
    ∃ O : Set W, IsOpen O ∧ Λ ⊆ O ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ i s t, |t| ≤ 1 → b u i (s, t) ∉ O) ∧
      ∀ j', j' ≠ j → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a u j' p ∉ O := by
  obtain ⟨hb, ha, hp⟩ := h
  set D : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) with hD
  have hDc : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hDsub : D ⊆ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun q hq => ⟨mem_univ _, hq.2⟩
  set Kb : Set W := ⋃ i, (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) '' D with hKb
  set Ka : Set W := ⋃ j' : {j' : Fin m // j' ≠ j},
    (fun q : ℝ × ℝ × ℝ => a q.1 j'.1 q.2) '' D with hKa
  have hKbc : IsCompact Kb := isCompact_iUnion fun i => hDc.image (hb i).continuous
  have hKac : IsCompact Ka :=
    isCompact_iUnion fun j' => hDc.image_of_continuousOn ((ha j'.1).continuousOn.mono hDsub)
  refine ⟨(Kb ∪ Ka)ᶜ, (hKbc.union hKac).isClosed.isOpen_compl, fun x hx hxK => ?_,
    fun u hu => ⟨fun i s t ht hO => hO (Or.inl ?_), fun j' hj' p hp' hO => hO (Or.inr ?_)⟩⟩
  · rcases hxK with hxK | hxK
    · obtain ⟨i, ⟨u, s, t⟩, hq, rfl⟩ := mem_iUnion.1 hxK
      obtain ⟨p, hp', hpx⟩ := hΛ u hq.1 _ hx
      exact (hp u hq.1).2.2.2.2.2.1 i j s t (abs_le.2 hq.2.2) p hp' hpx.symm
    · obtain ⟨j', ⟨u, p'⟩, hq, rfl⟩ := mem_iUnion.1 hxK
      obtain ⟨p, hp', hpx⟩ := hΛ u hq.1 _ hx
      exact j'.2 ((hp u hq.1).2.2.2.2.1 j'.1 j p' hq.2 p hp' hpx.symm).1
  · have hper : Function.Periodic (fun s : ℝ => b u i (s, t)) 1 :=
      fun s => (hp u hu).1.2.1 i s t
    have hfr : b u i (Int.fract s, t) = b u i (s, t) := by
      have h1 := (hper.int_mul (-⌊s⌋)) s
      have h2 : s + ((-⌊s⌋ : ℤ) : ℝ) * 1 = Int.fract s := by
        rw [Int.fract]
        push_cast
        ring
      rw [h2] at h1
      exact h1
    exact mem_iUnion.2 ⟨i, (u, Int.fract s, t),
      ⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, hfr⟩
  · exact mem_iUnion.2 ⟨⟨j', hj'⟩, (u, p), ⟨hu, hp'⟩, rfl⟩

end Skein
