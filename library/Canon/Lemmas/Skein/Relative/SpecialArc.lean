/-
Relative framed links with two framed points: a special framed arc and a framed link.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Reparam
import Canon.Lemmas.Skein.RelFibred.Junction
import Canon.Lemmas.Skein.Relative.TransverseToBoundary

/-!
# Special framed arcs

Let `γ₀` and `γ₁` be two disjoint arcs in the boundary of a manifold.  Przytycki and Sikora join
them by a special framed arc: an embedded rectangle whose ends are run through like `γ₀` and `γ₁`
and whose other points lie in the interior.  With a disjoint framed link in the interior it is a
relative framed link.  These are the links that respect the directions of the framed points `γ₀`,
reversed, and `γ₁`.

## Main result

* `Skein.isDirectedRelLink_iff_exists_specialArc`
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

variable [T2Space W] [IsManifold I ∞ W] {γ₀ γ₁ : ℝ → W} {L : Set W}

/-- **The relative framed links of Przytycki and Sikora.**  Let `γ₀` and `γ₁` be two disjoint
embedded arcs in the boundary of `W`.  The relative framed links that respect the directions of
`γ₀`, reversed, and `γ₁` are the disjoint unions of a framed link `K` in the interior of `W` and a
special framed arc: the image of an embedded rectangle `a` with the ends `γ₀` and `γ₁`, transverse
to the boundary there, and otherwise in the interior of `W`. -/
theorem isDirectedRelLink_iff_exists_specialArc (hγ : IsFramedPoints I univ ![γ₀, γ₁]) :
    IsDirectedRelLink I univ ![fun t => γ₀ (-t), γ₁] L ↔
      ∃ (K : FramedLink I W) (a : ℝ × ℝ → W),
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a (Icc 0 1 ×ˢ Icc (-1) 1) p)) ∧
        InjOn a (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, a (0, t) = γ₀ t ∧ a (1, t) = γ₁ t) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, I.IsInteriorPoint (a (s, t))) ∧
        IsTransverseToBoundary I univ (fun _ : Fin 1 => a) ∧
        Disjoint (K : Set W) (a '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
        L = (K : Set W) ∪ a '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  have hset : ∀ a : ℝ × ℝ → W,
      arcSet (fun _ : Fin 1 => a) = a '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun a => by
    ext x
    constructor
    · rintro ⟨-, s, t, h0, h1, ht, rfl⟩
      exact ⟨(s, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨⟨h0, h1⟩, ht⟩, rfl⟩
      exact ⟨0, s, t, h0, h1, abs_le.2 ht, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  constructor
  · rintro ⟨⟨n', m', b', a', ⟨⟨δ, -, h'⟩, ht⟩, hL'⟩, n, m, b, a, h, hL⟩
    -- every rectangle joins the two framed points, so there is only one
    have hends : ∀ j, ∃ r, ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (KRel.rectFlip r (0, t)) = γ₀ t ∧ a j (KRel.rectFlip r (1, t)) = γ₁ t := fun j => by
      obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
      have hii : i ≠ i' := by
        rintro rfl
        have h1 : a j (0, 0) = a j (1, 0) := by rw [(hi 0 h0).1, (hi 0 h0).2, neg_zero]
        simpa using (h.2.2.2.2.1 j j (0, 0) ⟨h01, h0⟩ (1, 0) ⟨h11, h0⟩ h1).2
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hii
      · exact ⟨false, fun t ht => by simpa using hi t ht⟩
      · refine ⟨true, fun t ht => ?_⟩
        simpa using (hi (-t) (hneg ht)).symm
      · exact absurd rfl hii
    choose r hr using hends
    obtain ⟨j₀, -⟩ := h.2.2.2.2.2.2.2.2 0
    have h1 := h.rectFlip r
    have hj : ∀ j, j = j₀ := fun j => (h1.2.2.2.2.1 j j₀ (0, 0) ⟨h01, h0⟩ (0, 0) ⟨h01, h0⟩
      ((hr j 0 h0).1.trans (hr j₀ 0 h0).1.symm)).1
    have h2 : arcSet a = (fun p => a j₀ (KRel.rectFlip (r j₀) p)) '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
      rw [← arcSet_rectFlip a r, ← hset]
      ext x
      constructor
      · rintro ⟨j, hx⟩
        obtain rfl := hj j
        exact ⟨0, hx⟩
      · rintro ⟨_, hx⟩
        exact ⟨j₀, hx⟩
    refine ⟨⟨bandSet b, n, b, h.1, rfl⟩, fun p => a j₀ (KRel.rectFlip (r j₀) p), h1.2.2.1 j₀,
      h1.2.2.2.1 j₀, fun p hp q hq e => (h1.2.2.2.2.1 j₀ j₀ p hp q hq e).2, hr j₀,
      fun s hs t ht => ?_, fun j => ht.of_union_eq h' h1 ?_ j₀, ?_, ?_⟩
    · refine (I.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
      have h3 := (h1.2.2.2.2.2.2.1 j₀ (s, t) ⟨⟨hs.1.le, hs.2.le⟩, ht⟩).2.1
        (by rw [regionBoundary_univ_eq_boundary]; exact hb)
      exact h3.elim hs.1.ne' hs.2.ne
    · rw [arcSet_rectFlip, ← hL, hL']
    · refine disjoint_left.2 ?_
      rintro _ ⟨i, s, t, hst, rfl⟩ ⟨p, hp, e⟩
      exact h1.2.2.2.2.2.1 i j₀ s t hst p hp e.symm
    · rw [hL, h2]
      rfl
  · rintro ⟨K, a, hsm, himm, hinj, hend, hint, ht, hd, rfl⟩
    obtain ⟨n, b, hb, hK⟩ := K.exists_bands
    have h : IsRelLinkParam I univ ![fun t => γ₀ (-t), γ₁] b fun _ : Fin 1 => a := by
      refine ⟨hb, fun _ _ _ _ => by simp, fun _ => hsm, fun _ => himm, fun j j' p hp p' hp' e =>
        ⟨Subsingleton.elim _ _, hinj hp hp' e⟩, fun i j s t hst p hp e => ?_, fun _ p hp =>
          ⟨mem_univ _, ?_⟩, fun _ => ⟨0, 1, fun t ht => ?_⟩, fun i => ⟨0, ?_⟩⟩
      · exact hd.ne_of_mem (hK ▸ ⟨i, s, t, hst, rfl⟩ : b i (s, t) ∈ K.carrier) ⟨p, hp, rfl⟩ e
      · obtain ⟨s, t⟩ := p
        refine ⟨fun hb => ?_, ?_⟩
        · by_contra hs
          rw [not_or] at hs
          refine (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint s
            ⟨hp.1.1.lt_of_ne (Ne.symm hs.1), hp.1.2.lt_of_ne hs.2⟩ t hp.2) ?_
          rwa [regionBoundary_univ_eq_boundary] at hb
        · rintro (rfl | rfl)
          · exact mem_of_eq_of_mem (hend t hp.2).1 (hγ.2.2.2 0 t hp.2)
          · exact mem_of_eq_of_mem (hend t hp.2).2 (hγ.2.2.2 1 t hp.2)
      · simpa using hend t ht
      · fin_cases i
        · exact .inl (by simpa using (hend 0 h0).1)
        · exact .inr (hend 0 h0).2
    have h1 := h.isDirectedRelLink ht
    rw [hset, ← hK] at h1
    exact h1

end Skein
