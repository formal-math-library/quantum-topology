/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.ArcUnit
import Canon.Lemmas.Skein.Relative.UnionRest
import Canon.Lemmas.Skein.Relative.IsoNarrow

/-!
# Two framings of the same parametrised cores

Let `b`, `a` and `b'`, `a'` parametrise two relative framed links of a region of an oriented
three-manifold, with as many closed bands and as many rectangles, such that corresponding bands
have the same centre line and corresponding rectangles agree near their two ends.  Then the
classes of the two links in the relative Kauffman bracket skein module differ by a power of
`-A³`.

Both links are narrowed by one taper, so thin that the narrowed closed bands of the first link
miss the rectangles of the second and every narrowed rectangle of the second link misses the
other rectangles of the first.  Then every *hybrid* — the narrowed closed bands of the first
link, with the narrowed rectangles of the second link for some indices and those of the first
link for the others — parametrises a relative framed link (`Skein.IsRelLinkParam.ite_arcs`).
The rectangles are exchanged one at a time, each exchange multiplying the class by a power of
`-A³` (`Skein.IsRelLinkParam.exists_zpow_smul_mk_eq_of_arc_core_eq`), and at the end the closed
bands are exchanged all at once (`Skein.IsRelLinkParam.exists_zpow_smul_mk_eq_of_core_eq`).

## Main statements

* `Skein.exists_isTaper_forall_le`: finitely many tapers have a common narrower taper.
* `Skein.IsRelLinkParam.ite_arcs`: hybrids of two parametrised relative framed links.
* `Skein.IsRelLinkParam.exists_zpow_smul_mk_eq_of_cores_eq`: two parametrised relative framed
  links with the same centre lines and the same rectangles near the ends have classes differing
  by a power of `-A³`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m n' : ℕ} {ξ : Fin k → ℝ → W}

/-- Finitely many tapers have a common narrower taper. -/
theorem exists_isTaper_forall_le {ι : Type*} (T : Finset ι) {c : ι → ℝ} {w : ι → ℝ → ℝ}
    (h : ∀ i ∈ T, IsTaper (c i) (w i)) :
    ∃ (c₀ : ℝ) (w₀ : ℝ → ℝ), IsTaper c₀ w₀ ∧
      ∀ i ∈ T, c₀ ≤ c i ∧ ∀ s ∈ Icc (0 : ℝ) 1, w₀ s ≤ w i s := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 1, isTaper_one, by simp⟩
  | insert i T hi ih =>
    obtain ⟨c₀, w₀, h₀, hle⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi' := h i (Finset.mem_insert_self i T)
    refine ⟨c₀ * c i, fun s => w₀ s * w i s, h₀.mul hi', fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨mul_le_of_le_one_left hi'.pos.le h₀.le_one, fun s hs =>
        mul_le_of_le_one_left (hi'.width_pos s hs).le (h₀.width_le_one s hs)⟩
    · exact ⟨(mul_le_of_le_one_right h₀.pos.le hi'.le_one).trans (hle j hj).1, fun s hs =>
        (mul_le_of_le_one_right (h₀.width_pos s hs).le (hi'.width_le_one s hs)).trans
          ((hle j hj).2 s hs)⟩

/-- **Hybrids of two relative framed links.**  Let `b`, `a` and `b'`, `a'` parametrise two
relative framed links with the same framed points, as many rectangles, and the same ends of the
rectangles.  If the closed bands `b` miss the rectangles `a'`, and every rectangle `a j` misses
the rectangles `a' j'` with `j' ≠ j`, then the closed bands `b` with the rectangles `a' j` for
`j` in a set `T` of indices and `a j` for the other `j` parametrise a relative framed link. -/
theorem IsRelLinkParam.ite_arcs {b : Fin n → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W}
    {a a' : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b' a')
    (hend : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a' j (0, t) = a j (0, t) ∧ a' j (1, t) = a j (1, t))
    (hba : ∀ i j s t, |t| ≤ 1 → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b i (s, t) ≠ a' j p)
    (haa : ∀ j j', j ≠ j' → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p ≠ a' j' p') (T : Finset (Fin m)) :
    IsRelLinkParam I N ξ b fun j => if j ∈ T then a' j else a j := by
  obtain ⟨hb, hbN, hsm, himm, hinj, hbar, hbd, hends, hall⟩ := h
  obtain ⟨-, -, hsm', himm', hinj', -, hbd', hends', -⟩ := h'
  set f : Fin m → ℝ × ℝ → W := fun j => if j ∈ T then a' j else a j with hf
  have hfT : ∀ j, j ∈ T → f j = a' j := fun j hj => if_pos hj
  have hfT' : ∀ j, j ∉ T → f j = a j := fun j hj => if_neg hj
  refine ⟨hb, hbN, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_,
    fun i j s t ht p hp => ?_, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · by_cases hj : j ∈ T
    · rw [hfT j hj]
      exact hsm' j
    · rw [hfT' j hj]
      exact hsm j
  · by_cases hj : j ∈ T
    · rw [hfT j hj]
      exact himm' j p hp
    · rw [hfT' j hj]
      exact himm j p hp
  · by_cases hj : j ∈ T <;> by_cases hj' : j' ∈ T
    · rw [hfT j hj, hfT j' hj'] at heq
      exact hinj' j j' p hp p' hp' heq
    · rw [hfT j hj, hfT' j' hj'] at heq
      exact absurd heq.symm (haa j' j (fun e => hj' (e ▸ hj)) p' hp' p hp)
    · rw [hfT' j hj, hfT j' hj'] at heq
      exact absurd heq (haa j j' (fun e => hj (e ▸ hj')) p hp p' hp')
    · rw [hfT' j hj, hfT' j' hj'] at heq
      exact hinj j j' p hp p' hp' heq
  · by_cases hj : j ∈ T
    · rw [hfT j hj]
      exact hba i j s t ht p hp
    · rw [hfT' j hj]
      exact hbar i j s t ht p hp
  · by_cases hj : j ∈ T
    · rw [hfT j hj]
      exact hbd' j p hp
    · rw [hfT' j hj]
      exact hbd j p hp
  · by_cases hj : j ∈ T
    · rw [hfT j hj]
      exact hends' j
    · rw [hfT' j hj]
      exact hends j
  · obtain ⟨j, hj⟩ := hall i
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    refine ⟨j, ?_⟩
    by_cases hjT : j ∈ T
    · rw [hfT j hjT, (hend j 0 h0).1, (hend j 0 h0).2]
      exact hj
    · rw [hfT' j hjT]
      exact hj

/-- **Two framings of the same parametrised cores.**  Let `b`, `a` and `b'`, `a'` parametrise
two relative framed links of a region of an oriented three-manifold such that the closed bands
`b' i` and `b i` have the same centre line, the rectangles `a' j` and `a j` have the same centre
line, and `a' j` and `a j` agree on the collars `σ ≤ δ` and `1 - δ ≤ σ` of their two ends.  Then
the class of the second link in the relative Kauffman bracket skein module is a power of `-A³`
times the class of the first. -/
theorem IsRelLinkParam.exists_zpow_smul_mk_eq_of_cores_eq (o : Manifold.Orientation I W)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {b b' : Fin n → ℝ × ℝ → W}
    {a a' : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b' a')
    (hb : ∀ i s, b' i (s, 0) = b i (s, 0))
    (ha : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, a' j (σ, 0) = a j (σ, 0)) {δ : ℝ} (hδ : 0 < δ)
    (hcol : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ ∨ 1 - δ ≤ σ → ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j (σ, t) = a j (σ, t)) :
    ∃ z : ℤ, Directed.RelSkeinModule.mk o N ξ R A (bandSet b' ∪ arcSet a') =
      (((-(A ^ 3)) ^ z : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
        (bandSet b ∪ arcSet a) := by
  have hends : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a' j (0, t) = a j (0, t) ∧ a' j (1, t) = a j (1, t) :=
    fun j t ht => ⟨hcol j 0 ⟨le_rfl, zero_le_one⟩ (Or.inl hδ.le) t ht,
      hcol j 1 ⟨zero_le_one, le_rfl⟩ (Or.inr (by linarith)) t ht⟩
  -- a taper that narrows the closed bands `b` off the rectangles `a'`
  have hcore₁ : Disjoint (relCoreSet b fun j : Fin 0 => (j.elim0 : ℝ × ℝ → W)) (arcSet a') := by
    refine disjoint_left.2 ?_
    rintro x (⟨i, s, rfl⟩ | ⟨j₀, -⟩) ⟨j, s', t', hs0, hs1, ht', he⟩
    · exact h'.2.2.2.2.2.1 i j s 0 (by simp) (s', t') ⟨⟨hs0, hs1⟩, abs_le.1 ht'⟩
        ((hb i s).trans he.symm)
    · exact j₀.elim0
  obtain ⟨c₁, w₁, ht₁, hd₁⟩ := exists_isTaper_forall_disjoint
    (b := fun _ : ℝ => b) (a := fun (_ : ℝ) (j : Fin 0) => (j.elim0 : ℝ × ℝ → W))
    (fun i => (h.1.1 i).continuous.comp continuous_snd) (fun j => j.elim0)
    (isCompact_singleton (x := (0 : ℝ))) (fun _ _ i s t => h.1.2.1 i s t) h'.isClosed_arcSet
    (fun _ _ j => j.elim0) (fun _ _ => hcore₁)
  -- for every rectangle `a' j₀` a taper that narrows it off the rectangles `a j`, `j ≠ j₀`
  have hrect : ∀ j₀ : Fin m, ∃ (c : ℝ) (w : ℝ → ℝ), IsTaper c w ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ w σ → ∀ j, j ≠ j₀ →
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p ≠ a' j₀ (σ, t) := by
    intro j₀
    set K : Set W := ⋃ j : Fin m, ⋃ _ : j ≠ j₀, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      with hK
    have hKc : IsClosed K := isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.2.2.1 j).continuousOn).isClosed
    have hmemK : ∀ x, x ∈ K ↔
        ∃ j, j ≠ j₀ ∧ ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p = x := by
      intro x
      simp only [hK, mem_iUnion, mem_image, exists_prop]
    have hnot : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j₀ p ∉ K := by
      intro p hp hx
      obtain ⟨j, hj, p', hp', he⟩ := (hmemK _).1 hx
      exact hj (h.2.2.2.2.1 j j₀ p' hp' p hp he).1
    obtain ⟨c, w, ht, hd⟩ := exists_isTaper_forall_disjoint
      (b := fun (_ : ℝ) (i : Fin 0) => (i.elim0 : ℝ × ℝ → W))
      (a := fun (_ : ℝ) (_ : Fin 1) => a' j₀) (fun i => i.elim0)
      (fun _ => (h'.2.2.1 j₀).continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)
      (isCompact_singleton (x := (0 : ℝ))) (fun _ _ i => i.elim0) hKc
      (fun _ _ _ t ht => by
        rw [(hends j₀ t ht).1, (hends j₀ t ht).2]
        exact ⟨hnot _ ⟨⟨le_rfl, zero_le_one⟩, ht⟩, hnot _ ⟨⟨zero_le_one, le_rfl⟩, ht⟩⟩)
      (fun _ _ => disjoint_left.2 (by
        rintro x (⟨i, -⟩ | ⟨-, s, hs0, hs1, rfl⟩)
        · exact i.elim0
        · change a' j₀ (s, 0) ∉ K
          rw [ha j₀ s ⟨hs0, hs1⟩]
          exact hnot _ ⟨⟨hs0, hs1⟩, by norm_num, zero_le_one⟩))
    refine ⟨c, w, ht, fun σ hσ t htw j hj p hp he => ?_⟩
    have h1 : a' j₀ (σ, t) ∈ narrowSet c w (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → W))
        fun _ : Fin 1 => a' j₀ :=
      (mem_narrowSet_iff ht).2 (Or.inr ⟨0, σ, t, hσ.1, hσ.2, htw, rfl⟩)
    exact disjoint_left.1 (hd 0 rfl) h1 ((hmemK _).2 ⟨j, hj, p, hp, he⟩)
  choose cr wr htr hdr using hrect
  obtain ⟨c₂, w₂, ht₂, hle₂⟩ := exists_isTaper_forall_le Finset.univ (c := cr) (w := wr)
    fun j _ => htr j
  -- one taper for both links
  have ht : IsTaper (c₁ * c₂) fun s => w₁ s * w₂ s := ht₁.mul ht₂
  set c : ℝ := c₁ * c₂ with hc
  set w : ℝ → ℝ := fun s => w₁ s * w₂ s with hw
  have hcc₁ : c ≤ c₁ := mul_le_of_le_one_right ht₁.pos.le ht₂.le_one
  have hww : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, w σ ≤ wr j σ := fun j σ hσ =>
    (mul_le_of_le_one_left (ht₂.width_pos σ hσ).le (ht₁.width_le_one σ hσ)).trans
      ((hle₂ j (Finset.mem_univ j)).2 σ hσ)
  have habs : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, |w σ * t| ≤ w σ := by
    intro σ hσ t ht'
    rw [abs_mul, abs_of_pos (ht.width_pos σ hσ)]
    exact mul_le_of_le_one_right (ht.width_pos σ hσ).le (abs_le.2 ht')
  have hN : IsRelLinkParam I N ξ (thinBand c b) (narrowArc (fun _ => w) a) :=
    h.narrow_of_isTaper ht
  have hN' : IsRelLinkParam I N ξ (thinBand c b') (narrowArc (fun _ => w) a') :=
    h'.narrow_of_isTaper ht
  have hendsN : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      narrowArc (fun _ => w) a' j (0, t) = narrowArc (fun _ => w) a j (0, t) ∧
        narrowArc (fun _ => w) a' j (1, t) = narrowArc (fun _ => w) a j (1, t) := by
    intro j t ht'
    simp only [narrowArc_apply, ht.width_zero, ht.width_one, one_mul]
    exact hends j t ht'
  have hba : ∀ i j s t, |t| ≤ 1 → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      thinBand c b i (s, t) ≠ narrowArc (fun _ => w) a' j p := by
    intro i j s t ht' p hp he
    have h1 : thinBand c b i (s, t) ∈
        narrowSet c₁ w₁ b fun j : Fin 0 => (j.elim0 : ℝ × ℝ → W) := by
      refine (mem_narrowSet_iff ht₁).2 (Or.inl ⟨i, s, c * t, ?_, (thinBand_apply c b i s t).symm⟩)
      rw [abs_mul, abs_of_pos ht.pos]
      exact (mul_le_of_le_one_right ht.pos.le ht').trans hcc₁
    have h2 : narrowArc (fun _ => w) a' j p ∈ arcSet a' :=
      ⟨j, p.1, w p.1 * p.2, hp.1.1, hp.1.2,
        (habs p.1 hp.1 p.2 hp.2).trans (ht.width_le_one _ hp.1), rfl⟩
    exact disjoint_left.1 (hd₁ 0 rfl) h1 (he ▸ h2)
  have haa : ∀ j j', j ≠ j' → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        narrowArc (fun _ => w) a j p ≠ narrowArc (fun _ => w) a' j' p' := by
    intro j j' hjj p hp p' hp' he
    exact hdr j' p'.1 hp'.1 (w p'.1 * p'.2) ((habs _ hp'.1 _ hp'.2).trans (hww j' _ hp'.1)) j hjj
      (p.1, w p.1 * p.2)
      ⟨hp.1, abs_le.1 ((habs _ hp.1 _ hp.2).trans (ht.width_le_one _ hp.1))⟩ he
  -- the hybrids: the narrowed rectangles of the second link for the indices of `T`
  set hy : Finset (Fin m) → Fin m → ℝ × ℝ → W := fun T j =>
    if j ∈ T then narrowArc (fun _ => w) a' j else narrowArc (fun _ => w) a j with hhy
  have hyb : ∀ T : Finset (Fin m), IsRelLinkParam I N ξ (thinBand c b) (hy T) := fun T =>
    hN.ite_arcs hN' hendsN hba haa T
  -- the rectangles are changed one by one
  have hchain : ∀ T : Finset (Fin m), ∃ z : ℤ,
      Directed.RelSkeinModule.mk o N ξ R A (bandSet (thinBand c b) ∪ arcSet (hy T)) =
        (((-(A ^ 3)) ^ z : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
          (bandSet (thinBand c b) ∪ arcSet (narrowArc (fun _ => w) a)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : hy ∅ = narrowArc (fun _ => w) a := by
        funext j
        simp [hhy]
      exact ⟨0, by rw [h0, zpow_zero, Units.val_one, one_smul]⟩
    | insert j₀ T hj₀ ih =>
      obtain ⟨z, hz⟩ := ih
      have hne : ∀ j, j ≠ j₀ → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
          hy (insert j₀ T) j p = hy T j p := by
        intro j hj p _
        simp [hhy, Finset.mem_insert, hj]
      have e1 : hy (insert j₀ T) j₀ = narrowArc (fun _ => w) a' j₀ := by
        simp [hhy]
      have e2 : hy T j₀ = narrowArc (fun _ => w) a j₀ := by
        simp [hhy, hj₀]
      have hcore : ∀ σ ∈ Icc (0 : ℝ) 1, hy (insert j₀ T) j₀ (σ, 0) = hy T j₀ (σ, 0) := by
        intro σ hσ
        rw [e1, e2, narrowArc_apply, narrowArc_apply, mul_zero]
        exact ha j₀ σ hσ
      have hcolN : ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ ∨ 1 - δ ≤ σ → ∀ t ∈ Icc (-1 : ℝ) 1,
          hy (insert j₀ T) j₀ (σ, t) = hy T j₀ (σ, t) := by
        intro σ hσ hor t ht'
        rw [e1, e2, narrowArc_apply, narrowArc_apply]
        exact hcol j₀ σ hσ hor _
          (abs_le.1 ((habs σ hσ t ht').trans (ht.width_le_one σ hσ)))
      obtain ⟨z₁, hz₁⟩ := (hyb T).exists_zpow_smul_mk_eq_of_arc_core_eq o hE R A
        (hyb (insert j₀ T)) j₀ hne hcore hδ hcolN
      exact ⟨z₁ + z, by rw [hz₁, hz, zpow_add, Units.val_mul, mul_smul]⟩
  obtain ⟨z, hz⟩ := hchain Finset.univ
  have huniv : hy Finset.univ = narrowArc (fun _ => w) a' := by
    funext j
    simp [hhy]
  have hyu := hyb Finset.univ
  rw [huniv] at hz hyu
  -- the closed bands
  obtain ⟨z₂, hz₂⟩ := hyu.exists_zpow_smul_mk_eq_of_core_eq o hE R A hN' fun i s => by
    rw [thinBand_apply, thinBand_apply, mul_zero]
    exact hb i s
  have e := Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A
    (h.relBandIsotopic_narrow ht.pos ht.le_one (fun _ => ht.contDiff) (fun _ => ht.width_pos)
      (fun _ => ht.width_le_one) fun _ => ⟨ht.width_zero, ht.width_one⟩)
  have e' := Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A
    (h'.relBandIsotopic_narrow ht.pos ht.le_one (fun _ => ht.contDiff) (fun _ => ht.width_pos)
      (fun _ => ht.width_le_one) fun _ => ⟨ht.width_zero, ht.width_one⟩)
  exact ⟨z₂ + z, by rw [e, e', hz₂, hz, zpow_add, Units.val_mul, mul_smul]⟩

end Skein
