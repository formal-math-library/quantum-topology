/-
Families of rectangles whose ends move only up and down.
-/
import Canon.Lemmas.Skein.DiagramClass.HeightChange
import Canon.Lemmas.Skein.Relative.FamilyTrans
import Canon.Skein.MarkedLink

/-!
# Untwisted bands in a family

In a thickened surface, a rectangle that can be deformed into an untwisted one while each of its
ends moves only up and down is untwisted: changes of the heights over the surface keep the ends
where they are.

## Main results

* `MixedLemmas.Skein.isUntwistedBand_of_fixed_ends`: deformations with fixed ends.
* `MixedLemmas.Skein.isUntwistedBand_of_vertical_ends`: ends that move up and down.
-/

open Set Function _root_.Skein
open scoped Manifold ContDiff Topology

namespace MixedLemmas.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A rectangle that is deformed into an untwisted one, the ends being fixed, is untwisted. -/
theorem isUntwistedBand_of_fixed_ends {G : ℝ → ℝ × ℝ → F × ℝ}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2)
      (univ ×ˢ bandRect))
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem (I.prod 𝓘(ℝ, ℝ))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) fun _ : Fin 1 => G u)
    (he : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G u p = G 0 p)
    (h1 : IsUntwistedBand I (G 1)) : IsUntwistedBand I (G 0) := by
  obtain ⟨K, ⟨-, hK⟩, hKb, hKe, hK0, hKf⟩ := h1
  have hlate : ∀ j, ∀ u : ℝ, 3 / 8 < u → ∀ p ∈ bandRect,
      KRel.timeConcat (fun u _ => G u) K u j p = K (Fibred.step (2 * u - 1)) j p := by
    intro j u hu p hp
    by_cases hu' : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu', Fibred.step_eq_one (by linarith),
        Fibred.step_eq_zero (by linarith), Subsingleton.elim j 0, hK0 p hp]
    · rw [KRel.timeConcat_of_not_le hu']
  refine ⟨KRel.timeConcat (fun u _ => G u) K, ⟨fun i => i.elim0, fun j q hq => ?_⟩,
    fun u _ => KRel.timeConcat_mem (P := fun a => IsBandSystem _ Fin.elim0 a) hb hKb u,
    fun u _ => KRel.timeConcat_mem
      (P := fun a : Fin 1 → ℝ × ℝ → F × ℝ =>
        ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → a 0 p = G 0 p) he
      (fun u hu p hp hp' => (hKe u hu p hp hp').trans (he 1 ⟨zero_le_one, le_rfl⟩ p hp hp')) u,
    fun p _ => by rw [KRel.timeConcat_zero], by rwa [KRel.timeConcat_one]⟩
  have hmap : ∀ c : ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => ((Fibred.step (2 * q.1 - c), q.2) : ℝ × ℝ × ℝ) := fun c =>
    ((Fibred.contDiff_step.comp (by fun_prop)).prodMk contDiff_snd).contMDiff
  rcases lt_or_ge q.1 (1 / 2) with hq' | hq'
  · refine ((hG.comp (hmap 0).contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩) q
      hq).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hq')] with p hp
      rw [KRel.timeConcat_of_le (le_of_lt hp), comp_apply, sub_zero]
    · rw [KRel.timeConcat_of_le hq'.le, comp_apply, sub_zero]
  · refine (((hK j).comp (hmap 1).contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩) q
      hq).congr_of_eventuallyEq ?_ (hlate j q.1 (by linarith) q.2 hq.2)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (show 3 / 8 < q.1 by linarith))]
      with p hp hp'
    exact hlate j p.1 hp' p.2 hp.2

/-- A change of heights over the surface with positive derivative keeps untwisted rectangles
untwisted. -/
theorem isUntwistedBand_comp_heightChange {g : ℝ × ℝ → F × ℝ} (hg : IsUntwistedBand I g)
    {f : F × ℝ → ℝ} (hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ z t, 0 < deriv (fun s => f (z, s)) t) :
    IsUntwistedBand I fun p => ((g p).1, f (g p)) := by
  obtain ⟨G, ⟨-, hG⟩, hb, he, h0, h1⟩ := hg
  refine ⟨fun u j p => ((G u j p).1, f (G u j p)), ⟨fun i => i.elim0, fun j =>
    (contMDiff_fst.prodMk hf).comp_contMDiffOn (hG j)⟩, fun u hu => ?_,
    fun u hu p hp hp' => congrArg (fun q : F × ℝ => (q.1, f q)) (he u hu p hp hp'),
    fun p hp => congrArg (fun q : F × ℝ => (q.1, f q)) (h0 p hp), h1⟩
  convert (hb u hu).comp_heightChange hf hpos using 1

/-- Two ends at the heights `l₀` and `l₁` over the compact sets `A₀` and `A₁`, at different heights
if these sets meet, are kept at their first heights by changes of heights over the surface. -/
theorem exists_heightChange [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] {A₀ A₁ : Set F}
    (h₀ : IsCompact A₀) (h₁ : IsCompact A₁) {l₀ l₁ : ℝ → ℝ} (hl₀ : ContDiff ℝ ∞ l₀)
    (hl₁ : ContDiff ℝ ∞ l₁) (h : (A₀ ∩ A₁).Nonempty → ∀ u, l₀ u ≠ l₁ u) :
    ∃ f : ℝ → F × ℝ → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × F × ℝ => f q.1 q.2) ∧
      (∀ u z t, 0 < deriv (fun s => f u (z, s)) t) ∧ (∀ u, ∀ x ∈ A₀, f u (x, l₀ u) = l₀ 0) ∧
      (∀ u, ∀ x ∈ A₁, f u (x, l₁ u) = l₁ 0) ∧ ∀ q, f 0 q = q.2 := by
  have hm₀ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × F × ℝ => l₀ q.1 :=
    hl₀.contMDiff.comp contMDiff_fst
  have hm₁ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × F × ℝ => l₁ q.1 :=
    hl₁.contMDiff.comp contMDiff_fst
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × F × ℝ => q.2.2 :=
    contMDiff_snd.comp contMDiff_snd
  by_cases hA : (A₀ ∩ A₁).Nonempty
  · -- the heights of the ends stay in the same order
    have hne : ∀ u, l₁ u - l₀ u ≠ 0 := fun u => sub_ne_zero.2 (h hA u).symm
    have hpos : ∀ u, 0 < (l₁ 0 - l₀ 0) / (l₁ u - l₀ u) := fun u => by
      by_contra hu
      obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge
        (continuous_const.mul (hl₁.continuous.sub hl₀.continuous))
        (f := fun v => (l₁ 0 - l₀ 0) * (l₁ v - l₀ v)) (c := 0)
        ⟨u, not_lt.1 fun h' => hu (div_pos_iff.2 (mul_pos_iff.1 h'))⟩ ⟨0, mul_self_nonneg _⟩
      exact (mul_ne_zero (hne 0) (hne v)) hv
    refine ⟨fun u q => l₀ 0 + (q.2 - l₀ u) * ((l₁ 0 - l₀ 0) / (l₁ u - l₀ u)),
      contMDiff_const.add ((hm.sub hm₀).mul ((contDiff_const.div (hl₁.sub hl₀) hne).contMDiff.comp
        contMDiff_fst)), fun u z t => ?_, fun u x _ => by simp, fun u x _ => ?_, fun q => ?_⟩
    · simpa using hpos u
    · field_simp [hne u]
      ring
    · field_simp [hne 0]
      ring
  · obtain ⟨χ, hχ, -, -, hχ₁, hχ₀⟩ := KRel.exists_contMDiff_cutoff_of_isCompact (I := I) h₁
      h₀.isClosed.isOpen_compl fun x hx hx' => hA ⟨x, hx', hx⟩
    have hχ' : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × F × ℝ => χ q.2.1 := hχ.comp (contMDiff_fst.comp contMDiff_snd)
    refine ⟨fun u q => q.2 + ((1 - χ q.1) * (l₀ 0 - l₀ u) + χ q.1 * (l₁ 0 - l₁ u)),
      hm.add (((contMDiff_const.sub hχ').mul (contMDiff_const.sub hm₀)).add
        (hχ'.mul (contMDiff_const.sub hm₁))), fun u z t => by simp, fun u x hx => ?_,
      fun u x hx => ?_, fun q => by simp⟩
    · simp [hχ₀ x fun h => h hx]
    · simp [hχ₁ x hx]

/-- **Ends that move up and down.**  In a smooth family of embedded rectangles whose ends move only
up and down, all rectangles are untwisted if the first one is. -/
theorem isUntwistedBand_of_vertical_ends [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F]
    {G : ℝ → ℝ × ℝ → F × ℝ} {l₀ l₁ : ℝ → ℝ}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2)
      (univ ×ˢ bandRect))
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem (I.prod 𝓘(ℝ, ℝ))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) fun _ : Fin 1 => G u)
    (hl₀ : ContDiff ℝ ∞ l₀) (hl₁ : ContDiff ℝ ∞ l₁)
    (h₀ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, G u (0, s) = ((G 0 (0, s)).1, l₀ u))
    (h₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, G u (1, s) = ((G 0 (1, s)).1, l₁ u))
    (hu : IsUntwistedBand I (G 0)) : ∀ u ∈ Icc (0 : ℝ) 1, IsUntwistedBand I (G u) := by
  intro u₁ hu₁
  -- the time runs back from `u₁` to `0`
  let v : ℝ → ℝ := fun w => u₁ * (1 - Fibred.step w)
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul (contDiff_const.sub Fibred.contDiff_step)
  have hvm : ∀ w, v w ∈ Icc (0 : ℝ) 1 := fun w => by
    have h := Fibred.step_mem_Icc w
    exact ⟨mul_nonneg hu₁.1 (by linarith [h.2]),
      mul_le_one₀ hu₁.2 (by linarith [h.2]) (by linarith [h.1])⟩
  have hv0 : v 0 = u₁ := by simp [v, Fibred.step_eq_zero (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  have hv1 : v 1 = 0 := by simp [v, Fibred.step_eq_one (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact ((fun s => (G 0 (t, s)).1) '' Icc (-1 : ℝ) 1) :=
    fun t ht => isCompact_Icc.image_of_continuousOn (continuous_fst.comp_continuousOn
      (hG.continuousOn.comp (f := fun s : ℝ => ((0, t, s) : ℝ × ℝ × ℝ)) (by fun_prop)
        fun s hs => ⟨mem_univ _, ht, hs⟩))
  obtain ⟨f, hf, hpos, hf₀, hf₁, hf0⟩ := exists_heightChange (I := I)
    (hc 0 ⟨le_rfl, zero_le_one⟩) (hc 1 ⟨zero_le_one, le_rfl⟩) (hl₀.comp hv) (hl₁.comp hv) (by
      rintro ⟨_, ⟨s, hs, rfl⟩, s', hs', he⟩ w hw
      have h := (hb _ (hvm w)).2.2.2.1 0 0 (0, s) ⟨⟨le_rfl, zero_le_one⟩, hs⟩ (1, s')
        ⟨⟨zero_le_one, le_rfl⟩, hs'⟩ ((h₀ _ (hvm w) s hs).trans
          ((congrArg₂ Prod.mk he.symm hw).trans (h₁ _ (hvm w) s' hs').symm))
      exact zero_ne_one (congrArg Prod.fst h.2))
  have hfw : ∀ w, ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (f w) := fun w =>
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => G (v q.1) q.2)
      (univ ×ˢ bandRect) :=
    hG.comp (f := fun q : ℝ × ℝ × ℝ => ((v q.1, q.2) : ℝ × ℝ × ℝ))
      ((hv.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩
  have key := isUntwistedBand_of_fixed_ends (I := I)
    (G := fun w p => ((G (v w) p).1, f w (G (v w) p)))
    ((contMDiff_fst.comp_contMDiffOn hΓ).prodMk (hf.comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk hΓ)))
    (fun w _ => by convert (hb _ (hvm w)).comp_heightChange (hfw w) (hpos w) using 1)
    (fun w _ p hp hp' => ?_) (by
      refine isUntwistedBand_comp_heightChange ?_ (hfw 1) (hpos 1)
      rwa [hv1])
  · simpa only [hf0, hv0] using key
  · obtain ⟨t, s⟩ := p
    rcases hp' with rfl | rfl
    · simp only [h₀ _ (hvm _) s hp.2]
      exact congrArg (Prod.mk _) ((hf₀ w _ ⟨s, hp.2, rfl⟩).trans (hf₀ 0 _ ⟨s, hp.2, rfl⟩).symm)
    · simp only [h₁ _ (hvm _) s hp.2]
      exact congrArg (Prod.mk _) ((hf₁ w _ ⟨s, hp.2, rfl⟩).trans (hf₁ 0 _ ⟨s, hp.2, rfl⟩).symm)

end MixedLemmas.Skein
