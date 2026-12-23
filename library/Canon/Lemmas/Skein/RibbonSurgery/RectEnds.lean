import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# A rectangle is not a rectangle with one end turned over

Let `f` and `g` be continuous injective maps of the rectangle `[0, 1] × [-1, 1]` into a Hausdorff
space with the same image, whose pairs of short sides `{0, 1} × [-1, 1]` have the same union. If
a function `H` increases along both short sides of `g`, then it does not increase along one short
side of `f` and decrease along the other one.

The map `h = g⁻¹ ∘ f` is a homeomorphism of the rectangle that preserves the union of the short
sides. It carries each short side of `f` onto a short side of `g`, the top corner of the side
along which `H` increases to a top corner and the top corner of the side along which `H` decreases
to a bottom corner. By invariance of domain it carries the open long side `t = 1` into the two
open long sides, and the second coordinate, which is `1` or `-1` there, would have to change sign
along it.

## Main results

* `Skein.RibbonSurgery.exists_continuousOn_comp_eq`: the transition map between two continuous
  maps of a compact set, the second one injective, into a Hausdorff space.
* `Skein.RibbonSurgery.not_strictAntiOn_of_image_eq`: the statement above.
-/

open Set Topology

namespace Skein

namespace RibbonSurgery

/-- **The transition map.** Let `f` and `g` be continuous on a compact set `R`, with values in a
Hausdorff space, `g` injective on `R`, and let the image of `R` under `f` lie in its image under
`g`. Then there is a map `h`, continuous on `R`, that maps `R` into itself with `g ∘ h = f` on
`R`. -/
theorem exists_continuousOn_comp_eq {X : Type*} [TopologicalSpace X] [T2Space X] {Y : Type*}
    [TopologicalSpace Y] {f g : Y → X} {R : Set Y} (hR : IsCompact R) (hf : ContinuousOn f R)
    (hg : ContinuousOn g R) (hgi : InjOn g R) (himg : f '' R ⊆ g '' R) :
    ∃ h : Y → Y, ContinuousOn h R ∧ MapsTo h R R ∧ ∀ p ∈ R, g (h p) = f p := by
  classical
  have hex : ∀ p : R, ∃ q : R, g q = f p := fun p => by
    obtain ⟨q, hq, hqp⟩ := himg ⟨p, p.2, rfl⟩
    exact ⟨⟨q, hq⟩, hqp⟩
  choose h' hh' using hex
  have : CompactSpace R := isCompact_iff_compactSpace.mp hR
  have hgc : Continuous fun q : R => g q := hg.domRestrict
  have hginj : Function.Injective fun q : R => g q := fun x y h => Subtype.ext (hgi x.2 y.2 h)
  have hemb := hgc.isClosedEmbedding hginj
  have hh'c : Continuous h' := by
    rw [hemb.isInducing.continuous_iff]
    have : (fun q : R => g q) ∘ h' = fun p : R => f p := funext hh'
    rw [this]
    exact hf.domRestrict
  refine ⟨fun p => if hp : p ∈ R then (h' ⟨p, hp⟩ : Y) else p, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : R.domRestrict (fun p => if hp : p ∈ R then (h' ⟨p, hp⟩ : Y) else p) =
        fun p : R => (h' p : Y) := by
      funext p
      simp [Set.domRestrict, p.2]
    rw [this]
    exact continuous_subtype_val.comp hh'c
  · intro p hp
    simp only [dif_pos hp]
    exact (h' ⟨p, hp⟩).2
  · intro p hp
    simp only [dif_pos hp]
    exact hh' ⟨p, hp⟩

/-- The statement `not_strictAntiOn_of_image_eq` for two different short sides `a`, `b` of
`f`: the function `H` does not increase along the side `a` and decrease along the side `b`. -/
private theorem false_of_strictMonoOn_of_strictAntiOn {X : Type*} [TopologicalSpace X]
    [T2Space X] {f g : ℝ × ℝ → X} (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hfi : InjOn f (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hgi : InjOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (himg : f '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = g '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hends : f '' (({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) = g '' (({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1))
    {H : X → ℝ}
    (hgH : ∀ a' ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun t => H (g (a', t))) (Icc (-1) 1))
    {a b : ℝ} (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ)) (hab : a ≠ b)
    (hfa : StrictMonoOn (fun t => H (f (a, t))) (Icc (-1) 1))
    (hfb : StrictAntiOn (fun t => H (f (b, t))) (Icc (-1) 1)) : False := by
  have hRc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hER : ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨?_, ht⟩
    rcases hx with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  -- the homeomorphism `h = g⁻¹ ∘ f` of the rectangle and its inverse `k`
  obtain ⟨h, hhc, hhR, hgh⟩ := exists_continuousOn_comp_eq hRc hf hg hgi himg.subset
  obtain ⟨k, hkc, hkR, hfk⟩ := exists_continuousOn_comp_eq hRc hg hf hfi himg.symm.subset
  have hkh : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, k (h p) = p := fun p hp =>
    hfi (hkR (hhR hp)) hp (by rw [hfk _ (hhR hp), hgh p hp])
  have hhk : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, h (k q) = q := fun q hq =>
    hgi (hhR (hkR hq)) hq (by rw [hgh _ (hkR hq), hfk q hq])
  -- `h` preserves the union of the short sides
  have hE_iff : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      h p ∈ ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ↔ p ∈ ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 := by
    intro p hp
    constructor
    · intro hhp
      have hmem : g (h p) ∈ f '' (({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
        rw [hends]
        exact ⟨h p, hhp, rfl⟩
      obtain ⟨p', hp', hfp'⟩ := hmem
      have hpp : p' = p := hfi (hER hp') hp (by rw [hfp', hgh p hp])
      rwa [← hpp]
    · intro hpE
      have hmem : f p ∈ g '' (({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
        rw [← hends]
        exact ⟨p, hpE, rfl⟩
      obtain ⟨q, hq, hgq⟩ := hmem
      have hqp : q = h p := hgi (hER hq) (hhR hp) (by rw [hgq, hgh p hp])
      rwa [← hqp]
  -- invariance of domain: `h` maps boundary points of the rectangle to boundary points
  have hint : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      h p ∈ interior (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) →
        p ∈ interior (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro p hp hhp
    have hko : IsOpen (k '' interior (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_interior
        (hkc.mono interior_subset) (fun x hx y hy hxy => by
          rw [← hhk x (interior_subset hx), ← hhk y (interior_subset hy), hxy])
    have hsub : k '' interior (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆
        Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      rintro _ ⟨q, hq, rfl⟩
      exact hkR (interior_subset hq)
    exact interior_maximal hsub hko ⟨h p, hhp, hkh p hp⟩
  have hintR : interior (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  -- `h` maps each short side into one short side
  have hside : ∀ x ∈ ({0, 1} : Set ℝ), ∃ x' ∈ ({0, 1} : Set ℝ),
      ∀ t ∈ Icc (-1 : ℝ) 1, (h (x, t)).1 = x' := by
    intro x hx
    have hxE : ∀ t ∈ Icc (-1 : ℝ) 1, ((x, t) : ℝ × ℝ) ∈ ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 :=
      fun t ht => ⟨hx, ht⟩
    have hval : ∀ t ∈ Icc (-1 : ℝ) 1, (h (x, t)).1 ∈ ({0, 1} : Set ℝ) := fun t ht =>
      ((hE_iff _ (hER (hxE t ht))).2 (hxE t ht)).1
    have hcont : ContinuousOn (fun t : ℝ => (h (x, t)).1) (Icc (-1 : ℝ) 1) := by
      refine continuous_fst.comp_continuousOn (hhc.comp (by fun_prop) ?_)
      intro t ht
      exact hER (hxE t ht)
    refine ⟨(h (x, -1)).1, hval (-1) (by norm_num), fun t ht => ?_⟩
    by_contra hne
    have hsub : uIcc (-1 : ℝ) t ⊆ Icc (-1 : ℝ) 1 := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have h12 : (1 / 2 : ℝ) ∈ uIcc ((h (x, -1)).1) ((h (x, t)).1) := by
      rcases hval (-1) (by norm_num) with h0 | h0 <;> rcases hval t ht with h1 | h1
      · exact absurd (h1.trans h0.symm) hne
      · rw [h0, h1, uIcc_of_le zero_le_one]
        constructor <;> norm_num
      · rw [h0, h1, uIcc_of_ge zero_le_one]
        constructor <;> norm_num
      · exact absurd (h1.trans h0.symm) hne
    obtain ⟨s, hs, hs12⟩ := intermediate_value_uIcc (hcont.mono hsub) h12
    replace hs12 : (h (x, s)).1 = 1 / 2 := hs12
    rcases hval s (hsub hs) with h0 | h0
    · rw [h0] at hs12
      norm_num at hs12
    · rw [h0] at hs12
      norm_num at hs12
  obtain ⟨a', ha', hsa⟩ := hside a ha
  obtain ⟨b', hb', hsb⟩ := hside b hb
  have hxab : ∀ x ∈ ({0, 1} : Set ℝ), x = a ∨ x = b := by
    intro x hx
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hx
    · exact Or.symm hx
    · exact absurd rfl hab
  -- every point of a short side of `g` comes from a short side of `f`
  have hpre : ∀ q ∈ ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1,
      ∃ x ∈ ({0, 1} : Set ℝ), ∃ t ∈ Icc (-1 : ℝ) 1, h (x, t) = q ∧ f (x, t) = g q := by
    intro q hq
    have hmem : g q ∈ f '' (({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
      rw [hends]
      exact ⟨q, hq, rfl⟩
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hfp⟩ := hmem
    exact ⟨x, hx, t, ht, hgi (hhR (hER ⟨hx, ht⟩)) (hER hq) (by rw [hgh _ (hER ⟨hx, ht⟩), hfp]),
      hfp⟩
  -- the two short sides of `f` go to different short sides of `g`
  have hab' : a' ≠ b' := by
    intro heq
    have hc : (1 - a') ∈ ({0, 1} : Set ℝ) := by
      rcases ha' with rfl | rfl <;> simp
    obtain ⟨x, hx, t, ht, hhp, -⟩ := hpre (1 - a', 0) ⟨hc, by norm_num⟩
    have h1 : (h (x, t)).1 = a' := by
      rcases hxab x hx with rfl | rfl
      · exact hsa t ht
      · rw [heq]
        exact hsb t ht
    rw [hhp] at h1
    rcases ha' with rfl | rfl <;> norm_num at h1
  -- the top corner of the side `a` goes to a top corner
  have hcorner_a : h (a, 1) = (a', 1) := by
    obtain ⟨x, hx, t, ht, hhp, hfp⟩ := hpre (a', 1) ⟨ha', by norm_num⟩
    obtain rfl : x = a := by
      rcases hxab x hx with rfl | rfl
      · rfl
      · exfalso
        have h1 := hsb t ht
        rw [hhp] at h1
        exact hab' h1
    have ht1 : t = 1 := by
      by_contra hne
      have hlt : t < 1 := lt_of_le_of_ne ht.2 hne
      have h1 : H (f (x, t)) < H (f (x, 1)) := hfa ht (by norm_num) hlt
      have hp1 : ((x, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := hER ⟨ha, by norm_num⟩
      have h2 : f (x, 1) = g (a', (h (x, 1)).2) := by
        rw [← hgh _ hp1]
        congr 1
        exact Prod.ext (hsa 1 (by norm_num)) rfl
      have hτ : (h (x, 1)).2 ∈ Icc (-1 : ℝ) 1 := (hhR hp1).2
      have h3 : H (g (a', (h (x, 1)).2)) ≤ H (g (a', 1)) :=
        (hgH a' ha').monotoneOn hτ (by norm_num) hτ.2
      rw [← hfp, ← h2] at h3
      exact absurd h1 (not_lt.mpr h3)
    rw [ht1] at hhp
    exact hhp
  -- the top corner of the side `b` goes to a bottom corner
  have hcorner_b : h (b, 1) = (b', -1) := by
    obtain ⟨x, hx, t, ht, hhp, hfp⟩ := hpre (b', -1) ⟨hb', by norm_num⟩
    obtain rfl : x = b := by
      rcases hxab x hx with rfl | rfl
      · exfalso
        have h1 := hsa t ht
        rw [hhp] at h1
        exact hab' h1.symm
      · rfl
    have ht1 : t = 1 := by
      by_contra hne
      have hlt : t < 1 := lt_of_le_of_ne ht.2 hne
      have h1 : H (f (x, 1)) < H (f (x, t)) := hfb ht (by norm_num) hlt
      have hp1 : ((x, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := hER ⟨hb, by norm_num⟩
      have h2 : f (x, 1) = g (b', (h (x, 1)).2) := by
        rw [← hgh _ hp1]
        congr 1
        exact Prod.ext (hsb 1 (by norm_num)) rfl
      have hτ : (h (x, 1)).2 ∈ Icc (-1 : ℝ) 1 := (hhR hp1).2
      have h3 : H (g (b', -1)) ≤ H (g (b', (h (x, 1)).2)) :=
        (hgH b' hb').monotoneOn (by norm_num) hτ hτ.1
      rw [← hfp, ← h2] at h3
      exact absurd h1 (not_lt.mpr h3)
    rw [ht1] at hhp
    exact hhp
  -- along the long side `t = 1` the second coordinate of `h` is `1` or `-1`
  have hγc : ContinuousOn (fun s : ℝ => (h (s, 1)).2) (Icc (0 : ℝ) 1) := by
    refine continuous_snd.comp_continuousOn (hhc.comp (by fun_prop) ?_)
    intro s hs
    exact ⟨hs, by norm_num⟩
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, (h (s, 1)).2 = 1 ∨ (h (s, 1)).2 = -1 := by
    intro s hs
    have hp : ((s, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hs, by norm_num⟩
    by_cases hsE : s ∈ ({0, 1} : Set ℝ)
    · rcases hxab s hsE with rfl | rfl
      · left
        rw [hcorner_a]
      · right
        rw [hcorner_b]
    · have hnE : h (s, 1) ∉ ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 := fun hh =>
        hsE ((hE_iff _ hp).1 hh).1
      have hnint : h (s, 1) ∉ interior (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun hh => by
        have h1 := hint _ hp hh
        rw [hintR] at h1
        exact absurd h1.2.2 (lt_irrefl _)
      have hR' := hhR hp
      have h1 : (h (s, 1)).1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hR'.1.1 fun h0 => hnE ⟨Or.inl h0.symm, hR'.2⟩,
          lt_of_le_of_ne hR'.1.2 fun h0 => hnE ⟨Or.inr h0, hR'.2⟩⟩
      by_contra hcon
      apply hnint
      rw [hintR]
      exact ⟨h1, lt_of_le_of_ne hR'.2.1 fun e => hcon (Or.inr e.symm),
        lt_of_le_of_ne hR'.2.2 fun e => hcon (Or.inl e)⟩
  -- but it is `1` at one end and `-1` at the other end
  have h0 : (0 : ℝ) ∈ uIcc ((h (a, 1)).2) ((h (b, 1)).2) := by
    rw [hcorner_a, hcorner_b, uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 1)]
    constructor <;> norm_num
  have hsub : uIcc a b ⊆ Icc (0 : ℝ) 1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rw [uIcc_of_le zero_le_one]
    · rw [uIcc_of_ge zero_le_one]
    · exact absurd rfl hab
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (hγc.mono hsub) h0
  replace hs0 : (h (s, 1)).2 = 0 := hs0
  rcases hγ s (hsub hs) with h1 | h1
  · rw [h1] at hs0
    norm_num at hs0
  · rw [h1] at hs0
    norm_num at hs0

/-- **A rectangle is not a rectangle with one end turned over.**  Let `f`, `g` be continuous
injective maps of the rectangle `[0, 1] × [-1, 1]` into a Hausdorff space with the same image,
whose pairs of short sides have the same union.  If a function `H` increases along both short
sides of `g`, it does not increase along one short side of `f` and decrease along the other
one.  (Invariance of domain: `g⁻¹ ∘ f` maps long sides to long sides; follow one long side from
corner to corner.) -/
theorem not_strictAntiOn_of_image_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : ℝ × ℝ → X} (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hfi : InjOn f (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hgi : InjOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (himg : f '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = g '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hends : f '' (({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) = g '' (({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1))
    {H : X → ℝ} (hg0 : StrictMonoOn (fun t => H (g (0, t))) (Icc (-1) 1))
    (hg1 : StrictMonoOn (fun t => H (g (1, t))) (Icc (-1) 1)) {η : Bool}
    (hf0 : StrictMonoOn (fun t => H (f (if η then 1 else 0, t))) (Icc (-1) 1)) :
    ¬ StrictAntiOn (fun t => H (f (if η then 0 else 1, t))) (Icc (-1) 1) := by
  intro hf1
  have hgH : ∀ a' ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun t => H (g (a', t))) (Icc (-1) 1) := by
    rintro a' (rfl | rfl)
    · exact hg0
    · exact hg1
  cases η
  · exact false_of_strictMonoOn_of_strictAntiOn hf hg hfi hgi himg hends hgH (a := 0) (b := 1)
      (by simp) (by simp) (by norm_num) (by simpa using hf0) (by simpa using hf1)
  · exact false_of_strictMonoOn_of_strictAntiOn hf hg hfi hgi himg hends hgH (a := 1) (b := 0)
      (by simp) (by simp) (by norm_num) (by simpa using hf0) (by simpa using hf1)

end RibbonSurgery

end Skein
