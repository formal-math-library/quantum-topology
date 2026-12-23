import Canon.Other.Proofs.Knot.Virtual.SurfaceLink
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicExtension
import Canon.Other.Proofs.Lemmas.Knot.Virtual.RegularProjection
import Canon.Other.Proofs.Lemmas.Skein.Layers.SmoothedStrip

/-!
# Moving a piece of a link that lies on top

A piece of a component that passes over everything it meets, its own crossings in the order of
the parameter or against it, can be raised above the rest of the link with a height that is
monotone along it. Then any homotopy of its projection that fixes the ends and avoids the short
ramps at either side of it is an isotopy of the link.

## Main result

* `Canon.SurfaceLink.IsGeneric.exists_isIsotopic_of_topPiece`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A periodic height between `3/4` and `1` that is monotone on an interval shorter than a turn. -/
theorem exists_periodic_monotone_height {s f : ℝ} (hsf : s ≤ f) (hf : f < s + 1) (up : Bool) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Periodic g 1 ∧ (∀ t, g t ∈ Ioo (3 / 4 : ℝ) 1) ∧
      (∀ x ∈ Icc s f, ∀ y ∈ Icc s f, x < y → if up then g x < g y else g y < g x) ∧
      ∀ t ∈ Icc s f, deriv g t ≠ 0 := by
  obtain ⟨v, hv, hper, -, heq⟩ := exists_periodic_eventuallyEq hsf hf isClosed_empty
    (fun _ h => h.elim) (disjoint_empty _)
    (g := fun t => if up then t else -t) (by cases up <;> simp only [Bool.false_eq_true, ↓reduceIte]
      <;> fun_prop)
  set g : ℝ → ℝ := fun t => 7 / 8 + 1 / 16 * Real.arctan (v t)
  have hval : ∀ t ∈ Icc s f, v t = if up then t else -t := fun t ht => (heq t ht).eq_of_nhds
  refine ⟨g, contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp hv)),
    fun t => by simp [g, hper t], fun t => ?_, fun x hx y hy hxy => ?_, fun t ht => ?_⟩
  · have h1 := Real.arctan_lt_pi_div_two (v t)
    have h2 := Real.neg_pi_div_two_lt_arctan (v t)
    have := Real.pi_le_four
    constructor <;> simp only [g] <;> linarith
  · simp only [g, hval x hx, hval y hy]
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte, Real.arctan_neg] <;>
      linarith [Real.arctan_lt_arctan_iff.2 hxy]
  · have hd : HasDerivAt (fun t : ℝ => if up then t else -t) (if up then 1 else -1) t := by
      cases up
      · simpa using hasDerivAt_neg t
      · simpa using hasDerivAt_id' t
    have hv' : HasDerivAt v (if up then 1 else -1) t := hd.congr_of_eventuallyEq (heq t ht)
    rw [((hv'.arctan.const_mul (1 / 16)).const_add (7 / 8)).deriv]
    have : 0 < 1 + v t ^ 2 := by positivity
    cases up <;> simp [this.ne']

/-- A periodic cut-off that is one on an interval and zero away from a slightly larger one. -/
theorem exists_periodic_plateau {A a b B : ℝ} (hA : A < a) (hab : a ≤ b) (hB : b < B)
    (hlen : B - A < 1) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Periodic ρ 1 ∧ (∀ t, ρ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc a b, ρ =ᶠ[𝓝 t] fun _ => 1) ∧
      ∀ t : ℝ, (∀ k : ℤ, t + k ∉ Ioo A B) → ρ t = 0 := by
  set K : Set ℝ := {t | ∃ k : ℤ, t + k ∈ Icc B (A + 1)}
  have hK : Disjoint (Icc a b) K := disjoint_left.2 fun t ht ⟨k, hk⟩ => by
    have h1 : (0 : ℝ) < k := by linarith [hk.1, ht.2]
    have h2 : (k : ℝ) < 1 := by linarith [hk.2, ht.1]
    norm_cast at h1 h2
    omega
  obtain ⟨v, hv, hper, hv0, heq⟩ := exists_periodic_eventuallyEq hab (by linarith)
    (isClosed_setOf_exists_int_mem_Icc B (A + 1))
    (fun t ⟨k, hk⟩ m => ⟨k - m, by push_cast; convert hk using 1; ring⟩) hK
    (g := fun _ => (1 : ℝ)) contDiff_const
  refine ⟨fun t => Real.smoothTransition (v t), Real.smoothTransition.contDiff.comp hv,
    fun t => by simp [hper t],
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t ht => ?_,
    fun t h => ?_⟩
  · filter_upwards [heq t ht] with u hu
    simp [hu]
  · have hmem : t ∈ K := by
      refine ⟨-⌊t - B⌋, ?_⟩
      have h1 := Int.floor_le (t - B)
      have h2 := Int.lt_floor_add_one (t - B)
      push_cast
      refine ⟨by linarith, not_lt.1 fun hlt => h (-⌊t - B⌋ - 1) ⟨?_, ?_⟩⟩ <;>
        · push_cast
          linarith
    simp [hv0 hmem]

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

/-- A piece `[a, b]` of the component `i` that passes over everything it meets moves by any
homotopy rel ends that avoids the ramps `[A, a']` and `[b', B]`. Afterwards it is still on top of
everything outside `[A, B]` and monotone in height, and the other orders are unchanged. -/
theorem IsGeneric.exists_isIsotopic_of_topPiece (hL : L.IsGeneric) (i : Fin L.numComponents)
    {A a' a b b' B : ℝ} (hA : A < a') (ha : a' < a) (hab : a ≤ b) (hb : b < b') (hB : b' < B)
    (hlen : B - A < 1) (up : Bool)
    (hclear : ∀ t ∈ Icc A B, L.IsDoublePoint (i, t) → t ∈ Icc a b)
    (habove : ∀ t ∈ Icc a b, ∀ q : Fin L.numComponents × ℝ,
      L.shadow i t = L.shadow q.1 q.2 → (q.1 = i → ∀ k : ℤ, q.2 + k ∉ Icc A B) →
      L.height q.1 q.2 < L.height i t)
    (hself : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → L.shadow i x = L.shadow i y →
      if up then L.height i x < L.height i y else L.height i y < L.height i x)
    {P' : ℝ → S.carrier} (hP' : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ P') (hper : Periodic P' 1)
    (heq : ∀ t ∈ Icc b (a + 1), P' t = L.shadow i t)
    (K : ℝ × ℝ → S.carrier) (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc a b))
    (hKW : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, ∀ u ∈ Icc A a' ∪ Icc b' B, L.shadow i u ≠ K p)
    (hK0 : ∀ t ∈ Icc a b, K (0, t) = L.shadow i t) (hK1 : ∀ t ∈ Icc a b, K (1, t) = P' t)
    (hKa : ∀ s ∈ Icc (0 : ℝ) 1, K (s, a) = L.shadow i a)
    (hKb : ∀ s ∈ Icc (0 : ℝ) 1, K (s, b) = L.shadow i b) :
    ∃ (γ : Fin L.numComponents → ℝ → ThickenedSurface S) (hγ : IsSurfaceLinkFamily γ),
      L.IsIsotopic ⟨L.numComponents, γ, hγ⟩ ∧
      (∀ j t, (γ j t).1 = Function.update L.shadow i P' j t) ∧
      (∀ j k (x y : ℝ), (j = i → ∀ m : ℤ, x + m ∉ Icc A B) → (k = i → ∀ m : ℤ, y + m ∉ Icc A B) →
        (((γ j x).2 : ℝ) < (γ k y).2 ↔ L.height j x < L.height k y)) ∧
      (∀ x ∈ Icc a' b', ∀ k (y : ℝ), (k = i → ∀ m : ℤ, y + m ∉ Icc A B) →
        ((γ k y).2 : ℝ) < (γ i x).2) ∧
      ∀ x ∈ Icc a' b', ∀ y ∈ Icc a' b', x < y →
        if up then ((γ i x).2 : ℝ) < (γ i y).2 else ((γ i y).2 : ℝ) < (γ i x).2 := by
  obtain ⟨top, htop, htopper, htopI, htopmono, htopd⟩ :=
    exists_periodic_monotone_height (show a' ≤ b' by linarith) (by linarith) up
  obtain ⟨ρ, hρ, hρper, hρI, hρ1, hρ0⟩ :=
    exists_periodic_plateau hA (show a' ≤ b' by linarith) hB hlen
  have hρeq : ∀ t ∈ Icc a' b', ρ t = 1 := fun t ht => (hρ1 t ht).eq_of_nhds
  -- the height of the piece raised
  set Hi : ℝ → ℝ := fun t => (1 - ρ t) * (L.height i t / 4) + ρ t * top t with hHi
  have hhmem : ∀ j t, L.height j t ∈ Ioo (0 : ℝ) 1 := fun j t => (L.curve j t).2.2
  have hhs : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (L.height j) := fun j =>
    contMDiff_subtype_val.comp (contMDiff_snd.comp (L.isFamily.smooth j))
  have hHimem : ∀ t, Hi t ∈ Ioo (0 : ℝ) 1 := fun t => by
    obtain ⟨r0, r1⟩ := hρI t
    obtain ⟨t0, t1⟩ := htopI t
    obtain ⟨h0, h1⟩ := hhmem i t
    simp only [hHi, mem_Ioo]
    constructor <;> nlinarith
  have hHis : ContDiff ℝ ∞ Hi := ((contDiff_const.sub hρ).mul
    (((hhs i).contDiff).div_const 4)).add (hρ.mul htop)
  have hHiper : Periodic Hi 1 := fun t => by
    simp [hHi, hρper t, htopper t, SurfaceLink.height, L.isFamily.periodic i t]
  set H : Fin L.numComponents → ℝ → ℝ :=
    fun j t => if j = i then Hi t else L.height j t / 4 with hH
  have hHmem : ∀ j t, H j t ∈ Ioo (0 : ℝ) 1 := fun j t => by
    simp only [hH]
    split_ifs
    · exact hHimem t
    · constructor <;> linarith [(hhmem j t).1, (hhmem j t).2]
  have hHs : ∀ j, ContDiff ℝ ∞ (H j) := fun j => by
    simp only [hH]
    split_ifs
    exacts [hHis, (hhs j).contDiff.div_const 4]
  have hHper : ∀ j, Periodic (H j) 1 := fun j t => by
    simp only [hH]
    split_ifs
    exacts [hHiper t, by simp [SurfaceLink.height, L.isFamily.periodic j t]]
  have hHk : ∀ j t (m : ℤ), H j (t + m) = H j t := fun j t m => by
    simpa using (hHper j).int_mul m t
  -- where the new height is low and where it is high
  have hlow : ∀ {j} {x : ℝ}, (j = i → ∀ m : ℤ, x + m ∉ Icc A B) → H j x = L.height j x / 4 :=
    fun {j x} h => by
    simp only [hH]
    split_ifs with hj
    · subst hj
      simp [hHi, hρ0 x fun m hm => h rfl m (Ioo_subset_Icc_self hm)]
    · rfl
  have hhigh : ∀ x ∈ Icc a' b', H i x = top x := fun x hx => by
    simp [hH, hHi, hρeq x hx]
  have hmono : ∀ x ∈ Icc a' b', ∀ y ∈ Icc a' b', x < y →
      if up then H i x < H i y else H i y < H i x := fun x hx y hy h => by
    rw [hhigh x hx, hhigh y hy]; exact htopmono x hx y hy h
  have hover : ∀ x ∈ Icc a' b', ∀ {j} {y : ℝ}, (j = i → ∀ m : ℤ, y + m ∉ Icc A B) → H j y < H i x :=
    fun x hx j y h => by
    rw [hlow h, hhigh x hx]
    linarith [(htopI x).1, (hhmem j y).2]
  -- the smooth homotopy of the projection of the piece
  have hP : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (L.shadow i) := contMDiff_fst.comp (L.isFamily.smooth i)
  have hPper : Periodic (L.shadow i) 1 := fun t => by simpa using L.shadow_add_int i t 1
  set W : Set S.carrier := (L.shadow i '' (Icc A a' ∪ Icc b' B))ᶜ
  have hW : IsOpen W :=
    ((isCompact_Icc.union isCompact_Icc).image hP.continuous).isClosed.isOpen_compl
  set a₂ := (a' + a) / 2 with ha₂
  set b₂ := (b + b') / 2 with hb₂
  have hmargin : ∀ t ∈ Icc a₂ b₂, L.shadow i t ∈ W := by
    rintro t ht ⟨u, hu, hue⟩
    have htI : t ∈ Icc A B := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hout : ¬u ∈ Icc a b := fun h => by
      rcases hu with hu | hu <;> linarith [h.1, h.2, hu.1, hu.2]
    have huI : u ∈ Icc A B := by
      rcases hu with hu | hu <;> constructor <;> linarith [hu.1, hu.2]
    refine hout (hclear u huI ⟨(i, Int.fract t), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩)
    · rintro ⟨-, k, hk⟩
      have h1 : |u - t| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [huI.1, huI.2, htI.1, htI.2]
      have hk' : u - t = ((k - ⌊t⌋ : ℤ) : ℝ) := by
        rw [show u = Int.fract t + k from hk, Int.fract]; push_cast; ring
      rw [hk', ← Int.cast_abs] at h1
      norm_cast at h1
      rw [Int.abs_lt_one_iff.1 h1, Int.cast_zero] at hk'
      rcases hu with hu | hu <;> linarith [hu.1, hu.2, ht.1, ht.2]
    · simpa [hue] using L.shadow_eq_of_sameParam (L.sameParam_fract (i, t))
  obtain ⟨g, hg, hgper, hg0, hg1, hgfix, hgW⟩ := Skein.exists_smooth_pieceHomotopy (I := 𝓡 2)
    hP hP' hPper hper (a' := a₂) (b' := b₂) (by linarith) hab (by linarith) (by linarith) heq hW
    (fun t ht _ => hmargin t ht) K hK (fun p hp => by
      rintro ⟨u, hu, hue⟩
      exact hKW p hp u hu hue) hK0 hK1 hKa hKb
  -- the family
  set σ₁ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s) with hσ₁
  set σ₂ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1) with hσ₂
  have hσ₁s : ContDiff ℝ ∞ σ₁ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσ₂s : ContDiff ℝ ∞ σ₂ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσI : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσ : ∀ s, σ₂ s = 0 ∨ σ₁ s = 1 := fun s => by
    rcases le_total s (1 / 2) with h | h
    · exact .inl (Real.smoothTransition.zero_of_nonpos (by linarith))
    · exact .inr (Real.smoothTransition.one_of_one_le (by linarith))
  set Z : Fin L.numComponents → ℝ × ℝ → ℝ :=
    fun j p => (1 - σ₁ p.1) * L.height j p.2 + σ₁ p.1 * H j p.2 with hZ
  have hZmem : ∀ j p, Z j p ∈ Ioo (0 : ℝ) 1 := fun j p =>
    (convex_Ioo (0 : ℝ) 1) (hhmem j p.2) (hHmem j p.2) (sub_nonneg.2 (hσI _).2) (hσI _).1
      (sub_add_cancel _ _)
  have hZs : ∀ j, ContDiff ℝ ∞ (Z j) := fun j =>
    ((contDiff_const.sub (hσ₁s.comp contDiff_fst)).mul ((hhs j).contDiff.comp contDiff_snd)).add
      ((hσ₁s.comp contDiff_fst).mul ((hHs j).comp contDiff_snd))
  set Φ : Fin L.numComponents → ℝ × ℝ → ThickenedSurface S := fun j p =>
    (if j = i then g (σ₂ p.1, p.2) else L.shadow j p.2, ⟨Z j p, hZmem j p⟩) with hΦ
  have hΦs : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickenedModel ∞ (Φ j) := fun j => by
    refine ContMDiff.prodMk ?_ ((ContMDiff.subtypeVal_comp_iff _ _).1 (hZs j).contMDiff)
    by_cases hj : j = i
    · simp only [if_pos hj]
      exact hg.comp ((hσ₂s.comp contDiff_fst).prodMk contDiff_snd).contMDiff
    · simp only [if_neg hj]
      exact (contMDiff_fst.comp (L.isFamily.smooth j)).comp contDiff_snd.contMDiff
  -- a parameter either keeps its projection or lies in the raised piece
  have hkeep : ∀ s j x, (Φ j (s, x)).1 = L.shadow j x ∨
      (j = i ∧ σ₁ s = 1 ∧ ∃ m : ℤ, x + m ∈ Icc a₂ b₂) := fun s j x => by
    by_cases hj : j = i
    · subst hj
      rcases hσ s with h | h
      · simp [hΦ, h, hg0]
      by_cases hm : ∃ m : ℤ, x + m ∈ Icc a₂ b₂
      · exact .inr ⟨rfl, h, hm⟩
      · push Not at hm
        have := hgfix (σ₂ s) x fun k => by simpa [sub_eq_add_neg] using hm (-k)
        exact .inl (by simpa [hΦ] using this)
    · simp [hΦ, hj]
  have hΦk : ∀ s j x (m : ℤ), Φ j (s, x + m) = Φ j (s, x) := fun s j x m => by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · by_cases hj : j = i
      · simpa [hΦ, hj] using (hgper (σ₂ s)).int_mul m x
      · simpa [hΦ, hj] using L.shadow_add_int j x m
    · simp [hΦ, hZ, hHk, L.height_add_int]
  -- the order of heights at shared points does not change
  have horder : ∀ j k x y, L.shadow j x = L.shadow k y → L.height j x < L.height k y →
      H j x < H k y := by
    have key : ∀ j k (x y : ℝ), (j = i → (∀ m : ℤ, x + m ∉ Icc A B) ∨ x ∈ Icc A B) →
        (k = i → (∀ m : ℤ, y + m ∉ Icc A B) ∨ y ∈ Icc A B) →
        L.shadow j x = L.shadow k y → L.height j x < L.height k y → H j x < H k y := by
      intro j k x y hx hy hs hlt
      have hdp : ∀ {j k : Fin L.numComponents} {x y : ℝ}, L.shadow j x = L.shadow k y →
          L.height j x ≠ L.height k y → L.IsDoublePoint (j, x) := fun {j k x y} hs hne =>
        ⟨(k, Int.fract y), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun hsame => hne (by
          obtain ⟨hk, m, hm⟩ := hsame
          obtain rfl : k = j := hk
          rw [show x = Int.fract y + m from hm, L.height_add_int, Int.fract, sub_eq_add_neg,
            ← Int.cast_neg, L.height_add_int]),
          (L.shadow_eq_of_sameParam (L.sameParam_fract (k, y))).trans hs.symm⟩
      by_cases hxo : j = i → ∀ m : ℤ, x + m ∉ Icc A B
      · by_cases hyo : k = i → ∀ m : ℤ, y + m ∉ Icc A B
        · rw [hlow hxo, hlow hyo]; linarith
        · push Not at hyo
          obtain ⟨rfl, hm⟩ := hyo
          have hyI := (hy rfl).resolve_left fun h => hm.elim fun m hm => h m hm
          have hyab := hclear y hyI (hdp hs.symm hlt.ne')
          exact hover y ⟨by linarith [hyab.1], by linarith [hyab.2]⟩ hxo
      · push Not at hxo
        obtain ⟨rfl, hm⟩ := hxo
        have hxI := (hx rfl).resolve_left fun h => hm.elim fun m hm => h m hm
        have hxab := hclear x hxI (hdp hs hlt.ne)
        by_cases hyo : k = j → ∀ m : ℤ, y + m ∉ Icc A B
        · exact absurd (habove x hxab (k, y) hs hyo) hlt.not_gt
        · push Not at hyo
          obtain ⟨rfl, hm'⟩ := hyo
          have hyI := (hy rfl).resolve_left fun h => hm'.elim fun m hm => h m hm
          have hyab := hclear y hyI (hdp hs.symm hlt.ne')
          have hsub : Icc a b ⊆ Icc a' b' := Icc_subset_Icc ha.le hb.le
          rcases lt_trichotomy x y with h | rfl | h
          · have h1 := hself x hxab y hyab h hs
            have h2 := hmono x (hsub hxab) y (hsub hyab) h
            cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> linarith
          · exact absurd hlt (lt_irrefl _)
          · have h1 := hself y hyab x hxab h hs.symm
            have h2 := hmono y (hsub hyab) x (hsub hxab) h
            cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> linarith
    intro j k x y hs hlt
    have hrep : ∀ j (x : ℝ), ∃ m : ℤ, j = i → (∀ n : ℤ, x + (m : ℝ) + n ∉ Icc A B) ∨
        x + (m : ℝ) ∈ Icc A B := fun j x => by
      by_cases h : ∃ m : ℤ, x + m ∈ Icc A B
      · exact h.imp fun m hm _ => .inr hm
      · push Not at h
        exact ⟨0, fun _ => .inl fun n => by simpa using h n⟩
    obtain ⟨m, hm⟩ := hrep j x
    obtain ⟨n, hn⟩ := hrep k y
    have := key j k (x + m) (y + n) hm hn (by rw [L.shadow_add_int, L.shadow_add_int]; exact hs)
      (by rw [L.height_add_int, L.height_add_int]; exact hlt)
    rwa [hHk, hHk] at this
  have hnz : ∀ j x, L.shadowVelocity j x ≠ 0 := hL.immersed
  have hfam : ∀ s, IsSurfaceLinkFamily fun j t => Φ j (s, t) := fun s => by
    refine ⟨fun j => (hΦs j).comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun j t => by simpa using hΦk s j t 1, fun j t => ?_, fun j k x y he => ?_⟩
    · have hfst : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun t => (Φ j (s, t)).1) t :=
        ((contMDiff_fst.comp ((hΦs j).comp (contDiff_const.prodMk contDiff_id).contMDiff)) t
          ).mdifferentiableAt (by simp)
      have hsnd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t => (Φ j (s, t)).2) t :=
        ((contMDiff_snd.comp ((hΦs j).comp (contDiff_const.prodMk contDiff_id).contMDiff)) t
          ).mdifferentiableAt (by simp)
      intro h0
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      rw [curveVelocity, mfderiv_prodMk hfst hsnd] at h1 h2
      by_cases hloc : ∀ᶠ u in 𝓝 t, (Φ j (s, u)).1 = L.shadow j u
      · refine hnz j t ?_
        rw [SurfaceLink.shadowVelocity, curveVelocity, ← Filter.EventuallyEq.mfderiv_eq hloc]
        exact h1
      · obtain ⟨rfl, hs1⟩ : j = i ∧ σ₁ s = 1 := by
          by_contra hc
          exact hloc (Eventually.of_forall fun u => (hkeep s j u).resolve_right fun h =>
            hc ⟨h.1, h.2.1⟩)
        obtain ⟨m, hm⟩ : ∃ m : ℤ, t + m ∈ Icc a₂ b₂ := by
          by_contra hc
          refine hloc ?_
          filter_upwards [(isClosed_setOf_exists_int_mem_Icc a₂ b₂).isOpen_compl.mem_nhds hc]
            with u hu
          exact (hkeep s j u).resolve_right fun h => hu h.2.2
        have htI : t + m ∈ Icc a' b' := ⟨by linarith [hm.1], by linarith [hm.2]⟩
        have hev : (fun u => ((Φ j (s, u)).2 : ℝ)) =ᶠ[𝓝 t] fun u => top (u + m) := by
          filter_upwards [(continuous_add_const (m : ℝ)).continuousAt.eventually
            (hρ1 _ htI)] with u hu
          rw [← hΦk s j u m]
          simp [hΦ, hZ, hs1, hH, hHi, hu]
        refine htopd _ htI ?_
        have h3 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun u => ((Φ j (s, u)).2 : ℝ)) t (1 : ℝ) = 0 := by
          rw [show (fun u => ((Φ j (s, u)).2 : ℝ)) = Subtype.val ∘ fun u => (Φ j (s, u)).2 from rfl,
            mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hsnd]
          exact (congrArg (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) _) h2).trans
            (ContinuousLinearMap.map_zero _)
        rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at h3
        exact (deriv_comp_add_const top (m : ℝ) t).symm.trans h3
    · -- a parameter that moves meets only itself
      have hmove : σ₁ s = 1 → ∀ x ∈ Icc a₂ b₂, ∀ k y, Φ i (s, x) = Φ k (s, y) →
          i = k ∧ ∃ m : ℤ, y = x + m := fun hs1 x hx k y he => by
        have hxI : x ∈ Icc a' b' := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have heZ : H i x = H k y := by
          simpa [hΦ, hZ, hs1] using congrArg (fun p => ((p.2 : openUnitInterval) : ℝ)) he
        by_cases hcore : k = i ∧ ∃ n : ℤ, y + n ∈ Icc a' b'
        · obtain ⟨rfl, n, hn⟩ := hcore
          refine ⟨rfl, -n, ?_⟩
          rw [← hHk k y n] at heZ
          rcases lt_trichotomy x (y + n) with h | h | h
          · have := hmono x hxI _ hn h
            cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at this <;> linarith
          · push_cast; linarith
          · have := hmono _ hn x hxI h
            cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at this <;> linarith
        push Not at hcore
        by_cases hout : k = i → ∀ m : ℤ, y + m ∉ Icc A B
        · exact absurd heZ (hover x hxI hout).ne'
        -- on a ramp the projection is out of reach of the moving piece
        exfalso
        push Not at hout
        obtain ⟨rfl, m, hm⟩ := hout
        have hy : (Φ k (s, y)).1 = L.shadow k y := (hkeep s k y).resolve_right fun h =>
          h.2.2.elim fun n hn => hcore rfl n ⟨by linarith [hn.1], by linarith [hn.2]⟩
        have hzone : y + m ∈ Icc A a' ∪ Icc b' B := by
          rcases not_and_or.1 (show ¬(a' ≤ y + m ∧ y + m ≤ b') from hcore rfl m) with h | h
          exacts [.inl ⟨hm.1, (not_le.1 h).le⟩, .inr ⟨(not_le.1 h).le, hm.2⟩]
        have hgx : (Φ k (s, x)).1 = g (σ₂ s, x) := by simp [hΦ]
        refine hgW (σ₂ s, x) ⟨hσI _, hx⟩ ⟨y + m, hzone, ?_⟩
        rw [L.shadow_add_int, ← hy, ← hgx, he]
      have hrepl : ∀ {j x} {m : ℤ}, Φ j (s, x + m) = Φ j (s, x) := fun {j x m} => hΦk s j x m
      rcases hkeep s j x with hx | ⟨rfl, hs1, m, hm⟩
      · rcases hkeep s k y with hy | ⟨rfl, hs1, m, hm⟩
        · have heS : L.shadow j x = L.shadow k y := hx.symm.trans ((congrArg Prod.fst he).trans hy)
          have heZ : Z j (s, x) = Z k (s, y) :=
            congrArg (fun p => ((p.2 : openUnitInterval) : ℝ)) he
          obtain ⟨h0, h1⟩ := hσI (2 * s)
          simp only [hZ] at heZ
          refine L.isFamily.eq_imp j k x y (Prod.ext heS (Subtype.ext ?_))
          rcases lt_trichotomy (L.height j x) (L.height k y) with h | h | h
          · exfalso
            have := horder j k x y heS h
            simp only [hσ₁] at heZ
            rcases h0.lt_or_eq with h0 | h0 <;> nlinarith
          · exact h
          · exfalso
            have := horder k j y x heS.symm h
            simp only [hσ₁] at heZ
            rcases h0.lt_or_eq with h0 | h0 <;> nlinarith
        · obtain ⟨hj, n, hn⟩ := hmove hs1 (y + m) hm j x (by rw [hrepl]; exact he.symm)
          exact ⟨hj.symm, -(m + n), by push_cast; linarith⟩
      · obtain ⟨hk, n, hn⟩ := hmove hs1 (x + m) hm k y (by rw [hrepl]; exact he)
        exact ⟨hk, m + n, by push_cast; linarith⟩
  have hone : σ₁ 1 = 1 ∧ σ₂ 1 = 1 ∧ σ₁ 0 = 0 ∧ σ₂ 0 = 0 :=
    ⟨Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num)⟩
  refine ⟨fun j t => Φ j (1, t), hfam 1, ⟨Equiv.refl _, fun _ => CircleReparam.id, Φ, hΦs, hfam,
    fun j t => ?_, fun j t => rfl⟩, fun j t => ?_, fun j k x y hx hy => ?_,
    fun x hx k y hy => ?_, fun x hx y hy h => ?_⟩
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · by_cases hj : j = i <;> simp [hΦ, hj, hone, hg0, SurfaceLink.shadow]
    · simp [hΦ, hZ, hone, SurfaceLink.height]
  · by_cases hj : j = i
    · subst hj; simp [hΦ, hone, hg1]
    · simp [hΦ, hj]
  · simp only [hΦ, hZ, hone, sub_self, zero_mul, zero_add, one_mul, hlow hx, hlow hy]
    constructor <;> intro <;> linarith
  · simpa [hΦ, hZ, hone] using hover x hx hy
  · have := hmono x hx y hy h
    cases up <;> simpa [hΦ, hZ, hone] using this

end SurfaceLink

end Canon
