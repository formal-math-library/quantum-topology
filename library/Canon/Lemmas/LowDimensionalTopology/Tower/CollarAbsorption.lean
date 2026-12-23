/-
A set with an external collar is carried onto itself along an internal collar.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollarPush

/-!
# An external collar inside

Let a compact set have a collar `c` of its frontier inside.  The set with an external collar of
height one is carried onto the set by a bijection: the external collar onto the levels up to one
half, the internal collar onto those from one half up, and the rest stays.  The outer end becomes
the frontier, and sliding the levels back deforms the map inside the set to the projection.

## Main results

* `LowDimensionalTopology.Tower.exists_collarAbsorption`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace W]

/-- A left inverse of a continuous map on a compact set is continuous on the image. -/
theorem continuousOn_leftInvOn {W' : Type*} [TopologicalSpace W'] [T2Space W'] {f : W → W'}
    {g : W' → W} {D : Set W} (hD : IsCompact D) (hf : ContinuousOn f D) (hg : LeftInvOn g f D) :
    ContinuousOn g (f '' D) := by
  refine continuousOn_iff_isClosed.2 fun S hS => ⟨f '' (D ∩ S),
    ((hD.inter_right hS).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hg hx] at hy
    exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxS⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, hg hx], x, hx, rfl⟩

/-- **An external collar taken in.** -/
theorem exists_collarAbsorption {K L : ℕ} {X : Set V} {c : V × ℝ → V} {ci : V → V × ℝ}
    (hX : IsCompact X) (hc : ContinuousOn c (frontier X ×ˢ Icc (0 : ℝ) 1))
    (hcX : MapsTo c (frontier X ×ˢ Icc (0 : ℝ) 1) X)
    (hinv : LeftInvOn ci c (frontier X ×ˢ Icc (0 : ℝ) 1)) (hc0 : ∀ x ∈ frontier X, c (x, 0) = x)
    (htop : frontier (X \ c '' (frontier X ×ˢ Ico (0 : ℝ) 1)) = c '' (frontier X ×ˢ {1}))
    (hK : HasPiecesOn K c (frontier X ×ˢ Icc (0 : ℝ) 1))
    (hL : HasPiecesOn L ci (c '' (frontier X ×ˢ Icc (0 : ℝ) 1))) :
    ∃ Γ : V × ℝ → V,
      ContinuousOn Γ (collared X (frontier X) fun _ => 1) ∧
      HasPiecesOn (K * L + 1 + K) Γ (collared X (frontier X) fun _ => 1) ∧
      BijOn Γ (collared X (frontier X) fun _ => 1) X ∧
      (∀ x ∈ frontier X, Γ (x, -1) = x) ∧
      (∀ p ∈ collared X (frontier X) fun _ => 1, Γ p ∈ frontier X ↔ p.2 = -1) ∧
      ∃ H : ℝ × V × ℝ → V,
        ContinuousOn H (Icc 0 1 ×ˢ collared X (frontier X) fun _ => 1) ∧
        MapsTo H (Icc 0 1 ×ˢ collared X (frontier X) fun _ => 1) X ∧
        ∀ p ∈ collared X (frontier X) fun _ => 1, H (0, p) = Γ p ∧ H (1, p) = p.1 := by
  classical
  set D : Set (V × ℝ) := frontier X ×ˢ Icc (0 : ℝ) 1
  set Cd := collared X (frontier X) fun _ => 1
  have hXc : IsClosed X := hX.isClosed
  have hF : IsCompact (frontier X) :=
    hX.of_isClosed_subset isClosed_frontier hXc.frontier_subset
  have hD : IsCompact D := hF.prod isCompact_Icc
  have hci : ContinuousOn ci (c '' D) := continuousOn_leftInvOn hD hc hinv
  have hcinj : InjOn c D := hinv.injOn
  -- outside the collar
  set R := X \ c '' (frontier X ×ˢ Ico (0 : ℝ) 1)
  have hmem1 : ∀ y ∈ frontier X, (y, (1 : ℝ)) ∈ D := fun y hy => ⟨hy, zero_le_one, le_rfl⟩
  have hRtop : c '' (frontier X ×ˢ {1}) ⊆ R := by
    rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    obtain rfl : s = 1 := hs
    refine ⟨hcX (hmem1 y hy), ?_⟩
    rintro ⟨⟨y', s'⟩, ⟨hy', hs'⟩, he⟩
    exact absurd (congrArg Prod.snd (hcinj ⟨hy', hs'.1, hs'.2.le⟩ (hmem1 y hy) he)) hs'.2.ne
  have hR : IsClosed R :=
    closure_subset_iff_isClosed.1 (closure_eq_self_union_frontier R ▸
      union_subset subset_rfl (htop ▸ hRtop))
  have hcov : X = c '' D ∪ R := by
    refine subset_antisymm (fun x hx => ?_) (union_subset (image_subset_iff.2 hcX) sdiff_subset)
    by_cases h : x ∈ c '' (frontier X ×ˢ Ico (0 : ℝ) 1)
    · exact Or.inl (image_mono (prod_mono subset_rfl Ico_subset_Icc_self) h)
    · exact Or.inr ⟨hx, h⟩
  have hlevel : ∀ x ∈ R, x ∈ c '' D → (ci x).2 = 1 := by
    rintro _ hx ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    rw [hinv ⟨hy, hs⟩]
    exact (hs.2.lt_or_eq).resolve_left fun h => hx.2 ⟨(y, s), ⟨hy, hs.1, h⟩, rfl⟩
  -- the slide of the internal collar
  let S : ℝ × V → V := fun q =>
    if q.2 ∈ c '' D then
      c ((ci q.2).1, (1 - q.1) * ((1 + (ci q.2).2) / 2) + q.1 * (ci q.2).2)
    else q.2
  have hSc : ∀ τ : ℝ, ∀ y s, (y, s) ∈ D →
      S (τ, c (y, s)) = c (y, (1 - τ) * ((1 + s) / 2) + τ * s) := fun τ y s h => by
    simp only [S, if_pos (mem_image_of_mem c h), hinv h]
  have hSR : ∀ τ : ℝ, ∀ x ∈ R, S (τ, x) = x := fun τ x hx => by
    by_cases h : x ∈ c '' D
    · have hl := hlevel x hx h
      obtain ⟨⟨y, s⟩, hys, rfl⟩ := h
      rw [hinv hys] at hl
      obtain rfl : s = 1 := hl
      rw [hSc τ y 1 hys]
      congr 2
      ring
    · simp only [S, if_neg h]
  have hlev : ∀ {τ s : ℝ}, τ ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      (1 - τ) * ((1 + s) / 2) + τ * s ∈ Icc (0 : ℝ) 1 := fun hτ hs => by
    constructor <;> nlinarith [hτ.1, hτ.2, hs.1, hs.2]
  have hSX : ∀ q : ℝ × V, q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ X → S q ∈ X := fun ⟨τ, x⟩ hτ hx => by
    by_cases h : x ∈ c '' D
    · obtain ⟨⟨y, s⟩, hys, rfl⟩ := h
      rw [hSc τ y s hys]
      exact hcX ⟨hys.1, hlev hτ hys.2⟩
    · simpa only [S, if_neg h] using hx
  have hScont : ContinuousOn S (Icc (0 : ℝ) 1 ×ˢ X) := by
    rw [hcov, prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod (hD.image_of_continuousOn hc).isClosed) (isClosed_Icc.prod hR)
    · have hci' : ContinuousOn (fun q : ℝ × V => ci q.2) (Icc (0 : ℝ) 1 ×ˢ (c '' D)) :=
        hci.comp continuousOn_snd fun q hq => hq.2
      refine ContinuousOn.congr (hc.comp (hci'.fst.prodMk
        ((((continuousOn_const (c := (1 : ℝ))).sub continuousOn_fst).mul
          (((continuousOn_const (c := (1 : ℝ))).add hci'.snd).div_const 2)).add
            (continuousOn_fst.mul hci'.snd))) fun q hq => ?_) fun q hq => ?_
      · obtain ⟨⟨y, s⟩, hys, he⟩ := hq.2
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, ← he, hinv hys]
        exact ⟨hys.1, hlev hq.1 hys.2⟩
      · simp only [S, if_pos hq.2, Function.comp_apply]
        rfl
    · exact continuousOn_snd.congr fun q hq => hSR q.1 q.2 hq.2
  -- the deformation on the collared set
  let H : ℝ × V × ℝ → V := fun q =>
    if q.2.2 = 0 then S (q.1, q.2.1) else c (q.2.1, (1 - q.1) * ((1 + q.2.2) / 2))
  have hCd : Cd = X ×ˢ {(0 : ℝ)} ∪ frontier X ×ˢ Icc (-1 : ℝ) 0 := by
    ext ⟨x, s⟩
    simp [Cd, collared]
  have houter : ∀ τ : ℝ, ∀ p ∈ frontier X ×ˢ Icc (-1 : ℝ) 0,
      H (τ, p) = c (p.1, (1 - τ) * ((1 + p.2) / 2)) := by
    rintro τ ⟨x, s⟩ ⟨hx, -⟩
    by_cases h : s = 0
    · subst h
      simp only [H, if_pos]
      conv_lhs => rw [← hc0 x hx]
      rw [hSc τ x 0 ⟨hx, le_rfl, zero_le_one⟩]
      congr 2
      ring
    · simp only [H, if_neg h]
  have hinner : ∀ τ : ℝ, ∀ p ∈ X ×ˢ {(0 : ℝ)}, H (τ, p) = S (τ, p.1) := fun τ p hp => by
    simp only [H, show p.2 = 0 from hp.2, if_pos]
  have hlev' : ∀ {τ s : ℝ}, τ ∈ Icc (0 : ℝ) 1 → s ∈ Icc (-1 : ℝ) 0 →
      (1 - τ) * ((1 + s) / 2) ∈ Icc (0 : ℝ) 1 := fun hτ hs => by
    constructor <;> nlinarith [hτ.1, hτ.2, hs.1, hs.2]
  have hmapsH : MapsTo H (Icc (0 : ℝ) 1 ×ˢ Cd) X := by
    rintro ⟨τ, p⟩ ⟨hτ, hp⟩
    rw [hCd] at hp
    rcases hp with hp | hp
    · exact hinner τ p hp ▸ hSX (τ, p.1) hτ hp.1
    · exact houter τ p hp ▸ hcX ⟨hp.1, hlev' hτ hp.2⟩
  refine ⟨fun p => H (0, p), ?_, ?_, ⟨fun p hp => hmapsH ⟨left_mem_Icc.2 zero_le_one, hp⟩, ?_, ?_⟩,
    fun x hx => ?_, fun p hp => ?_, H, ?_, hmapsH, fun p hp => ⟨rfl, ?_⟩⟩
  rotate_left 6
  · -- continuity
    rw [hCd, prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod (hXc.prod isClosed_singleton))
      (isClosed_Icc.prod (isClosed_frontier.prod isClosed_Icc))
    · exact (hScont.comp (continuousOn_fst.prodMk continuousOn_snd.fst)
        fun q hq => ⟨hq.1, hq.2.1⟩).congr fun q hq => hinner q.1 q.2 hq.2
    · exact (hc.comp (continuousOn_snd.fst.prodMk ((continuousOn_const.sub continuousOn_fst).mul
        ((continuousOn_const.add continuousOn_snd.snd).div_const 2)))
          fun q hq => ⟨hq.2.1, hlev' hq.1 hq.2.2⟩).congr fun q hq => houter q.1 q.2 hq.2
  · -- at the end it is the projection
    rw [hCd] at hp
    rcases hp with hp | hp
    · rw [hinner 1 p hp]
      rcases (hcov ▸ hp.1 : p.1 ∈ c '' D ∪ R) with ⟨⟨y, s⟩, hys, he⟩ | h
      · rw [← he, hSc 1 y s hys]
        congr 2
        ring
      · exact hSR 1 _ h
    · rw [houter 1 p hp, sub_self, zero_mul, hc0 _ hp.1]
  · -- continuity at the start
    rw [hCd]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hXc.prod isClosed_singleton)
      (isClosed_frontier.prod isClosed_Icc)
    · exact (hScont.comp (continuousOn_const.prodMk continuousOn_fst)
        fun p hp => ⟨⟨le_rfl, zero_le_one⟩, hp.1⟩).congr fun p hp => hinner 0 p hp
    · refine ((hc.comp (continuousOn_fst.prodMk
        (((continuousOn_const (c := (1 : ℝ))).add continuousOn_snd).div_const 2)) fun p hp =>
          ⟨hp.1, by constructor <;> simp only [Pi.add_apply] <;> linarith [hp.2.1, hp.2.2]⟩).congr
            fun p hp => ?_)
      rw [houter 0 p hp, sub_zero, one_mul]
      rfl
  · -- pieces
    rw [hCd]
    refine HasPiecesOn.union ?_ ?_
    · have hsh : HasPiecesOn (K * L + 1) (fun x => S (0, x)) X := by
        rw [hcov]
        refine HasPiecesOn.union ?_ ((hasPiecesOn_affine (AffineMap.id ℝ V) R).congr
          fun x hx => (hSR 0 x hx).symm)
        let a : V × ℝ →ᵃ[ℝ] V × ℝ := (AffineMap.fst : V × ℝ →ᵃ[ℝ] V).prod
          ((2 : ℝ)⁻¹ • (AffineMap.snd + AffineMap.const ℝ (V × ℝ) (1 : ℝ)))
        have ha : ∀ q : V × ℝ, a q = (q.1, (1 + q.2) / 2) := fun q => by
          simp [a, div_eq_inv_mul]; ring
        refine ((hK.comp (((hasPiecesOn_affine a univ).comp hL (mapsTo_univ _ _)).mono
          (one_mul L).le) ?_).congr ?_)
        · rintro _ ⟨⟨y, s⟩, hys, rfl⟩
          simp only [Function.comp_apply, hinv hys, ha]
          exact ⟨hys.1, by constructor <;> linarith [hys.2.1, hys.2.2]⟩
        · rintro _ ⟨⟨y, s⟩, hys, rfl⟩
          simp only [Function.comp_apply, hinv hys, ha, hSc 0 y s hys, sub_zero, one_mul, zero_mul,
            add_zero]
      exact ((hsh.comp (hasPiecesOn_affine (AffineMap.fst : V × ℝ →ᵃ[ℝ] V) _)
        fun p hp => hp.1).mono (mul_one _).le).congr fun p hp => (hinner 0 p hp).symm
    · let a : V × ℝ →ᵃ[ℝ] V × ℝ := (AffineMap.fst : V × ℝ →ᵃ[ℝ] V).prod
        ((2 : ℝ)⁻¹ • (AffineMap.snd + AffineMap.const ℝ (V × ℝ) (1 : ℝ)))
      have ha : ∀ q : V × ℝ, a q = (q.1, (1 + q.2) / 2) := fun q => by
        simp [a, div_eq_inv_mul]; ring
      refine ((hK.comp (hasPiecesOn_affine a _) fun p hp => ?_).mono (mul_one K).le).congr
        fun p hp => ?_
      · rw [ha]
        exact ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
      · simp [ha, houter 0 p hp]
  · -- injectivity
    have hval : ∀ p ∈ Cd, p.1 ∈ R ∧ p.2 = 0 ∧ H (0, p) = p.1 ∨
        ∃ y t, y ∈ frontier X ∧ H (0, p) = c (y, t) ∧ t ∈ Icc (0 : ℝ) 1 ∧ (t < 1 / 2 →
          p = (y, 2 * t - 1)) ∧ (1 / 2 ≤ t → p = (c (y, 2 * t - 1), 0)) := by
      intro p hp
      rw [hCd] at hp
      rcases hp with hp | hp
      · have hp2 : p.2 = 0 := hp.2
        rcases (hcov ▸ hp.1 : p.1 ∈ c '' D ∪ R) with ⟨⟨y, s⟩, hys, he⟩ | h
        · obtain ⟨hy, hs⟩ := hys
          refine Or.inr ⟨y, (1 + s) / 2, hy, ?_, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
            fun h => by linarith [hs.1], fun _ => Prod.ext ?_ hp2⟩
          · rw [hinner 0 p hp, ← he, hSc 0 y s ⟨hy, hs⟩]
            simp
          · rw [← he]
            congr 2
            ring
        · exact Or.inl ⟨h, hp2, by rw [hinner 0 p hp, hSR 0 _ h]⟩
      · refine Or.inr ⟨p.1, (1 + p.2) / 2, hp.1, ?_, ⟨by linarith [hp.2.1],
          by linarith [hp.2.2]⟩, fun _ => Prod.ext rfl (by ring), fun h => ?_⟩
        · rw [houter 0 p hp]
          simp
        · have h0 : p.2 = 0 := by linarith [hp.2.2]
          exact Prod.ext (by norm_num [h0, hc0 _ hp.1]) h0
    have hRc : ∀ p ∈ Cd, ∀ q : V × ℝ, q.1 ∈ R → q.2 = 0 → ∀ y t, y ∈ frontier X →
        t ∈ Icc (0 : ℝ) 1 → (1 / 2 ≤ t → p = (c (y, 2 * t - 1), 0)) → q.1 = c (y, t) →
          p = q := by
      intro p _ q hq hq2 y t hy ht hp2 he
      have hys : (y, t) ∈ D := ⟨hy, ht⟩
      have := hlevel q.1 hq (he ▸ mem_image_of_mem c hys)
      rw [he, hinv hys] at this
      obtain rfl : t = 1 := this
      rw [hp2 (by norm_num)]
      exact Prod.ext (by norm_num [he]) hq2.symm
    intro p hp q hq h
    rcases hval p hp with ⟨hpR, hp2, e⟩ | ⟨y, t, hy, e, ht, l₁, l₂⟩ <;>
      rcases hval q hq with ⟨hqR, hq2, e'⟩ | ⟨y', t', hy', e', ht', l₁', l₂'⟩ <;>
      simp only [e, e'] at h
    · exact Prod.ext h (hp2.trans hq2.symm)
    · exact (hRc q hq p hpR hp2 y' t' hy' ht' l₂' h).symm
    · exact hRc p hp q hqR hq2 y t hy ht l₂ h.symm
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hcinj (show (y, t) ∈ D from ⟨hy, ht⟩)
        ⟨hy', ht'⟩ h)
      rcases lt_or_ge t (1 / 2) with hlt | hge
      · rw [l₁ hlt, l₁' hlt]
      · rw [l₂ hge, l₂' hge]
  · -- it is onto
    intro x hx
    rcases (hcov ▸ hx : x ∈ c '' D ∪ R) with ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ | h
    · rcases le_total (1 / 2) t with hle | hle
      · have hD' : (y, 2 * t - 1) ∈ D := ⟨hy, by linarith, by linarith [ht.2]⟩
        have hp : (c (y, 2 * t - 1), (0 : ℝ)) ∈ X ×ˢ {(0 : ℝ)} := ⟨hcX hD', rfl⟩
        refine ⟨(c (y, 2 * t - 1), 0), hCd.symm ▸ mem_union_left _ hp, ?_⟩
        show H (0, _) = _
        rw [hinner 0 _ hp, hSc 0 y _ hD']
        congr 2
        ring
      · have hp : (y, 2 * t - 1) ∈ frontier X ×ˢ Icc (-1 : ℝ) 0 :=
          ⟨hy, by linarith [ht.1], by linarith⟩
        refine ⟨(y, 2 * t - 1), hCd.symm ▸ mem_union_right _ hp, ?_⟩
        show H (0, _) = _
        rw [houter 0 _ hp]
        congr 2
        ring
    · have hp : (x, (0 : ℝ)) ∈ X ×ˢ {(0 : ℝ)} := ⟨hx, rfl⟩
      exact ⟨(x, 0), hCd.symm ▸ mem_union_left _ hp, (hinner 0 _ hp).trans (hSR 0 x h)⟩
  · -- the outer end stays
    show H (0, x, -1) = x
    rw [houter 0 _ ⟨hx, le_rfl, by norm_num⟩]
    norm_num [hc0 x hx]
  · -- only the outer end goes to the frontier
    show H (0, p) ∈ frontier X ↔ _
    have hoff : ∀ y t, (y, t) ∈ D → c (y, t) ∈ frontier X → t = 0 := fun y t hyt hmem =>
      (congrArg Prod.snd (hcinj ⟨hmem, le_rfl, zero_le_one⟩ hyt (hc0 _ hmem))).symm
    rw [hCd] at hp
    rcases hp with hp | hp
    · have hp2 : p.2 = 0 := hp.2
      rw [hinner 0 p hp, hp2]
      refine iff_of_false (fun hfr => ?_) (by norm_num)
      rcases (hcov ▸ hp.1 : p.1 ∈ c '' D ∪ R) with ⟨⟨y, s⟩, hys, he⟩ | h
      · rw [← he, hSc 0 y s hys] at hfr
        have h0 := hlev (left_mem_Icc.2 (zero_le_one (α := ℝ))) hys.2
        have h1 := hoff y ((1 - 0) * ((1 + s) / 2) + 0 * s) ⟨hys.1, h0⟩ hfr
        linarith [hys.2.1]
      · rw [hSR 0 _ h] at hfr
        exact h.2 ⟨(p.1, 0), ⟨hfr, le_rfl, zero_lt_one⟩, hc0 _ hfr⟩
    · rw [houter 0 p hp]
      constructor
      · intro hfr
        have h0 := hlev' (left_mem_Icc.2 (zero_le_one (α := ℝ))) hp.2
        have h1 := hoff p.1 ((1 - 0) * ((1 + p.2) / 2)) ⟨hp.1, h0⟩ hfr
        linarith
      · intro h
        norm_num [h, hc0 _ hp.1, hp.1]

end LowDimensionalTopology.Tower
