import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.LevelLoop
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.ReturningArc

/-!
# Caps about concentric sutures

The ordinary sutures of a piece are concentric when they are circles at the heights `1, …, j` of a
cylinder in the edge off the filled sutures that parts the rest into two caps. A segment of a
level that leaves the inner cap and returns across no circle twice runs through all of them, and
its passages from the two ends are apart.

## Main definitions

* `Canon.Sutured.Piece.IsConcentric`, `Canon.Sutured.Piece.exitPoints`
* `Canon.Sutured.Piece.IsPassage`

## Main results

* `Canon.Sutured.Piece.IsConcentric.exists_isPassage`
* `Canon.Sutured.Piece.IsPassage.disjoint_of_ne`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- The ordinary sutures are the circles at the heights `1, …, j` of a cylinder in the edge off
the filled sutures, which parts the rest into an inner and an outer cap. -/
structure IsConcentric (P : Piece N) (j : ℕ) (band : Circle × ℝ → N) (inner outer : Set N) :
    Prop where
  isEmbedding : IsEmbedding band
  mapsTo : range band ⊆ P.edge \ P.filled
  isOpen_band : ∃ U, IsOpen U ∧ range band = P.edge ∩ U
  isOpen_inner : ∃ U, IsOpen U ∧ inner = (P.edge \ P.filled) ∩ U
  isOpen_outer : ∃ U, IsOpen U ∧ outer = (P.edge \ P.filled) ∩ U
  disjoint : Disjoint inner outer
  disjoint_band : Disjoint (inner ∪ outer) (band '' (univ ×ˢ Icc (1 : ℝ) j))
  cover : P.edge \ P.filled = inner ∪ band '' (univ ×ˢ Icc (1 : ℝ) j) ∪ outer
  band_inner : ∀ θ, ∀ t < (1 : ℝ), band (θ, t) ∈ inner
  band_outer : ∀ θ, ∀ t > (j : ℝ), band (θ, t) ∈ outer
  sutures_eq : P.sutures \ P.filled = band '' (univ ×ˢ {t : ℝ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ t = i})

variable (P : Piece N) (z : N → ℝ) (r : ℝ)

/-- The points of the filled sutures on the level from which no segment of the level runs inside
the inner cap. -/
def exitPoints (inner : Set N) : Set N :=
  {x | x ∈ P.filled ∧ z x = r ∧ ∀ y ∈ (P.edge \ P.filled) ∩ z ⁻¹' {r},
    connectedComponentIn ((P.edge \ P.filled) ∩ z ⁻¹' {r}) y ⊆ inner →
      x ∉ closure (connectedComponentIn ((P.edge \ P.filled) ∩ z ⁻¹' {r}) y)}

/-- The passage of a loop from a filled suture at the time `a` to the next one at `b`: through the
inner cap up to the first circle at `t₁`, between the first and the last up to `t₂`, and on into
the outer cap. -/
structure IsPassage (j : ℕ) (band : Circle × ℝ → N) (inner : Set N) (g : ℝ → N)
    (a b t₁ t₂ : ℝ) : Prop where
  lt₁ : a < t₁
  lt₂ : t₁ < t₂
  lt₃ : t₂ < b
  le : b ≤ a + 1
  filled_left : g a ∈ P.filled
  filled_right : g b ∈ P.filled
  notMem_filled : ∀ t ∈ Ioo a b, g t ∉ P.filled
  mem_inner : ∀ t ∈ Ioo a t₁, g t ∈ inner
  mem_first : g t₁ ∈ band '' (univ ×ˢ {1})
  mem_between : ∀ t ∈ Ioo t₁ t₂, g t ∈ band '' (univ ×ˢ Ioo 1 (j : ℝ))
  mem_last : g t₂ ∈ band '' (univ ×ˢ {(j : ℝ)})
  exists_after : ∃ δ > 0, ∀ t ∈ Ioo t₂ (t₂ + δ), g t ∈ band '' (univ ×ˢ Ioi (j : ℝ))

variable {P z r} {j : ℕ} {band : Circle × ℝ → N} {inner outer : Set N}

namespace IsConcentric

variable (h : P.IsConcentric j band inner outer)
include h

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
theorem inner_subset : inner ⊆ P.edge \ P.filled := by
  obtain ⟨U, -, rfl⟩ := h.isOpen_inner
  exact inter_subset_left

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- An open interval of heights gives an open part of the edge. -/
theorem exists_isOpen_band {J : Set ℝ} (hJ : IsOpen J) :
    ∃ U, IsOpen U ∧ band '' (univ ×ˢ J) = P.edge ∩ U := by
  obtain ⟨U, hU, hUeq⟩ := h.isOpen_band
  obtain ⟨V, hV, hVeq⟩ := h.isEmbedding.isInducing.isOpen_iff.1 (isOpen_univ.prod hJ)
  refine ⟨U ∩ V, hU.inter hV, ?_⟩
  rw [← hVeq, image_preimage_eq_inter_range, hUeq]
  ext
  simp only [mem_inter_iff]
  tauto

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Below the first circle, between two neighbouring ones and above the last no point is a
suture. -/
theorem sign_ne_zero {θ : Circle} {t : ℝ} (ht : ∀ i : ℕ, 1 ≤ i → i ≤ j → t ≠ i) :
    P.sign (band (θ, t)) ≠ 0 := fun h0 => by
  obtain ⟨he, hf⟩ := h.mapsTo (mem_range_self (θ, t))
  obtain ⟨⟨θ', t'⟩, ⟨-, i, h1, h2, rfl⟩, e⟩ := h.sutures_eq.subset ⟨⟨he, h0⟩, hf⟩
  exact ht i h1 h2 (congrArg Prod.snd (h.isEmbedding.injective e)).symm

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The sign is constant on a connected range of heights without circles. -/
theorem sign_mul_pos {J : Set ℝ} (hJ : IsPreconnected J)
    (hfree : ∀ t ∈ J, ∀ i : ℕ, 1 ≤ i → i ≤ j → t ≠ i) {u v : N}
    (hu : u ∈ band '' (univ ×ˢ J)) (hv : v ∈ band '' (univ ×ˢ J)) :
    0 < P.sign u * P.sign v := by
  have hpre : IsPreconnected (P.sign '' (band '' (univ ×ˢ J))) :=
    ((isPreconnected_univ.prod hJ).image _ h.isEmbedding.continuous.continuousOn).image _
      P.continuous_sign.continuousOn
  have h0 : (0 : ℝ) ∉ P.sign '' (band '' (univ ×ˢ J)) := by
    rintro ⟨_, ⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩, e⟩
    exact h.sign_ne_zero (hfree t ht) e
  by_contra hle
  rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h0 (hpre.ordConnected.out (mem_image_of_mem P.sign hv) (mem_image_of_mem P.sign hu)
      ⟨h2, h1⟩)
  · exact h0 (hpre.ordConnected.out (mem_image_of_mem P.sign hu) (mem_image_of_mem P.sign hv)
      ⟨h1, h2⟩)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A connected set of the edge off the sutures that meets the inner cap lies in it. -/
theorem subset_inner {T : Set N} (hT : IsPreconnected T)
    (hsub : T ⊆ P.edge \ P.sutures) (hne : (T ∩ inner).Nonempty) : T ⊆ inner := by
  obtain ⟨U, hU, hUeq⟩ := h.isOpen_inner
  obtain ⟨V, hV, hVeq⟩ := h.isOpen_outer
  obtain ⟨W, hW, hWeq⟩ := h.exists_isOpen_band (isOpen_Ioi (a := (1 : ℝ)))
  have hTf : T ⊆ P.edge \ P.filled := fun y hy =>
    ⟨(hsub hy).1, fun hf => (hsub hy).2 (P.filled_subset hf)⟩
  intro y hy
  by_contra hn
  obtain ⟨w, hw, hwU, hwV⟩ := hT U (V ∪ W) hU (hV.union hW) (fun w hw => by
      rcases h.cover.subset (hTf hw) with (hi | hb) | ho
      · exact .inl (hUeq.subset hi).2
      · obtain ⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩ := hb
        refine .inr (.inr (hWeq.subset ⟨(θ, t), ⟨mem_univ _, ht.1.lt_of_ne fun e => ?_⟩, rfl⟩).2)
        refine (hsub hw).2 (h.sutures_eq.superset ⟨(θ, t), ⟨mem_univ _, 1, le_rfl, ?_, ?_⟩, rfl⟩).1
        · exact_mod_cast e ▸ ht.2
        · simpa using e.symm
      · exact .inr (.inl (hVeq.subset ho).2))
    (hne.mono fun w hw => ⟨hw.1, (hUeq.subset hw.2).2⟩)
    ⟨y, hy, by
      rcases h.cover.subset (hTf hy) with (hi | hb) | ho
      · exact absurd hi hn
      · obtain ⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩ := hb
        refine .inr (hWeq.subset ⟨(θ, t), ⟨mem_univ _, ht.1.lt_of_ne fun e => ?_⟩, rfl⟩).2
        refine (hsub hy).2 (h.sutures_eq.superset ⟨(θ, t), ⟨mem_univ _, 1, le_rfl, ?_, ?_⟩, rfl⟩).1
        · exact_mod_cast e ▸ ht.2
        · simpa using e.symm
      · exact .inl (hVeq.subset ho).2⟩
  have hwi : w ∈ inner := hUeq.superset ⟨hTf hw, hwU⟩
  rcases hwV with hwV | hwW
  · exact disjoint_left.1 h.disjoint hwi (hVeq.superset ⟨hTf hw, hwV⟩)
  · obtain ⟨⟨θ, t⟩, ⟨-, ht : 1 < t⟩, rfl⟩ := hWeq.superset ⟨(hTf hw).1, hwW⟩
    rcases le_or_gt t (j : ℝ) with hj | hj
    · exact disjoint_left.1 h.disjoint_band (.inl hwi) ⟨(θ, t), ⟨mem_univ _, ht.le, hj⟩, rfl⟩
    · exact disjoint_left.1 h.disjoint hwi (h.band_outer θ t hj)

omit [T2Space N] in
/-- At a time at which the loop is on the circle at the height `i`, coming from lower heights, it
goes on to higher ones. -/
theorem exists_goes_on {c : Set N} {g : ℝ → N} (hg : P.IsLevelLoop z r c g)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    {i : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j) {τ : ℝ} (hτ : g τ ∈ band '' (univ ×ˢ {(i : ℝ)})) {η : ℝ}
    (hη : 0 < η) (hbelow : ∀ t ∈ Ioo (τ - η) τ, g t ∉ band '' (univ ×ˢ Ioi (i : ℝ))) :
    ∃ δ > 0, ∀ t ∈ Ioo τ (τ + δ), g t ∈ band '' (univ ×ˢ Ioo (i : ℝ) (i + 1)) := by
  obtain ⟨⟨θ, _⟩, ⟨-, rfl : _ = (i : ℝ)⟩, hθ⟩ := hτ
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have hsut : P.sign (g τ) = 0 :=
    hθ ▸ ((h.sutures_eq.superset ⟨(θ, (i : ℝ)), ⟨mem_univ _, i, h1, hij, rfl⟩, rfl⟩).1.2)
  obtain ⟨ε, hε, hgerm⟩ := hg.exists_germs hz hs hsut
  obtain ⟨U, hU, hUeq⟩ := h.exists_isOpen_band (isOpen_Ioo (a := (i : ℝ) - 1) (b := i + 1))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hg.continuous.continuousAt.preimage_mem_nhds
    (hU.mem_nhds (hθ ▸ (hUeq.subset (⟨(θ, (i : ℝ)), ⟨mem_univ _, by simp, by simp⟩, rfl⟩ :
      band (θ, (i : ℝ)) ∈ band '' (univ ×ˢ Ioo ((i : ℝ) - 1) (i + 1)))).2)))
  set d := min (min δ ε) η
  have hd : 0 < d := lt_min (lt_min hδ hε) hη
  have hdδ : d ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have key : ∀ t, |t - τ| < d → g t ∈ band '' (univ ×ˢ Ioo ((i : ℝ) - 1) (i + 1)) := fun t ht =>
    hUeq.superset ⟨(hg.mem t).1, hball (mem_ball_iff_norm.2 (ht.trans_le hdδ))⟩
  have hne : ∀ t, |t - τ| < d → t ≠ τ → P.sign (g t) ≠ 0 := fun t ht hne h0 => by
    obtain ⟨ht₁, ht₂⟩ := abs_lt.1 ht
    rcases lt_or_gt_of_ne hne with ht' | ht'
    · simpa [h0] using hgerm (τ + ε / 2) ⟨by linarith, by linarith⟩ t ⟨by linarith, ht'⟩
    · simpa [h0] using hgerm t ⟨ht', by linarith⟩ (τ - ε / 2) ⟨by linarith, by linarith⟩
  -- before, the loop is below
  set v := τ - d / 2 with hvdef
  have hv : |v - τ| < d := abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨⟨θv, sv⟩, ⟨-, hsv⟩, hgv⟩ := key v hv
  have hsv' : sv < i := by
    rcases lt_trichotomy sv (i : ℝ) with h' | rfl | h'
    · exact h'
    · exact absurd (hgv ▸ ((h.sutures_eq.superset
        ⟨(θv, (i : ℝ)), ⟨mem_univ _, i, h1, hij, rfl⟩, rfl⟩).1.2)) (hne v hv (by linarith))
    · exact absurd ⟨(θv, sv), ⟨mem_univ _, h'⟩, hgv⟩
        (hbelow v ⟨by linarith [min_le_right (min δ ε) η], by linarith⟩)
  refine ⟨d, hd, fun u hu => ?_⟩
  have hu' : |u - τ| < d := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨⟨θu, su⟩, ⟨-, hsu⟩, hgu⟩ := key u hu'
  rcases lt_trichotomy su (i : ℝ) with h' | rfl | h'
  · have hpos := h.sign_mul_pos (isPreconnected_Ioo (a := (i : ℝ) - 1) (b := (i : ℝ)))
      (fun t ht k _ _ e => by
        subst e
        obtain ⟨ha, hb⟩ := ht
        have hb' : k < i := by exact_mod_cast hb
        have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hb'
        linarith)
      ⟨(θu, su), ⟨mem_univ _, hsu.1, h'⟩, hgu⟩ ⟨(θv, sv), ⟨mem_univ _, hsv.1, hsv'⟩, hgv⟩
    linarith [hgerm u ⟨hu.1, by linarith [hu.2]⟩ v ⟨by linarith, by linarith⟩]
  · exact absurd (hgu ▸ ((h.sutures_eq.superset
      ⟨(θu, (i : ℝ)), ⟨mem_univ _, i, h1, hij, rfl⟩, rfl⟩).1.2)) (hne u hu' hu.1.ne')
  · exact ⟨(θu, su), ⟨mem_univ _, h', hsu.2⟩, hgu⟩

/-- **From an exit point the loop runs through all circles.** -/
theorem exists_isPassage (hj : 2 ≤ j) {c : Set N} {g : ℝ → N} (hg : P.IsLevelLoop z r c g)
    (hl : P.IsRegularLevel z r) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hno : ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ z ⁻¹' {r}))
    {a : ℝ} (hx : g a ∈ P.exitPoints z r inner) {ε : ℝ} (hε : 0 < ε)
    (hin : ∀ t ∈ Ioo a (a + ε), g t ∈ inner) :
    ∃ b t₁ t₂, P.IsPassage j band inner g a b t₁ t₂ := by
  set η := min ε 1 / 2 with hη_def
  have hη : 0 < η := by positivity
  have hηε : η < ε := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_left _ _)
  have hη1 : η < 1 := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_right _ _)
  have hinS : ∀ y ∈ inner, y ∉ P.sutures := fun y hy hys => by
    obtain ⟨v, ⟨hv₁, i, h1, hi, hvi⟩, rfl⟩ := h.sutures_eq.subset ⟨hys, (h.inner_subset hy).2⟩
    exact disjoint_left.1 h.disjoint_band (.inl hy)
      ⟨v, ⟨hv₁, hvi ▸ ⟨by exact_mod_cast h1, by exact_mod_cast hi⟩⟩, rfl⟩
  have hfin : {t ∈ Icc a (a + 1) | P.sign (g t) = 0}.Finite :=
    finite_zeros hz hs hg.continuous hg.mem hg.injOn _ _
  -- the next filled point
  obtain ⟨b, hbmem, hbmin⟩ := exists_min_image
    {t ∈ Icc (a + η) (a + 1) | g t ∈ P.filled} id
    (hfin.subset fun t ht => ⟨⟨by linarith [ht.1.1], ht.1.2⟩, (P.filled_subset ht.2).2⟩)
    ⟨a + 1, ⟨by linarith, le_rfl⟩, (hg.periodic a).symm ▸ hx.1⟩
  obtain ⟨⟨hb₁, hb₂⟩, hb⟩ := hbmem
  have hoff : ∀ t ∈ Ioo a b, g t ∉ P.filled := fun t ht hf => by
    rcases lt_or_ge t (a + η) with h' | h'
    · exact (h.inner_subset (hin t ⟨ht.1, by linarith⟩)).2 hf
    · exact (hbmin t ⟨⟨h', ht.2.le.trans hb₂⟩, hf⟩).not_gt ht.2
  -- the first circle
  have hfin₁ : {t ∈ Ioo a b | P.sign (g t) = 0}.Finite :=
    hfin.subset fun t ht => ⟨⟨ht.1.1.le, ht.1.2.le.trans hb₂⟩, ht.2⟩
  have hne₁ : {t ∈ Ioo a b | P.sign (g t) = 0}.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    have hpre : IsPreconnected (g '' Ioo a b) :=
      isPreconnected_Ioo.image _ hg.continuous.continuousOn
    have hm : a + η / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hsub := h.subset_inner hpre (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hg.mem t).1, fun h' => eq_empty_iff_forall_notMem.1 he t ⟨ht, h'.2⟩⟩)
      ⟨_, mem_image_of_mem g hm, hin _ ⟨hm.1, by linarith⟩⟩
    refine hx.2.2 (g (a + η / 2)) ⟨⟨(hg.mem _).1, hoff _ hm⟩, (hg.mem _).2⟩ ?_ ?_ <;>
      rw [hg.connectedComponentIn_image_Ioo hl hz hb₂ hx.1 hb hoff hm]
    · exact hsub
    · refine mem_closure_image hg.continuous.continuousAt ?_
      rw [closure_Ioo (by linarith : a ≠ b)]
      exact ⟨le_rfl, by linarith⟩
  obtain ⟨t₁, ⟨ht₁, hsg₁⟩, ht₁min⟩ := exists_min_image _ id hfin₁ hne₁
  have hat₁ : a + η / 2 < t₁ := by
    by_contra hle
    exact hinS _ (hin t₁ ⟨ht₁.1, by linarith⟩) ⟨(hg.mem t₁).1, hsg₁⟩
  have hbefore : ∀ t ∈ Ioo a t₁, g t ∈ inner := fun t ht =>
    h.subset_inner (isPreconnected_Ioo.image _ hg.continuous.continuousOn) (by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨(hg.mem u).1, fun h' =>
        (ht₁min u ⟨⟨hu.1, hu.2.trans ht₁.2⟩, h'.2⟩).not_gt hu.2⟩)
      ⟨_, mem_image_of_mem g (⟨by linarith, hat₁⟩ : a + η / 2 ∈ Ioo a t₁),
        hin _ ⟨by linarith, by linarith⟩⟩ (mem_image_of_mem g ht)
  have hfirst : g t₁ ∈ band '' (univ ×ˢ {1}) := by
    obtain ⟨⟨θ, t⟩, ⟨-, i, h1, hi, rfl : t = i⟩, e⟩ :=
      h.sutures_eq.subset ⟨⟨(hg.mem t₁).1, hsg₁⟩, hoff t₁ ht₁⟩
    rcases h1.eq_or_lt with rfl | h2
    · exact ⟨(θ, ((1 : ℕ) : ℝ)), ⟨mem_univ _, by simp⟩, e⟩
    · exfalso
      obtain ⟨U, hU, hUeq⟩ := h.exists_isOpen_band (isOpen_Ioi (a := (1 : ℝ)))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hg.continuous.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (e ▸ (hUeq.subset ⟨(θ, (i : ℝ)), ⟨mem_univ _,
          show (1 : ℝ) < i by exact_mod_cast h2⟩, rfl⟩).2)))
      set s := max (t₁ - δ / 2) ((a + t₁) / 2)
      have hs₂ : s < t₁ := max_lt (by linarith) (by linarith [ht₁.1])
      obtain ⟨⟨θs, u⟩, ⟨-, hu : 1 < u⟩, es⟩ := hUeq.superset ⟨(hg.mem s).1, hball
        (show s ∈ Metric.ball t₁ δ from mem_ball_iff_norm.2 (abs_lt.2
          ⟨by linarith [le_max_left (t₁ - δ / 2) ((a + t₁) / 2)], by linarith⟩))⟩
      have hsi := hbefore s ⟨by linarith [le_max_right (t₁ - δ / 2) ((a + t₁) / 2)], hs₂⟩
      rw [← es] at hsi
      rcases le_or_gt u (j : ℝ) with hu' | hu'
      · exact disjoint_left.1 h.disjoint_band (.inl hsi) ⟨(θs, u), ⟨mem_univ _, hu.le, hu'⟩, rfl⟩
      · exact disjoint_left.1 h.disjoint hsi (h.band_outer θs u hu')
  -- on to the last circle
  obtain ⟨δ, hδ, hgoes⟩ := h.exists_goes_on hg hz hs le_rfl (show 1 ≤ j by omega)
    (by simpa using hfirst) (sub_pos.2 ht₁.1) fun t ht hb' => by
      obtain ⟨⟨θt, u⟩, ⟨-, hu⟩, et⟩ := hb'
      have hu : (1 : ℝ) < u := by simpa using hu
      have hti := hbefore t ⟨by linarith [ht.1], ht.2⟩
      rw [← et] at hti
      rcases le_or_gt u (j : ℝ) with hu' | hu'
      · exact disjoint_left.1 h.disjoint_band (.inl hti) ⟨(θt, u), ⟨mem_univ _, hu.le, hu'⟩, rfl⟩
      · exact disjoint_left.1 h.disjoint hti (h.band_outer θt u hu')
  have hgoes' : ∀ t ∈ Ioo t₁ (t₁ + δ), g t ∈ band '' (univ ×ˢ Ioo 1 (j : ℝ)) := fun t ht => by
    refine image_mono (prod_mono_right fun u hu => ?_) (hgoes t ht)
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast at hu
    exact ⟨hu.1, by linarith [hu.2]⟩
  have hbδ : t₁ + δ ≤ b := by
    by_contra hlt
    obtain ⟨v, -, hv⟩ := hgoes' b ⟨ht₁.2, by linarith⟩
    exact (h.mapsTo ⟨v, hv⟩).2 hb
  obtain ⟨U, hU, hUeq⟩ := h.exists_isOpen_band (isOpen_Ioo (a := (1 : ℝ)) (b := (j : ℝ)))
  set M := Icc (t₁ + δ / 2) b ∩ g ⁻¹' Uᶜ with hM
  have hMne : M.Nonempty := ⟨b, ⟨by linarith, le_rfl⟩, fun hbU => by
    obtain ⟨v, -, hv⟩ := hUeq.superset ⟨(hg.mem b).1, hbU⟩
    exact (h.mapsTo ⟨v, hv⟩).2 hb⟩
  obtain ⟨hMI, hMU⟩ := (isClosed_Icc.inter (hU.isClosed_compl.preimage hg.continuous)).csInf_mem
    hMne ⟨t₁ + δ / 2, fun t ht => ht.1.1⟩
  set t₂ := sInf M
  have ht₁₂ : t₁ < t₂ := by linarith [hMI.1]
  have hbetween : ∀ t ∈ Ioo t₁ t₂, g t ∈ band '' (univ ×ˢ Ioo 1 (j : ℝ)) := fun t ht => by
    rcases lt_or_ge t (t₁ + δ / 2) with h' | h'
    · exact hgoes' t ⟨ht.1, by linarith⟩
    · refine hUeq.superset ⟨(hg.mem t).1, by_contra fun hn => ?_⟩
      exact (csInf_le ⟨t₁ + δ / 2, fun u hu => hu.1.1⟩
        (show t ∈ M from ⟨⟨h', ht.2.le.trans hMI.2⟩, hn⟩)).not_gt ht.2
  obtain ⟨⟨θ₂, u₂⟩, ⟨-, hu₂⟩, e₂⟩ : g t₂ ∈ band '' (univ ×ˢ Icc 1 (j : ℝ)) :=
    (((isCompact_univ.prod isCompact_Icc).image
      h.isEmbedding.continuous).isClosed.closure_subset_iff.2
      (by
        rintro _ ⟨t, ht, rfl⟩
        exact image_mono (prod_mono_right Ioo_subset_Icc_self) (hbetween t ht)))
      (mem_closure_image hg.continuous.continuousAt
        (by rw [closure_Ioo ht₁₂.ne]; exact ⟨ht₁₂.le, le_rfl⟩))
  have ht₂b : t₂ < b := hMI.2.lt_of_ne fun e => (h.mapsTo ⟨_, e₂⟩).2 (e ▸ hb)
  have hlast : g t₂ ∈ band '' (univ ×ˢ {(j : ℝ)}) := by
    refine ⟨(θ₂, u₂), ⟨mem_univ _, ?_⟩, e₂⟩
    rcases hu₂.1.eq_or_lt with hu₁ | hu₁
    · exfalso
      set γ : ℝ → N := fun s => g (t₁ + s * (t₂ - t₁))
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, t₁ + s * (t₂ - t₁) ∈ Icc t₁ t₂ := fun s hs =>
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      have hgI : ∀ t ∈ Icc t₁ t₂, g t ∈ range band := fun t ht => by
        rcases ht.1.eq_or_lt with rfl | h'
        · exact image_subset_range _ _ hfirst
        rcases ht.2.eq_or_lt with rfl | h''
        · exact ⟨_, e₂⟩
        · exact image_subset_range _ _ (hbetween t ⟨h', h''⟩)
      refine hno ((hasBigon_of_return_cylinder h.isEmbedding (γ := γ) (a := 1)
        (hg.continuous.comp (by fun_prop)).continuousOn (fun s hs s' hs' e => ?_)
        (fun s hs => hgI _ (hmem s hs)) (by simpa [γ] using hfirst)
        ⟨(θ₂, u₂), ⟨mem_univ _, hu₁.symm⟩, by simpa [γ] using e₂⟩ fun s hs hs1 => ?_).mono
          h.mapsTo ?_ ?_)
      · have := hg.injOn t₁ (show t₁ + s * (t₂ - t₁) ∈ Ico t₁ (t₁ + 1) from ⟨(hmem s hs).1, by
          linarith [(hmem s hs).2, ht₁.1]⟩) (show t₁ + s' * (t₂ - t₁) ∈ Ico t₁ (t₁ + 1) from
          ⟨(hmem s' hs').1, by linarith [(hmem s' hs').2, ht₁.1]⟩) e
        nlinarith
      · obtain ⟨v, ⟨-, hv⟩, ev⟩ := hbetween (t₁ + s * (t₂ - t₁))
          ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
        obtain ⟨v', ⟨-, hv' : v'.2 = 1⟩, ev'⟩ := hs1
        obtain rfl : v = v' := h.isEmbedding.injective (ev.trans ev'.symm)
        exact hv.1.ne' hv'
      · refine (image_mono (Set.prod_mono_right ?_)).trans h.sutures_eq.superset
        rintro u rfl
        exact ⟨1, le_rfl, by omega, by simp⟩
      · rintro _ ⟨s, -, rfl⟩
        exact hg.mem _
    · exact hu₂.2.antisymm (not_lt.1 fun hlt =>
        hMU (hUeq.subset ⟨(θ₂, u₂), ⟨mem_univ _, hu₁, hlt⟩, e₂⟩).2)
  obtain ⟨δ', hδ', hafter⟩ := h.exists_goes_on hg hz hs (show 1 ≤ j by omega) le_rfl hlast
    (sub_pos.2 ht₁₂) fun t ht ⟨v, ⟨_, (hv : (j : ℝ) < v.2)⟩, ev⟩ => by
      obtain ⟨v', ⟨-, hv'⟩, ev'⟩ := hbetween t ⟨by linarith [ht.1], ht.2⟩
      obtain rfl : v = v' := h.isEmbedding.injective (ev.trans ev'.symm)
      exact lt_asymm hv hv'.2
  exact ⟨b, t₁, t₂, ht₁.1, ht₁₂, ht₂b, hb₂, hx.1, hb, hoff, hbefore, hfirst, hbetween, hlast,
    δ', hδ', fun t ht => image_mono (prod_mono_right Ioo_subset_Ioi_self) (hafter t ht)⟩

end IsConcentric

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Two segments between filled sutures that share a time are one. -/
theorem segment_eq {g : ℝ → N} {a b a' b' t : ℝ} (ha : g a ∈ P.filled) (hb : g b ∈ P.filled)
    (ha' : g a' ∈ P.filled) (hb' : g b' ∈ P.filled) (hoff : ∀ t ∈ Ioo a b, g t ∉ P.filled)
    (hoff' : ∀ t ∈ Ioo a' b', g t ∉ P.filled) (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a' b') :
    a = a' ∧ b = b' := by
  refine ⟨le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_),
    le_antisymm (not_lt.1 fun h' => ?_) (not_lt.1 fun h' => ?_)⟩
  exacts [hoff' a ⟨h', ht.1.trans ht'.2⟩ ha, hoff a' ⟨h', ht'.1.trans ht.2⟩ ha',
    hoff b' ⟨ht.1.trans ht'.2, h'⟩ hb', hoff' b ⟨ht'.1.trans ht.2, h'⟩ hb]

namespace IsPassage

variable {g g' : ℝ → N} {a b t₁ t₂ a' b' s₁ s₂ : ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Passages shifted by a period are passages. -/
theorem add_int {c : Set N} (hg : P.IsLevelLoop z r c g)
    (p : P.IsPassage j band inner g a b t₁ t₂) (n : ℤ) :
    P.IsPassage j band inner g (a + n) (b + n) (t₁ + n) (t₂ + n) := by
  have key : ∀ t, g (t + n) = g t := fun t => by simpa using hg.periodic.int_mul n t
  have back : ∀ t, g t = g (t - n) := fun t => by simpa using key (t - n)
  obtain ⟨δ, hδ, hafter⟩ := p.exists_after
  refine ⟨by linarith [p.lt₁], by linarith [p.lt₂], by linarith [p.lt₃], by linarith [p.le],
    (key a).symm ▸ p.filled_left, (key b).symm ▸ p.filled_right, fun t ht => ?_, fun t ht => ?_,
    (key t₁).symm ▸ p.mem_first, fun t ht => ?_, (key t₂).symm ▸ p.mem_last, δ, hδ, fun t ht => ?_⟩
  all_goals rw [back]
  · exact p.notMem_filled _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact p.mem_inner _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact p.mem_between _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact hafter _ ⟨by linarith [ht.1], by linarith [ht.2]⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Passages from the two ends of one segment are apart. -/
theorem lt_of_neg (h : P.IsConcentric j band inner outer) (hj : 2 ≤ j)
    (p : P.IsPassage j band inner g a b t₁ t₂)
    (q : P.IsPassage j band inner (fun t => g (-t)) (-b) (-a) (-s₁) (-s₂)) {t : ℝ}
    (ht : t ∈ Icc t₁ t₂) : t ∉ Icc s₂ s₁ := fun ht' => by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hne : ∀ {y : N} {J J' : Set ℝ}, y ∈ band '' (univ ×ˢ J) → y ∈ band '' (univ ×ˢ J') →
      ∃ u, u ∈ J ∧ u ∈ J' := by
    rintro _ J J' ⟨v, ⟨-, hv⟩, rfl⟩ ⟨w, ⟨-, hw⟩, e⟩
    exact ⟨v.2, hv, h.isEmbedding.injective e ▸ hw⟩
  have q₁ : g s₁ ∈ band '' (univ ×ˢ {1}) := by simpa using q.mem_first
  have q₂ : g s₂ ∈ band '' (univ ×ˢ {(j : ℝ)}) := by simpa using q.mem_last
  have qb : ∀ u ∈ Ioo s₂ s₁, g u ∈ band '' (univ ×ˢ Ioo 1 (j : ℝ)) := fun u hu => by
    simpa using q.mem_between (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  -- the upper end is after the passage
  have hs₁ : t₂ < s₁ := by
    by_contra! hle
    rcases (ht.1.trans ht'.2).eq_or_lt with e | h1
    · set u := (max a s₂ + t₁) / 2 with hudef
      have : max a s₂ < t₁ := max_lt p.lt₁ (by linarith [q.lt₂])
      have hu : u ∈ Ioo a t₁ :=
        ⟨by linarith [le_max_left a s₂], by linarith⟩
      obtain ⟨v, ⟨-, hv⟩, ev⟩ := qb u ⟨by linarith [le_max_right a s₂], by linarith⟩
      refine disjoint_left.1 h.disjoint_band (.inl (p.mem_inner u hu)) ⟨v, ⟨mem_univ _, ?_⟩, ev⟩
      exact Ioo_subset_Icc_self hv
    rcases hle.eq_or_lt with rfl | h2
    · obtain ⟨u, rfl : u = 1, hu : (1 : ℝ) = j⟩ := hne q₁ p.mem_last
      linarith
    · obtain ⟨u, rfl : u = 1, hu⟩ := hne q₁ (p.mem_between s₁ ⟨h1, h2⟩)
      exact lt_irrefl _ hu.1
  -- the lower end is its end
  rcases (ht'.1.trans ht.2).eq_or_lt with e | h2
  · obtain ⟨δ, hδ, hafter⟩ := p.exists_after
    set u := (t₂ + min (t₂ + δ) s₁) / 2 with hudef
    have := lt_min (show t₂ < t₂ + δ by linarith) hs₁
    obtain ⟨w, hw₁, hw₂ : (j : ℝ) < w⟩ := hne
      (qb u ⟨by linarith, by linarith [min_le_right (t₂ + δ) s₁]⟩)
      (hafter u ⟨by linarith, by linarith [min_le_left (t₂ + δ) s₁]⟩)
    exact lt_asymm hw₂ hw₁.2
  rcases lt_or_ge s₂ t₁ with h1 | h1
  · obtain ⟨u, hu, rfl : u = 1⟩ := hne (qb t₁ ⟨h1, by linarith [ht.1, ht.2]⟩) p.mem_first
    exact lt_irrefl _ hu.1
  rcases h1.eq_or_lt with e | h1
  · obtain ⟨u, rfl : u = 1, hu : (1 : ℝ) = j⟩ := hne p.mem_first (e ▸ q₂)
    linarith
  · obtain ⟨u, rfl : u = j, hu⟩ := hne q₂ (p.mem_between s₂ ⟨h1, h2⟩)
    exact lt_irrefl _ hu.2

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The passages from two filled points, run either way along one loop, have no common point. -/
theorem disjoint_of_ne {c : Set N} (hg : P.IsLevelLoop z r c g)
    (h : P.IsConcentric j band inner outer) (hj : 2 ≤ j)
    (p : P.IsPassage j band inner g a b t₁ t₂) (q : P.IsPassage j band inner g' a' b' s₁ s₂)
    (hg' : g' = g ∨ g' = fun t => g (-t)) (hne : g a ≠ g' a') :
    Disjoint (g '' Icc t₁ t₂) (g' '' Icc s₁ s₂) := by
  rw [disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  have hI : ∀ {g : ℝ → N} {a b t₁ t₂ u : ℝ}, P.IsPassage j band inner g a b t₁ t₂ →
      u ∈ Icc t₁ t₂ → u ∈ Ioo a b :=
    fun p hu => ⟨p.lt₁.trans_le hu.1, hu.2.trans_lt p.lt₃⟩
  rcases hg' with rfl | rfl
  · obtain ⟨n, rfl⟩ := hg.exists_int_of_eq e
    have p' := p.add_int hg n
    obtain ⟨rfl, -⟩ := segment_eq q.filled_left q.filled_right p'.filled_left p'.filled_right
      q.notMem_filled p'.notMem_filled (hI q ht') (hI p' ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact hne (by simpa using (hg.periodic.int_mul n a).symm)
  · obtain ⟨n, hn⟩ := hg.exists_int_of_eq e
    set t'' := t' + (n : ℝ)
    have q' := q.add_int hg.neg n
    have htt : -t'' = t := by simp only [t'']; linarith
    have hoff : ∀ u ∈ Ioo (-(b' + n)) (-(a' + n)), g u ∉ P.filled := fun u hu => by
      simpa using q'.notMem_filled (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨ha, hb⟩ := segment_eq (g := g) p.filled_left p.filled_right q'.filled_right
      q'.filled_left p.notMem_filled hoff (hI p ht)
      ⟨by linarith [(hI q ht').2], by linarith [(hI q ht').1]⟩
    have q'' : P.IsPassage j band inner (fun t => g (-t)) (-b) (-a) (- -(s₁ + n))
        (- -(s₂ + n)) := by
      rw [hb, ha, neg_neg, neg_neg, neg_neg, neg_neg]
      exact q'
    exact p.lt_of_neg h hj q'' ht ⟨by linarith [ht'.2], by linarith [ht'.1]⟩

end IsPassage

end Canon.Sutured.Piece

end
