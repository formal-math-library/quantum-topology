/-
Leaves crossing one vertical segment and the union of their lower sides.
-/
import Canon.Lemmas.Surface.FlatCover.Lines
import Canon.Lemmas.Surface.FlatCover.RegularPart
import Canon.Lemmas.Surface.FlatCover.SideOrder

/-!
# Stacks of leaves

Complete horizontal leaves through points `m s` of a vertical segment `m` on `[s₀, w]`, for `s` in
a set accumulating at `w`, have nested lower sides.  A regular frontier point of the union of
these sides is approached by the leaves at a constant distance along them from `m`.  So if the
leaf through `m w` is complete, all leaves below it lie in the union, and no end of a deck
transformation which moves that leaf lies between the stack and it.

* `Surface.FlatCover.IsLeafStack.exists_param`: the frontier lemma.
* `Surface.FlatCover.IsLeafStack.mem_iUnion_of_mem`: below a complete limit leaf the union is
  everything regular.
* `Surface.FlatCover.IsLeafStack.not_endsIn`: the squeeze.

-/

open Complex Filter Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X] {D : FlatCover G X}

namespace FlatCover

variable [T2Space X]

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Two complete leaves which meet two vertical segments run equally far between them. -/
theorem abs_eq_abs_of_quadrilateral (P : D.IsIrreducible) {l l' m v : ℝ → X}
    {b b' c c' x x' : ℝ} (hl : D.IsHSeg l univ) (hl' : D.IsHSeg l' univ)
    (hm : D.IsVSeg m (uIcc b b')) (hv : D.IsVSeg v (uIcc c c')) (hb : b ≠ b') (hc : c ≠ c')
    (h₁ : l 0 = m b) (h₂ : l' 0 = m b') (h₃ : l x = v c) (h₄ : l' x' = v c') (hx : x ≠ 0)
    (hx' : x' ≠ 0) : |x'| = |x| := by
  have sgn : ∀ y : ℝ, ∃ σ : ℤˣ, ((σ : ℤ) : ℝ) * |y| = y := fun y => by
    rcases le_or_gt 0 y with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_neg h]⟩
  have hmaps : ∀ (a a' : ℝ) (σ : ℤˣ), ((σ : ℤ) : ℝ) * |a' - a| = a' - a →
      MapsTo (fun u => ((σ : ℤ) : ℝ) * u + a) (Icc 0 |a' - a|) (uIcc a a') := by
    intro a a' σ hσ u hu
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
        neg_mul] at hσ ⊢
    · exact mem_uIcc.2 (Or.inl ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  obtain ⟨α, hα⟩ := sgn x
  obtain ⟨α', hα'⟩ := sgn x'
  obtain ⟨β, hβ⟩ := sgn (b' - b)
  obtain ⟨δ, hδ⟩ := sgn (c' - c)
  exact (exists_rectangle P (g := fun u => l (((α : ℤ) : ℝ) * u + 0))
    (g' := fun u => l' (((α' : ℤ) : ℝ) * u + 0)) (m := fun u => m (((β : ℤ) : ℝ) * u + b))
    (m' := fun u => v (((δ : ℤ) : ℝ) * u + c)) (abs_pos.2 hx) (abs_pos.2 (sub_ne_zero.2 hb.symm))
    (abs_pos.2 hx') (abs_pos.2 (sub_ne_zero.2 hc.symm)) (hl.comp_affine α 0 (mapsTo_univ _ _))
    (hv.comp_affine δ c (hmaps c c' δ hδ)) (hm.comp_affine β b (hmaps b b' β hβ))
    (hl'.comp_affine α' 0 (mapsTo_univ _ _)) (by simpa using h₁) (by simpa [hα] using h₃)
    (by simpa [hβ] using h₂.symm) (by simpa [hα', hδ] using h₄)).1

/-- Complete leaves `l s` through the points `m s`, `s ∈ S`, of a vertical segment on `[s₀, w]`,
with sides `U s` above and `V s` below, `S` accumulating at `w`. -/
structure IsLeafStack (D : FlatCover G X) (m : ℝ → X) (s₀ w : ℝ) (S : Set ℝ) (l : ℝ → ℝ → X)
    (U V : ℝ → Set X) : Prop where
  isVSeg : D.IsVSeg m (Icc s₀ w)
  subset : S ⊆ Ico s₀ w
  exists_gt : ∀ s < w, ∃ s' ∈ S, s < s'
  isHSeg : ∀ s ∈ S, D.IsHSeg (l s) univ
  apply_zero : ∀ s ∈ S, l s 0 = m s
  sides : ∀ s ∈ S, IsSidePair (range (l s)) (U s) (V s)
  below : ∀ s ∈ S, ∀ t ∈ Icc s₀ w, t < s → m t ∈ V s
  above : ∀ s ∈ S, ∀ t ∈ Icc s₀ w, s < t → m t ∈ U s

namespace IsLeafStack

variable {m : ℝ → X} {s₀ w : ℝ} {S : Set ℝ} {l : ℝ → ℝ → X} {U V : ℝ → Set X}

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- Different leaves of a stack are disjoint, and lie on the sides of one another. -/
theorem disjoint_and_subset (h : IsLeafStack D m s₀ w S l U V) {s s' : ℝ} (hs : s ∈ S)
    (hs' : s' ∈ S) (hlt : s < s') :
    Disjoint (range (l s)) (range (l s')) ∧ range (l s) ⊆ V s' ∧ range (l s') ⊆ U s ∧
      V s ⊆ V s' := by
  have hsI : s ∈ Icc s₀ w := Ico_subset_Icc_self (h.subset hs)
  have hsI' : s' ∈ Icc s₀ w := Ico_subset_Icc_self (h.subset hs')
  have hb := h.below s' hs' s hsI hlt
  have ha := h.above s hs s' hsI' hlt
  have hd : Disjoint (range (l s)) (range (l s')) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    have := (h.isHSeg s hs).range_eq (h.isHSeg s' hs') hne
    exact (h.sides s' hs').symm.notMem_of_mem_left hb (this ▸ ⟨0, h.apply_zero s hs⟩)
  have h1 : range (l s) ⊆ V s' := (h.sides s' hs').symm.subset_of_mem
    (isPreconnected_range (h.isHSeg s hs).continuous) hd ⟨0, h.apply_zero s hs⟩ hb
  have h2 : range (l s') ⊆ U s := (h.sides s hs).subset_of_mem
    (isPreconnected_range (h.isHSeg s' hs').continuous) hd.symm ⟨0, h.apply_zero s' hs'⟩ ha
  exact ⟨hd, h1, h2,
    subset_union_left.trans ((h.sides s hs).subset_of_subset (h.sides s' hs').symm h2 h1).1⟩

/-- **The frontier lemma.**  A regular point in the closure of the union of the lower sides, but
not in the union, is the limit of the points at one fixed distance from `m` along the leaves. -/
theorem exists_param (P : D.IsIrreducible) (h : IsLeafStack D m s₀ w S l U V) {z : X}
    (hz : ∀ q, D.point q ≠ some z) (hcl : z ∈ closure (⋃ s ∈ S, V s))
    (hnot : z ∉ ⋃ s ∈ S, V s) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ O ∈ 𝓝 z, ∃ s₁ < w, ∀ s ∈ S, s₁ < s →
      l s T ∈ O ∨ l s (-T) ∈ O ∨ l s 0 ∈ O := by
  classical
  have hzr : ∀ s ∈ S, z ∉ range (l s) := fun s hs hzl => by
    obtain ⟨s', hs', hlt⟩ := h.exists_gt s (h.subset hs).2
    exact hnot (mem_biUnion hs' ((h.disjoint_and_subset hs hs' hlt).2.1 hzl))
  have hzU : ∀ s ∈ S, z ∈ U s := fun s hs =>
    ((h.sides s hs).union_eq.symm ▸ hzr s hs : z ∈ U s ∪ V s).resolve_right fun hv =>
      hnot (mem_biUnion hs hv)
  -- a square at `z`
  obtain ⟨e, he, hze⟩ := D.exists_chart z hz
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hze))
  set Q : Set ℂ := {p | |p.re| < ρ / 2 ∧ |p.im| < ρ / 2} with hQ
  have hQo : IsOpen Q :=
    (isOpen_lt (f := fun p : ℂ => |p.re|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun p : ℂ => |p.im|) (by fun_prop) continuous_const)
  set F : ℂ → X := fun p => e.symm (((1 : ℤˣ) : ℤ) * p + e z) with hFdef
  have hF : IsNatural D.charts F Q := (D.isNatural_symm he).comp_affine 1 (e z) fun p hp => by
    refine hball ?_
    rw [Metric.mem_ball, Complex.dist_eq]
    simp only [Units.val_one, Int.cast_one, one_mul, add_sub_cancel_right]
    linarith [norm_le_abs_re_add_abs_im p, hp.1, hp.2]
  have hF0 : F 0 = z := by simp [F, e.left_inv hze]
  have h0Q : (0 : ℂ) ∈ Q := by simp [Q, half_pos hρ]
  have hFn : ∀ N ∈ 𝓝 (0 : ℂ), F '' N ∈ 𝓝 z := fun N hN => by
    rw [← hF0, ← D.map_nhds_eq hF hQo h0Q]
    exact image_mem_map hN
  obtain ⟨_, ⟨p, hp, rfl⟩, hpV⟩ := mem_closure_iff_nhds.1 hcl _ (hFn Q (hQo.mem_nhds h0Q))
  obtain ⟨s₁, hs₁, hps₁⟩ := mem_iUnion₂.1 hpV
  set J := Ioo (-(ρ / 2)) (ρ / 2) with hJ
  have hcross : D.IsVSeg (fun y => F ((((1 : ℤˣ) : ℤ) : ℂ) * (y * I) + 0)) J :=
    isVSeg_comp hF 1 0 fun y hy => by simpa [Q, J, half_pos hρ, abs_lt] using hy
  -- a leaf runs along the rows of the square
  have hrow : ∀ s ∈ S, ∀ q ∈ Q, F q ∈ range (l s) → F ((q.im : ℂ) * I) ∈ range (l s) := by
    intro s hs q hq ⟨t', ht'⟩
    have hh : D.IsHSeg (fun x : ℝ => F ((((1 : ℤˣ) : ℤ) : ℂ) * x + (q.im : ℂ) * I)) J :=
      isHSeg_comp hF 1 _ fun x hx => by
        simpa [Q, abs_lt] using And.intro (abs_lt.2 hx) hq.2
    obtain ⟨σ, hσ⟩ := (h.isHSeg s hs).exists_reparam hh isPreconnected_Ioo (t₀ := q.re)
      (abs_lt.1 hq.1) (u₀ := t') (by simp [ht', re_add_im])
    exact ⟨_, by simpa using (hσ (show (0 : ℝ) ∈ J from ⟨by linarith, half_pos hρ⟩)).symm⟩
  -- the height of the row of each late leaf
  have hheight : ∀ s : ℝ, ∃ y : ℝ, s ∈ S → s₁ ≤ s →
      y ∈ J ∧ F (y * I) ∈ range (l s) ∧ ∀ q ∈ Q, F q ∈ range (l s) → q.im = y := by
    intro s
    by_cases hs : s ∈ S ∧ s₁ ≤ s
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
    obtain ⟨hs, hle⟩ := hs
    have hpVs : F p ∈ V s := by
      rcases hle.eq_or_lt with rfl | hlt
      exacts [hps₁, (h.disjoint_and_subset hs₁ hs hlt).2.2.2 hps₁]
    have hconv : Convex ℝ Q := by
      have : Q = reLm ⁻¹' Ioo (-(ρ / 2)) (ρ / 2) ∩ imLm ⁻¹' Ioo (-(ρ / 2)) (ρ / 2) := by
        ext; simp [Q, abs_lt]
      rw [this]
      exact ((convex_Ioo _ _).linear_preimage reLm).inter ((convex_Ioo _ _).linear_preimage imLm)
    obtain ⟨q, hq, hqr⟩ : ∃ q ∈ Q, F q ∈ range (l s) := by
      by_contra hne
      simp only [not_exists, not_and] at hne
      have hsub := (h.sides s hs).symm.subset_of_mem
        (hconv.isPreconnected.image F hF.continuousOn)
        (disjoint_left.2 fun x ⟨q, hq, e⟩ hx => hne q hq (e ▸ hx)) (mem_image_of_mem F hp) hpVs
      exact disjoint_left.1 (h.sides s hs).disjoint (hzU s hs)
        (hsub ⟨0, h0Q, hF0⟩)
    refine ⟨q.im, fun _ _ => ⟨abs_lt.1 hq.2, hrow s hs q hq hqr, fun q' hq' hqr' => ?_⟩⟩
    obtain ⟨x, hx⟩ := hrow s hs q hq hqr
    obtain ⟨x', hx'⟩ := hrow s hs q' hq' hqr'
    exact (meet_unique P ordConnected_univ ordConnected_Ioo (h.isHSeg s hs) hcross (mem_univ x')
      (mem_univ x) (b := q'.im) (b' := q.im) (abs_lt.1 hq'.2) (abs_lt.1 hq.2)
      (by simpa using hx') (by simpa using hx)).2
  choose y hy using hheight
  choose! x hx using fun (s : ℝ) (hs : s ∈ S) (hle : s₁ ≤ s) => (hy s hs hle).2.1
  -- below the row of a leaf the square is on the upper side
  have hstrip : ∀ s ∈ S, s₁ ≤ s → ∀ q ∈ Q, |q.im| < |y s| → F q ∈ U s := by
    intro s hs hle q hq hlt
    have hconv : Convex ℝ {r : ℂ | r ∈ Q ∧ |r.im| < |y s|} := by
      have : {r : ℂ | r ∈ Q ∧ |r.im| < |y s|} =
          (reLm ⁻¹' Ioo (-(ρ / 2)) (ρ / 2) ∩ imLm ⁻¹' Ioo (-(ρ / 2)) (ρ / 2)) ∩
            imLm ⁻¹' Ioo (-|y s|) |y s| := by
        ext; simp [Q, abs_lt]
      rw [this]
      exact (((convex_Ioo _ _).linear_preimage reLm).inter
        ((convex_Ioo _ _).linear_preimage imLm)).inter ((convex_Ioo _ _).linear_preimage imLm)
    refine (h.sides s hs).subset_of_mem
      (hconv.isPreconnected.image F (hF.continuousOn.mono fun r hr => hr.1))
      (disjoint_left.2 ?_) ⟨0, ⟨h0Q, by simpa using (abs_nonneg q.im).trans_lt hlt⟩, hF0⟩
      (hzU s hs) ⟨q, ⟨hq, hlt⟩, rfl⟩
    rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩ hmem
    exact hr'.ne (by rw [(hy s hs hle).2.2 r hr hmem])
  have hmemQ : ∀ {t : ℝ}, t ∈ J → (t : ℂ) * I ∈ Q := fun {t} ht => by
    simpa [Q, J, half_pos hρ, abs_lt] using ht
  have hanti : ∀ s ∈ S, ∀ s' ∈ S, s₁ ≤ s → s < s' → |y s'| ≤ |y s| := by
    intro s hs s' hs' hle hlt
    by_contra hcon
    have hU' := hstrip s' hs' (hle.trans hlt.le) ((y s : ℂ) * I) (hmemQ (hy s hs hle).1)
      (by simpa using not_le.1 hcon)
    exact disjoint_left.1 (h.sides s' hs').disjoint hU'
      ((h.disjoint_and_subset hs hs' hlt).2.1 (hy s hs hle).2.1)
  have hsmall : ∀ ε > 0, ∃ s₂ ∈ S, s₁ ≤ s₂ ∧ |y s₂| < ε := by
    intro ε hε
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have hN : F '' {q ∈ Q | |q.im| < ε} ∈ 𝓝 z := hFn _
      ((hQo.inter (isOpen_lt (f := fun q : ℂ => |q.im|) (by fun_prop) continuous_const)).mem_nhds
        ⟨h0Q, by simpa using hε⟩)
    obtain ⟨_, ⟨q, hq, rfl⟩, hqV⟩ := mem_closure_iff_nhds.1 hcl _ hN
    obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.1 hqV
    obtain ⟨t, ht, hle, htV⟩ : ∃ t ∈ S, s₁ ≤ t ∧ F q ∈ V t := by
      rcases lt_or_ge s s₁ with hlt | hle
      exacts [⟨s₁, hs₁, le_rfl, (h.disjoint_and_subset hs hs₁ hlt).2.2.2 hqs⟩, ⟨s, hs, hle, hqs⟩]
    exact disjoint_left.1 (h.sides t ht).disjoint
      (hstrip t ht hle q hq.1 (hq.2.trans_le (hcon t ht hle))) htV
  -- the leaves run equally far from `m` to the square
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧
      ∀ s ∈ S, s₁ ≤ s → x s = T ∨ x s = -T ∨ x s = 0 := by
    by_cases hall : ∀ s ∈ S, s₁ ≤ s → x s = 0
    · exact ⟨0, le_rfl, fun s hs hle => Or.inr (Or.inr (hall s hs hle))⟩
    simp only [not_forall] at hall
    obtain ⟨a, ha, hla, hxa⟩ := hall
    refine ⟨|x a|, abs_nonneg _, fun s hs hle => ?_⟩
    by_cases hxs : x s = 0
    · exact Or.inr (Or.inr hxs)
    rcases eq_or_ne s a with rfl | hne
    · rcases abs_choice (x s) with e' | e' <;> [left; (right; left)] <;> linarith
    have hIcc : uIcc a s ⊆ Icc s₀ w :=
      uIcc_subset_Icc (Ico_subset_Icc_self (h.subset ha)) (Ico_subset_Icc_self (h.subset hs))
    have hyne : y a ≠ y s := fun e' => by
      rcases hne.lt_or_gt with hlt | hlt
      · exact disjoint_left.1 (h.disjoint_and_subset hs ha hlt).1 (hy s hs hle).2.1
          (e' ▸ (hy a ha hla).2.1)
      · exact disjoint_left.1 (h.disjoint_and_subset ha hs hlt).1 (hy a ha hla).2.1
          (e'.symm ▸ (hy s hs hle).2.1)
    have hJsub : uIcc (y a) (y s) ⊆ J :=
      ordConnected_Ioo.uIcc_subset (hy a ha hla).1 (hy s hs hle).1
    have habs := abs_eq_abs_of_quadrilateral P (h.isHSeg a ha) (h.isHSeg s hs)
      (h.isVSeg.mono hIcc) (hcross.mono hJsub) hne.symm hyne
      (h.apply_zero a ha) (h.apply_zero s hs) (by simpa using hx a ha hla)
      (by simpa using hx s hs hle) hxa hxs
    rcases abs_choice (x s) with e' | e' <;> [left; (right; left)] <;> linarith
  refine ⟨T, hT0, fun O hO => ?_⟩
  have hpre : F ⁻¹' O ∈ 𝓝 (0 : ℂ) :=
    (hF.continuousOn.continuousAt (hQo.mem_nhds h0Q)).preimage_mem_nhds (hF0.symm ▸ hO)
  obtain ⟨ε, hε, hball'⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨s₂, hs₂, hle₂, hy₂⟩ := hsmall ε hε
  refine ⟨s₂, (h.subset hs₂).2, fun s hs hlt => ?_⟩
  have hmem : F (y s * I) ∈ O := hball' (by
    simpa using (hanti s₂ hs₂ s hs hle₂ hlt).trans_lt hy₂)
  rw [← hx s hs (hle₂.trans hlt.le)] at hmem
  rcases hT s hs (hle₂.trans hlt.le) with e' | e' | e' <;> rw [e'] at hmem
  exacts [Or.inl hmem, Or.inr (Or.inl hmem), Or.inr (Or.inr hmem)]

variable {lw : ℝ → X} {Uw Vw : Set X}

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- A stack below a complete leaf lies below it. -/
theorem below_leaf (h : IsLeafStack D m s₀ w S l U V) (hlw : D.IsHSeg lw univ) (hw0 : lw 0 = m w)
    (hside : IsSidePair (range lw) Uw Vw) (hbelow : ∀ t ∈ Ico s₀ w, m t ∈ Vw) {s : ℝ}
    (hs : s ∈ S) : range (l s) ⊆ Vw ∧ range lw ⊆ U s ∧ V s ⊆ Vw := by
  have hsI := h.subset hs
  have hmw := h.above s hs w ⟨hsI.1.trans hsI.2.le, le_rfl⟩ hsI.2
  have hd : Disjoint (range (l s)) (range lw) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    exact (h.sides s hs).notMem_of_mem_left hmw
      (((h.isHSeg s hs).range_eq hlw hne).symm ▸ ⟨0, hw0⟩)
  have h1 : range (l s) ⊆ Vw :=
    hside.symm.subset_of_mem (isPreconnected_range (h.isHSeg s hs).continuous) hd
    ⟨0, h.apply_zero s hs⟩ (hbelow s hsI)
  have h2 : range lw ⊆ U s :=
    (h.sides s hs).subset_of_mem (isPreconnected_range hlw.continuous) hd.symm ⟨0, hw0⟩ hmw
  exact ⟨h1, h2,
    subset_union_left.trans ((h.sides s hs).subset_of_subset hside.symm h2 h1).1⟩

/-- **Below a complete limit leaf.**  The lower sides of the stack contain every regular point
below the leaf through `m w`. -/
theorem mem_iUnion_of_mem (P : D.IsIrreducible) (h : IsLeafStack D m s₀ w S l U V)
    (hlw : D.IsHSeg lw univ) (hw0 : lw 0 = m w) (hside : IsSidePair (range lw) Uw Vw)
    (hbelow : ∀ t ∈ Ico s₀ w, m t ∈ Vw) {x : X} (hx : x ∈ Vw) (hxr : ∀ q, D.point q ≠ some x) :
    x ∈ ⋃ s ∈ S, V s := by
  obtain ⟨a, ha, -⟩ := h.exists_gt (w - 1) (by linarith)
  obtain ⟨v, hv⟩ : (V a).Nonempty :=
    closure_nonempty_iff.1 ((h.sides a ha).nonempty.mono (h.sides a ha).subset_closure_right)
  refine mem_of_isClosed_in_regular hside.isPreconnected_right hside.isOpen_right
    (isOpen_biUnion fun s hs => (h.sides s hs).isOpen_right)
    ⟨v, (h.below_leaf hlw hw0 hside hbelow ha).2.2 hv, mem_biUnion ha hv⟩
    (fun z hz hzr hcl => ?_) hx hxr
  by_contra hnot
  obtain ⟨T, hT0, hT⟩ := h.exists_param P hzr hcl hnot
  obtain ⟨δ, hδ, F, hF, hFl⟩ := IsHSeg.exists_strip (show -T ≤ T by linarith)
    (hlw.mono (subset_univ _))
  set R : Set ℂ := {p | p.re ∈ Ioo (-T - δ) (T + δ) ∧ |p.im| < δ}
  have hws₀ : s₀ < w := (h.subset ha).1.trans_lt (h.subset ha).2
  -- near `m w` the segment is the vertical line of the strip
  obtain ⟨τ, hτ⟩ := exists_eqOn_comp_affine hF h.isVSeg (w := 0) (z := (w : ℂ) * I)
    (show (0 : ℂ) ∈ R by simp [R]; exact ⟨⟨by linarith, by linarith⟩, hδ⟩)
    (mem_image_of_mem _ ⟨hws₀.le, le_rfl⟩)
    (by simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero]
        rw [← hw0, ← hFl 0 ⟨by linarith, hT0⟩, ofReal_zero])
  set δ' := min (δ / 2) (w - s₀)
  have hδ' : 0 < δ' := lt_min (half_pos hδ) (sub_pos.2 hws₀)
  have hvert : ∀ t ∈ Icc (w - δ') w,
      m t = F (((((τ : ℤ) : ℝ) * (t - w) : ℝ) : ℂ) * I) := by
    intro t ht
    have := hτ ((fun u : ℝ => (u : ℂ) * I) '' Icc (w - δ') w)
      (image_mono (Icc_subset_Icc (by linarith [min_le_right (δ / 2) (w - s₀)]) le_rfl))
      (isPreconnected_Icc.image _ (by fun_prop)) (mem_image_of_mem _ ⟨by linarith, le_rfl⟩)
      (forall_mem_image.2 fun u hu => by
        rcases Int.units_eq_one_or τ with rfl | rfl <;>
          simp [R] <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;> rw [abs_lt] <;>
          constructor <;> linarith [hu.1, hu.2, min_le_left (δ / 2) (w - s₀)])
      (mem_image_of_mem _ ht)
    simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero] at this
    rw [this]
    congr 1
    push_cast
    ring
  -- along the strip the leaves converge to the leaf through `m w`
  let η : ℝ → ℝ := fun s => ((τ : ℤ) : ℝ) * (s - w)
  have hpar : ∀ s ∈ S, w - δ' < s → ∀ r ∈ ({T, -T, 0} : Set ℝ),
      ∃ r' ∈ ({T, -T, 0} : Set ℝ), l s r = F (r' + (η s : ℂ) * I) := by
    intro s hs hlt r hr
    have hlt' := (h.subset hs).2
    have hη : |η s| < δ := by
      rcases Int.units_eq_one_or τ with rfl | rfl <;> simp [η, abs_lt] <;>
        constructor <;> linarith [min_le_left (δ / 2) (w - s₀)]
    have hrT : -T ≤ r ∧ r ≤ T := by
      rcases hr with rfl | rfl | rfl <;> constructor <;> linarith
    have hh : D.IsHSeg (fun u : ℝ => F ((((1 : ℤˣ) : ℤ) : ℂ) * u + (η s : ℂ) * I))
        (Ioo (-T - δ) (T + δ)) :=
      isHSeg_comp hF 1 _ fun u hu => by simpa [R] using ⟨hu, hη⟩
    obtain ⟨σ, hσ⟩ := (h.isHSeg s hs).exists_reparam hh isPreconnected_Ioo (t₀ := 0)
      ⟨by linarith, by linarith⟩ (u₀ := 0)
      (by simp [h.apply_zero s hs, hvert s ⟨hlt.le, hlt'.le⟩, η])
    rcases Int.units_eq_one_or σ with rfl | rfl
    · refine ⟨r, hr, ?_⟩
      simpa using (hσ (show r ∈ Ioo (-T - δ) (T + δ) from ⟨by linarith, by linarith⟩)).symm
    · refine ⟨-r, by rcases hr with rfl | rfl | rfl <;> simp, ?_⟩
      simpa using (hσ (show -r ∈ Ioo (-T - δ) (T + δ) from ⟨by linarith, by linarith⟩)).symm
  have key : ∀ r' ∈ ({T, -T, 0} : Set ℝ), ∃ O ∈ 𝓝 z, ∀ᶠ s in 𝓝 w,
      F (r' + (η s : ℂ) * I) ∉ O := by
    intro r' hr'
    have hr : -T ≤ r' ∧ r' ≤ T := by
      rcases hr' with rfl | rfl | rfl <;> constructor <;> linarith
    have hne : z ≠ F r' := fun e' =>
      hside.symm.notMem_of_mem_left hz ⟨r', (e'.trans (hFl r' hr)).symm⟩
    obtain ⟨A, B, hA, hB, hzA, hB', hAB⟩ := t2_separation hne
    refine ⟨A, hA.mem_nhds hzA, ?_⟩
    have hRo : IsOpen R := (isOpen_Ioo.preimage continuous_re).inter
      (isOpen_lt (f := fun p : ℂ => |p.im|) (by fun_prop) continuous_const)
    have hlim : Tendsto (fun s => F (r' + (η s : ℂ) * I)) (𝓝 w) (𝓝 (F r')) :=
      (hF.continuousOn.continuousAt (hRo.mem_nhds (by
        simpa [R] using ⟨⟨by linarith, by linarith⟩, hδ⟩))).tendsto.comp
        (Continuous.tendsto' (by fun_prop) _ _ (by simp [η]))
    exact (hlim.eventually (hB.mem_nhds hB')).mono fun s hs hsA => disjoint_left.1 hAB hsA hs
  obtain ⟨O₁, hO₁, e₁⟩ := key T (by simp)
  obtain ⟨O₂, hO₂, e₂⟩ := key (-T) (by simp)
  obtain ⟨O₃, hO₃, e₃⟩ := key 0 (by simp)
  obtain ⟨s₁, hs₁, hs₁T⟩ := hT _ (inter_mem hO₁ (inter_mem hO₂ hO₃))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (e₁.and (e₂.and e₃))
  obtain ⟨s, hs, hlt⟩ := h.exists_gt (max (max s₁ (w - δ')) (w - ε))
    (max_lt (max_lt hs₁ (by linarith)) (by linarith))
  simp only [max_lt_iff] at hlt
  obtain ⟨n₁, n₂, n₃⟩ := hεsub (show s ∈ Metric.ball w ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(h.subset hs).2])
  have hbad : ∀ r ∈ ({T, -T, 0} : Set ℝ), l s r ∉ O₁ ∩ (O₂ ∩ O₃) := fun r hr hmem => by
    obtain ⟨r', hr', e'⟩ := hpar s hs hlt.1.2 r hr
    rw [e'] at hmem
    rcases hr' with rfl | rfl | rfl
    exacts [n₁ hmem.1, n₂ hmem.2.1, n₃ hmem.2.2]
  rcases hs₁T s hs hlt.1.1 with e' | e' | e'
  exacts [hbad T (by simp) e', hbad (-T) (by simp) e', hbad 0 (by simp) e']

/-- **Squeeze.**  No end of a deck transformation other than the identity lies between the
leaves of a stack and the complete leaf through `m w`. -/
theorem not_endsIn [ContinuousConstSMul G X] (P : D.IsIrreducible)
    (h : IsLeafStack D m s₀ w S l U V)
    (hlw : D.IsHSeg lw univ) (hw0 : lw 0 = m w) (hside : IsSidePair (range lw) Uw Vw)
    (hbelow : ∀ t ∈ Ico s₀ w, m t ∈ Vw) {γ : G} (hγ : γ ≠ 1) (y : X) :
    ¬ ∀ s ∈ S, EndsIn γ y (U s ∩ Vw) := by
  intro hall
  obtain ⟨a, ha, -⟩ := h.exists_gt (w - 1) (by linarith)
  have : Nonempty S := ⟨⟨a, ha⟩⟩
  have : NoMaxOrder S := ⟨fun s =>
    let ⟨s', hs', hlt⟩ := h.exists_gt s (h.subset s.2).2
    ⟨⟨s', hs'⟩, hlt⟩⟩
  refine not_endsIn_squeeze (ι := S) (𝓛 := {M | ∃ k, D.IsHSeg k univ ∧ range k = M}) ?_ ?_
    (L := fun s => range (l s)) (U := fun s => U s) (V := fun s => V s)
    (fun s => ⟨⟨l s, h.isHSeg s s.2, rfl⟩, h.sides s s.2⟩) ⟨⟨lw, hlw, rfl⟩, hside⟩
    (fun i j hij => ⟨(h.disjoint_and_subset i.2 j.2 hij).2.1,
      (h.disjoint_and_subset i.2 j.2 hij).2.2.1⟩)
    (fun i => ⟨(h.below_leaf hlw hw0 hside hbelow i.2).1,
      (h.below_leaf hlw hw0 hside hbelow i.2).2.1⟩) ?_
    ((P.noInvariantLeaf lw hlw).2 γ hγ) fun s => hall s s.2
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ hne
    rw [Function.onFun, id, id, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    exact fun hn => hne (hk.range_eq hk' hn)
  · rintro g _ ⟨k, hk, rfl⟩
    exact ⟨fun t => g • k t, D.natural_smul hk g, by rw [← range_comp]; rfl⟩
  · rintro _ ⟨k, hk, rfl⟩ p ⟨⟨t, rfl⟩, hp⟩
    obtain ⟨s, hs, hV⟩ := mem_iUnion₂.1 (h.mem_iUnion_of_mem P hlw hw0 hside hbelow hp
      (IsHSeg.point_ne hk (mem_univ t)))
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hV⟩

end IsLeafStack

end FlatCover

end Surface
