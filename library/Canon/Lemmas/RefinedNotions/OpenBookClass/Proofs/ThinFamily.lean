/-
Thin circles of discs of the tunnels of a book in general position.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.ArcAngles
import Canon.Lemmas.RefinedNotions.OpenBookClass.BesideStrip
import Canon.Lemmas.RefinedNotions.OpenBookClass.Exits
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BottomComplement
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinCircles
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DiscFamily

/-!
# Thin circles in general position

Thin circles of discs of the tunnels of a book are moved into general position.  Over the page each
of them still is one arc, from whose halves exits lead to a given point, and below the page they do
not separate the surface.

## Main definitions

* `RefinedNotions.OpenBookClass.IsThinFamily F V T h x w t τ P r`: circles `V` with arcs `P` over the
  page about the angles `t`, ranks `r` of their halves and exits to the point `w`.

## Main results

* `RefinedNotions.OpenBookClass.ThinCircles.exists_isThinFamily`: thin circles yield such a family.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open FarFloer.LensSpace
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open Isotopy (bandDeriv)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- An isotopy that fixes the zeros of a function keeps its signs. -/
theorem sign_apply_isotopy {S : Type*} [TopologicalSpace S] {e : unitInterval → S ≃ₜ S}
    (he : Continuous fun p : unitInterval × S => e p.1 p.2) (he0 : ∀ p, e 0 p = p) {f : S → ℝ}
    (hf : Continuous f) (hfix : ∀ t p, f p = 0 → e t p = p) (p : S) :
    SignType.sign (f (e 1 p)) = SignType.sign (f p) := by
  by_cases h0 : f p = 0
  · rw [hfix 1 p h0]
  have hne : ∀ t, f (e t p) ≠ 0 := fun t ht => h0 (by rwa [← (e t).injective (hfix t _ ht)])
  have hc : Continuous fun t => SignType.sign (f (e t p)) := continuous_iff_continuousAt.2 fun t =>
    (continuousAt_sign_of_ne_zero (hne t)).comp (f := fun t => f (e t p))
      (hf.comp (he.comp (Continuous.prodMk_left p))).continuousAt
  have h1 := PreconnectedSpace.constant inferInstance hc (x := 1) (y := 0)
  rwa [he0] at h1

/-- The points with an angle over the page. -/
theorem pageAngle_mem_Ioo_iff {M : Type*} {θ : M → ℂ} {p : M} :
    pageAngle θ p ∈ Ioo 0 π ↔ (θ p).im < 0 := by
  have h1 := Complex.arg_le_pi (-θ p)
  have h2 : 0 ≤ Complex.arg (-θ p) ↔ (θ p).im ≤ 0 := by
    rw [Complex.arg_nonneg_iff, Complex.neg_im, neg_nonneg]
  have h3 := Complex.arg_eq_zero_iff (z := -θ p)
  have h4 := Complex.arg_eq_pi_iff (z := -θ p)
  rw [Complex.neg_re, Complex.neg_im, neg_eq_zero] at h3 h4
  refine ⟨fun h => (h2.1 h.1.le).lt_of_ne fun h0 => ?_, fun h =>
    ⟨(h2.2 h.le).lt_of_ne fun h0 => h.ne (h3.1 h0.symm).2, h1.lt_of_ne fun h0 => h.ne (h4.1 h0).2⟩⟩
  rcases le_or_gt 0 (-(θ p).re) with h5 | h5
  · exact h.1.ne' (h3.2 ⟨h5, h0⟩)
  · exact h.2.ne (h4.2 ⟨h5, h0⟩)

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- The circles `V` bound discs of the tube with tunnels and are in general position.  Each of them
but the last has an open arc `P j` over the page and lies below the page else.  An exit leads from
each half of the arc to the point `w`, in the order of the ranks `r`. -/
structure IsThinFamily (F : WindingFrame B.Surface (B.number + 1))
    (V : Fin (B.number + 1) → Circle → B.Surface) (T : Fin B.number → ℝ × ℝ → B.Surface)
    (h x : Fin B.number → ℝ) (w : B.Surface) (t τ : Fin (B.number + 1) → ℝ)
    (P : Fin (B.number + 1) → Set ℝ) (r : Fin (B.number + 1) → SignType → ℝ) : Prop
    extends IsDiscFamily F V T h x where
  isPreconnected_bottom :
    IsPreconnected ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0} \ circleSet V)
  notMem_core : ∀ (i : Fin B.number) j k, ∀ p ∈ range (V i.castSucc), p ∈ range (F.lower j) →
    p ∉ range (F.core k)
  ordConnected : ∀ l, (P l).OrdConnected
  subset_Ioo : ∀ l, P l ⊆ Ioo (τ l) (τ l + 2 * π)
  mem : ∀ l, t l ∈ P l
  isOpen : ∀ j : Fin B.number, IsOpen (P j.castSucc)
  notMem_lower : ∀ l i, V l (Circle.exp (τ l)) ∉ range (F.lower i)
  apply_middle : ∀ j : Fin B.number, V j.castSucc (Circle.exp (t j.castSucc)) = T j (1 / 2, 0)
  mem_iff_angle : ∀ j : Fin B.number, ∀ θ ∈ Ico (τ j.castSucc) (τ j.castSucc + 2 * π),
    θ ∈ P j.castSucc ↔ pageAngle ρ (B.inclusion (V j.castSucc (Circle.exp θ))) ∈ Ioo 0 π
  mem_last : ∀ j : Fin B.number, ∀ θ ∈ closure (P j.castSucc), θ ∉ P j.castSucc →
    V j.castSucc (Circle.exp θ) ∈ range (F.lower (Fin.last B.number))
  angle_bottom : ∀ j : Fin B.number,
    pageAngle ρ (B.inclusion (V j.castSucc (Circle.exp (τ j.castSucc)))) ∈ Ioo (-B.angle) 0
  last : τ (Fin.last B.number) = F.s₀ ∧ t (Fin.last B.number) = 2 * π ∧
    P (Fin.last B.number) = {2 * π}
  exists_exit : ∀ j, ∀ θ ∈ P j, θ ≠ t j →
    ∃ C, IsExit F.lower V t P r w j (SignType.sign (θ - t j)) C

variable {V : Fin (B.number + 1) → Circle → B.Surface} {T : Fin B.number → ℝ × ℝ → B.Surface}
  {h x : Fin B.number → ℝ} {w : B.Surface}

/-- The circles meet the lower ones in finitely many points. -/
theorem finite_preimage_lower (H : IsDiscFamily F V T h x) (j : Fin B.number) :
    (V j.castSucc ⁻¹' ⋃ i, range (F.lower i)).Finite := by
  have h1 : ∀ {c : Circle → B.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      CurveFamily.IsCurveFamily fun _ : Fin 1 => c := fun hc =>
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hc) fun i k hik =>
      absurd (Subsingleton.elim i k) hik
  refine (finite_iUnion fun i => (finite_crossings (h1 (H.isSmoothEmbedding j.castSucc))
    (h1 (F.lower_isSmoothEmbedding i)) (fun _ _ s t => H.crosses_lower j i s t) 0 0).image
      Prod.fst).subset fun u hu => ?_
  obtain ⟨i, v, hv⟩ := mem_iUnion.1 hu
  exact mem_iUnion.2 ⟨i, (u, v), hv.symm, rfl⟩

/-- **The exit of a half** is joined to its start beside the middle point by a small wedge between
the circle and the lower one. -/
theorem exists_isExit (H : IsDiscFamily F V T h x) {t : Fin (B.number + 1) → ℝ}
    {P : Fin (B.number + 1) → Set ℝ} {r : Fin (B.number + 1) → SignType → ℝ} {j : Fin B.number}
    (ht : V j.castSucc (Circle.exp (t j.castSucc)) = T j (1 / 2, 0))
    (htP : ∀ᶠ θ in 𝓝 (t j.castSucc), θ ∈ P j.castSucc)
    {s : SignType} (hs : s ≠ 0) {a : ℝ}
    (ha : ∀ᶠ q in 𝓝 (1 / 2 : ℝ), ∀ e ∈ P j.castSucc, SignType.sign (e - t j.castSucc) = s →
      V j.castSucc (Circle.exp e) = T j (q, 0) → 0 < a * (q - 1 / 2))
    {C : Set B.Surface} (hC : IsPreconnected C) (hwC : w ∈ C)
    (hCL : ∀ i, ∀ p ∈ range (F.lower i), p ∉ C)
    (hCr : ∀ l, ∀ θ ∈ P l, V l (Circle.exp θ) ∈ C →
      r j.castSucc s < r l (SignType.sign (θ - t l)))
    (hCs : ∀ U ∈ 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ∃ p ∈ U, 0 < a * p.2 ∧ a * p.2 < a * (2 * p.1 - 1) ∧
      T j p ∈ C) :
    ∃ C, IsExit F.lower V t P r w j.castSucc s C := by
  have := X.t2Space
  -- the strip near the middle point
  obtain ⟨Φ, hΦ0, hΦ⟩ := id (H.isLocalDiffeomorphAt j)
  have hTc : ContinuousAt (T j) (1 / 2, 0) := (H.isLocalDiffeomorphAt j).contMDiffAt.continuousAt
  have h1 : ∀ l, l ≠ j.castSucc → ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T j p ∉ range (V l) :=
    fun l hl => hTc ((isCompact_range (H.isSmoothEmbedding l).contMDiff.continuous).isClosed
      |>.isOpen_compl.mem_nhds (disjoint_right.1 (H.disjoint hl)
        ((H.strip_iff j).self_of_nhds.2 rfl)))
  have h2 : ∀ i, i ≠ j.castSucc → ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T j p ∉ range (F.lower i) :=
    fun i hi => hTc ((isCompact_range (F.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed
      |>.isOpen_compl.mem_nhds (disjoint_right.1 (F.lower_disjoint hi)
        ((H.strip_lower_iff j).self_of_nhds.2 (by norm_num))))
  obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff_ball.1
    ((Φ.open_source.eventually_mem hΦ0).and (((H.strip_iff j).and (H.strip_lower_iff j)).and
      ((eventually_all.2 fun l => eventually_imp_distrib_left.2 (h1 l)).and
        (eventually_all.2 fun i => eventually_imp_distrib_left.2 (h2 i)))))
  obtain ⟨U, hUe⟩ : ∃ U, U = Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) ε := ⟨_, rfl⟩
  rw [← hUe] at hU
  have hUo : IsOpen U := hUe ▸ Metric.isOpen_ball
  have hU0 : U ∈ 𝓝 ((1 / 2 : ℝ), (0 : ℝ)) := hUe ▸ Metric.ball_mem_nhds _ hε
  have hVU : ∀ p ∈ U, ∀ l, T j p ∈ range (V l) → p.2 = 0 := fun p hp l hl => by
    obtain rfl : l = j.castSucc := by_contra fun hlj => (hU p hp).2.2.1 l hlj hl
    exact (hU p hp).2.1.1.1 hl
  have hLU : ∀ p ∈ U, ∀ i, T j p ∈ range (F.lower i) → p.2 = 2 * p.1 - 1 := fun p hp i hi => by
    obtain rfl : i = j.castSucc := by_contra fun hij => (hU p hp).2.2.2 i hij hi
    exact (hU p hp).2.1.2.1 hi
  -- the wedge
  obtain ⟨D, hD⟩ : ∃ D, D = {p : ℝ × ℝ | p ∈ U ∧ 0 < a * p.2 ∧ a * p.2 < a * (2 * p.1 - 1)} :=
    ⟨_, rfl⟩
  have hDc : IsPreconnected (T j '' D) := by
    refine (Convex.isPreconnected ?_).image _
      ((Φ.contMDiffOn.continuousOn.congr hΦ).mono fun p hp => (hU p (hD.subset hp).1).1)
    rw [hD, hUe]
    intro p hp q hq b c hb hc hbc
    have h4 := convex_Ioi (𝕜 := ℝ) (0 : ℝ) hp.2.1 hq.2.1 hb hc hbc
    have h5 := convex_Ioi (𝕜 := ℝ) (0 : ℝ) (sub_pos.2 hp.2.2) (sub_pos.2 hq.2.2) hb hc hbc
    simp only [smul_eq_mul, mem_Ioi] at h4 h5
    refine ⟨convex_ball _ _ hp.1 hq.1 hb hc hbc, ?_, ?_⟩
    · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
      linarith
    · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
      simp only [smul_eq_mul]
      linear_combination h5 - a * hbc
  have hDC : IsPreconnected (C ∪ T j '' D) := by
    obtain ⟨p, hpU, hp, hp', hpC⟩ := hCs U hU0
    exact hC.union' ⟨_, hpC, mem_image_of_mem _ (hD.superset ⟨hpU, hp, hp'⟩)⟩ hDc
  -- the start
  have h6 : ∀ᶠ q in 𝓝 (1 / 2 : ℝ), (q, (0 : ℝ)) ∈ U :=
    (Continuous.prodMk_left (0 : ℝ)).continuousAt.preimage_mem_nhds hU0
  obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff_ball.1 (htP.and (eventually_nhdsWithin_iff.1
    (eventually_sidePoint_eq_strip (H.isSmoothEmbedding j.castSucc) (H.isLocalDiffeomorphAt j)
      (H.signedArea_pos j) (H.strip_iff j) ht (h6.and ha))))
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = t j.castSucc + s * (δ / 2) := ⟨_, rfl⟩
  have hes : SignType.sign (e - t j.castSucc) = s := by
    rw [he, add_sub_cancel_left, sign_mul, sign_pos (half_pos hδ), mul_one]
    cases s <;> simp
  have heb : ∀ θ ∈ uIcc (t j.castSucc) e, θ ∈ Metric.ball (t j.castSucc) δ := fun θ hθ => by
    have h7 : |(s : ℝ)| ≤ 1 := by cases s <;> simp
    rw [mem_ball_iff_norm, Real.norm_eq_abs]
    refine (abs_sub_left_of_mem_uIcc hθ).trans_lt ?_
    rw [he, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hδ)]
    exact (mul_le_of_le_one_left (half_pos hδ).le h7).trans_lt (half_lt_self hδ)
  have hne : e ≠ t j.castSucc := fun h => hs (by rw [← hes, h, sub_self, sign_zero])
  obtain ⟨heP, hq⟩ := hδe e (heb e right_mem_uIcc)
  obtain ⟨q, ⟨hqU, hqa⟩, -, hqe, hq⟩ := hq hne
  have hq0 := hqa e heP hes hqe
  refine ⟨_, hDC, Or.inl hwC, ?_, ⟨e, hes, fun θ hθ hθt i hi => ?_, ?_⟩, fun l θ hθ hm => ?_⟩
  · rintro _ (hp | ⟨p, hp, rfl⟩) i hi
    · exact hCL i _ hi hp
    · rw [hD] at hp
      exact hp.2.2.ne (by rw [hLU p hp.1 i hi])
  · obtain ⟨q', ⟨hq'U, -⟩, hq', hq'e, -⟩ := (hδe θ (heb θ hθ)).2 hθt
    rw [hq'e] at hi
    exact hq' (by linarith [hLU _ hq'U i hi])
  · have h8 : ∀ᶠ p in 𝓝 (q, (0 : ℝ)), p ∈ U ∧ a * p.2 < a * (2 * p.1 - 1) :=
      (hUo.eventually_mem hqU).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
        simp only
        linarith))
    refine (hq _ h8).frequently.mono fun ε' ⟨p, ⟨hpU, hp⟩, hp0, hpe⟩ => Or.inr ⟨p, ?_, ?_⟩
    · rw [hD]
      refine ⟨hpU, ?_, hp⟩
      have h9 := mul_pos hq0 hp0
      refine pos_of_mul_pos_left (b := (q - 1 / 2) ^ 2) ?_ (sq_nonneg _)
      linarith
    · rw [← hpe, hes]
  · rcases hm with hm | ⟨p, hp, hpV⟩
    · exact hCr l θ hθ hm
    · rw [hD] at hp
      have h7 := hp.2.1
      rw [hVU p hp.1 l ⟨_, hpV.symm⟩, mul_zero] at h7
      exact absurd h7 (lt_irrefl 0)

/-- **Thin circles in general position.** -/
theorem ThinCircles.exists_isThinFamily (Θ : ThinCircles F w) (hF : B.IsFrame F) :
    ∃ V T h x t τ P r, IsThinFamily F V T h x w t τ P r := by
  have := X.t2Space
  have hπ := Real.pi_pos
  have hs₀ := hF.s₀_eq ▸ B.isUpperBands.angle_mem
  obtain ⟨e, W, he, he0, hfix, hband, hmid, hW, hWs, H, hl, hc⟩ :=
    Θ.isDoubledFamily.exists_smooth_fixing hF Θ.isEmbedding Θ.isClosed_fixedSet Θ.finite_inter
      subset_rfl fun p hp => Θ.exists_chart p hp.1 hp.2
  obtain ⟨V, hV, hVl⟩ : ∃ V : Fin (B.number + 1) → Circle → B.Surface,
      (∀ j : Fin B.number, V j.castSucc = W j) ∧
        V (Fin.last B.number) = graphCircle (F.band F.μ) fun _ => 1 / 64 :=
    ⟨Fin.snoc W _, fun j => Fin.snoc_castSucc .., Fin.snoc_last ..⟩
  obtain rfl : (fun j => V j.castSucc) = W := funext hV
  have HD := H.isDiscFamily hF hWs hVl hl hc
  have hVexp : ∀ s, V (Fin.last B.number) (Circle.exp s) = F.band F.μ (s, 1 / 64) := fun s => by
    rw [hVl]
    exact Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s
  -- the isotopy keeps the sides of the page
  have hfix0 : ∀ t p, (ρ (B.inclusion p)).im = 0 → e t p = p := fun t p hp => by
    refine hfix t p (Or.inl (Θ.mem_fixedSet p ?_))
    rcases le_or_gt 0 (ρ (B.inclusion p)).re with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl ((hF.mem_last_iff p).2 ((B.angle_eq_neg_one_iff h0.le).2 hp)))
  have hsign := sign_apply_isotopy he he0 (Complex.continuous_im.comp B.continuous_angle) hfix0
  have hneg : ∀ p, (ρ (B.inclusion (e 1 p))).im < 0 ↔ (ρ (B.inclusion p)).im < 0 := fun p => by
    rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff]
    exact (hsign p).congr_left
  -- the arcs over the page
  have hre : ∀ j, ∀ p ∈ range (Θ.circle j), (ρ (B.inclusion p)).re < 0 := by
    rintro j _ ⟨u, rfl⟩
    exact Θ.re_neg j u
  have harc : ∀ j, ∀ y ∈ Icc (-3 : ℝ) 3, (ρ (B.inclusion (Θ.arc j y))).im ≤ 0 := fun j y hy => by
    rcases (abs_le.2 hy).lt_or_eq with h | h
    · exact (Θ.im_arc_neg j y (abs_lt.1 h)).le
    · exact (Θ.im_arc_end j y h).le
  have harc' : ∀ j, ∀ p ∈ range (Θ.circle j),
      (p ∈ Θ.arc j '' Ioo (-3) 3 ↔ (ρ (B.inclusion p)).im < 0) := fun j p hp => by
    refine ⟨fun ⟨y, hy, h⟩ => h ▸ Θ.im_arc_neg j y hy, fun h => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Θ.mem_arc j p hp h.le
    exact ⟨y, abs_lt.1 ((abs_le.2 hy).lt_of_ne fun h' => h.ne (Θ.im_arc_end j y h')), rfl⟩
  have hne : ∀ j, ¬range (V j.castSucc) ⊆ (fun y => e 1 (Θ.arc j y)) '' Icc (-3) 3 := fun j h => by
    have h1 := Θ.arc_mem j 0 (by norm_num)
    obtain ⟨q, hq, -⟩ := B.exists_eq_mirror (hre j _ h1).le
    obtain ⟨y, hy, hy'⟩ := h ((hW j).superset (mem_image_of_mem _ (Θ.mirror_mem j _ h1 q hq)))
    have h2 := harc j y hy
    rw [(e 1).injective hy', hq, B.angle_mirror, Complex.conj_im, neg_nonpos] at h2
    exact h2.not_gt (Θ.im_arc_neg j 0 (by norm_num))
  choose t τ P κ hPo hPτ htP hVt hτZ hτγ hPγ hκ hκs using fun j =>
    exists_arcAngles (HD.isSmoothEmbedding j.castSucc).isEmbedding
      (γ := fun y => e 1 (Θ.arc j y)) (l := -3) (r := 3) (c := 1 / 8)
      ((e 1).continuous.comp_continuousOn (Θ.continuousOn_arc j))
      ((e 1).injective.comp_injOn (Θ.injOn_arc j)) (by norm_num)
      (by
        rintro _ ⟨y, hy, rfl⟩
        exact (hW j).superset (mem_image_of_mem _ (Θ.arc_mem j y hy)))
      (hne j) (finite_preimage_lower HD j)
  have hpre : ∀ j θ, ∃ p ∈ range (Θ.circle j), e 1 p = V j.castSucc (Circle.exp θ) := fun j θ =>
    (hW j).subset (mem_range_self _)
  have hPim : ∀ j, ∀ θ ∈ Ico (τ j) (τ j + 2 * π),
      θ ∈ P j ↔ (ρ (B.inclusion (V j.castSucc (Circle.exp θ)))).im < 0 := fun j θ hθ => by
    obtain ⟨p, hp, hpe⟩ := hpre j θ
    rw [hPγ j θ hθ, ← hpe, hneg, ← harc' j p hp, ← image_image (e 1) (Θ.arc j),
      (e 1).injective.mem_set_image]
  have hτim : ∀ j, 0 < (ρ (B.inclusion (V j.castSucc (Circle.exp (τ j))))).im := fun j => by
    obtain ⟨p, hp, hpe⟩ := hpre j (τ j)
    have h1 := hτγ j
    rw [← hpe, ← image_image (e 1) (Θ.arc j), (e 1).injective.mem_set_image] at h1
    have h2 : 0 < (ρ (B.inclusion p)).im := not_le.1 fun h => h1 (Θ.mem_arc j p hp h)
    rw [← hpe, ← sign_eq_one_iff]
    exact (hsign p).trans (sign_pos h2)
  have hVc : ∀ j : Fin B.number, Continuous fun θ : ℝ =>
      (ρ (B.inclusion (V j.castSucc (Circle.exp θ)))).im := fun j =>
    Complex.continuous_im.comp (B.continuous_angle.comp
      ((HD.isSmoothEmbedding j.castSucc).contMDiff.continuous.comp Circle.exp.continuous))
  have hPopen : ∀ j, IsOpen (P j) := fun j => by
    convert isOpen_Ioo.inter (isOpen_lt (hVc j) continuous_const) using 1
    ext θ
    exact ⟨fun h => ⟨hPτ j h, (hPim j θ (Ioo_subset_Ico_self (hPτ j h))).1 h⟩, fun h =>
      (hPim j θ (Ioo_subset_Ico_self h.1)).2 h.2⟩
  -- the families with the last circle
  obtain ⟨t', ht', ht'l⟩ : ∃ t' : Fin (B.number + 1) → ℝ,
      (∀ j : Fin B.number, t' j.castSucc = t j) ∧ t' (Fin.last _) = 2 * π :=
    ⟨Fin.snoc t _, fun j => Fin.snoc_castSucc .., Fin.snoc_last ..⟩
  obtain ⟨τ', hτ', hτ'l⟩ : ∃ τ' : Fin (B.number + 1) → ℝ,
      (∀ j : Fin B.number, τ' j.castSucc = τ j) ∧ τ' (Fin.last _) = F.s₀ :=
    ⟨Fin.snoc τ _, fun j => Fin.snoc_castSucc .., Fin.snoc_last ..⟩
  obtain ⟨P', hP', hP'l⟩ : ∃ P' : Fin (B.number + 1) → Set ℝ,
      (∀ j : Fin B.number, P' j.castSucc = P j) ∧ P' (Fin.last _) = {2 * π} :=
    ⟨Fin.snoc P _, fun j => Fin.snoc_castSucc .., Fin.snoc_last ..⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin (B.number + 1) → SignType → ℝ,
      ∀ (j : Fin B.number) s, r j.castSucc s = Θ.rank j (κ j * s) :=
    ⟨Fin.snoc (fun j s => Θ.rank j (κ j * s)) fun _ => 0, fun j s => by rw [Fin.snoc_castSucc]⟩
  have hmiddle : ∀ j, V j.castSucc (Circle.exp (t j)) = Θ.strip j (1 / 2, 0) := fun j => by
    have h1 := (Θ.arc_eq_strip j).self_of_nhds
    rw [sub_self, mul_zero, add_zero] at h1
    rw [hVt, h1, (hmid j).self_of_nhds]
  refine ⟨V, Θ.strip, Θ.height, Θ.angle, t', τ', P', r, HD, ?_, fun i j k p hp hpL hpK => ?_,
    fun l => ?_, fun l => ?_, fun l => ?_, fun j => ?_, fun l i => ?_, fun j => ?_,
    fun j θ hθ => ?_, fun j θ hθ hθ' => ?_, fun j => ?_, ⟨hτ'l, ht'l, hP'l⟩, fun l θ hθ hθt => ?_⟩
  · refine hF.isPreconnected_bottom_diff_circleSet (fun j => (Θ.isEmbedding j).continuous)
      Θ.mirror_mem (fun j u => Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)) he he0
      (fun t p hp => hfix t p (hp.imp_left fun h => Θ.mem_fixedSet p (Or.inr (Or.inl h)))) hW
      ?_ (by norm_num [abs_lt]) hVl HD.isPreconnected
    · rw [Complex.neg_re, neg_pos]
      exact Θ.re_neg j u
    · rw [← range_comp]
      refine congrArg range (funext fun u => ?_)
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [comp_apply, hVexp, hband 1 s _ (by norm_num)]
  · have h1 := hfix 1 p (Or.inl (Θ.mem_fixedSet p (Or.inr (Or.inr ⟨j, k, hpL, hpK⟩))))
    obtain ⟨q, hq, hqe⟩ := (hW i).subset hp
    exact Θ.notMem_core i j k p ((e 1).injective (hqe.trans h1.symm) ▸ hq) hpL hpK
  · induction l using Fin.lastCases with
    | last => exact hP'l ▸ ordConnected_singleton
    | cast j => exact hP' j ▸ hPo j
  · induction l using Fin.lastCases with
    | last =>
      rw [hP'l, hτ'l, singleton_subset_iff]
      exact ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩
    | cast j =>
      rw [hP', hτ']
      exact hPτ j
  · induction l using Fin.lastCases with
    | last => rw [hP'l, ht'l, mem_singleton_iff]
    | cast j =>
      rw [hP', ht']
      exact htP j
  · exact hP' j ▸ hPopen j
  · induction l using Fin.lastCases with
    | last =>
      rw [hτ'l, hVexp]
      have h1 := F.radius_notMem i 0
      rw [Int.cast_zero, zero_mul, add_zero] at h1
      exact fun h => h1 (((F.isRadial F.μ).mem_iff i (F.s₀, 1 / 64) (by norm_num [abs_lt])).1 h)
    | cast j =>
      rw [hτ']
      exact fun h => hτZ j (mem_iUnion.2 ⟨i, h⟩)
  · rw [ht', hmiddle]
  · rw [hτ'] at hθ
    rw [hP', hPim j θ hθ, pageAngle_mem_Ioo_iff]
  · rw [hP'] at hθ hθ'
    have h1 : θ ∈ Icc (τ j) (τ j + 2 * π) :=
      closure_minimal ((hPτ j).trans Ioo_subset_Icc_self) isClosed_Icc hθ
    have h2 : (ρ (B.inclusion (V j.castSucc (Circle.exp θ)))).im ≤ 0 :=
      closure_minimal (fun θ h => ((hPim j θ (Ioo_subset_Ico_self (hPτ j h))).1 h).le)
        (isClosed_le (hVc j) continuous_const) hθ
    have h3 : θ ≠ τ j + 2 * π := fun h => by
      rw [h, Circle.exp_add, Circle.exp_two_pi, mul_one] at h2
      exact h2.not_gt (hτim j)
    have h4 : (ρ (B.inclusion (V j.castSucc (Circle.exp θ)))).im = 0 :=
      h2.antisymm (not_lt.1 fun h => hθ' ((hPim j θ ⟨h1.1, h1.2.lt_of_ne h3⟩).2 h))
    obtain ⟨p, hp, hpe⟩ := hpre j θ
    have h5 : e 1 p = p := (e 1).injective (hpe ▸ hfix0 1 _ h4)
    rw [← hpe, h5] at h4 ⊢
    exact (hF.mem_last_iff p).2 ((B.angle_eq_neg_one_iff (hre j p hp).le).2 h4)
  · obtain ⟨p, hp, hpe⟩ := hpre j (τ j)
    rw [hτ', ← hpe]
    have h1 := hτim j
    rw [← hpe, ← sign_eq_one_iff] at h1
    replace h1 : 0 < (ρ (B.inclusion p)).im := sign_eq_one_iff.1 ((hsign p).symm.trans h1)
    refine (B.mem_bottom_iff_of_isotopy he he0 (fun t q hq => ?_) p).2 ⟨?_, ?_⟩
    · rcases hq with hq | hq
      · exact hfix0 t q (by rw [B.angle_eq, hq]; simp)
      · refine hfix t q (Or.inl (Θ.mem_fixedSet q (Or.inl ?_)))
        rw [B.angle_eq, hq, ← hF.s₀_eq, Complex.neg_re, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg, neg_nonneg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hs₀.1.le (by linarith [hs₀.2])
    · have h2 : |pageAngle ρ (B.inclusion p)| < π / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by
          rw [Complex.neg_re, neg_pos]
          exact hre j p hp))
      rw [← hF.s₀_eq]
      exact (neg_lt_neg hs₀.1).trans (abs_lt.1 h2).1
    · exact Complex.arg_neg_iff.2 (by rwa [Complex.neg_im, neg_neg_iff_pos])
  · induction l using Fin.lastCases with
    | last =>
      rw [hP'l, mem_singleton_iff] at hθ
      exact absurd (hθ.trans ht'l.symm) hθt
    | cast j =>
      obtain ⟨s, hs⟩ : ∃ s, s = SignType.sign (θ - t' j.castSucc) := ⟨_, rfl⟩
      have hs0 : s ≠ 0 := hs ▸ sign_ne_zero.2 (sub_ne_zero.2 hθt)
      have hκs0 : κ j * s ≠ 0 := mul_ne_zero (hκ j) hs0
      rw [← hs]
      refine exists_isExit HD (a := (κ j * s : SignType) * Θ.slope j) (by rw [ht', hmiddle]) ?_ hs0
        ?_ (Θ.isPreconnected_exit j _ hκs0) (Θ.mem_exit j _ hκs0) (Θ.notMem_exit j _ hκs0)
        (fun l θ' hθ' hm => ?_) fun U hU => ?_
      · rw [hP', ht']
        exact (hPopen j).eventually_mem (htP j)
      · have h1 : ∀ᶠ q in 𝓝 (1 / 2 : ℝ), ∀ t, e t (Θ.strip j (q, 0)) = Θ.strip j (q, 0) :=
          (ContinuousAt.comp (f := fun q : ℝ => (q, (0 : ℝ)))
            (Θ.isDoubledFamily.isLocalDiffeomorphAt j).contMDiffAt.continuousAt
              (Continuous.prodMk_left 0).continuousAt).eventually (hmid j)
        have h2 : ∀ᶠ q in 𝓝 (1 / 2 : ℝ), 1 / 8 + Θ.slope j * (q - 1 / 2) ∈ Icc (-3 : ℝ) 3 :=
          ContinuousAt.preimage_mem_nhds (by fun_prop) (Icc_mem_nhds (by norm_num) (by norm_num))
        filter_upwards [Θ.arc_eq_strip j, h1, h2] with q hq hq1 hq2 θ' hθ' hs' hV'
        rw [hP'] at hθ'
        rw [ht'] at hs'
        have h3 := hκs j θ' hθ' _ hq2 (by rw [hV', hq, hq1])
        rw [hs', add_sub_cancel_left] at h3
        rw [← h3, mul_assoc, sign_mul_self, abs_pos]
        exact fun h0 => hκs0 (by rw [← h3, h0, sign_zero])
      · induction l using Fin.lastCases with
        | last =>
          refine absurd hm (Θ.notMem_exit j _ hκs0 (Fin.last _) _ ?_)
          rw [hP'l, mem_singleton_iff] at hθ'
          rw [hθ', hVexp]
          exact (hF.band_mem_last_iff (by norm_num [abs_lt])).2 Circle.exp_two_pi
        | cast l =>
          rw [hP'] at hθ'
          rw [hr, hr, ht']
          have h1 := Ioo_subset_Ico_self (hPτ l hθ')
          obtain ⟨y, hy, hye⟩ := (hPγ l θ' h1).1 hθ'
          replace hye : e 1 (Θ.arc l y) = V l.castSucc (Circle.exp θ') := hye
          have h2 : e 1 (Θ.arc l y) = Θ.arc l y := (e 1).injective (hfix 1 _ (Or.inl
            (Θ.exit_subset j _ hκs0 _ (hye ▸ hm) (hye ▸ ((hPim l θ' h1).1 hθ').le))))
          rw [← hye, h2] at hm
          have h3 := Θ.rank_lt j _ hκs0 l y hy hm
          rwa [hκs l θ' hθ' y (Ioo_subset_Icc_self hy) hye.symm] at h3
      · obtain ⟨p, hpU, h1, h2, h3, hp⟩ := Θ.exists_start j _ hκs0 U hU
        obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (κ j * s : SignType) * Θ.slope j := ⟨_, rfl⟩
        have h4 : 0 < A * (p.1 - 1 / 2) := by
          rw [hA, mul_assoc, ← h1, sign_mul_self, abs_pos]
          exact fun h0 => hκs0 (by rw [← h1, h0, sign_zero])
        rw [← hA]
        refine ⟨p, hpU, pos_of_mul_pos_left (b := (p.1 - 1 / 2) ^ 2) ?_ (sq_nonneg _), ?_, hp⟩
        · linarith [mul_pos h4 h2]
        · refine (le_abs_self _).trans_lt ?_
          rw [← abs_of_pos (show 0 < A * (2 * p.1 - 1) by linarith), abs_mul, abs_mul]
          exact mul_lt_mul_of_pos_left h3 (abs_pos.2 (left_ne_zero_of_mul h4.ne'))

end RefinedNotions.OpenBookClass

end
