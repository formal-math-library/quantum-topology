import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Expanded
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Defs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.LevelParam

/-!
# Branches of a slice and rims free of crossings

A branch of a slice at a place of the plane is a regular curve in the slice through a point over
the place along which the distance from the place grows on both sides. If finitely many branches
cover the slice on small circles, meet only over the place, and pairs of them have contact of
finite order, then arbitrarily small circles about the place carry no crossing of the slice, and
they are crossed transversally; both persist to the nearby times.

## Main results

* `LinkCobordism.eventually_rim_transverse`;
* `LinkCobordism.frequently_rim_clean`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The squared distance of the place of a point of space from a place. -/
def distSq (x : ℝ × ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (y 0 - x.1) ^ 2 + (y 1 - x.2) ^ 2

/-- A branch of the slice at time `t` over `x`: a regular curve in the slice through a point over
the place, without critical points elsewhere, on which the distance from the place is strictly
monotone on each side. -/
structure Branch (x : ℝ × ℝ) (t : ℝ) where
  /-- The curve. -/
  curve : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- It is followed up to this parameter on both sides. -/
  width : ℝ
  pos : 0 < width
  center : shadowPoint (curve 0, t) = x
  smooth : ∀ s ∈ Icc (-width) width, ContDiffAt ℝ ∞ curve s
  regular : ∀ s ∈ Icc (-width) width, deriv curve s ≠ 0
  mem : ∀ s ∈ Icc (-width) width, ∀ᶠ u in 𝓝 s, (curve u, t) ∈ T.carrier
  injOn : InjOn curve (Icc (-width) width)
  radial : ∀ s ∈ Icc (-width) width, s ≠ 0 → 0 < s * deriv (fun u => distSq x (curve u)) s
  noncritical : ∀ s ∈ Icc (-width) width, s ≠ 0 → ¬ T.IsCriticalPoint (curve s, t)

variable {x : ℝ × ℝ} {t : ℝ}

/-- A linear map commutes with iterated derivatives. -/
theorem map_iteratedDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E →L[ℝ] F) {g : ℝ → E} {a : ℝ}
    (hg : ContDiffAt ℝ ∞ g a) (j : ℕ) :
    iteratedDeriv j (fun u => P (g u)) a = P (iteratedDeriv j g a) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    show (fun u => P (g u)) = P ∘ g from rfl,
    P.iteratedFDeriv_comp_left hg (i := j) (by exact_mod_cast le_top)]
  rfl

/-- A regular curve in the slice is a level curve of every order. -/
theorem isLevelCurveAt_of_slice {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiffAt ℝ ∞ c 0)
    (hreg : deriv c 0 ≠ 0) (hmem : ∀ᶠ s in 𝓝 0, (c s, t) ∈ T.carrier) (n : ℕ) :
    T.IsLevelCurveAt (c 0, t) n (fun s => (c s, t)) := by
  have hcd : ContDiffAt ℝ ∞ (fun s => (c s, t)) 0 := hc.prodMk contDiffAt_const
  refine ⟨hcd, rfl, ?_, hmem, fun j hj _ => ?_⟩
  · rw [((hc.differentiableAt (by simp)).hasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t)).deriv]
    exact fun h => hreg (congrArg Prod.fst h)
  · show ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      (iteratedDeriv j (fun s => (c s, t)) 0) = 0
    rw [← map_iteratedDeriv _ hcd]
    show iteratedDeriv j (fun _ : ℝ => t) 0 = 0
    rw [iteratedDeriv_const, if_neg (by omega)]

/-- If at a time the slice crosses a circle transversally, so do the slices at all nearby
times. -/
theorem eventually_rim_transverse {r : ℝ}
    (htr : ∀ p ∈ T.carrier, p.2 = t → (p.1 0 - x.1) ^ 2 + (p.1 1 - x.2) ^ 2 = r ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - x.1) * v.1 0 + (p.1 1 - x.2) * v.1 1 = 0 → v = 0) :
    ∀ᶠ τ in 𝓝 t, ∀ p ∈ T.carrier, p.2 = τ →
      (p.1 0 - x.1) ^ 2 + (p.1 1 - x.2) ^ 2 = r ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - x.1) * v.1 0 + (p.1 1 - x.2) * v.1 1 = 0 → v = 0 := by
  -- the rate at which a vector moves the squared distance
  set rad : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y v => (y 0 - x.1) * v 0 + (y 1 - x.2) * v 1
  have hkey : ∀ q ∈ T.carrier, ∀ᶠ w in 𝓝 (t, q), w.2 ∈ T.carrier → w.2.2 = w.1 →
      distSq x w.2.1 = r ^ 2 → ∀ v ∈ tangentSpan T.carrier w.2, v.2 = 0 → rad w.2.1 v.1 = 0 →
        v = 0 := by
    intro q hq
    by_cases hcase : q.2 = t ∧ distSq x q.1 = r ^ 2
    · obtain ⟨hqt, hqr⟩ := hcase
      have hreg : ¬ T.IsCriticalPoint q := fun hc => by
        obtain ⟨v₀, v₁, hli, heq, -⟩ := T.exists_curves hq
        have hmem : ∀ v, v = v₀ ∨ v = v₁ → v ∈ tangentSpan T.carrier q := fun v hv => by
          rw [heq]; exact Submodule.subset_span (by simpa using hv)
        set a := rad q.1 v₁.1
        set b := rad q.1 v₀.1
        have hmem' : a • v₀ + (-b) • v₁ ∈ tangentSpan T.carrier q := add_mem
          (Submodule.smul_mem _ _ (hmem v₀ (.inl rfl)))
          (Submodule.smul_mem _ _ (hmem v₁ (.inr rfl)))
        obtain ⟨-, hb⟩ := LinearIndependent.pair_iff.1 hli a (-b)
          (htr q hq hqt hqr _ hmem' (hc.2 _ hmem') (by simp [a, b, rad]; ring))
        exact hli.ne_zero 0 (htr q hq hqt hqr v₀ (hmem v₀ (.inl rfl))
          (hc.2 _ (hmem v₀ (.inl rfl))) (neg_eq_zero.1 hb))
      obtain ⟨f, hf, hf0, hne, hfmem, hcov, hspan⟩ := T.exists_levelParam hq hreg
      have hI := T.mem_slab q hq
      have hne' : rad (f (q.2, 0)) (partialParam f (q.2, 0)) ≠ 0 := by
        rw [hf0]
        intro h0
        refine hne (congrArg Prod.fst (htr q hq hqt hqr (partialParam f (q.2, 0), 0) ?_ rfl h0))
        have hlim : Tendsto (fun s : ℝ => (q.2, s)) (𝓝 0) (𝓝 (q.2, 0)) :=
          Continuous.tendsto' (by fun_prop) 0 (q.2, 0) rfl
        have hd : HasDerivAt (fun s => f (q.2, s)) (partialParam f (q.2, 0)) 0 :=
          (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
            ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
        have h := mem_tangentSpan_of_eventually
          (γ := fun s : ℝ => ((f (q.2, s), q.2) : SpaceTime)) (a := 0) (S := T.carrier)
          (hd.prodMk (hasDerivAt_const (0 : ℝ) q.2))
          ((hlim.eventually hfmem).mono fun s hs => hs hI)
        simpa [tangentSpan, hf0] using h
      have hcont : ContinuousAt (fun z => rad (f z) (partialParam f z)) (q.2, 0) := by
        have h₁ := hf.self_of_nhds.continuousAt
        have h₂ : ContinuousAt (partialParam f) (q.2, 0) :=
          (((hf.self_of_nhds.of_le (m := 1) (by simp)).fderiv_right (m := 0) le_rfl).continuousAt
            |>.clm_apply continuousAt_const)
        simp only [rad]
        fun_prop
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 ((hcont.eventually_ne hne').and hspan)
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hB
      have hy : ∀ᶠ w in 𝓝 (t, q), w.2.2 ∈ A ∧
          (w.2 ∈ T.carrier → ∃ s, |s| < η ∧ f (w.2.2, s) = w.2.1) :=
        (continuous_snd.tendsto' (t, q) q rfl).eventually
          ((continuous_snd.continuousAt.eventually hA).and
            (eventually_nhdsWithin_iff.1 (hcov η hη)))
      filter_upwards [hy] with w hw hwS _ _ v hv hv2 hrad
      obtain ⟨s, hs, hfs⟩ := hw.2 hwS
      obtain ⟨hne'', hsp⟩ := hAB (mk_mem_prod hw.1 (hball (by
        simpa [Metric.mem_ball, Real.dist_eq] using hs : s ∈ Metric.ball 0 η)))
      obtain ⟨c, hc⟩ := (hsp (T.mem_slab _ hwS)).2 v (by rw [hfs]; exact hv) hv2
      refine Prod.ext ?_ hv2
      have h0 : c * rad (f (w.2.2, s)) (partialParam f (w.2.2, s)) = 0 := by
        rw [hfs, ← hrad, hc]
        simp [rad]
        ring
      rw [hc, (mul_eq_zero.1 h0).resolve_right hne'', zero_smul]
      rfl
    · have hd : Continuous (distSq x) := by unfold distSq; fun_prop
      have hopen : IsOpen {w : ℝ × SpaceTime | ¬ (w.2.2 = w.1 ∧ distSq x w.2.1 = r ^ 2)} :=
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter
          (isClosed_eq (hd.comp (by fun_prop)) continuous_const)).isOpen_compl
      filter_upwards [hopen.mem_nhds hcase] with w hw _ h₁ h₂
      exact absurd ⟨h₁, h₂⟩ hw
  filter_upwards [T.isCompact.eventually_forall_of_forall_eventually
    (P := fun τ q => q ∈ T.carrier → q.2 = τ → distSq x q.1 = r ^ 2 →
      ∀ v ∈ tangentSpan T.carrier q, v.2 = 0 → rad q.1 v.1 = 0 → v = 0) hkey]
    with τ hτ p hp hpτ hrim v hv hv2 hrad
  exact hτ p hp hp hpτ hrim v hv hv2 hrad

variable {T}

/-- The horizontal tangent vectors at a point of a branch off its centre cross the circle through
the point. -/
theorem Branch.rim_transverse (A : T.Branch x t) {s : ℝ}
    (hs : s ∈ Icc (-A.width) A.width) (hs0 : s ≠ 0) {v : SpaceTime}
    (hv : v ∈ tangentSpan T.carrier (A.curve s, t)) (hv2 : v.2 = 0)
    (hrad : (A.curve s 0 - x.1) * v.1 0 + (A.curve s 1 - x.2) * v.1 1 = 0) : v = 0 := by
  obtain ⟨f, -, hf0, -, -, -, hspan⟩ := T.exists_levelParam (p := (A.curve s, t))
    (A.mem s hs).self_of_nhds (A.noncritical s hs hs0)
  obtain ⟨-, hline⟩ := hspan.self_of_nhds (T.mem_slab _ (A.mem s hs).self_of_nhds)
  replace hline : ∀ w ∈ tangentSpan T.carrier (A.curve s, t), w.2 = 0 →
      ∃ c : ℝ, w.1 = c • partialParam f (t, 0) := fun w hw hw2 =>
    hline w (by rw [hf0]; exact hw) hw2
  have hd : HasDerivAt A.curve (deriv A.curve s) s :=
    ((A.smooth s hs).differentiableAt (by simp)).hasDerivAt
  have hmem : ((deriv A.curve s, (0 : ℝ)) : SpaceTime) ∈ tangentSpan T.carrier (A.curve s, t) :=
    mem_tangentSpan_of_eventually (γ := fun u => ((A.curve u, t) : SpaceTime)) (a := s)
      (hd.prodMk (hasDerivAt_const s t)) (A.mem s hs)
  obtain ⟨c', hc'⟩ := hline _ hmem rfl
  obtain ⟨c, hc⟩ := hline v hv hv2
  replace hc' : deriv A.curve s = c' • partialParam f (t, 0) := hc'
  have hc0 : c' ≠ 0 := fun h => A.regular s hs (by rw [hc', h, zero_smul])
  have hvd : v.1 = (c / c') • deriv A.curve s := by
    rw [hc, hc', smul_smul, div_mul_cancel₀ _ hc0]
  have h₀ := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
    hd).sub_const x.1
  have h₁ := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
    hd).sub_const x.2
  have h₂ : deriv (fun u => distSq x (A.curve u)) s = _ := ((h₀.pow 2).fun_add (h₁.pow 2)).deriv
  have hpos := A.radial s hs hs0
  rw [h₂] at hpos
  simp only [hvd, PiLp.smul_apply, smul_eq_mul] at hrad
  simp at hpos
  have : c / c' = 0 := by
    by_contra hne
    have h0 : (A.curve s 0 - x.1) * deriv A.curve s 0 +
        (A.curve s 1 - x.2) * deriv A.curve s 1 = 0 :=
      (mul_eq_zero.1 (show c / c' * _ = 0 by rw [← hrad]; ring)).resolve_left hne
    rw [mul_assoc 2, mul_assoc 2, ← mul_add, h0] at hpos
    simp at hpos
  exact Prod.ext (by rw [hvd, this, zero_smul]; rfl) hv2

/-- The centre of a branch lies over the place. -/
theorem Branch.distSq_zero (A : T.Branch x t) : distSq x (A.curve 0) = 0 := by
  obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 A.center
  simp only [shadowPoint] at h₀ h₁
  simp [distSq, h₀, h₁]

variable (T)

variable (hcontact : ∀ p q c d, T.IsLevelCurveAt p 3 c → T.IsLevelCurveAt q 3 d → p ≠ q →
  p.2 = q.2 → shadowPoint p = shadowPoint q →
    ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ shadowPoint (iteratedDeriv j c 0) ≠ shadowPoint (iteratedDeriv j d 0))

/-- One side of a branch. -/
private def side (η : ℝ) (b : Bool) : Set ℝ := if b then Icc 0 η else Icc (-η) 0

/-- The squared radii of the circles on which one side of a branch meets one of another. -/
private def crossRadii (A : T.Branch x t) (B : T.Branch x t) (a b : Bool) : Set ℝ :=
  (fun z : ℝ × ℝ => distSq x (A.curve z.1)) ''
    {z ∈ side A.width a ×ˢ side B.width b | (A.curve z.1 0, A.curve z.1 1) =
      (B.curve z.2 0, B.curve z.2 1)}

private lemma side_subset {η : ℝ} (hη : 0 < η) (b : Bool) : side η b ⊆ Icc (-η) η := by
  cases b <;> simp only [side] <;> norm_num
  · exact Icc_subset_Icc_right hη.le
  · exact Icc_subset_Icc_left (by linarith)

private lemma Branch.hasDerivAt (A : T.Branch x t) {s : ℝ}
    (hs : s ∈ Icc (-A.width) A.width) : HasDerivAt (fun u => distSq x (A.curve u))
      (deriv (fun u => distSq x (A.curve u)) s) s := by
  refine DifferentiableAt.hasDerivAt ?_
  have := (A.smooth s hs).differentiableAt (by simp)
  unfold distSq
  fun_prop

private lemma Branch.strictAntiOn_left (A : T.Branch x t) :
    StrictAntiOn (fun s => distSq x (A.curve s)) (Icc (-A.width) 0) := by
  have hI : Icc (-A.width) 0 ⊆ Icc (-A.width) A.width := Icc_subset_Icc_right A.pos.le
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (fun s hs => (A.hasDerivAt T (hI hs)).continuousAt.continuousWithinAt)
    (fun s hs => (A.hasDerivAt T (hI (interior_subset hs))).hasDerivWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  have := A.radial s (hI (Ioo_subset_Icc_self hs)) hs.2.ne
  nlinarith [hs.2]

private lemma Branch.strictMonoOn_right (A : T.Branch x t) :
    StrictMonoOn (fun s => distSq x (A.curve s)) (Icc 0 A.width) := by
  have hI : Icc 0 A.width ⊆ Icc (-A.width) A.width := Icc_subset_Icc_left (by linarith [A.pos])
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun s hs => (A.hasDerivAt T (hI hs)).continuousAt.continuousWithinAt)
    (fun s hs => (A.hasDerivAt T (hI (interior_subset hs))).hasDerivWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  have := A.radial s (hI (Ioo_subset_Icc_self hs)) hs.1.ne'
  nlinarith [hs.1]

private lemma Branch.injOn_side (A : T.Branch x t) (a : Bool) :
    InjOn (fun s => distSq x (A.curve s)) (side A.width a) := by
  cases a
  · exact (A.strictAntiOn_left T).injOn
  · exact (A.strictMonoOn_right T).injOn

private lemma isCompact_crossRadii (A : T.Branch x t) (B : T.Branch x t) (a b : Bool) :
    IsCompact (T.crossRadii A B a b) := by
  have hK : IsCompact (side A.width a ×ˢ side B.width b) := by
    cases a <;> cases b <;> exact isCompact_Icc.prod isCompact_Icc
  have hA : ContinuousOn (fun z : ℝ × ℝ => A.curve z.1) (side A.width a ×ˢ side B.width b) :=
    fun z hz => ((A.smooth z.1 (side_subset A.pos a hz.1)).continuousAt.comp
      continuousAt_fst).continuousWithinAt
  have hB : ContinuousOn (fun z : ℝ × ℝ => B.curve z.2) (side A.width a ×ˢ side B.width b) :=
    fun z hz => ((B.smooth z.2 (side_subset B.pos b hz.2)).continuousAt.comp
      continuousAt_snd).continuousWithinAt
  set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  refine (hK.of_isClosed_subset ?_ (sep_subset _ _)).image_of_continuousOn ?_
  · have := ((P.continuous.comp_continuousOn hA).prodMk
      (P.continuous.comp_continuousOn hB)).preimage_isClosed_of_isClosed hK.isClosed
      isClosed_diagonal
    convert this using 1
    ext z
    simp [P, Set.mem_diagonal_iff]
  · have hd : Continuous (distSq x) := by unfold distSq; fun_prop
    exact (hd.comp_continuousOn hA).mono (sep_subset _ _)

/-- Where a positive squared radius is interior to those met by a side, the side is a
neighbourhood of the parameter. -/
private lemma Branch.side_mem_nhds (A : T.Branch x t) (a : Bool)
    {s : ℝ} (hs : s ∈ side A.width a) (hpos : 0 < distSq x (A.curve s)) {V : Set ℝ}
    (hV : V ∈ 𝓝 (distSq x (A.curve s)))
    (hsub : V ⊆ (fun u => distSq x (A.curve u)) '' side A.width a) :
    side A.width a ∈ 𝓝 s := by
  have hs0 : s ≠ 0 := fun h => by
    subst h
    rw [A.distSq_zero] at hpos
    exact hpos.false
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨u, hu, hlt⟩ : ∃ u ∈ side A.width a,
      distSq x (A.curve s) < distSq x (A.curve u) := by
    obtain ⟨u, hu, hug⟩ := hsub (hball (show distSq x (A.curve s) + δ / 2 ∈ _ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
    exact ⟨u, hu, by simp only at hug; linarith⟩
  cases a <;> simp only [side, Bool.false_eq_true, if_false, if_true] at hs hu ⊢
  · refine Icc_mem_nhds (lt_of_le_of_ne hs.1 fun h => ?_) (lt_of_le_of_ne hs.2 hs0)
    exact hlt.not_ge ((A.strictAntiOn_left T).antitoneOn hs hu (h ▸ hu.1))
  · refine Icc_mem_nhds (lt_of_le_of_ne hs.1 (Ne.symm hs0)) (lt_of_le_of_ne hs.2 fun h => ?_)
    exact hlt.not_ge ((A.strictMonoOn_right T).monotoneOn hu hs (h ▸ hu.2))

include hcontact in
/-- Two sides of branches do not cross on all circles of an interval of positive radii. -/
private lemma interior_crossRadii_eq_empty (A : T.Branch x t) (B : T.Branch x t)
    (a b : Bool)
    (hne : ∀ s ∈ side A.width a, ∀ u ∈ side B.width b, 0 < distSq x (A.curve s) →
      A.curve s ≠ B.curve u) :
    interior (T.crossRadii A B a b) ∩ Ioi 0 = ∅ := by
  by_contra hnon
  obtain ⟨r, hr, hr0⟩ := Set.nonempty_iff_ne_empty.2 hnon
  obtain ⟨⟨s₀, u₀⟩, ⟨⟨hs₀, hu₀⟩, heq⟩, rfl⟩ := interior_subset hr
  obtain ⟨V, hVsub, hVopen, hrV⟩ := mem_interior.1 hr
  have hgB : ∀ {s u : ℝ}, (A.curve s 0, A.curve s 1) = (B.curve u 0, B.curve u 1) →
      distSq x (B.curve u) = distSq x (A.curve s) := fun {s u} h => by
    simp only [Prod.mk.injEq] at h
    simp [distSq, h.1, h.2]
  replace hr0 : 0 < distSq x (A.curve s₀) := hr0
  have hVA : V ⊆ (fun v => distSq x (A.curve v)) '' side A.width a := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := hVsub hv; exact ⟨z.1, hz.1.1, rfl⟩
  have hVB : V ⊆ (fun v => distSq x (B.curve v)) '' side B.width b := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := hVsub hv; exact ⟨z.2, hz.1.2, hgB hz.2⟩
  have hA₀ := A.side_mem_nhds T a hs₀ hr0 (hVopen.mem_nhds hrV) hVA
  have hB₀ := B.side_mem_nhds T b hu₀ (by rw [hgB heq]; exact hr0)
    (by rw [hgB heq]; exact hVopen.mem_nhds hrV) hVB
  have hs0 : s₀ ≠ 0 := fun h => by
    rw [h, A.distSq_zero] at hr0
    exact hr0.false
  have hu0 : u₀ ≠ 0 := fun h => by
    have := hgB heq
    rw [h, B.distSq_zero] at this
    exact (this ▸ hr0).false
  have hs₀I := side_subset A.pos a hs₀
  have hu₀I := side_subset B.pos b hu₀
  -- follow the crossing along the second branch
  set g : ℝ → ℝ := fun u => distSq x (B.curve u)
  have hgd : deriv g u₀ ≠ 0 := fun h => by
    simpa [g, h] using B.radial u₀ hu₀I hu0
  have hgA : deriv (fun v => distSq x (A.curve v)) s₀ ≠ 0 := fun h => by
    simpa [h] using A.radial s₀ hs₀I hs0
  have hcd : ∀ u ∈ interior (side B.width b), ContDiffAt ℝ ∞ g u := fun u hu => by
    have := B.smooth u (side_subset B.pos b (interior_subset hu))
    simp only [g, distSq]
    fun_prop
  have hu₀i : u₀ ∈ interior (side B.width b) := mem_interior_iff_mem_nhds.2 hB₀
  have hbij : Bijective (fderiv ℝ g u₀) := by
    have hfd : ∀ v, fderiv ℝ g u₀ v = v * deriv g u₀ := fun v => by
      rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    exact ⟨fun v w h => mul_right_cancel₀ hgd (by rwa [hfd, hfd] at h),
      fun v => ⟨v / deriv g u₀, by rw [hfd, div_mul_cancel₀ _ hgd]⟩⟩
  obtain ⟨ψ, hu₀ψ, hψsub, hψg, -, hψs⟩ := exists_smoothChart isOpen_interior
    (fun u hu => (hcd u hu).contDiffWithinAt) hu₀i hbij
  set φ : ℝ → ℝ := fun σ => ψ.symm (distSq x (A.curve (s₀ + σ)))
  have hshift : Tendsto (fun σ : ℝ => s₀ + σ) (𝓝 0) (𝓝 s₀) :=
    Continuous.tendsto' (by fun_prop) 0 s₀ (add_zero s₀)
  have htgt : ψ u₀ = distSq x (A.curve s₀) := (hψg hu₀ψ).trans (hgB heq)
  have hφ0 : φ 0 = u₀ := by simp only [φ, add_zero, ← htgt, ψ.left_inv hu₀ψ]
  have hev : ∀ᶠ σ in 𝓝 0, distSq x (A.curve (s₀ + σ)) ∈ V ∧
      distSq x (A.curve (s₀ + σ)) ∈ ψ.target ∧ s₀ + σ ∈ side A.width a := by
    have hc : ContinuousAt (fun v => distSq x (A.curve v)) s₀ :=
      (A.hasDerivAt T hs₀I).continuousAt
    refine hshift.eventually ((hc.eventually (hVopen.mem_nhds hrV)).and
      ((hc.eventually ?_).and hA₀))
    have h := ψ.open_target.mem_nhds (ψ.map_source hu₀ψ)
    rw [htgt] at h
    exact h
  have hkey : ∀ᶠ σ in 𝓝 0, (A.curve (s₀ + σ) 0, A.curve (s₀ + σ) 1) =
      (B.curve (φ σ) 0, B.curve (φ σ) 1) := hev.mono fun σ ⟨hσV, hσt, hσs⟩ => by
    obtain ⟨⟨s', u'⟩, ⟨⟨hs', hu'⟩, he⟩, hg'⟩ := hVsub hσV
    obtain rfl : s' = s₀ + σ := A.injOn_side T a hs' hσs hg'
    have hφmem : φ σ ∈ ψ.source := ψ.map_target hσt
    obtain rfl : φ σ = u' := B.injOn_side T b (interior_subset (hψsub hφmem)) hu'
      ((hψg hφmem).symm.trans ((ψ.right_inv hσt).trans (hgB he).symm))
    exact he
  -- the two curves have all derivatives in common
  have hAs : ContDiffAt ℝ ∞ (fun σ => A.curve (s₀ + σ)) 0 :=
    (by rw [add_zero]; exact A.smooth s₀ hs₀I : ContDiffAt ℝ ∞ A.curve (s₀ + 0)).comp 0
      (contDiff_const.add contDiff_id).contDiffAt
  have hφs : ContDiffAt ℝ ∞ φ 0 := by
    refine (hψs.contDiffAt ?_).comp 0 ?_
    · have h := ψ.open_target.mem_nhds (ψ.map_source hu₀ψ)
      rw [htgt] at h
      simpa using h
    · simp only [distSq]; fun_prop
  have hBs : ContDiffAt ℝ ∞ (fun σ => B.curve (φ σ)) 0 :=
    (hφ0 ▸ B.smooth u₀ hu₀I : ContDiffAt ℝ ∞ B.curve (φ 0)).comp 0 hφs
  have hAd : deriv (fun σ => A.curve (s₀ + σ)) 0 ≠ 0 := by
    rw [deriv_comp_const_add, add_zero]; exact A.regular s₀ hs₀I
  have hBd : deriv (fun σ => B.curve (φ σ)) 0 ≠ 0 := by
    have hφd : deriv φ 0 ≠ 0 := fun h => by
      have hg0 : HasDerivAt g (deriv g u₀) (φ 0) := by
        rw [hφ0]; exact B.hasDerivAt T hu₀I
      have h1 := hg0.comp 0 (hφs.differentiableAt (by simp)).hasDerivAt
      rw [h, mul_zero] at h1
      have h2 : HasDerivAt (fun σ => distSq x (A.curve (s₀ + σ))) 0 0 :=
        h1.congr_of_eventuallyEq (hev.mono fun σ hσ => by
          show distSq x (A.curve (s₀ + σ)) = g (φ σ)
          rw [← hψg (ψ.map_target hσ.2.1)]
          exact (ψ.right_inv hσ.2.1).symm)
      refine hgA ?_
      have h3 := h2.deriv
      rw [deriv_comp_const_add (f := fun v => distSq x (A.curve v)), add_zero] at h3
      exact h3
    have hBd' : HasDerivAt B.curve (deriv B.curve u₀) (φ 0) := by
      rw [hφ0]; exact ((B.smooth u₀ hu₀I).differentiableAt (by simp)).hasDerivAt
    rw [show (fun σ => B.curve (φ σ)) = B.curve ∘ φ from rfl,
      (hBd'.scomp 0 (hφs.differentiableAt (by simp)).hasDerivAt).deriv]
    exact smul_ne_zero hφd (B.regular u₀ hu₀I)
  have hAl := T.isLevelCurveAt_of_slice (t := t) hAs hAd
    (hshift.eventually (A.mem s₀ hs₀I)) 3
  have hBl := T.isLevelCurveAt_of_slice (t := t) hBs hBd
    ((hφs.continuousAt.tendsto).eventually (hφ0 ▸ B.mem u₀ hu₀I)) 3
  obtain ⟨j, -, -, hj⟩ := hcontact _ _ _ _ hAl hBl
    (fun h => hne s₀ hs₀ u₀ hu₀ hr0 (by simpa [hφ0] using congrArg Prod.fst h)) rfl
    (by simpa [shadowPoint, hφ0] using heq)
  refine hj ?_
  set P : SpaceTime →L[ℝ] ℝ × ℝ := ((EuclideanSpace.proj (0 : Fin 3)).prod
    (EuclideanSpace.proj (1 : Fin 3))).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  show P (iteratedDeriv j _ 0) = P (iteratedDeriv j _ 0)
  rw [← map_iteratedDeriv P (hAs.prodMk contDiffAt_const),
    ← map_iteratedDeriv P (hBs.prodMk contDiffAt_const)]
  exact Filter.EventuallyEq.iteratedDeriv_eq j hkey

/-- The union of finitely many closed sets with empty interior has empty interior. -/
private lemma interior_iUnion_finset_eq_empty {ι X : Type*} [TopologicalSpace X] (I : Finset ι)
    (C : ι → Set X) (hc : ∀ i ∈ I, IsClosed (C i)) (he : ∀ i ∈ I, interior (C i) = ∅) :
    interior (⋃ i ∈ I, C i) = ∅ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I _ ih =>
    rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty
      (hc i (Finset.mem_insert_self _ _)) (ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
        fun j hj => he j (Finset.mem_insert_of_mem hj))]
    exact he i (Finset.mem_insert_self _ _)

include hcontact in
/-- If finitely many branches cover the slice on small circles and meet only at their centres,
then arbitrarily small circles are crossed transversally by the slices at all nearby times and
carry no crossing of them. -/
theorem frequently_rim_clean {ι : Type*} [Fintype ι] (B : ι → T.Branch x t)
    (hcover : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ T.carrier, y.2 = t →
      (y.1 0 - x.1) ^ 2 + (y.1 1 - x.2) ^ 2 = r ^ 2 → ∃ i, ∃ s ∈ Icc (-(B i).width) (B i).width,
        (B i).curve s = y.1)
    (hdisj : ∀ i j, ∀ s ∈ Icc (-(B i).width) (B i).width, ∀ u ∈ Icc (-(B j).width) (B j).width,
      (B i).curve s = (B j).curve u → i = j ∨ s = 0) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝 t,
      (∀ p ∈ T.carrier, p.2 = τ → (p.1 0 - x.1) ^ 2 + (p.1 1 - x.2) ^ 2 = r ^ 2 →
        ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
          (p.1 0 - x.1) * v.1 0 + (p.1 1 - x.2) * v.1 1 = 0 → v = 0) ∧
      ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = τ →
        (p.1 0 - x.1) ^ 2 + (p.1 1 - x.2) ^ 2 = r ^ 2 → p.2 = q.2 →
          shadowPoint p = shadowPoint q → p = q := by
  classical
  rw [frequently_iff]
  intro S hS
  obtain ⟨ρ, hρ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (inter_mem hS hcover)
  replace hρ : 0 < ρ := hρ
  -- the squared radii with a crossing at the time of the place
  set I : Finset ((ι × ι) × Bool × Bool) :=
    Finset.univ.filter fun i => i.1.1 ≠ i.1.2 ∨ i.2.1 ≠ i.2.2
  set C : (ι × ι) × Bool × Bool → Set ℝ := fun i =>
    T.crossRadii (B i.1.1) (B i.1.2) i.2.1 i.2.2 ∩ Icc ((ρ / 4) ^ 2) ((ρ / 2) ^ 2)
  have hC : interior (⋃ i ∈ I, C i) = ∅ := by
    refine interior_iUnion_finset_eq_empty I C
      (fun i _ => (T.isCompact_crossRadii _ _ _ _).isClosed.inter isClosed_Icc) ?_
    rintro ⟨⟨p, q⟩, a, b⟩ hi
    replace hi : p ≠ q ∨ a ≠ b := (Finset.mem_filter.1 hi).2
    refine subset_empty_iff.1 fun v hv => ?_
    have hv' : v ∈ Icc ((ρ / 4) ^ 2) ((ρ / 2) ^ 2) := (interior_subset hv).2
    refine (T.interior_crossRadii_eq_empty hcontact (B p) (B q) a b ?_).subset
      ⟨interior_mono inter_subset_left hv, lt_of_lt_of_le (by positivity) hv'.1⟩
    intro s hs u hu hpos e
    rcases hdisj p q s (side_subset (B p).pos a hs) u (side_subset (B q).pos b hu) e with rfl | hs0
    · obtain rfl : s = u := (B p).injOn (side_subset (B p).pos a hs) (side_subset (B p).pos b hu) e
      have hab : a ≠ b := hi.resolve_left (not_not_intro rfl)
      obtain rfl : s = 0 := by
        cases a <;> cases b <;> simp_all [side]
        all_goals linarith
      rw [(B p).distSq_zero] at hpos
      exact hpos.false
    · rw [hs0, (B p).distSq_zero] at hpos
      exact hpos.false
  obtain ⟨v, hv, hvC⟩ : ∃ v ∈ Ioo ((ρ / 4) ^ 2) ((ρ / 2) ^ 2), v ∉ ⋃ i ∈ I, C i := by
    by_contra h
    push Not at h
    have h' := interior_maximal (show Ioo ((ρ / 4) ^ 2) ((ρ / 2) ^ 2) ⊆ ⋃ i ∈ I, C i from h)
      isOpen_Ioo
    rw [hC, subset_empty_iff, Ioo_eq_empty_iff] at h'
    exact h' (by nlinarith)
  set r := √v
  have hv0 : 0 < v := lt_of_le_of_lt (sq_nonneg _) hv.1
  have hr2 : r ^ 2 = v := Real.sq_sqrt hv0.le
  have hrρ : r ∈ Ioo 0 ρ := ⟨Real.sqrt_pos.2 hv0, by
    have := hv.2
    rw [← hr2] at this
    nlinarith [Real.sqrt_nonneg v]⟩
  obtain ⟨hrS, hrcov⟩ := hsub hrρ
  refine ⟨r, hrS, ?_⟩
  have htr : ∀ p ∈ T.carrier, p.2 = t → (p.1 0 - x.1) ^ 2 + (p.1 1 - x.2) ^ 2 = r ^ 2 →
      ∀ w ∈ tangentSpan T.carrier p, w.2 = 0 →
        (p.1 0 - x.1) * w.1 0 + (p.1 1 - x.2) * w.1 1 = 0 → w = 0 := by
    intro p hp hpt hpr w hw hw2 hrad
    obtain ⟨i, s, hs, hsp⟩ := hrcov p hp hpt hpr
    have hs0 : s ≠ 0 := fun h => hv0.ne' (by
      rw [← hr2, ← hpr, ← hsp, h]
      exact (B i).distSq_zero)
    obtain rfl : p = ((B i).curve s, t) := Prod.ext hsp.symm hpt
    exact (B i).rim_transverse hs hs0 hw hw2 hrad
  suffices hI : ∀ᶠ τ in 𝓝 t, ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = τ →
      (p.1 0 - x.1) ^ 2 + (p.1 1 - x.2) ^ 2 = r ^ 2 → p.2 = q.2 →
        shadowPoint p = shadowPoint q → p = q by
    filter_upwards [T.eventually_rim_transverse htr, hI] with τ h₁ h₂ using ⟨h₁, h₂⟩
  -- no crossing at the time of the place
  have hinj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = t → distSq x p.1 = v →
      p.2 = q.2 → shadowPoint p = shadowPoint q → p = q := by
    intro p hp q hq hpt hpv hpq hsh
    obtain ⟨hsh₀, hsh₁⟩ : p.1 0 = q.1 0 ∧ p.1 1 = q.1 1 := by
      simpa [shadowPoint] using hsh
    have hqv : distSq x q.1 = v := by rw [← hpv]; simp [distSq, hsh₀, hsh₁]
    obtain ⟨a, s, hs, hsp⟩ := hrcov p hp hpt (by rw [hr2, ← hpv]; rfl)
    obtain ⟨b, u, hu, huq⟩ := hrcov q hq (hpq ▸ hpt) (by rw [hr2, ← hqv]; rfl)
    have hside : ∀ {η w : ℝ}, w ∈ Icc (-η) η → w ∈ side η (decide (0 ≤ w)) := fun {η w} hw => by
      by_cases h : 0 ≤ w
      · simpa [side, h] using hw.2
      · simp [side, h, hw.1, le_of_not_ge h]
    refine Prod.ext ?_ hpq
    by_cases hab : a = b ∧ decide (0 ≤ s) = decide (0 ≤ u)
    · obtain ⟨rfl, hsu⟩ := hab
      rw [← hsp, ← huq, (B a).injOn_side T (decide (0 ≤ s)) (hside hs) (hsu ▸ hside hu)
        (show distSq x ((B a).curve s) = distSq x ((B a).curve u) by rw [hsp, huq, hpv, hqv])]
    · refine absurd (mem_iUnion₂.2 ⟨((a, b), decide (0 ≤ s), decide (0 ≤ u)), ?_, ?_⟩) hvC
      · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_and_or.1 hab
      · refine ⟨⟨(s, u), ⟨⟨hside hs, hside hu⟩, ?_⟩, ?_⟩, Ioo_subset_Icc_self hv⟩
        · show ((B a).curve s 0, (B a).curve s 1) = ((B b).curve u 0, (B b).curve u 1)
          rw [hsp, huq, hsh₀, hsh₁]
        · show distSq x ((B a).curve s) = v
          rw [hsp, hpv]
  -- nor at the nearby times, as projection and time expand the surface there
  set P : SpaceTime →L[ℝ] (ℝ × ℝ) × ℝ :=
    (((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).prod (ContinuousLinearMap.snd ℝ _ ℝ)
  have hkey : ∀ z ∈ T.carrier ×ˢ T.carrier, ∀ᶠ w in 𝓝 (t, z), w.2.1 ∈ T.carrier →
      w.2.2 ∈ T.carrier → w.2.1.2 = w.1 → distSq x w.2.1.1 = v → P w.2.1 = P w.2.2 →
        w.2.1 = w.2.2 := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    by_cases hcase : y.2 = t ∧ distSq x y.1 = v ∧ P y = P z
    · obtain ⟨hyt, hyv, hPyz⟩ := hcase
      obtain ⟨hsh, htz⟩ := Prod.ext_iff.1 hPyz
      obtain rfl : y = z := hinj y hy z hz hyt hyv htz hsh
      obtain ⟨W, hW, hWinj⟩ : ∃ W ∈ 𝓝 y, InjOn P (T.carrier ∩ W) := by
        refine (T.isExpandedNear_of_tangentSpan hy P.contDiff fun w hw hPw => ?_).exists_injOn
        rw [P.fderiv] at hPw
        obtain ⟨hw₁, hw₂⟩ := Prod.ext_iff.1 hPw
        refine htr y hy hyt (by rw [hr2, ← hyv]; rfl) w hw (by simpa [P] using hw₂) ?_
        simp only [P, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
          comp_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero, Prod.fst_zero] at hw₁
        obtain ⟨e₀, e₁⟩ := hw₁
        simp only [PiLp.proj_apply] at e₀ e₁
        rw [e₀, e₁, mul_zero, mul_zero, add_zero]
      have h₁ : ∀ᶠ w in 𝓝 (t, y, y), w.2.1 ∈ W :=
        (continuous_fst.comp continuous_snd).tendsto' _ _ rfl |>.eventually hW
      have h₂ : ∀ᶠ w in 𝓝 (t, y, y), w.2.2 ∈ W :=
        (continuous_snd.comp continuous_snd).tendsto' _ _ rfl |>.eventually hW
      filter_upwards [h₁, h₂] with w h₁ h₂ hc₁ hc₂ _ _ hP
      exact hWinj ⟨hc₁, h₁⟩ ⟨hc₂, h₂⟩ hP
    · have hd : Continuous (distSq x) := by unfold distSq; fun_prop
      have hopen : IsOpen {w : ℝ × SpaceTime × SpaceTime |
          ¬ (w.2.1.2 = w.1 ∧ distSq x w.2.1.1 = v ∧ P w.2.1 = P w.2.2)} :=
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq
          (hd.comp (by fun_prop)) continuous_const).inter
            (isClosed_eq (by fun_prop) (by fun_prop)))).isOpen_compl
      filter_upwards [hopen.mem_nhds hcase] with w hw _ _ h₁ h₂ h₃
      exact absurd ⟨h₁, h₂, h₃⟩ hw
  filter_upwards [(T.isCompact.prod T.isCompact).eventually_forall_of_forall_eventually
    (P := fun τ z => z.1 ∈ T.carrier → z.2 ∈ T.carrier → z.1.2 = τ → distSq x z.1.1 = v →
      P z.1 = P z.2 → z.1 = z.2) hkey] with τ hτ p hp q hq hpt hrim hpq hsh
  refine hτ (p, q) ⟨hp, hq⟩ hp hq hpt (by rw [← hr2]; exact hrim) (Prod.ext ?_ ?_)
  · simpa [P, shadowPoint] using hsh
  · simpa [P] using hpq

end Canon.LinkCobordism
