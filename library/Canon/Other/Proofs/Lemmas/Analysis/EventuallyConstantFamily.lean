import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Smooth families of curves that end in a constant

When a smooth family of curves on a closed interval is such that each curve is, near the right end
of the interval, one and the same constant, then the family continued by this constant is smooth,
although the lengths of the constant parts need not be bounded below locally in the family: by
Baire's theorem they are so on a dense open set of parameters, and hence all derivatives vanish at
the right end.

## Main results

* `Canon.contDiffOn_continue_const`, `Canon.contMDiffOn_continue_const`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold

namespace Canon

universe u

variable {a b : ℝ} {U : Set ℝ}

section Normed

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {c : F}

/-- The continued family has the derivative of the family, continued by zero. -/
private lemma hasFDerivWithinAt_continue (hU : IsOpen U) (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ Icc a b))
    (hd : ∀ s ∈ U, (s, b) ∈ closure {q ∈ U ×ˢ Icc a b |
      f =ᶠ[𝓝[U ×ˢ Icc a b] q] fun _ => c}) :
    (∀ p ∈ U ×ˢ Ici a, HasFDerivWithinAt (fun p => if p.2 ≤ b then f p else c)
      (if p.2 ≤ b then fderivWithin ℝ f (U ×ˢ Icc a b) p else 0) (U ×ˢ Ici a) p) ∧
    ∀ s ∈ U, (s, b) ∈ closure {q ∈ U ×ˢ Icc a b |
      fderivWithin ℝ f (U ×ˢ Icc a b) =ᶠ[𝓝[U ×ˢ Icc a b] q] fun _ => 0} := by
  set A := U ×ˢ Icc a b
  set h := fun p : ℝ × ℝ => if p.2 ≤ b then f p else c
  have hu : UniqueDiffOn ℝ A := UniqueDiffOn.prod hU.uniqueDiffOn (uniqueDiffOn_Icc hab)
  have hd' : ∀ s ∈ U, (s, b) ∈ closure {q ∈ A |
      fderivWithin ℝ f A =ᶠ[𝓝[A] q] fun _ => 0} := fun s hs => by
    refine closure_mono ?_ (hd s hs)
    rintro q ⟨hq, he⟩
    refine ⟨hq, ?_⟩
    filter_upwards [eventually_eventually_nhdsWithin.2 he, self_mem_nhdsWithin] with y hy hyA
    rw [EventuallyEq.fderivWithin_eq hy (hy.self_of_nhdsWithin hyA), fderivWithin_const_apply]
  have heq : ∀ {G : Type u} [NormedAddCommGroup G] {g : ℝ × ℝ → G} {c : G}, ContinuousOn g A →
      ∀ s ∈ U, (s, b) ∈ closure {q ∈ A | g =ᶠ[𝓝[A] q] fun _ => c} → g (s, b) = c := by
    intro G _ g c hg s hs hcl
    have hm := ((hg (s, b) ⟨hs, right_mem_Icc.2 hab.le⟩).mono (sep_subset A _)).mem_closure_image
      hcl
    refine (isClosed_singleton.closure_subset_iff.2 ?_) hm
    rintro _ ⟨q, ⟨hq, he⟩, rfl⟩
    exact he.self_of_nhdsWithin hq
  refine ⟨?_, hd'⟩
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  rcases lt_trichotomy t b with htb | htb | htb
  · have hmem : A ∈ 𝓝[U ×ˢ Ici a] (s, t) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Iio.preimage continuous_snd).mem_nhds htb)] with y hy hy'
      exact ⟨hy.1, hy.2, le_of_lt hy'⟩
    have hsA : (s, t) ∈ A := ⟨hs, ht, htb.le⟩
    rw [if_pos htb.le]
    exact (((hf.differentiableOn (by simp)) _ hsA).hasFDerivWithinAt.mono_of_mem_nhdsWithin
      hmem).congr_of_eventuallyEq (eventually_of_mem hmem fun y hy => if_pos hy.2.2)
      (if_pos htb.le)
  · subst htb
    have hsA : (s, t) ∈ A := ⟨hs, ht, le_rfl⟩
    have h0 : fderivWithin ℝ f A (s, t) = 0 :=
      heq (hf.continuousOn_fderivWithin hu (by simp)) s hs (hd' s hs)
    have hc : f (s, t) = c := heq hf.continuousOn s hs (hd s hs)
    rw [if_pos le_rfl, h0]
    have h1 : HasFDerivWithinAt h (0 : ℝ × ℝ →L[ℝ] F) A (s, t) :=
      (h0 ▸ ((hf.differentiableOn (by simp)) _ hsA).hasFDerivWithinAt).congr
        (fun y hy => if_pos hy.2.2) (if_pos le_rfl)
    have h2 : HasFDerivWithinAt h (0 : ℝ × ℝ →L[ℝ] F) (U ×ˢ Ici t) (s, t) := by
      refine (hasFDerivWithinAt_const c _ _).congr (fun y hy => ?_) ((if_pos le_rfl).trans hc)
      rcases (show t ≤ y.2 from hy.2).eq_or_lt with he | he
      · obtain ⟨y₁, y₂⟩ := y
        dsimp only at he
        subst he
        exact (if_pos le_rfl).trans (heq hf.continuousOn _ hy.1 (hd _ hy.1))
      · exact if_neg (not_le.2 he)
    refine (h1.union h2).mono fun y hy => ?_
    rcases le_total y.2 t with he | he
    exacts [.inl ⟨hy.1, hy.2, he⟩, .inr ⟨hy.1, he⟩]
  · rw [if_neg (not_le.2 htb)]
    refine (hasFDerivWithinAt_const c _ _).congr_of_eventuallyEq ?_ (if_neg (not_le.2 htb))
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_Ioi.preimage continuous_snd).mem_nhds htb)] with y hy
    exact if_neg (not_le.2 hy)

/-- The continuation is smooth when the points near which the family is constant are dense on the
right edge. -/
private lemma contDiffOn_continue_of_dense (hU : IsOpen U) (hab : a < b) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {c : F},
      ContDiffOn ℝ ∞ f (U ×ˢ Icc a b) →
      (∀ s ∈ U, (s, b) ∈ closure {q ∈ U ×ˢ Icc a b |
        f =ᶠ[𝓝[U ×ˢ Icc a b] q] fun _ => c}) →
      ContDiffOn ℝ n (fun p => if p.2 ≤ b then f p else c) (U ×ˢ Ici a) := by
  induction n with
  | zero =>
    intro F _ _ f c hf hd
    exact contDiffOn_zero.2 fun p hp =>
      ((hasFDerivWithinAt_continue hU hab hf hd).1 p hp).continuousWithinAt
  | succ n ih =>
    intro F _ _ f c hf hd
    obtain ⟨h1, h2⟩ := hasFDerivWithinAt_continue hU hab hf hd
    have hu : UniqueDiffOn ℝ (U ×ˢ Ici a) := UniqueDiffOn.prod hU.uniqueDiffOn (uniqueDiffOn_Ici a)
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderivWithin (fun p hp => (h1 p hp).differentiableWithinAt)
      (by simp) ?_
    refine (ih (hf.fderivWithin (UniqueDiffOn.prod hU.uniqueDiffOn (uniqueDiffOn_Icc hab))
      (by exact_mod_cast le_top)) h2).congr fun p hp => ?_
    exact (h1 p hp).fderivWithin (hu p hp)

/-- A smooth family of curves on `[a, b]`, each of which is near `b` the constant `c`, continues
smoothly by this constant. -/
theorem contDiffOn_continue_const (hU : IsOpen U) (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ Icc a b))
    (hev : ∀ s ∈ U, ∀ᶠ t in 𝓝[≤] b, f (s, t) = c) :
    ContDiffOn ℝ ∞ (fun p => if p.2 ≤ b then f p else c) (U ×ˢ Ici a) := by
  refine contDiffOn_infty.2 fun n => contDiffOn_continue_of_dense hU hab n hf fun s₀ hs₀ => ?_
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU s₀ hs₀
  set r' := min (r / 2) (ε / 2) with hr'
  have hr'0 : 0 < r' := lt_min (half_pos hr) (half_pos hε)
  have hK : Icc (s₀ - r') (s₀ + r') ⊆ U := fun s hs => hsub <| by
    rw [Metric.mem_ball, Real.dist_eq]
    have := min_le_left (r / 2) (ε / 2)
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  set g : ℝ → ℝ := fun s => projIcc (s₀ - r') (s₀ + r') (by linarith) s
  have hg : Continuous g := continuous_subtype_val.comp continuous_projIcc
  have hgU : ∀ s, g s ∈ U := fun s => hK (projIcc _ _ _ s).2
  set S : ℕ → Set ℝ := fun m =>
    ⋂ t ∈ Icc a b ∩ Ici (b - 1 / (m + 1)), {s | f (g s, t) = c}
  have hclosed : ∀ m, IsClosed (S m) := fun m => isClosed_biInter fun t ht =>
    isClosed_singleton.preimage (hf.continuousOn.comp_continuous (hg.prodMk continuous_const)
      fun s => ⟨hgU s, ht.1⟩)
  have hcover : ⋃ m, S m = univ := eq_univ_of_forall fun s => by
    obtain ⟨l, hl, hlsub⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 (hev (g s) (hgU s))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (show l < b from hl))
    refine mem_iUnion.2 ⟨m, mem_iInter₂.2 fun t ht => hlsub ⟨?_, ht.1.2⟩⟩
    linarith [show b - 1 / ((m : ℝ) + 1) ≤ t from ht.2]
  obtain ⟨s, hs, hsI⟩ := (dense_iUnion_interior_of_closed hclosed hcover).exists_mem_open
    (isOpen_Ioo (a := s₀ - r') (b := s₀ + r')) (nonempty_Ioo.2 (by linarith))
  obtain ⟨m, hm⟩ := mem_iUnion.1 hs
  refine ⟨(s, b), ⟨⟨hK (Ioo_subset_Icc_self hsI), right_mem_Icc.2 hab.le⟩, ?_⟩, ?_⟩
  · have hnhds : (interior (S m) ∩ Ioo (s₀ - r') (s₀ + r')) ×ˢ Ioi (b - 1 / ((m : ℝ) + 1)) ∈
        𝓝 (s, b) :=
      ((isOpen_interior.inter isOpen_Ioo).prod isOpen_Ioi).mem_nhds ⟨⟨hm, hsI⟩, by
        simp only [mem_Ioi, sub_lt_self_iff]; positivity⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds] with p hp hp'
    have :=
      mem_iInter₂.1 (interior_subset hp'.1.1) p.2 ⟨hp.2, mem_Ici.2 (le_of_lt (mem_Ioi.1 hp'.2))⟩
    rwa [mem_ofPred_eq, show g p.1 = p.1 from congrArg Subtype.val
      (projIcc_of_mem _ (Ioo_subset_Icc_self hp'.1.2))] at this
  · rw [Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_lt ?_ hε
    have := min_le_right (r / 2) (ε / 2)
    rw [abs_lt]
    constructor <;> linarith [hsI.1, hsI.2]

end Normed

section Manifold

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N]

/-- A smooth family of curves on `[a, b]` in a manifold, each of which is near `b` the constant
`c`, continues smoothly by this constant. -/
theorem contMDiffOn_continue_const {f : ℝ × ℝ → N} {c : N} (hab : a < b)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ f (univ ×ˢ Icc a b))
    (hev : ∀ s, ∀ᶠ t in 𝓝[≤] b, f (s, t) = c) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun p => if p.2 ≤ b then f p else c) (univ ×ˢ Ici a) := by
  have hb : ∀ s, f (s, b) = c := fun s => (hev s).self_of_nhdsWithin (mem_Iic.2 le_rfl)
  rintro ⟨s, t⟩ ⟨-, ht⟩
  rcases lt_trichotomy t b with htb | htb | htb
  · have hmem : univ ×ˢ Icc a b ∈ 𝓝[univ ×ˢ Ici a] (s, t) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Iio.preimage continuous_snd).mem_nhds htb)] with y hy hy'
      exact ⟨hy.1, hy.2, le_of_lt hy'⟩
    exact ((hf _ ⟨mem_univ _, ht, htb.le⟩).congr (fun y hy => if_pos hy.2.2)
      (if_pos htb.le)).mono_of_mem_nhdsWithin hmem
  · subst htb
    set φ := extChartAt J c
    have hsrc : f ⁻¹' φ.source ∈ 𝓝[univ ×ˢ Icc a t] (s, t) :=
      (hf.continuousOn _ ⟨mem_univ _, ht, le_rfl⟩).preimage_mem_nhdsWithin
        ((hb s).symm ▸ extChartAt_source_mem_nhds c)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hsrc
    set a' := max a (t - r / 2)
    have ha' : a' < t := max_lt hab (by linarith)
    set V := Ioo (s - r) (s + r)
    have hV : ∀ p ∈ V ×ˢ Icc a' t, p ∈ univ ×ˢ Icc a t ∧ f p ∈ φ.source := fun p hp => by
      have hp' : p ∈ univ ×ˢ Icc a t :=
        ⟨mem_univ _, le_trans (le_max_left _ _) hp.2.1, hp.2.2⟩
      refine ⟨hp', hball ⟨?_, hp'⟩⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have := le_max_right a (t - r / 2)
      refine max_lt (abs_lt.2 ⟨?_, ?_⟩) (abs_lt.2 ⟨?_, ?_⟩) <;>
        linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have hφ : ContMDiffOn J 𝓘(ℝ, E) ∞ φ φ.source := by
      rw [extChartAt_source]; exact contMDiffOn_extChartAt
    have hF : ContDiffOn ℝ ∞ (φ ∘ f) (V ×ˢ Icc a' t) :=
      (hφ.comp (hf.mono fun p hp => (hV p hp).1) fun p hp => (hV p hp).2).contDiffOn
    have hG := contDiffOn_continue_const isOpen_Ioo ha' hF (c := φ c) fun s' _ =>
      (hev s').mono fun t' ht' => congrArg φ ht'
    have hm : V ×ˢ Ici a' ∈ 𝓝[univ ×ˢ Ici a] (s, t) := by
      filter_upwards [nhdsWithin_le_nhds (((isOpen_Ioo (a := s - r) (b := s + r)).prod
        (isOpen_Ioi (a := a'))).mem_nhds ⟨⟨by linarith, by linarith⟩, ha'⟩)] with y hy
      exact ⟨hy.1, mem_Ici.2 (le_of_lt (mem_Ioi.1 hy.2))⟩
    have hmaps : MapsTo (fun p => if p.2 ≤ t then (φ ∘ f) p else φ c) (V ×ˢ Ici a') φ.target :=
      fun p hp => by
        show (if p.2 ≤ t then (φ ∘ f) p else φ c) ∈ φ.target
        split_ifs with h
        exacts [φ.map_source (hV p ⟨hp.1, hp.2, h⟩).2,
          φ.map_source (mem_extChartAt_source c)]
    refine ((((contMDiffOn_extChartAt_symm c).comp hG.contMDiffOn hmaps).congr fun p hp => ?_)
      (s, t) ⟨⟨by linarith, by linarith⟩, mem_Ici.2 ha'.le⟩).mono_of_mem_nhdsWithin hm
    show (if p.2 ≤ t then f p else c) = φ.symm (if p.2 ≤ t then (φ ∘ f) p else φ c)
    split_ifs with h
    exacts [(φ.left_inv (hV p ⟨hp.1, hp.2, h⟩).2).symm,
      (φ.left_inv (mem_extChartAt_source c)).symm]
  · refine (contMDiffWithinAt_const (c := c)).congr_of_eventuallyEq ?_ (if_neg (not_le.2 htb))
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_Ioi.preimage continuous_snd).mem_nhds htb)] with y hy
    exact if_neg (not_le.2 hy)

end Manifold

end Canon

end
