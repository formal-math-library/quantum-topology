import Canon.Other.Proofs.Lemmas.Knot.Tube.DiscCutoff
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CircleExchange

/-!
# Twisting the coordinates of exchanges

Whether exchanges in coordinates are trivial only depends on the differential of the coordinates
along the axis. It carries over from the coordinates given a full twist to the coordinates
themselves: away from the wall of the twist the exchange is the twisted one with a framed circle
deleted by surgery from both links.

## Main results

* `Canon.IsFrameMap.hasTrivialExchanges_iff_of_eventuallyEq`
* `Canon.HasTrivialExchanges.of_fullTwist`
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology
open Canon.GaussIntegral

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Off the wall a full twist keeps the orientation. -/
lemma det_fderiv_fullTwist (k : ℤ) {p : E} (hp : p ∉ twistWall) :
    (fderiv ℝ (fullTwist k) p).det = 1 := by
  set T := fderiv ℝ (fullTwist k) p with hT
  have hbasis : triple (T (EuclideanSpace.single 0 1)) (T (EuclideanSpace.single 1 1))
      (T (EuclideanSpace.single 2 1)) = T.det := by
    rw [triple_map]
    simp [triple_def]
  have hc : Continuous fun q : E => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
  have hd := ((contDiffAt_fullTwist k hp).differentiableAt (by simp)).hasFDerivAt
  by_cases hr : p 0 ^ 2 + p 1 ^ 2 < 1
  · set θ : ℝ → ℝ := fun z => 2 * π * k * smoothTransition ((z + 1) / 2) with hθ
    have hθd : DifferentiableAt ℝ θ (p 2) :=
      (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).comp
        ((differentiable_id.add_const 1).div_const 2)).const_mul _ _
    have key : ∀ v : E, T v = rotateVertical (θ (p 2)) v + (deriv θ (p 2) * v 2) •
        !₂[-(sin (θ (p 2)) * p 0 + cos (θ (p 2)) * p 1),
          cos (θ (p 2)) * p 0 - sin (θ (p 2)) * p 1, 0] := by
      intro v
      have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have hl0 : Tendsto (fun s : ℝ => p + s • v) (𝓝 0) (𝓝 p) := by
        simpa using hl.continuousAt.tendsto
      have h := hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      have hco : ∀ i, HasDerivAt (fun s : ℝ => (p + s • v) i) (v i) 0 := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
      have hang : HasDerivAt (fun s : ℝ => θ ((p + s • v) 2)) (deriv θ (p 2) * v 2) 0 :=
        hθd.hasDerivAt.comp_of_eq (0 : ℝ) (hco 2) (by simp)
      have heq : (fullTwist k ∘ fun s : ℝ => p + s • v) =ᶠ[𝓝 0]
          fun s => rotateVertical (θ ((p + s • v) 2)) (p + s • v) := by
        filter_upwards [hl0.eventually (hc.continuousAt.eventually (gt_mem_nhds hr))] with s hs
        exact if_pos hs
      have h2 := h.congr_of_eventuallyEq heq.symm
      ext i
      refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h2).unique ?_
      fin_cases i
      · refine (((hang.cos.mul (hco 0)).sub (hang.sin.mul (hco 1))).congr_deriv ?_)
          |>.congr_of_eventuallyEq (.of_forall fun s => ?_)
        · simp; ring
        · simp
      · refine (((hang.sin.mul (hco 0)).add (hang.cos.mul (hco 1))).congr_deriv ?_)
          |>.congr_of_eventuallyEq (.of_forall fun s => ?_)
        · simp; ring
        · simp
      · refine ((hco 2).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
        · simp
        · simp
    rw [← hbasis, key, key, key]
    simp [triple_def]
    linear_combination sin_sq_add_cos_sq (θ (p 2))
  · have he : fullTwist k =ᶠ[𝓝 p] id := by
      rcases (not_lt.1 hr).eq_or_lt with h | h
      · have hz : 1 < |p 2| := lt_of_not_ge fun hz => hp ⟨h.symm, hz⟩
        filter_upwards [(by fun_prop : Continuous fun q : E => |q 2|).continuousAt.eventually
          (lt_mem_nhds hz)] with q hq using fullTwist_of_one_le_abs k hq.le
      · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with q hq using
          fullTwist_of_one_le_radius k hq.le
    rw [← hbasis, hT, he.fderiv_eq, fderiv_id]
    simp [triple_def]

/-- Off the wall the opposite twist undoes the differential of a twist. -/
lemma fderiv_fullTwist_neg_apply (k : ℤ) {p : E} (hp : p ∉ twistWall) (v : E) :
    fderiv ℝ (fullTwist (-k)) (fullTwist k p) (fderiv ℝ (fullTwist k) p v) = v := by
  have h : fullTwist (-k) ∘ fullTwist k = id := funext fun q => by simp [fullTwist_fullTwist]
  have hc := fderiv_comp p
    ((contDiffAt_fullTwist (-k) ((fullTwist_mem_twistWall_iff k p).not.2 hp)).differentiableAt
      (by simp)) ((contDiffAt_fullTwist k hp).differentiableAt (by simp))
  rw [h, fderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- Frame maps that agree near the axis have trivial exchanges together. -/
theorem IsFrameMap.hasTrivialExchanges_iff_of_eventuallyEq {G G' : ℝ → ℂ → E} (hG : IsFrameMap G)
    (hG' : IsFrameMap G') {δ : ℝ} (hδ : 0 < δ) (h : ∀ x w, ‖w‖ < δ → G' x w = G x w) :
    HasTrivialExchanges G' ↔ HasTrivialExchanges G := by
  have hev : ∀ x, uncurry G' =ᶠ[𝓝 (x, (0 : ℂ))] uncurry G := fun x => by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (show ‖((x, (0 : ℂ)) : ℝ × ℂ).2‖ < δ by simpa using hδ)] with q hq using h _ _ hq
  rw [hG'.iff_linFrame isFamilyInvariant_hasTrivialExchanges,
    hG.iff_linFrame isFamilyInvariant_hasTrivialExchanges]
  have e1 : (fun x => G' x 0) = fun x => G x 0 := funext fun x => h x 0 (by simpa using hδ)
  have e2 : frameField G' = frameField G := funext fun x => by
    simp only [frameField, (hev x).fderiv_eq]
  have e3 : (fun x => fderiv ℝ (uncurry G') (x, 0) (0, Complex.I)) =
      fun x => fderiv ℝ (uncurry G) (x, 0) (0, Complex.I) := funext fun x => by
    rw [(hev x).fderiv_eq]
  rw [e1, e2, e3]

/-- Translation back by `v` followed by a squeeze of the heights by the factor `h`, reached from
the identity. -/
def squeezeMotion (v : E) {h : ℝ} (hh : 0 < h) : AmbientIsotopy where
  toFun u p := !₂[p 0 - smoothTransition u * v 0, p 1 - smoothTransition u * v 1,
    (p 2 - smoothTransition u * v 2) / (1 - smoothTransition u * (1 - h))]
  invFun u p := !₂[p 0 + smoothTransition u * v 0, p 1 + smoothTransition u * v 1,
    p 2 * (1 - smoothTransition u * (1 - h)) + smoothTransition u * v 2]
  smooth := contDiff_euclidean.2 fun i => by
    have hσ : ContDiff ℝ ∞ fun q : ℝ × E => smoothTransition q.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hp : ∀ j, ContDiff ℝ ∞ fun q : ℝ × E => q.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
    fin_cases i <;> simp [uncurry]
    · exact (hp 0).sub (hσ.mul contDiff_const)
    · exact (hp 1).sub (hσ.mul contDiff_const)
    · exact ((hp 2).sub (hσ.mul contDiff_const)).div (contDiff_const.sub (hσ.mul contDiff_const))
        fun q => (squeeze_pos hh q.1).ne'
  smooth_inv := contDiff_euclidean.2 fun i => by
    have hσ : ContDiff ℝ ∞ fun q : ℝ × E => smoothTransition q.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hp : ∀ j, ContDiff ℝ ∞ fun q : ℝ × E => q.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
    fin_cases i <;> simp [uncurry]
    · exact (hp 0).add (hσ.mul contDiff_const)
    · exact (hp 1).add (hσ.mul contDiff_const)
    · exact ((hp 2).mul (contDiff_const.sub (hσ.mul contDiff_const))).add (hσ.mul contDiff_const)
  left_inv u p := by
    have := (squeeze_pos hh u).ne'
    ext i
    fin_cases i <;> simp
    field_simp; ring
  right_inv u p := by
    have := (squeeze_pos hh u).ne'
    ext i
    fin_cases i <;> simp
    field_simp
  map_zero p := by
    ext i
    fin_cases i <;> simp
where
  squeeze_pos {h : ℝ} (hh : 0 < h) (u : ℝ) : 0 < 1 - smoothTransition u * (1 - h) := by
    rcases (smoothTransition.le_one u).eq_or_lt with h1 | h1
    · rw [h1]; linarith
    · nlinarith [smoothTransition.nonneg u]

lemma squeezeMotion_mem_twistWall {v : E} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {u : ℝ} {p : E}
    (hp : (squeezeMotion v hh).toFun u p ∈ twistWall) :
    p - smoothTransition u • v ∈ twistWall ∧
      (u = 1 → (p - v) 0 ^ 2 + (p - v) 1 ^ 2 = 1 ∧ |(p - v) 2| ≤ h) := by
  obtain ⟨h1, h2⟩ := hp
  set c := 1 - smoothTransition u * (1 - h) with hc
  have hc0 : 0 < c := squeezeMotion.squeeze_pos hh u
  have hc1 : c ≤ 1 := by
    simp only [hc]; nlinarith [smoothTransition.nonneg u]
  simp [squeezeMotion, ← hc, abs_div, abs_of_pos hc0, div_le_one hc0] at h1 h2
  refine ⟨⟨by simpa using h1, by simpa using h2.trans hc1⟩, fun hu => ?_⟩
  subst hu
  have hch : c = h := by simp [hc]
  simp [smoothTransition.one_of_one_le le_rfl] at h1 h2
  exact ⟨by simpa using h1, by simpa [hch] using h2⟩

/-- Finitely many closed curves miss some small translate of the unit circle. -/
lemma exists_translate_disjoint {ι : Type*} [Finite ι] (c : ι → ℝ → E)
    (hc : ∀ k, ContDiff ℝ ∞ (c k)) (hp : ∀ k, Periodic (c k) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : E, ‖v‖ < δ ∧ ∀ k t θ, c k t ≠ v + HopfPair.horizontalCircle θ := by
  have hH : ContDiff ℝ ∞ HopfPair.horizontalCircle :=
    contDiff_euclidean.2 fun j => by fin_cases j <;> simp [HopfPair.horizontalCircle] <;> fun_prop
  set f : ι → ℝ × ℝ → E := fun k q => c k q.1 - HopfPair.horizontalCircle q.2
  have hf : ∀ k, ContDiff ℝ ∞ (f k) := fun k =>
    ((hc k).comp contDiff_fst).sub (hH.comp contDiff_snd)
  have hrg : ∀ k, range (f k) = f k '' (Icc 0 1 ×ˢ Icc 0 1) := fun k => by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨⟨t, θ⟩, rfl⟩
    obtain ⟨t', ht', e1⟩ := (hp k).exists_mem_Ico₀ one_pos t
    obtain ⟨θ', hθ', e2⟩ := HopfPair.periodic_horizontalCircle.exists_mem_Ico₀ one_pos θ
    exact ⟨(t', θ'), ⟨Ico_subset_Icc_self ht', Ico_subset_Icc_self hθ'⟩, by simp [f, e1, e2]⟩
  have hopen : ∀ k, IsOpen (range (f k))ᶜ := fun k => by
    rw [hrg]
    exact ((isCompact_Icc.prod isCompact_Icc).image (hf k).continuous).isClosed.isOpen_compl
  have hdense : Dense (⋂ k, (range (f k))ᶜ) := dense_iInter_of_isOpen hopen fun k =>
    ((hf k).of_le (by simp)).dense_compl_range_of_finrank_lt_finrank (by simp)
  obtain ⟨v, hv, hvd⟩ := hdense.exists_dist_lt (0 : E) hδ
  refine ⟨v, by simpa [dist_eq_norm] using hvd, fun k t θ e => mem_iInter.1 hv k ⟨(t, θ), ?_⟩⟩
  simp [f, e]

/-- A compact set that misses the circle of centre `v` misses its thin wall. -/
lemma exists_height_disjoint {S : Set E} (hS : IsCompact S) {v : E}
    (hv : ∀ p ∈ S, ∀ θ, p ≠ v + HopfPair.horizontalCircle θ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∀ p ∈ S, (p - v) 0 ^ 2 + (p - v) 1 ^ 2 = 1 → h < |(p - v) 2| := by
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ S, (p - v) 0 ^ 2 + (p - v) 1 ^ 2 ≠ 1 ∨ h < |(p - v) 2| := by
    refine hS.eventually_forall_of_forall_eventually fun p hp => ?_
    by_cases he : (p - v) 0 ^ 2 + (p - v) 1 ^ 2 = 1
    · have hz : 0 < |(p - v) 2| := abs_pos.2 fun hz => by
        obtain ⟨θ, hθ⟩ : p - v ∈ range HopfPair.horizontalCircle := by
          rw [SurgeryExamples.range_horizontalCircle]; exact ⟨he, hz⟩
        exact hv p hp θ (by rw [hθ]; abel)
      have hc : Continuous fun q : ℝ × E => |(q.2 - v) 2| - q.1 := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < |(p - v) 2| - 0 by
        simpa using hz))] with q hq
      exact Or.inr (by linarith)
    · have hc : Continuous fun q : ℝ × E => (q.2 - v) 0 ^ 2 + (q.2 - v) 1 ^ 2 := by fun_prop
      filter_upwards [hc.continuousAt.eventually_ne (x := ((0 : ℝ), p)) he] with q hq
      exact Or.inl hq
  obtain ⟨h, hh, hpos, h1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨h, hpos, h1.le, fun p hp he => (hh p hp).resolve_left (not_not.2 he)⟩

/-- Coordinates whose axis misses the wall keep a uniform distance from it near the axis. -/
lemma exists_tube_dist_wall {G : ℝ → ℂ → E} (hG : IsFrameMap G)
    (hwall : ∀ x, G x 0 ∉ twistWall) : ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧
      ∀ x w, ‖w‖ ≤ ρ → ∀ q ∈ twistWall, δ < dist (G x w) q := by
  have hcl : IsClosed twistWall :=
    (isClosed_eq (f := fun p : E => p 0 ^ 2 + p 1 ^ 2) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun p : E => |p 2|) (by fun_prop) continuous_const)
  have hne : twistWall.Nonempty := ⟨!₂[1, 0, 0], by simp [twistWall]⟩
  have hev : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : ℝ)), ∀ x ∈ Icc (0 : ℝ) 1,
      z.2 < Metric.infDist (G x z.1) twistWall := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun q : (ℂ × ℝ) × ℝ => Metric.infDist (G q.2 q.1.1) twistWall - q.1.2 :=
      ((Metric.continuous_infDist_pt _).comp
        (hG.contDiff.continuous.comp (continuous_snd.prodMk continuous_fst.fst))).sub
          continuous_fst.snd
    have hpos : 0 < Metric.infDist (G x 0) twistWall - 0 := by
      rw [sub_zero]; exact (hcl.notMem_iff_infDist_pos hne).1 (hwall x)
    filter_upwards [(hc.tendsto (((0 : ℂ), (0 : ℝ)), x)).eventually (lt_mem_nhds hpos)] with q hq
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, ε / 2, half_pos hε, half_pos hε, fun x w hw q hq => ?_⟩
  have hx := Int.fract_nonneg x
  have := hball (y := (w, ε / 2)) (by
    rw [dist_eq_norm, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs, abs_of_pos (half_pos hε),
      max_lt_iff]
    exact ⟨lt_of_le_of_lt hw (by linarith), by linarith⟩) (Int.fract x)
    ⟨hx, (Int.fract_lt_one x).le⟩
  have hfr : G (Int.fract x) w = G x w := by
    have h : Periodic (fun y => G y w) 1 := fun y => hG.periodic y w
    show G (x - ⌊x⌋) w = G x w
    simpa using h.sub_int_mul_eq (x := x) ⌊x⌋
  rw [hfr] at this
  exact this.trans_le (Metric.infDist_le_dist_of_mem hq)

/-- A framing of the circle of framing number `m = ±1`. -/
def circleField (m : ℤ) : ℝ → E :=
  if m = 1 then CircleFraming.untwistedField else CircleFraming.twistField

/-- A circle with framing `m`, as a link. -/
def framedCircle (m : ℤ) : SpatialFramedLink :=
  if m = 1 then CircleFraming.plusUnknot else CircleFraming.twistedUnknot

lemma framedCircle_spec {m : ℤ} (hm : m = 1 ∨ m = -1) :
    (framedCircle m).numComponents = 1 ∧
      ∀ i, (framedCircle m).curve i = HopfPair.horizontalCircle ∧
        (framedCircle m).framing i = circleField m ∧ (framedCircle m).framingNumber i = m := by
  rcases hm with rfl | rfl
  · rw [show framedCircle 1 = CircleFraming.plusUnknot from if_pos rfl]
    exact ⟨rfl, fun i => ⟨CircleFraming.curve_unlink_one i, (if_pos rfl).symm,
      CircleFraming.framingNumber_plusUnknot i⟩⟩
  · rw [show framedCircle (-1) = CircleFraming.twistedUnknot from if_neg (by norm_num)]
    exact ⟨rfl, fun i => ⟨CircleFraming.curve_unlink_one i, (if_neg (by norm_num)).symm,
      CircleFraming.framingNumber_twistedUnknot i⟩⟩

/-- A point of the circle is on the wall. -/
lemma horizontalCircle_mem_twistWall (t : ℝ) : HopfPair.horizontalCircle t ∈ twistWall := by
  simp [twistWall, HopfPair.horizontalCircle]

namespace SpatialFramedLink

/-- A component on the circle with its framing of number `m` has framing number `m`. -/
lemma framingNumber_eq_of_circleField {A : SpatialFramedLink} {i : Fin A.numComponents} {m : ℤ}
    (hm : m = 1 ∨ m = -1) (hc : ∀ t, A.curve i t = HopfPair.horizontalCircle t)
    (hf : A.framing i = circleField m) : A.framingNumber i = m := by
  obtain ⟨hU, hUi⟩ := framedCircle_spec hm
  have := (framedCircle m).hasPushOffLinking_framingNumber (i := ⟨0, by rw [hU]; exact one_pos⟩)
  rw [(hUi _).1, (hUi _).2.1, (hUi _).2.2, ← funext hc, ← hf] at this
  exact framingNumber_eq_of_hasPushOffLinking _ _ this

/-- A link that misses the wall is surgery on its twist with a framed circle added. -/
theorem exists_circle_added (F : SpatialFramedLink) {m : ℤ} (hm : m = 1 ∨ m = -1)
    (hw : ∀ k t, F.curve k t ∉ twistWall) :
    ∃ J : SpatialFramedLink, J.IsFennRourkeEquivalent F ∧
      ∃ e : Option (Fin F.numComponents) ≃ Fin J.numComponents,
        (∀ t, J.curve (e none) t = HopfPair.horizontalCircle t) ∧
        J.framing (e none) = circleField m ∧
        ∀ k t, J.curve (e (some k)) t = fullTwist m (F.curve k t) ∧
          J.framing (e (some k)) t = fderiv ℝ (fullTwist m) (F.curve k t) (F.framing k t) := by
  obtain ⟨hU, hUi⟩ := framedCircle_spec hm
  set U := framedCircle m
  have hUc : ∀ i t, U.curve i t ∈ twistWall := fun i t => by
    rw [(hUi i).1]; exact horizontalCircle_mem_twistWall t
  have hap : F.IsApart U := fun i j s t e => hw i s (e ▸ hUc j t)
  let eJ : Option (Fin F.numComponents) ≃ Fin (F.numComponents + U.numComponents) :=
    (finSuccEquiv' (Fin.last _)).symm.trans (finCongr (by rw [hU]))
  have heJ : ∀ k, eJ (some k) = Fin.castAdd U.numComponents k := fun k => by
    apply Fin.ext; simp [eJ]
  have heN : eJ none = Fin.natAdd F.numComponents ⟨0, by rw [hU]; exact one_pos⟩ := by
    apply Fin.ext; simp [eJ]
  have hwJ : ∀ k t, (F.join U hap).curve (eJ (some k)) t ∉ twistWall := fun k t => by
    rw [heJ, join_curve_left]; exact hw k t
  set A := (F.join U hap).fullTwisted m F.numComponents eJ hwJ
  have hAc : ∀ (k : Fin F.numComponents) t, A.curve k t = fullTwist m (F.curve k t) ∧
      A.framing k t = fderiv ℝ (fullTwist m) (F.curve k t) (F.framing k t) := fun k t => by
    show fullTwist m ((F.join U hap).curve (eJ (some k)) t) = _ ∧
      fderiv ℝ (fullTwist m) ((F.join U hap).curve (eJ (some k)) t)
        ((F.join U hap).framing (eJ (some k)) t) = _
    rw [heJ, join_curve_left, join_framing_left]
    exact ⟨rfl, rfl⟩
  have hapA : A.IsApart U := fun i j s t e => hw i s <|
    (fullTwist_mem_twistWall_iff m _).1 <| by rw [← (hAc i s).1, e]; exact hUc j t
  let e : Option (Fin F.numComponents) ≃ Fin (A.join U hapA).numComponents := eJ
  have hn : (A.join U hapA).curve (e none) = HopfPair.horizontalCircle ∧
      (A.join U hapA).framingNumber (e none) = m := by
    refine ⟨?_, ?_⟩
    · show (A.join U hapA).curve (eJ none) = _
      rw [heN]; exact (join_curve_right hapA _).trans (hUi _).1
    · have := U.hasPushOffLinking_framingNumber (i := ⟨0, by rw [hU]; exact one_pos⟩)
      rw [(hUi _).2.2] at this
      refine framingNumber_eq_of_hasPushOffLinking _ _ ?_
      show HasPushOffLinking ((A.join U hapA).curve (eJ none)) ((A.join U hapA).framing (eJ none)) m
      rw [heN]
      erw [join_curve_right, join_framing_right]
      exact this
  have hF : (A.join U hapA).framing (e none) = circleField m := by
    show (A.join U hapA).framing (eJ none) = _
    rw [heN]; exact (join_framing_right hapA _).trans (hUi _).2.1
  have hs : ∀ k t, (A.join U hapA).curve (e (some k)) t = fullTwist m (F.curve k t) ∧
      (A.join U hapA).framing (e (some k)) t =
        fderiv ℝ (fullTwist m) (F.curve k t) (F.framing k t) := fun k t => by
    show (A.join U hapA).curve (eJ (some k)) t = _ ∧ (A.join U hapA).framing (eJ (some k)) t = _
    rw [heJ]
    erw [join_curve_left, join_framing_left]
    exact hAc k t
  refine ⟨A.join U hapA, .rel _ _ (Or.inr (Or.inl ⟨_, F, (isIsotopic_refl _).isIsotopicUnoriented,
    ⟨e, m, hm, ?_, hn.2, fun k t => ⟨?_, ?_, ?_⟩⟩, (isIsotopic_refl _).isIsotopicUnoriented⟩)),
    e, fun t => congrFun hn.1 t, hF, hs⟩
  · exact (congrArg Set.range hn.1).trans SurgeryExamples.range_horizontalCircle
  · rw [(hs k t).1, fullTwist_mem_twistWall_iff]; exact hw k t
  · rw [(hs k t).1, fullTwist_fullTwist]; simp
  · rw [(hs k t).1, (hs k t).2, fderiv_fullTwist_neg_apply m (hw k t)]

/-- A full twist carries an exchange off the wall to an exchange, a framed circle being added to
both links. -/
theorem IsTubeExchange.exists_twist {G G' : ℝ → ℂ → E} {L L' : SpatialFramedLink} {m : ℤ}
    (hm : m = 1 ∨ m = -1) (h : IsTubeExchange G L L') (hG' : IsFrameMap G')
    (hoff : ∀ x w, ‖w‖ < 3 → G x w ∉ twistWall)
    (he : ∀ x w, ‖w‖ < 3 → G' x w = fullTwist m (G x w))
    (hw : ∀ k t, L.curve k t ∉ twistWall) (hw' : ∀ k t, L'.curve k t ∉ twistWall) :
    ∃ J J', J.IsFennRourkeEquivalent L ∧ J'.IsFennRourkeEquivalent L' ∧
      IsTubeExchange G' J J' := by
  obtain ⟨e, i, j, σ, h⟩ := h
  obtain ⟨J, hJ, a, ha0, haf, ha⟩ := L.exists_circle_added hm hw
  obtain ⟨J', hJ', a', ha0', haf', ha'⟩ := L'.exists_circle_added hm hw'
  refine ⟨J, J', hJ, hJ', ?_⟩
  set T := fullTwist m
  have hTd : ∀ p : ℝ × ℂ, ‖p.2‖ < 3 → ∀ v, fderiv ℝ (uncurry G') p v =
      fderiv ℝ T (uncurry G p) (fderiv ℝ (uncurry G) p v) := fun p hp v => by
    have hev : uncurry G' =ᶠ[𝓝 p] T ∘ uncurry G := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
      exact he _ _ hq
    rw [hev.fderiv_eq, fderiv_comp p ((contDiffAt_fullTwist m (hoff _ _ hp)).differentiableAt
      (by simp)) (h.isFrameMap.contDiff.differentiable (by simp) p)]
    rfl
  let E' : Fin J.numComponents ≃ Fin J'.numComponents :=
    a.symm.trans ((Equiv.optionCongr e).trans a')
  have hE : ∀ k, E' (a (some k)) = a' (some (e k)) := fun k => by simp [E']
  have hin : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ∀ p, p = nearArc (8 * u - 2) ∨ p = farArc (8 * u - 2) →
      uncurry G' p = T (uncurry G p) ∧
        tubeNormal G' p = fderiv ℝ T (uncurry G p) (tubeNormal G p) := fun u hu p hp => by
    have : ‖p.2‖ < 3 := by
      have := arcRadius_le_two (y := 8 * u - 2) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      rcases hp with rfl | rfl <;>
        simp only [nearArc, farArc, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (arcRadius_pos _)] <;> linarith
    exact ⟨he _ _ this, hTd p this _⟩
  have hjne : a (some i) ≠ a (some j) := fun hc =>
    h.ne (Option.some_injective _ (a.injective hc))
  have hTm : ∀ {k : Fin L.numComponents} {t x : ℝ} {w : ℂ}, ‖w‖ < 2 →
      T (L.curve k t) = G' x w → L.curve k t = G x w := fun {k t x w} hw2 hc =>
    fullTwist_injective m (hc.trans (he x w (by linarith)))
  refine ⟨E', a (some i), a (some j), σ, hjne, h.sign, hG',
      ⟨fun p hp q hq hpq => ?_, fun p hp => ?_⟩,
    ?_, ?_, fun k hk => ?_, fun k hki hkj t x w hw2 hc => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun u hu x w hw2 hc => ?_⟩
  · refine h.embedded.1 p hp q hq (fullTwist_injective m ?_)
    exact (he _ _ hp).symm.trans (hpq.trans (he _ _ hq))
  · intro v v' hv
    rw [hTd p hp, hTd p hp] at hv
    exact h.embedded.2 p hp (fderiv_fullTwist_injective m (hoff _ _ hp) hv)
  · funext t
    rw [(ha j t).1, he t 0 (by norm_num), h.axis]
  · obtain ⟨W, hW, hWf, hW0, hW1⟩ := h.axis_framing
    refine ⟨fun s t => fderiv ℝ T (L.curve j t) (W s t), ?_, fun s => ⟨?_, fun t => ?_, ?_⟩, ?_, ?_⟩
    · exact contDiff_iff_contDiffAt.2 fun q =>
        (((contDiffAt_fullTwist m (hw j q.2)).fderiv_right (m := ∞) (by simp)).comp q
          ((L.smooth j).comp contDiff_snd).contDiffAt).clm_apply hW.contDiffAt
    · exact contDiff_fderiv_fullTwist_comp m (L.smooth j) (hWf s).smooth (hw j)
    · simp [L.periodic j t, (hWf s).periodic t]
    · intro t c hc
      have hJc : J.curve (a (some j)) = T ∘ L.curve j := funext fun t => (ha j t).1
      rw [hJc, deriv_fullTwist_comp m (L.smooth j) (hw j), ← map_smul] at hc
      exact (hWf s).ne_smul_deriv t c (fderiv_fullTwist_injective m (hw j t) hc)
    · funext t
      simp only [hW0, (ha j t).2]
    · funext t
      have hdt := hTd (t, 0) (by norm_num) (0, 1)
      simp only [uncurry] at hdt
      simp only [hW1, frameField, hdt, h.axis]
  · obtain ⟨k', rfl⟩ := a.surjective k
    cases k' with
    | none =>
      refine ⟨funext fun t => ?_, ?_⟩
      · simp [E', ha0, ha0']
      · simp [E', haf, haf']
    | some k =>
      rw [hE]
      obtain ⟨h1, h2⟩ := h.others k fun hk' => hk (hk' ▸ rfl)
      exact ⟨funext fun t => by rw [(ha' (e k) t).1, (ha k t).1, h1],
        funext fun t => by rw [(ha' (e k) t).2, (ha k t).2, h1, h2]⟩
  · obtain ⟨k', rfl⟩ := a.surjective k
    cases k' with
    | none =>
      rw [ha0] at hc
      rw [he x w (by linarith)] at hc
      have := horizontalCircle_mem_twistWall t
      rw [hc, fullTwist_mem_twistWall_iff] at this
      exact hoff x w (by linarith) this
    | some k =>
      rw [(ha k t).1] at hc
      exact h.avoids k (fun hk' => hki (hk' ▸ rfl)) (fun hk' => hkj (hk' ▸ rfl)) t x w hw2
        (hTm hw2 hc)
  · rw [(ha i u).1, (ha i u).2, (h.inside u hu).1, (h.inside u hu).2, map_smul,
      (hin u hu _ (Or.inl rfl)).1, (hin u hu _ (Or.inl rfl)).2]
    exact ⟨rfl, rfl⟩
  · rw [hE, (ha' (e i) u).1, (ha' (e i) u).2, (h.inside' u hu).1, (h.inside' u hu).2, map_smul,
      (hin u hu _ (Or.inr rfl)).1, (hin u hu _ (Or.inr rfl)).2]
    exact ⟨rfl, rfl⟩
  · rw [hE, (ha' (e i) u).1, (ha' (e i) u).2, (ha i u).1, (ha i u).2, (h.outside u hu).1,
      (h.outside u hu).2]
    exact ⟨rfl, rfl⟩
  · rw [(ha i u).1] at hc
    exact h.outside_avoids u hu x w hw2 (hTm hw2 hc)

end SpatialFramedLink

/-- Coordinates given `k` full twists, the plane cut off at the radius `ρ`. -/
def twistTube (k : ℤ) (ρ : ℝ) (G : ℝ → ℂ → E) (x : ℝ) (w : ℂ) : E :=
  fullTwist k (G x (discCutoff ρ w))

/-- A family of twisted coordinates is smooth. -/
lemma contDiff_twistTube {k : ℤ} {ρ : ℝ} (hρ : 0 < ρ) {G : ℝ → ℝ → ℂ → E}
    (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2)
    (hoff : ∀ u x w, ‖w‖ < ρ → G u x w ∉ twistWall) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => twistTube k ρ (G y.1) y.2.1 y.2.2 :=
  contDiff_iff_contDiffAt.2 fun y =>
    (contDiffAt_fullTwist k (hoff _ _ _ (norm_discCutoff_lt hρ _))).comp y
      (hG.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        ((contDiff_discCutoff ρ).comp contDiff_snd.snd)))).contDiffAt

/-- Twisted coordinates are a frame map. -/
theorem IsFrameMap.twistTube {k : ℤ} {ρ : ℝ} (hρ : 0 < ρ) {G : ℝ → ℂ → E} (hG : IsFrameMap G)
    (hoff : ∀ x w, ‖w‖ < ρ → G x w ∉ twistWall) : IsFrameMap (twistTube k ρ G) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun y =>
      (contDiffAt_fullTwist k (hoff _ _ (norm_discCutoff_lt hρ _))).comp y
        (hG.contDiff.comp (contDiff_fst.prodMk
          ((contDiff_discCutoff ρ).comp contDiff_snd))).contDiffAt,
    fun x w => by simp only [Canon.twistTube, hG.periodic],
    fun x x' e => hG.injective_axis x x' ?_, fun x => ?_⟩
  · have := fullTwist_injective k e
    rwa [discCutoff_of_le hρ (by simpa using (half_pos hρ).le)] at this
  · have hev : uncurry (Canon.twistTube k ρ G) =ᶠ[𝓝 (x, (0 : ℂ))] fullTwist k ∘ uncurry G := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖((x, (0 : ℂ)) : ℝ × ℂ).2‖ < ρ / 2 by simpa using half_pos hρ)] with q hq
      simp [Canon.twistTube, uncurry, discCutoff_of_le hρ (show ‖q.2‖ ≤ ρ / 2 from hq.le)]
    have hx : G x 0 ∉ twistWall := hoff x 0 (by simpa using hρ)
    rw [hev.fderiv_eq, fderiv_comp ((x, (0 : ℂ)) : ℝ × ℂ)
      ((contDiffAt_fullTwist k hx).differentiableAt (by simp))
      (hG.contDiff.differentiable (by simp) (x, (0 : ℂ)))]
    simp only [ContinuousLinearMap.comp_apply, triple_map, uncurry_apply_pair,
      det_fderiv_fullTwist k hx, one_mul]
    exact hG.triple_pos x

open SpatialFramedLink in
/-- Trivial exchanges in twisted coordinates give trivial exchanges in the coordinates. -/
theorem HasTrivialExchanges.of_fullTwist {G G' : ℝ → ℂ → E} {m : ℤ} (hm : m = 1 ∨ m = -1)
    (hG : IsFrameMap G) (hwall : ∀ x, G x 0 ∉ twistWall) (hG' : IsFrameMap G') {δ : ℝ}
    (hδ : 0 < δ) (he : ∀ x w, ‖w‖ < δ → G' x w = fullTwist m (G x w))
    (hΦ : HasTrivialExchanges G') : HasTrivialExchanges G := by
  intro r hr L L' hLL
  obtain ⟨ρ, δ₀, hρ, hδ₀, hdist⟩ := exists_tube_dist_wall hG hwall
  set s := min r (ρ / 8)
  have hs : 0 < s := lt_min hr (by linarith)
  have hsρ : ∀ w : ℂ, ‖w‖ < 3 → ‖s • w‖ ≤ ρ / 2 := fun w hw => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    nlinarith [min_le_right r (ρ / 8), norm_nonneg w]
  obtain ⟨A, A', hA, hA', hAA⟩ := hLL.exists_shrink hG hs (min_le_left _ _)
  -- move the circle off the links
  obtain ⟨v, hv, hvd⟩ := exists_translate_disjoint
    (Sum.elim A.curve A'.curve) (by rintro (k | k) <;> simp [A.smooth, A'.smooth])
    (by rintro (k | k); exacts [A.periodic k, A'.periodic k]) hδ₀
  set S : Set E := ⋃ k, Sum.elim A.curve A'.curve k '' Icc 0 1
  have hScpt : IsCompact S := isCompact_iUnion fun k => isCompact_Icc.image <| by
    rcases k with k | k
    exacts [(A.smooth k).continuous, (A'.smooth k).continuous]
  have hmem : ∀ k t, Sum.elim A.curve A'.curve k t ∈ S := fun k t => by
    have hper : Periodic (Sum.elim A.curve A'.curve k) 1 := by
      rcases k with k | k
      exacts [A.periodic k, A'.periodic k]
    obtain ⟨t', ht', e⟩ := hper.exists_mem_Ico₀ one_pos t
    exact mem_iUnion.2 ⟨k, t', Ico_subset_Icc_self ht', e.symm⟩
  obtain ⟨h, hh, hh1, hsep⟩ := exists_height_disjoint hScpt (v := v) fun p hp θ => by
    obtain ⟨k, t, -, rfl⟩ := mem_iUnion.1 hp
    exact hvd k t θ
  set ψ := squeezeMotion v hh with hψ
  have hmiss : ∀ k t, ψ.toFun 1 (Sum.elim A.curve A'.curve k t) ∉ twistWall := fun k t hc => by
    obtain ⟨h1, h2⟩ := (squeezeMotion_mem_twistWall hh hh1 hc).2 rfl
    exact (hsep _ (hmem k t) h1).not_ge h2
  have hoff : ∀ u x w, ‖w‖ ≤ ρ → ψ.toFun u (G x w) ∉ twistWall := fun u x w hw hc => by
    have := hdist x w hw _ (squeezeMotion_mem_twistWall hh hh1 hc).1
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (smoothTransition.nonneg u)] at this
    nlinarith [smoothTransition.le_one u, norm_nonneg v]
  -- the coordinates follow
  have hfam := hG.isotopy_comp ψ
  have hT := fun u => (hfam u).twistTube (k := m) hρ fun x w hw => hoff u x w hw.le
  have hT1 : HasTrivialExchanges (twistTube m ρ fun x w => ψ.toFun 1 (G x w)) := by
    refine (isFamilyInvariant_hasTrivialExchanges
      (fun u => twistTube m ρ fun x w => ψ.toFun u (G x w))
      (contDiff_twistTube hρ
        (ψ.smooth.comp (contDiff_fst.prodMk (hG.contDiff.comp contDiff_snd)))
        fun u x w hw => hoff u x w hw.le) fun u _ => hT u).1 ?_
    refine (hG'.hasTrivialExchanges_iff_of_eventuallyEq (hT 0) (lt_min hδ (half_pos hρ))
      fun x w hw => ?_).2 hΦ
    rw [Canon.twistTube, ψ.map_zero, discCutoff_of_le hρ (hw.le.trans (min_le_right _ _)),
      he x w (hw.trans_le (min_le_left _ _))]
  obtain ⟨J, J', hJ, hJ', hJJ⟩ := (hAA.stage ψ).exists_twist hm
    (G' := scaledTube (twistTube m ρ fun x w => ψ.toFun 1 (G x w)) s) ((hT 1).scaledTube hs)
    (fun x w hw => hoff 1 x _ ((hsρ w hw).trans (by linarith)))
    (fun x w hw => by
      simp only [scaledTube, Canon.twistTube, discCutoff_of_le hρ (hsρ w hw)])
    (fun k t => hmiss (Sum.inl k) t) fun k t => hmiss (Sum.inr k) t
  exact .trans _ _ _ ((hA.trans (isIsotopic_stage A ψ)).isFennRourkeEquivalent) <|
    .trans _ _ _ (.symm _ _ hJ) <| .trans _ _ _ (hT1 s hs J J' hJJ) <| .trans _ _ _ hJ' <|
      .symm _ _ (hA'.trans (isIsotopic_stage A' ψ)).isFennRourkeEquivalent

end Canon
