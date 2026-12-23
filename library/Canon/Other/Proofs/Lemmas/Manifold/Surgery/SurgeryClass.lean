import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.SmallShift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CircleMeridian
import Canon.Other.Proofs.Manifold.Surgery.FennRourkeMove

/-!
# A class of degree one on the surgered manifold

A nowhere zero function on the complement of a framed link that does not wind along the small
shifts but has no logarithm stands for a non-zero first cohomology class of the surgered manifold.
Its existence does not change under isotopy and Fenn–Rourke moves.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff Real

namespace Canon.SpatialFramedLink

/-- The complement of a framed link. -/
def exterior (L : SpatialFramedLink) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ k t, L.curve k t ≠ x}

/-- The complement of all components but the `i`-th. -/
def exteriorExcept (L : SpatialFramedLink) (i : Fin L.numComponents) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ k ≠ i, ∀ t, L.curve k t ≠ x}

/-- Some nowhere zero function on the complement winds zero times along all small shifts and has
no logarithm. -/
def HasSurgeryClass (L : SpatialFramedLink) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 3) → ℂ, ContinuousOn f L.exterior ∧ (∀ x ∈ L.exterior, f x ≠ 0) ∧
    (∀ k, ∀ᶠ s in 𝓝[>] (0 : ℝ), HasLogShift (fun t => f (L.pushOff k s t)) 0) ∧
    ¬ ∃ F : EuclideanSpace ℝ (Fin 3) → ℂ,
      ContinuousOn F L.exterior ∧ ∀ x ∈ L.exterior, Complex.exp (F x) = f x

variable {L L' A B : SpatialFramedLink}

lemma isClosed_range_curve (L : SpatialFramedLink) (k : Fin L.numComponents) :
    IsClosed (range (L.curve k)) := by
  have h : range (L.curve k) = L.curve k '' Icc 0 (0 + 1) :=
    ((L.periodic k).image_Icc one_pos 0).symm
  rw [h]
  exact (isCompact_Icc.image (L.smooth k).continuous).isClosed

lemma exteriorExcept_eq (L : SpatialFramedLink) (i : Fin L.numComponents) :
    L.exteriorExcept i = ⋂ k : Fin L.numComponents, ⋂ _ : k ≠ i, (range (L.curve k))ᶜ := by
  ext x
  simp [exteriorExcept, eq_comm]

lemma isOpen_exteriorExcept (L : SpatialFramedLink) (i : Fin L.numComponents) :
    IsOpen (L.exteriorExcept i) := by
  rw [exteriorExcept_eq]
  exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
    (L.isClosed_range_curve k).isOpen_compl

lemma curve_mem_exteriorExcept (L : SpatialFramedLink) (i : Fin L.numComponents) (t : ℝ) :
    L.curve i t ∈ L.exteriorExcept i :=
  fun k hk s e => hk (L.eq_imp k i s t e).1

lemma exteriorExcept_diff (L : SpatialFramedLink) (i : Fin L.numComponents) :
    L.exteriorExcept i \ range (L.curve i) = L.exterior := by
  ext x
  refine ⟨fun h k t e => ?_, fun h => ⟨fun k _ => h k, fun ⟨t, e⟩ => h i t e⟩⟩
  rcases eq_or_ne k i with rfl | hk
  · exact h.2 ⟨t, e⟩
  · exact h.1 k hk t e

/-- Reversing components keeps the class. -/
lemma HasSurgeryClass.reverseComponents (h : L.HasSurgeryClass)
    (r : Fin L.numComponents → Bool) : (L.reverseComponents r).HasSurgeryClass := by
  have he : (L.reverseComponents r).exterior = L.exterior := by
    ext x
    show (∀ (k : Fin L.numComponents) (t : ℝ),
      (if r k then L.curve k (-t) else L.curve k t) ≠ x) ↔ ∀ k t, L.curve k t ≠ x
    refine ⟨fun h k t e => ?_, fun h k t => ?_⟩
    · cases hr : r k
      · exact h k t (by simp [hr, e])
      · exact h k (-t) (by simp [hr, e])
    · cases r k <;> simp <;> exact h _ _
  obtain ⟨f, hc, h0, hw, hn⟩ := h
  refine ⟨f, he ▸ hc, he ▸ h0, ?_, he ▸ hn⟩
  show ∀ k : Fin L.numComponents, ∀ᶠ s in 𝓝[>] (0 : ℝ), HasLogShift (fun t => f
    ((if r k then L.curve k (-t) else L.curve k t) +
      s • if r k then L.framing k (-t) else L.framing k t)) 0
  intro k
  filter_upwards [hw k] with s hs
  cases r k
  · simpa [pushOff] using hs
  · simpa [pushOff] using hs.comp_neg

/-- Isotopy keeps the class. -/
lemma HasSurgeryClass.of_isIsotopic (hF : A.HasSurgeryClass) (h : A.IsIsotopic B) :
    B.HasSurgeryClass := by
  obtain ⟨e, ψ, g, H, K⟩ := h
  obtain ⟨f, hc, h0, hw, hn⟩ := hF
  have hψ : ContDiff ℝ ∞ (ψ.toFun 1) := ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hψ' : ContDiff ℝ ∞ (ψ.invFun 1) := ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have hto : ∀ x ∈ B.exterior, ψ.invFun 1 x ∈ A.exterior := fun x hx i t et =>
    hx (e i) ((g i).toFun t) (by rw [← H, et, ψ.right_inv])
  have hfrom : ∀ x ∈ A.exterior, ψ.toFun 1 x ∈ B.exterior := fun x hx k t' e' => by
    obtain ⟨i, rfl⟩ := e.surjective k
    obtain ⟨t, rfl⟩ := (g i).surjective t'
    rw [← H] at e'
    exact hx i t (by simpa [ψ.left_inv] using congrArg (ψ.invFun 1) e')
  set f' := fun x => f (ψ.invFun 1 x) with hf'
  have hc' : ContinuousOn f' B.exterior := hc.comp hψ'.continuous.continuousOn hto
  have h0' : ∀ x ∈ B.exterior, f' x ≠ 0 := fun x hx => h0 _ (hto x hx)
  refine ⟨f', hc', h0', fun k => ?_, fun ⟨F, hFc, hFe⟩ => hn ⟨fun x => F (ψ.toFun 1 x),
    hFc.comp hψ.continuous.continuousOn hfrom, fun x hx => by
      rw [hFe _ (hfrom x hx), hf']; simp only [ψ.left_inv]⟩⟩
  obtain ⟨i, rfl⟩ := e.surjective k
  set δ := fun t => B.curve (e i) ((g i).toFun t) with hδ
  set w₀ := fun t => fderiv ℝ (ψ.toFun 1) (A.curve i t) (A.framing i t) with hw₀
  set w₁ := fun t => B.framing (e i) ((g i).toFun t) with hw₁
  obtain ⟨W, hWs, hWf, hW0, hW1⟩ := K i
  have hδs : ContDiff ℝ ∞ δ := (B.smooth _).comp (g i).smooth
  have hδp : Function.Periodic δ 1 := periodic_comp_circleReparam (B.periodic _) _
  have hinj : ∀ a b, δ a = δ b → ∃ k : ℤ, b = a + k :=
    fun a b => B.toLink.exists_int_of_comp_circleReparam_eq _ _
  have hreg : ∀ t, deriv δ t ≠ 0 := B.toLink.deriv_comp_circleReparam_ne_zero _ _
  have hw0f : IsFraming δ w₀ := by have := hWf 0; rwa [hW0] at this
  have hP : IsShift δ w₀ fun p : ℝ × ℝ => ψ.toFun 1 (A.curve i p.1 + p.2 • A.framing i p.1) := by
    have := (isShift_line ((A.smooth i).of_le (by simp)) ((A.isFraming i).smooth.of_le (by simp))
      (A.periodic i) (A.isFraming i).periodic).map (F := ψ.toFun 1)
      fun t => (hψ.of_le (by simp)).contDiffAt
    simpa only [hδ, hw₀, ← H] using this
  have hQ := isShift_line (hδs.of_le (m := 1) (by simp)) (hw0f.smooth.of_le (m := 1) (by simp))
    hδp hw0f.periodic
  have hU := B.isOpen_exteriorExcept (e i)
  have hmem : ∀ t, δ t ∈ B.exteriorExcept (e i) := fun t => B.curve_mem_exteriorExcept _ _
  have hrange : B.exteriorExcept (e i) \ range δ = B.exterior := by
    rw [show range δ = range (B.curve (e i)) from (g i).surjective.range_comp _,
      exteriorExcept_diff]
  have step₁ : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasLogShift (fun t => f' (δ t + s • w₀ t)) 0 :=
    hP.eventually_hasLogShift hQ hδs.continuous hδp hinj hreg hw0f.ne_smul_deriv hU hmem
      (hrange ▸ hc') (hrange ▸ h0') ((hw i).mono fun s hs => hs.congr fun t => by
        simp [hf', ψ.left_inv, pushOff])
  have step₂ : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasLogShift (fun t => f' (δ t + s • w₁ t)) 0 := by
    have hdis := eventually_areDisjointLoops_pushOff (Γ := fun _ => δ) (W := W)
      (hδs.comp contDiff_snd) hWs (fun _ => hδp) (fun u => (hWf u).periodic) (fun _ => hinj)
      (fun _ => hreg) fun u => (hWf u).ne_smul_deriv
    have hWc : Continuous fun z : ℝ × ℝ × ℝ => δ z.2.2 + z.1 • W z.2.1 z.2.2 :=
      (hδs.continuous.comp (continuous_snd.comp continuous_snd)).add
        (continuous_fst.smul (hWs.continuous.comp continuous_snd))
    have hmem' : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        δ p.2 + s • W p.1 p.2 ∈ B.exteriorExcept (e i) :=
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ =>
        hWc.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hmem p.2))
    filter_upwards [step₁, nhdsGT_le_nhdsNE 0 hdis, nhdsWithin_le_nhds hmem'] with s hs hd hm
    set σ := fun u : ℝ => Real.smoothTransition u
    have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    have hin : ∀ u t, δ t + s • W (σ u) t ∈ B.exterior := fun u t => by
      rw [← hrange]
      refine ⟨?_, fun ⟨t', e'⟩ => (hd _ (hσ u)).apply_ne t' t e'⟩
      obtain ⟨t', ht', e'⟩ := (show Function.Periodic (fun t => δ t + s • W (σ u) t) 1 from
        fun x => by simp [hδp x, (hWf (σ u)).periodic x]).exists_mem_Ico₀ one_pos t
      rw [e']
      exact hm (σ u, t') ⟨hσ u, Ico_subset_Icc_self ht'⟩
    have := hasLogShift_of_homotopy (a := 0) (k := 0)
      (F := fun u t => f' (δ t + s • W (σ u) t))
      (hc'.comp_continuous (hWc.comp (f := fun p : ℝ × ℝ => (s, σ p.1, p.2))
        (continuous_const.prodMk ((Real.smoothTransition.continuous.comp continuous_fst).prodMk
          continuous_snd))) fun p => hin p.1 p.2)
      (fun u t => by simp only [hδp t, (hWf (σ u)).periodic t])
      (fun u t => h0' _ (hin u t)) (by simpa [σ, hW0, hw₀] using hs) 1
    simpa [σ, hW1, hw₁] using this
  have hP' := isShift_line ((B.smooth (e i)).of_le (m := 1) (by simp))
    ((B.isFraming (e i)).smooth.of_le (m := 1) (by simp)) (B.periodic _) (B.isFraming _).periodic
  have hmemB : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t, B.pushOff (e i) s t ∈ B.exterior := by
    filter_upwards [nhdsGT_le_nhdsNE 0 (hP'.eventually_segment_ne hP' (B.smooth _).continuous
      (B.periodic _) (fun a b h => (B.eq_imp _ _ a b h).2) (B.deriv_ne_zero _)
      (B.isFraming _).ne_smul_deriv), nhdsWithin_le_nhds
        (hP'.eventually_segment_mem hP' hU (B.curve_mem_exteriorExcept _))] with s hs hm t
    rw [← B.exteriorExcept_diff (e i)]
    exact ⟨by simpa [pushOff] using hm 0 (left_mem_Icc.2 zero_le_one) t,
      fun ⟨t', e'⟩ => hs 0 (left_mem_Icc.2 zero_le_one) t t' (by simpa [pushOff] using e'.symm)⟩
  filter_upwards [step₂, hmemB] with s hs hm
  obtain ⟨k, hk⟩ := exists_hasLogShift
    (hc'.comp_continuous ((B.smooth _).continuous.add
      ((B.isFraming _).smooth.continuous.const_smul s)) hm)
    (fun t => by simp [B.periodic (e i) t, (B.isFraming (e i)).periodic t])
    fun t => h0' _ (hm t)
  have h1 := (hk.comp_lift (g i).smooth.continuous (σ := 1) fun t => by
    simp [(g i).map_add_one]).unique (hs.congr fun t => rfl)
  rw [one_mul] at h1
  exact h1 ▸ hk

lemma hasSurgeryClass_iff_of_isotopy (h : L.IsIsotopicUnoriented L') :
    L.HasSurgeryClass ↔ L'.HasSurgeryClass :=
  ⟨fun hL => let ⟨r, hr⟩ := h; (hL.reverseComponents r).of_isIsotopic hr,
    fun hL => let ⟨r, hr⟩ := h.symm; (hL.reverseComponents r).of_isIsotopic hr⟩

open WallTube

/-- Curves that miss the wall miss a thin solid torus around it. -/
lemma exists_solid_avoiding {A : SpatialFramedLink} {n : ℕ} (c : Fin n → Fin A.numComponents)
    (hw : ∀ k t, A.curve (c k) t ∉ twistWall) :
    ∃ η ∈ Ioc (0 : ℝ) (1 / 2), ∀ k t, A.curve (c k) t ∉ solid η := by
  have key : ∀ k, ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      η < |‖axisCoord (A.curve (c k) t)‖ - 1| ∨ 1 + η < |A.curve (c k) t 2| := fun k => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun z : ℝ × ℝ => A.curve (c k) z.2 :=
      (A.smooth _).continuous.comp continuous_snd
    by_cases h : ‖axisCoord (A.curve (c k) t)‖ = 1
    · have hz : 1 < |A.curve (c k) t 2| := by
        refine lt_of_not_ge fun hz => hw k t ⟨?_, hz⟩
        rwa [norm_axisCoord, Real.sqrt_eq_one] at h
      exact ((continuous_const.add continuous_fst).continuousAt.eventually_lt
        ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |x 2|).comp hc).continuousAt
        (by simpa using hz)).mono fun _ => Or.inr
    · exact (continuous_fst.continuousAt.eventually_lt
        (((continuous_axisCoord.comp hc).norm.sub continuous_const).abs).continuousAt
        (abs_pos.2 (sub_ne_zero.2 h))).mono fun _ => Or.inl
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc (0 : ℝ) (1 / 2) := Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨η, hη, hall⟩ :=
    (hpos.and (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (eventually_all.2 key))).exists
  refine ⟨η, hη, fun k t hs => ?_⟩
  obtain ⟨t', ht', e⟩ := (A.periodic (c k)).exists_mem_Ico₀ one_pos t
  rw [e] at hs
  have h1 := (Complex.abs_re_le_norm _).trans hs
  have h2 := (Complex.abs_im_le_norm _).trans hs
  simp only [meridianCoord] at h1 h2
  rw [abs_div, abs_of_pos hη.1, div_le_one hη.1] at h1
  rw [abs_div, abs_of_pos (show 0 < 1 + η by linarith [hη.1]),
    div_le_one (by linarith [hη.1])] at h2
  rcases hall k t' (Ico_subset_Icc_self ht') with h | h <;> linarith

section Twist

variable {n : ℕ} {c : Fin n → Fin A.numComponents} {d : Fin n → Fin B.numComponents} {j : ℤ}
  {η : ℝ}

lemma notMem_twistWall_of_le (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) {x : EuclideanSpace ℝ (Fin 3)}
    (h : 1 ≤ ‖meridianCoord η x‖) : x ∉ twistWall :=
  fun hx => (mem_solid_twistWall hη hx).not_ge h

/-- A twist carries the windings along small shifts over. -/
lemma eventually_hasLogShift_twist {i : Fin A.numComponents}
    {k : Fin B.numComponents} (hw : ∀ t, A.curve i t ∉ twistWall)
    (hcur : ∀ t, B.curve k t = fullTwist j (A.curve i t))
    (hfr : ∀ t, B.framing k t = fderiv ℝ (fullTwist j) (A.curve i t) (A.framing i t))
    (hs : ∀ t, A.curve i t ∉ solid η) {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : ContinuousOn g B.exterior) (hg0 : ∀ x ∈ B.exterior, g x ≠ 0)
    (heq : ∀ x, 1 < ‖meridianCoord η x‖ → g (fullTwist j x) = f x)
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasLogShift (fun t => f (A.pushOff i s t)) 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), HasLogShift (fun t => g (B.pushOff k s t)) 0 := by
  have hline := isShift_line ((A.smooth i).of_le (m := 1) (by simp))
    ((A.isFraming i).smooth.of_le (m := 1) (by simp)) (A.periodic _) (A.isFraming _).periodic
  have hP : IsShift (B.curve k) (B.framing k)
      fun p : ℝ × ℝ => fullTwist j (A.curve i p.1 + p.2 • A.framing i p.1) := by
    have := hline.map fun t => (contDiffAt_fullTwist j (hw t)).of_le (by simp)
    simpa only [← hcur, ← hfr] using this
  have hQ := isShift_line ((B.smooth k).of_le (m := 1) (by simp))
    ((B.isFraming k).smooth.of_le (m := 1) (by simp)) (B.periodic _) (B.isFraming _).periodic
  have hout : IsOpen {x : EuclideanSpace ℝ (Fin 3) | 1 < ‖meridianCoord η x‖} :=
    isOpen_lt continuous_const (continuous_meridianCoord η).norm
  refine hP.eventually_hasLogShift hQ (B.smooth k).continuous (B.periodic k)
    (fun a b e => (B.eq_imp k k a b e).2) (B.deriv_ne_zero k) (B.isFraming k).ne_smul_deriv
    (B.isOpen_exteriorExcept k) (B.curve_mem_exteriorExcept k)
    (B.exteriorExcept_diff k ▸ hg) (B.exteriorExcept_diff k ▸ hg0) ?_
  filter_upwards [h, nhdsWithin_le_nhds (hline.eventually_segment_mem hline hout
    fun t => show 1 < ‖meridianCoord η _‖ from not_le.1 (hs t))] with s hs' hm
  refine hs'.congr fun t => (heq _ ?_).symm
  simpa [pushOff] using hm 0 (left_mem_Icc.2 zero_le_one) t

/-- A logarithm outside the open solid torus and one inside it give a logarithm on the whole. -/
lemma exists_log_glue {U : Set (EuclideanSpace ℝ (Fin 3))} {f F G : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hF : ContinuousOn F (U ∩ {x | 1 ≤ ‖meridianCoord η x‖}))
    (hFe : ∀ x ∈ U, 1 ≤ ‖meridianCoord η x‖ → Complex.exp (F x) = f x)
    (hG : ContinuousOn G (U ∩ solid η)) (hGe : ∀ x ∈ U ∩ solid η, Complex.exp (G x) = f x)
    (hsh : ∀ x, ‖meridianCoord η x‖ = 1 → x ∈ U) :
    ∃ Λ, ContinuousOn Λ U ∧ ∀ x ∈ U, Complex.exp (Λ x) = f x := by
  classical
  have hP : ∀ p : ℝ × ℝ, puncturedPoint η (p.1, 0, p.2) ∈ U := fun p =>
    hsh _ (puncturedPoint_norm hη _ _)
  have hPc : Continuous fun p : ℝ × ℝ => puncturedPoint η (p.1, 0, p.2) :=
    continuous_puncturedPoint.comp (f := fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2)) (by fun_prop)
  have hd := sub_eq_of_exp_eq
    (F := fun p : ℝ × ℝ => F (puncturedPoint η (p.1, 0, p.2)))
    (G := fun p : ℝ × ℝ => G (puncturedPoint η (p.1, 0, p.2)))
    (hF.comp_continuous hPc fun p => ⟨hP p, (puncturedPoint_norm hη _ _).ge⟩)
    (hG.comp_continuous hPc fun p => ⟨hP p, (puncturedPoint_norm hη _ _).le⟩)
    (fun p => (hFe _ (hP p) (puncturedPoint_norm hη _ _).ge).trans
      (hGe _ ⟨hP p, (puncturedPoint_norm hη _ _).le⟩).symm)
  set C := F (puncturedPoint η (0, 0, 0)) - G (puncturedPoint η (0, 0, 0)) with hC
  have hon : ∀ x, ‖meridianCoord η x‖ = 1 → F x = G x + C := fun x hx => by
    have hw : meridianCoord η x = Complex.exp ((Complex.arg (meridianCoord η x) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (meridianCoord η x), hx, Complex.ofReal_one,
        one_mul]
    have e : puncturedPoint η (Complex.arg (axisCoord x), 0,
      Complex.arg (meridianCoord η x)) = x := by
      simp only [puncturedPoint, depth, max_self, neg_zero, Real.exp_zero, Complex.ofReal_one,
        one_mul, ← hw]
      exact tubePoint_arg hη
    have := hd (Complex.arg (axisCoord x), Complex.arg (meridianCoord η x)) (0, 0)
    simp only [e] at this
    linear_combination this
  have hexp : Complex.exp C = 1 := by
    rw [hC, Complex.exp_sub,
      hFe _ (hP (0, 0)) (puncturedPoint_norm hη 0 0).ge,
      ← hGe _ ⟨hP (0, 0), (puncturedPoint_norm hη 0 0).le⟩, div_self (Complex.exp_ne_zero _)]
  have hm := (continuous_meridianCoord η).norm
  refine ⟨(solid η).piecewise (fun x => G x + C) F,
    ContinuousOn.piecewise
      (fun x hx => (hon x (frontier_le_subset_eq hm continuous_const hx.2)).symm)
      ((hG.add continuousOn_const).mono fun x hx => ⟨hx.1,
        (isClosed_le hm continuous_const).closure_subset hx.2⟩)
      (hF.mono fun x hx => ⟨hx.1, closure_minimal (fun y (hy : ¬ _ ≤ _) => (not_le.1 hy).le)
        (isClosed_le continuous_const hm) hx.2⟩), fun x hx => ?_⟩
  by_cases hs : ‖meridianCoord η x‖ ≤ 1
  · rw [piecewise_eq_of_mem (solid η) _ _ hs, Complex.exp_add, hexp, mul_one, hGe x ⟨hx, hs⟩]
  · rw [piecewise_eq_of_notMem (solid η) _ _ hs, hFe x hx (not_le.1 hs).le]

end Twist

/-- Surgery on the unit circle keeps the class. -/
lemma hasSurgeryClass_iff_of_isUnitCircleSurgery (h : A.IsUnitCircleSurgery B) :
    A.HasSurgeryClass ↔ B.HasSurgeryClass := by
  classical
  obtain ⟨e, ε, hε, hK, hf, hk⟩ := h
  obtain ⟨η, hη, hout⟩ := exists_solid_avoiding (fun k => e (some k)) fun k t => (hk k t).1
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hinv : ∀ j x, fullTwist j (fullTwist (-j) x) = x ∧ fullTwist (-j) (fullTwist j x) = x :=
    fun j x => by simp [fullTwist_fullTwist]
  have hm : ∀ j x, meridianCoord η (fullTwist j x) = meridianCoord η x :=
    fun j x => meridianCoord_fullTwist j x
  -- the complements outside the interior of the solid torus correspond
  have hBA : ∀ x ∈ B.exterior, 1 ≤ ‖meridianCoord η x‖ → fullTwist ε x ∈ A.exterior := by
    intro x hx h1 l t el
    obtain ⟨o, rfl⟩ := e.surjective l
    cases o with
    | none =>
      have h0 := (meridianCoord_eq_zero_iff hη).2 (hK ▸ mem_range_self (f := A.curve (e none)) t)
      rw [el, hm] at h0
      norm_num [h0] at h1
    | some k => exact hx k t (by rw [(hk k t).2.1, el]; exact (hinv ε x).2)
  have hAB : ∀ x ∈ A.exterior, fullTwist (-ε) x ∈ B.exterior := fun x hx k t ek =>
    hx (e (some k)) t (fullTwist_injective (-ε) ((hk k t).2.1.symm.trans ek))
  have hsolidB : solid η ⊆ B.exterior := fun x hx k t ek =>
    hout k t (show ‖meridianCoord η _‖ ≤ 1 by
      rw [← hm (-ε), ← (hk k t).2.1, ek]; exact hx)
  have hsolidA : ∀ x ∈ solid η, x ∈ A.exterior ↔ meridianCoord η x ≠ 0 := by
    intro x hx
    refine ⟨fun h h0 => ?_, fun h0 l t el => ?_⟩
    · obtain ⟨t, et⟩ := hK ▸ (meridianCoord_eq_zero_iff hη).1 h0
      exact h _ t et
    · obtain ⟨o, rfl⟩ := e.surjective l
      cases o with
      | none =>
        exact h0 ((meridianCoord_eq_zero_iff hη).2 (el ▸ hK ▸ mem_range_self t))
      | some k => exact hout k t (el ▸ hx)
  have hpunA : punctured η ⊆ A.exterior := fun x hx => (hsolidA x hx.1).2 hx.2
  have htc : ∀ j (S : Set (EuclideanSpace ℝ (Fin 3))), (∀ x ∈ S, 1 ≤ ‖meridianCoord η x‖) →
      ContinuousOn (fullTwist j) S := fun j S hS x hx =>
    (contDiffAt_fullTwist j (notMem_twistWall_of_le hη (hS x hx))).continuousAt.continuousWithinAt
  have hmc := (continuous_meridianCoord η).norm
  have hclosed : closure {x | ¬ ‖meridianCoord η x‖ ≤ 1} ⊆ {x | 1 ≤ ‖meridianCoord η x‖} :=
    closure_minimal (fun y hy => (not_le.1 hy).le) (isClosed_le continuous_const hmc)
  have hsolidcl : closure {x | ‖meridianCoord η x‖ ≤ 1} = solid η :=
    (isClosed_le hmc continuous_const).closure_eq
  have hpush := WallTube.exists_windings_pushOff hη A (e none) hK
  have htop : ∀ j t, fullTwist j (puncturedPoint η (2 * π * t, 0, π / 2)) =
      puncturedPoint η (2 * π * t, 0, π / 2) := fun j t => by
    refine fullTwist_of_one_le_abs j ?_
    simp [puncturedPoint, depth, tubePoint, Complex.exp_mul_I]
    rw [abs_of_pos] <;> linarith [hη.1]
  constructor
  · rintro ⟨f, hc, h0, hw, hn⟩
    obtain ⟨H, b, a, hH⟩ := exists_isCoverLog hη (hc.mono hpunA) fun x hx => h0 x (hpunA hx)
    have hab : -(ε * b) + a = 0 := by
      obtain ⟨s, hs, hmem, p, q, hpq, hp, hq⟩ :=
        ((hw (e none)).and hpush).exists
      have hc' : Continuous (A.pushOff (e none) s) :=
        (A.smooth _).continuous.add ((A.isFraming _).smooth.continuous.const_smul s)
      have h1 := (hH.hasLogShift hη hc' hmem hp hq).unique hs
      rw [hf] at hpq
      -- both windings are units
      have hp1 : p * p = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one (show p * (q * ε) = -1 by
          rw [← mul_assoc, hpq, neg_mul, hεε]) with r | r <;> rw [r] <;> norm_num
      linear_combination (-ε) * (p * h1 - a * hpq - b * hp1) - a * hεε
    set g := fun x => f (fullTwist ε x) with hgd
    have hgc : ContinuousOn g (B.exterior ∩ {x | 1 ≤ ‖meridianCoord η x‖}) :=
      hc.comp (htc ε _ fun x hx => hx.2) fun x hx => hBA x hx.1 hx.2
    have hshell : ∀ x, ‖meridianCoord η x‖ = 1 → x ∈ B.exterior := fun x hx => hsolidB hx.le
    obtain ⟨G, hGc, hG0, hGe⟩ := exists_fill hη (g := g)
      (hgc.mono fun x hx => ⟨hshell x hx, (Eq.ge hx : _)⟩)
      (fun x hx => h0 _ (hBA x (hshell x hx) (Eq.ge hx)))
      (hab ▸ hasLogShift_twisted_meridian hη hH ε)
    set g' := (solid η).piecewise G g with hg'
    have hg'c : ContinuousOn g' B.exterior :=
      ContinuousOn.piecewise (fun x hx => hGe x (frontier_le_subset_eq hmc continuous_const hx.2))
        (hGc.mono fun x hx => hsolidcl ▸ hx.2) (hgc.mono fun x hx => ⟨hx.1, hclosed hx.2⟩)
    have hg'0 : ∀ x ∈ B.exterior, g' x ≠ 0 := fun x hx => by
      by_cases hs : ‖meridianCoord η x‖ ≤ 1
      · rw [hg', piecewise_eq_of_mem (solid η) _ _ hs]; exact hG0 x hs
      · rw [hg', piecewise_eq_of_notMem (solid η) _ _ hs]; exact h0 _ (hBA x hx (not_le.1 hs).le)
    have hg'o : ∀ x, 1 ≤ ‖meridianCoord η x‖ → g' x = g x := fun x h1 => by
      by_cases hs : ‖meridianCoord η x‖ ≤ 1
      · rw [hg', piecewise_eq_of_mem (solid η) _ _ hs]; exact hGe x (le_antisymm hs h1)
      · rw [hg', piecewise_eq_of_notMem (solid η) _ _ hs]
    refine ⟨g', hg'c, hg'0, fun k => ?_, fun ⟨F, hFc, hFe⟩ => hn ?_⟩
    · exact eventually_hasLogShift_twist (A := A) (i := e (some k)) (fun t => (hk k t).1)
        (fun t => (hk k t).2.1) (fun t => (hk k t).2.2) (hout k) hg'c hg'0
        (fun x hx => by
          rw [hg'o _ (by rw [hm]; exact hx.le), hgd]
          simp only [(hinv ε x).1]) (hw (e (some k)))
    · have hb : b = 0 := by
        refine (hH.longitude 0 (π / 2)).unique ⟨fun t =>
          F (puncturedPoint η (2 * π * t, 0, π / 2)), ?_, fun t => ?_, fun t => ?_⟩
        · exact hFc.comp_continuous (continuous_puncturedPoint.comp
            (f := fun t : ℝ => (2 * π * t, (0 : ℝ), π / 2)) (by fun_prop))
            fun t => hshell _ (puncturedPoint_norm hη _ _)
        · rw [hFe _ (hshell _ (puncturedPoint_norm hη _ _)),
            hg'o _ (puncturedPoint_norm hη _ _).ge, hgd]
          simp only [htop]
        · simp [puncturedPoint, mul_add, tubePoint_add_two_pi]
      have ha : a = 0 := by rw [hb, mul_zero, neg_zero, zero_add] at hab; exact hab
      obtain ⟨P, hPc, hPe⟩ := hH.exists_log hη hb ha
      refine exists_log_glue hη (F := fun x => F (fullTwist (-ε) x))
        (hFc.comp (htc (-ε) _ fun x hx => hx.2) fun x hx => hAB x hx.1)
        (fun x hx h1 => ?_) (hPc.mono fun x hx => ⟨hx.2, (hsolidA x hx.2).1 hx.1⟩)
        (fun x hx => hPe x ⟨hx.2, (hsolidA x hx.2).1 hx.1⟩)
        fun x hx => (hsolidA x hx.le).2 fun h => by simp [h] at hx
      rw [hFe _ (hAB x hx), hg'o _ (by rw [hm]; exact h1), hgd]
      simp only [(hinv ε x).1]
  · rintro ⟨g, hc, h0, hw, hn⟩
    have hcs := hc.mono hsolidB
    obtain ⟨H, b, a, hH⟩ := exists_isCoverLog hη (hcs.mono inter_subset_left)
      fun x hx => h0 x (hsolidB hx.1)
    obtain rfl : a = 0 := by
      have := hH.meridian 0 0 0
      simp only [zero_add] at this
      exact this.unique (hasLogShift_meridian_solid hη hcs (fun x hx => h0 x (hsolidB hx)) 0)
    set u := fun x => g (fullTwist (-ε) x) with hud
    have huc : ContinuousOn u (A.exterior ∩ {x | 1 ≤ ‖meridianCoord η x‖}) :=
      hc.comp (htc (-ε) _ fun x hx => hx.2) fun x hx => hAB x hx.1
    have hshell : ∀ x, ‖meridianCoord η x‖ = 1 → x ∈ A.exterior := fun x hx =>
      (hsolidA x hx.le).2 fun h => by simp [h] at hx
    have hproj : ∀ x ∈ punctured η, project η x ∈
        A.exterior ∩ {x | 1 ≤ ‖meridianCoord η x‖} := fun x hx =>
      ⟨hshell _ (norm_meridianCoord_project hη hx), (norm_meridianCoord_project hη hx).ge⟩
    set u' := (solid η).piecewise (fun x => u (project η x)) u with hu'
    have hu'c : ContinuousOn u' A.exterior :=
      ContinuousOn.piecewise
        (fun x hx => by rw [project_eq hη (frontier_le_subset_eq hmc continuous_const hx.2)])
        ((huc.comp (continuousOn_project hη) hproj).mono fun x hx =>
          ⟨hsolidcl ▸ hx.2, (hsolidA x (hsolidcl ▸ hx.2)).1 hx.1⟩)
        (huc.mono fun x hx => ⟨hx.1, hclosed hx.2⟩)
    have hu'0 : ∀ x ∈ A.exterior, u' x ≠ 0 := fun x hx => by
      by_cases hs : ‖meridianCoord η x‖ ≤ 1
      · rw [hu', piecewise_eq_of_mem (solid η) _ _ hs]
        exact h0 _ (hAB _ (hproj x ⟨hs, (hsolidA x hs).1 hx⟩).1)
      · rw [hu', piecewise_eq_of_notMem (solid η) _ _ hs]; exact h0 _ (hAB x hx)
    have hu'o : ∀ x, 1 ≤ ‖meridianCoord η x‖ → u' x = u x := fun x h1 => by
      by_cases hs : ‖meridianCoord η x‖ ≤ 1
      · rw [hu', piecewise_eq_of_mem (solid η) _ _ hs, project_eq hη (le_antisymm hs h1)]
      · rw [hu', piecewise_eq_of_notMem (solid η) _ _ hs]
    obtain ⟨H', b', a', hH'⟩ := exists_isCoverLog hη (hu'c.mono hpunA)
      fun x hx => hu'0 x (hpunA hx)
    have hb' : b' = b := by
      refine (hH'.longitude 0 (π / 2)).unique ((hH.longitude 0 (π / 2)).congr fun t => ?_)
      rw [hu'o _ (puncturedPoint_norm hη _ _).ge, hud]
      simp only [htop]
    have ha' : a' = ε * b := by
      have h1 := hH'.meridian 0 0 0
      have h2 := hasLogShift_twisted_meridian hη hH (-ε)
      rw [show -(-ε * b) + 0 = ε * b by ring] at h2
      refine h1.unique (h2.congr fun t => ?_)
      rw [zero_add, hu'o _ (puncturedPoint_norm hη _ _).ge]
    refine ⟨u', hu'c, hu'0, fun l => ?_, fun ⟨F, hFc, hFe⟩ => hn ?_⟩
    · obtain ⟨o, rfl⟩ := e.surjective l
      cases o with
      | none =>
        filter_upwards [hpush] with s ⟨hmem, p, q, hpq, hp, hq⟩
        have hc' : Continuous (A.pushOff (e none) s) :=
          (A.smooth _).continuous.add ((A.isFraming _).smooth.continuous.const_smul s)
        have h1 := hH'.hasLogShift hη hc' hmem hp hq
        rw [hf] at hpq
        have hp1 : p * p = 1 := by
          rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one (show p * (q * ε) = -1 by
            rw [← mul_assoc, hpq, neg_mul, hεε]) with r | r <;> rw [r] <;> norm_num
        have hz : p * b' + q * a' = 0 := by
          rw [hb', ha']
          linear_combination b * p * (hp1 + ε * hpq - hεε) - b * (p + ε * q) * hp1
        exact hz ▸ h1
      | some k =>
        refine eventually_hasLogShift_twist (A := B) (i := k) (j := ε)
          (fun t hwall => (hk k t).1 ((fullTwist_mem_twistWall_iff (-ε) _).1
            ((hk k t).2.1 ▸ hwall)))
          (fun t => by rw [(hk k t).2.1, (hinv ε _).1]) (fun t => ?_)
          (fun t hs => hout k t (show ‖meridianCoord η _‖ ≤ 1 by
            rw [← hm (-ε), ← (hk k t).2.1]; exact hs)) hu'c hu'0
          (fun x hx => by
            rw [hu'o _ (by rw [hm]; exact hx.le), hud]
            simp only [(hinv ε x).2]) (hw k)
        have hnw := (hk k t).1
        have hcomp : fullTwist ε ∘ fullTwist (-ε) = id := funext fun x => (hinv ε x).1
        have hd := fderiv_comp (A.curve (e (some k)) t)
          ((contDiffAt_fullTwist ε ((fullTwist_mem_twistWall_iff (-ε) _).not.2 hnw)).differentiableAt
            (by simp)) ((contDiffAt_fullTwist (-ε) hnw).differentiableAt (by simp))
        rw [hcomp, fderiv_id, ← (hk k t).2.1] at hd
        rw [(hk k t).2.2]
        exact DFunLike.congr_fun hd (A.framing (e (some k)) t)
    · have hb : b = 0 := by
        refine (hH.longitude 0 (π / 2)).unique ⟨fun t =>
          F (puncturedPoint η (2 * π * t, 0, π / 2)), ?_, fun t => ?_, fun t => ?_⟩
        · exact hFc.comp_continuous (continuous_puncturedPoint.comp
            (f := fun t : ℝ => (2 * π * t, (0 : ℝ), π / 2)) (by fun_prop))
            fun t => hshell _ (puncturedPoint_norm hη _ _)
        · rw [hFe _ (hshell _ (puncturedPoint_norm hη _ _)),
            hu'o _ (puncturedPoint_norm hη _ _).ge, hud]
          simp only [htop]
        · simp [puncturedPoint, mul_add, tubePoint_add_two_pi]
      obtain ⟨P, hPc, hPe⟩ := exists_log_solid hη hcs (fun x hx => h0 x (hsolidB hx))
        (hb ▸ hH.longitude 0 (π / 2))
      refine exists_log_glue hη (F := fun x => F (fullTwist ε x))
        (hFc.comp (htc ε _ fun x hx => hx.2) fun x hx => hBA x hx.1 hx.2)
        (fun x hx h1 => ?_) (hPc.mono fun x hx => hx.2) (fun x hx => hPe x hx.2)
        fun x hx => hsolidB hx.le
      rw [hFe _ (hBA x hx h1), hu'o _ (by rw [hm]; exact h1), hud]
      simp only [(hinv ε x).2]

/-- Fenn–Rourke equivalent links have such classes together. -/
theorem hasSurgeryClass_iff_of_isFennRourkeEquivalent (h : L.IsFennRourkeEquivalent L') :
    L.HasSurgeryClass ↔ L'.HasSurgeryClass := by
  induction h with
  | rel A B h =>
    rcases h with h | ⟨A', B', hA, hAB, hB⟩ | ⟨A', B', hA, hAB, hB⟩
    · exact hasSurgeryClass_iff_of_isotopy h
    · exact ((hasSurgeryClass_iff_of_isotopy hA).trans
        (hasSurgeryClass_iff_of_isUnitCircleSurgery hAB)).trans (hasSurgeryClass_iff_of_isotopy hB)
    · exact (((hasSurgeryClass_iff_of_isotopy hA).trans
        (hasSurgeryClass_iff_of_isUnitCircleSurgery hAB)).trans
          (hasSurgeryClass_iff_of_isotopy hB)).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A link without components has no class. -/
lemma not_hasSurgeryClass_of_numComponents_eq_zero (h : L.numComponents = 0) :
    ¬ L.HasSurgeryClass := by
  rintro ⟨f, hc, h0, -, hn⟩
  have he : ∀ x, x ∈ L.exterior := fun x k => absurd k.isLt (by omega)
  obtain ⟨F, hF, hFe⟩ := exists_log (0 : EuclideanSpace ℝ (Fin 3))
    (continuousOn_univ.1 (hc.mono fun x _ => he x)) fun x => h0 x (he x)
  exact hn ⟨F, hF.continuousOn, fun x _ => hFe x⟩

open HopfPair in
/-- The round circle with framing number zero has a class. -/
lemma hasSurgeryClass_of_curve_eq {i : Fin L.numComponents} (hi : L.curve i = horizontalCircle)
    (hone : ∀ k, k = i) (hf : L.framingNumber i = 0) : L.HasSurgeryClass := by
  have hγ := contDiff_horizontalCircle
  have hγp := periodic_horizontalCircle
  have hext : ∀ x, x ∈ L.exterior ↔ ∀ s, horizontalCircle s ≠ x := fun x => by
    refine ⟨fun h s => hi ▸ h i s, fun h k s => ?_⟩
    rw [hone k, hi]; exact h s
  refine ⟨gaussPhase horizontalCircle, (continuousOn_gaussPhase hγ hγp).mono
    fun x hx => (hext x).1 hx, fun x _ => gaussPhase_ne_zero _ x, fun k => ?_, fun ⟨F, hFc, hFe⟩ =>
      ?_⟩
  · have hdis := eventually_areDisjointLoops_pushOff (Γ := fun _ => L.curve i)
      (W := fun _ => L.framing i) ((L.smooth i).comp contDiff_snd)
      ((L.isFraming i).smooth.comp contDiff_snd) (fun _ => L.periodic i)
      (fun _ => (L.isFraming i).periodic) (fun _ a b e => (L.eq_imp i i a b e).2)
      (fun _ => L.deriv_ne_zero i) fun _ => (L.isFraming i).ne_smul_deriv
    rw [hone k]
    filter_upwards [nhdsGT_le_nhdsNE 0 hdis, L.hasPushOffLinking_framingNumber i] with s hd hlk
    have hd' := hd 0 (left_mem_Icc.2 zero_le_one)
    have hh := hasLogShift_gaussPhase hd'
    rw [linkingNumber_eq_of_eq_intCast hd' hlk, hf] at hh
    simpa [pushOff, hi] using hh
  · have hη : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    obtain ⟨H, hH⟩ := gaussPhase_circle_windings hη
    set μ := fun t : ℝ => puncturedPoint (1 / 2) (0, 0, 2 * π * t) with hμ
    have hμm : ∀ t, μ t ∈ L.exterior := fun t => (hext _).2 fun s e =>
      (puncturedPoint_mem hη (0, 0, 2 * π * t)).2 ((meridianCoord_eq_zero_iff hη).2
        (show μ t ∈ horizontalUnitCircle by rw [← e]; simp [horizontalUnitCircle,
          horizontalCircle]))
    have h := hH.meridian 0 0 0
    simp only [zero_add] at h
    have h' : HasLogShift (fun t => gaussPhase horizontalCircle (μ t)) 0 := by
      refine ⟨fun t => F (μ t), hFc.comp_continuous (continuous_puncturedPoint.comp
        (f := fun t : ℝ => ((0 : ℝ), (0 : ℝ), 2 * π * t)) (by fun_prop)) hμm,
        fun t => hFe _ (hμm t), fun t => ?_⟩
      simp only [hμ, puncturedPoint, Int.cast_zero, zero_mul, add_zero]
      congr 3
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; ring⟩
    simpa using h.unique h'

end Canon.SpatialFramedLink
