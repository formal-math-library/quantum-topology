/-
The loop around an arc between two different punctures.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.ArcLoopIdentity
import Canon.Lemmas.Skein.RogerYang.Independence.ArcModel
import Canon.Lemmas.Surface.TypeCompact

/-!
# The loop around an arc

An arc between two different punctures has, inside any neighbourhood, a smooth simple loop that
bounds a closed disc holding the arc, with the two ends as the only punctures inside, and the
value of this loop plus `2` is the square of the value of the arc times the two horocycle lengths.
So squares of arcs are values of loops.

## Main statements

* `Skein.RogerYang.exists_arcDisc`: the disc of a regular arc between two punctures.
* `Skein.RogerYang.exists_arcLoop`: the loop of a regular arc between two punctures.
* `Skein.RogerYang.isRegularArc_core`: cores of arcs of crossingless links are regular.
* `Skein.RogerYang.exists_arcLoop_core`: the loop of an arc of a crossingless link.
-/

open scoped Manifold ContDiff
open Set Topology Teichmuller

noncomputable section

namespace Skein.RogerYang

/-- The linear map that carries the unit circle to the ellipse. -/
def ellipseMap (z : ℂ) : ℂ := ⟨2 * z.re, z.im / 2⟩

/-- The linear map is continuous. -/
theorem continuous_ellipseMap : Continuous ellipseMap := by
  rw [show ellipseMap = fun z : ℂ =>
    ((2 * z.re : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * Complex.I from
      funext fun z => Complex.mk_eq_add_mul_I _ _]
  fun_prop

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {ι : S → Sbar} {g n : ℕ}

omit [T2Space Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- The loop of a smooth disc is a smooth loop with velocity nowhere zero. -/
theorem contMDiff_arcLoop {e : ℂ → Sbar} (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e)
    (hd : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (arcLoop e) ∧
      ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (arcLoop e) t (1 : ℝ) ≠ 0 := by
  set q : ℝ → ℂ := fun t => ((2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
    ((Real.sin (2 * Real.pi * t) / 2 : ℝ) : ℂ) * Complex.I
  have hloop : arcLoop e = e ∘ q := funext fun t => by
    simp only [arcLoop, Function.comp_apply, q]
    rw [ellipsePoint, Complex.mk_eq_add_mul_I, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  have hre : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.cos (2 * Real.pi * t) :=
    contDiff_const.mul (contDiff_const.mul contDiff_id).cos
  have him : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * Real.pi * t) / 2 :=
    (contDiff_const.mul contDiff_id).sin.div_const 2
  have hq : ContDiff ℝ ∞ q := (Complex.ofRealCLM.contDiff.comp hre).add
    ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)
  refine ⟨hloop ▸ he.comp hq.contMDiff, fun t => ?_⟩
  have hdq : HasDerivAt q (((2 * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) : ℝ) : ℂ) +
      ((Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I) t :=
    ((((hasDerivAt_id t).const_mul (2 * Real.pi)).cos.const_mul 2).ofReal_comp.congr_deriv
      (by simp)).add ((((((hasDerivAt_id t).const_mul (2 * Real.pi)).sin).div_const
        2).ofReal_comp.mul_const Complex.I).congr_deriv (by simp))
  have hne : fderiv ℝ q t (1 : ℝ) ≠ 0 := by
    rw [hdq.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    intro h0
    have key : ∀ u v : ℝ, (u : ℂ) + (v : ℂ) * Complex.I = 0 → u = 0 ∧ v = 0 :=
      fun u v h => ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
    obtain ⟨h1, h2⟩ := key _ _ h0
    simp [Real.pi_ne_zero] at h1 h2
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [h1, h2] at this
    norm_num at this
  rw [hloop, mfderiv_comp t (he.mdifferentiableAt (by simp))
    ((hq.differentiable (by simp) t).mdifferentiableAt), mfderiv_eq_fderiv]
  exact fun h => hne (hd (q t) (h.trans (map_zero _).symm))

/-- **The disc around an arc between two punctures.**  In every neighbourhood the arc is the
segment `[-1, 1]` of an embedded smooth plane which holds no other puncture than its two ends. -/
theorem exists_arcDisc (hS : Surface.IsPuncturedSurface ι g n) {k : ℝ → Sbar}
    (hk : IsRegularArc k 0 1) (h₀ : k 0 ∉ range ι) (h₁ : k 1 ∉ range ι)
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, k t ∈ range ι) {U : Set Sbar} (hU : IsOpen U)
    (hkU : k '' Icc 0 1 ⊆ U) :
    ∃ e : ℂ → Sbar, IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e ∧
      (∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) ∧ range e ⊆ U ∧
      e (-1) = k 0 ∧ e 1 = k 1 ∧ k '' Ioo 0 1 = (fun r : ℝ => e r) '' Ioo (-1) 1 ∧
      ∀ z, e z ∈ range ι ↔ z ≠ -1 ∧ z ≠ 1 := by
  have : CompactSpace Sbar := Surface.IsOfType.compactSpace hS.1
  -- only the two ends are punctures nearby
  set V' : Set Sbar := (range ι)ᶜ \ {k 0, k 1}
  have hV' : IsClosed V' := hS.2.2.1.sdiff.isClosed
  have hkV : k '' Icc 0 1 ⊆ U ∩ V'ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hkU (mem_image_of_mem k ht), fun hmem => hmem.2 ?_⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inl rfl
    rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inr rfl
    · exact absurd (hin t ⟨h0, h1⟩) hmem.1
  obtain ⟨e, he, hesm, hed, heU, he₀, he₁, himg⟩ :=
    hk.exists_arcModel (hU.inter hV'.isOpen_compl) hkV
  refine ⟨e, he, hesm, hed, fun y hy => (heU hy).1, he₀, he₁, himg, fun z => ?_⟩
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by_contra fun hn => ?_⟩
  · rintro rfl
    exact h₀ (he₀ ▸ h)
  · rintro rfl
    exact h₁ (he₁ ▸ h)
  · have hmem : e z ∈ ({k 0, k 1} : Set Sbar) :=
      by_contra fun h' => (heU (mem_range_self z)).2 ⟨hn, h'⟩
    rcases hmem with h' | h'
    · exact h.1 (he.injective (h'.trans he₀.symm))
    · exact h.2 (he.injective (h'.trans he₁.symm))

/-- **The loop around an arc.**  A regular arc between two punctures has in every neighbourhood a
smooth simple loop bounding a closed disc that contains it, whose only punctures are the two ends;
at every point of decorated space the product of the two horocycle lengths and the square of the
value of the arc is the value of the loop plus `2`. -/
theorem exists_arcLoop (hS : Surface.IsPuncturedSurface ι g n) {k : ℝ → Sbar}
    (hk : IsRegularArc k 0 1) (h₀ : k 0 ∉ range ι) (h₁ : k 1 ∉ range ι)
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, k t ∈ range ι) {U : Set Sbar} (hU : IsOpen U)
    (hkU : k '' Icc 0 1 ⊆ U) :
    ∃ ℓ : ℝ → Sbar, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ ℓ ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ℓ t (1 : ℝ) ≠ 0) ∧ Function.Periodic ℓ 1 ∧
      (∀ s t, ℓ s = ℓ t → ∃ m : ℤ, t = s + m) ∧ range ℓ ⊆ U ∩ range ι ∧
      (∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧ range d ⊆ U ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range ℓ ∧ k '' Icc 0 1 ⊆ d '' {z | ‖(z : ℂ)‖ < 1} ∧
        d '' {z | ‖(z : ℂ)‖ < 1} \ range ι = {k 0, k 1}) ∧
      ∀ x : DecoratedSpace ι,
        (((x.horocycleLength ⟨k 0, h₀⟩ : ℝ) * (x.horocycleLength ⟨k 1, h₁⟩ : ℝ) : ℝ) : ℂ) *
          arcValue x k ^ 2 = loopValue x ℓ + 2 := by
  obtain ⟨e, he, hesm, hed, heU, he₀, he₁, himg, hV⟩ := exists_arcDisc hS hk h₀ h₁ hin hU hkU
  obtain ⟨hsm, hreg⟩ := contMDiff_arcLoop hesm hed
  refine ⟨arcLoop e, hsm, hreg, fun t => ?_, fun s t h => ?_, ?_, ?_, fun x =>
    horocycle_mul_arcValue_sq hS he hV himg x he₀.symm he₁.symm⟩
  · simp [arcLoop, mul_add, Circle.exp_add]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ellipsePoint_injective (he.injective h)).symm
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by rw [hm]; ring)⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨heU (mem_range_self _), (hV _).2 (ellipsePoint_ne _)⟩
  · let d : C(Metric.closedBall (0 : ℂ) 1, Sbar) :=
      ⟨fun z => e (ellipseMap z),
        he.continuous.comp (continuous_ellipseMap.comp continuous_subtype_val)⟩
    have hinj : Function.Injective d := fun z w h => by
      have h' := he.injective h
      have h1 := congrArg Complex.re h'
      have h2 := congrArg Complex.im h'
      simp only [ellipseMap] at h1 h2
      exact Subtype.ext (Complex.ext (by linarith) (by linarith))
    refine ⟨d, (d.continuous.isClosedEmbedding hinj).isEmbedding, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact heU (mem_range_self _)
    · ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
        show e _ = e _
        congr 1
        have : (Circle.exp (2 * Real.pi * (Complex.arg z / (2 * Real.pi))) : ℂ) = z := by
          rw [mul_div_cancel₀ _ (by positivity), Circle.coe_exp]
          have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
          rwa [show ‖(z : ℂ)‖ = 1 from hz, Complex.ofReal_one, one_mul] at h
        rw [ellipsePoint, this]
        rfl
      · rintro ⟨t, rfl⟩
        exact ⟨⟨Circle.exp (2 * Real.pi * t),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, Circle.norm_coe _, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, hr, hre⟩ : ∃ r ∈ Icc (-1 : ℝ) 1, e r = k t := by
        rcases ht.1.eq_or_lt with rfl | h0
        · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by simpa using he₀⟩
        rcases ht.2.eq_or_lt with rfl | h1
        · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simpa using he₁⟩
        · have h : k t ∈ k '' Ioo 0 1 := mem_image_of_mem k ⟨h0, h1⟩
          rw [himg] at h
          obtain ⟨r, hr, hre⟩ := h
          exact ⟨r, Ioo_subset_Icc_self hr, hre⟩
      have hn : ‖((r / 2 : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hr.1, hr.2]
      refine ⟨⟨((r / 2 : ℝ) : ℂ), mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
      rw [← hre]
      show e _ = e _
      congr 1
      apply Complex.ext <;> simp [ellipseMap]; ring
    · ext y
      constructor
      · rintro ⟨⟨z, -, rfl⟩, hy⟩
        have h : ¬ (ellipseMap z ≠ -1 ∧ ellipseMap z ≠ 1) := fun h => hy ((hV _).2 h)
        rw [not_and_or, not_not, not_not] at h
        show e (ellipseMap z) ∈ _
        rcases h with h | h <;> rw [h]
        · exact Or.inl he₀
        · exact Or.inr he₁
      · have hmem : ∀ r : ℝ, |r| = 1 → e r ∈ d '' {z | ‖(z : ℂ)‖ < 1} := fun r hr => by
          have hn : ‖((r / 2 : ℝ) : ℂ)‖ < 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_div, hr]
            norm_num
          refine ⟨⟨((r / 2 : ℝ) : ℂ), mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
          show e _ = e _
          congr 1
          apply Complex.ext <;> simp [ellipseMap]; ring
        rintro (rfl | rfl)
        · exact ⟨he₀ ▸ by simpa using hmem (-1) (by norm_num), h₀⟩
        · exact ⟨he₁ ▸ by simpa using hmem 1 (by norm_num), h₁⟩

variable {n' m : ℕ} {c : Fin n' → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
  {L : Link ((range ι)ᶜ)}

omit [TopologicalSpace S] in
/-- The projected core of an arc of a crossingless link between two different punctures is a
regular arc. -/
theorem isRegularArc_core (hL : L.IsCrossingless c a) (j : Fin m)
    (hne : (a j (0, 0)).1 ≠ (a j (1, 0)).1) :
    IsRegularArc (fun t => (a j (t, 0)).1) 0 1 ∧ (a j (0, 0)).1 ∉ range ι ∧
      (a j (1, 0)).1 ∉ range ι ∧ ∀ t ∈ Ioo (0 : ℝ) 1, (a j (t, 0)).1 ∈ range ι := by
  obtain ⟨hP, -, -, hvert, hsimple⟩ := hL
  obtain ⟨-, -, hsm, hinjd, hinjA, hmem, -, -, -⟩ := hP
  set k : ℝ → Sbar := fun t => (a j (t, 0)).1
  have hrect : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((t, 0) : ℝ × ℝ) ∈ bandRect :=
    fun ht => ⟨ht, by norm_num, zero_le_one⟩
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, k t ∈ range ι ↔ t ≠ 0 ∧ t ≠ 1 := fun t ht => by
    rw [← not_or, ← hmem j _ (hrect ht)]
    exact not_not.symm
  have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => (a j q).1) bandRect :=
    contMDiff_fst.comp_contMDiffOn (hsm j)
  have hin₀ : ContDiff ℝ ∞ fun t : ℝ => ((t, 0) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have hksm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k (Icc 0 1) :=
    hA.comp hin₀.contMDiff.contMDiffOn fun t ht => hrect ht
  refine ⟨⟨zero_lt_one, hksm, fun t ht h0 => ?_, ?_⟩,
    fun h => ((hin 0 (left_mem_Icc.2 zero_le_one)).1 h).1 rfl,
    fun h => ((hin 1 (right_mem_Icc.2 zero_le_one)).1 h).2 rfl,
    fun t ht => (hin t (Ioo_subset_Icc_self ht)).2 ⟨ht.1.ne', ht.2.ne⟩⟩
  · -- the band is vertical, so a vertical velocity contradicts the injective differential
    have hq : ((t, 0) : ℝ × ℝ) ∈ bandRect := hrect ht
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect (t, 0) :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) _
        hq).uniqueMDiffWithinAt
    have hmaps : MapsTo (Prod.fst : ℝ × ℝ → ℝ) bandRect (Icc 0 1) := fun q hq => hq.1
    have hkd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 2) k (Icc 0 1) t :=
      (hksm t ht).mdifferentiableWithinAt (by simp)
    have h1 := mfderivWithin_comp (I' := (𝓡 2).prod 𝓘(ℝ, ℝ)) (I'' := 𝓡 2) (g := Prod.fst)
      (u := univ) (t, 0) mdifferentiableWithinAt_fst
      (((hsm j) _ hq).mdifferentiableWithinAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (mapsTo_univ _ _) hu
    rw [mfderivWithin_univ, mfderiv_fst] at h1
    have h2 := mfderivWithin_comp (I' := 𝓘(ℝ, ℝ)) (g := k) (f := (Prod.fst : ℝ × ℝ → ℝ))
      (u := Icc 0 1) (t, 0) hkd
      (mdifferentiableWithinAt_iff_differentiableWithinAt.2 differentiableWithinAt_fst) hmaps hu
    rw [mfderivWithin_eq_fderivWithin, hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin
      hu.uniqueDiffWithinAt] at h2
    have h3 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (k ∘ Prod.fst) bandRect (t, 0) =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Prod.fst ∘ a j) bandRect (t, 0) :=
      mfderivWithin_congr (fun q hq => (hvert j q hq).symm) (hvert j _ hq).symm
    let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, 0)
    have hD : Function.Injective D := hinjd j _ hq
    let K : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) k (Icc 0 1) t
    have hK : K 1 = 0 := h0
    have hDK : ∀ v : ℝ × ℝ, (D v).1 = K v.1 := fun v =>
      (DFunLike.congr_fun h1 v).symm.trans
        ((DFunLike.congr_fun h3 v).symm.trans (DFunLike.congr_fun h2 v))
    have hfst : ∀ v : ℝ × ℝ, (D v).1 = 0 := fun v => by
      rw [hDK, ← mul_one v.1, ← smul_eq_mul, map_smul, hK, smul_zero]
    have hcomb : D ((D (0, 1)).2, -(D (1, 0)).2) = 0 := by
      have e : (((D (0, 1)).2, -(D (1, 0)).2) : ℝ × ℝ) =
          (D (0, 1)).2 • ((1, 0) : ℝ × ℝ) + (-(D (1, 0)).2) • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      refine Prod.ext (hfst _) ?_
      rw [e, map_add, map_smul, map_smul]
      simp [mul_comm]
    have hz := hD (hcomb.trans (map_zero D).symm)
    have h10 : D (1, 0) = 0 := Prod.ext (hfst _) (neg_eq_zero.1 (congrArg Prod.snd hz))
    exact one_ne_zero (congrArg Prod.fst (hD (h10.trans (map_zero D).symm)))
  · intro t ht t' ht' e
    by_cases h : k t ∈ range ι
    · have he : a j (t, 0) = a j (t', 0) :=
        hsimple _ (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩))
          _ (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht'⟩)) e fun hn => hn h
      exact congrArg Prod.fst (hinjA j j _ (hrect ht) _ (hrect ht') he).2
    · have h' : ¬ k t' ∈ range ι := e ▸ h
      rw [hin t ht] at h
      rw [hin t' ht'] at h'
      simp only [not_and_or, not_not] at h h'
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      exacts [rfl, absurd e hne, absurd e.symm hne, rfl]

/-- **The loop around an arc of a crossingless link.**  An arc between two different punctures
has in every neighbourhood of its projection a smooth simple loop bounding a closed disc with the
projection inside and the two ends as only punctures, and at every point of decorated space the
product of the horocycle lengths and the square of the value of the arc is the value of the loop
plus `2`. -/
theorem exists_arcLoop_core (hS : Surface.IsPuncturedSurface ι g n) (hL : L.IsCrossingless c a)
    (j : Fin m) (hne : (a j (0, 0)).1 ≠ (a j (1, 0)).1) {U : Set Sbar} (hU : IsOpen U)
    (hkU : (fun t => (a j (t, 0)).1) '' Icc 0 1 ⊆ U) :
    ∃ (h₀ : (a j (0, 0)).1 ∉ range ι) (h₁ : (a j (1, 0)).1 ∉ range ι) (ℓ : ℝ → Sbar),
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ ℓ ∧ (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ℓ t (1 : ℝ) ≠ 0) ∧
      Function.Periodic ℓ 1 ∧ (∀ s t, ℓ s = ℓ t → ∃ m : ℤ, t = s + m) ∧
      range ℓ ⊆ U ∩ range ι ∧
      (∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧ range d ⊆ U ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range ℓ ∧
        (fun t => (a j (t, 0)).1) '' Icc 0 1 ⊆ d '' {z | ‖(z : ℂ)‖ < 1} ∧
        d '' {z | ‖(z : ℂ)‖ < 1} \ range ι = {(a j (0, 0)).1, (a j (1, 0)).1}) ∧
      ∀ x : DecoratedSpace ι,
        (((x.horocycleLength ⟨_, h₀⟩ : ℝ) * (x.horocycleLength ⟨_, h₁⟩ : ℝ) : ℝ) : ℂ) *
          arcValue x (fun t => (a j (t, 0)).1) ^ 2 = loopValue x ℓ + 2 := by
  obtain ⟨hk, h₀, h₁, hin⟩ := isRegularArc_core hL j hne
  exact ⟨h₀, h₁, exists_arcLoop hS hk h₀ h₁ hin hU hkU⟩

end Skein.RogerYang

end
