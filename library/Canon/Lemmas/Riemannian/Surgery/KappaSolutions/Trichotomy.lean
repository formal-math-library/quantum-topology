/-
The trichotomy for points of three-dimensional kappa solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CanonicalScaling
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CapTransfer
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CompactLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.DerivativeBounds
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.FarNecks
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.NeckSide
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ProjectiveCap

/-!
# Canonical neighbourhoods in kappa solutions

Every point of an oriented three-dimensional kappa solution is the centre of a neck, lies in a
cap, or lies in a component of positive curvature, with one constant `C(ε, κ)`.  Normalise the
scalar curvature at the point to one and pass to a limit.  A limit that is not of positive
curvature is a round cylinder, giving necks, or its antipodal quotient, giving projective caps; a
compact limit of positive curvature gives components; a noncompact one has necks far out, and such
a neck bounds a ball around the base point, giving caps.

* `Riemannian.KappaSolutions.exists_eventually_shape`: the three cases along a limit.
* `Riemannian.KappaSolutions.exists_isCanonicalAt`: the theorem.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Riemannian

open Coord (Space)

namespace Surgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}

/-- A cylinder map that is injective on a shell is a neck there. -/
theorem IsCylinderMap.isNeck {Q ε : ℝ} {ρ : Space 3 → M} (h : IsCylinderMap g Q ρ) (hε : 0 < ε)
    (hinj : InjOn ρ (shell 3 ε⁻¹)) : IsNeck g ε Q ρ :=
  ⟨hε, h.scale_pos, fun z hz => (h.contMDiffAt z (ne_zero_of_mem_shell hz)).contMDiffWithinAt,
    hinj, fun j _ z hz => by
      have he : (fun w => Q • pullback g ρ w - cylinder w) =ᶠ[𝓝 z] fun _ => 0 :=
        (eventually_ne_nhds (ne_zero_of_mem_shell hz)).mono fun w hw => by
          show Q • pullback g ρ w - cylinder w = 0
          rw [h.pullback_eq w hw, sub_self]
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
      simp [hε.le]⟩

/-- Cap points persist when the constant grows, where the scalar curvature is positive. -/
theorem IsCapPoint.mono {ε C C' : ℝ} {x : M} (h : IsCapPoint g ε C x)
    (hpos : ∀ z, 0 < Global.scal g z) (hC : C ≤ C') : IsCapPoint g ε C' x := by
  obtain ⟨K, Q, φ, hφ, hx, htop, hin, hout, hK⟩ := h
  refine ⟨K, Q, φ, hφ, hx, htop, hin, hout, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hK z hz
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hC (hpos z).le),
    h2.trans (mul_le_mul_of_nonneg_right hC hφ.scale_pos.le),
    ball_subset_ball (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _)) h3⟩

/-- Components of positive curvature persist when the constant grows. -/
theorem IsPositiveComponentPoint.mono {C C' : ℝ} {x : M} (h : IsPositiveComponentPoint g C x)
    (hpos : ∀ z, 0 < Global.scal g z) (hC : C ≤ C') : IsPositiveComponentPoint g C' x :=
  fun z hz => ⟨(h z hz).1, (h z hz).2.1.trans (mul_le_mul_of_nonneg_right hC (hpos z).le),
    (h z hz).2.2.1.trans (mul_le_mul_of_nonneg_right hC (hpos x).le),
    ball_subset_ball (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _)) (h z hz).2.2.2⟩

end Surgery

namespace KappaSolutions

open Surgery (IsNeck IsCylinderMap IsNeckCentre IsCapPoint IsPositiveComponentPoint shell)

variable {κ : ℝ}

/-- **The three cases along a limit.** The base points of a convergent sequence of pointed
oriented manifolds whose limit is a kappa solution eventually have one of the three shapes. -/
theorem exists_eventually_shape (hpre : HasPrecompactness.{0} κ) (hK2 : HasCylinderRigidity κ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {M : ι → Type u} [∀ i, TopologicalSpace (M i)]
    [∀ i, T2Space (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
    {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M i => TangentSpace (𝓡 3) x)} {x : ∀ i, M i}
    (hM : ∀ i, Manifold.IsOrientableB (𝓡 3) (M i)) {H : Type} [MetricSpace H] [ConnectedSpace H]
    [ProperSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
    [MeasurableSpace H] [BorelSpace H]
    {h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : H => TangentSpace (𝓡 3) x)} (hh : IsKappaSolution κ h)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) :=
        ⟨(h 0).toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b))
    {p : H} {F : ∀ i, H → M i} (hF : IsPointedLimit l g x (h 0) p F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ᶠ i in l, IsNeckCentre (g i) ε (x i) ∨ IsCapPoint (g i) ε C (x i) ∨
      IsPositiveComponentPoint (g i) C (x i) := by
  have hpos : ∀ y, 0 < Global.scal (h 0) y := fun y => hh.scal_pos_everywhere le_rfl y
  have hoH : Manifold.IsOrientableB (𝓡 3) H := hF.isOrientableB hM
  by_cases hcurv : HasPositiveSectionalCurvature (h 0)
  · by_cases hcpt : CompactSpace H
    · obtain ⟨C, hC⟩ := hcurv.exists_eventually_positiveComponent hF hd hpos
      exact ⟨C, hC.mono fun i hi => Or.inr (Or.inr hi)⟩
    have : NoncompactSpace H := not_compactSpace_iff.1 hcpt
    obtain ⟨R₁, -, hside⟩ := exists_isBallWith_mem_interior hd hcurv p
    set ε₀ := min (ε / 2) (1 / 400)
    have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (by norm_num)
    obtain ⟨R₀, hfar⟩ := hh.exists_far_necks hpre hK2 hoH hd p hε₀ ε₀⁻¹
    obtain ⟨y, hy⟩ : ∃ y, y ∉ closedBall p (max R₀ R₁) := (ne_univ_iff_exists_notMem _).1
      fun hu => NoncompactSpace.noncompact_univ (hu ▸ isCompact_closedBall p (max R₀ R₁))
    have hy' : max R₀ R₁ < dist p y := not_le.1 fun hle => hy (mem_closedBall'.2 hle)
    obtain ⟨Q, φ, φ₂, hφ, hφ₂, hinv, ⟨a, ha, hay⟩, hlarge⟩ :=
      hfar y ((le_max_left _ _).trans hy'.le)
    obtain ⟨K, ψ, hψ, hKc, hball, hin, hout, hpK⟩ := hside hφ (min_le_right _ _) ha
      (hay ▸ (le_max_right _ _).trans hy'.le) (hay ▸ hlarge)
    have hψn : IsNeck (h 0) ε₀ Q ψ := by
      rcases hψ with rfl | rfl
      · exact hφ
      · exact (funext hinv : φ₂ = φ ∘ Neck.unitInversion) ▸ hφ₂
    obtain ⟨C, hC⟩ := hF.eventually_isCapPoint hd hKc hψn
      ((min_le_left _ _).trans_lt (half_lt_self hε)) hpK (Or.inl hball) hin hout
      (fun z _ => hpos z)
    exact ⟨C, hC.mono fun i hi => Or.inr (Or.inl hi)⟩
  obtain ⟨Q, ρ, hρ, hsurj, hinj | ⟨c, hc, hfib⟩⟩ := hK2 H h hh hoH hcurv
  · obtain ⟨y, hy, hyp⟩ : p ∈ ρ '' {0}ᶜ := hsurj.ge (mem_univ p)
    exact ⟨0, (hρ.eventually_exists_isNeck hF hinj hy hyp hε).mono fun i hi => Or.inl hi⟩
  set s := √c
  have hs : 0 < s := Real.sqrt_pos.2 hc
  obtain ⟨y, hys, hyp⟩ : ∃ y, s ≤ ‖y‖ ∧ ρ y = p := by
    obtain ⟨y, hy, hyp⟩ : p ∈ ρ '' {0}ᶜ := hsurj.ge (mem_univ p)
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rcases le_or_gt s ‖y‖ with hle | hlt
    · exact ⟨y, hle, hyp⟩
    refine ⟨-((c / ‖y‖ ^ 2) • y), ?_, ?_⟩
    · rw [Surgery.norm_antipode hc hy, le_div_iff₀ hy0]
      nlinarith [Real.mul_self_sqrt hc.le]
    · rw [← (hfib y hy _ (neg_ne_zero.2 (smul_ne_zero (by positivity) hy))).2 (Or.inr rfl), hyp]
  set ε₀ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  set a := ‖y‖ * Real.exp (ε₀⁻¹ + 1)
  have hya : ‖y‖ < a := lt_mul_of_one_lt_right (hs.trans_le hys)
    (Real.one_lt_exp_iff.2 (by positivity))
  have hsa : s < a := hys.trans_lt hya
  have ha : 0 < a := hs.trans hsa
  have hlow : ∀ z ∈ shell 3 ε₀⁻¹, s < ‖a • z‖ := fun z hz => by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    calc s ≤ ‖y‖ := hys
      _ < ‖y‖ * Real.exp 1 := lt_mul_of_one_lt_right (hs.trans_le hys)
          (Real.one_lt_exp_iff.2 one_pos)
      _ = a * Real.exp (-ε₀⁻¹) := by
          simp only [a]
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ a * ‖z‖ := mul_le_mul_of_nonneg_left hz.1.le ha.le
  have hψc : IsCylinderMap (h 0) Q (ρ ∘ fun z => a • z) := hρ.comp fun z hz => by
    simpa using Neck.isCylinderIsometryAt_dilation ha.ne' (LinearIsometryEquiv.refl ℝ _) hz
  have hψn : IsNeck (h 0) ε₀ Q (ρ ∘ fun z => a • z) := hψc.isNeck hε₀ fun u hu v hv huv =>
    smul_right_injective (Space 3) ha.ne'
      (Surgery.injOn_outer hc hfib (hlow u hu) (hlow v hv) huv)
  have hsph : (ρ ∘ fun z : Space 3 => a • z) '' sphere 0 1 = ρ '' sphere 0 a := by
    rw [image_comp]
    congr 1
    simpa [← Set.image_smul, Real.norm_of_nonneg ha.le] using smul_sphere' ha.ne' (0 : Space 3) 1
  obtain ⟨C, hC⟩ := hF.eventually_isCapPoint hd (hρ.isCompact_image_annulus hc (a := a))
    hψn (half_lt_self hε)
    (hyp ▸ hρ.mem_interior_image hc hfib hsa hys hya)
    (Or.inr (hsph ▸ hρ.isPuncturedWith_image hc hfib hsa))
    (by
      rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
      exact mem_image_of_mem ρ ⟨(hlow z hz).le, by
        rw [norm_smul, Real.norm_of_nonneg ha.le]
        exact mul_le_of_le_one_right ha.le hz1⟩)
    ((Surgery.disjoint_image_outer hc hfib hsa.le).mono_left (by
      rintro _ ⟨z, ⟨-, hz1⟩, rfl⟩
      exact mem_image_of_mem ρ (show a < ‖a • z‖ by
        rw [norm_smul, Real.norm_of_nonneg ha.le]
        exact lt_mul_of_one_lt_right ha hz1)))
    (fun z _ => hpos z)
  exact ⟨C, hC.mono fun i hi => Or.inr (Or.inl hi)⟩

/-- One constant serves for all normalised solutions. -/
theorem exists_shape_of_scal_eq_one (hpre₀ : HasPrecompactness.{0} κ)
    (hpre : HasPrecompactness.{u} κ) (hK2 : HasCylinderRigidity κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)),
      IsKappaSolution κ g → Manifold.IsOrientableB (𝓡 3) M → ∀ x,
        Global.scal (g 0) x = 1 → IsNeckCentre (g 0) ε x ∨ IsCapPoint (g 0) ε C x ∨
          IsPositiveComponentPoint (g 0) C x := by
  by_contra! hno
  choose M iT iT2 iC iCh iM iMS iB g hg hor x hx hneck hcap hcomp using fun k : ℕ => hno k
  obtain ⟨φ, H, _, _, _, _, _, _, _, h, p, F, hφ, hh, hd, hF⟩ := hpre M g x hg hor hx
  obtain ⟨C, hC⟩ := exists_eventually_shape hpre₀ hK2 (fun i => hor (φ i)) hh hd hF hε
  obtain ⟨i, hi, hiC⟩ := (hC.and (eventually_ge_atTop ⌈C⌉₊)).exists
  have hpos : ∀ z, 0 < Global.scal (g (φ i) 0) z := (hg (φ i)).scal_pos_of_le_three le_rfl le_rfl
  have hle : C ≤ (φ i : ℕ) := (Nat.le_ceil C).trans (Nat.cast_le.2 (hiC.trans hφ.le_apply))
  rcases hi with h1 | h1 | h1
  · exact hneck _ h1
  · exact hcap _ (h1.mono hpos hle)
  · exact hcomp _ (h1.mono hpos hle)

/-- **Canonical neighbourhoods in kappa solutions.** For every `ε` there is `C(ε, κ)` such that
every point of every oriented connected three-dimensional kappa solution has a canonical
neighbourhood with these parameters. -/
theorem exists_isCanonicalAt (hpre₀ : HasPrecompactness.{0} κ)
    (hpre : HasPrecompactness.{u} κ) (hK2 : HasCylinderRigidity κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)),
      IsKappaSolution κ g → Manifold.IsOrientableB (𝓡 3) M → ∀ t ≤ 0, ∀ x,
        Surgery.IsCanonicalAt (g t) ε C x := by
  obtain ⟨C₁, hC₁, hder⟩ := exists_derivative_bounds hpre
  obtain ⟨C₂, hshape⟩ := exists_shape_of_scal_eq_one hpre₀ hpre hK2 hε
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun M _ _ _ _ _ _ _ g hg hor t ht x => ?_⟩
  set c := Global.scal (g t) x
  have hc : 0 < c := hg.scal_pos_of_le_three le_rfl ht x
  set g' := fun s => scaleMetric (g (s / c + t)) c
  have hg' : IsKappaSolution κ g' := (hg.comp_add ht).rescale hc
  have h0 : g' 0 = scaleMetric (g t) c := by simp only [g', zero_div, zero_add]
  have hx : Global.scal (g' 0) x = 1 := by
    rw [h0, Global.scal_scaleMetric hc]
    exact inv_mul_cancel₀ hc.ne'
  have hpos : ∀ z, 0 < Global.scal (g' 0) z :=
    hg'.scal_pos_of_le_three le_rfl le_rfl
  have hcan : Surgery.IsCanonicalAt (g' 0) ε (max C₁ C₂) x := by
    obtain ⟨hgrad, hrate⟩ := hder M g' hg' hor 0 le_rfl x
    refine ⟨?_, hgrad.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (hpos x).le 3)),
      hrate.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
    rcases hshape M g' hg' hor x hx with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (h1.mono hpos (le_max_right _ _)))
    · exact Or.inr (Or.inr (h1.mono hpos (le_max_right _ _)))
  exact (h0 ▸ hcan).of_scaleMetric hc

end KappaSolutions

end Riemannian
