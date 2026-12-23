/-
Short circles seen through an embedded core.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.CylinderGlue
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.LengthArea
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Short circles

Finitely many test functions in coordinates separate the points of a compact set of a surface.
Carried to a curve by an almost conformal embedding of the surface off the special points they
hardly vary on some circle of a long annulus in the curve, so such a circle either avoids the
image of the compact set or lies in the image of a small neighbourhood of one of its points.

## Main results

* `StableMappingClass.Moduli.exists_tests`: the test functions and their separation property.
* `StableMappingClass.Moduli.exists_strip_oscillation_le`: the short segment.
* `StableMappingClass.Moduli.exists_circle_oscillation_le`: the short circle.
* `StableMappingClass.Moduli.exists_short_circle`: both combined.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Complex

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

omit [CompactSpace X] in
/-- A point off a finite set is the centre of a coordinate disc, as small as desired, with compact
closure off the set. -/
theorem exists_disc_off {P : Set X} (hP : P.Finite) {a : X} (ha : a ∉ P) {U : Set X}
    (hU : U ∈ 𝓝 a) :
    ∃ (e : OpenPartialHomeomorph X ℂ) (R : ℝ), 0 < R ∧ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧
      e.target = ball (e a) R ∧ a ∈ e.source ∧ e.source ⊆ U ∧
      ∃ K, IsCompact K ∧ Disjoint K P ∧ e.source ⊆ K := by
  set e₀ := chartAt ℂ a
  have hmem : e₀.target ∩ e₀.symm ⁻¹' (Pᶜ ∩ U) ∈ 𝓝 (e₀ a) :=
    inter_mem (e₀.open_target.mem_nhds (e₀.map_source (mem_chart_source ℂ a)))
      ((e₀.tendsto_symm (mem_chart_source ℂ a)).eventually
        (inter_mem (hP.isClosed.isOpen_compl.mem_nhds ha) hU))
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hmem
  set s := e₀.symm '' ball (e₀ a) R
  have hs : IsOpen s := e₀.symm.isOpen_image_of_subset_source isOpen_ball
    fun w hw => (hsub (ball_subset_closedBall hw)).1
  refine ⟨e₀.restr s, R, hR,
    restr_mem_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ)) (IsManifold.chart_mem_maximalAtlas a) hs,
    ?_, ?_, ?_, e₀.symm '' closedBall (e₀ a) R, ?_, ?_, ?_⟩
  · rw [e₀.restr_target, hs.interior_eq]
    ext w
    refine ⟨?_, fun hw => ⟨(hsub (ball_subset_closedBall hw)).1, w, hw, rfl⟩⟩
    rintro ⟨hw, v, hv, he⟩
    rwa [← e₀.symm.injOn (hsub (ball_subset_closedBall hv)).1 hw he]
  · rw [e₀.restr_source, hs.interior_eq]
    exact ⟨mem_chart_source ℂ a, e₀ a, mem_ball_self hR, e₀.left_inv (mem_chart_source ℂ a)⟩
  · rw [e₀.restr_source, hs.interior_eq]
    rintro y ⟨-, w, hw, rfl⟩
    exact (hsub (ball_subset_closedBall hw)).2.2
  · exact (isCompact_closedBall _ _).image_of_continuousOn
      (e₀.continuousOn_symm.mono fun w hw => (hsub hw).1)
  · exact disjoint_left.2 fun y ⟨w, hw, hwy⟩ hyP => (hsub hw).2.1 (hwy ▸ hyP)
  · rw [e₀.restr_source, hs.interior_eq]
    exact inter_subset_right.trans (image_mono ball_subset_closedBall)

/-- **Test functions.**  Finitely many of them, supported off the finite set `P`, such that a set
in a curve on which their carried copies vary little avoids the image of the compact set `L` or
lies in the image of one of the given neighbourhoods. -/
theorem exists_tests {P L : Set X} (hP : P.Finite) (hL : IsCompact L) (hLP : Disjoint L P)
    {N : X → Set X} (hN : ∀ x ∈ L, N x ∈ 𝓝 x) :
    ∃ (k : ℕ) (φ : Fin k × Fin 3 → OpenPartialHomeomorph X ℂ) (f : Fin k × Fin 3 → ℂ → ℝ)
      (η : ℝ) (K : Set X), 0 < η ∧ IsCompact K ∧ Disjoint K P ∧
      (∀ j, φ j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ ContDiff ℝ 1 (f j) ∧
        HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (φ j).target ∧ (φ j).source ⊆ K) ∧
      ∀ {Y : Type} (h : X → Y), InjOn h K → ∀ S : Set Y,
        (∀ j, ∀ y ∈ S, ∀ y' ∈ S, |carry (h ∘ (φ j).symm) (φ j).target (f j) y -
          carry (h ∘ (φ j).symm) (φ j).target (f j) y'| ≤ η) →
        Disjoint S (h '' L) ∨ ∃ a ∈ L, S ⊆ h '' (N a ∩ K) := by
  classical
  choose e R hR he heT hae _hU K₀ hK₀ hK₀P heK using fun a : L =>
    exists_disc_off hP (disjoint_left.1 hLP a.2) univ_mem
  let χ : ∀ a : L, ContDiffBump (e a a) := fun a =>
    ⟨R a / 4, R a / 2, by linarith [hR a], by linarith [hR a]⟩
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover
    (fun a : L => (e a).source ∩ e a ⁻¹' ball (e a a) (R a / 4))
    (fun a => (e a).isOpen_inter_preimage isOpen_ball) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, hae _, mem_ball_self (by linarith [hR ⟨x, hx⟩])⟩
  set idx : Fin s.card → L := fun i => (s.equivFin.symm i : L)
  let φ : Fin s.card × Fin 3 → OpenPartialHomeomorph X ℂ := fun j => e (idx j.1)
  let f : Fin s.card × Fin 3 → ℂ → ℝ := fun j w =>
    χ (idx j.1) w * ![1, w.re, w.im] j.2
  have hts : ∀ j, tsupport (f j) ⊆ (φ j).target := fun j => by
    refine (closure_mono (support_mul_subset_left (χ (idx j.1)) _)).trans ?_
    refine (χ (idx j.1)).tsupport_eq.trans_subset ?_
    show closedBall (e (idx j.1) (idx j.1)) (R (idx j.1) / 2) ⊆ (e (idx j.1)).target
    rw [heT]
    exact closedBall_subset_ball (by linarith [hR (idx j.1)])
  have hsmooth : ∀ j, ContDiff ℝ 1 (f j) := fun j => by
    refine (χ (idx j.1)).contDiff.mul ?_
    rcases j with ⟨i, m⟩
    fin_cases m
    exacts [contDiff_const, Complex.reCLM.contDiff, Complex.imCLM.contDiff]
  have hcs : ∀ j, HasCompactSupport (f j) := fun j => (χ (idx j.1)).hasCompactSupport.mul_right
  let G : X → Fin s.card × Fin 3 → ℝ := fun x j => carry (φ j).symm (φ j).target (f j) x
  have hGs : ∀ x j, x ∈ (φ j).source → G x j = f j (φ j x) := fun x j hx => by
    have := carry_apply (g := f j) (φ j).symm.injOn ((φ j).map_source hx)
    rwa [(φ j).left_inv hx] at this
  have hG0 : ∀ x j, x ∉ (φ j).source → G x j = 0 := fun x j hx => by
    refine carry_eq_zero fun ⟨w, hw, hwx⟩ => hx ?_
    exact hwx ▸ (φ j).map_target (hts j hw)
  have hGc : Continuous G := continuous_pi fun j => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ (φ j).source
    · refine ((hsmooth j).continuous.continuousAt.comp
        ((φ j).continuousAt hx)).congr ?_
      filter_upwards [(φ j).open_source.mem_nhds hx] with y hy
      exact (hGs y j hy).symm
    · have hcl : IsClosed ((φ j).symm '' tsupport (f j)) :=
        ((hcs j).isCompact.image_of_continuousOn
          ((φ j).continuousOn_symm.mono (hts j))).isClosed
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨w, hw, hwx⟩ =>
        hx (hwx ▸ (φ j).map_target (hts j hw))] with y hy
      exact (carry_eq_zero hy).symm
  have hχ : ∀ x₀ ∈ L, ∃ i, x₀ ∈ (e (idx i)).source ∧ χ (idx i) (e (idx i) x₀) = 1 := by
    intro x₀ hx₀
    obtain ⟨a, ha, hxa, hball⟩ := mem_iUnion₂.1 (hs hx₀)
    refine ⟨s.equivFin ⟨a, ha⟩, ?_⟩
    rw [show idx (s.equivFin ⟨a, ha⟩) = a by simp [idx]]
    exact ⟨hxa, (χ a).one_of_mem_closedBall (ball_subset_closedBall hball)⟩
  have hsep : ∀ x₀ ∈ L, ∀ x, G x = G x₀ → x = x₀ := by
    intro x₀ hx₀ x hx
    obtain ⟨i, hi, hi1⟩ := hχ x₀ hx₀
    have h0 : G x (i, 0) = 1 := by simp [hx, hGs x₀ (i, 0) hi, f, φ, hi1]
    have hxs : x ∈ (e (idx i)).source := by
      by_contra h
      rw [hG0 x (i, 0) h] at h0
      exact zero_ne_one h0
    rw [hGs x (i, 0) hxs] at h0
    have h1 : χ (idx i) (e (idx i) x) = 1 := by simpa [f, φ] using h0
    have hre := congrFun hx (i, 1)
    have him := congrFun hx (i, 2)
    rw [hGs x (i, 1) hxs, hGs x₀ (i, 1) hi] at hre
    rw [hGs x (i, 2) hxs, hGs x₀ (i, 2) hi] at him
    refine (e (idx i)).injOn hxs hi (Complex.ext ?_ ?_)
    · simpa [f, φ, h1, hi1] using hre
    · simpa [f, φ, h1, hi1] using him
  have hball : ∀ a : L, ∃ η > 0, ∀ x, dist (G x) (G a) < 2 * η → x ∈ N a := by
    intro a
    have hcl : IsCompact (G '' (interior (N a))ᶜ) :=
      isOpen_interior.isClosed_compl.isCompact.image hGc
    have hnot : G a ∉ G '' (interior (N a))ᶜ := fun ⟨x, hx, he⟩ =>
      hx ((hsep a a.2 x he).symm ▸ mem_interior_iff_mem_nhds.2 (hN a a.2))
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 hcl.isClosed.isOpen_compl _ hnot
    refine ⟨η / 2, half_pos hη, fun x hx => ?_⟩
    by_contra hxN
    exact hsub (mem_ball.2 (by linarith)) ⟨x, fun h => hxN (interior_subset h), rfl⟩
  choose η hη hηN using hball
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun a : L => G ⁻¹' ball (G a) (η a))
    (fun a => isOpen_ball.preimage hGc) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hη _)⟩
  obtain ⟨η₀, hη₀, hη₀1, hη₀t⟩ : ∃ η₀ > 0, η₀ < 1 ∧ ∀ a ∈ t, η₀ ≤ η a := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, one_half_pos, by norm_num, by simp⟩
    · refine ⟨min (1 / 2) (t.inf' hne η), lt_min one_half_pos ((Finset.lt_inf'_iff hne).2
        fun a _ => hη a), (min_le_left _ _).trans_lt (by norm_num),
        fun a ha => (min_le_right _ _).trans (Finset.inf'_le η ha)⟩
  refine ⟨s.card, φ, f, η₀, ⋃ a ∈ s, K₀ a, hη₀, s.isCompact_biUnion fun a _ => hK₀ a,
    disjoint_iUnion₂_left.2 fun a _ => hK₀P a,
    fun j => ⟨he _, hsmooth j, hcs j, hts j, (heK _).trans
      (subset_biUnion_of_mem (u := fun a => K₀ a) (s.equivFin.symm j.1).2)⟩,
    fun {Y} h hinj S hS => ?_⟩
  have hcarry : ∀ x ∈ ⋃ a ∈ s, K₀ a, ∀ j,
      carry (h ∘ (φ j).symm) (φ j).target (f j) (h x) = G x j := by
    intro x hxK j
    have hsrc : (φ j).source ⊆ ⋃ a ∈ s, K₀ a :=
      (heK _).trans (subset_biUnion_of_mem (u := fun a => K₀ a) (s.equivFin.symm j.1).2)
    by_cases hx : x ∈ (φ j).source
    · have hi : InjOn (h ∘ (φ j).symm) (φ j).target :=
        hinj.comp (φ j).symm.injOn fun w hw => hsrc ((φ j).map_target hw)
      rw [hGs x j hx, ← carry_apply (g := f j) hi ((φ j).map_source hx), comp_apply,
        (φ j).left_inv hx]
    · rw [hG0 x j hx]
      refine carry_eq_zero fun ⟨w, hw, hwx⟩ => hx ?_
      exact hinj (hsrc ((φ j).map_target (hts j hw))) hxK hwx ▸ (φ j).map_target (hts j hw)
  by_cases hdis : Disjoint S (h '' L)
  · exact Or.inl hdis
  obtain ⟨y₀, hy₀S, x₀, hx₀, rfl⟩ := not_disjoint_iff.1 hdis
  obtain ⟨i, hi, hi1⟩ := hχ x₀ hx₀
  have hKi : (e (idx i)).source ⊆ ⋃ a ∈ s, K₀ a :=
    (heK _).trans (subset_biUnion_of_mem (u := fun a => K₀ a) (s.equivFin.symm i).2)
  obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.1 (ht hx₀)
  refine Or.inr ⟨a, a.2, fun y hy => ?_⟩
  have hyi : y ∈ h '' (e (idx i)).source := by
    have h1 := hS (i, 0) y hy _ hy₀S
    rw [hcarry x₀ (hKi hi), hGs x₀ (i, 0) hi] at h1
    by_contra hno
    have h0 : carry (h ∘ (φ (i, 0)).symm) (φ (i, 0)).target (f (i, 0)) y = 0 :=
      carry_eq_zero fun ⟨w, hw, hwy⟩ => hno ⟨_, (φ (i, 0)).map_target (hts _ hw), hwy⟩
    rw [h0] at h1
    simp [f, φ, hi1] at h1
    linarith
  obtain ⟨x, hx, rfl⟩ := hyi
  refine ⟨x, ⟨hηN a x ?_, hKi hx⟩, rfl⟩
  have h2 : dist (G x) (G x₀) ≤ η₀ := (dist_pi_le_iff hη₀.le).2 fun j => by
    rw [Real.dist_eq, ← hcarry x (hKi hx), ← hcarry x₀ (hKi hi)]
    exact hS j _ hy _ hy₀S
  have h3 : dist (G x₀) (G a) < η a := hxa
  linarith [dist_triangle (G x) (G x₀) (G a), hη₀t a hat]

omit [CompactSpace X] in
/-- **The short segment.**  Carried test functions hardly vary on one of the segments across of a
long strip, for finitely many strips at once. -/
theorem exists_strip_oscillation_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : ι → OpenPartialHomeomorph X ℂ) (f : ι → ℂ → ℝ)
    (hφ : ∀ j, φ j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ ContDiff ℝ 1 (f j) ∧
      HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (φ j).target)
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] (h : X → Y)
      (V : Set X), IsOpen V → (∀ j, (φ j).source ⊆ V) → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h V →
      InjOn h V → HasDilatationLE h V (1 / 2) → ∀ (t₁ t₂ : ℝ), M ≤ t₂ - t₁ →
      ∀ (c : κ → ℂ → Y) (O : κ → Set ℂ), (∀ s, IsOpen (O s) ∧
        Icc t₁ t₂ ×ℂ Icc 0 (2 * Real.pi) ⊆ O s ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (c s) (O s) ∧
        InjOn (c s) (Icc t₁ t₂ ×ℂ Ico 0 (2 * Real.pi)) ∧ HasDilatationLE (c s) (O s) (1 / 2)) →
      ∃ t ∈ Icc t₁ t₂, ∀ s j, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ∀ θ' ∈ Icc (0 : ℝ) (2 * Real.pi),
          |carry (h ∘ (φ j).symm) (φ j).target (f j) (c s (t + θ * Complex.I)) -
            carry (h ∘ (φ j).symm) (φ j).target (f j) (c s (t + θ' * Complex.I))| ≤ η := by
  choose E hE using fun j => exists_energy_le (hφ j).2.1 (hφ j).2.2.1
  obtain ⟨M, hM⟩ := exists_segment_oscillation_le (ι := κ × ι) (∑ j, |E j|) hη
  refine ⟨M, fun {Y} _ _ _ h V hV hsrc hh hinj hd t₁ t₂ hMt c O hc => ?_⟩
  set O' : Set ℂ := ⋂ s, O s
  have hO' : IsOpen O' := isOpen_iInter_of_finite fun s => (hc s).1
  have hRO : Icc t₁ t₂ ×ℂ Icc 0 (2 * Real.pi) ⊆ O' := subset_iInter fun s => (hc s).2.1
  set P : κ × ι → ℂ → ℝ := fun q =>
    carry (h ∘ (φ q.2).symm) (φ q.2).target (f q.2) ∘ c q.1
  have key : ∀ q, ContDiffOn ℝ 1 (P q) O' ∧ ∫ w in Icc t₁ t₂ ×ℂ Ico 0 (2 * Real.pi),
      (fderiv ℝ (P q) w Complex.I) ^ 2 ≤ ∑ j, |E j| := fun q => by
    obtain ⟨hatlas, -, -, hts⟩ := hφ q.2
    have hsymm := contMDiffOn_symm_of_mem_maximalAtlas hatlas
    have hmaps : MapsTo (φ q.2).symm (φ q.2).target V := fun w hw =>
      hsrc q.2 ((φ q.2).map_target hw)
    have hsymd : (φ q.2).symm.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
      ⟨hsymm.mdifferentiableOn (by simp),
        (contMDiffOn_of_mem_maximalAtlas hatlas).mdifferentiableOn (by simp)⟩
    have hsym0 : HasDilatationLE (φ q.2).symm (φ q.2).target 0 :=
      hasDilatationLE_zero_of_bijective (f := (φ q.2).symm)
        (fun u hu => hsymd.mdifferentiableAt hu) (fun u hu => hsymd.mfderiv_bijective hu)
    have hsymR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (φ q.2).symm (φ q.2).target :=
      (contMDiffOn_real_of_mdifferentiableOn (φ q.2).open_target
        (hsymm.mdifferentiableOn (by simp))).of_le (by exact_mod_cast le_top)
    have haC := hh.comp hsymR hmaps
    have had : HasDilatationLE (h ∘ (φ q.2).symm) (φ q.2).target (1 / 2) := by
      have := HasDilatationLE.comp (hd.mono hmaps.image_subset le_rfl) hsym0
        (fun u hu => (hsymR.contMDiffAt ((φ q.2).open_target.mem_nhds hu)).mdifferentiableAt
          one_ne_zero)
        (fun u hu => (hh.contMDiffAt (hV.mem_nhds (hmaps hu))).mdifferentiableAt one_ne_zero)
        (by norm_num)
      simpa using this
    have hsub : Icc t₁ t₂ ×ℂ Ico 0 (2 * Real.pi) ⊆ Icc t₁ t₂ ×ℂ Icc 0 (2 * Real.pi) :=
      fun w hw => ⟨hw.1, hw.2.1, hw.2.2.le⟩
    obtain ⟨hP, hPE⟩ := hE q.2 (Z := Y) (φ q.2).open_target hts haC
      (hinj.comp (φ q.2).symm.injOn hmaps) had hO' ((hc q.1).2.2.1.mono (iInter_subset _ _))
      ((hc q.1).2.2.2.2.mono (iInter_subset _ _) le_rfl)
      (isCompact_Icc.reProdIm isCompact_Icc) hRO hsub
      ((Complex.measurable_re measurableSet_Icc).inter (Complex.measurable_im measurableSet_Ico))
      (hc q.1).2.2.2.1
    exact ⟨hP, hPE.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |E j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ q.2)))⟩
  obtain ⟨t, ht, hosc⟩ := hM t₁ t₂ hMt P O' hO' hRO (fun q => (key q).1) fun q => (key q).2
  exact ⟨t, ht, fun s j => hosc (s, j)⟩

omit [CompactSpace X] in
/-- **The short circle.**  Carried test functions hardly vary on one of the circles of a long
annulus, for finitely many annuli at once. -/
theorem exists_circle_oscillation_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : ι → OpenPartialHomeomorph X ℂ) (f : ι → ℂ → ℝ)
    (hφ : ∀ j, φ j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ ContDiff ℝ 1 (f j) ∧
      HasCompactSupport (f j) ∧ tsupport (f j) ⊆ (φ j).target)
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] (h : X → Y)
      (V : Set X), IsOpen V → (∀ j, (φ j).source ⊆ V) → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h V →
      InjOn h V → HasDilatationLE h V (1 / 2) → ∀ (t₁ t₂ : ℝ), M ≤ t₂ - t₁ →
      ∀ (c : κ → ℂ → Y) (O : κ → Set ℂ), (∀ s, IsOpen (O s) ∧
        closedBall 0 (Real.exp t₂) \ ball 0 (Real.exp t₁) ⊆ O s ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (c s) (O s) ∧ InjOn (c s) (O s) ∧
        HasDilatationLE (c s) (O s) (1 / 2)) →
      ∃ t ∈ Icc t₁ t₂, ∀ s j, ∀ y ∈ c s '' sphere 0 (Real.exp t),
        ∀ y' ∈ c s '' sphere 0 (Real.exp t),
          |carry (h ∘ (φ j).symm) (φ j).target (f j) y -
            carry (h ∘ (φ j).symm) (φ j).target (f j) y'| ≤ η := by
  obtain ⟨M, hM⟩ := exists_strip_oscillation_le (κ := κ) φ f hφ hη
  refine ⟨M, fun {Y} _ _ _ h V hV hsrc hh hinj hd t₁ t₂ hMt c O hc => ?_⟩
  have hann : ∀ w : ℂ, w.re ∈ Icc t₁ t₂ → ∀ s, Complex.exp w ∈ O s := fun w hw s => by
    refine (hc s).2.1 ⟨mem_closedBall_zero_iff.2 ?_, fun hb => ?_⟩
    · rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 hw.2
    · rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_exp] at hb
      exact hb.not_ge hw.1
  have hexp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Complex.exp :=
    Complex.contDiff_exp.contMDiff
  have hexp0 : HasDilatationLE Complex.exp univ 0 := by
    refine hasDilatationLE_zero_of_bijective
      (fun u _ => Complex.differentiable_exp.mdifferentiable u) fun u _ => ?_
    rw [mfderiv_eq_fderiv, (Complex.hasDerivAt_exp u).hasFDerivAt.fderiv]
    show Bijective fun a : ℂ => a * Complex.exp u
    exact mulRight_bijective₀ _ (Complex.exp_ne_zero u)
  obtain ⟨t, ht, hosc⟩ := hM h V hV hsrc hh hinj hd t₁ t₂ hMt (fun s => c s ∘ Complex.exp)
    (fun s => Complex.exp ⁻¹' O s) fun s => by
      have hmaps : MapsTo Complex.exp (Complex.exp ⁻¹' O s) (O s) := fun w hw => hw
      refine ⟨(hc s).1.preimage Complex.continuous_exp, fun w hw => hann w hw.1 s,
        (hc s).2.2.1.comp hexp.contMDiffOn hmaps, fun v hv w hw he => ?_, ?_⟩
      · have h1 := (hc s).2.2.2.1 (hann v hv.1 s) (hann w hw.1 s) he
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
        have him := congrArg Complex.im hn
        simp at him
        have hn0 : n = 0 := by
          have h2 : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hv.2.2, hw.2.1]
          have h3 : (-1 : ℝ) * (2 * Real.pi) < n * (2 * Real.pi) := by linarith [hv.2.1, hw.2.2]
          have h4 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
          have h5 := lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
          have h6 : n < 1 := by exact_mod_cast h4
          have h7 : -1 < n := by exact_mod_cast h5
          omega
        simpa [hn0] using hn
      · have := HasDilatationLE.comp ((hc s).2.2.2.2.mono hmaps.image_subset le_rfl)
          (hexp0.mono (subset_univ _) le_rfl)
          (fun u _ => hexp.contMDiffAt.mdifferentiableAt one_ne_zero)
          (fun u hu => ((hc s).2.2.1.contMDiffAt
            ((hc s).1.mem_nhds (hmaps hu))).mdifferentiableAt one_ne_zero)
          (by norm_num)
        simpa using this
  refine ⟨t, ht, fun s j => ?_⟩
  have hcirc : ∀ v ∈ sphere (0 : ℂ) (Real.exp t), ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      Complex.exp (t + θ * Complex.I) = v := by
    intro v hv
    obtain ⟨θ, hθ, he⟩ : Jordan.dir v ∈ Circle.exp '' Icc (0 : ℝ) (0 + 2 * Real.pi) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
      exact Circle.exp_surjective _
    rw [zero_add] at hθ
    refine ⟨θ, hθ, ?_⟩
    rw [Complex.exp_add, ← Complex.ofReal_exp, ← mem_sphere_zero_iff_norm.1 hv, ← Circle.coe_exp,
      he, norm_mul_dir]
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨θ, hθ, rfl⟩ := hcirc v hv
  obtain ⟨θ', hθ', rfl⟩ := hcirc w hw
  exact hosc s j θ hθ θ' hθ'

/-- **A short circle avoids a compact set or is small.** -/
theorem exists_short_circle {κ : Type*} [Fintype κ] {P L : Set X} (hP : P.Finite)
    (hL : IsCompact L) (hLP : Disjoint L P) {N : X → Set X} (hN : ∀ x ∈ L, N x ∈ 𝓝 x) :
    ∃ (M : ℝ) (K : Set X), IsCompact K ∧ Disjoint K P ∧
      ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] (h : X → Y)
        (V : Set X), IsOpen V → K ⊆ V → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h V →
        InjOn h V → HasDilatationLE h V (1 / 2) → ∀ (t₁ t₂ : ℝ), M ≤ t₂ - t₁ →
        ∀ (c : κ → ℂ → Y) (O : κ → Set ℂ), (∀ s, IsOpen (O s) ∧
          closedBall 0 (Real.exp t₂) \ ball 0 (Real.exp t₁) ⊆ O s ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (c s) (O s) ∧ InjOn (c s) (O s) ∧
          HasDilatationLE (c s) (O s) (1 / 2)) →
        ∃ t ∈ Icc t₁ t₂, ∀ s, Disjoint (c s '' sphere 0 (Real.exp t)) (h '' L) ∨
          ∃ a ∈ L, c s '' sphere 0 (Real.exp t) ⊆ h '' (N a ∩ K) := by
  obtain ⟨k, φ, f, η, K, hη, hK, hKP, hφ, hsep⟩ := exists_tests hP hL hLP hN
  obtain ⟨M, hM⟩ := exists_circle_oscillation_le (κ := κ) φ f
    (fun j => ⟨(hφ j).1, (hφ j).2.1, (hφ j).2.2.1, (hφ j).2.2.2.1⟩) hη
  refine ⟨M, K, hK, hKP, fun {Y} _ _ _ h V hV hKV hh hinj hd t₁ t₂ hMt c O hc => ?_⟩
  obtain ⟨t, ht, hosc⟩ :=
    hM h V hV (fun j => (hφ j).2.2.2.2.trans hKV) hh hinj hd t₁ t₂ hMt c O hc
  exact ⟨t, ht, fun s => hsep h (hinj.mono hKV) _ fun j => hosc s j⟩

end StableMappingClass.Moduli
