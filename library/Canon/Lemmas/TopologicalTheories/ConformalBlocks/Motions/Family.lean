/-
Motions of a smooth family of pointed curves in all directions, with smooth expansions.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.ConformalBlock.Finiteness.GlobalTails
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Functions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Frame

/-!
# Smooth families of motions

Along a critical frame `g` of a smooth family combinations `φ` of the interpolating families take
the derivatives of `g` in a direction as values at the critical points.  The fields along which
the speed of `g` is `φ` are motions in that direction, with expansions smooth in the parameter and
linear in the direction, read on discs as smooth families of holomorphic functions over powers.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.motionQuotient`: the field of such a motion read in
  the coordinate at a point.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsCriticalFrame.exists_isMotion`: the motions.
* `FarTopology.ConformalBlocks.PointedCurve.IsCriticalFrame.exists_motion_reading`: their readings.
* `FarTopology.ConformalBlocks.PointedCurve.IsCriticalFrame.exists_motion_series`: their series.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.exists_motion_family`: existence.
-/

noncomputable section

open BordismB Filter Set Metric Asymptotics StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : P → PointedCurve S m}

/-- In the coordinate at the point `i` the quotient of what is left of `φ` after the derivative of
`g` in the direction `v` by the derivative of `g`: the reading of the field along which the speed
of `g` is `φ`. -/
def motionQuotient (c : P → PointedCurve S m) (g : P → S.surface.carrier → ℂ) (p v : P)
    (φ : S.surface.carrier → ℂ) (i : PointIndex S m) (s : ℂ) : ℂ :=
  (φ ((c p).coordInv i s) - fderiv ℝ (fun q => g q ((c q).coordInv i s)) p v) /
    deriv (fun u => g p ((c p).coordInv i u)) s

variable [FiniteDimensional ℝ P]

/-- A family of functions is smooth in the parameter at each point off the points. -/
theorem IsFunctionFamily.contDiffAt_param (hc : IsSmoothFamily c) {U : Set P} (hU : IsOpen U)
    {N : PointIndex S m → ℕ} {g : P → S.surface.carrier → ℂ} (hg : IsFunctionFamily c U N g)
    {p : P} (hp : p ∈ U) {y : S.surface.carrier} (hy : y ∉ range (c p).point) :
    ContDiffAt ℝ ∞ (fun q => g q y) p :=
  contMDiffAt_iff_contDiffAt.1 <|
    (hg.contMDiffOn.contMDiffAt ((hc.isOpen_compl_points hU).mem_nhds ⟨hp, hy⟩)).comp p
      (f := fun q => (q, y)) (contMDiffAt_id.prodMk contMDiffAt_const)

variable {κ : Type*} [Fintype κ] {J : Set P} {N M : PointIndex S m → ℕ}
  {g : P → S.surface.carrier → ℂ} {x : κ → P → S.surface.carrier}
  {e : κ → OpenPartialHomeomorph S.surface.carrier ℂ} {F : κ → P → S.surface.carrier → ℂ}

/-- **The motion along a path** in a frame: the series are the expansions of the quotients at a
combination of the interpolating families with the derivatives of `g` as values. -/
theorem IsCriticalFrame.exists_isMotion (hc : IsSmoothFamily c) (h : IsCriticalFrame c J N M g x e F)
    {p : P} (hp : p ∈ J) {γ : ℝ → P} (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (hγp : γ t = p) {v : P}
    (hγv : HasDerivAt γ v t) {a : κ → ℂ}
    (ha : ∀ y, ∑ z, a z * F z p (x y p) = fderiv ℝ (fun q => g q (x y p)) p v)
    {ℓ : PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ i, (ℓ i).IsExpansionAtZero
      (motionQuotient c g p v (fun y => ∑ z, a z * F z p y) i)) :
    ∃ V, IsMotion (fun τ : ℝ => c (γ τ)) t V ℓ := by
  classical
  subst hγp
  have hg := h.isFunctionFamily
  have hJ := h.isOpen
  choose r H K hr hH hHd hK hKd hK0 hread using h.exists_reading
  set O : Set (ℝ × S.surface.carrier) := (fun q : ℝ × S.surface.carrier => (γ q.1, q.2)) ⁻¹'
    {q : P × S.surface.carrier | q.1 ∈ J ∧ q.2 ∉ range (c q.1).point}
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, P).prod (𝓡 2)) ∞
      (fun q : ℝ × S.surface.carrier => (γ q.1, q.2)) :=
    (hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine exists_isMotion_of_function (c := fun τ : ℝ => c (γ τ))
    (hc.isSmoothPath_comp hγ) (t := t) (g := fun τ => g (γ τ)) (O := O)
    ((hc.isOpen_compl_points hJ).preimage hmap.continuous) (fun y hy => ⟨hp, hy⟩)
    (hg.contMDiffOn.comp hmap.contMDiffOn fun q hq => hq)
    (fun τ y hy => hg.isHolomorphicOn _ hy.1 y hy.2)
    (φ := fun y => ∑ z, a z * F z (γ t) y) (fun y hy => ?_) (fun y hy hb => ?_) (fun i => ?_)
  · have hsum : ∀ s : Finset κ,
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (c (γ t)).complexStructure.Curve)
          (fun y => ∑ z ∈ s, a z * F z (γ t) y) y := fun s => by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact mdifferentiableAt_const
      | insert z s hz ih =>
        simp only [Finset.sum_insert hz]
        exact (((h.isFunctionFamily_interpolation z).isHolomorphicOn _ hp y hy).const_smul
          (a z)).add ih
    exact hsum _
  · obtain ⟨y', rfl⟩ := h.exists_eq _ hp y hy hb
    have hd := ((hg.contDiffAt_param hc hJ hp hy).differentiableAt (by simp)).hasFDerivAt
    exact ⟨(ha y').trans (hd.comp_hasDerivAt t hγv).deriv.symm, e y', (h.critical_mem y' _ hp).2,
      (h.contMDiffOn_chart y').1, (h.contMDiffOn_chart y').2, h.isBigO y' _ hp⟩
  · set G : ℝ × ℂ → ℂ := fun q => H i (γ q.1, q.2) / q.2 ^ N i
    have hHat : ∀ s ∈ ball (0 : ℂ) (r i), DifferentiableAt ℝ (H i) (γ t, s) := fun s hs =>
      ((hH i).contDiffAt ((hJ.prod isOpen_ball).mem_nhds ⟨hp, hs⟩)).differentiableAt (by simp)
    have hGd : ∀ s ∈ ball (0 : ℂ) (r i), s ≠ 0 → DifferentiableAt ℝ G (t, s) := fun s hs hs0 => by
      have hm : DifferentiableAt ℝ (fun q : ℝ × ℂ => (γ q.1, q.2)) (t, s) :=
        (((hγ.differentiable (by simp)) t).comp _ differentiableAt_fst).prodMk differentiableAt_snd
      have hpow : DifferentiableAt ℝ (fun q : ℝ × ℂ => q.2 ^ N i) (t, s) := by fun_prop
      exact (((hHat s hs).comp (t, s) hm).fun_mul
        (hpow.fun_inv (pow_ne_zero _ hs0))).congr_of_eventuallyEq
          (.of_forall fun q => div_eq_mul_inv _ _)
    refine ⟨r i, hr i, γ ⁻¹' J, (hJ.preimage hγ.continuous).mem_nhds hp, G, fun s hs hs0 => ?_,
      fun τ hτ s hs hs0 => (hread i _ hτ s hs hs0).1, ?_⟩
    · obtain ⟨-, hder, hnot, -⟩ := hread i _ hp s hs hs0
      refine ⟨hGd s hs hs0, ((hHd i _ hp).differentiableAt (isOpen_ball.mem_nhds hs)).fun_div
        (differentiableAt_pow _) (pow_ne_zero _ hs0), ?_, hnot⟩
      show deriv (fun u => H i (γ t, u) / u ^ N i) s ≠ 0
      rw [hder]
      exact div_ne_zero (hK0 i _ ⟨hp, hs⟩) (pow_ne_zero _ hs0)
    · refine (hℓ i).of_eventuallyEq ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (hr i)), self_mem_nhdsWithin]
        with s hs (hs0 : s ≠ 0)
      have hD := (hHat s hs).hasFDerivAt
      have hev : (fun q => g q ((c q).coordInv i s)) =ᶠ[𝓝 (γ t)]
          fun q => H i (q, s) / s ^ N i :=
        eventually_of_mem (hJ.mem_nhds hp) fun q hq => (hread i q hq s hs hs0).1
      have h1 := ((((hasFDerivAt_prodMk_left (𝕜 := ℝ) (γ t) s).comp_hasDerivAt_of_eq t hγv rfl
        ).congr_of_eventuallyEq (f₁ := fun τ => (γ τ, s)) (.of_forall fun τ => rfl)))
      have h2 : HasDerivAt (fun τ => H i (γ τ, s) / s ^ N i)
          (fderiv ℝ (H i) (γ t, s) (v, 0) / s ^ N i) t :=
        (hD.comp_hasDerivAt t h1).div_const _
      have h3 := (hGd s hs hs0).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))
      have h4 : fderiv ℝ (fun q => g q ((c q).coordInv i s)) (γ t) v =
          fderiv ℝ (H i) (γ t, s) (v, 0) / s ^ N i := by
        have := (hD.comp (γ t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (γ t) s)).mul_const
          (s ^ N i)⁻¹
        rw [hev.fderiv_eq]
        simp only [div_eq_mul_inv]
        rw [HasFDerivAt.fderiv (f := fun q => H i (q, s) * (s ^ N i)⁻¹) this]
        simp [mul_comm]
      have hsl : (fun u => g (γ t) ((c (γ t)).coordInv i u)) =ᶠ[𝓝 s]
          fun u => H i (γ t, u) / u ^ N i := by
        filter_upwards [isOpen_ball.mem_nhds hs, isOpen_ne.mem_nhds hs0] with u hu hu0
        exact (hread i _ hp u hu hu0).1
      have htime : fderiv ℝ G (t, s) (1, 0) = fderiv ℝ (H i) (γ t, s) (v, 0) / s ^ N i :=
        h3.unique h2
      simp only [motionQuotient, h4, hsl.deriv_eq, htime, G]

/-- **The readings of the motions along a frame**: with coefficients smooth in the parameter and
linear in the direction the quotients are smooth families of holomorphic functions over powers. -/
theorem IsCriticalFrame.exists_motion_reading (hc : IsSmoothFamily c)
    (h : IsCriticalFrame c J N M g x e F) :
    ∃ a : P → P → κ → ℂ, (∀ v z, ContDiffOn ℝ ∞ (fun p => a p v z) J) ∧
      (∀ p ∈ J, ∀ v y, ∑ z, a p v z * F z p (x y p) = fderiv ℝ (fun q => g q (x y p)) p v) ∧
      (∀ p (q : ℝ) v w, a p (q • v + w) = (q : ℂ) • a p v + a p w) ∧
      ∀ v i, ∃ (r : ℝ) (Q : P × ℂ → ℂ), 0 < r ∧ ContDiffOn ℝ ∞ Q (J ×ˢ ball 0 r) ∧
        (∀ p ∈ J, DifferentiableOn ℂ (fun s => Q (p, s)) (ball 0 r)) ∧
        ∀ p ∈ J, ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 →
          motionQuotient c g p v (fun y => ∑ z, a p v z * F z p y) i s = Q (p, s) / s ^ M i := by
  classical
  have hJ := h.isOpen
  have hg := h.isFunctionFamily
  have hxJ := h.critical_mem
  choose r H K hr hH hHd hK hKd hK0 hread using h.exists_reading
  choose rf hrf Φ hΦ hΦd hΦe using fun (z : κ) i =>
    (h.isFunctionFamily_interpolation z).expansion i
  -- the values to take
  let b : P → P → κ → ℂ := fun p v y => fderiv ℝ (fun q => g q (x y p)) p v
  have hb : ∀ v y, ContDiffOn ℝ ∞ (fun p => b p v y) J := fun v y => by
    set R : P × ℂ → ℂ := fun a => g a.1 ((e y).symm a.2)
    set T : Set (P × ℂ) := (univ ×ˢ (e y).target) ∩
      (fun a : P × ℂ => (a.1, (e y).symm a.2)) ⁻¹' {q | q.1 ∈ J ∧ q.2 ∉ range (c q.1).point}
    have hj : ContMDiffOn 𝓘(ℝ, P × ℂ) (𝓘(ℝ, P).prod (𝓡 2)) ∞
        (fun a : P × ℂ => (a.1, (e y).symm a.2)) (univ ×ˢ (e y).target) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((h.contMDiffOn_chart y).2.comp contDiff_snd.contMDiff.contMDiffOn fun a ha => ha.2)
    have hT : IsOpen T := hj.continuousOn.isOpen_inter_preimage
      (isOpen_univ.prod (e y).open_target) (hc.isOpen_compl_points hJ)
    have hR : ContDiffOn ℝ ∞ R T := contMDiffOn_iff_contDiffOn.1
      (hg.contMDiffOn.comp (hj.mono inter_subset_left) fun a ha => ha.2)
    have hxT : ∀ p ∈ J, (p, e y (x y p)) ∈ T := fun p hp =>
      ⟨⟨trivial, (e y).map_source (hxJ y p hp).2⟩, by
        show (p, (e y).symm (e y (x y p))) ∈ {q : P × S.surface.carrier | _}
        rw [(e y).left_inv (hxJ y p hp).2]
        exact ⟨hp, (hxJ y p hp).1⟩⟩
    have hu : ContDiffOn ℝ ∞ (fun p => e y (x y p)) J := contMDiffOn_iff_contDiffOn.1
      ((h.contMDiffOn_chart y).1.comp (h.contMDiffOn_critical y) fun p hp => (hxJ y p hp).2)
    refine (((hR.fderiv_of_isOpen hT (m := ∞) le_rfl).comp (contDiffOn_id.prodMk hu)
      hxT).clm_apply (contDiffOn_const (c := (v, (0 : ℂ))))).congr fun p hp => ?_
    have h1 := (((hR.contDiffAt (hT.mem_nhds (hxT p hp))).differentiableAt (by simp)
      ).hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (e y (x y p))))
    have h2 : (fun q => g q (x y p)) = R ∘ fun q => (q, e y (x y p)) :=
      funext fun q => by simp only [R, Function.comp_apply, (e y).left_inv (hxJ y p hp).2]
    simp only [b, h2, h1.fderiv]
    rfl
  obtain ⟨sol, hsol, hsolve⟩ := h.exists_coefficients
  let a : P → P → κ → ℂ := fun p v => sol p (b p v)
  have ha : ∀ v z, ContDiffOn ℝ ∞ (fun p => a p v z) J := fun v => hsol _ (hb v)
  refine ⟨a, ha, fun p hp v => hsolve p hp _, fun p q v w => ?_, fun v i => ?_⟩
  · have hb' : b p (q • v + w) = (q : ℂ) • b p v + b p w := funext fun y => by
      simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_smul, Complex.real_smul]
    simp only [a, hb', map_add, map_smul]
  obtain ⟨δ, hδ0, hδr, hδz⟩ := (eventually_mem_nhdsWithin.and ((eventually_le_nhds (hr i)
    ).filter_mono nhdsWithin_le_nhds |>.and (eventually_all.2 fun z : κ =>
      (eventually_le_nhds (hrf z i)).filter_mono nhdsWithin_le_nhds))
    : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0 ∧ δ ≤ r i ∧ ∀ z : κ, δ ≤ rf z i).exists
  have hsub : ball (0 : ℂ) δ ⊆ ball 0 (r i) := ball_subset_ball hδr
  have hsubW : J ×ˢ ball (0 : ℂ) δ ⊆ J ×ˢ ball (0 : ℂ) (r i) := prod_mono subset_rfl hsub
  refine ⟨δ, fun q => ((∑ z, a q.1 v z * Φ z i q) * q.2 ^ (N i + 1) -
    fderiv ℝ (H i) q (v, 0) * q.2 ^ (M i + 1)) / K i q, hδ0, ?_, fun p hp => ?_,
    fun p hp s hs hs0 => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun q : P × ℂ => ∑ z, a q.1 v z * Φ z i q)
        (J ×ˢ ball (0 : ℂ) δ) := ContDiffOn.sum fun z _ =>
      ((ha v z).comp contDiff_fst.contDiffOn fun q hq => hq.1).mul
        ((hΦ z i).mono (prod_mono subset_rfl (ball_subset_ball (hδz z))))
    have h2 : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (H i) q (v, 0)) (J ×ˢ ball (0 : ℂ) δ) :=
      (((hH i).fderiv_of_isOpen (hJ.prod isOpen_ball) (m := ∞) le_rfl).mono
        hsubW).clm_apply contDiffOn_const
    exact (((h1.mul (contDiffOn_snd.pow (N i + 1))).sub
      (h2.mul (contDiffOn_snd.pow (M i + 1)))).mul
        (((hK i).mono hsubW).inv fun q hq => hK0 i q (hsubW hq))).congr fun q _ => by
      simp only [div_eq_mul_inv, Pi.inv_apply]
  · refine (DifferentiableOn.sub (DifferentiableOn.mul (DifferentiableOn.fun_sum fun z _ => ?_)
      (differentiableOn_id.pow _)) (((differentiableOn_fderiv_param hJ isOpen_ball (hH i)
        (hHd i) v hp).mono hsub).mul (differentiableOn_id.pow _))).div
      ((hKd i p hp).mono hsub) fun s hs => hK0 i _ ⟨hp, hsub hs⟩
    exact ((hΦd z i p hp).mono (ball_subset_ball (hδz z))).const_mul (a p v z)
  have hsr := hsub hs
  have hev : (fun q => g q ((c q).coordInv i s)) =ᶠ[𝓝 p] fun q => H i (q, s) / s ^ N i :=
    eventually_of_mem (hJ.mem_nhds hp) fun q hq => (hread i q hq s hsr hs0).1
  have h4 : fderiv ℝ (fun q => g q ((c q).coordInv i s)) p v =
      fderiv ℝ (H i) (p, s) (v, 0) / s ^ N i := by
    have := ((((hH i).contDiffAt ((hJ.prod isOpen_ball).mem_nhds ⟨hp, hsr⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p s)).mul_const (s ^ N i)⁻¹
    rw [hev.fderiv_eq]
    simp only [div_eq_mul_inv]
    rw [HasFDerivAt.fderiv (f := fun q => H i (q, s) * (s ^ N i)⁻¹) this]
    simp [mul_comm]
  have hsl : (fun u => g p ((c p).coordInv i u)) =ᶠ[𝓝 s] fun u => H i (p, u) / u ^ N i := by
    filter_upwards [isOpen_ball.mem_nhds hsr, isOpen_ne.mem_nhds hs0] with u hu hu0
    exact (hread i p hp u hu hu0).1
  have hΦs : ∀ z, F z p ((c p).coordInv i s) = Φ z i (p, s) / s ^ M i := fun z =>
    hΦe z i p hp s (ball_subset_ball (hδz z) hs) hs0
  simp only [motionQuotient, h4, hsl.deriv_eq, hΦs, mul_div_assoc', (hread i p hp s hsr hs0).2.1]
  rw [← Finset.sum_div]
  have hK' := hK0 i (p, s) ⟨hp, hsr⟩
  field_simp
  ring

/-- **Motions along a frame in all directions.** -/
theorem IsCriticalFrame.exists_motion_series (hc : IsSmoothFamily c)
    (h : IsCriticalFrame c J N M g x e F) :
    ∃ ℓ : P → P → PointIndex S m → LaurentSeries ℂ,
      (∀ p ∈ J, ∀ v, ∃ V, IsMotion (fun τ : ℝ => c (p + τ • v)) 0 V (ℓ p v)) ∧
      (∀ v i, IsSeriesFamily ∞ J fun p => ℓ p v i) ∧
      (∀ p ∈ J, ∀ (a : ℝ) (v w : P),
        ℓ p (a • v + w) = fun i => (a : ℂ) • ℓ p v i + ℓ p w i) ∧
      ∀ v i, ∃ (r : ℝ) (Q : P × ℂ → ℂ), 0 < r ∧ ContDiffOn ℝ ∞ Q (J ×ˢ ball 0 r) ∧
        (∀ p ∈ J, DifferentiableOn ℂ (fun s => Q (p, s)) (ball 0 r)) ∧
        ∀ p ∈ J, (ℓ p v i).IsExpansionAtZero fun s => Q (p, s) / s ^ M i := by
  obtain ⟨a, -, hsolve, halin, hread⟩ := h.exists_motion_reading hc
  choose r Q hr hQ hQd hQe using hread
  choose L hL hLe using fun v i =>
    exists_seriesFamily_div_pow h.isOpen (hr v i) (hQ v i) (hQd v i) (M i)
  have hexp : ∀ p ∈ J, ∀ v i, (L v i p).IsExpansionAtZero
      (motionQuotient c g p v (fun y => ∑ z, a p v z * F z p y) i) := fun p hp v i => by
    refine (hLe v i p hp).of_eventuallyEq ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (hr v i)), self_mem_nhdsWithin]
      with s hs (hs0 : s ≠ 0)
    exact (hQe v i p hp s hs hs0).symm
  refine ⟨fun p v i => L v i p, fun p hp v => ?_, fun v i => hL v i,
    fun p hp q v w => funext fun i => ?_, fun v i => ⟨r v i, Q v i, hr v i, hQ v i, hQd v i,
      hLe v i⟩⟩
  · exact h.exists_isMotion hc hp (contDiff_const.add (contDiff_id.smul contDiff_const))
      (show p + (0 : ℝ) • v = p by simp)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p) (hsolve p hp v)
      (hexp p hp v)
  · refine (hexp p hp (q • v + w) i).eq_series
      ((((hexp p hp v i).smul_series (q : ℂ)).add_series (hexp p hp w i)).of_eventuallyEq
        (.of_forall fun s => ?_))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, motionQuotient, halin, add_mul,
      mul_assoc, Finset.sum_add_distrib, map_add, map_smul, Complex.real_smul]
    rw [← Finset.mul_sum]
    ring

/-- **Motions of a smooth family in all directions.** -/
theorem IsSmoothFamily.exists_motion_family (hc : IsSmoothFamily c) (p₀ : P) :
    ∃ (J : Set P) (ℓ : P → P → PointIndex S m → LaurentSeries ℂ), IsOpen J ∧ p₀ ∈ J ∧
      (∀ p ∈ J, ∀ v, ∃ V, IsMotion (fun τ : ℝ => c (p + τ • v)) 0 V (ℓ p v)) ∧
      (∀ v i, IsSeriesFamily ∞ J fun p => ℓ p v i) ∧
      ∀ p ∈ J, ∀ (a : ℝ) (v w : P),
        ℓ p (a • v + w) = fun i => (a : ℂ) • ℓ p v i + ℓ p w i := by
  obtain ⟨κ, _, J, N, M, g, x, e, F, hpJ, -, h⟩ :=
    hc.exists_isCriticalFrame p₀ (hc.exists_functionFamily_eq p₀) 0
  obtain ⟨ℓ, h1, h2, h3, -⟩ := h.exists_motion_series hc
  exact ⟨J, ℓ, h.isOpen, hpJ, h1, h2, h3⟩

end FarTopology.ConformalBlocks.PointedCurve

end
