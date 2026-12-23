/-
Every event is deformed to a flat one without changing the threadings along its germs.
-/
import Canon.Lemmas.Skein.Transparency.Event
import Canon.Lemmas.Skein.Transparency.EventCoordinates
import Canon.Lemmas.Skein.Transparency.EventData
import Canon.Lemmas.Skein.Transparency.GermThread
import Canon.Lemmas.Skein.Transparency.Straight

/-!
# The normal form of an event

At an event the moving core sweeps out a surface transverse to the fixed core, so both cores are
coordinate axes in suitable coordinates.  The framings of the two bands are then turned, without
touching the cores, until the bands are the horizontal strips of a flat event.  At a time other
than that of the event the bands stay germs during the turning, so the threadings along them do
not change.

## Main results

* `Skein.IsEvent.exists_coordinates`: coordinates in which the cores are axes.
* `Skein.IsEvent.exists_flat`: the flat event.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Polynomial
open Skein.StripSurgery (coord coord_apply)

noncomputable section

namespace Skein

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A complex number as the coordinates `0` and `2` around the middle coordinate. -/
def axisPlane : (ℝ × ℂ) ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.2.re, p.1, p.2.im]
      invFun := fun q => (q 1, ⟨q 0, q 2⟩)
      left_inv := fun p => by simp
      right_inv := fun q => by ext k; fin_cases k <;> simp
      map_add' := fun p p' => by ext k; fin_cases k <;> simp
      map_smul' := fun c p => by ext k; fin_cases k <;> simp }

/-- The values of `axisPlane`. -/
theorem axisPlane_apply (p : ℝ × ℂ) : axisPlane p = !₂[p.2.re, p.1, p.2.im] := rfl

/-- The first two coordinates exchanged. -/
def swapPlane : E3 ≃L[ℝ] E3 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toContinuousLinearEquiv

/-- The values of `swapPlane`. -/
theorem swapPlane_apply (q : E3) : swapPlane q = !₂[q 1, q 0, q 2] := by
  ext k
  fin_cases k <;> simp [swapPlane, Equiv.swap_apply_def]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {B : ℝ → Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {s₁ s₂ δ : ℝ}

omit [IsManifold I ∞ M] in
/-- The moving core is a smooth map of the parameter and the time. -/
theorem IsEvent.contMDiff_core (h : IsEvent I B i₁ i₂ s₁ s₂ δ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => B q.2 i₂ (q.1, 0) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2, ((q.1, 0) : ℝ × ℝ)) := by fun_prop
  exact (h.smooth i₂).comp (contMDiff_iff_contDiff.2 h1)

omit [IsManifold I ∞ M] in
/-- The bands at a fixed time are smooth. -/
theorem IsEvent.contMDiff_band (h : IsEvent I B i₁ i₂ s₁ s₂ δ) (u : ℝ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (B u i) :=
  (h.smooth i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))

omit [IsManifold I ∞ M] in
/-- At a time other than that of the event the bands are germs. -/
theorem IsEvent.isBandGerm (h : IsEvent I B i₁ i₂ s₁ s₂ δ) {u : ℝ} (hu : |u| ≤ δ) (hu0 : u ≠ 0) :
    IsBandGerm I (B u) := by
  have hm : u ∈ Icc (-δ) δ := abs_le.1 hu
  refine ⟨h.contMDiff_band u, h.periodic u, h.immersed u hm, fun i j s s' he => ?_, h.interior u hm⟩
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, h.embedded u hm i s s' he⟩
  by_cases hi : i = i₂
  · subst hi
    exact absurd (h.unique u hm j (Ne.symm hij) s s' he).1 hu0
  by_cases hj : j = i₂
  · subst hj
    exact absurd (h.unique u hm i hij s' s he.symm).1 hu0
  rw [h.fixed u i hi, h.fixed u j hj] at he
  exact absurd he (h.disjoint i j hi hj hij s s')

omit [IsManifold I ∞ M] in
/-- The velocities at the event are independent. -/
theorem IsEvent.velocities_independent (hE : Module.finrank ℝ E = 3)
    (h : IsEvent I B i₁ i₂ s₁ s₂ δ) (x y z : ℝ)
    (h0 : x • KCF.velocity I (fun s => B 0 i₁ (s, 0)) s₁ +
      y • KCF.velocity I (fun s => B 0 i₂ (s, 0)) s₂ +
      z • KCF.velocity I (fun u => B u i₂ (s₂, 0)) 0 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  refine Transparency.velocities_independent hE h.contMDiff_core (θ := s₂) (u := 0) (s := s₁)
    (c := fun s => B 0 i₁ (s, 0)) (eq_top_iff.2 fun v _ => ?_) x y z h0
  obtain ⟨a, c, hv⟩ := h.transverse v
  exact Submodule.mem_sup.2 ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, hv⟩

/-- **Coordinates at an event.**  In the coordinates `φ` and at the scale `a` the fixed core is
the first axis and the moving core at the time `a * z` is the line `(0, ·, z)`. -/
theorem IsEvent.exists_coordinates (hE : Module.finrank ℝ E = 3)
    (h : IsEvent I B i₁ i₂ s₁ s₂ δ) :
    ∃ (φ : E3 → M) (a : ℝ), 0 < a ∧ 16 * a < 1 ∧ 8 * a ≤ δ ∧ ContMDiff 𝓘(ℝ, E3) I ∞ φ ∧
      Injective φ ∧ (∀ q, Bijective (mfderiv 𝓘(ℝ, E3) I φ q)) ∧
      (∀ y, |y| ≤ 8 → B 0 i₁ (s₁ + a * y, 0) = φ !₂[y, 0, 0]) ∧
      ∀ x z, |x| ≤ 8 → |z| ≤ 8 → B (a * z) i₂ (s₂ + a * x, 0) = φ !₂[0, x, z] := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have h0m : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith [h.pos], h.pos.le⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s => B 0 i₁ (s, 0) :=
    (h.contMDiff_band 0 i₁).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))
  have hshift : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((s₂ + q.1, q.2) : ℝ × ℝ) := by fun_prop
  have hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => B q.2 i₂ (s₂ + q.1, 0) :=
    h.contMDiff_core.comp (contMDiff_iff_contDiff.2 hshift)
  have hmid : B 0 i₂ (s₂ + 0, 0) = B 0 i₁ (s₁, 0) := by rw [add_zero]; exact h.meet
  have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s => B 0 i₂ (s, 0) :=
    (h.contMDiff_band 0 i₂).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))
  have hsh : KCF.velocity I (fun s => B 0 i₂ (s₂ + s, 0)) 0 =
      KCF.velocity I (fun s => B 0 i₂ (s, 0)) s₂ := by
    have hd : HasFDerivAt (fun s : ℝ => s₂ + s) (ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasFDerivAt_id (0 : ℝ)).const_add s₂
    have e := ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) hd.hasMFDerivAt).mfderiv
    have hpt : ∀ x : ℝ, x = s₂ → (show E from mfderiv 𝓘(ℝ, ℝ) I (fun s => B 0 i₂ (s, 0)) x 1) =
        (show E from mfderiv 𝓘(ℝ, ℝ) I (fun s => B 0 i₂ (s, 0)) s₂ 1) := by
      rintro x rfl
      rfl
    refine Eq.trans ?_ (hpt _ (add_zero s₂))
    show (show E from mfderiv 𝓘(ℝ, ℝ) I
      ((fun s => B 0 i₂ (s, 0)) ∘ fun s : ℝ => s₂ + s) 0 1) = _
    rw [e]
    rfl
  obtain ⟨f, hf, hax⟩ := KCF.exists_isLocalDiffeomorphAt_of_transverse₃ hE hγ hσ (t₀ := s₁)
    (by simpa using hmid) (h.interior 0 h0m i₁ s₁) (fun x y z hxyz => by
      refine h.velocities_independent hE x y z ?_
      dsimp only at hxyz
      rw [hsh, add_zero] at hxyz
      exact hxyz)
  have hsmall : ∀ᶠ q : E3 in 𝓝 0, |q 0| < min δ (1 / 2) :=
    ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs.tendsto' 0 0 (by simp)).eventually
      (eventually_lt_nhds (lt_min h.pos one_half_pos))
  obtain ⟨φ, a, ha, hφ, hinj, hbij, hφf⟩ :=
    KCF.exists_injective_chart_of_isLocalDiffeomorphAt hf (inter_mem hax hsmall)
  have hin : ∀ {x y z : ℝ}, |x| ≤ 8 → |y| ≤ 8 → |z| ≤ 8 → ∀ k, |(!₂[x, y, z] : E3) k| ≤ 8 :=
    fun hx hy hz k => by fin_cases k <;> simpa
  have h8 : |(8 : ℝ)| ≤ 8 := by norm_num
  have h0' : |(0 : ℝ)| ≤ 8 := by norm_num
  have hbound := (hφf !₂[8, 0, 0] (hin h8 h0' h0')).1.2
  simp only [mem_ofPred_eq, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
    abs_of_pos (by positivity : (0 : ℝ) < a * 8)] at hbound
  refine ⟨φ, a, ha, by linarith [min_le_right δ (1 / 2)], by linarith [min_le_left δ (1 / 2)],
    hφ, hinj, hbij, fun y hy => ?_, fun x z hx hz => ?_⟩
  · obtain ⟨hN, he⟩ := hφf !₂[y, 0, 0] (hin hy h0' h0')
    have e1 := hN.1.1
    have e2 : a • (!₂[y, 0, 0] : E3) = !₂[a * y, 0, 0] := by ext k; fin_cases k <;> simp
    rw [he, e2]
    simpa [e2] using e1.symm
  · obtain ⟨hN, he⟩ := hφf !₂[0, x, z] (hin h0' hx hz)
    have e1 := hN.1.2
    have e2 : a • (!₂[0, x, z] : E3) = !₂[0, a * x, a * z] := by ext k; fin_cases k <;> simp
    rw [he, e2]
    simpa [e2] using e1.symm

variable [T2Space M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- **The normal form.**  An event has the same threadings along its germs, shortly before and
after, as a flat one. -/
theorem IsEvent.exists_flat (hE : Module.finrank ℝ E = 3) (P : Fin n → R[X])
    (h : IsEvent I B i₁ i₂ s₁ s₂ δ) :
    ∃ (B' : ℝ → Fin n → ℝ × ℝ → M) (χ : E3 → M) (r δ' : ℝ), δ' ≤ δ ∧
      IsFlatEvent I B' χ i₁ i₂ s₁ s₂ δ' r ∧
      ∀ v, v ≠ 0 → |v| ≤ δ' → germThread o A P (B v) = germThread o A P (B' v) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  obtain ⟨φ, a, ha, ha16, haδ, hφ, hinj, hbij, hax₁, hax₂⟩ := h.exists_coordinates hE
  have hmem : ∀ z, |z| ≤ 8 → a * z ∈ Icc (-δ) δ := fun z hz => abs_le.1 (by
    rw [abs_mul, abs_of_pos ha]
    nlinarith)
  have ha' : 16 * |a| < 1 := by rwa [abs_of_pos ha]
  -- the moving band, turned
  have hg₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B (a * p.1) i₂ p.2 :=
    (h.smooth i₂).comp (contMDiff_iff_contDiff.2
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
  obtain ⟨F₂, hF₂s, hF₂p, hF₂c, hF₂i, ⟨η₂, hη₂, hF₂0⟩, hF₂1⟩ :=
    KCF.exists_straightBand (J := Unit) (g := fun z => B (a * z) i₂) hg₂
      (fun z => h.periodic _ i₂) (φ := fun _ => φ) (fun _ => hφ) (fun _ => hinj) (fun _ => hbij)
      (s := fun _ => s₂) (c := fun _ => a) (fun _ => ha.ne') (fun _ => ha') (fun _ _ _ _ _ => rfl)
      axisPlane contDiff_id
      (fun z _ x hz hx => by rw [axisPlane_apply]; simpa using hax₂ x z hx hz)
      fun z τ hz => h.immersed _ (hmem z hz) i₂ τ
  -- the fixed band, turned
  obtain ⟨F₁, hF₁s, hF₁p, hF₁c, hF₁i, ⟨η₁, hη₁, hF₁0⟩, hF₁1⟩ :=
    KCF.exists_straightBand (J := Unit) (g := fun _ => B 0 i₁)
      ((h.contMDiff_band 0 i₁).comp (contMDiff_iff_contDiff.2 contDiff_snd))
      (fun _ => h.periodic 0 i₁) (φ := fun _ q => φ (swapPlane q))
      (fun _ => hφ.comp swapPlane.contDiff.contMDiff) (fun _ => hinj.comp swapPlane.injective)
      (fun _ q => by
        have e := mfderiv_comp q (hφ.mdifferentiableAt (by simp))
          swapPlane.differentiableAt.mdifferentiableAt
        rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv] at e
        change Bijective (mfderiv 𝓘(ℝ, E3) I (φ ∘ swapPlane) q)
        rw [e]
        exact (hbij _).comp swapPlane.bijective)
      (s := fun _ => s₁) (c := fun _ => a) (fun _ => ha.ne') (fun _ => ha') (fun _ _ _ _ _ => rfl)
      axisPlane contDiff_const (h := fun _ => 0)
      (fun z _ x hz hx => by rw [axisPlane_apply, swapPlane_apply]; simpa using hax₁ x hx)
      fun z τ hz => h.immersed 0 (by simpa using hmem 0 (by norm_num)) i₁ τ
  -- the bands at the stage `u` of the turning, made wider by the factor `k`
  set D : ℝ → ℝ → ℝ → Fin n → ℝ × ℝ → M := fun u k v =>
    update (update (B 0) i₁ fun p => F₁ u 0 (widthAffine 0 k p)) i₂
      fun p => F₂ u (v / a) (widthAffine 0 k p) with hD
  have hD₂ : ∀ u k v, D u k v i₂ = fun p => F₂ u (v / a) (widthAffine 0 k p) := fun u k v =>
    update_self ..
  have hD₁ : ∀ u k v, D u k v i₁ = fun p => F₁ u 0 (widthAffine 0 k p) := fun u k v => by
    rw [hD]
    simp only
    rw [update_of_ne h.ne, update_self]
  have hD₀ : ∀ u k v i, i ≠ i₁ → i ≠ i₂ → D u k v i = B 0 i := fun u k v i hi₁ hi₂ => by
    rw [hD]
    simp only
    rw [update_of_ne hi₂, update_of_ne hi₁]
  have hscale : ∀ v, |v| ≤ a → |v / a| ≤ 6 ∧ a * KCF.zClamp (v / a) = v := fun v hv => by
    have hv6 : |v / a| ≤ 6 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
      linarith
    exact ⟨hv6, by rw [KCF.zClamp_of_abs_le hv6, mul_div_cancel₀ _ ha.ne']⟩
  have hcore : ∀ u k v, |v| ≤ a → ∀ i s, D u k v i (s, 0) = B v i (s, 0) := by
    intro u k v hv i s
    by_cases hi₂ : i = i₂
    · subst hi₂
      simp only [hD₂, widthAffine_apply, mul_zero, add_zero, hF₂c, (hscale v hv).2]
    by_cases hi₁ : i = i₁
    · subst hi₁
      simp only [hD₁, widthAffine_apply, mul_zero, add_zero, hF₁c, h.fixed v i hi₂]
    rw [hD₀ u k v i hi₁ hi₂, h.fixed v i hi₂]
  have hsmooth : ∀ fu fk fv : ℝ → ℝ, ContDiff ℝ ∞ fu → ContDiff ℝ ∞ fk → ContDiff ℝ ∞ fv → ∀ i,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => D (fu p.1) (fk p.1) (fv p.1) i p.2 := by
    intro fu fk fv hu hk hv i
    have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => widthAffine 0 (fk p.1) p.2 := by
      unfold widthAffine
      fun_prop
    by_cases hi₂ : i = i₂
    · subst hi₂
      simp only [hD₂]
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          (((fu p.1, fv p.1 / a) : ℝ × ℝ), widthAffine 0 (fk p.1) p.2) :=
        ((hu.comp contDiff_fst).prodMk ((hv.comp contDiff_fst).div_const _)).prodMk hw
      exact hF₂s.comp (contMDiff_iff_contDiff.2 h1)
    by_cases hi₁ : i = i₁
    · subst hi₁
      simp only [hD₁]
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          (((fu p.1, 0) : ℝ × ℝ), widthAffine 0 (fk p.1) p.2) :=
        ((hu.comp contDiff_fst).prodMk contDiff_const).prodMk hw
      exact hF₁s.comp (contMDiff_iff_contDiff.2 h1)
    simp only [hD₀ _ _ _ i hi₁ hi₂]
    exact (h.contMDiff_band 0 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)
  have hper : ∀ u k v i s t, D u k v i (s + 1, t) = D u k v i (s, t) := by
    intro u k v i s t
    by_cases hi₂ : i = i₂
    · subst hi₂
      simp only [hD₂, widthAffine_apply, hF₂p]
    by_cases hi₁ : i = i₁
    · subst hi₁
      simp only [hD₁, widthAffine_apply, hF₁p]
    rw [hD₀ u k v i hi₁ hi₂, h.periodic]
  have himm : ∀ u k v, k ≠ 0 → ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (D u k v i) (s, 0)) := by
    intro u k v hk i s
    have key : ∀ (g : ℝ × ℝ → M), ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g →
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)) →
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => g (widthAffine 0 k p)) (s, 0)) :=
      fun g hg hg' => injective_mfderiv_comp_widthAffine hg 0 hk (s, 0) (by
        rw [widthAffine_apply, mul_zero, add_zero]
        exact hg')
    by_cases hi₂ : i = i₂
    · subst hi₂
      rw [hD₂]
      refine key (F₂ u (v / a)) (hF₂s.comp (f := fun q : ℝ × ℝ => (((u, v / a) : ℝ × ℝ), q))
        (contMDiff_iff_contDiff.2 ?_)) (hF₂i _ _ _)
      exact contDiff_const.prodMk contDiff_id
    by_cases hi₁ : i = i₁
    · subst hi₁
      rw [hD₁]
      refine key (F₁ u 0) (hF₁s.comp (f := fun q : ℝ × ℝ => (((u, 0) : ℝ × ℝ), q))
        (contMDiff_iff_contDiff.2 ?_)) (hF₁i _ _ _)
      exact contDiff_const.prodMk contDiff_id
    rw [hD₀ u k v i hi₁ hi₂]
    exact h.immersed 0 (by simpa using hmem 0 (by norm_num)) i s
  have ha4 : (4 : ℝ) / a ≠ 0 := div_ne_zero (by norm_num) ha.ne'
  have hva : ∀ {v}, v ∈ Icc (-a) a → |v| ≤ a ∧ v ∈ Icc (-δ) δ := fun {v} hv =>
    ⟨abs_le.2 hv, by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨fun v => D 1 (4 / a) v, fun q => φ (swapPlane (a⁻¹ • q)), a, a, by linarith,
    { toIsEvent :=
        { pos := ha
          ne := h.ne
          smooth := hsmooth _ _ _ contDiff_const contDiff_const contDiff_id
          periodic := hper 1 _
          fixed := fun v i hi => ?_
          immersed := fun v _ i s => himm 1 _ v ha4 i s
          interior := fun v hv i s => ?_
          embedded := fun v hv i s s' he => ?_
          disjoint := fun i j hi hj hij s s' => ?_
          unique := fun v hv i hi s s' he => ?_
          meet := ?_
          transverse := fun w => ?_ }
      radius_pos := ha
      radius_le := le_rfl
      radius_lt := by linarith
      chart_smooth := hφ.comp (swapPlane.contDiff.comp (contDiff_id.const_smul a⁻¹)).contMDiff
      chart_injective := hinj.comp (swapPlane.injective.comp
        (smul_right_injective E3 (inv_ne_zero ha.ne')))
      chart_bijective := fun q => ?_
      moving := fun v x t hv hx ht => ?_
      fixed_flat := fun y t hy ht => ?_ }, fun v hv0 hv => ?_⟩
  · by_cases hi₁ : i = i₁
    · subst hi₁
      rw [hD₁, hD₁]
    · rw [hD₀ _ _ _ i hi₁ hi, hD₀ _ _ _ i hi₁ hi]
  · rw [hcore _ _ v (hva hv).1]
    exact h.interior v (hva hv).2 i s
  · rw [hcore _ _ v (hva hv).1, hcore _ _ v (hva hv).1] at he
    exact h.embedded v (hva hv).2 i s s' he
  · rw [hcore _ _ 0 (by simpa using ha.le), hcore _ _ 0 (by simpa using ha.le)]
    exact h.disjoint i j hi hj hij s s'
  · rw [hcore _ _ v (hva hv).1, hcore _ _ v (hva hv).1] at he
    exact h.unique v (hva hv).2 i hi s s' he
  · rw [hcore _ _ 0 (by simpa using ha.le), hcore _ _ 0 (by simpa using ha.le)]
    exact h.meet
  · obtain ⟨p, c, hpc⟩ := h.transverse w
    refine ⟨p, c, Eq.trans ?_ hpc⟩
    have e2 : (fun q : ℝ × ℝ => D 1 (4 / a) q.2 i₂ (q.1, 0)) =ᶠ[𝓝 (s₂, 0)]
        fun q => B q.2 i₂ (q.1, 0) := by
      filter_upwards [((continuous_abs.comp continuous_snd).tendsto' ((s₂, 0) : ℝ × ℝ) 0
        (by simp)).eventually (eventually_lt_nhds ha)] with q hq
      exact hcore 1 _ q.2 (le_of_lt hq) i₂ q.1
    have e1 : (fun y : ℝ => D 1 (4 / a) 0 i₁ (y, 0)) = fun y => B 0 i₁ (y, 0) :=
      funext fun y => hcore 1 _ 0 (by simpa using ha.le) i₁ y
    rw [e2.mfderiv_eq, e1]
    rfl
  · have hd : HasFDerivAt (fun p : E3 => swapPlane (a⁻¹ • p))
        ((swapPlane : E3 →L[ℝ] E3).comp (a⁻¹ • ContinuousLinearMap.id ℝ E3)) q :=
      (swapPlane : E3 →L[ℝ] E3).hasFDerivAt.comp q ((hasFDerivAt_id q).const_smul a⁻¹)
    have e := mfderiv_comp q (hφ.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at e
    change Bijective (mfderiv 𝓘(ℝ, E3) I (φ ∘ fun p : E3 => swapPlane (a⁻¹ • p)) q)
    rw [e]
    refine (hbij _).comp (swapPlane.bijective.comp ?_)
    show Bijective fun p : E3 => a⁻¹ • p
    exact ⟨smul_right_injective E3 (inv_ne_zero ha.ne'),
      fun p => ⟨a • p, by simp [smul_smul, ha.ne']⟩⟩
  · have hx' : |x / a| ≤ 5 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
      linarith
    have hc : coord s₂ a (s₂ + x) = x / a := by
      have := coord_apply ha.ne' s₂ (t := x / a) (by
        rw [mul_div_cancel₀ _ ha.ne']
        linarith) 0
      rwa [mul_div_cancel₀ _ ha.ne', Int.cast_zero, add_zero] at this
    rw [hD₂]
    simp only [widthAffine_apply, zero_add]
    rw [hF₂1 _ () _ _ (hc.symm ▸ hx'), hc, KCF.zClamp_of_abs_le (hscale v hv).1, axisPlane_apply,
      swapPlane_apply]
    congr 1
    ext k
    fin_cases k <;> simp [div_eq_inv_mul] <;> field_simp
    simp
  · have hy' : |y / a| ≤ 5 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
      linarith
    have hc : coord s₁ a (s₁ + y) = y / a := by
      have := coord_apply ha.ne' s₁ (t := y / a) (by
        rw [mul_div_cancel₀ _ ha.ne']
        linarith) 0
      rwa [mul_div_cancel₀ _ ha.ne', Int.cast_zero, add_zero] at this
    rw [hD₁]
    simp only [widthAffine_apply, zero_add]
    rw [hF₁1 _ () _ _ (hc.symm ▸ hy'), hc, axisPlane_apply]
    congr 2
    ext k
    fin_cases k <;> simp [div_eq_inv_mul]
    field_simp
  · -- the turning at the time `v`
    have hk : ∀ u ∈ Icc (0 : ℝ) 1, 1 + u * (4 / a - 1) ≠ 0 := fun u hu => by
      have h4 : 1 ≤ 4 / a := by rw [le_div_iff₀ ha]; linarith
      nlinarith [mul_nonneg hu.1 (sub_nonneg.2 h4)]
    have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (D u (1 + u * (4 / a - 1)) v) := fun u hu => by
      obtain ⟨-, -, -, hdist, hint⟩ := h.isBandGerm (hv.trans (by linarith)) hv0
      refine ⟨fun i => ?_, hper _ _ _, himm _ _ v (hk u hu), fun i j s s' he => ?_, fun i s => ?_⟩
      · exact (hsmooth (fun _ => u) (fun _ => 1 + u * (4 / a - 1)) (fun _ => v) contDiff_const
          contDiff_const contDiff_const i).comp
          (contMDiff_iff_contDiff.2 ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id))
      · rw [hcore _ _ v hv, hcore _ _ v hv] at he
        exact hdist i j s s' he
      · rw [hcore _ _ v hv]
        exact hint i s
    have hfam := germThread_eq_of_family o A (Φ := fun u => D u (1 + u * (4 / a - 1)) v)
      (hsmooth (fun u => u) (fun u => 1 + u * (4 / a - 1)) (fun _ => v) contDiff_id
        (contDiff_const.add (contDiff_id.mul contDiff_const)) contDiff_const) hgerm P
    rw [zero_mul, add_zero, one_mul, add_sub_cancel] at hfam
    rw [← hfam]
    have h00 := hgerm 0 (left_mem_Icc.2 zero_le_one)
    rw [zero_mul, add_zero] at h00
    refine germThread_congr o A (h.isBandGerm (hv.trans (by linarith)) hv0) h00 (δ := min η₁ η₂)
      (lt_min hη₁ hη₂) (fun i s t ht => ?_) P
    by_cases hi₂ : i = i₂
    · subst hi₂
      simp only [hD₂, widthAffine_apply, zero_add, one_mul]
      rw [hF₂0 _ _ _ (ht.trans (min_le_right _ _)), (hscale v hv).2]
    by_cases hi₁ : i = i₁
    · subst hi₁
      simp only [hD₁, widthAffine_apply, zero_add, one_mul]
      rw [hF₁0 _ _ _ (ht.trans (min_le_left _ _)), h.fixed v i hi₂]
    rw [hD₀ _ _ _ i hi₁ hi₂, h.fixed v i hi₂]

end Skein
