/-
Rigid slices from the data of the charts of the moduli space.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Final
import Canon.Lemmas.StableMappingClass.Moduli.Charts.RetractingSlice
import Canon.Lemmas.StableMappingClass.Recon.Framed.Limit
import Canon.Lemmas.StableMappingClass.Recon.Framed.ModelFamily
import Canon.Lemmas.StableMappingClass.Recon.Framed.Slice

/-!
# Rigid slices of smooth curves

At a smooth curve the model curves over a small ball of a retracting slice of the chart data are a
rigid slice: isomorphisms near an automorphism exist into the slice by retraction, and the limits
of isomorphisms in the total space are decided by the test points.

## Main results

* `exists_isRigidSlice_of_sliceData`.
* `hasRigidSlices`.
-/

open Set Metric Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

open StableMappingClass.Moduli

variable {g n k : ℕ} {κ : Type} {C : StableNodalCurve g n} {F : CoverDiscs C}

/-- **Limits in the total space are decided at the test points.** -/
theorem eq_of_tendsToMap (hN : ∃ f P r, F.Normalises f P r) {d : ℕ}
    {h : ∀ a, C.carrier → (F.curveFamily hN a).carrier}
    {Λ : (Fin F.paramDim → ℂ) × (Fin k → ℂ) → Fin F.paramDim → ℂ}
    {l : κ → (Fin F.paramDim → ℂ) →L[ℂ] ℂ} {U : Set (Fin F.paramDim → ℂ)}
    (H : IsSliceData d C (F.curveFamily hN) h (F.testSet (3 / 2)) Λ l U)
    (hh : ∀ a, ∀ x ∈ F.testSet (3 / 2),
      h a x = F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x)
    {a : (Fin d → ℂ) → Fin F.paramDim → ℂ}
    (hw : F.IsSmoothingFamily fun b => F.familyParam (a b))
    (e₀ : RiemannSurface.Biholomorph C.carrier
      (F.curveFamily hN (a (ballCentre d : Fin d → ℂ))).carrier)
    (he₀ : IsNodalIso C (F.curveFamily hN (a (ballCentre d : Fin d → ℂ))) e₀)
    (he₀h : ∀ x, h (a (ballCentre d : Fin d → ℂ)) x = e₀.toEquiv x)
    {b b' : ℕ → BallBase d} (hb₀ : Tendsto b atTop (𝓝 (ballCentre d)))
    (hb₀' : Tendsto b' atTop (𝓝 (ballCentre d)))
    {e : ∀ j, RiemannSurface.Biholomorph ((F.ballFamilyData hN hw).curve (b j)).carrier
      ((F.ballFamilyData hN hw).curve (b' j)).carrier}
    {f : RiemannSurface.Biholomorph ((F.ballFamilyData hN hw).curve (ballCentre d)).carrier
      ((F.ballFamilyData hN hw).curve (ballCentre d)).carrier}
    (hfiso : IsNodalIso ((F.ballFamilyData hN hw).curve (ballCentre d))
      ((F.ballFamilyData hN hw).curve (ballCentre d)) f)
    (hf : TendsToMap (F.ballFamilyData hN hw) (F.ballFamilyData hN hw) atTop
      (fun j => ⇑(e j).toEquiv) ⇑f.toEquiv)
    {γ : Equiv.Perm C.carrier} (hγ : γ ∈ automorphisms C)
    (hlim : TendsToIso atTop h (p := fun j => a (b j)) (p' := fun j => a (b' j))
      (fun j => ⇑(e j).toEquiv) ⇑γ) (x : C.carrier) :
    h (a (ballCentre d : Fin d → ℂ)) (γ x) =
      f.toEquiv (h (a (ballCentre d : Fin d → ℂ)) x) := by
  let hb : ∀ b : BallBase d, C.carrier → ((F.ballFamilyData hN hw).curve b).carrier :=
    fun b => h (a b)
  obtain ⟨c, hc⟩ : ∃ c : RiemannSurface.Biholomorph C.carrier C.carrier,
      c = biholTrans (biholTrans e₀ f) (biholSymm e₀) := ⟨_, rfl⟩
  have hcaut : c.toEquiv ∈ automorphisms C :=
    mem_automorphisms.2 ⟨c, hc ▸ ((he₀.trans hfiso).trans he₀.symm), rfl⟩
  have hcx : ∀ x, hb (ballCentre d) (c.toEquiv x) = f.toEquiv (hb (ballCentre d) x) := fun x => by
    change h (a (ballCentre d : Fin d → ℂ)) _ = f.toEquiv (h (a (ballCentre d : Fin d → ℂ)) x)
    rw [he₀h, he₀h, hc]
    exact e₀.toEquiv.apply_symm_apply _
  suffices hγc : γ = c.toEquiv by rw [hγc]; exact hcx x
  by_contra hne
  obtain ⟨y, hy, hγy, hyne⟩ := H.separate γ hγ _ hcaut hne
  have h₁ := F.apply_corePoint_of_tendsTo hN hw (h := hb) (fun b z hz => hh _ z hz) hb₀ hb₀' hf
    hy hγy (hlim y (disjoint_left.1 H.test_subset hy))
  rw [← hcx y] at h₁
  refine hyne (e₀.toEquiv.injective ?_)
  rw [← he₀h, ← he₀h]
  exact h₁.symm

/-- **Extension of automorphisms**: into a slice with a retraction `σ` every automorphism of the
centre is a limit of isomorphisms between nearby fibres. -/
theorem exists_tendsToMap_of_automorphism (hN : ∃ f P r, F.Normalises f P r) {d : ℕ}
    {h : ∀ a, C.carrier → (F.curveFamily hN a).carrier}
    {Λ : (Fin F.paramDim → ℂ) × (Fin k → ℂ) → Fin F.paramDim → ℂ}
    {l : κ → (Fin F.paramDim → ℂ) →L[ℂ] ℂ} {U : Set (Fin F.paramDim → ℂ)}
    (H : IsSliceData d C (F.curveFamily hN) h (F.testSet (3 / 2)) Λ l U)
    (hh : ∀ a, ∀ x ∈ F.testSet (3 / 2),
      h a x = F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x)
    {a : (Fin d → ℂ) → Fin F.paramDim → ℂ}
    (hw : F.IsSmoothingFamily fun b => F.familyParam (a b))
    (e₀ : RiemannSurface.Biholomorph C.carrier
      (F.curveFamily hN (a (ballCentre d : Fin d → ℂ))).carrier)
    (he₀ : IsNodalIso C (F.curveFamily hN (a (ballCentre d : Fin d → ℂ))) e₀)
    (he₀h : ∀ x, h (a (ballCentre d : Fin d → ℂ)) x = e₀.toEquiv x)
    (hcentre : Tendsto (fun b : BallBase d => a b) (𝓝 (ballCentre d)) (𝓝 0))
    {σ : (Fin F.paramDim → ℂ) → Fin d → ℂ} (hσ0 : Tendsto σ (𝓝 0) (𝓝 0))
    (hσ : ∀ T : Finset (C.carrier × Set C.carrier),
      (∀ t ∈ T, t.1 ∈ F.testSet (3 / 2) ∧ t.2 ∈ 𝓝 t.1) → ∀ᶠ w in 𝓝 (0 : Fin F.paramDim → ℂ),
        (∃ e, IsNodalIso (F.curveFamily hN w) (F.curveFamily hN (a (σ w))) e ∧
          ∀ t ∈ T, Carries h e t.1 t.2) ∧ σ w ∈ ball (0 : Fin d → ℂ) 1)
    (γ : RiemannSurface.Biholomorph ((F.ballFamilyData hN hw).curve (ballCentre d)).carrier
      ((F.ballFamilyData hN hw).curve (ballCentre d)).carrier)
    (hγ : IsNodalIso ((F.ballFamilyData hN hw).curve (ballCentre d))
      ((F.ballFamilyData hN hw).curve (ballCentre d)) γ)
    (b : ℕ → BallBase d) (hb₀ : Tendsto b atTop (𝓝 (ballCentre d))) :
    ∃ (φ : ℕ → ℕ) (b' : ℕ → BallBase d) (e : ∀ k, RiemannSurface.Biholomorph
        ((F.ballFamilyData hN hw).curve (b (φ k))).carrier
        ((F.ballFamilyData hN hw).curve (b' k)).carrier),
      StrictMono φ ∧ Tendsto b' atTop (𝓝 (ballCentre d)) ∧
      (∀ k, IsNodalIso ((F.ballFamilyData hN hw).curve (b (φ k)))
        ((F.ballFamilyData hN hw).curve (b' k)) (e k)) ∧
      TendsToMap (F.ballFamilyData hN hw) (F.ballFamilyData hN hw) atTop (b₀ := ballCentre d)
        (b₀' := ballCentre d) (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv := by
  obtain ⟨γC, hγC⟩ : ∃ c : RiemannSurface.Biholomorph C.carrier C.carrier,
      c = biholTrans (biholTrans e₀ γ) (biholSymm e₀) := ⟨_, rfl⟩
  have hγaut : γC.toEquiv ∈ automorphisms C :=
    mem_automorphisms.2 ⟨γC, hγC ▸ ((he₀.trans hγ).trans he₀.symm), rfl⟩
  obtain ⟨T₁, hT₁, hT₁'⟩ := H.exists_tests hγaut
  obtain ⟨T₂, hT₂, hT₂'⟩ := H.exists_tests (one_mem (automorphisms C))
  have hsa : Tendsto (fun j => a (b j)) atTop (𝓝 0) := hcentre.comp hb₀
  have hgood := hσ T₂ fun t ht => hT₂ t ht
  have hpick : ∀ i : ℕ, ∀ᶠ j in atTop, ∃ w ∈ ball (0 : Fin F.paramDim → ℂ) (1 / ((i : ℝ) + 1)) ∩
      {w | (∃ e, IsNodalIso (F.curveFamily hN w)
          (F.curveFamily hN (a (σ w))) e ∧
        ∀ t ∈ T₂, Carries h e t.1 t.2) ∧ σ w ∈ ball (0 : Fin d → ℂ) 1},
      ∃ e, IsNodalIso (F.curveFamily hN (a (b j))) (F.curveFamily hN w) e ∧
        ∀ t ∈ T₁, Carries h e t.1 t.2 := fun i =>
    hsa.eventually (H.exists_iso _ hγaut T₁ hT₁ _
      (inter_mem (ball_mem_nhds _ (by positivity)) hgood))
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually' fun i =>
    eventually_atTop.1 (hpick i)
  choose w hwmem e₁ he₁ ht₁ using hφ'
  choose e₂ he₂ ht₂ using fun i => (hwmem i).2.1
  have hwb := fun i => (hwmem i).2.2
  have hw0 : Tendsto w atTop (𝓝 0) := squeeze_zero_norm
    (fun i => (mem_ball_zero_iff.1 (hwmem i).1).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let b' : ℕ → BallBase d := fun i => ⟨_, hwb i⟩
  have hb' : Tendsto b' atTop (𝓝 (ballCentre d)) := tendsto_subtype_rng.2 (hσ0.comp hw0)
  obtain ⟨ψ₁, hψ₁, hl₁⟩ :=
    hT₁' _ _ e₁ (hsa.comp hφ.tendsto_atTop) hw0 he₁ ht₁
  obtain ⟨ψ₂, hψ₂, hl₂⟩ := hT₂' (fun i => w (ψ₁ i)) (fun i => a (b' (ψ₁ i)))
    (fun i => e₂ (ψ₁ i)) (hw0.comp hψ₁.tendsto_atTop)
    (hcentre.comp (hb'.comp hψ₁.tendsto_atTop)) (fun i => he₂ _) fun i => ht₂ _
  have hcomp : TendsToIso atTop h (p := fun i => a (b (φ (ψ₁ (ψ₂ i)))))
      (p' := fun i => a (b' (ψ₁ (ψ₂ i))))
      (fun i => ⇑(biholTrans (e₁ (ψ₁ (ψ₂ i))) (e₂ (ψ₁ (ψ₂ i)))).toEquiv) ⇑γC.toEquiv := by
    have hc := TendsToIso.comp hγaut (hl₁.comp_tendsto hψ₂.tendsto_atTop) hl₂
    rw [one_mul] at hc
    exact hc
  obtain ⟨ψ₃, hψ₃, γ₀, hγ₀, hmap⟩ :=
    (F.ballFamilyData hN hw).exists_subseq_tendsToMap (F.ballFamilyData hN hw)
    (b₀ := ballCentre d) (b₀' := ballCentre d)
    (b := fun i => b (φ (ψ₁ (ψ₂ i)))) (b' := fun i => b' (ψ₁ (ψ₂ i)))
    (hb₀.comp (hφ.tendsto_atTop.comp (hψ₁.tendsto_atTop.comp hψ₂.tendsto_atTop)))
    (hb'.comp (hψ₁.tendsto_atTop.comp hψ₂.tendsto_atTop))
    (fun i => biholTrans (e₁ _) (e₂ _)) fun i => (he₁ _).trans (he₂ _)
  have heq : γ₀.toEquiv = γ.toEquiv := Equiv.ext fun z => by
    obtain ⟨x, rfl⟩ := e₀.toEquiv.surjective z
    have h₀ := eq_of_tendsToMap hN H hh hw e₀ he₀ he₀h
      (hb₀.comp (hφ.tendsto_atTop.comp (hψ₁.tendsto_atTop.comp
        (hψ₂.tendsto_atTop.comp hψ₃.tendsto_atTop))))
      (hb'.comp (hψ₁.tendsto_atTop.comp (hψ₂.tendsto_atTop.comp hψ₃.tendsto_atTop)))
      hγ₀ hmap hγaut (hcomp.comp_tendsto hψ₃.tendsto_atTop) x
    simp only [he₀h] at h₀
    rw [← h₀, hγC]
    exact e₀.toEquiv.apply_symm_apply _
  refine ⟨fun i => φ (ψ₁ (ψ₂ (ψ₃ i))), fun i => b' (ψ₁ (ψ₂ (ψ₃ i))),
    fun i => biholTrans (e₁ (ψ₁ (ψ₂ (ψ₃ i)))) (e₂ (ψ₁ (ψ₂ (ψ₃ i)))),
    hφ.comp (hψ₁.comp (hψ₂.comp hψ₃)),
    hb'.comp (hψ₁.tendsto_atTop.comp (hψ₂.tendsto_atTop.comp hψ₃.tendsto_atTop)),
    fun i => (he₁ _).trans (he₂ _), ?_⟩
  rw [← heq]
  exact hmap

/-- **A rigid slice from chart data.**  For a smooth curve the model curves over a small ball of a
retracting slice are a rigid slice. -/
theorem exists_isRigidSlice_of_sliceData (hN : ∃ f P r, F.Normalises f P r) (hC : C.nodes = 0)
    {d : ℕ}
    {h : ∀ a, C.carrier → (F.curveFamily hN a).carrier}
    {Λ : (Fin F.paramDim → ℂ) × (Fin k → ℂ) → Fin F.paramDim → ℂ}
    {l : κ → (Fin F.paramDim → ℂ) →L[ℂ] ℂ} {U : Set (Fin F.paramDim → ℂ)}
    (H : IsSliceData d C (F.curveFamily hN) h (F.testSet (3 / 2)) Λ l U)
    (hh : ∀ a, ∀ x ∈ F.testSet (3 / 2),
      h a x = F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x)
    (hlift : ∀ (d' : ℕ) (B' : BallFamilyData g n d'),
      Isomorphic (F.curveFamily hN 0) (B'.curve (ballCentre d')) →
        ∃ ρ > (0 : ℝ), ∃ ψ : (Fin d' → ℂ) → Fin F.paramDim → ℂ,
          DifferentiableOn ℂ ψ (ball 0 ρ) ∧ ψ 0 = 0 ∧
          ∀ v : BallBase d', (v : Fin d' → ℂ) ∈ ball 0 ρ →
            StableNodalCurve.Moduli.mk (F.curveFamily hN (ψ v)) =
              StableNodalCurve.Moduli.mk (B'.curve v)) :
    ∃ B : BallFamilyData g n d, IsRigidSlice B C := by
  classical
  obtain ⟨ι, π, Ω, hιinj, hΩ, h0Ω, hπd, hπ0, hπι, hretr, hslice⟩ := H.exists_retractingSlice
  have hι : Tendsto ι (𝓝 0) (𝓝 0) := ι.continuous.tendsto' 0 0 (map_zero ι)
  have hπt : Tendsto π (𝓝 0) (𝓝 0) := by
    have := hπd.continuousOn.continuousAt (hΩ.mem_nhds h0Ω)
    rwa [ContinuousAt, hπ0] at this
  -- a small ball of the slice
  obtain ⟨ε, hε, hsmall⟩ := nhds_basis_ball.eventually_iff.1
    (hι.eventually ((F.paramEquiv.continuous.norm.tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))))
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  let a : (Fin d → ℂ) → Fin F.paramDim → ℂ := fun b => ι ((ε : ℂ) • b)
  have ha : ∀ b ∈ ball (0 : Fin d → ℂ) 1, ‖F.paramEquiv (a b)‖ < 1 / 8 := fun b hb => by
    refine hsmall (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hb)
  have hat : Tendsto a (𝓝 0) (𝓝 0) :=
    hι.comp ((continuous_const_smul (ε : ℂ)).tendsto' 0 0 (smul_zero _))
  have hw : F.IsSmoothingFamily fun b => F.familyParam (a b) := by
    refine ⟨fun b hb => ?_, fun b _ => F.norm_familyParam_lt _,
      fun b _ j => absurd j.isLt (by omega)⟩
    refine AnalyticAt.congr ?_ (eventually_of_mem (isOpen_ball.mem_nhds hb) fun b' hb' =>
      (F.familyParam_eq (ha b' hb')).symm)
    exact ((F.paramEquiv : (Fin F.paramDim → ℂ) →L[ℂ] Param F.crit C.nodes n).analyticAt _).comp
      ((ι.comp ((ε : ℂ) • ContinuousLinearMap.id ℂ (Fin d → ℂ))).analyticAt b)
  set B := F.ballFamilyData hN hw
  have hcentre : Tendsto (fun b : BallBase d => a b) (𝓝 (ballCentre d)) (𝓝 0) :=
    hat.comp (continuous_subtype_val.tendsto _)
  -- the centre of the slice
  obtain ⟨e₀, he₀, he₀h⟩ : ∃ e : RiemannSurface.Biholomorph C.carrier
      (F.curveFamily hN (a (ballCentre d : Fin d → ℂ))).carrier,
      IsNodalIso C (F.curveFamily hN (a (ballCentre d : Fin d → ℂ))) e ∧
        ∀ x, h (a (ballCentre d : Fin d → ℂ)) x = e.toEquiv x := by
    rw [show a (ballCentre d : Fin d → ℂ) = 0 by simp [a]]
    exact H.base
  refine ⟨B, ⟨⟨biholSymm e₀, he₀.symm⟩, fun V hV => ?_, fun b b' e hb₀ hb₀' he hid => ?_,
    fun γ hγ b hb₀ => ?_, fun d' B' hB' => ?_⟩⟩
  · -- neighbourhoods
    rw [nhds_subtype, mem_comap] at hV
    obtain ⟨V₀, hV₀, hV₀V⟩ := hV
    have hS : ∀ᶠ w in 𝓝 (0 : Fin F.paramDim → ℂ),
        (∃ e, IsNodalIso (F.curveFamily hN w) (F.curveFamily hN (ι (π w))) e) ∧
          (ε : ℂ)⁻¹ • π w ∈ V₀ ∩ ball 0 1 := by
      refine ((hretr ∅ (by simp)).mono fun w ⟨e, he, _⟩ => ⟨e, he⟩).and ?_
      exact (((continuous_const_smul _).tendsto' 0 0 (smul_zero _)).comp hπt).eventually
        (inter_mem hV₀ (ball_mem_nhds _ one_pos))
    have himg := H.nhds _ hS
    obtain ⟨e, he, -⟩ := H.base
    rw [← mk_eq_mk_iff.2 ⟨e, he⟩] at himg
    refine mem_of_superset himg ?_
    rintro _ ⟨w, ⟨⟨e', he'⟩, hwV, hwb⟩, rfl⟩
    refine ⟨⟨_, hwb⟩, hV₀V hwV, ?_⟩
    change StableNodalCurve.Moduli.mk (F.curveFamily hN (ι ((ε : ℂ) • (ε : ℂ)⁻¹ • π w))) = _
    rw [smul_inv_smul₀ hεc]
    exact (mk_eq_mk_iff.2 ⟨e', he'⟩).symm
  · -- rigidity
    by_contra hbad
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hbad)
    have hba : Tendsto (fun j => a (b (φ j))) atTop (𝓝 0) :=
      hcentre.comp (hb₀.comp hφ.tendsto_atTop)
    have hb'a : Tendsto (fun j => a (b' (φ j))) atTop (𝓝 0) :=
      hcentre.comp (hb₀'.comp hφ.tendsto_atTop)
    obtain ⟨ψ, hψ, γ, hγ, hl⟩ := H.limit _ _ (fun j => e (φ j)) hba hb'a fun j => he _
    have hmap : TendsToMap B B atTop (b₀ := ballCentre d) (b₀' := ballCentre d)
        (fun j => ⇑(e (φ (ψ j))).toEquiv) ⇑(biholRefl (B.curve (ballCentre d)).carrier).toEquiv :=
      fun x V hV => (hid x V hV).imp fun _ ⟨hN', hev⟩ =>
        ⟨hN', (hφ.tendsto_atTop.comp hψ.tendsto_atTop).eventually hev⟩
    have hγ1 : ∀ x, γ x = x := fun x => e₀.toEquiv.injective (by
      rw [← he₀h, ← he₀h]
      exact eq_of_tendsToMap hN H hh hw e₀ he₀ he₀h
        (hb₀.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
        (hb₀'.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)) (e := fun j => e (φ (ψ j)))
        (isNodalIso_refl _) hmap hγ hl x)
    have hsc : Tendsto (fun b : BallBase d => (ε : ℂ) • (b : Fin d → ℂ)) (𝓝 (ballCentre d))
        (𝓝 0) := ((continuous_const_smul _).comp continuous_subtype_val).tendsto' _ _ (smul_zero _)
    have hev := hslice (fun j => (ε : ℂ) • (b (φ (ψ j)) : Fin d → ℂ))
      (fun j => (ε : ℂ) • (b' (φ (ψ j)) : Fin d → ℂ)) (fun j => e (φ (ψ j)))
      (hsc.comp (hb₀.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)))
      (hsc.comp (hb₀'.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))) (fun j => he _)
      fun x hx V hV => hl x hx V (by rwa [hγ1 x])
    obtain ⟨j, hj, hj'⟩ := hev.exists
    exact hbad (ψ j) ⟨Subtype.ext (smul_right_injective (Fin d → ℂ) hεc hj), hj'⟩
  · -- extension
    have hσ0 : Tendsto (fun w => (ε : ℂ)⁻¹ • π w) (𝓝 0) (𝓝 0) :=
      ((continuous_const_smul _).tendsto' 0 0 (smul_zero _)).comp hπt
    refine exists_tendsToMap_of_automorphism hN H hh hw e₀ he₀ he₀h hcentre hσ0 (fun T hT => ?_)
      γ hγ b hb₀
    refine Eventually.and ?_ (hσ0.eventually (ball_mem_nhds _ one_pos))
    refine (hretr T hT).mono fun w hw' => ?_
    change ∃ e, IsNodalIso (F.curveFamily hN w)
      (F.curveFamily hN (ι ((ε : ℂ) • (ε : ℂ)⁻¹ • π w))) e ∧ ∀ t ∈ T, Carries h e t.1 t.2
    rw [smul_inv_smul₀ hεc]
    exact hw'
  · -- lifts
    obtain ⟨e, he, -⟩ := H.base
    obtain ⟨ρ, hρ, ψ, hψd, hψ0, hψ⟩ := hlift d' B'
      (isomorphic_equivalence.trans ⟨_, he.symm⟩ (isomorphic_equivalence.symm hB'))
    have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := by
      have := (hψd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ)))
      rwa [ContinuousAt, hψ0] at this
    obtain ⟨ρ₁, hρ₁, hgood⟩ := nhds_basis_ball.eventually_iff.1
      ((hψt.eventually ((hretr ∅ (by simp)).and (hΩ.eventually_mem h0Ω))).and
        (isOpen_ball.eventually_mem (mem_ball_self hρ)))
    refine ⟨min ρ₁ 1, ⟨lt_min hρ₁ one_pos, min_le_right _ _⟩, fun v => (ε : ℂ)⁻¹ • π (ψ v),
      ?_, by simp [hψ0, hπ0], fun v hv hvρ => ?_⟩
    · exact (differentiable_id.fun_const_smul _).comp_differentiableOn (hπd.comp
        (hψd.mono fun v hv => (hgood (ball_subset_ball (min_le_left _ _) hv)).2)
        fun v hv => (hgood (ball_subset_ball (min_le_left _ _) hv)).1.2)
    obtain ⟨⟨⟨e', he', -⟩, -⟩, hvb⟩ := hgood (ball_subset_ball (min_le_left _ _) hvρ)
    rw [← hψ v hvb]
    change StableNodalCurve.Moduli.mk (F.curveFamily hN (ι ((ε : ℂ) • (ε : ℂ)⁻¹ • π (ψ v)))) = _
    rw [smul_inv_smul₀ hεc]
    exact (mk_eq_mk_iff.2 ⟨e', he'⟩).symm

/-- **Every smooth stable curve has a rigid slice.** -/
theorem hasRigidSlices (hg : 2 < 2 * g + n) :
    HasRigidSlices g n (3 * g + n - 3) := by
  classical
  intro C hC
  have := Moduli.t2Space g n
  obtain ⟨F, f, P, r, hF, hf0, hmany⟩ := exists_coverDiscs C
    (2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
  have := (hF.exists_isSliceData hf0 hg hmany).1
  obtain ⟨F', r', hF', hsep⟩ := hF.exists_separate
  obtain ⟨-, hdata⟩ := hF'.exists_isSliceData hf0 hg hmany
  obtain ⟨k, h, Λ, U, H, hh⟩ := hdata hsep
  refine exists_isRigidSlice_of_sliceData ⟨f, P, r', hF'⟩ hC H hh.1 fun d' B' hiso => ?_
  obtain ⟨M, y, O, hM, hdom, -⟩ := hF'.exists_isCoverFamily hf0 hmany
  have h0 : F'.familyParam 0 = 0 := by
    rw [F'.familyParam_eq (by simp)]
    exact map_zero _
  obtain ⟨ρ, hρ, ψ, hψd, hψ0, hψ⟩ := hF'.exists_lift_curveFamily hf0 B'.isBallFamily
    (a := 0) (by simp) (hF'.hasExpectedDimension_of_mem hmany hdom hM _ (by
      rw [h0]; exact hdom.zero_mem)) hiso
  exact ⟨ρ, hρ, ψ, hψd, hψ0, fun v hv => hψ v v.2 hv⟩

end StableMappingClass.Recon
