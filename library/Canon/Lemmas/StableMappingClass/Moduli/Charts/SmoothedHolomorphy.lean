/-
Normalised families are holomorphic where all nodes are smoothed.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.NormalisedFamily
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.FamilyData
import Canon.Lemmas.StableMappingClass.Moduli.Family.FamilyFunctions

/-!
# Holomorphy where the model curves are smooth

Over a ball of parameters at which every node is smoothed the model curves form a family of
smooth curves.  Functions with simple poles at the moved points extend holomorphically to the
nearby curves, and a combination of extended basis functions with holomorphic coefficients has
the prescribed values, so it is the member of the normalised family.

## Main results

* `CoverDiscs.IsNormalisedFamily.differentiableAt_of_smoothed`
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℂ V]

variable {F} {τ : Type} [Fintype τ] {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}
  {pole : P → V → C.carrier} {y : τ → F.core} {c : V → τ → ℂ}
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)}

variable (F) in
open scoped Classical in
/-- A point as a point of the core, with some point of the core outside it. -/
def toCore (x : C.carrier) : F.core :=
  if h : x ∈ F.core then ⟨x, h⟩ else F.nonempty_core.some

/-- On the core it is the identity. -/
theorem toCore_of_mem {x : C.carrier} (hx : x ∈ F.core) : F.toCore x = ⟨x, hx⟩ :=
  dif_pos hx

/-- The map to the core is holomorphic on the core. -/
theorem mdifferentiableAt_toCore {x : C.carrier} (hx : x ∈ F.core) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F.toCore x := by
  have hl := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓘(ℂ)) (n := ω) F.core ⟨x, hx⟩
  refine (hl.localInverse_contMDiffAt.mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [hl.localInverse_eventuallyEq_right, F.core.2.mem_nhds hx] with z hz hzc
  rw [toCore_of_mem hzc]
  exact Subtype.ext hz.symm

/-- Near a parameter at which they are the standard basis, moving vectors express moving vectors
with coefficients that depend differentiably on the parameter. -/
theorem exists_coefficients {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [DecidableEq τ]
    {col : B → τ → τ → ℂ} {v : B → τ → ℂ} {b₀ : B}
    (hcol : ∀ j, DifferentiableAt ℂ (fun b => col b j) b₀)
    (hone : ∀ j, col b₀ j = Pi.single j (1 : ℂ)) (hv : DifferentiableAt ℂ v b₀) :
    ∃ a : B → τ → ℂ, DifferentiableAt ℂ a b₀ ∧
      ∀ᶠ b in 𝓝 b₀, ∑ j, a b j • col b j = v b := by
  let M : B → (τ → ℂ) →L[ℂ] τ → ℂ := fun b =>
    ∑ j, ContinuousLinearMap.smulRightL ℂ (τ → ℂ) (τ → ℂ) (ContinuousLinearMap.proj j) (col b j)
  have hMd : DifferentiableAt ℂ M b₀ := DifferentiableAt.fun_sum fun j _ =>
    (ContinuousLinearMap.differentiableAt _).comp b₀ (hcol j)
  have hM₀ : M b₀ = 1 := ContinuousLinearMap.ext fun u => by
    simp only [M, hone]
    exact funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  have hinv : DifferentiableAt ℂ (Ring.inverse : ((τ → ℂ) →L[ℂ] τ → ℂ) → _) (M b₀) :=
    differentiableAt_inverse (hM₀ ▸ isUnit_one)
  have hu : ∀ᶠ b in 𝓝 b₀, IsUnit (M b) :=
    hMd.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (hM₀ ▸ isUnit_one :))
  refine ⟨fun b => Ring.inverse (M b) (v b), (hinv.comp b₀ hMd).clm_apply hv,
    hu.mono fun b hb => ?_⟩
  have h : (M b * Ring.inverse (M b)) (v b) = v b := by
    rw [Ring.mul_inverse_cancel _ hb]
    rfl
  simpa [M] using h

/-- **Normalised families are holomorphic where all nodes are smoothed.** -/
theorem IsNormalisedFamily.differentiableAt_of_smoothed [FiniteDimensional ℂ V]
    (N : F.IsNormalisedFamily f P r pole y c G O)
    {q₀ : Param F.crit C.nodes n × V} (hq₀ : q₀ ∈ O) (ht : ∀ k, (q₀.1.2.1 k).2 ≠ 0)
    {x : C.carrier} (hx : x ∈ F.core) (hne : ∀ p, pole p q₀.2 ≠ x) :
    DifferentiableAt ℂ (fun a : (Param F.crit C.nodes n × V) × ℂ =>
      F.coreValue G a.1 ((chartAt ℂ x).symm a.2)) (q₀, chartAt ℂ x x) := by
  classical
  set d := Module.finrank ℂ (Param F.crit C.nodes n × V)
  obtain ⟨e⟩ : Nonempty ((Fin d → ℂ) ≃L[ℂ] Param F.crit C.nodes n × V) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ)⟩
  -- a ball of smoothed parameters around the given one
  have hW : ∀ᶠ b in 𝓝 (0 : Fin d → ℂ),
      q₀ + e b ∈ O ∧ ∀ k, ((q₀ + e b).1.2.1 k).2 ≠ 0 := by
    have h : Tendsto (fun b : Fin d → ℂ => q₀ + e b) (𝓝 0) (𝓝 q₀) :=
      (show Continuous fun b : Fin d → ℂ => q₀ + e b by fun_prop).tendsto' _ _ (by simp)
    refine h.eventually ((N.isOpen.eventually_mem hq₀).and
      (show ∀ᶠ q in 𝓝 q₀, ∀ k, (q.1.2.1 k).2 ≠ 0 from eventually_all.2 fun k => ?_))
    exact (show Continuous fun q : Param F.crit C.nodes n × V => (q.1.2.1 k).2 by
      fun_prop).continuousAt.eventually_ne (ht k)
  obtain ⟨ε, hε, hεW⟩ := Metric.eventually_nhds_iff.1 hW
  let qq : (Fin d → ℂ) → Param F.crit C.nodes n × V := fun b => q₀ + e ((ε : ℂ) • b)
  let inv : Param F.crit C.nodes n × V → Fin d → ℂ := fun q => (ε : ℂ)⁻¹ • e.symm (q - q₀)
  have hinv : ∀ q, qq (inv q) = q := fun q => by
    simp only [qq, inv]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne'), one_smul,
      e.apply_symm_apply, add_sub_cancel]
  have hqq : ∀ b ∈ ball (0 : Fin d → ℂ) 1, qq b ∈ O ∧ ∀ k, ((qq b).1.2.1 k).2 ≠ 0 := fun b hb =>
    hεW (by
      rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hb))
  have hqd : Differentiable ℂ qq := by fun_prop
  have hw : ∀ b : ball (0 : Fin d → ℂ) 1, ‖(qq b).1‖ < 1 / 8 := fun b =>
    N.norm_lt _ (hqq b b.2).1
  obtain ⟨E, _, _, _, _, π, i, φ, hπ, hsurj, hK, hfib, hφ⟩ :=
    F.exists_familyData hqd.fst.differentiableOn (fun b hb => (hqq b hb).2) hw
  let X : ball (0 : Fin d → ℂ) 1 → Type := fun b => F.Carrier (qq b).1 (hw b)
  have hRS : ∀ b, RiemannSurface (X b) := fun b => F.riemannSurface_carrier _ (hw b)
  have hCS : ∀ b, CompactSpace (X b) := fun b => F.compactSpace_carrier _ (hw b)
  have hNE : ∀ b, Nonempty (X b) := fun b =>
    ⟨F.ofPiece _ (hw b) (F.somePiece _ (hw b))⟩
  have hempty : ∀ b : ball (0 : Fin d → ℂ) 1,
      IsEmpty (Fin (Fintype.card (F.keptNode (qq b).1))) := fun b =>
    ⟨fun l => (hqq b b.2).2 _ (F.keptEquiv _ l).2⟩
  have hcore : ∀ b : ball (0 : Fin d → ℂ) 1, ∀ p, pole p (qq b).2 ∈ F.core := fun b p =>
    N.pole_mem_core (hqq b b.2).1 p
  let pts : ∀ b : ball (0 : Fin d → ℂ) 1, P → X b := fun b p =>
    F.ofCore _ (hw b) ⟨pole p (qq b).2, hcore b p⟩
  let s : P → (Fin d → ℂ) → E := fun p b => φ b (F.toCore (pole p (qq b).2))
  have hφat : ∀ b ∈ ball (0 : Fin d → ℂ) 1, ∀ z, MDifferentiableAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ))
      𝓘(ℂ, Fin (d + 1) → ℂ) (fun a : (Fin d → ℂ) × F.core => φ a.1 a.2) (b, z) := fun b hb z =>
    (hφ _ (mk_mem_prod hb (mem_univ _))).mdifferentiableAt
      (prod_mem_nhds (isOpen_ball.mem_nhds hb) univ_mem)
  have hπφ : ∀ b : ball (0 : Fin d → ℂ) 1, ∀ z, π (φ b z) = b := fun b z =>
    (hfib b).2.2.2.1.subset ⟨_, (hfib b).2.2.2.2 z⟩
  have hs : ∀ p, MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (s p) (ball 0 (1 / 2)) ∧
      ∀ b ∈ ball (0 : Fin d → ℂ) (1 / 2), π (s p b) = b := by
    refine fun p => ⟨fun b hb => ?_, fun b hb => hπφ ⟨b, ball_subset_ball (by norm_num) hb⟩ _⟩
    have hb' : b ∈ ball (0 : Fin d → ℂ) 1 := ball_subset_ball (by norm_num) hb
    have hq : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, V) (fun b => (qq b).2) b :=
      mdifferentiableAt_iff_differentiableAt.2 (hqd.snd b)
    exact ((hφat b hb' _).comp b (mdifferentiableAt_id.prodMk
      ((mdifferentiableAt_toCore (hcore ⟨b, hb'⟩ p)).comp b
        ((N.mdifferentiableAt_pole _ (hqq b hb').1 p).comp b hq)))).mdifferentiableWithinAt
  have hspts : ∀ (b : ball (0 : Fin d → ℂ) 1) p, i b (pts b p) = s p b := fun b p => by
    simp only [s, toCore_of_mem (hcore b p)]
    exact (hfib b).2.2.2.2 _
  let b₁ : ball (0 : Fin d → ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
  have hq₁ : qq b₁ = q₀ := by simp [qq, b₁]
  -- functions on the central curve with values one at one test point and zero at the others
  have hbasis : ∀ j : τ, ∃ Φ : polarFunctions (F.node (qq b₁).1 (hw b₁)) (pts b₁),
      ∀ i', (Φ : X b₁ → ℂ) (F.ofCore _ (hw b₁) (y i')) = (Pi.single j (1 : ℂ) : τ → ℂ) i' :=
    fun j => by
      obtain ⟨Φ, hΦ⟩ :=
        (N.bijective _ (hqq b₁ b₁.2).1 (hw b₁) (hcore b₁)).2 (Pi.single j (1 : ℂ))
      exact ⟨Φ, fun i' => congrFun hΦ i'⟩
  choose Φ₁ hΦ₁ using hbasis
  have hext : ∀ j, ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ ∃ H : E → ℂ,
      (∀ b : ball (0 : Fin d → ℂ) 1, (b : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) δ →
        H ∘ i b ∈ polarFunctions (F.node (qq b).1 (hw b)) (pts b)) ∧
      H ∘ i b₁ = (Φ₁ j : X b₁ → ℂ) ∧
      MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) H
        {z | π z ∈ ball 0 δ ∧ ∀ p, z ≠ s p (π z)} := fun j => by
    obtain ⟨δ, hδ, hδR, H, h₁, h₂, h₃, -⟩ := exists_family_function
      (V := Fin (d + 1) → ℂ) (P := Fin d → ℂ) (σ := P) (b₀ := (0 : Fin d → ℂ)) (R := 1 / 2)
      (X := X) (pt := Subtype.val) (node := fun b => F.node (qq b).1 (hw b)) (q := pts)
      (i := i) (s := s) (π := π) (by norm_num) hπ (by simp) (fun z _ => hsurj z)
      (hK _ (isCompact_closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num))) hs
      (fun p p' h => N.pole_injective _ (hqq b₁ b₁.2).1
        (congrArg Subtype.val ((F.model _ (hw b₁)).inl_injective ((hfib b₁).2.1
          ((hspts b₁ p).trans (h.trans (hspts b₁ p').symm))))))
      (fun b => ⟨(hfib b).1, (hfib b).2.1, (hfib b).2.2.1, (hfib b).2.2.2.1, hspts b⟩)
      (fun p hp => ⟨⟨p, ball_subset_ball (by norm_num) hp⟩, rfl⟩) (b₁ := b₁) rfl
      (fun b _ => ((N.finrank_polarFunctions (hqq b₁ b₁.2).1 (hw b₁)).trans
        (N.finrank_polarFunctions (hqq b b.2).1 (hw b)).symm).le) (Φ₁ j)
    exact ⟨δ, hδ, hδR, H, h₁, h₂, h₃⟩
  choose δ hδ hδR H hH hH₁ hHd using hext
  -- the values of the extensions at a moving point of the core
  have hval : ∀ j {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] (β : A → Fin d → ℂ)
      (γ : A → C.carrier) (a₀ : A), DifferentiableAt ℂ β a₀ → β a₀ = 0 →
      MDifferentiableAt 𝓘(ℂ, A) 𝓘(ℂ) γ a₀ → γ a₀ ∈ F.core →
      (∀ p, γ a₀ ≠ pole p q₀.2) →
      DifferentiableAt ℂ (fun a => H j (φ (β a) (F.toCore (γ a)))) a₀ := by
    intro j A _ _ β γ a₀ hβ hβ0 hγ hγc hγne
    have hu : MDifferentiableAt 𝓘(ℂ, A) 𝓘(ℂ, Fin (d + 1) → ℂ)
        (fun a => φ (β a) (F.toCore (γ a))) a₀ :=
      MDifferentiableAt.comp (g := fun p : (Fin d → ℂ) × F.core => φ p.1 p.2)
        (f := fun a => (β a, F.toCore (γ a))) a₀
        (hφat (β a₀) (by rw [hβ0]; exact mem_ball_self one_pos) _)
        ((mdifferentiableAt_iff_differentiableAt.2 hβ).prodMk
          ((mdifferentiableAt_toCore hγc).comp a₀ hγ))
    have hmem : ∀ᶠ a in 𝓝 a₀, φ (β a) (F.toCore (γ a)) ∈
        {z | π z ∈ ball (0 : Fin d → ℂ) (δ j) ∧ ∀ p, z ≠ s p (π z)} := by
      have hb : ∀ᶠ a in 𝓝 a₀, β a ∈ ball (0 : Fin d → ℂ) (δ j) :=
        hβ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by
          rw [hβ0]; exact mem_ball_self (hδ j)))
      have hp : ∀ᶠ a in 𝓝 a₀, ∀ p, γ a ≠ pole p (qq (β a)).2 := eventually_all.2 fun p => by
        have hp₀ : (qq (β a₀)).2 = q₀.2 := by rw [hβ0]; simp [qq]
        have hc : ContinuousAt (fun a => (γ a, pole p (qq (β a)).2)) a₀ :=
          hγ.continuousAt.prodMk ((N.mdifferentiableAt_pole q₀ hq₀ p).continuousAt.comp_of_eq
            (((hqd.snd).continuous.continuousAt).comp hβ.continuousAt) hp₀)
        exact hc.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds (by
          simpa [hp₀] using hγne p))
      filter_upwards [hb, hp, hγ.continuousAt.preimage_mem_nhds (F.core.2.mem_nhds hγc)]
        with a hb hp hc
      have hb' : β a ∈ ball (0 : Fin d → ℂ) 1 :=
        ball_subset_ball ((hδR j).trans (by norm_num)) hb
      have hπa : π (φ (β a) (F.toCore (γ a))) = β a := hπφ ⟨_, hb'⟩ _
      refine ⟨by rw [hπa]; exact hb, fun p h => hp p ?_⟩
      simp only [hπa, s] at h
      rw [← (hfib ⟨_, hb'⟩).2.2.2.2, ← (hfib ⟨_, hb'⟩).2.2.2.2] at h
      have h' := congrArg Subtype.val
        ((F.model _ (hw ⟨_, hb'⟩)).inl_injective ((hfib ⟨_, hb'⟩).2.1 h))
      rwa [toCore_of_mem hc, toCore_of_mem (hcore ⟨_, hb'⟩ p)] at h'
    exact mdifferentiableAt_iff_differentiableAt.1 (((hHd j _ hmem.self_of_nhds).comp a₀
      hu.mdifferentiableWithinAt (mapsTo_preimage (fun a => φ (β a) (F.toCore (γ a))) _)
        ).mdifferentiableAt hmem)
  -- the values at the test points and the coefficients
  have hc₀ : DifferentiableAt ℂ c (qq 0).2 := by
    rw [show (qq 0).2 = q₀.2 by simp [qq]]
    exact differentiableAt_pi.2 (N.differentiableAt_values q₀ hq₀)
  obtain ⟨a, had, ha⟩ := exists_coefficients (b₀ := (0 : Fin d → ℂ))
    (col := fun b j i' => H j (φ b (y i'))) (v := fun b => c (qq b).2)
    (fun j => differentiableAt_pi.2 fun i' => by
      have h := hval j id (fun _ => (y i' : C.carrier)) 0 differentiableAt_id rfl
        mdifferentiableAt_const (y i').2 fun p => (N.pole_ne _ hq₀ p i').symm
      simpa [toCore_of_mem (y i').2] using h)
    (fun j => funext fun i' => by
      rw [← hΦ₁ j i', ← hH₁ j]
      exact congrArg (H j) ((hfib b₁).2.2.2.2 _).symm)
    (hc₀.comp 0 (hqd.snd 0))
  -- the member of the family is the combination with these coefficients
  have hrep : ∀ᶠ b in 𝓝 (0 : Fin d → ℂ), ∀ z ∈ F.core,
      F.coreValue G (qq b) z = ∑ j, a b j * H j (φ b (F.toCore z)) := by
    filter_upwards [ha, eventually_all.2 fun j => isOpen_ball.eventually_mem
      (mem_ball_self (hδ j) : (0 : Fin d → ℂ) ∈ ball 0 (δ j)),
      isOpen_ball.eventually_mem (mem_ball_self one_pos : (0 : Fin d → ℂ) ∈ ball 0 1)]
      with b hu hbδ hb z hz
    set b' : ball (0 : Fin d → ℂ) 1 := ⟨b, hb⟩
    have hG : G (qq b) (hw b') = ∑ j, a b j • (H j ∘ i b') := by
      refine N.eq_of_testPoint (hqq b hb).1 (hw b')
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hH j b' (hbδ j))) fun i' => ?_
      rw [← congrFun hu i']
      simp [Finset.sum_apply, (hfib b').2.2.2.2, b']
    rw [coreValue, dif_pos ⟨hw b', hz⟩, hG, toCore_of_mem hz]
    simp [Finset.sum_apply, (hfib b').2.2.2.2, b']
  -- conclusion
  set z₀ := chartAt ℂ x x
  have hi₀ : inv q₀ = 0 := by simp [inv]
  have hinvd : Differentiable ℂ inv := by fun_prop
  have hsx : (chartAt ℂ x).symm z₀ = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hsym : MDifferentiableAt 𝓘(ℂ, (Param F.crit C.nodes n × V) × ℂ) 𝓘(ℂ)
      (fun a => (chartAt ℂ x).symm a.2) (q₀, z₀) :=
    (((contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := ω) x)).mdifferentiableOn (by simp) z₀
        (mem_chart_target ℂ x)).mdifferentiableAt
        ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))).comp (q₀, z₀)
          (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_snd)
  have hid : DifferentiableAt ℂ (fun p : (Param F.crit C.nodes n × V) × ℂ => inv p.1) (q₀, z₀) :=
    (hinvd.comp differentiable_fst) _
  refine DifferentiableAt.congr_of_eventuallyEq
    (f := fun p : (Param F.crit C.nodes n × V) × ℂ =>
      ∑ j, a (inv p.1) j * H j (φ (inv p.1) (F.toCore ((chartAt ℂ x).symm p.2)))) ?_ ?_
  · refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.mul ?_ ?_
    · exact differentiableAt_pi.1 ((show DifferentiableAt ℂ a (inv (q₀, z₀).1) by
        rwa [show inv (q₀, z₀).1 = 0 from hi₀]).comp (q₀, z₀) hid) j
    · have h1 : (chartAt ℂ x).symm (q₀, z₀).2 ∈ F.core := hsx.symm ▸ hx
      have h2 : ∀ p, (chartAt ℂ x).symm (q₀, z₀).2 ≠ pole p q₀.2 := fun p =>
        hsx.symm ▸ (hne p).symm
      have h3 := hval j (A := (Param F.crit C.nodes n × V) × ℂ) (fun p => inv p.1)
        (fun p => (chartAt ℂ x).symm p.2) (q₀, z₀) hid hi₀
      have h4 := h3 hsym h1 h2
      exact h4
  · have ht : Tendsto (fun p : (Param F.crit C.nodes n × V) × ℂ => inv p.1) (𝓝 (q₀, z₀))
        (𝓝 0) := hi₀ ▸ ((hinvd.continuous.comp continuous_fst).tendsto (q₀, z₀))
    filter_upwards [ht.eventually hrep, hsym.continuousAt.preimage_mem_nhds
      (F.core.2.mem_nhds (by rwa [hsx]))] with p hp hpc
    have h := hp _ hpc
    rwa [hinv] at h

end StableMappingClass.Moduli.CoverDiscs
