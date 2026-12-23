/-
Linear slices of a torus action from a transversal with holomorphic transitions.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Linearisation
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Slices of a torus action

A map of parameters into a space with a torus action, such that parameters and scalars near the
base point embed openly, with a finite stabiliser that moves the parameters holomorphically,
gives a linear slice: the averaged scalars make the section equivariant and the averaged
coordinate makes the finite group linear.

## Main results

* `StableMappingClass.Recon.exists_torusSlice`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {n d : ℕ} {P : Type*} [TopologicalSpace P] [MulAction (Fin n → ℂˣ) P]

/-- The images of open sets of parameters and scalars are open when every point can be scaled into
a set on which this is so. -/
theorem isOpen_image_smul_of_forall [ContinuousConstSMul (Fin n → ℂˣ) P]
    {K : (Fin d → ℂ) → P} {Ω : Set ((Fin d → ℂ) × (Fin n → ℂˣ))} (hΩ : IsOpen Ω)
    (hopen : ∀ O ⊆ Ω, IsOpen O → IsOpen ((fun q => q.2 • K q.1) '' O))
    {O : Set ((Fin d → ℂ) × (Fin n → ℂˣ))} (hO : IsOpen O)
    (hcov : ∀ q ∈ O, ∃ t : Fin n → ℂˣ, (q.1, t * q.2) ∈ Ω) :
    IsOpen ((fun q => q.2 • K q.1) '' O) := by
  have h : (fun q => q.2 • K q.1) '' O = ⋃ t : Fin n → ℂˣ, (t • ·) ''
      ((fun q => q.2 • K q.1) '' (Ω ∩ (fun q => (q.1, t * q.2)) ⁻¹' O)) := by
    ext x
    simp only [mem_image, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨t, ht⟩ := hcov q hq
      refine ⟨t⁻¹, _, ⟨(q.1, t * q.2), ⟨ht, by simpa using hq⟩, rfl⟩, ?_⟩
      simp [smul_smul]
    · rintro ⟨t, _, ⟨q, ⟨-, hq⟩, rfl⟩, rfl⟩
      exact ⟨_, hq, (smul_smul t q.2 (K q.1)).symm⟩
  rw [h]
  exact isOpen_iUnion fun t => (Homeomorph.smul t).isOpenMap _ (hopen _ inter_subset_left
    (hΩ.inter (hO.preimage (continuous_fst.prodMk (continuous_const.mul continuous_snd)))))

omit [TopologicalSpace P] in
/-- **Transitions of the stabiliser**: they fix the base point, start at one and compose. -/
theorem transitions_comp {K : (Fin d → ℂ) → P}
    {Ω : Set ((Fin d → ℂ) × (Fin n → ℂˣ))} (hΩ : IsOpen Ω)
    (hΩ1 : ((0 : Fin d → ℂ), (1 : Fin n → ℂˣ)) ∈ Ω) (hinj : InjOn (fun q => q.2 • K q.1) Ω)
    {U : MulAction.stabilizer (Fin n → ℂˣ) (K 0) → Set (Fin d → ℂ)}
    {φ : MulAction.stabilizer (Fin n → ℂˣ) (K 0) → (Fin d → ℂ) → Fin d → ℂ}
    {t : MulAction.stabilizer (Fin n → ℂˣ) (K 0) → (Fin d → ℂ) → Fin n → ℂˣ}
    (hU : ∀ γ, U γ ∈ 𝓝 0) (hφc : ∀ γ, ContinuousAt (φ γ) 0) (htc : ∀ γ, ContinuousAt (t γ) 0)
    (hval : ∀ γ : MulAction.stabilizer (Fin n → ℂˣ) (K 0), ∀ a ∈ U γ,
      (φ γ a, t γ a) ∈ Ω ∧ (γ : Fin n → ℂˣ) • K a = t γ a • K (φ γ a)) :
    (∀ γ, φ γ 0 = 0 ∧ t γ 0 = 1) ∧ (∀ᶠ a in 𝓝 0, φ 1 a = a ∧ t 1 a = 1) ∧
      ∀ γ δ, ∀ᶠ a in 𝓝 0,
        φ (γ * δ) a = φ γ (φ δ a) ∧ t (γ * δ) a = t δ a * t γ (φ δ a) := by
  have h0 : ∀ γ, φ γ 0 = 0 ∧ t γ 0 = 1 := fun γ => by
    have h := hval γ 0 (mem_of_mem_nhds (hU γ))
    have h2 := hinj h.1 hΩ1 (by simp only [one_smul]; rw [← h.2]; exact γ.2)
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have hφ0 : ∀ γ, Tendsto (φ γ) (𝓝 0) (𝓝 0) := fun γ => by
    simpa only [(h0 γ).1] using (hφc γ).tendsto
  have ht0 : ∀ γ, Tendsto (t γ) (𝓝 0) (𝓝 1) := fun γ => by
    simpa only [(h0 γ).2] using (htc γ).tendsto
  refine ⟨h0, ?_, fun γ δ => ?_⟩
  · filter_upwards [hU 1, (continuousAt_id.prodMk continuousAt_const).eventually_mem
      (hΩ.mem_nhds hΩ1)] with a ha haΩ
    have h := hval 1 a ha
    have h2 := hinj h.1 haΩ (by simp only [id, one_smul]; rw [← h.2]; exact one_smul _ _)
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  · have hlim : Tendsto (fun a => (φ γ (φ δ a), t δ a * t γ (φ δ a))) (𝓝 0) (𝓝 (0, 1)) := by
      have h := ((hφ0 γ).comp (hφ0 δ)).prodMk_nhds ((ht0 δ).mul ((ht0 γ).comp (hφ0 δ)))
      simpa using h
    filter_upwards [hU δ, hU (γ * δ), (hφ0 δ).eventually (hU γ),
      hlim.eventually_mem (hΩ.mem_nhds hΩ1)] with a hδ hγδ hγ haΩ
    obtain ⟨h₁, e₁⟩ := hval δ a hδ
    obtain ⟨h₂, e₂⟩ := hval γ _ hγ
    obtain ⟨h₃, e₃⟩ := hval (γ * δ) a hγδ
    have h := hinj h₃ haΩ (by
      change t (γ * δ) a • K (φ (γ * δ) a) = (t δ a * t γ (φ δ a)) • K (φ γ (φ δ a))
      rw [← e₃, Subgroup.coe_mul, mul_smul, e₁, smul_comm, e₂, smul_smul])
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **The averaged scalars** make the transitions equivariant. -/
theorem exists_averagedScalars {G : Type*} [Group G] [Finite G]
    {φ : G → (Fin d → ℂ) → Fin d → ℂ} {t : G → (Fin d → ℂ) → Fin n → ℂˣ}
    (hφ0 : ∀ γ, Tendsto (φ γ) (𝓝 0) (𝓝 0)) (ht0 : ∀ γ, t γ 0 = 1)
    (ht : ∀ᶠ a in 𝓝 0, ∀ γ, ContinuousAt (t γ) a)
    (hmul : ∀ γ δ, ∀ᶠ a in 𝓝 0, t (γ * δ) a = t δ a * t γ (φ δ a)) :
    ∃ c : (Fin d → ℂ) → Fin n → ℂˣ, c 0 = 1 ∧ (∀ γ, ∀ᶠ a in 𝓝 0, c (φ γ a) = t γ a * c a) ∧
      ∀ᶠ a in 𝓝 0, ContinuousAt c a := by
  classical
  have := Fintype.ofFinite G
  have hcoord : ∀ j : Fin n, Continuous fun u : Fin n → ℂˣ => (u j : ℂ) := fun j =>
    Units.continuous_val.comp (continuous_apply j)
  set σ : (Fin d → ℂ) → Fin n → ℂ := fun a j => ∑ γ : G, (t γ a j : ℂ)
  set c : (Fin d → ℂ) → Fin n → ℂˣ := fun a j =>
    if h : σ a j = 0 then 1 else Units.mk0 ((Fintype.card G : ℂ) / σ a j)
      (div_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h)
  have hσ0 : ∀ j, σ 0 j = Fintype.card G := fun j => by simp [σ, ht0]
  have hσc : ∀ᶠ a in 𝓝 0, ∀ j, ContinuousAt (fun a => σ a j) a := ht.mono fun a ha j =>
    tendsto_finsetSum _ fun γ _ => (hcoord j).continuousAt.tendsto.comp (ha γ).tendsto
  have hne : ∀ᶠ a in 𝓝 0, ∀ j, σ a j ≠ 0 := eventually_all.2 fun j =>
    (hσc.self_of_nhds j).eventually_ne
      (by rw [hσ0]; exact Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine ⟨c, funext fun j => Units.ext (by simp [c, hσ0]), fun γ => ?_, ?_⟩
  · filter_upwards [eventually_all.2 fun δ => hmul δ γ, hne, (hφ0 γ).eventually hne]
      with a ha hna hnb
    refine funext fun j => Units.ext ?_
    have hs : σ a j = t γ a j * σ (φ γ a) j := by
      simp only [σ, Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.mulRight γ) fun ε => (t ε a j : ℂ)]
      exact Finset.sum_congr rfl fun δ _ => by
        simp only [Equiv.coe_mulRight, ha δ, Pi.mul_apply, Units.val_mul]
    simp only [c, dif_neg (hna j), dif_neg (hnb j), Pi.mul_apply, Units.val_mul, Units.val_mk0]
    rw [hs]
    field_simp [(t γ a j).ne_zero, hnb j]
  · filter_upwards [hσc, hne.eventually_nhds] with a hsum hna
    refine continuousAt_pi.2 fun j => Units.isEmbedding_val₀.continuousAt_iff.2
      ((continuousAt_const.div (hsum j) (hna.self_of_nhds j)).congr
        (f := fun a => (Fintype.card G : ℂ) / σ a j) ?_)
    filter_upwards [hna] with b hb
    simp [c, dif_neg (hb j)]

omit [TopologicalSpace P] in
/-- **Small pairs of points in one orbit differ by the group.** -/
theorem eventually_exists_of_smul_eq {K : (Fin d → ℂ) → P}
    {Ω : Set ((Fin d → ℂ) × (Fin n → ℂˣ))} (hΩ : IsOpen Ω)
    (hΩ1 : ((0 : Fin d → ℂ), (1 : Fin n → ℂˣ)) ∈ Ω) (hinj : InjOn (fun q => q.2 • K q.1) Ω)
    (hprop : ∀ (a a' : ℕ → Fin d → ℂ) (t : ℕ → Fin n → ℂˣ), Tendsto a atTop (𝓝 0) →
      Tendsto a' atTop (𝓝 0) → (∀ k, t k • K (a k) = K (a' k)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ ∈ MulAction.stabilizer (Fin n → ℂˣ) (K 0),
        Tendsto (t ∘ φ) atTop (𝓝 τ))
    {L : MulAction.stabilizer (Fin n → ℂˣ) (K 0) →* ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))}
    {φ : MulAction.stabilizer (Fin n → ℂˣ) (K 0) → (Fin d → ℂ) → Fin d → ℂ}
    (hφ0 : ∀ γ, Tendsto (φ γ) (𝓝 0) (𝓝 0)) {c : (Fin d → ℂ) → Fin n → ℂˣ} (hc0 : c 0 = 1)
    (hcc : ContinuousAt c 0) (e : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ))
    (h0t : (0 : Fin d → ℂ) ∈ e.target) (hsymm : Tendsto e.symm (𝓝 0) (𝓝 0))
    {G : Set (Fin d → ℂ)} (hGo : IsOpen G) (h0G : 0 ∈ G) (hGΩ : ∀ a ∈ G, (a, c a) ∈ Ω)
    (hequiv : ∀ a ∈ G, ∀ γ : MulAction.stabilizer (Fin n → ℂˣ) (K 0),
      (γ : Fin n → ℂˣ) • c a • K a = c (φ γ a) • K (φ γ a))
    (heq : ∀ γ, ∀ a ∈ G, e (φ γ a) = L γ (e a)) :
    ∀ᶠ q : (Fin d → ℂ) × (Fin d → ℂ) in 𝓝 (0, 0),
      ∀ r : Fin n → ℂˣ, r • c (e.symm q.1) • K (e.symm q.1) = c (e.symm q.2) • K (e.symm q.2) →
        ∃ γ, L γ q.1 = q.2 ∧ (γ : Fin n → ℂˣ) = r := by
  by_contra hnot
  obtain ⟨q, hq, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  simp only [not_forall, exists_prop] at hbad
  choose r hr hrne using hbad
  set a : ℕ → Fin d → ℂ := fun k => e.symm (q k).1
  set a' : ℕ → Fin d → ℂ := fun k => e.symm (q k).2
  have ha : Tendsto a atTop (𝓝 0) := hsymm.comp ((continuous_fst.tendsto _).comp hq)
  have ha' : Tendsto a' atTop (𝓝 0) := hsymm.comp ((continuous_snd.tendsto _).comp hq)
  obtain ⟨ψ, hψ, τ, hτ, hl⟩ := hprop a a' (fun k => (c (a' k))⁻¹ * r k * c (a k)) ha ha'
    fun k => by
      show ((c (a' k))⁻¹ * r k * c (a k)) • K (a k) = K (a' k)
      rw [mul_smul, mul_smul, hr k, inv_smul_smul]
  set T : MulAction.stabilizer (Fin n → ℂˣ) (K 0) := ⟨τ, hτ⟩
  have haψ := ha.comp hψ.tendsto_atTop
  have ha'ψ := ha'.comp hψ.tendsto_atTop
  have hcT : ∀ (u : ℕ → Fin d → ℂ), Tendsto u atTop (𝓝 0) →
      Tendsto (fun k => c (u k)) atTop (𝓝 1) := fun u hu => by
    have h := hcc.tendsto.comp hu
    rwa [hc0] at h
  have hφT := (hφ0 T).comp haψ
  have hrτ : Tendsto (fun k => r (ψ k) * τ⁻¹) atTop (𝓝 1) := by
    have h := (((hcT _ ha'ψ).mul hl).mul (hcT _ haψ).inv).mul_const τ⁻¹
    simp only [inv_one, mul_one, one_mul, mul_inv_cancel] at h
    refine h.congr fun k => ?_
    simp [mul_assoc, a, a']
  have hΩ' : Tendsto (fun k => (φ T (a (ψ k)), r (ψ k) * τ⁻¹ * c (φ T (a (ψ k))))) atTop
      (𝓝 (0, 1)) := by
    have h := hφT.prodMk_nhds (hrτ.mul (hcT _ hφT))
    simpa using h
  have hq1 : ∀ᶠ k in atTop, (q (ψ k)).1 ∈ e.target ∧ (q (ψ k)).2 ∈ e.target :=
    ((((continuous_fst.tendsto _).comp hq).comp hψ.tendsto_atTop).eventually_mem
      (e.open_target.mem_nhds h0t)).and
    ((((continuous_snd.tendsto _).comp hq).comp hψ.tendsto_atTop).eventually_mem
      (e.open_target.mem_nhds h0t))
  obtain ⟨k, hk, hk', hkΩ, hkt, hkt'⟩ := ((haψ.eventually_mem (hGo.mem_nhds h0G)).and
    ((ha'ψ.eventually_mem (hGo.mem_nhds h0G)).and
      ((hΩ'.eventually_mem (hΩ.mem_nhds hΩ1)).and hq1))).exists
  simp only [comp_apply] at hk hk'
  have h := hinj hkΩ (hGΩ _ hk') (by
    change (r (ψ k) * τ⁻¹ * c (φ T (a (ψ k)))) • K (φ T (a (ψ k))) = c (a' (ψ k)) • K (a' (ψ k))
    rw [mul_smul, ← hequiv _ hk T, ← mul_smul, inv_mul_cancel_right]
    exact hr (ψ k))
  have h₁ : φ T (a (ψ k)) = a' (ψ k) := congrArg Prod.fst h
  have h₂ : r (ψ k) = τ := by
    have h₂ : r (ψ k) * τ⁻¹ * c (φ T (a (ψ k))) = c (a' (ψ k)) := congrArg Prod.snd h
    rw [h₁] at h₂
    exact mul_inv_eq_one.1 (mul_eq_right.1 h₂)
  refine hrne (ψ k) ⟨T, ?_, h₂.symm⟩
  have he := heq T _ hk
  rw [h₁, e.right_inv hkt', e.right_inv hkt] at he
  exact he.symm

/-- **A linear slice** of a torus action at a point with finite stabiliser. -/
theorem exists_torusSlice [ContinuousSMul (Fin n → ℂˣ) P] {K : (Fin d → ℂ) → P}
    {Ω : Set ((Fin d → ℂ) × (Fin n → ℂˣ))} (hΩ : IsOpen Ω)
    (hΩ1 : ((0 : Fin d → ℂ), (1 : Fin n → ℂˣ)) ∈ Ω)
    (hcont : ContinuousOn (fun q => q.2 • K q.1) Ω) (hinj : InjOn (fun q => q.2 • K q.1) Ω)
    (hopen : ∀ O ⊆ Ω, IsOpen O → IsOpen ((fun q => q.2 • K q.1) '' O))
    [Finite (MulAction.stabilizer (Fin n → ℂˣ) (K 0))]
    (htrans : ∀ γ ∈ MulAction.stabilizer (Fin n → ℂˣ) (K 0), ∃ U ∈ 𝓝 (0 : Fin d → ℂ),
      ∃ (φ : (Fin d → ℂ) → Fin d → ℂ) (t : (Fin d → ℂ) → Fin n → ℂˣ),
        DifferentiableOn ℂ φ U ∧ ContinuousOn t U ∧
          ∀ a ∈ U, (φ a, t a) ∈ Ω ∧ γ • K a = t a • K (φ a))
    (hprop : ∀ (a a' : ℕ → Fin d → ℂ) (t : ℕ → Fin n → ℂˣ), Tendsto a atTop (𝓝 0) →
      Tendsto a' atTop (𝓝 0) → (∀ k, t k • K (a k) = K (a' k)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ ∈ MulAction.stabilizer (Fin n → ℂˣ) (K 0),
        Tendsto (t ∘ φ) atTop (𝓝 τ)) :
    ∃ (act : MulAction.stabilizer (Fin n → ℂˣ) (K 0) →* ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)))
      (S : Set (Fin d → ℂ)), IsOpen S ∧ (∀ γ, ∀ v ∈ S, act γ v ∈ S) ∧ ∃ s : C(↥S, P),
        K 0 ∈ range s ∧ IsOpenMap (fun a : (Fin n → ℂˣ) × ↥S => a.1 • s a.2) ∧
        ∀ (t : Fin n → ℂˣ) (b b' : ↥S), t • s b = s b' ↔
          ∃ γ, act γ b.1 = b'.1 ∧ (γ : Fin n → ℂˣ) = t := by
  set Γ := MulAction.stabilizer (Fin n → ℂˣ) (K 0)
  choose U hU φ t hφ ht hval using fun γ : Γ => htrans γ.1 γ.2
  have hφc : ∀ γ, ContinuousAt (φ γ) 0 := fun γ => (hφ γ).continuousOn.continuousAt (hU γ)
  have htc : ∀ γ, ContinuousAt (t γ) 0 := fun γ => (ht γ).continuousAt (hU γ)
  obtain ⟨h0, hunit, hmul⟩ := transitions_comp hΩ hΩ1 hinj hU hφc htc hval
  have hφ0 : ∀ γ, Tendsto (φ γ) (𝓝 0) (𝓝 0) := fun γ => by
    simpa only [(h0 γ).1] using (hφc γ).tendsto
  obtain ⟨c, hc0, hrec, hcnear⟩ := exists_averagedScalars hφ0 (fun γ => (h0 γ).2)
    (eventually_all.2 fun γ => (eventually_mem_nhds_iff.2 (hU γ)).mono fun a ha =>
      (ht γ).continuousAt ha) fun γ δ => (hmul γ δ).mono fun a ha => ha.2
  have hequiv : ∀ γ : Γ, ∀ᶠ a in 𝓝 0,
      (γ : Fin n → ℂˣ) • c a • K a = c (φ γ a) • K (φ γ a) := fun γ => by
    filter_upwards [hrec γ, hU γ] with a ha haU
    rw [smul_comm, (hval γ a haU).2, smul_smul, mul_comm, ha]
  -- a good neighbourhood and the linearisation
  obtain ⟨U₀, hU₀, hU₀o, h0U₀⟩ := _root_.eventually_nhds_iff.1
    (hunit.and (eventually_all.2 fun γ => (hU γ : ∀ᶠ a in 𝓝 0, a ∈ U γ)))
  obtain ⟨L, N, e, hN, h0N, hNs, he0, heq, -, -⟩ := exists_linearisation hU₀o h0U₀
    (fun γ => (h0 γ).1) (fun γ => (hφ γ).mono fun a ha => (hU₀ a ha).2 γ)
    (fun a ha => (hU₀ a ha).1.1) fun γ δ => (hmul γ δ).mono fun a ha => ha.1
  have hcc : ContinuousAt c 0 := hcnear.self_of_nhds
  have hΩc : ∀ᶠ a in 𝓝 0, (a, c a) ∈ Ω :=
    (continuousAt_id.prodMk hcc).eventually_mem (hΩ.mem_nhds (by rw [id, hc0]; exact hΩ1))
  obtain ⟨G, hG, hGo, h0G⟩ := _root_.eventually_nhds_iff.1 ((hN.eventually_mem h0N).and
    (hΩc.and ((eventually_all.2 hequiv).and hcnear)))
  have hcon : ContinuousOn c G := fun a ha => (hG a ha).2.2.2.continuousWithinAt
  have he0s : (0 : Fin d → ℂ) ∈ e.source := (hNs h0N).2
  have h0t : (0 : Fin d → ℂ) ∈ e.target := by simpa [he0] using e.map_source he0s
  have hsymm0 : e.symm 0 = 0 := by
    have h := e.left_inv he0s
    rwa [he0] at h
  have hsymm : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [hsymm0] using (e.continuousAt_symm h0t).tendsto
  -- small pairs of points in one orbit differ by the group
  have hfib : ∀ᶠ q : (Fin d → ℂ) × (Fin d → ℂ) in 𝓝 (0, 0),
      ∀ r : Fin n → ℂˣ, r • c (e.symm q.1) • K (e.symm q.1) = c (e.symm q.2) • K (e.symm q.2) →
        ∃ γ, L γ q.1 = q.2 ∧ (γ : Fin n → ℂˣ) = r :=
    eventually_exists_of_smul_eq hΩ hΩ1 hinj hprop hφ0 hc0 hcc e h0t hsymm hGo h0G
      (fun a ha => (hG a ha).2.1) (fun a ha => (hG a ha).2.2.1)
      fun γ a ha => (heq γ a (hG a ha).1).2
  rw [nhds_prod_eq] at hfib
  obtain ⟨A, hA, A', hA', hfib'⟩ := eventually_prod_iff.1 hfib
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((e.open_target.eventually_mem h0t).and
      ((hsymm.eventually (hGo.eventually_mem h0G)).and (hA.and hA')))
  set S : Set (Fin d → ℂ) := {v | ∀ γ, L γ v ∈ ball 0 ρ}
  have hSo : IsOpen S := by
    simp only [S, ofPred_forall]
    exact isOpen_iInter_of_finite fun γ => isOpen_ball.preimage (L γ).continuous
  have hSinv : ∀ γ, ∀ v ∈ S, L γ v ∈ S := fun γ v hv δ => by
    have h := hv (δ * γ)
    rwa [map_mul] at h
  have hSball : S ⊆ ball 0 ρ := fun v hv => by
    have h := hv 1
    rwa [map_one] at h
  have hsec : ContinuousOn (fun v => c (e.symm v) • K (e.symm v)) S := by
    refine hcont.comp (f := fun v => (e.symm v, c (e.symm v))) ?_ fun v hv =>
      (hG _ (hball v (hSball hv)).2.1).2.1
    have hs : ContinuousOn e.symm S := e.continuousOn_symm.mono fun v hv => (hball v (hSball hv)).1
    exact hs.prodMk (hcon.comp hs fun v hv => (hball v (hSball hv)).2.1)
  refine ⟨L, S, hSo, hSinv, ⟨fun v => c (e.symm v.1) • K (e.symm v.1),
    continuousOn_iff_continuous_domRestrict.1 hsec⟩, ⟨⟨0, fun γ => by simp [hρ]⟩, ?_⟩, ?_, ?_⟩
  · change c (e.symm 0) • K (e.symm 0) = K 0
    rw [hsymm0, hc0, one_smul]
  · intro O hO
    set O₁ := Prod.map id Subtype.val '' O
    have hO₁ : IsOpen O₁ := (IsOpenMap.id.prodMap hSo.isOpenMap_subtype_val) O hO
    set D : Set ((Fin d → ℂ) × (Fin n → ℂˣ)) := (G ∩ e.source) ×ˢ univ
    set Q : Set ((Fin d → ℂ) × (Fin n → ℂˣ)) :=
      D ∩ (fun q => (q.2 * (c q.1)⁻¹, e q.1)) ⁻¹' O₁
    have hQ : IsOpen Q := by
      refine ContinuousOn.isOpen_inter_preimage ?_ ((hGo.inter e.open_source).prod isOpen_univ)
        hO₁
      exact (continuousOn_snd.mul ((hcon.comp continuousOn_fst fun q hq => hq.1.1).inv)).prodMk
        (e.continuousOn.comp continuousOn_fst fun q hq => hq.1.2)
    have himg : (fun a : (Fin n → ℂˣ) × ↥S => a.1 • c (e.symm a.2.1) • K (e.symm a.2.1)) '' O =
        (fun q => q.2 • K q.1) '' Q := by
      ext x
      constructor
      · rintro ⟨⟨r, v⟩, hv, rfl⟩
        obtain ⟨hvt, hvG, -⟩ := hball v.1 (hSball v.2)
        refine ⟨(e.symm v.1, r * c (e.symm v.1)), ⟨⟨⟨hvG, e.map_target hvt⟩, trivial⟩, ?_⟩,
          mul_smul _ _ _⟩
        refine ⟨(r, v), hv, ?_⟩
        simp [e.right_inv hvt]
      · rintro ⟨⟨a, r⟩, ⟨⟨⟨-, has⟩, -⟩, ⟨r', v⟩, hv, hva⟩, rfl⟩
        refine ⟨(r', v), hv, ?_⟩
        have h₁ : r' = r * (c a)⁻¹ := congrArg Prod.fst hva
        have h₂ : v.1 = e a := congrArg Prod.snd hva
        simp [h₁, h₂, e.left_inv has, smul_smul]
    change IsOpen ((fun a : (Fin n → ℂˣ) × ↥S => a.1 • c (e.symm a.2.1) • K (e.symm a.2.1)) '' O)
    rw [himg]
    exact isOpen_image_smul_of_forall hΩ hopen hQ fun q hq =>
      ⟨c q.1 * q.2⁻¹, by simpa using (hG _ hq.1.1.1).2.1⟩
  · intro r b b'
    obtain ⟨hbt, hbG, hbA⟩ := hball b.1 (hSball b.2)
    refine ⟨fun h => hfib' hbA.1 (hball b'.1 (hSball b'.2)).2.2.2 r h, ?_⟩
    rintro ⟨γ, hγ, rfl⟩
    change (γ : Fin n → ℂˣ) • c (e.symm b.1) • K (e.symm b.1) = c (e.symm b'.1) • K (e.symm b'.1)
    have he := heq γ _ (hG _ hbG).1
    rw [e.right_inv hbt, hγ] at he
    rw [(hG _ hbG).2.2.1 γ, ← he.2, e.left_inv he.1]

end StableMappingClass.Recon
