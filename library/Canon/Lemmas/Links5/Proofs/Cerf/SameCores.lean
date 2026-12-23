/-
Tubes about the same framed circles, whatever their parameters.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.FramedCores
import Canon.Lemmas.Links5.Proofs.Cerf.Retime
import Mathlib.Analysis.Calculus.Darboux

/-!
# Tubes about the same framed circles

Two systems of tubes in a level whose cores run over the same circles, in any parameters and
directions, and push them off to the same side give isotopic nodes of the proof.

## Main results

* `Links5.Cerf.exists_core_param`: the parameters of one core in those of the other.
* `Links5.Cerf.eqvGen_isProofIsotopy_of_core_mem`.
-/

open Set Filter Function HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {h : M → ℝ} {m : ℕ} {T T' : Fin m → ℝ × ℂ → M}

section Param

variable {K K' : ℝ × ℂ → M} {φ : ℝ → ℝ}

/-- The derivative of a tube after a map of the cylinder. -/
theorem mfderiv_tube_comp (hK : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ K)
    {G : ℝ × ℂ → ℝ × ℂ} (hG : ContDiff ℝ ∞ G) {p : ℝ × ℂ} {G' : ℝ × ℂ →L[ℝ] ℝ × ℂ}
    (hG' : HasFDerivAt G G' p) (v : ℝ × ℂ) :
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (fun q => K (G q)) p v : EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) K (G p) (G' v) := by
  rw [show (fun q => K (G q)) = K ∘ G from rfl, mfderiv_comp p (hK.mdifferentiable (by simp) _)
    ((contMDiff_prod_of_contDiff hG).mdifferentiable (by simp) _), mfderiv_prod_eq_fderiv,
    hG'.fderiv]
  rfl

/-- A tube in another parameter of the circle pushes its core off in the same directions. -/
theorem frameVec_param (hK : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ K) (hφ : ContDiff ℝ ∞ φ)
    (t : ℝ) : frameVec (fun p => K (φ p.1, p.2)) t = frameVec K (φ t) :=
  (mfderiv_tube_comp hK ((hφ.comp contDiff_fst).prodMk contDiff_snd)
    (((hφ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt _ hasFDerivAt_fst).prodMk
      hasFDerivAt_snd) _).trans (by simp [frameVec])

/-- The velocity of a core which runs over another one in another parameter. -/
theorem coreVec_param (hK : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ K)
    (hK' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ K') (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ t, K' (t, 0) = K (φ t, 0)) (t : ℝ) : coreVec K' t = deriv φ t • coreVec K (φ t) := by
  have key : ∀ {L : ℝ × ℂ → M} {ψ : ℝ → ℝ}, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ L →
      ContDiff ℝ ∞ ψ → (∀ t, K' (t, 0) = L (ψ t, 0)) →
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (fun q : ℝ × ℂ => K' (q.1, 0)) (t, 0)
        ((1 : ℝ), (0 : ℂ)) : EuclideanSpace ℝ (Fin 4)) = deriv ψ t • coreVec L (ψ t) := by
    intro L ψ hL hψ h
    rw [show (fun q : ℝ × ℂ => K' (q.1, 0)) = fun q => L (ψ q.1, 0) from funext fun q => h q.1]
    have e : ((deriv ψ t, (0 : ℂ)) : ℝ × ℂ) = deriv ψ t • ((1 : ℝ), (0 : ℂ)) := by simp
    refine (mfderiv_tube_comp hL ((hψ.comp contDiff_fst).prodMk contDiff_const)
      (((hψ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt _ hasFDerivAt_fst).prodMk
        (hasFDerivAt_const _ _)) _).trans (Eq.trans (congrArg _ (Eq.trans (by simp) e))
          (ContinuousLinearMap.map_smul _ _ _))
  have h1 := (key hK' contDiff_id fun _ => rfl).symm.trans (key hK hφ h)
  rwa [deriv_id, one_smul] at h1

end Param

/-- A core which runs over another one in an increasing parameter takes one period for a period. -/
theorem apply_add_period {S : Set M} (hT : IsTubeSystem S T) (hT' : IsTubeSystem S T') {i : Fin m}
    {θ : ℝ → ℝ} (hθ : Continuous θ) (hm : StrictMono θ) (h : ∀ t, T' i (t, 0) = T i (θ t, 0))
    (t : ℝ) : θ (t + 2 * π) = θ t + 2 * π := by
  have hlt : t < t + 2 * π := by linarith [Real.pi_pos]
  obtain ⟨k, hk⟩ := (hT.injective i i _ _ 0 0 ((h _).symm.trans
    ((hT'.periodic i t 0).trans (h t)))).2.2
  have h0 : 0 < k := by
    exact_mod_cast (mul_pos_iff_of_pos_right Real.two_pi_pos).1 (hk ▸ sub_pos.2 (hm hlt))
  rcases eq_or_ne k 1 with rfl | hne
  · simpa [sub_eq_iff_eq_add'] using hk
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  obtain ⟨s, hs, e⟩ := intermediate_value_Ioo hlt.le hθ.continuousOn
    (show θ t + 2 * π ∈ Ioo _ _ from ⟨by simp [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  obtain ⟨l, hl⟩ := (hT'.injective i i s t 0 0 (by rw [h, e, hT.periodic, h])).2.2
  have h3 : 0 < l := by
    exact_mod_cast (mul_pos_iff_of_pos_right Real.two_pi_pos).1 (hl ▸ sub_pos.2 hs.1)
  have h4 : l < 1 := by
    exact_mod_cast (mul_lt_iff_lt_one_left Real.two_pi_pos).1 (hl ▸ sub_lt_iff_lt_add'.2 hs.2)
  omega

variable [IsManifold (𝓡 4) ∞ M]

/-- A core over another one has smooth local parameters in those of the other. -/
theorem exists_local_param (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    (hT' : IsTubeSystem {x | h x = 0} T') {i : Fin m} (hcore : ∀ t, ∃ s, T' i (t, 0) = T i (s, 0))
    {t s : ℝ} (e : T' i (t, 0) = T i (s, 0)) :
    ∃ γ : ℝ → ℝ, ContDiffAt ℝ ∞ γ t ∧ γ t = s ∧ ∀ᶠ t' in 𝓝 t, T i (γ t', 0) = T' i (t', 0) := by
  have hZ := isRegularZeroSet_levelFun (c := 0) hh hreg
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  obtain ⟨τ, hτ, rfl⟩ := exists_isTubes_of_isTubeSystem hZ (K := T) hT
  obtain ⟨τ', hτ', rfl⟩ := exists_isTubes_of_isTubeSystem hZ (K := T') hT'
  obtain ⟨γ, hγ, hγ0, hev⟩ := hτ.exists_coord (J := 𝓘(ℝ, ℝ)) (G := fun t : ℝ => τ' i (t, 0))
    ((hτ'.contMDiff i).comp (contMDiff_id.prodMk contMDiff_const)) (Subtype.ext e)
  replace hγ := hγ.self_of_nhds
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hγ
  refine ⟨fun t => (γ t).1, hγ.contDiffAt.fst, congrArg Prod.fst hγ0, hev.mono fun t' h => ?_⟩
  obtain ⟨s', hs'⟩ := hcore t'
  have h2 : τ i (γ t') = τ i (s', 0) := h.trans (Subtype.ext hs')
  have h3 : γ t' = ((γ t').1, 0) :=
    Prod.ext rfl (hτ.injective i i (γ t').1 s' (γ t').2 0 h2).2.1
  exact congrArg Subtype.val ((congrArg (τ i) h3).symm.trans h)

/-- **The parameters of a core over another one** in those of the other, up to the direction: a
smooth map of the line with positive derivative. -/
theorem exists_core_param (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    (hT' : IsTubeSystem {x | h x = 0} T') {i : Fin m} (hcore : ∀ t, ∃ s, T' i (t, 0) = T i (s, 0)) :
    ∃ (ε : ℝ) (θ : ℝ → ℝ), (ε = 1 ∨ ε = -1) ∧ ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      ∀ t, T' i (t, 0) = T i (ε * θ t, 0) := by
  choose s hs using id hcore
  have hcoe : ∀ {a b : ℝ}, T i (a, 0) = T i (b, 0) ↔ (a : AddCircle (2 * π)) = b := fun {a b} => by
    rw [← sub_eq_zero (a := (a : AddCircle (2 * π))), ← AddCircle.coe_sub,
      AddCircle.coe_eq_zero_iff]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (hT.injective i i a b 0 0 h).2.2
      exact ⟨k, by simp [hk]⟩
    · rintro ⟨k, hk⟩
      rw [← apply_add_int (hT.periodic i) k b, ← zsmul_eq_mul, hk, add_sub_cancel]
  have hθ : Continuous fun t => (s t : AddCircle (2 * π)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨γ, hγ, -, hev⟩ := exists_local_param hh hreg hT hT' hcore (hs t)
    have hc : ContinuousAt (fun t => (γ t : AddCircle (2 * π))) t :=
      (AddCircle.continuous_mk' _).continuousAt.comp hγ.continuousAt
    exact hc.congr (hev.mono fun t' h => hcoe.1 (h.trans (hs t')))
  obtain ⟨ψ, -, hψ⟩ := ((AddCircle.isCoveringMap_coe (2 * π)).existsUnique_continuousMap_lifts
    ⟨_, hθ⟩ 0 (s 0) rfl).exists
  have hψT : ∀ t, T' i (t, 0) = T i (ψ t, 0) := fun t => (hs t).trans (hcoe.2 (congrFun hψ t).symm)
  have hψs : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨γ, hγ, hγ0, hev⟩ := exists_local_param hh hreg hT hT' hcore (hψT t)
    have hlt : ∀ᶠ t' in 𝓝 t, |ψ t' - γ t'| < 2 * π :=
      ((ψ.continuous.continuousAt.sub hγ.continuousAt).abs).eventually_lt_const
        (by simp [hγ0, Real.pi_pos])
    refine hγ.congr_of_eventuallyEq ?_
    filter_upwards [hev, hlt] with t' h1 h2
    obtain ⟨k, hk⟩ := (hT.injective i i _ _ 0 0 ((hψT t').symm.trans h1.symm)).2.2
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h2
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    simpa [sub_eq_zero] using hk
  have hψ0 : ∀ t, deriv ψ t ≠ 0 := fun t h0 => by
    have h1 := coreVec_param (hT.contMDiff i) (hT'.contMDiff i) hψs hψT t
    rw [h0, zero_smul] at h1
    have h2 : ((1 : ℝ), (0 : ℂ)) = 0 := hT'.mfderiv_injective i (t, 0) (h1.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h2)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne convex_univ (fun x _ =>
    (hψs.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt) (fun x _ => hψ0 x) with h | h
  · exact ⟨-1, fun t => -ψ t, .inr rfl, hψs.neg, fun t => by simpa using h t trivial,
      fun t => by simpa using hψT t⟩
  · exact ⟨1, ψ, .inl rfl, hψs, fun t => h t trivial, fun t => by simpa using hψT t⟩

/-- **Tubes about the same framed circles give isotopic nodes.** -/
theorem eqvGen_isProofIsotopy_of_core_mem [T2Space M] (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    (hT' : IsTubeSystem {x | h x = 0} T')
    (hcore : ∀ i t, ∃ s, T' i (t, 0) = T i (s, 0) ∧ IsFramed (T' i) t (frameVec (T i) s)) :
    Relation.EqvGen IsProofIsotopy ⟨h, m, T⟩ ⟨h, m, T'⟩ := by
  choose ε θ hε hθs hθ0 hθ using fun i => exists_core_param hh hreg hT hT' (i := i)
    fun t => (hcore i t).imp fun _ h => h.1
  have hT₁ : IsTubeSystem {x | h x = 0} fun i p => T i (ε i * p.1, p.2) := by
    simpa using hT.comp_normals (fun _ => 0) hε (g := fun _ => id) (fun _ => contDiff_id)
      (fun _ => injective_id) fun _ _ => by simpa using injective_id
  have hper := fun i => apply_add_period hT₁ hT' (hθs i).continuous
    (strictMono_of_deriv_pos (hθ0 i)) (hθ i)
  have hframe : ∀ i t, IsFramed (T' i) t (frameVec (fun p => T i (ε i * θ i p.1, p.2)) t) := by
    intro i t
    obtain ⟨s, hs, h1⟩ := hcore i t
    obtain ⟨k, hk⟩ := (hT.injective i i s _ 0 0 (hs.symm.trans (hθ i t))).2.2
    have h2 := frameVec_param (hT.contMDiff i) (φ := fun t => t + k * (2 * π))
      (contDiff_id.add contDiff_const) (ε i * θ i t)
    simp only [apply_add_int (hT.periodic i)] at h2
    rwa [frameVec_param (hT.contMDiff i) (contDiff_const.mul (hθs i)), h2, ← hk, add_sub_cancel]
  obtain ⟨σ, hσ⟩ := exists_areIsotopicTubes_of_isFramed hh hreg hT'
    (isTubeSystem_retime hT₁ hθs hθ0 hper) (fun i t => (hθ i t).symm) hframe
  set A : Node M := ⟨h, m, T⟩
  set A₁ : Node M := ⟨h, m, fun i p => T i (ε i * p.1, p.2)⟩
  set B₁ : Node M := ⟨h, m, fun i p => T' i (p.1, reflection (σ i) p.2)⟩
  set B : Node M := ⟨h, m, T'⟩
  have hA : A.IsRegular := ⟨hh, hreg, hT⟩
  have hA₁ : A₁.IsRegular := ⟨hh, hreg, hT₁⟩
  have hB₁ : B₁.IsRegular := ⟨hh, hreg, isTubeSystem_reflection hT' σ⟩
  have hB : B.IsRegular := ⟨hh, hreg, hT'⟩
  have hiso : A₁.IsTubeIsotopy B₁ := isTubeIsotopy_of_areIsotopicTubes rfl rfl (Equiv.refl _)
    (Equiv.refl _) ((areIsotopicTubes_retime hT₁ hθs hθ0 hper).trans hσ)
  exact .trans _ _ _ (.rel _ _ ⟨hA, hA₁, .inr (.inr ⟨rfl, rfl, Equiv.refl _,
    fun i => ⟨0, ε i, id, hε i, .inl rfl, fun s w => by simp [A, A₁]⟩⟩)⟩)
    (.trans _ _ _ (.rel _ _ ⟨hA₁, hB₁, .inr (.inl hiso)⟩) (.symm _ _ (.rel _ _ ⟨hB, hB₁,
      .inr (.inr ⟨rfl, rfl, Equiv.refl _, fun i => ⟨0, 1, _, .inl rfl, reflection_eq (σ i),
        fun s w => by simp [B, B₁]⟩⟩)⟩)))

end Links5.Cerf
