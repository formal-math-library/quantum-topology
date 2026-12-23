/-
Continuous times of a word of twist flows joining nearby tuples of one relator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerSpan
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Projection

/-!
# A local section of the twist words

Near an irreducible tuple of relator `1` one word of twist flows carries any tuple of relator `1`
to any other, for times depending continuously on the pair.  By the inverse function theorem
every nearby pair of parameters `(a, b)` is `(a, b' + η)` with `b'` reached from `a` by the word
and `η` in a complement of the kernel of the differential of the relator; as the differential is
injective on the complement, equal relators force `η = 0`.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_localSection`
-/

open Matrix WittenVolume SU2Rep Filter Topology Set
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {G : ℕ}

/-- **Local section.**  Around an irreducible tuple of relator `1` one word carries tuples of
relator `1` to one another for continuous times, which vanish on equal tuples. -/
theorem exists_localSection (x : Fin G × Fin 2 → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hx : WittenVolume.relator x G = 1) (hirr : ∃ i j, ¬Commute (x i) (x j)) :
    ∃ (N : ℕ) (T : Fin N → TwistCurve G) (c : Fin N → ℝ)
      (W : Set (Fin G × Fin 2 → Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (u : (Fin G × Fin 2 → Matrix.specialUnitaryGroup (Fin 2) ℂ) ×
        (Fin G × Fin 2 → Matrix.specialUnitaryGroup (Fin 2) ℂ) → Fin N → ℝ),
      (∀ (r : ℝ) y, layerWord T (r • c) y = y) ∧ IsOpen W ∧ x ∈ W ∧
      ContinuousOn u ((W ∩ {y | WittenVolume.relator y G = 1}) ×ˢ
        (W ∩ {y | WittenVolume.relator y G = 1})) ∧
      ∀ p ∈ W, ∀ q ∈ W, WittenVolume.relator p G = 1 → WittenVolume.relator q G = 1 →
        u (p, p) = 0 ∧ layerWord T (c + u (p, q)) p = q := by
  obtain ⟨N, T, c, hid, hspan⟩ := exists_spanning_word hirr
  have hc : ∀ y, layerWord T c y = y := fun y => by simpa using hid 1 y
  set R := cocycleAt x (relator FreeGroup.of G) with hR
  set D := (fderiv ℝ (fun v => tupleChart x (layerWord T (c + v) x)) 0).toLinearMap with hD
  have hline := hasDerivAt_layerWord_line T c x (hc x)
  have hrange : LinearMap.range D = R.ker := by
    refine le_antisymm ?_ fun ξ hξ => ?_
    · rintro _ ⟨σ, rfl⟩
      refine LinearMap.mem_ker.2 (cocycleAt_eq_zero
        (c := fun t : ℝ => layerWord T (c + t • σ) x) (by simp [hc])
        (continuous_layerWord_line T c σ x).continuousAt (hline σ) fun t => ?_)
      rw [lift_relator, lift_relator, relator_layerWord]
    · obtain ⟨σ, hσ⟩ := hspan ξ (LinearMap.mem_ker.1 hξ)
      exact ⟨σ, (hline σ).unique hσ⟩
  obtain ⟨S, hS⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let S' : R.ker →L[ℝ] (Fin N → ℝ) := LinearMap.toContinuousLinearMap
    (S.comp (LinearEquiv.ofEq _ _ hrange.symm).toLinearMap)
  have hDS : ∀ κ : R.ker, D (S' κ) = κ := fun κ =>
    congrArg Subtype.val (LinearMap.congr_fun hS (LinearEquiv.ofEq _ _ hrange.symm κ))
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl R.ker
  let F := fun z : ((Fin G × Fin 2) × Fin 3 → ℝ) × R.ker =>
    layerWord T (c + S' z.2) (genFamily x z.1)
  have hFs : ∀ r p q, ContDiff ℝ ∞ fun z => (F z r).1 p q := fun r p q => contDiffOn_univ.1
    (contDiffOn_layerWord T ((contDiff_const (c := c)).add
      (S'.contDiff.comp contDiff_snd)).contDiffOn
      (fun r p q => contDiffOn_genFamily x contDiff_fst.contDiffOn r p q) r p q)
  have hF0 : F 0 = x := by simp [F, genFamily_zero, hc]
  have hcF : ContDiffAt ℝ ∞ (fun z => tupleChart x (F z)) 0 :=
    contDiffAt_tupleChart x hFs fun r => by simp [hF0]
  set L := fderiv ℝ (fun z => tupleChart x (F z)) 0 with hL
  have hLa : ∀ a, L (a, 0) = a := fun a => by
    have h := (hcF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk (hasDerivAt_const (0 : ℝ) (0 : R.ker)))
      (Prod.ext (by simp) (by simp))
    simp only [Function.comp_def, F, id_eq, map_zero, add_zero, one_smul, hc,
      tupleChart_genFamily] at h
    exact h.unique (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const a)
  have hLκ : ∀ κ : R.ker, L (0, κ) = κ := fun κ => by
    have h := (hcF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (0 : (Fin G × Fin 2) × Fin 3 → ℝ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).smul_const κ)) (Prod.ext (by simp) (by simp))
    simp only [Function.comp_def, F, id_eq, map_smul, one_smul, genFamily_zero] at h
    rw [← hDS κ]
    exact h.unique (hline (S' κ))
  let Φ := fun z : ((Fin G × Fin 2) × Fin 3 → ℝ) × (R.ker × Q) =>
    (z.1, tupleChart x (F (z.1, z.2.1)) + (z.2.2 : (Fin G × Fin 2) × Fin 3 → ℝ))
  let dΦ : ((Fin G × Fin 2) × Fin 3 → ℝ) × (R.ker × Q) →L[ℝ]
      ((Fin G × Fin 2) × Fin 3 → ℝ) × ((Fin G × Fin 2) × Fin 3 → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (L.comp ((ContinuousLinearMap.fst ℝ _ _).prod
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
        (Q.subtypeL).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hdΦ : ∀ z, dΦ z = (z.1, z.1 + (z.2.1 : (Fin G × Fin 2) × Fin 3 → ℝ) +
      (z.2.2 : (Fin G × Fin 2) × Fin 3 → ℝ)) := fun z => by
    show (z.1, L (z.1, z.2.1) + _) = _
    rw [show (z.1, z.2.1) = (z.1, (0 : R.ker)) + (0, z.2.1) by simp, map_add, hLa, hLκ]
    rfl
  have hbij : Function.Bijective dΦ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun w => ?_⟩
    · rw [hdΦ, Prod.mk_eq_zero] at hz
      obtain ⟨h1, h2⟩ := hz
      rw [h1, zero_add] at h2
      have h3 : (z.2.2 : (Fin G × Fin 2) × Fin 3 → ℝ) = -z.2.1 := eq_neg_of_add_eq_zero_right h2
      have h4 : (z.2.1 : (Fin G × Fin 2) × Fin 3 → ℝ) = 0 :=
        Submodule.disjoint_def.1 hQ.disjoint _ z.2.1.2 (by
          simpa [h3] using Q.neg_mem z.2.2.2)
      refine Prod.ext h1 (Prod.ext (Subtype.ext h4) (Subtype.ext ?_))
      rw [h3, h4, neg_zero]
      rfl
    · obtain ⟨κ, hκ, η, hη, h⟩ := Submodule.mem_sup.1
        (show w.2 - w.1 ∈ R.ker ⊔ Q from hQ.sup_eq_top ▸ Submodule.mem_top)
      refine ⟨(w.1, ⟨κ, hκ⟩, ⟨η, hη⟩), ?_⟩
      rw [hdΦ]
      exact Prod.ext rfl (by simp [add_assoc, h])
  let e := ((LinearEquiv.ofBijective dΦ.toLinearMap hbij).toContinuousLinearEquiv)
  have hΦ : HasStrictFDerivAt Φ (e : _ →L[ℝ] _) 0 := by
    have hcS : HasStrictFDerivAt (fun z => tupleChart x (F z)) L
        ((fun z : ((Fin G × Fin 2) × Fin 3 → ℝ) × (R.ker × Q) => (z.1, z.2.1)) 0) :=
      hcF.hasStrictFDerivAt (by simp)
    have h1 := HasStrictFDerivAt.comp
      (f := fun z : ((Fin G × Fin 2) × Fin 3 → ℝ) × (R.ker × Q) => (z.1, z.2.1)) _ hcS
      (hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_snd (𝕜 := ℝ)).fst)
    exact hasStrictFDerivAt_fst.prodMk
      (h1.add (Q.subtypeL.hasStrictFDerivAt.comp _ (hasStrictFDerivAt_snd (𝕜 := ℝ)).snd))
  set ψ := hΦ.toOpenPartialHomeomorph Φ with hψ
  have hψc : ∀ z, ψ z = Φ z := fun z => congrFun hΦ.toOpenPartialHomeomorph_coe z
  -- the relator in the parameters
  let ρ := fun ξ : (Fin G × Fin 2) × Fin 3 → ℝ => fun p q : Fin 2 =>
    (wordFamily x ξ (relator FreeGroup.of G)).1 p q
  have hρ : ContDiffAt ℝ ∞ ρ 0 := contDiffAt_pi.2 fun p => contDiffAt_pi.2 fun q =>
    (contDiff_wordFamily x _ p q).contDiffAt
  have hρ' : ∀ ξ, fderiv ℝ ρ 0 ξ = fun p q => R ξ p q := fun ξ => by
    have h := (hρ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const ξ) (by simp)
    simp only [id_eq, one_smul] at h
    funext p q
    have hd := hasDerivAt_lift_genFamily x (γ := fun t : ℝ => t • ξ) (ξ := ξ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ) (by simp) (relator FreeGroup.of G) p q
    rw [lift_relator, hx, OneMemClass.coe_one, mul_one, ← cocycleAt_apply] at hd
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 h p) q).unique hd
  let ρQ := ((fderiv ℝ ρ 0).comp Q.subtypeL).toLinearMap
  have hker : LinearMap.ker ρQ = ⊥ := LinearMap.ker_eq_bot'.2 fun η hη => by
    refine Subtype.ext (Submodule.disjoint_def.1 hQ.disjoint _ (LinearMap.mem_ker.2 ?_) η.2)
    ext p q
    exact congrFun (congrFun ((hρ' η).symm.trans hη) p) q
  obtain ⟨K, hK0, hK⟩ := ρQ.exists_antilipschitzWith hker
  have hsmall := (hρ.hasStrictFDerivAt (by simp)).isLittleO.def
    (show (0 : ℝ) < 1 / (2 * K) by positivity)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hsmall
  obtain ⟨P₁, hP₁, P₂, hP₂, hest⟩ := hsmall
  -- the good parameters
  have hT0 : Continuous fun z : ((Fin G × Fin 2) × Fin 3 → ℝ) × (R.ker × Q) => F (z.1, z.2.1) :=
    (continuous_tuple hFs).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hcFc : ContinuousAt
      (fun z : ((Fin G × Fin 2) × Fin 3 → ℝ) × (R.ker × Q) => tupleChart x (F (z.1, z.2.1))) 0 :=
    hcF.continuousAt.comp_of_eq
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt rfl
  have hgood : ∀ᶠ z : ((Fin G × Fin 2) × Fin 3 → ℝ) × (R.ker × Q) in 𝓝 0,
      z ∈ ψ.source ∧ (∀ k, 0 < ((F (z.1, z.2.1) k * (x k)⁻¹).1 0 0).re) ∧
        P₁ (Φ z).2 ∧ P₂ (tupleChart x (F (z.1, z.2.1))) := by
    refine Filter.Eventually.and
      (ψ.open_source.eventually_mem hΦ.mem_toOpenPartialHomeomorph_source)
      (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · refine hT0.continuousAt.eventually ((isOpen_setOf_forall_re_pos x).eventually_mem ?_)
      intro k
      show 0 < ((F (0, 0) k * (x k)⁻¹).1 0 0).re
      rw [show F (0, 0) = x from hF0, mul_inv_cancel]
      simp
    · refine (hcFc.add ((continuous_subtype_val.comp
        (continuous_snd.comp continuous_snd)).continuousAt)).eventually ?_
      simpa [F, genFamily_zero, hc, tupleChart_self] using hP₁
    · refine hcFc.eventually ?_
      simpa [F, genFamily_zero, hc, tupleChart_self] using hP₂
  have hψ0 : ψ 0 = (0, 0) := by simp [hψc, Φ, F, genFamily_zero, hc, tupleChart_self]
  have h00 : ((0, 0) : ((Fin G × Fin 2) × Fin 3 → ℝ) × ((Fin G × Fin 2) × Fin 3 → ℝ)) ∈
      ψ.target := hψ0 ▸ ψ.map_source hΦ.mem_toOpenPartialHomeomorph_source
  have hsymm0 : ψ.symm (0, 0) = 0 := hψ0 ▸ ψ.left_inv hΦ.mem_toOpenPartialHomeomorph_source
  have hline0 : ContinuousAt (fun a => (a, (0, 0)) : ((Fin G × Fin 2) × Fin 3 → ℝ) →
      ((Fin G × Fin 2) × Fin 3 → ℝ) × (R.ker × Q)) 0 := by fun_prop
  have hpairs : ∀ᶠ w in 𝓝 ((0, 0) : ((Fin G × Fin 2) × Fin 3 → ℝ) ×
      ((Fin G × Fin 2) × Fin 3 → ℝ)), w ∈ ψ.target ∧ (ψ.symm w ∈ ψ.source ∧
        (∀ k, 0 < ((F ((ψ.symm w).1, (ψ.symm w).2.1) k * (x k)⁻¹).1 0 0).re) ∧
        P₁ (Φ (ψ.symm w)).2 ∧
        P₂ (tupleChart x (F ((ψ.symm w).1, (ψ.symm w).2.1)))) :=
    (ψ.open_target.eventually_mem h00).and
      ((ψ.continuousAt_symm h00).eventually (hsymm0.symm ▸ hgood))
  rw [nhds_prod_eq] at hpairs
  obtain ⟨A, hA, hAA⟩ := mem_prod_self_iff.1 hpairs
  obtain ⟨V, hVA, hVo, hV0⟩ := mem_nhds_iff.1 (inter_mem hA (hline0.eventually
    (ψ.open_source.eventually_mem hΦ.mem_toOpenPartialHomeomorph_source)))
  let U := {y : Fin G × Fin 2 → specialUnitaryGroup (Fin 2) ℂ |
    ∀ k, 0 < ((y k * (x k)⁻¹).1 0 0).re}
  have hUo : IsOpen U := isOpen_setOf_forall_re_pos x
  refine ⟨N, T, c, U ∩ tupleChart x ⁻¹' V,
    fun pq => S' (ψ.symm (tupleChart x pq.1, tupleChart x pq.2)).2.1, hid,
    (continuousOn_tupleChart x).isOpen_inter_preimage hUo hVo, ⟨fun k => by simp, ?_⟩, ?_, ?_⟩
  · rwa [mem_preimage, tupleChart_self]
  · refine S'.continuous.comp_continuousOn (continuous_fst.comp_continuousOn
      (continuous_snd.comp_continuousOn (ψ.continuousOn_symm.comp
        (((continuousOn_tupleChart x).comp continuousOn_fst fun z hz => hz.1.1.1).prodMk
          ((continuousOn_tupleChart x).comp continuousOn_snd fun z hz => hz.2.1.1)) ?_)))
    exact fun z hz => (hAA (mk_mem_prod (hVA hz.1.1.2).1 (hVA hz.2.1.2).1)).1
  intro p hp q hq hp1 hq1
  constructor
  · have h := ψ.left_inv (hVA hp.2).2
    rw [hψc] at h
    have hΦp : Φ (tupleChart x p, (0, 0)) = (tupleChart x p, tupleChart x p) := by
      simp [Φ, F, hc, tupleChart_genFamily]
    rw [hΦp] at h
    simp [h]
  obtain ⟨hw, -, hpos, he₁, he₂⟩ := hAA (mk_mem_prod (hVA hp.2).1 (hVA hq.2).1)
  set z := ψ.symm (tupleChart x p, tupleChart x q)
  have hz : Φ z = (tupleChart x p, tupleChart x q) := by rw [← hψc]; exact ψ.right_inv hw
  have h1 : z.1 = tupleChart x p := congrArg Prod.fst hz
  have h2 : tupleChart x (F (z.1, z.2.1)) + (z.2.2 : (Fin G × Fin 2) × Fin 3 → ℝ) =
      tupleChart x q := congrArg Prod.snd hz
  have hFz : F (z.1, z.2.1) = layerWord T (c + S' z.2.1) p := by
    simp only [F, h1, genFamily_tupleChart x hp.1]
  set b := tupleChart x (F (z.1, z.2.1))
  have hρq : ρ (tupleChart x q) = ρ b := by
    funext r s
    simp only [ρ, b, wordFamily, genFamily_tupleChart x hq.1, genFamily_tupleChart x hpos]
    rw [lift_relator, lift_relator, hFz, relator_layerWord, hp1, hq1]
  have hη : (z.2.2 : Q) = 0 := by
    have he := hest he₁ he₂
    rw [show (Φ z).2 = tupleChart x q from congrArg Prod.snd hz, hρq, sub_self, zero_sub,
      norm_neg, ← h2, add_sub_cancel_left] at he
    have h3 := hK.le_mul_norm (map_zero ρQ) z.2.2
    have h4 : ‖fderiv ℝ ρ 0 (z.2.2 : (Fin G × Fin 2) × Fin 3 → ℝ)‖ = ‖ρQ z.2.2‖ := rfl
    rw [h4, Submodule.norm_coe] at he
    have hKpos : (0 : ℝ) < K := hK0
    have h5 : ‖z.2.2‖ ≤ K * (1 / (2 * K) * ‖z.2.2‖) :=
      h3.trans (mul_le_mul_of_nonneg_left he hKpos.le)
    rw [← mul_assoc, show (K : ℝ) * (1 / (2 * K)) = 1 / 2 by field_simp] at h5
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg z.2.2])
  rw [hη, Submodule.coe_zero, add_zero] at h2
  rw [← hFz, ← genFamily_tupleChart x hq.1, ← h2]
  exact (genFamily_tupleChart x hpos).symm

end FarTopology.InstantonClosed.Casson

end
