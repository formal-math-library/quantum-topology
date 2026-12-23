/-
Regularity models for equations of negative index.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.Residual

/-!
# Models of negative index

Let a piece be seen near a point by the zeros of a smooth equation, Fredholm in the unknown, and
let its range together with the derivatives in the directions of perturbation have closure of
codimension below minus the index.  Projected to that closure the equation still has negative
index, so nowhere near the point is it onto, and it is a regularity model of a piece without
regular points: generic parameters have none of them.

## Main results

* `FarTopology.InstantonClosed.eventually_not_surjective`: negative index is stable.
* `FarTopology.InstantonClosed.hasRegularityModel_of_defect`: the model.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **Negative index is stable**: near an operator with closed range whose kernel has smaller
dimension than its cokernel no operator is onto. -/
theorem eventually_not_surjective (T : W →L[ℝ] L) [FiniteDimensional ℝ T.ker]
    (hcl : IsClosed (T.range : Set L)) [FiniteDimensional ℝ (L ⧸ T.range)]
    (hlt : Module.finrank ℝ T.ker < Module.finrank ℝ (L ⧸ T.range)) :
    ∀ᶠ T' : W →L[ℝ] L in 𝓝 T, ¬ Surjective T' := by
  obtain ⟨X, hXc, hX⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional T.ker).exists_isClosed_isCompl
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl T.range
  have : FiniteDimensional ℝ D :=
    (Submodule.quotientEquivOfIsCompl _ _ hD).finiteDimensional
  have : CompleteSpace X := hXc.completeSpace_coe
  set Φ : (W →L[ℝ] L) → (X × D →L[ℝ] L) := fun T' => (T'.comp X.subtypeL).coprod D.subtypeL
  have hΦ : Continuous Φ := by
    have h : Φ = fun T' => (T'.comp X.subtypeL).comp (ContinuousLinearMap.fst ℝ X D) +
        D.subtypeL.comp (ContinuousLinearMap.snd ℝ X D) := by
      funext T'
      ext x <;> simp [Φ]
    rw [h]
    exact ((continuous_id.clm_comp continuous_const).clm_comp continuous_const).add continuous_const
  have hker : (Φ T).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 ?_
    rintro ⟨x, d⟩ h
    have h1 : T x + (d : L) = 0 := h
    have h2 : T x = 0 := Submodule.disjoint_def.1 hD.disjoint (T x) ⟨x, rfl⟩
      (by rw [eq_neg_of_add_eq_zero_left h1]; exact D.neg_mem d.2)
    rw [h2, zero_add] at h1
    exact Prod.ext (Subtype.ext (Submodule.disjoint_def.1 hX.symm.disjoint (x : W) x.2 h2))
      (Subtype.ext h1)
  have hrange : (Φ T).range = ⊤ := by
    refine eq_top_iff.2 fun l _ => ?_
    obtain ⟨_, ⟨w, rfl⟩, d, hd, rfl⟩ :=
      Submodule.mem_sup.1 (hD.sup_eq_top.symm ▸ Submodule.mem_top : l ∈ T.range ⊔ D)
    obtain ⟨k, hk, x, hx, rfl⟩ :=
      Submodule.mem_sup.1 (hX.sup_eq_top.symm ▸ Submodule.mem_top : w ∈ T.ker ⊔ X)
    exact ⟨(⟨x, hx⟩, ⟨d, hd⟩), by simp [Φ, show T k = 0 from hk]⟩
  filter_upwards [hΦ.continuousAt.preimage_mem_nhds
    (ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.ofBijective (Φ T) hker hrange))]
    with T' hT' hsurj
  obtain ⟨e, he⟩ := hT'
  set f : W →ₗ[ℝ] D := (LinearMap.snd ℝ X D).comp (e.symm.toLinearEquiv.toLinearMap.comp
    (T' : W →ₗ[ℝ] L))
  have hf : Surjective f := fun d => by
    obtain ⟨w, hw⟩ := hsurj (e (0, d))
    exact ⟨w, by simp [f, hw]⟩
  have hfX : ∀ x : X, f x = 0 := fun x => by
    have h : e.symm (T' x) = (x, 0) := by
      refine e.symm_apply_eq.2 ?_
      have := DFunLike.congr_fun he (x, 0)
      simpa [Φ] using this.symm
    simp [f, h]
  have hg : Surjective (f.comp T.ker.subtype) := fun d => by
    obtain ⟨w, rfl⟩ := hf d
    obtain ⟨k, hk, x, hx, rfl⟩ :=
      Submodule.mem_sup.1 (hX.sup_eq_top.symm ▸ Submodule.mem_top : w ∈ T.ker ⊔ X)
    exact ⟨⟨k, hk⟩, by simp [hfX ⟨x, hx⟩]⟩
  have h1 := LinearMap.finrank_le_finrank_of_surjective hg
  rw [← (Submodule.quotientEquivOfIsCompl _ _ hD).finrank_eq] at h1
  omega

variable {E S X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-- **A piece without regular points has a model** when it lies in the zeros of an equation whose
range and directions leave a defect below minus the index. -/
theorem hasRegularityModel_of_defect {W L : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {piece : E → Set S} {Reg : E → S → Prop} {cls : S → X} {dirs : Set E} {p : E} {u : S}
    {U : Set (E × W)} {F : E × W → L} {w : W} (hU : IsOpen U) (hw : (p, w) ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) (h0 : F (p, w) = 0)
    [hker : FiniteDimensional ℝ
      ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).ker]
    (hcl : IsClosed (((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range : Set L))
    [hcok : FiniteDimensional ℝ
      (L ⧸ ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range)]
    (hdef : Module.finrank ℝ ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).ker +
        Module.finrank ℝ (L ⧸ (((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range ⊔
          (Submodule.span ℝ dirs).map ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inl ℝ E W) :
            E →ₗ[ℝ] L)).topologicalClosure) <
      Module.finrank ℝ (L ⧸ ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range))
    (hu : ¬ Reg p u)
    (hsec : ∀ O ∈ 𝓝 (p, w), ∃ N ∈ 𝓝 (cls u), ∀ᶠ q in 𝓝 p, ∀ v ∈ piece q, cls v ∈ N →
      ∃ w', (q, w') ∈ O ∧ F (q, w') = 0) :
    HasRegularityModel piece Reg cls dirs p u := by
  set T := (fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W) with hTdef
  set A := (fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inl ℝ E W) with hAdef
  set V := T.range ⊔ (Submodule.span ℝ dirs).map (A : E →ₗ[ℝ] L)
  set R := V.topologicalClosure
  have hTR : T.range ≤ R := le_sup_left.trans V.le_topologicalClosure
  have hRc : IsClosed (R : Set L) := V.isClosed_topologicalClosure
  have : CompleteSpace R := hRc.completeSpace_coe
  have hRq : FiniteDimensional ℝ (L ⧸ R) :=
    Module.Finite.of_surjective (Submodule.factor hTR) (Submodule.factor_surjective hTR)
  obtain ⟨q, hq⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient (p := R) hRc
  have hFd : DifferentiableAt ℝ F (p, w) :=
    (hF.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hd : fderiv ℝ (q ∘ F) (p, w) = q.comp (fderiv ℝ F (p, w)) :=
    (q.hasFDerivAt.comp (p, w) hFd.hasFDerivAt).fderiv
  set T' := (fderiv ℝ (q ∘ F) (p, w)).comp (ContinuousLinearMap.inr ℝ E W)
  have hT' : ∀ v, T' v = ⟨T v, hTR ⟨v, rfl⟩⟩ := fun v => by
    rw [show T' v = q (T v) by simp [T', hd, hTdef]]
    exact hq ⟨T v, hTR ⟨v, rfl⟩⟩
  have hker' : T'.ker = T.ker := by
    ext v
    simp [LinearMap.mem_ker, hT', Subtype.ext_iff]
  have hran : T'.range = T.range.comap R.subtype := by
    ext ⟨l, hl⟩
    simp [LinearMap.mem_range, hT', Subtype.ext_iff]
  have hcl' : IsClosed (T'.range : Set R) := by
    rw [hran]
    exact hcl.preimage continuous_subtype_val
  have hcok' : FiniteDimensional ℝ (R ⧸ T'.range) := by
    rw [hran]
    exact Module.Finite.of_injective ((T.range.comap R.subtype).mapQ T.range R.subtype le_rfl) <| by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, ← le_bot_iff, Submodule.map_le_iff_le_comap]
      exact (Submodule.ker_mkQ _).ge
  have : FiniteDimensional ℝ T'.ker := by rw [hker']; infer_instance
  have hlt : Module.finrank ℝ T'.ker < Module.finrank ℝ (R ⧸ T'.range) := by
    have h1 := Submodule.finrank_quotient_add_finrank (R.map T.range.mkQ)
    have h2 : Module.finrank ℝ (R.map T.range.mkQ) = Module.finrank ℝ (R ⧸ T'.range) := by
      rw [hran]
      refine (LinearEquiv.finrank_eq ?_).symm
      refine (Submodule.quotEquivOfEq _ _ ?_).trans
        ((T.range.mkQ.comp R.subtype).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ ?_))
      · rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      · rw [LinearMap.range_comp, Submodule.range_subtype]
    have h3 : Module.finrank ℝ ((L ⧸ T.range) ⧸ R.map T.range.mkQ) = Module.finrank ℝ (L ⧸ R) :=
      (Submodule.quotientQuotientEquivQuotient T.range R hTR).finrank_eq
    rw [hker']
    rw [h2, h3] at h1
    omega
  have hcont : ContinuousAt
      (fun z => (fderiv ℝ (q ∘ F) z).comp (ContinuousLinearMap.inr ℝ E W)) (p, w) :=
    (((q.contDiff.comp_contDiffOn hF).continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds hw)).clm_comp continuousAt_const
  have hns := hcont.eventually (eventually_not_surjective T' hcl' hlt)
  refine ⟨W, R, _, _, inferInstance, _, _, inferInstance, U, q ∘ F, w, hU, hw,
    q.contDiff.comp_contDiffOn hF, by simp [h0], inferInstance, hcl', hcok', ?_,
    fun h => absurd h hu, fun O hO => ?_⟩
  · refine eq_top_iff.2 fun ⟨l, hl⟩ _ => ?_
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit]
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1
      (show l ∈ closure (V : Set L) by rwa [← Submodule.topologicalClosure_coe])
    refine ⟨fun k => ⟨x k, V.le_topologicalClosure (hx k)⟩, fun k => ?_,
      tendsto_subtype_rng.2 hlim⟩
    obtain ⟨_, ⟨v, rfl⟩, _, ⟨a, ha, rfl⟩, hsum⟩ := Submodule.mem_sup.1 (hx k)
    have h2 : q (x k) = ⟨x k, V.le_topologicalClosure (hx k)⟩ :=
      hq ⟨x k, V.le_topologicalClosure (hx k)⟩
    show (⟨x k, V.le_topologicalClosure (hx k)⟩ : R) ∈ _
    rw [← h2, ← hsum, map_add]
    exact Submodule.add_mem_sup ⟨v, by simp [hd, hTdef]⟩ ⟨a, ha, by simp [hd, hAdef]⟩
  · obtain ⟨N, hN, hev⟩ := hsec _ (Filter.inter_mem hO hns)
    refine ⟨N, hN, hev.mono fun r hr v hv hvN => ?_⟩
    obtain ⟨w', hw', h0'⟩ := hr v hv hvN
    exact ⟨w', hw'.1, by simp [h0'], fun h => absurd h hw'.2⟩

end FarTopology.InstantonClosed
