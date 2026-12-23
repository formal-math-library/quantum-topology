/-
Regularity models from equations with rows which regularity does not see.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.Residual
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Models modulo a free subspace

Let a piece be seen near a point by the zeros of a smooth equation, Fredholm in the unknown, and
let a subspace `Φ` of the values be free: a solution is regular where the range and `Φ` give
everything, and conversely at the point.  If the range, `Φ` and the derivatives in the directions
of perturbation give everything, then modulo a finite dimensional part of `Φ` the equation is a
regularity model.  Regularity need not see all rows of the equation, and the rows it does not see
need not be onto.

## Main results

* `FarTopology.InstantonClosed.eventually_surjective`: onto maps stay onto nearby.
* `FarTopology.InstantonClosed.hasRegularityModel_of_free`: the model.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **Onto maps stay onto nearby.** -/
theorem eventually_surjective (T : W →L[ℝ] L) (hT : Surjective T) :
    ∀ᶠ T' : W →L[ℝ] L in 𝓝 T, Surjective T' := by
  set R := T.nonlinearRightInverseOfSurjective (LinearMap.range_eq_top.2 hT)
  have hR : 0 < (R.nnnorm : ℝ) :=
    T.nonlinearRightInverseOfSurjective_nnnorm_pos (LinearMap.range_eq_top.2 hT)
  filter_upwards [Metric.ball_mem_nhds T (inv_pos.2 hR)] with T' hT' l
  rw [mem_ball_iff_norm] at hT'
  have happ : ApproximatesLinearOn T' T univ ‖T' - T‖₊ := fun x _ y _ => by
    rw [← map_sub, ← sub_apply]
    exact (T' - T).le_opNorm _
  have hpos : 0 < (R.nnnorm : ℝ)⁻¹ - ‖T' - T‖ := sub_pos.2 hT'
  obtain ⟨w, -, hw⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse R (b := 0)
    (ε := ‖l‖ / ((R.nnnorm : ℝ)⁻¹ - ‖T' - T‖)) (by positivity) (subset_univ _) (a := l)
    (by rw [map_zero, mem_closedBall_zero_iff, coe_nnnorm, mul_div_cancel₀ _ hpos.ne'])
  exact ⟨w, hw⟩

omit [CompleteSpace W] [CompleteSpace L] in
/-- Modulo a subspace a map is onto exactly if with it its range is everything. -/
theorem surjective_mkQL_comp_iff (T : W →L[ℝ] L) (Z : Submodule ℝ L) :
    Surjective (Z.mkQL.comp T) ↔ T.range ⊔ Z = ⊤ := by
  refine ⟨fun h => eq_top_iff.2 fun l _ => ?_, fun h y => ?_⟩
  · obtain ⟨w, hw⟩ := h (Submodule.Quotient.mk l)
    have hz : T w - l ∈ Z := (Submodule.Quotient.eq Z).1 hw
    rw [← sub_sub_cancel (T w) l]
    exact sub_mem (Submodule.mem_sup_left ⟨w, rfl⟩) (Submodule.mem_sup_right hz)
  · obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective Z y
    obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ :=
      Submodule.mem_sup.1 (h.symm ▸ Submodule.mem_top : l ∈ T.range ⊔ Z)
    exact ⟨w, (Submodule.Quotient.eq Z).2 (by simpa using Z.neg_mem hz)⟩

omit [CompleteSpace L] in
/-- A subspace which with one of finite codimension gives everything has a finite dimensional
part doing so. -/
theorem exists_finiteDimensional_le_sup_eq_top {S Φ : Submodule ℝ L}
    [FiniteDimensional ℝ (L ⧸ S)] (h : S ⊔ Φ = ⊤) :
    ∃ Z ≤ Φ, FiniteDimensional ℝ Z ∧ S ⊔ Z = ⊤ := by
  let b := Module.finBasis ℝ (L ⧸ S)
  have hlift : ∀ j, ∃ z ∈ Φ, S.mkQ z = b j := fun j => by
    obtain ⟨l, hl⟩ := S.mkQ_surjective (b j)
    obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 (h.symm ▸ Submodule.mem_top : l ∈ S ⊔ Φ)
    exact ⟨z, hz, by rwa [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hs,
      zero_add] at hl⟩
  choose z hz hzb using hlift
  refine ⟨Submodule.span ℝ (range z), Submodule.span_le.2 (range_subset_iff.2 hz),
    FiniteDimensional.span_of_finite ℝ (finite_range z), ?_⟩
  rw [← Submodule.comap_map_mkQ, Submodule.map_span, ← range_comp,
    show S.mkQ ∘ z = b from funext hzb, b.span_eq, Submodule.comap_top]

variable {E S X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-- **A model modulo free rows.**  A smooth equation, Fredholm in the unknown, whose range, free
subspace and directions give everything, which sees the nearby solutions, and whose range with the
free subspace decides regularity, gives a regularity model. -/
theorem hasRegularityModel_of_free {W L : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {piece : E → Set S} {Reg : E → S → Prop} {cls : S → X} {dirs : Set E} {p : E} {u : S}
    (Φ : Submodule ℝ L) {U : Set (E × W)} {F : E × W → L} {w : W} (hU : IsOpen U)
    (hw : (p, w) ∈ U) (hF : ContDiffOn ℝ ∞ F U) (h0 : F (p, w) = 0)
    [hker : FiniteDimensional ℝ
      ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).ker]
    (hcl : IsClosed (((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range : Set L))
    [hcok : FiniteDimensional ℝ
      (L ⧸ ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range)]
    (hfull : (((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range ⊔
      (Submodule.span ℝ dirs).map ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inl ℝ E W) :
        E →ₗ[ℝ] L)) ⊔ Φ = ⊤)
    (hreg : Reg p u →
      ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range ⊔ Φ = ⊤)
    (hsec : ∀ O ∈ 𝓝 (p, w), ∃ N ∈ 𝓝 (cls u), ∀ᶠ q in 𝓝 p, ∀ v ∈ piece q, cls v ∈ N →
      ∃ w', (q, w') ∈ O ∧ F (q, w') = 0 ∧
        (((fderiv ℝ F (q, w')).comp (ContinuousLinearMap.inr ℝ E W)).range ⊔ Φ = ⊤ → Reg q v)) :
    HasRegularityModel piece Reg cls dirs p u := by
  classical
  set T := (fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W) with hTdef
  set A := (fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inl ℝ E W) with hAdef
  set V := T.range ⊔ (Submodule.span ℝ dirs).map (A : E →ₗ[ℝ] L) with hV
  obtain ⟨Z, hZΦ, hZ, hVZ, hTZ⟩ : ∃ Z ≤ Φ, FiniteDimensional ℝ Z ∧ V ⊔ Z = ⊤ ∧
      (Reg p u → T.range ⊔ Z = ⊤) := by
    by_cases hr : Reg p u
    · obtain ⟨Z, hZΦ, hZ, h⟩ := exists_finiteDimensional_le_sup_eq_top (hreg hr)
      exact ⟨Z, hZΦ, hZ, eq_top_iff.2 (h.ge.trans (sup_le_sup_right le_sup_left Z)), fun _ => h⟩
    · have : FiniteDimensional ℝ (L ⧸ V) :=
        Module.Finite.of_surjective (Submodule.factor le_sup_left)
          (Submodule.factor_surjective le_sup_left)
      obtain ⟨Z, hZΦ, hZ, h⟩ := exists_finiteDimensional_le_sup_eq_top hfull
      exact ⟨Z, hZΦ, hZ, h, fun h' => absurd h' hr⟩
  have hZc : IsClosed (Z : Set L) := Z.closed_of_finiteDimensional
  have hFd : ∀ z ∈ U, fderiv ℝ (Z.mkQL ∘ F) z = Z.mkQL.comp (fderiv ℝ F z) := fun z hz =>
    (Z.mkQL.hasFDerivAt.comp z
      ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
  set T' := (fderiv ℝ (Z.mkQL ∘ F) (p, w)).comp (ContinuousLinearMap.inr ℝ E W) with hT'def
  have hT' : T' = Z.mkQL.comp T := by rw [hT'def, hFd _ hw]; rfl
  have hsurj : ∀ z ∈ U, Surjective
      ((fderiv ℝ (Z.mkQL ∘ F) z).comp (ContinuousLinearMap.inr ℝ E W)) →
      ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ E W)).range ⊔ Φ = ⊤ := fun z hz h => by
    rw [hFd z hz, ContinuousLinearMap.comp_assoc] at h
    exact eq_top_iff.2 (((surjective_mkQL_comp_iff _ Z).1 h).ge.trans (sup_le_sup_left hZΦ _))
  have hran : T'.range = T.range.map Z.mkQ := by
    rw [hT']
    exact LinearMap.range_comp _ _
  have hcl' : IsClosed (T'.range : Set (L ⧸ Z)) := by
    rw [hran, ← (Submodule.isQuotientMap_mkQL Z).isClosed_preimage]
    have he : Z.mkQL ⁻¹' (T.range.map Z.mkQ : Set (L ⧸ Z)) = ((T.range ⊔ Z : Submodule ℝ L) :
        Set L) := by
      rw [sup_comm, ← Submodule.comap_map_mkQ]
      rfl
    rw [he]
    exact Submodule.isClosed_mono_of_finiteDimensional_quotient hcl le_sup_left
  have hcok' : FiniteDimensional ℝ ((L ⧸ Z) ⧸ T'.range) := by
    rw [hran]
    exact Module.Finite.of_surjective
      (T.range.mapQ (T.range.map Z.mkQ) Z.mkQ (Submodule.le_comap_map _ _))
      fun y => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact ⟨Submodule.Quotient.mk l, rfl⟩
  have hker' : FiniteDimensional ℝ T'.ker := by
    have hK : Submodule.map (T : W →ₗ[ℝ] L) T'.ker ≤ Z := by
      rintro _ ⟨v, hv, rfl⟩
      have h : Submodule.Quotient.mk (T v) = (0 : L ⧸ Z) := by
        simpa [hT'] using hv
      exact (Submodule.Quotient.mk_eq_zero Z).1 h
    have : FiniteDimensional ℝ (Submodule.map (T : W →ₗ[ℝ] L) T'.ker) :=
      Submodule.finiteDimensional_of_le hK
    refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker (T : W →ₗ[ℝ] L)
      (Module.Finite.iff_fg.1 inferInstance) ?_)
    exact Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le inf_le_right)
  have hq : ContDiffOn ℝ ∞ (Z.mkQL ∘ F) U := Z.mkQL.contDiff.comp_contDiffOn hF
  refine ⟨W, L ⧸ Z, _, _, inferInstance, inferInstance, inferInstance, inferInstance, U,
    Z.mkQL ∘ F, w, hU, hw, hq, by simp [h0], hker', hcl', hcok', ?_, fun hr => ?_,
    fun O hO => ?_⟩
  · refine eq_top_iff.2 (le_trans ?_ (Submodule.le_topologicalClosure _))
    rintro y -
    obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective Z y
    obtain ⟨x, hx, z, hz, rfl⟩ :=
      Submodule.mem_sup.1 (hVZ.symm ▸ Submodule.mem_top : l ∈ V ⊔ Z)
    obtain ⟨_, ⟨v, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero Z).2 hz, add_zero,
      Submodule.Quotient.mk_add]
    exact Submodule.add_mem_sup ⟨v, by rw [hFd _ hw]; rfl⟩ ⟨a, ha, by rw [hFd _ hw]; rfl⟩
  · have hT'surj : Surjective T' := hT' ▸ (surjective_mkQL_comp_iff T Z).2 (hTZ hr)
    have hcont : ContinuousAt
        (fun z => (fderiv ℝ (Z.mkQL ∘ F) z).comp (ContinuousLinearMap.inr ℝ E W)) (p, w) :=
      ((hq.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
        (hU.mem_nhds hw)).clm_comp continuousAt_const
    obtain ⟨N, hN, hev⟩ := hsec _ (Filter.inter_mem (hU.mem_nhds hw)
      (hcont.eventually (eventually_surjective T' hT'surj)))
    refine ⟨N, hN, hev.mono fun q hq v hv hvN => ?_⟩
    obtain ⟨w', hw', -, himp⟩ := hq v hv hvN
    exact himp (hsurj _ hw'.1 hw'.2)
  · obtain ⟨N, hN, hev⟩ := hsec _ (Filter.inter_mem hO (hU.mem_nhds hw))
    refine ⟨N, hN, hev.mono fun q hq v hv hvN => ?_⟩
    obtain ⟨w', hw', h0', himp⟩ := hq v hv hvN
    exact ⟨w', hw'.1, by simp [h0'], fun h => himp (hsurj _ hw'.2 h)⟩

end FarTopology.InstantonClosed

end
