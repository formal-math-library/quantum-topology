/-
The manifold of regular solutions of a semilinear equation modulo phases.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.CircleSlice
import Canon.Lemmas.Analysis.ParametrisedTransversality.ScaleUpgrade
import Canon.Lemmas.SpectralFlow.RegularScale.Transversality
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Regular solutions on the scale

Near a regular solution the inclusion of a high order in order four has a smooth inverse on
solutions, so a family of regular solutions which is smooth in order four is smooth in every
order.  The regular solutions moved by the phase rotations of an operator `J`, modulo them and
a discrete group, form a manifold of one dimension less than the index, with local lifts smooth
in every order; for a nonpositive index there are none.

## Main results

* `SpectralFlow.SolvableOperator.injective_inclusion_pow`: the inclusions are injective.
* `SpectralFlow.SemilinearEquation.exists_contDiffAt_raise`: the smooth inverse.
* `SpectralFlow.SemilinearEquation.contMDiffAt_embed_of_isRegularAt`: smooth in every order.
* `SpectralFlow.SemilinearEquation.index_pos_of_invariant`: the index is positive.
* `SpectralFlow.SemilinearEquation.exists_isManifold_solutions`: the manifold.
-/

open Module Filter Topology UniformSpace Set
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- The inclusion of several orders is injective. -/
theorem SolvableOperator.injective_inclusion_pow (hT : SolvableOperator T) (n : ℕ) :
    Function.Injective (hT.inclusion ^ n : Completion S →L[ℝ] Completion S) := by
  have hinj : Function.Injective hT.inclusion := by
    refine (injective_iff_map_eq_zero hT.inclusion).mpr fun z hz => ?_
    refine Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun u => ?_
    obtain ⟨u, rfl⟩ := hT.shiftEquiv.symm.surjective u
    have hsymm : ∀ a b : Completion S, ⟪hT.inclusion a, b⟫ = ⟪a, hT.inclusion b⟫ := by
      intro a b
      induction a, b using Completion.induction_on₂ with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih a b =>
        simp only [SolvableOperator.inclusion_coe, Completion.inner_coe,
          hT.inner_shiftEquiv_symm]
    rw [← hT.inclusion_coe, ← hsymm, hz, inner_zero_left]
  induction n with
  | zero => exact fun a b h => h
  | succ n ih =>
    intro a b h
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at h
    exact ih (hinj h)

namespace SemilinearEquation

variable {hT : SolvableOperator T} (D : SemilinearEquation hT)

/-- The inclusion keeps the unknowns. -/
theorem inclusion_pow_mem_dom {m n : ℕ} (x : D.dom (m + n)) :
    (hT.inclusion ^ n) (x : Completion S) ∈ D.dom m := by
  obtain ⟨y, hy⟩ := x.2
  have h : (SolvableOperator.scaleMap (D.isScaleBounded_P (m + 1))).comp (hT.inclusion ^ n) =
      (hT.inclusion ^ n).comp (SolvableOperator.scaleMap (D.isScaleBounded_P (m + n + 1))) :=
    SolvableOperator.ext_embed (hT := hT) (m := m + n + 1) fun u => by
      have e : ∀ w, (hT.inclusion ^ n) (hT.embed (m + n + 1) w) = hT.embed (m + 1) w := fun w => by
        rw [Nat.add_right_comm m n 1, hT.inclusion_pow_embed]
      simp [SolvableOperator.scaleMap_embed, e]
  exact ⟨(hT.inclusion ^ n) y,
    (congrArg (fun f : Completion S →L[ℝ] Completion S => f y) h).trans
      (congrArg (hT.inclusion ^ n) hy)⟩

/-- **Raising the order on solutions.**  Near a regular solution a smooth map carries the
solutions in order four to themselves in order `3 + n + 1`. -/
theorem exists_contDiffAt_raise (n : ℕ) {p : S} (hp : D.P p = p)
    (hp0 : T p + D.B p p + D.src = 0) (hreg : D.IsRegularAt p) :
    ∃ g : Completion S → Completion S, ContDiffAt ℝ ∞ g (hT.embed 4 p) ∧
      ∀ᶠ y in 𝓝 (hT.embed 4 p), ∀ u, D.P u = u → T u + D.B u u + D.src = 0 →
        hT.embed 4 u = y → g y = hT.embed (3 + n + 1) u := by
  have hm : 3 ≤ 3 + n := Nat.le_add_right 3 n
  have : CompleteSpace (D.dom 3) := (SolvableOperator.isClosed_part _ D.apply_P).completeSpace_coe
  have : CompleteSpace (D.cod 3) := (SolvableOperator.isClosed_part _ D.apply_Q).completeSpace_coe
  have : CompleteSpace (D.dom (3 + n)) :=
    (SolvableOperator.isClosed_part _ D.apply_P).completeSpace_coe
  have : CompleteSpace (D.cod (3 + n)) :=
    (SolvableOperator.isClosed_part _ D.apply_Q).completeSpace_coe
  set ι : D.dom (3 + n) →L[ℝ] D.dom 3 :=
    ((hT.inclusion ^ n).comp (D.dom (3 + n)).subtypeL).codRestrict _ D.inclusion_pow_mem_dom
  have hι : Function.Injective ι := fun a b h =>
    Subtype.ext (hT.injective_inclusion_pow n (congrArg Subtype.val h))
  have hemb : ∀ u, (hT.inclusion ^ n) (hT.embed (3 + n + 1) u) = hT.embed 4 u := fun u => by
    rw [Nat.add_right_comm 3 n 1, hT.inclusion_pow_embed]
  have hιe : ∀ u (hu : D.P u = u), ι ⟨hT.embed (3 + n + 1) u,
      SolvableOperator.embed_mem_part _ hu⟩ =
        ⟨hT.embed 4 u, SolvableOperator.embed_mem_part _ hu⟩ := fun u _ => Subtype.ext (hemb u)
  set x' : D.dom (3 + n) := ⟨hT.embed (3 + n + 1) p, SolvableOperator.embed_mem_part _ hp⟩
  set x : D.dom 3 := ⟨hT.embed 4 p, SolvableOperator.embed_mem_part _ hp⟩
  have hx : ι x' = x := hιe p hp
  have hd : fderiv ℝ (D.eqMap le_rfl) (ι x') = D.eqDeriv le_rfl x := by
    rw [hx]
    exact (D.hasFDerivAt_eqMap le_rfl x).fderiv
  have hd' : fderiv ℝ (D.eqMap hm) x' = D.eqDeriv hm x' := (D.hasFDerivAt_eqMap hm x').fderiv
  have hfred := D.isFredholm_eqDeriv le_rfl x
  have : FiniteDimensional ℝ (fderiv ℝ (D.eqMap le_rfl) (ι x')).ker := by
    rw [hd]
    exact hfred.finite_ker
  obtain ⟨g, hg, -, hgz⟩ := ParametrisedTransversality.exists_contDiffAt_inverse ι hι
    (D.contDiff_eqMap hm).contDiffAt (D.contDiff_eqMap le_rfl).contDiffAt (x' := x')
    (fun y hy => by
      obtain ⟨u, hu, huy, hu0⟩ := D.exists_embed_of_eqMap_eq_zero hm hy
      obtain rfl : (⟨hT.embed (3 + n + 1) u, SolvableOperator.embed_mem_part _ hu⟩ :
        D.dom (3 + n)) = y := Subtype.ext huy
      rw [hιe u hu]
      exact Subtype.ext ((D.coe_eqMap_embed le_rfl u hu).trans (by rw [hu0, map_zero]; rfl)))
    (by rw [hd']; exact (D.surjective_iff_isRegularAt hm hp rfl).2 hreg)
    (by rw [hd]; exact (D.surjective_iff_isRegularAt le_rfl hp rfl).2 hreg)
    (fun v hv => by
      rw [hd'] at hv
      obtain ⟨w, hw, hwv, hw0⟩ := D.exists_embed_of_eqDeriv_eq_zero hm hp hv
      obtain rfl : (⟨hT.embed (3 + n + 1) w, SolvableOperator.embed_mem_part _ hw⟩ :
        D.dom (3 + n)) = v := Subtype.ext hwv
      rw [hd, hιe w hw]
      exact Subtype.ext ((D.coe_eqDeriv_embed le_rfl hp hw).trans (by rw [hw0, map_zero]; rfl)))
    (fun v hv => by
      rw [hd] at hv
      obtain ⟨w, hw, hwv, hw0⟩ := D.exists_embed_of_eqDeriv_eq_zero le_rfl hp hv
      refine ⟨⟨hT.embed (3 + n + 1) w, SolvableOperator.embed_mem_part _ hw⟩, ?_,
        (hιe w hw).trans (Subtype.ext hwv)⟩
      rw [hd']
      exact Subtype.ext ((D.coe_eqDeriv_embed hm hp hw).trans (by rw [hw0, map_zero]; rfl)))
    (Subtype.ext ((D.coe_eqMap_embed hm p hp).trans (by rw [hp0, map_zero]; rfl)))
  rw [hx] at hg hgz
  set R : Completion S →L[ℝ] D.dom 3 :=
    (SolvableOperator.scaleMap (D.isScaleBounded_P (3 + 1))).rangeRestrict
  have hR : ∀ u (hu : D.P u = u), R (hT.embed 4 u) =
      ⟨hT.embed 4 u, SolvableOperator.embed_mem_part _ hu⟩ := fun u hu =>
    Subtype.ext ((SolvableOperator.scaleMap_embed (D.isScaleBounded_P (3 + 1)) u).trans
      (congrArg _ hu))
  refine ⟨fun y => (g (R y) : Completion S), ?_, ?_⟩
  · refine (D.dom (3 + n)).subtypeL.contDiff.contDiffAt.comp _
      (ContDiffAt.comp _ ?_ R.contDiff.contDiffAt)
    rw [hR p hp]
    exact hg
  · have hRy : Tendsto R (𝓝 (hT.embed 4 p)) (𝓝 x) := by
      have h := R.continuous.tendsto (hT.embed 4 p)
      rwa [hR p hp] at h
    filter_upwards [hRy.eventually hgz] with y hy u hu hu0 huy
    subst huy
    rw [hR u hu] at hy ⊢
    obtain ⟨h1, -⟩ := hy (Subtype.ext ((D.coe_eqMap_embed le_rfl u hu).trans
      (by rw [hu0, map_zero]; rfl)))
    exact congrArg Subtype.val (hι (h1.trans (hιe u hu).symm))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- **Smooth in every order.**  A family of solutions smooth in order four is smooth in every
order near a regular one. -/
theorem contMDiffAt_embed_of_isRegularAt {σ : N → S} {v : N}
    (hσ : ∀ᶠ w in 𝓝 v, D.P (σ w) = σ w ∧ T (σ w) + D.B (σ w) (σ w) + D.src = 0)
    (hreg : D.IsRegularAt (σ v))
    (h4 : ContMDiffAt I 𝓘(ℝ, Completion S) ∞ (fun w => hT.embed 4 (σ w)) v) (k : ℕ) :
    ContMDiffAt I 𝓘(ℝ, Completion S) ∞ (fun w => hT.embed k (σ w)) v := by
  obtain ⟨hp, hp0⟩ := hσ.self_of_nhds
  obtain ⟨g, hg, hgz⟩ := D.exists_contDiffAt_raise k hp hp0 hreg
  have hup : ContMDiffAt I 𝓘(ℝ, Completion S) ∞ (fun w => hT.embed (3 + k + 1) (σ w)) v := by
    refine (ContDiffAt.comp_contMDiffAt (f := fun w => hT.embed 4 (σ w)) hg
      h4).congr_of_eventuallyEq ?_
    filter_upwards [hσ, (h4.continuousAt.tendsto).eventually hgz] with w hw hw'
    exact (hw' (σ w) hw.1 hw.2 rfl).symm
  refine ((hT.inclusion ^ 4).contDiff.contDiffAt.comp_contMDiffAt hup).congr_of_eventuallyEq
    (.of_forall fun w => ?_)
  show hT.embed k (σ w) = (hT.inclusion ^ 4) (hT.embed (3 + k + 1) (σ w))
  rw [show 3 + k + 1 = k + 4 by omega, hT.inclusion_pow_embed]

/-- **The index is positive** at a regular solution moved by the rotations. -/
theorem index_pos_of_invariant (J : D.dom 3 →L[ℝ] D.dom 3) {x : D.dom 3} (hx : J x ≠ 0)
    (hrot : ∀ c : ℂ, ‖c‖ = 1 → D.eqMap le_rfl (ParametrisedTransversality.rotatePhase J c x) = 0)
    (hsurj : Function.Surjective (D.eqDeriv le_rfl x)) :
    (0 : ℤ) < (finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.P) : ℤ) -
      finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.Q) := by
  have hd : fderiv ℝ (D.eqMap le_rfl) x = D.eqDeriv le_rfl x :=
    (D.hasFDerivAt_eqMap le_rfl x).fderiv
  have : FiniteDimensional ℝ (fderiv ℝ (D.eqMap le_rfl) x).ker := by
    rw [hd]
    exact (D.isFredholm_eqDeriv le_rfl x).finite_ker
  have h := ParametrisedTransversality.finrank_ker_pos_of_invariant
    ((D.hasFDerivAt_eqMap le_rfl x).differentiableAt) hrot hx
  rw [← D.index_eqDeriv le_rfl x,
    LinearMap.index_of_surjective (f := (D.eqDeriv le_rfl x).toLinearMap) hsurj, ← hd]
  exact_mod_cast h

/-- **The manifold of regular solutions.**  Let rotations by `J` keep the solutions, let all
solutions moved by them be regular and let the index be `n + 1`.  If `q` is open and onto `M` and
its fibres are, locally, the orbits, with smooth maps between points of one fibre, `M` is a
smooth manifold of dimension `n` with local lifts smooth in every order, to which families of
solutions smooth in order four map smoothly. -/
theorem exists_isManifold_solutions {M : Type*} [TopologicalSpace M]
    (J : D.dom 3 →L[ℝ] D.dom 3) (hJ : ∀ x, J (J (J x)) = -J x) {n : ℕ}
    (hindex : (finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.P) : ℤ) -
      finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.Q) = n + 1)
    (hrot : ∀ x, J x ≠ 0 → D.eqMap le_rfl x = 0 → ∀ c : ℂ, ‖c‖ = 1 →
      J (ParametrisedTransversality.rotatePhase J c x) ≠ 0 ∧
        D.eqMap le_rfl (ParametrisedTransversality.rotatePhase J c x) = 0)
    (hreg : ∀ x, J x ≠ 0 → D.eqMap le_rfl x = 0 → Function.Surjective (D.eqDeriv le_rfl x))
    (q : {x // J x ≠ 0 ∧ D.eqMap le_rfl x = 0} → M) (hq : IsOpenQuotientMap q)
    (hfib : ∀ x : {x // J x ≠ 0 ∧ D.eqMap le_rfl x = 0}, ∃ W : Set (D.dom 3),
      IsOpen W ∧ x.1 ∈ W ∧
      (∀ y : {x // J x ≠ 0 ∧ D.eqMap le_rfl x = 0}, y.1 ∈ W → ∀ c : ℂ, ‖c‖ = 1 →
        ParametrisedTransversality.rotatePhase J c y.1 ∈ W) ∧
      ∀ y z : {x // J x ≠ 0 ∧ D.eqMap le_rfl x = 0}, y.1 ∈ W → z.1 ∈ W →
        (q y = q z ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ z.1 = ParametrisedTransversality.rotatePhase J c y.1))
    (hdeck : ∀ y z, q y = q z → ∃ F : D.dom 3 → D.dom 3, ContDiffAt ℝ ∞ F y.1 ∧ F y.1 = z.1 ∧
      ∀ᶠ w : {x // J x ≠ 0 ∧ D.eqMap le_rfl x = 0} in 𝓝 y,
        ∃ h : J (F w.1) ≠ 0 ∧ D.eqMap le_rfl (F w.1) = 0, q ⟨F w.1, h⟩ = q w) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M ∧
      (∀ u : M, ∃ (W : Set M) (σ : M → S), IsOpen W ∧ u ∈ W ∧
        (∀ k, ContMDiffOn (𝓡 n) 𝓘(ℝ, Completion S) ∞ (fun w => hT.embed k (σ w)) W) ∧
        ∀ w ∈ W, D.P (σ w) = σ w ∧ ∃ (x : {x // J x ≠ 0 ∧ D.eqMap le_rfl x = 0}),
          hT.embed 4 (σ w) = (x.1 : Completion S) ∧ q x = w) ∧
      ∀ (k : ℕ) (V : Set (EuclideanSpace ℝ (Fin k))) (c : EuclideanSpace ℝ (Fin k) → D.dom 3)
        (f : EuclideanSpace ℝ (Fin k) → M), IsOpen V → ContDiffOn ℝ ∞ c V →
        (∀ p ∈ V, ∃ h, q ⟨c p, h⟩ = f p) → ContMDiffOn (𝓡 k) (𝓡 n) ∞ f V := by
  classical
  have : CompleteSpace (D.dom 3) := (SolvableOperator.isClosed_part _ D.apply_P).completeSpace_coe
  have : CompleteSpace (D.cod 3) := (SolvableOperator.isClosed_part _ D.apply_Q).completeSpace_coe
  have hd : ∀ x, fderiv ℝ (D.eqMap le_rfl) x = D.eqDeriv le_rfl x := fun x =>
    (D.hasFDerivAt_eqMap le_rfl x).fderiv
  refine (ParametrisedTransversality.exists_isManifold_phaseQuotient hJ (U := {x | J x ≠ 0})
    (isOpen_ne_fun J.continuous continuous_const) (D.contDiff_eqMap le_rfl).contDiffOn
    (fun x hx => hx) hrot (fun x hx h0 => by rw [hd]; exact hreg x hx h0)
    (fun x _ _ => by rw [hd]; exact (D.isFredholm_eqDeriv le_rfl x).finite_ker)
    (fun x hx h0 => ?_) q hq hfib hdeck).imp fun cs ⟨hman, hlift, hfam⟩ => ⟨hman, ?_, hfam⟩
  · have h := D.index_eqDeriv le_rfl x
    rw [LinearMap.index_of_surjective (f := (D.eqDeriv le_rfl x).toLinearMap) (hreg x hx h0),
      hindex] at h
    rw [hd]
    exact_mod_cast h
  intro u
  obtain ⟨W, σ, hWo, huW, hσ, hσq⟩ := hlift u
  have hsol : ∀ w ∈ W, ∃ p, D.P p = p ∧ hT.embed 4 p = (σ w : Completion S) ∧
      T p + D.B p p + D.src = 0 := fun w hw =>
    D.exists_embed_of_eqMap_eq_zero le_rfl (hσq w hw).1.2
  choose! τ hτP hτ hτ0 using hsol
  refine ⟨W, τ, hWo, huW, fun k w hw => ContMDiffAt.contMDiffWithinAt ?_, fun w hw =>
    ⟨hτP w hw, ⟨σ w, (hσq w hw).1⟩, hτ w hw, (hσq w hw).2⟩⟩
  have hev : ∀ᶠ w' in 𝓝 w, w' ∈ W := hWo.mem_nhds hw
  refine D.contMDiffAt_embed_of_isRegularAt (hev.mono fun w' hw' => ⟨hτP w' hw', hτ0 w' hw'⟩)
    ((D.surjective_iff_isRegularAt le_rfl (hτP w hw) (x := σ w) (hτ w hw)).1
      (hreg _ (hσq w hw).1.1 (hσq w hw).1.2)) ?_ k
  exact ((D.dom 3).subtypeL.contDiff.contDiffAt.comp_contMDiffAt
    ((hσ w hw).contMDiffAt (hWo.mem_nhds hw))).congr_of_eventuallyEq
      (hev.mono fun w' hw' => hτ w' hw')

end SemilinearEquation

end SpectralFlow
