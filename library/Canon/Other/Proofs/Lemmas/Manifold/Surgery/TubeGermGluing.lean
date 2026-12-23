import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles

/-!
# Changing the tubes of a surgery

A surgery on a framed link depends on its tubes only near the cores; it may be carried along a
diffeomorphism of the manifold, and along symmetries of the solid torus which commute with the
exchange of the two circles.

## Main results

* `Canon.IsFramedSurgeryGluing.of_germ`
* `Canon.IsFramedSurgeryGluing.comp_diffeomorph`
* `Canon.IsFramedSurgeryGluing.precomp`
* `Canon.IsFramedLinkTubes.exists_diffeomorph`
-/

noncomputable section

open Topology Module Set Filter Function
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open UnknotTube (V)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N} {ι : Type*}
  {τ τ' : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

omit [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] in
/-- A diffeomorphism of the solid torus which keeps the core keeps the core circle of a tube. -/
theorem coreCircle_comp_diffeomorph (f : Circle × ℂ → M)
    (P : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ))
    (hP : ∀ q, (P q).2 = 0 ↔ q.2 = 0) : coreCircle (f ∘ P) = coreCircle f := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨(P (z, 0)).1, congrArg f (Prod.ext rfl ((hP (z, 0)).2 rfl).symm)⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨q, (hq : P q = (z, 0))⟩ := P.surjective (z, 0)
    have hq0 : q = (q.1, 0) := Prod.ext rfl ((hP q).1 (by rw [hq]))
    exact ⟨q.1, show f (P (q.1, 0)) = f (z, 0) by rw [← hq0, hq]⟩

namespace IsFramedSurgeryGluing

/-- Surgery depends on the tubes only near their cores: tubes with the same germs give the same
manifold by the same map. -/
theorem of_germ [T2Space M] (h : IsFramedSurgeryGluing o o₁ τ σ ψ) (hl : IsFramedLinkTubes o τ')
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) (heq : ∀ i q, ‖q.2‖ < δ i → τ' i q = τ i q) :
    ∃ σ', IsFramedSurgeryGluing o o₁ τ' σ' ψ := by
  classical
  have hcore : ∀ i, coreCircle (τ' i) = coreCircle (τ i) := fun i => by
    simp only [coreCircle, fun z : Circle => heq i (z, 0) (by simpa using hδ i)]
  have hU : (⋃ i, coreCircle (τ' i)) = ⋃ i, coreCircle (τ i) := by simp only [hcore]
  have hoff : ∀ i (q : Circle × ℂ), q.2 ≠ 0 → τ' i q ∈ (⋃ j, coreCircle (τ j))ᶜ :=
    fun i q hq hm => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      rw [← hcore] at hj
      by_cases hij : i = j
      · exact (hl.tube j).notMem hq (hij ▸ hj)
      · exact disjoint_left.1 (hl.disjoint hij) (mem_range_self q) (coreCircle_subset_range _ hj)
  let σ' : ι → Circle × ℂ → N := fun i q =>
    if q.2 = 0 then σ i q else ψ (τ' i (exchangeCircles q))
  have hnear : ∀ i q, ‖q.2‖ < δ i → σ' i q = σ i q := fun i q hq => by
    by_cases h0 : q.2 = 0
    · exact if_pos h0
    · rw [show σ' i q = _ from if_neg h0, heq i _ (by rwa [norm_exchangeCircles_snd]),
        h.newTube_eq i h0]
  have hloc : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ' i) := fun i q => by
    by_cases h0 : q.2 = 0
    · refine (h.newTube_isLocalDiffeomorph i q).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖q.2‖ < δ i by simpa [h0] using hδ i)] with p hp using hnear i p hp
    · refine (((isLocalDiffeomorphAt_exchangeCircles h0).comp _ _
        ((hl.tube i).isLocalDiffeomorph _)).comp _ _
        (h.isLocalDiffeomorphAt
          (hoff i _ (exchangeCircles_snd_ne_zero h0)))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds h0] with p hp using if_neg hp
  have hinj : ∀ i, Injective (σ' i) := fun i p q e => by
    by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0
    · simp only [σ', if_pos hp, if_pos hq] at e
      exact (h.newTube_isOpenEmbedding i).injective e
    · simp only [σ', if_pos hp, if_neg hq] at e
      refine absurd ?_ (h.map_notMem_core (hoff i _ (exchangeCircles_snd_ne_zero hq)) i)
      exact ⟨p.1, e ▸ congrArg (σ i) (Prod.ext rfl hp.symm)⟩
    · simp only [σ', if_neg hp, if_pos hq] at e
      refine absurd ?_ (h.map_notMem_core (hoff i _ (exchangeCircles_snd_ne_zero hp)) i)
      exact ⟨q.1, e ▸ congrArg (σ i) (Prod.ext rfl hq.symm)⟩
    · simp only [σ', if_neg hp, if_neg hq] at e
      have := (hl.tube i).isOpenEmbedding.injective (h.injOn
        (hoff i _ (exchangeCircles_snd_ne_zero hp)) (hoff i _ (exchangeCircles_snd_ne_zero hq)) e)
      rw [← exchangeCircles_exchangeCircles hp, this, exchangeCircles_exchangeCircles hq]
  have hσcore : ∀ i, coreCircle (σ' i) = coreCircle (σ i) := fun i => by
    simp only [coreCircle, σ', if_true]
  refine ⟨σ',
    { link := hl
      newTube_isOpenEmbedding := fun i =>
        IsLocalHomeomorph.isOpenEmbedding_of_injective (hloc i).isLocalHomeomorph (hinj i)
      newTube_isLocalDiffeomorph := hloc
      newTube_disjoint := fun i j hij => by simpa [hσcore] using h.newTube_disjoint hij
      contMDiffOn := by rw [hU]; exact h.contMDiffOn
      injOn := by rw [hU]; exact h.injOn
      image_compl := by rw [hU]; simp only [hσcore]; exact h.image_compl
      orientation := fun p hp => h.orientation p fun i hi => hp i ((hcore i).symm ▸ hi)
      gluing := fun i z x hx => ?_ }⟩
  rw [show σ' i _ = _ from if_neg (exchangeCircles_snd_ne_zero hx),
    exchangeCircles_exchangeCircles (p := (z, x)) hx]

/-- Surgery is carried along an orientation-preserving diffeomorphism of the manifold. -/
theorem comp_diffeomorph [T2Space M] (h : IsFramedSurgeryGluing o o₁ τ σ ψ) (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hD : IsOrientationPreserving o o D) :
    IsFramedSurgeryGluing o o₁ (fun i => D ∘ τ i) σ (ψ ∘ D.symm) := by
  have hU : (⋃ i, coreCircle (D ∘ τ i))ᶜ = D.symm ⁻¹' (⋃ i, coreCircle (τ i))ᶜ := by
    have hc : ∀ i, coreCircle (D ∘ τ i) = D '' coreCircle (τ i) := fun i => by
      simp only [coreCircle, ← range_comp]
      rfl
    ext p
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, hc, mem_image]
    exact not_congr ⟨fun ⟨i, q, hq, e⟩ => ⟨i, by rwa [← e, D.symm_apply_apply]⟩,
      fun ⟨i, hi⟩ => ⟨i, _, hi, D.apply_symm_apply p⟩⟩
  have hlink : IsFramedLinkTubes o fun i => D ∘ τ i :=
    { tube := fun i => (h.link.tube i).comp_of_subset (subset_univ _) D.injective.injOn
        (fun p _ => D.isLocalDiffeomorph p) fun p _ => hD p
      disjoint := fun i j hij => by
        show Disjoint _ _
        simp only [range_comp]
        exact (disjoint_image_iff D.injective).2 (h.link.disjoint hij)
      finite := h.link.finite }
  exact
    { link := hlink
      newTube_isOpenEmbedding := h.newTube_isOpenEmbedding
      newTube_isLocalDiffeomorph := h.newTube_isLocalDiffeomorph
      newTube_disjoint := h.newTube_disjoint
      contMDiffOn := by
        rw [hU]; exact h.contMDiffOn.comp D.symm.contMDiff.contMDiffOn fun _ hp => hp
      injOn := by
        rw [hU]; exact fun p hp q hq e => D.symm.injective (h.injOn hp hq e)
      image_compl := by
        rw [hU, image_comp, image_preimage_eq (f := ⇑D.symm) _ D.symm.surjective, h.image_compl]
      orientation := fun p hp => by
        have hp' : D.symm p ∈ (⋃ i, coreCircle (τ i))ᶜ :=
          (Set.ext_iff.1 hU p).1 fun hm => by
            obtain ⟨i, hi⟩ := mem_iUnion.1 hm
            exact hp i hi
        have hs : PreservesOrientationAt o o D.symm p := by
          have hD' : PreservesOrientationAt o o D (D.symm p) := hD _
          refine hD'.of_comp_left ?_ (D.contMDiff.mdifferentiableAt (by simp))
            (D.symm.contMDiff.mdifferentiableAt (by simp))
          exact (preservesOrientationAt_id p).congr (.of_forall D.apply_symm_apply)
        exact (h.preservesOrientationAt hp').comp hs
          ((h.contMDiffOn.contMDiffAt (h.isOpen_compl_core.mem_nhds
            hp')).mdifferentiableAt (by simp))
          (D.symm.contMDiff.mdifferentiableAt (by simp))
      gluing := fun i z x hx => by
        simp only [comp_apply, D.symm_apply_apply]
        exact h.gluing i z x hx }

/-- Surgery is unchanged when each tube is composed with a diffeomorphism of the solid torus
which keeps the core and corresponds to another one under the exchange. -/
theorem precomp (h : IsFramedSurgeryGluing o o₁ τ σ ψ)
    (S R : ι → (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ))
    (hl : IsFramedLinkTubes o fun i => τ i ∘ S i) (hS : ∀ i q, (S i q).2 = 0 ↔ q.2 = 0)
    (hR : ∀ i q, (R i q).2 = 0 ↔ q.2 = 0)
    (hSR : ∀ i q, q.2 ≠ 0 → R i (exchangeCircles q) = exchangeCircles (S i q)) :
    IsFramedSurgeryGluing o o₁ (fun i => τ i ∘ S i) (fun i => σ i ∘ R i) ψ := by
  have hc : ∀ i, coreCircle (τ i ∘ S i) = coreCircle (τ i) := fun i =>
    coreCircle_comp_diffeomorph _ _ (hS i)
  have hc' : ∀ i, coreCircle (σ i ∘ R i) = coreCircle (σ i) := fun i =>
    coreCircle_comp_diffeomorph _ _ (hR i)
  exact
    { link := hl
      newTube_isOpenEmbedding := fun i =>
        (h.newTube_isOpenEmbedding i).comp (R i).toHomeomorph.isOpenEmbedding
      newTube_isLocalDiffeomorph := fun i q =>
        ((R i).isLocalDiffeomorph q).comp _ _ (h.newTube_isLocalDiffeomorph i _)
      newTube_disjoint := fun i j hij => by simpa [hc'] using h.newTube_disjoint hij
      contMDiffOn := by simpa only [hc] using h.contMDiffOn
      injOn := by simpa only [hc] using h.injOn
      image_compl := by simpa only [hc, hc'] using h.image_compl
      orientation := fun p hp => h.orientation p fun i hi => hp i ((hc i).symm ▸ hi)
      gluing := fun i z x hx => by
        have h0 : (S i (z, x)).2 ≠ 0 := fun e => hx ((hS i _).1 e)
        show ψ (τ i (S i (z, x))) = σ i (R i (exchangeCircles (z, x)))
        rw [← Prod.mk.eta (p := S i (z, x)), h.gluing i _ _ h0, hSR i (z, x) hx, Prod.mk.eta] }

end IsFramedSurgeryGluing

/-- Reversal of the core together with a reflection of the disc. -/
def tubeReversal : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun q := (q.1⁻¹, conj q.2)
  invFun q := (q.1⁻¹, conj q.2)
  left_inv q := by simp
  right_inv q := by simp
  contMDiff_toFun :=
    contMDiff_fst.inv.prodMk (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    contMDiff_fst.inv.prodMk (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd)

/-- The half turn of the disc. -/
def discHalfTurn : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun q := (q.1, -q.2)
  invFun q := (q.1, -q.2)
  left_inv q := by simp
  right_inv q := by simp
  contMDiff_toFun := contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)

/-- The half turn along the core. -/
def coreHalfTurn : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun q := (Circle.exp Real.pi * q.1, q.2)
  invFun q := ((Circle.exp Real.pi)⁻¹ * q.1, q.2)
  left_inv q := by simp
  right_inv q := by simp
  contMDiff_toFun := (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd

theorem tubeReversal_apply (q : Circle × ℂ) : tubeReversal q = (q.1⁻¹, conj q.2) := rfl

theorem discHalfTurn_apply (q : Circle × ℂ) : discHalfTurn q = (q.1, -q.2) := rfl

theorem coreHalfTurn_apply (q : Circle × ℂ) : coreHalfTurn q = (Circle.exp Real.pi * q.1, q.2) :=
  rfl

theorem coe_exp_arg_eq_div {x : ℂ} (hx : x ≠ 0) : (Circle.exp x.arg : ℂ) = x / ‖x‖ := by
  rw [Circle.coe_exp, eq_div_iff (by simpa using hx), mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- The reversal commutes with the exchange. -/
theorem tubeReversal_exchangeCircles {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    tubeReversal (exchangeCircles q) = exchangeCircles (tubeReversal q) := by
  simp only [tubeReversal_apply, exchangeCircles, Complex.norm_conj]
  refine Prod.ext (Circle.ext ?_) ?_
  · simp only [Circle.coe_inv_eq_conj, coe_exp_arg_eq_div hq,
      coe_exp_arg_eq_div (show conj q.2 ≠ 0 by simpa using hq), map_div₀, Complex.norm_conj,
      Complex.conj_ofReal]
  · simp only [map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]

/-- The half turn of the disc becomes the half turn along the core. -/
theorem coreHalfTurn_exchangeCircles {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    coreHalfTurn (exchangeCircles q) = exchangeCircles (discHalfTurn q) := by
  simp only [coreHalfTurn_apply, discHalfTurn_apply, exchangeCircles, norm_neg]
  refine Prod.ext (Circle.ext ?_) rfl
  simp only [Circle.coe_mul, coe_exp_arg_eq_div hq, coe_exp_arg_eq_div (neg_ne_zero.2 hq),
    Circle.coe_exp, Complex.exp_pi_mul_I, norm_neg]
  ring

variable {K : Set M} {T : Circle × ℂ → M}

/-- An oriented tube composed with the reversal is one. -/
theorem IsOrientedTube.comp_tubeReversal (hT : IsOrientedTube o K T) :
    IsOrientedTube o (coreCircle (T ∘ tubeReversal)) (T ∘ tubeReversal) := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-v 0, v 1, -v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  refine hT.reparametrise tubeReversal L L.differentiable (fun v => ?_) fun v => ?_
  · simp only [tubeReversal_apply, solidTorusCoord]
    exact Prod.ext (by simp [L, Circle.exp_neg]) (Complex.ext (by simp [L]) (by simp [L]))
  · rw [L.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply]

/-- An oriented tube composed with the half turn of its disc is one. -/
theorem IsOrientedTube.comp_discHalfTurn (hT : IsOrientedTube o K T) :
    IsOrientedTube o (coreCircle (T ∘ discHalfTurn)) (T ∘ discHalfTurn) := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, -v 1, -v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  refine hT.reparametrise discHalfTurn L L.differentiable (fun v => ?_) fun v => ?_
  · simp only [discHalfTurn_apply, solidTorusCoord]
    exact Prod.ext (by simp [L]) (Complex.ext (by simp [L]) (by simp [L]))
  · rw [L.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply]

/-- Changes of the tubes of a link away from infinity extend to a diffeomorphism of the manifold
which moves only points of the tubes. -/
theorem IsFramedLinkTubes.exists_diffeomorph_supported [T2Space M] (hl : IsFramedLinkTubes o τ)
    (D : ι → (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ))
    (hD : ∀ i, ∃ R : ℝ, ∀ q : Circle × ℂ, R ≤ ‖q.2‖ → D i q = q) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsOrientationPreserving o o Φ ∧
      (∀ i q, Φ (τ i q) = τ i (D i q)) ∧ ∀ x, (∀ i, x ∉ range (τ i)) → Φ x = x := by
  classical
  have := hl.finite
  have := Fintype.ofFinite ι
  suffices key : ∀ F : Finset ι, ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsOrientationPreserving o o Φ ∧
      (∀ i q, Φ (τ i q) = if i ∈ F then τ i (D i q) else τ i q) ∧
      ∀ x, (∀ i, x ∉ range (τ i)) → Φ x = x by
    obtain ⟨Φ, hΦ, h, hfix⟩ := key Finset.univ
    exact ⟨Φ, hΦ, fun i q => by simpa using h i q, hfix⟩
  intro F
  induction F using Finset.induction with
  | empty => exact ⟨Diffeomorph.refl _ M _, isOrientationPreserving_id o,
      fun i q => by simp, fun _ _ => rfl⟩
  | @insert a F ha ih =>
    obtain ⟨Φ, hΦ, hF, hfix⟩ := ih
    obtain ⟨R, hR⟩ := hD a
    have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
    have ht := hl.tube a
    obtain ⟨Ψ, -, hΨin, -, hΨout⟩ := exists_diffeomorph_extend (I := 𝓡 3) (F := M)
      (J := (𝓡 1).prod 𝓘(ℝ, ℂ)) (P := ℝ) ht.isOpenEmbedding ht.isLocalDiffeomorph.contMDiff
      (fun p => bijective_differential (E := EuclideanSpace ℝ (Fin 1) × ℂ) (F := V)
        (ht.isLocalDiffeomorph p) (by simp))
      (g := fun _ => D a) ((D a).contMDiff.comp contMDiff_snd) (fun _ => (D a).bijective)
      (fun _ p => bijective_differential (E := EuclideanSpace ℝ (Fin 1) × ℂ)
        (F := EuclideanSpace ℝ (Fin 1) × ℂ)
        ((D a).isLocalDiffeomorph p) (by simp))
      (C := univ ×ˢ Metric.closedBall (0 : ℂ) R)
      (isCompact_univ.prod (isCompact_closedBall _ _))
      fun _ p hp => hR p (le_of_not_ge fun hle => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 hle⟩)
    have hid : ∀ x, x ∉ τ a '' (univ ×ˢ Metric.closedBall (0 : ℂ) R) →
        PreservesOrientationAt o o (Ψ 0) x := fun x hx =>
      (preservesOrientationAt_id x).congr (by
        filter_upwards [((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) R)).image
          ht.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact hΨout 0 y hy)
    have hΨ : IsOrientationPreserving o o (Ψ 0) := fun x => by
      by_cases hx : x ∈ range (τ a)
      · refine PreservesOrientationAt.of_isPreconnected (x := τ a (1, ((|R| + 1 : ℝ) : ℂ)))
          (isPreconnected_range ht.isOpenEmbedding.continuous)
          (fun y _ => (Ψ 0).contMDiff.contMDiffAt.of_le (by simp))
          (fun y _ => bijective_differential ((Ψ 0).isLocalDiffeomorph y) (by simp))
          (mem_range_self _) (hid _ ?_) hx
        rintro ⟨p, hp, e⟩
        have h2 := mem_closedBall_zero_iff.1 hp.2
        rw [ht.isOpenEmbedding.injective e, Complex.norm_real, Real.norm_eq_abs] at h2
        linarith [le_abs_self (|R| + 1), le_abs_self R]
      · exact hid x fun h => hx (image_subset_range _ _ h)
    refine ⟨Φ.trans (Ψ 0), fun x => ?_, fun i q => ?_, fun x hx => ?_⟩
    rotate_left 2
    · show Ψ 0 (Φ x) = x
      rw [hfix x hx]
      exact hΨout 0 x fun h => hx a (image_subset_range _ _ h)
    · exact PreservesOrientationAt.comp (g := Ψ 0) (f := Φ) (o' := o) (hΨ (Φ x)) (hΦ x)
        ((Ψ 0).contMDiff.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))
    · show Ψ 0 (Φ (τ i q)) = _
      rw [hF]
      by_cases hi : i = a
      · subst hi
        rw [if_neg ha, if_pos (Finset.mem_insert_self _ _), hΨin]
      · have hout : ∀ p, Ψ 0 (τ i p) = τ i p := fun p => hΨout 0 _ fun h =>
          disjoint_left.1 (hl.disjoint hi) (mem_range_self p) (image_subset_range _ _ h)
        by_cases hF' : i ∈ F <;> simp [hi, hF', hout]

/-- Diffeomorphisms of the solid torus which fix all far points act at once on all tubes of a
framed link, by one orientation-preserving diffeomorphism of the manifold. -/
theorem IsFramedLinkTubes.exists_diffeomorph [T2Space M] (hl : IsFramedLinkTubes o τ)
    (D : ι → (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ))
    (hD : ∀ i, ∃ R : ℝ, ∀ q : Circle × ℂ, R ≤ ‖q.2‖ → D i q = q) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsOrientationPreserving o o Φ ∧
      ∀ i q, Φ (τ i q) = τ i (D i q) :=
  let ⟨Φ, hΦ, h, _⟩ := hl.exists_diffeomorph_supported D hD
  ⟨Φ, hΦ, h⟩

end Canon
