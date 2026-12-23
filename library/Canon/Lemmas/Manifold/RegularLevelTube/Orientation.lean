/-
The orientation of the core of a tube.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Orientations of cores of tubes

An orientation of a product `M × N` restricts, beside a given orientation of `M`, to an
orientation of `N`.  Hence, if a product of a cube with `K` is mapped by a local diffeomorphism
to an oriented manifold, `K` has an orientation for which the map preserves orientation, the
cube being oriented in a given way.

## Main results

* `Manifold.Orientation.exists_eq_prod_right`: the orientation of the second factor.
* `Manifold.Orientation.exists_preservesAt_cube_prod`: the orientation of the core of a tube.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace Manifold

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- On a slice `{x₀} × N` an orientation of a product is the product of a given orientation of
the first factor and one of the second. -/
theorem Orientation.exists_eq_prod_right (o₁ : Orientation I₁ M) (x₀ : M)
    (P : Orientation (I₁.prod J) (M × N)) :
    ∃ R : Orientation J N, ∀ y, P.toFun (x₀, y) = (o₁.prod R).toFun (x₀, y) := by
  let w₁ : _root_.Orientation ℝ E₁ (Fin (finrank ℝ E₁)) := o₁.toFun x₀
  let Pw : N → _root_.Orientation ℝ (E₁ × F) (Fin (finrank ℝ (E₁ × F))) := fun y => P.toFun (x₀, y)
  have hex : ∀ y, ∃ r : _root_.Orientation ℝ F (Fin (finrank ℝ F)),
      _root_.Orientation.prod w₁ r = Pw y := fun y => by
    rcases _root_.Orientation.eq_or_eq_neg (Pw y)
      (_root_.Orientation.prod w₁ (finBasis ℝ F).orientation) (Fintype.card_fin _) with h | h
    · exact ⟨_, h.symm⟩
    · exact ⟨-(finBasis ℝ F).orientation, (_root_.Orientation.prod_neg_right _ _).trans h.symm⟩
  choose r hr using hex
  have hcancel : ∀ r r' : _root_.Orientation ℝ F (Fin (finrank ℝ F)),
      _root_.Orientation.prod w₁ r = _root_.Orientation.prod w₁ r' → r = r' := fun r r' h => by
    rcases _root_.Orientation.eq_or_eq_neg r r' (Fintype.card_fin _) with e | e
    · exact e
    · rw [e, _root_.Orientation.prod_neg_right] at h
      exact absurd h.symm (Module.Ray.ne_neg_self _)
  refine ⟨{ toFun := r, locally_const := fun y₀ => ?_ }, fun y => (hr y).symm⟩
  have hc : Filter.Tendsto (fun y : N => (x₀, y)) (𝓝 y₀) (𝓝 (x₀, y₀)) :=
    (continuous_const.prodMk continuous_id).tendsto y₀
  filter_upwards [hc.eventually (P.locally_const (x₀, y₀)),
    extChartAt_source_mem_nhds (I := J) y₀] with y hy hys
  obtain ⟨A, hA, hAo⟩ := hy
  have hys' : y ∈ (chartAt G y₀).source := by rwa [extChartAt_source] at hys
  let A' : F ≃ₗ[ℝ] F := tangentCoordChangeEquiv (I := J) hys'
  let A₀ : (E₁ × F) ≃ₗ[ℝ] (E₁ × F) := A
  have hAA : A₀ = (LinearEquiv.refl ℝ E₁).prodCongr A' := by
    refine LinearEquiv.ext fun v => ?_
    have key := tangentCoordChange_prod (I := I₁) (J := J) (p := (x₀, y)) (q := (x₀, y₀))
      (z := (x₀, y))
      ⟨mem_extChartAt_source (I := I₁) x₀, mem_extChartAt_source (I := I₁) x₀⟩
      ⟨mem_extChartAt_source (I := J) y, hys⟩
    refine ((hA v).trans (congrArg (fun L : E₁ × F →L[ℝ] E₁ × F => L v) key) :).trans ?_
    exact Prod.ext (tangentCoordChange_self (I := I₁) (mem_extChartAt_source x₀)) rfl
  refine ⟨tangentCoordChangeEquiv (I := J) hys', fun v => rfl, ?_⟩
  refine hcancel _ _ ?_
  have h1 : _root_.Orientation.map (Fin (finrank ℝ (E₁ × F))) A₀ (Pw y) = Pw y₀ := hAo
  rw [hAA, ← hr y, ← hr y₀, _root_.Orientation.map_prodCongr_prod,
    _root_.Orientation.map_refl] at h1
  exact h1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {G₂ : Type} [TopologicalSpace G₂] {J₂ : ModelWithCorners ℝ F₂ G₂}
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace G₂ N₂] [IsManifold J₂ 1 N₂]

/-- A scaled smooth map of `ℝʲ` into the cube of half-width `δ` which fixes the origin and has
bijective differential everywhere. -/
theorem exists_squash_cube (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ sq : (Fin j → ℝ) → Fin j → ℝ, ContDiff ℝ ∞ sq ∧ sq 0 = 0 ∧ (∀ w l, |sq w l| < δ) ∧
      Injective sq ∧ ∀ w, Bijective (fderiv ℝ sq w) := by
  let e : (Fin j → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin j) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin j => ℝ).symm
  let u := OpenPartialHomeomorph.univUnitBall (E := EuclideanSpace ℝ (Fin j))
  let sq : (Fin j → ℝ) → Fin j → ℝ := fun w => δ • e.symm (u (e w))
  have hu : ∀ v, u v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin j)) 1 := fun v =>
    u.map_source (mem_univ v)
  have hs : ContDiff ℝ ∞ sq :=
    (e.symm.contDiff.comp (OpenPartialHomeomorph.contDiff_univUnitBall.comp e.contDiff)).const_smul δ
  refine ⟨sq, hs, ?_, fun w l => ?_, fun w w' h => ?_, fun w => ?_⟩
  · simp [sq, u, OpenPartialHomeomorph.univUnitBall_apply_zero]
  · have h1 : |(u (e w)) l| < 1 :=
      (PiLp.norm_apply_le (u (e w)) l).trans_lt (mem_ball_zero_iff.1 (hu _))
    show |δ * (u (e w)) l| < δ
    rw [abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ h1
  · exact e.injective (u.injOn (mem_univ _) (mem_univ _)
      (e.symm.injective (smul_right_injective _ hδ.ne' h)))
  · let rev : (Fin j → ℝ) → Fin j → ℝ := fun v => e.symm (u.symm (δ⁻¹ • e v))
    have hrev : ∀ v, rev (sq v) = v := fun v => by
      simp only [rev, sq, map_smul, e.apply_symm_apply, smul_smul, inv_mul_cancel₀ hδ.ne',
        one_smul, u.left_inv (mem_univ _), e.symm_apply_apply]
    have hmem : δ⁻¹ • e (sq w) ∈ u.target := by
      simp only [sq, map_smul, e.apply_symm_apply, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      exact u.map_source (mem_univ _)
    have hg : DifferentiableAt ℝ (fun v => δ⁻¹ • e v) (sq w) :=
      e.differentiableAt.const_smul δ⁻¹
    have hu' : DifferentiableAt ℝ u.symm (δ⁻¹ • e (sq w)) :=
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
        (u.open_target.mem_nhds hmem)).differentiableAt one_ne_zero
    have hrd : DifferentiableAt ℝ rev (sq w) :=
      e.symm.differentiableAt.comp (sq w) (hu'.comp (sq w) hg)
    have h1 : fderiv ℝ (rev ∘ sq) w = (fderiv ℝ rev (sq w)).comp (fderiv ℝ sq w) :=
      fderiv_comp w hrd ((hs.differentiable (by simp)) w)
    rw [show rev ∘ sq = id from funext hrev, fderiv_id] at h1
    have hinj : Injective (fderiv ℝ sq w) := fun a b hab => by
      have ha : a = fderiv ℝ rev (sq w) (fderiv ℝ sq w a) := congrArg (fun L : (Fin j → ℝ) →L[ℝ]
        Fin j → ℝ => L a) h1
      have hb : b = fderiv ℝ rev (sq w) (fderiv ℝ sq w b) := congrArg (fun L : (Fin j → ℝ) →L[ℝ]
        Fin j → ℝ => L b) h1
      rw [ha, hb, hab]
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **The orientation of the core of a tube.**  A map of a product of a cube with a manifold `N`
which is a local diffeomorphism on the product preserves orientation for a given orientation of
the cube and one of `N`. -/
theorem Orientation.exists_preservesAt_cube_prod [LocallyConnectedSpace N₂] {j : ℕ}
    (o : Orientation I M') (w₁ : Orientation 𝓘(ℝ, Fin j → ℝ) (Fin j → ℝ))
    {T : (Fin j → ℝ) × N₂ → M'} {δ : ℝ} (hδ : 0 < δ)
    (hT : ∀ q, (∀ l, |q.1 l| < δ) → IsLocalDiffeomorphAt (𝓘(ℝ, Fin j → ℝ).prod J₂) I ∞ T q) :
    ∃ R : Orientation J₂ N₂, ∀ q, (∀ l, |q.1 l| < δ) → (w₁.prod R).PreservesAt o T q := by
  obtain ⟨sq, hsq, hsq0, hsqδ, -, hsq'⟩ := exists_squash_cube j hδ
  let S : (Fin j → ℝ) × N₂ → M' := fun q => T (sq q.1, q.2)
  have hsqd : ∀ w, MDifferentiableAt 𝓘(ℝ, Fin j → ℝ) 𝓘(ℝ, Fin j → ℝ) sq w := fun w =>
    mdifferentiableAt_iff_differentiableAt.2 ((hsq.differentiable (by simp)) w)
  have hbij : ∀ q, Bijective (mfderiv (𝓘(ℝ, Fin j → ℝ).prod J₂) I S q) := fun q => by
    have hTq := hT (sq q.1, q.2) fun l => hsqδ q.1 l
    rw [show S = T ∘ Prod.map sq id from rfl, mfderiv_comp q
      (hTq.mdifferentiableAt (by simp)) ((hsqd q.1).prodMap mdifferentiableAt_id)]
    refine (hTq.bijective_mfderiv (by simp)).comp ?_
    rw [mfderiv_prodMap (hsqd q.1) mdifferentiableAt_id, mfderiv_eq_fderiv, mfderiv_id]
    exact (hsq' q.1).prodMap bijective_id
  have hS : ContMDiff (𝓘(ℝ, Fin j → ℝ).prod J₂) I 1 S := fun q =>
    (((hT (sq q.1, q.2) fun l => hsqδ q.1 l).contMDiffAt).of_le (by simp)).comp q
      (((hsq.of_le (by simp)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd q)
  obtain ⟨R₀, hR₀⟩ := Orientation.exists_eq_prod_right w₁ 0 (o.comap S hS hbij)
  have h0 : ∀ (l : Fin j), |(0 : Fin j → ℝ) l| < δ := fun l => by simpa using hδ
  have hR₀' : ∀ y, (w₁.prod R₀).PreservesAt o S (0, y) := fun y => by
    obtain ⟨A, hA, hAo⟩ := Orientation.preserves_comap o S hS hbij (0, y)
    refine ⟨A, hA, ?_⟩
    rw [← hR₀ y]
    exact hAo
  have hsq_id : ∀ y : N₂, MDifferentiableAt (𝓘(ℝ, Fin j → ℝ).prod J₂) (𝓘(ℝ, Fin j → ℝ).prod J₂)
      (Prod.map sq id) ((0 : Fin j → ℝ), y) := fun y => (hsqd 0).prodMap mdifferentiableAt_id
  -- an orientation preserved by the squashing of the cube is preserved by the tube
  have aux : ∀ (R : Orientation J₂ N₂) (y : N₂),
      (w₁.prod R₀).PreservesAt (w₁.prod R) (Prod.map sq id) (0, y) →
        (w₁.prod R).PreservesAt o T (0, y) := fun R y h => by
    have h2 := Orientation.PreservesAt.of_comp_right h (ψ := T) (o'' := o) (hR₀' y)
      (by rw [Prod.map_apply, hsq0]
          exact (hT (0, y) h0).mdifferentiableAt (by simp)) (hsq_id y)
    rwa [Prod.map_apply, hsq0, id] at h2
  obtain ⟨R, hR⟩ : ∃ R : Orientation J₂ N₂, ∀ y, (w₁.prod R).PreservesAt o T (0, y) := by
    rcases Orientation.preservesAt_or_neg w₁ w₁ (f := sq) (x := 0)
      (by rw [mfderiv_eq_fderiv]; exact hsq' 0) with h | h
    · exact ⟨R₀, fun y => aux R₀ y
        (h.prodMap (Orientation.preservesAt_id R₀ y) (hsqd 0) mdifferentiableAt_id)⟩
    · refine ⟨-R₀, fun y => aux (-R₀) y ?_⟩
      have h2 := h.prodMap (Orientation.preservesAt_id R₀ y) (p := (0, y)) (hsqd 0)
        mdifferentiableAt_id
      rwa [Orientation.neg_prod, ← Orientation.prod_neg] at h2
  refine ⟨R, fun q hq => ?_⟩
  let U : Set ((Fin j → ℝ) × N₂) := {w | ∀ l, |w l| < δ} ×ˢ connectedComponent q.2
  have hU : IsOpen U := IsOpen.prod
    (by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun l =>
        isOpen_lt (continuous_apply l).abs continuous_const) isOpen_connectedComponent
  have hcube : IsPreconnected {w : Fin j → ℝ | ∀ l, |w l| < δ} := by
    refine Convex.isPreconnected ?_
    have : {w : Fin j → ℝ | ∀ l, |w l| < δ} = pi univ fun _ => Ioo (-δ) δ := by
      ext w
      simp [abs_lt]
    rw [this]
    exact convex_pi fun _ _ => convex_Ioo _ _
  exact Orientation.carriesOrientation_mfderiv_of_isPreconnected hU
    (hcube.prod isPreconnected_connectedComponent)
    (fun p hp => ((hT p hp.1).contMDiffAt.of_le (by simp)).contMDiffWithinAt)
    (fun p hp => (hT p hp.1).bijective_mfderiv (by simp))
    (x₀ := (0, q.2)) ⟨h0, mem_connectedComponent⟩ (hR q.2) ⟨hq, mem_connectedComponent⟩

end Manifold
