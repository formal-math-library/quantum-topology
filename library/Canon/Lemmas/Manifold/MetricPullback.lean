/-
The pull-back of a Riemannian metric by a diffeomorphism and its Hodge star.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.HodgeStarOrthonormal
import Canon.Manifold.HodgeStar
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The pull-back of a Riemannian metric

A diffeomorphism `Φ : M → N` pulls a Riemannian metric of `N` back to one of `M`, for which it is
an isometry.  If it preserves the orientations the Hodge stars correspond.

## Main definitions

* `Manifold.pullbackMetric Φ g`: the metric `(v, w) ↦ g (dΦ v, dΦ w)`.

## Main results

* `Manifold.hodgeStar_pullbackMetric`: the Hodge stars correspond.

This file contains lemmas and auxiliary definitions only.
-/

open Bundle Set Module
open scoped Manifold ContDiff Topology Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Orientation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {n : ℕ} [Fact (finrank ℝ W = n)] [Fact (finrank ℝ W' = n)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The Hodge star commutes with linear isometries that carry one orientation to the other. -/
theorem hodgeStar_compContinuousLinearMap_map (o : Orientation ℝ W (Fin n)) (φ : W ≃ₗᵢ[ℝ] W')
    {o' : Orientation ℝ W' (Fin n)} (ho : Orientation.map (Fin n) φ.toLinearEquiv o = o') (l : ℕ)
    (α : W' [⋀^Fin k]→L[ℝ] V) :
    (o'.hodgeStar l α).compContinuousLinearMap (φ.toContinuousLinearEquiv : W →L[ℝ] W') =
      o.hodgeStar l (α.compContinuousLinearMap (φ.toContinuousLinearEquiv : W →L[ℝ] W')) := by
  refine Eq.symm ?_
  by_cases h : l + k = n
  · subst ho
    ext v
    simp only [Orientation.hodgeStar, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
      Orientation.iteratedCurryLeft_apply_append]
    congr 1
    have hvol : ∀ w : Fin (l + k) → W,
        (Orientation.map (Fin n) φ.toLinearEquiv o).volumeFormL h
          (fun i => φ (w i)) = o.volumeFormL h w := by
      intro w
      show (Orientation.map (Fin n) φ.toLinearEquiv o).volumeForm _ = o.volumeForm _
      rw [Orientation.volumeForm_map]
      exact congrArg o.volumeForm (funext fun i => φ.symm_apply_apply _)
    have hlift : ∀ u : Fin k → W, (o.volumeFormL h) (Fin.append u v ∘ Fin.cast (Nat.add_comm l k)) =
        ((Orientation.map (Fin n) φ.toLinearEquiv o).volumeFormL h)
          (Fin.append (φ ∘ u) (φ ∘ v) ∘ Fin.cast (Nat.add_comm l k)) := by
      intro u
      rw [← hvol]
      congr 1
      funext i
      simp only [Function.comp_apply]
      refine Fin.addCases (fun a => ?_) (fun a => ?_) (Fin.cast (Nat.add_comm l k) i) <;> simp
    simp only [hlift]
    let vol : MultilinearMap ℝ (fun _ : Fin k ⊕ Fin l => W') ℝ :=
      MultilinearMap.domDomCongr ((finCongr (Nat.add_comm l k)).trans finSumFinEquiv.symm)
        ((Orientation.map (Fin n) φ.toLinearEquiv o).volumeFormL h).toMultilinearMap
    let F : MultilinearMap ℝ (fun _ : Fin k => W') ℝ :=
      ({ toFun := fun G => G (φ ∘ v)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        MultilinearMap ℝ (fun _ : Fin l => W') ℝ →ₗ[ℝ] ℝ).compMultilinearMap vol.currySum
    have hF : ∀ u, F u = ((Orientation.map (Fin n) φ.toLinearEquiv o).volumeFormL h)
        (Fin.append u (φ ∘ v) ∘ Fin.cast (Nat.add_comm l k)) := fun u => by
      show ((Orientation.map (Fin n) φ.toLinearEquiv o).volumeFormL h)
        (Sum.elim u (φ ∘ v) ∘ ((finCongr (Nat.add_comm l k)).trans finSumFinEquiv.symm)) = _
      congr 1
      funext i
      simp only [Function.comp_apply, Equiv.trans_apply, finCongr_apply]
      refine Fin.addCases (fun a => ?_) (fun a => ?_) (Fin.cast (Nat.add_comm l k) i) <;> simp
    have key := ((stdOrthonormalBasis ℝ W).map φ).sum_smul_comp_eq (stdOrthonormalBasis ℝ W') F
      α.toAlternatingMap.toMultilinearMap
    simp only [hF] at key
    exact key
  · ext v
    simp [Orientation.hodgeStar, h]

end Orientation

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  (Φ : M ≃ₘ^∞⟮I, I'⟯ N)
  (g : ContMDiffRiemannianMetric I' ∞ E (fun x : N => TangentSpace I' x))

/-- The differential as a map of the model space. -/
private abbrev modelDeriv (x : M) : E →L[ℝ] E := mfderiv I I' Φ x

/-- The pulled back inner products, as forms on the model space. -/
private def pullbackInner (y : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (show E →L[ℝ] E →L[ℝ] ℝ from g.inner (Φ y))
    (modelDeriv Φ y) (modelDeriv Φ y)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The differential of a diffeomorphism is injective. -/
private theorem modelDeriv_injective (x : M) : Function.Injective (modelDeriv Φ x) :=
  (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective

omit [FiniteDimensional ℝ E] in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pull-back of a smooth metric is smooth. -/
private theorem contMDiff_pullbackInner :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ fun y : M =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) y
        (pullbackInner Φ g y :) := by
  intro y₀
  rw [contMDiffAt_section]
  set e' := trivializationAt E (TangentSpace I (M := M)) y₀ with he'
  set e := trivializationAt E (TangentSpace I' (M := N)) (Φ y₀) with he
  let G : N → (E →L[ℝ] E →L[ℝ] ℝ) := fun x =>
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun p : N => TangentSpace I' p →L[ℝ] TangentSpace I' p →L[ℝ] ℝ) (Φ y₀)
      ⟨x, g.inner x⟩).2
  have hG : ContMDiffAt I' 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ G (Φ y₀) :=
    (contMDiffAt_section (Φ y₀)).1 g.contMDiff.contMDiffAt
  let A : M → (E →L[ℝ] E) := inTangentCoordinates I I' id Φ (mfderiv I I' Φ) y₀
  have hφ : ContMDiffAt I I' ∞ Φ y₀ := Φ.contMDiff.contMDiffAt
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ A y₀ := hφ.mfderiv_const le_rfl
  have hF : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y => (((G (Φ y)).comp (A y)).flip.comp (A y)).flip) y₀ := by
    have hflip : ContDiff ℝ ∞ (fun B : E →L[ℝ] E →L[ℝ] ℝ => B.flip) := by
      show ContDiff ℝ ∞ ⇑(ContinuousLinearMap.flipₗᵢ ℝ E E ℝ)
      exact LinearIsometryEquiv.contDiff _
    exact hflip.contMDiff.contMDiffAt.comp y₀
      ((hflip.contMDiff.contMDiffAt.comp y₀ ((hG.comp y₀ hφ).clm_comp hA)).clm_comp hA)
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H y₀).open_source.mem_nhds (mem_chart_source H y₀),
    hφ.continuousAt.preimage_mem_nhds
      ((chartAt H' (Φ y₀)).open_source.mem_nhds (mem_chart_source H' (Φ y₀)))] with y hy hy'
  have hyb' : Φ y ∈ e.baseSet := hy'
  ext v w
  have key : ∀ z : E, e.symmL ℝ (Φ y) (A y z) = mfderiv I I' Φ y (e'.symmL ℝ y z) := fun z =>
    e.symmL_continuousLinearMapAt hyb' _
  simp [G, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hy, ← he, ← he',
    pullbackInner, ContinuousLinearMap.bilinearComp_apply]
  rw [if_pos ⟨hy', mem_univ _⟩]
  exact (congrArg₂ (fun a b => g.inner (Φ y) a b) (key v) (key w)).symm

/-- The pull-back of the metric `g` by the diffeomorphism `Φ`. -/
def pullbackMetric : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x) where
  inner x := (pullbackInner Φ g x :)
  symm x v w := g.symm (Φ x) _ _
  pos x v hv := g.pos (Φ x) _ fun h => hv (modelDeriv_injective Φ x (h.trans (map_zero _).symm))
  isVonNBounded x := by
    refine Bornology.IsVonNBounded.subset ?_ (Bornology.IsVonNBounded.image (g.isVonNBounded (Φ x))
      (Φ.mfderivToContinuousLinearEquiv (by simp) x).symm.toContinuousLinearMap)
    intro v hv
    exact ⟨mfderiv I I' Φ x v, hv, (Φ.mfderivToContinuousLinearEquiv (by simp) x).symm_apply_apply v⟩
  contMDiff := contMDiff_pullbackInner Φ g

omit [FiniteDimensional ℝ E] in
/-- The value of the pulled back metric. -/
theorem pullbackMetric_inner (x : M) (v w : TangentSpace I x) :
    (pullbackMetric Φ g).inner x v w = g.inner (Φ x) (mfderiv I I' Φ x v) (mfderiv I I' Φ x w) :=
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The Hodge stars of a metric and of its pull-back correspond under an orientation-preserving
diffeomorphism. -/
theorem hodgeStar_pullbackMetric {o : Orientation I M} {o' : Orientation I' N}
    (hΦ : o.Preserves o' Φ) (l : ℕ) (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    hodgeStar (pullbackMetric Φ g) o l (pullback I I' Φ η) =
      pullback I I' Φ (hodgeStar g o' l η) := by
  funext x
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨(pullbackMetric Φ g).toRiemannianMetric⟩
  let : RiemannianBundle (fun y : N => TangentSpace I' y) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : Fact (finrank ℝ (TangentSpace I' (Φ x)) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace I' (Φ x)) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨A, hA, hAo⟩ := hΦ x
  let φ : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I' (Φ x) :=
    A.isometryOfInner fun v w => by
      show g.inner (Φ x) (A v) (A w) = (pullbackMetric Φ g).inner x v w
      rw [hA, hA]
      rfl
  have hidx : ∀ {m : ℕ} (hm : m = m)
      (u : _root_.Orientation ℝ (TangentSpace I' (Φ x)) (Fin m)),
      _root_.Orientation.reindex ℝ _ (finCongr hm) u = u := fun hm u => by simp
  have key := Orientation.hodgeStar_compContinuousLinearMap_map (o.toFun x) φ
    (o' := o'.toFun (Φ x)) ((hidx _ _).symm.trans hAo) l (η (Φ x))
  have hφ : (φ.toContinuousLinearEquiv : TangentSpace I x →L[ℝ] TangentSpace I' (Φ x)) =
      mfderiv I I' Φ x := ContinuousLinearMap.ext hA
  rw [hφ] at key
  exact key.symm

end Manifold

end
