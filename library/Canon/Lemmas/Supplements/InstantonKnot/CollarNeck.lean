/-
The neck about the tube that a collar of a surface gives in the cylinder.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Tubes
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Necks about collars

A collar of a surface in a closed three-manifold gives a tube in the cylinder.  The boundary of the
tube is the product of the surface and the circle, and the neck about it is smooth and keeps
orientations.

## Main results

* `Supplements.isOpenEmbedding_collarTube`, `Supplements.isLocalDiffeomorph_collarTube`: the
  tube.
* `Supplements.isLocalDiffeomorphAt_collarNeck`: the neck.
-/

open scoped Manifold ContDiff
open Set Topology Manifold Real
open FurtherProofs.InstantonKnot.Join (collarTube tubeNeck tubeNeck_apply)

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Linear maps near an isomorphism differ from it by a positive determinant. -/
private theorem eventually_det_pos [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (e : E ≃ₗ[ℝ] E') {D : ℝ → E →L[ℝ] E'} {t₀ : ℝ} (hD : ContinuousAt D t₀)
    (h₀ : ∀ v, D t₀ v = e v) :
    ∀ᶠ t in 𝓝 t₀, 0 < LinearMap.det ((e.symm : E' →ₗ[ℝ] E) ∘ₗ (D t : E →ₗ[ℝ] E')) := by
  let K : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : E' →ₗ[ℝ] E)
  have hK : Continuous fun L : E →L[ℝ] E' => (K.comp L).det :=
    ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.compL ℝ E E' E K).continuous
  have h1 : (e.symm : E' →ₗ[ℝ] E) ∘ₗ (D t₀ : E →ₗ[ℝ] E') = LinearMap.id :=
    LinearMap.ext fun v => (congrArg e.symm (h₀ v)).trans (e.symm_apply_apply v)
  have h2 : 0 < (K.comp (D t₀)).det := by
    change 0 < LinearMap.det ((e.symm : E' →ₗ[ℝ] E) ∘ₗ (D t₀ : E →ₗ[ℝ] E'))
    rw [h1, LinearMap.det_id]
    exact one_pos
  have h3 := ((hK.tendsto (D t₀)).comp hD).eventually (lt_mem_nhds h2)
  filter_upwards [h3] with t ht
  exact ht

/-- For a jointly `C¹` family of maps with bijective differentials at `x₀`, preserving orientation
at `x₀` is locally constant in the parameter. -/
private theorem Orientation.PreservesAt.eventually_iff [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'}
    {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f t₀) x₀) := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  let D : ℝ → E →L[ℝ] E' := fun t => mfderiv I I' (f t) x₀
  let e : ℝ → E ≃ₗ[ℝ] E' := fun t =>
    LinearEquiv.ofBijective (D t : E →ₗ[ℝ] E') (hbij t)
  have h3 := eventually_det_pos (e t₀) hD
    (fun v => congrArg (fun L : E →L[ℝ] E' => L v) hD₀)
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v : E, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t v = B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  let B : E' ≃ₗ[ℝ] E' := B'
  let C : E ≃ₗ[ℝ] E := ((e t).trans B).trans (e t₀).symm
  have hC' : (C : E →ₗ[ℝ] E) = ((e t₀).symm : E' →ₗ[ℝ] E) ∘ₗ
      ((inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t : E →L[ℝ] E') : E →ₗ[ℝ] E') :=
    LinearMap.ext fun v => congrArg (e t₀).symm (hDx v).symm
  let ox : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)) := o.toFun x₀
  have hC := (_root_.Orientation.map_eq_iff_det_pos (M := E) ox C
    (Fintype.card_fin _)).2 (by rw [hC']; exact ht3)
  have hCs := (Equiv.symm_apply_eq _).2 hC.symm
  rw [_root_.Orientation.map_symm] at hCs
  have hBs := (Equiv.symm_apply_eq _).2 hB'o.symm
  rw [_root_.Orientation.map_symm] at hBs
  constructor
  · intro h
    exact CarriesOrientation.of_conj (E := E) (E' := E') C.symm B.symm hCs hBs h
      (fun v => (e t).apply_symm_apply (B.symm (e t₀ v)))
  · intro h
    exact CarriesOrientation.of_conj (E := E) (E' := E') C B hC hB'o h
      (fun v => (e t₀).apply_symm_apply (B (e t v)))

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'}
    {x₀ : M} (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have h : IsLocallyConstant fun t => o.PreservesAt o' (f t) x₀ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
      (Orientation.PreservesAt.eventually_iff (hf s) hbij).mono fun _ h => propext h
  exact Eq.mp (h.apply_eq_of_preconnectedSpace t₀ t) h₀

end Manifold

namespace Supplements

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The product with the plane as a cylinder over the product with the line. -/
private def planeProd (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] :
    (S × ℂ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))⟯ (ℝ × (S × ℝ)) where
  toFun p := (p.2.im, p.1, p.2.re)
  invFun q := (q.2.1, ⟨q.2.2, q.1⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (Complex.imCLM.contMDiff.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk (Complex.reCLM.contMDiff.comp contMDiff_snd))
  contMDiff_invFun := (contMDiff_fst.comp contMDiff_snd).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      ((contMDiff_snd.comp contMDiff_snd).prodMk_space contMDiff_fst))

section Tube

variable {Y : Type} [TopologicalSpace Y] {u : S × ℝ → Y}

/-- The tube that a collar gives is embedded. -/
theorem isOpenEmbedding_collarTube (hu : IsOpenEmbedding u) : IsOpenEmbedding (collarTube u) :=
  (IsOpenEmbedding.id.prodMap hu).comp (planeProd S).toHomeomorph.isOpenEmbedding

/-- The tube that a collar gives is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collarTube [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (collarTube u) := fun p =>
  IsLocalDiffeomorphAt.comp _ _ ((planeProd S).isLocalDiffeomorph p)
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _) (hu _))

end Tube

variable [IsManifold (𝓡 2) ∞ S]

/-- A holomorphic map of the plane without branching, times a surface, keeps orientations. -/
private theorem preservesAt_of_analyticAt
    (o : Manifold.Orientation (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (ℝ × (S × ℝ))) {g : ℂ → ℂ}
    {p : S × ℂ} (hg : AnalyticAt ℂ g p.2) (h : deriv g p.2 ≠ 0) :
    o.PreservesAt o (planeProd S ∘ Prod.map id g ∘ (planeProd S).symm) (planeProd S p) := by
  have hc := Complex.exp_log h
  let F : ℝ → ℂ → ℂ := fun t v => v + t * (g v - v) +
    (Complex.exp (t * Complex.log (deriv g p.2)) - 1 - t * (deriv g p.2 - 1)) * (v - p.2)
  have hF : ∀ t, AnalyticAt ℂ (F t) p.2 := fun t => by fun_prop
  have hF' : ∀ t : ℝ, deriv (F t) p.2 = Complex.exp (t * Complex.log (deriv g p.2)) := by
    intro t
    have h1 : HasDerivAt (F t) _ p.2 :=
      ((hasDerivAt_id p.2).add ((hg.differentiableAt.hasDerivAt.sub
        (hasDerivAt_id p.2)).const_mul (t : ℂ))).add
        (((hasDerivAt_id p.2).sub_const p.2).const_mul
          (Complex.exp (t * Complex.log (deriv g p.2)) - 1 - t * (deriv g p.2 - 1)))
    rw [h1.deriv]
    ring
  have hl : ∀ t, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map id (F t) : S × ℂ → S × ℂ) p := fun t =>
    ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph p.1).prodMap
      (Manifold.isLocalDiffeomorphAt_of_analyticAt (hF t) (by
        rw [hF']
        exact Complex.exp_ne_zero _))
  have h0 : (planeProd S ∘ Prod.map id (F 0) ∘ (planeProd S).symm) = id := by
    have h1 : (Prod.map id (F 0) : S × ℂ → S × ℂ) = id := by
      funext q
      simp [F, Prod.map]
    rw [h1]
    exact funext (planeProd S).apply_symm_apply
  have h1 : (Prod.map id (F 1) : S × ℂ → S × ℂ) = Prod.map id g := by
    funext q
    simp [F, Prod.map, hc]
  rw [← h1]
  refine Manifold.Orientation.PreservesAt.of_family
    (f := fun t => planeProd S ∘ Prod.map id (F t) ∘ (planeProd S).symm) (t₀ := 0)
    (fun t => ?_) (fun t => ?_) ?_ 1
  · have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℂ => F q.1 q.2) (t, p.2) := by
      have h3 : ContDiffAt ℝ 1 g p.2 := hg.contDiffAt.restrict_scalars ℝ
      have h4 : ContDiffAt ℝ 1 (fun q : ℝ × ℂ => g q.2) (t, p.2) :=
        h3.comp (t, p.2) contDiffAt_snd
      have h5 : ContDiffAt ℝ 1 (fun q : ℝ × ℂ => (q.1 : ℂ)) (t, p.2) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
      have h6 : ContDiffAt ℝ 1 (fun q : ℝ × ℂ => q.2) (t, p.2) := contDiffAt_snd
      exact (h6.add (h5.mul (h4.sub h6))).add ((((h5.mul contDiffAt_const).cexp.sub
        contDiffAt_const).sub (h5.mul contDiffAt_const)).mul (h6.sub contDiffAt_const))
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℂ))) ((𝓡 2).prod 𝓘(ℝ, ℂ)) 1
        (Prod.snd : ℝ × (S × ℂ) → S × ℂ) (t, p) := contMDiffAt_snd
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℂ))) ((𝓡 2).prod 𝓘(ℝ, ℂ)) 1
        (fun q : ℝ × (S × ℂ) => Prod.map id (F q.1) q.2) (t, p) :=
      ((contMDiffAt_fst (p := p)).comp (t, p) h3).prodMk (h2.contMDiffAt.comp (t, p)
        (contMDiffAt_fst.prodMk_space ((contMDiffAt_snd (p := p)).comp (t, p) h3)))
    have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))))
        (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℂ))) 1
          fun q : ℝ × (ℝ × (S × ℝ)) => (q.1, (planeProd S).symm q.2) :=
      contMDiff_fst.prodMk (((planeProd S).symm.contMDiff.of_le (by simp)).comp contMDiff_snd)
    exact ((planeProd S).contMDiff.of_le (by simp)).contMDiffAt.comp _
      (ContMDiffAt.comp (t, planeProd S p) (g := fun q : ℝ × (S × ℂ) => Prod.map id (F q.1) q.2)
        (by simpa using h4) h5.contMDiffAt)
  · have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ∞
          (planeProd S ∘ Prod.map id (F t) ∘ (planeProd S).symm) (planeProd S p) :=
      ((planeProd S).symm.isLocalDiffeomorph _).comp _ _
        (IsLocalDiffeomorphAt.comp _ _ (by simpa using hl t) ((planeProd S).isLocalDiffeomorph _))
    exact h2.bijective_mfderiv (by simp)
  · rw [h0]
    exact Manifold.Orientation.preservesAt_id o _

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {o : Manifold.Orientation (𝓡 2) S} {oY : Manifold.Orientation (𝓡 3) Y}
  {oZ : Manifold.Orientation (𝓡 3) Z} {u : S × ℝ → Y} {q : S × ℝ → Z}

/-- **The neck about the tube of a collar** is smooth and keeps orientations. -/
theorem isLocalDiffeomorphAt_collarNeck [Nonempty S] (hu : IsOpenEmbedding u)
    (hus : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u)
    (huo : (o.prod Manifold3.realLine).Preserves oY u)
    (hq : Manifold3.IsMappingTorusMap o (Diffeomorph.refl (𝓡 2) S ∞) oZ q) {e : Z ≃ₜ S × Circle}
    (he : ∀ s t, e (q (s, t)) = (s, Circle.exp (-(2 * π * t)))) (p : ℝ × Z) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (tubeNeck (isOpenEmbedding_collarTube hu) e) p ∧
      (Manifold3.realLine.prod oZ).PreservesAt (Manifold3.realLine.prod oY)
        (tubeNeck (isOpenEmbedding_collarTube hu) e) p := by
  obtain ⟨τ, y⟩ := p
  obtain ⟨⟨s, t⟩, rfl⟩ := hq.surjective y
  let g : ℂ → ℂ := fun w => Complex.exp (-(2 * π * Complex.I) * w)
  have hg (w : ℂ) : AnalyticAt ℂ g w := by fun_prop
  have hg' (w : ℂ) : deriv g w ≠ 0 := by
    have h : HasDerivAt g (g w * (-(2 * π * Complex.I) * 1)) w :=
      ((hasDerivAt_id w).const_mul _).cexp
    rw [h.deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _) (by simp [pi_ne_zero])
  have h1 : tubeNeck (isOpenEmbedding_collarTube hu) e ∘ Prod.map id q =
      Prod.map id u ∘ planeProd S ∘ Prod.map id g ∘ (planeProd S).symm := funext fun x => by
    have h2 : (exp (2 * π * x.1) : ℝ) * (Circle.exp (-(2 * π * x.2.2)) : ℂ) =
        g ⟨x.2.2, x.1⟩ := by
      rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
      refine congrArg Complex.exp (Complex.ext ?_ ?_) <;> simp
    refine (tubeNeck_apply _ _ _).trans ?_
    rw [Prod.map_snd, he x.2.1 x.2.2]
    exact congrArg (fun z => collarTube u (x.2.1, z)) h2
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ∞
        (planeProd S ∘ Prod.map id g ∘ (planeProd S).symm) (τ, s, t) :=
    ((planeProd S).symm.isLocalDiffeomorph _).comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph _).prodMap
        (Manifold.isLocalDiffeomorphAt_of_analyticAt (hg _) (hg' _)))
          ((planeProd S).isLocalDiffeomorph _))
  have h3 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id q) (τ, s, t) :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph τ).prodMap (hq.isLocalDiffeomorph (s, t))
  have h4 (x : ℝ × (S × ℝ)) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ)))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Prod.map id u) x :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap (hus _)
  have h5 := Manifold.isLocalDiffeomorphAt_of_comp_right h3 (h1 ▸ h2.comp _ _ (h4 _))
  have h6 := Manifold.Orientation.PreservesAt.comp
    ((Manifold.Orientation.preservesAt_id _ _).prodMap (huo _) mdifferentiableAt_id
      ((hus _).mdifferentiableAt (by simp)))
      (preservesAt_of_analyticAt (Manifold3.realLine.prod (o.prod Manifold3.realLine))
        (p := (planeProd S).symm (τ, s, t)) (hg _) (hg' _)) ((h4 _).mdifferentiableAt (by simp))
          (h2.mdifferentiableAt (by simp))
  exact ⟨h5, Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id q) (w := (τ, s, t))
    ((Manifold.Orientation.preservesAt_id _ _).prodMap (hq.preserves _) mdifferentiableAt_id
      (hq.mdifferentiableAt _)) (h1 ▸ h6) (h5.mdifferentiableAt (by simp))
        (h3.mdifferentiableAt (by simp))⟩

end Supplements
