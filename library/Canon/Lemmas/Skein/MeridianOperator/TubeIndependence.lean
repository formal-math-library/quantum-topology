/-
The action along the collar of a zero-framed tube of a knot of the 3-sphere does not depend on the
tube.
-/
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.CollarActionLevel
import Canon.Lemmas.Skein.MeridianOperator.CoreFamilySmall
import Canon.Lemmas.Skein.MeridianOperator.TubeOrientation
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Independence of the zero-framed tube

Two tubes of a knot of the 3-sphere are joined, near the knot, by three core families: a radial
shrinking, the straightening of the change of coordinates and a deformation of frames
(`Knot.Tube.exists_isCoreFamily_change`).  Along a core family the tube collars move through end
collars for one orientation, high parts of which stay off a given framed link, so the action of
the skein algebra of the torus does not change, and neither does the vanishing of the class of
the parallel.  At the end of the families the tubes differ by a twist and possibly a reflection;
zero framing excludes the twist and the orientation excludes the reflection.

## Main results

* `Skein.exists_collarAction_eq_of_isCoreFamily`: invariance along a core family.
* `Skein.collarAction_eq_of_isZeroFramed`: independence of the tube.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  let D : ℝ → E →L[ℝ] E' := fun s => mfderiv I I' (f s) x₀
  let e : ℝ → E ≃ₗ[ℝ] E' := fun s => LinearEquiv.ofBijective (D s : E →ₗ[ℝ] E') (hbij s)
  have : FiniteDimensional ℝ E' := Module.Finite.equiv (e t)
  have hsymm : ∀ {ι : Type} (B : E' ≃ₗ[ℝ] E') {a b : _root_.Orientation ℝ E' ι},
      _root_.Orientation.map ι B a = b → _root_.Orientation.map ι B.symm b = a := by
    rintro ι B a _ rfl
    exact (_root_.Orientation.map ι B).symm_apply_apply a
  have hloc : IsLocallyConstant fun s => o.PreservesAt o' (f s) x₀ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₁ => ?_
    have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₁) t₁ :=
      (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf t₁) contMDiffAt_const
        le_rfl).continuousAt
    have hc : ContinuousAt (fun t : ℝ => f t x₀) t₁ := by
      have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₁ := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
        (hf t₁).continuousAt h1
    have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
    have hfx₀ : f t₁ x₀ ∈ (chartAt H' (f t₁ x₀)).source := mem_chart_source H' (f t₁ x₀)
    have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₁ t₁ = mfderiv I I' (f t₁) x₀ := by
      have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) (x₀ := t₁) (x := t₁) hx₀ hfx₀
      refine key.trans ?_
      ext v
      have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h2 : ∀ u, tangentCoordChange I' (f t₁ x₀) (f t₁ x₀) (f t₁ x₀) u = u := fun u =>
        tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
      exact (h2 _).trans (congrArg (mfderiv I I' (f t₁) x₀) h1)
    let L : ℝ → E →L[ℝ] E' := inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₁
    have hLc : ContinuousAt L t₁ := hD
    have hL₁ : L t₁ = D t₁ := hD₀
    let K : E' →L[ℝ] E := LinearMap.toContinuousLinearMap ((e t₁).symm : E' →ₗ[ℝ] E)
    have hcomp : ContinuousAt (fun s => (L s).comp K) t₁ := by
      exact hLc.clm_comp continuousAt_const
    have hdet : Filter.Tendsto (fun s => ((L s).comp K).det) (nhds t₁)
        (nhds ((L t₁).comp K).det) :=
      (ContinuousLinearMap.continuous_det.tendsto _).comp hcomp
    have hid : (((L t₁).comp K : E' →L[ℝ] E') : E' →ₗ[ℝ] E') = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      rw [hL₁]
      exact (e t₁).apply_symm_apply v
    have hone : ((L t₁).comp K).det = 1 :=
      (congrArg (fun l : E' →ₗ[ℝ] E' => LinearMap.det l) hid).trans LinearMap.det_id
    have hlt : (0 : ℝ) < ((L t₁).comp K).det := by
      rw [hone]
      exact one_pos
    have h3 : ∀ᶠ s in nhds t₁, (0 : ℝ) < ((L s).comp K).det := hdet.eventually (lt_mem_nhds hlt)
    have h5 : ∀ᶠ t in nhds t₁, f t x₀ ∈ (chartAt H' (f t₁ x₀)).source :=
      hc.eventually ((chartAt H' (f t₁ x₀)).open_source.mem_nhds hfx₀)
    have h7 := hc.eventually (o'.locally_const (f t₁ x₀))
    filter_upwards [h3, h5, h7] with s hs3 hs5 hs7
    obtain ⟨B', hB', hB'o⟩ := hs7
    have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₁ s ((LinearEquiv.refl ℝ E) v) =
        B' (mfderiv I I' (f s) x₀ v) := by
      intro v
      have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) (x₀ := t₁) (x := s) hx₀ hs5
      have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
          (fun t => mfderiv I I' (f t) x₀) t₁ s v =
          tangentCoordChange I' (f s x₀) (f t₁ x₀) (f s x₀)
            (mfderiv I I' (f s) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
        congrArg (fun L : E →L[ℝ] E' => L v) key
      rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f s) x₀ v)]
      exact congrArg (fun u => tangentCoordChange I' (f s x₀) (f t₁ x₀) (f s x₀)
        (mfderiv I I' (f s) x₀ u)) h8
    have hLs : ∀ v : E, L s v = B' (D s v) := hDx
    let C : E' ≃ₗ[ℝ] E' := ((e t₁).symm.trans (e s)).trans B'
    have hCD : ∀ v : E, L s v = C (D t₁ v) := fun v =>
      (hLs v).trans (congrArg (fun w => B' (e s w)) ((e t₁).symm_apply_apply v)).symm
    have hpos : 0 < LinearMap.det (C : E' →ₗ[ℝ] E') := by
      have h : (((L s).comp K : E' →L[ℝ] E') : E' →ₗ[ℝ] E') = (C : E' →ₗ[ℝ] E') :=
        LinearMap.ext fun v => hLs ((e t₁).symm v)
      rw [← h]
      exact hs3
    have hC : _root_.Orientation.map _ C (o'.toFun (f t₁ x₀)) = o'.toFun (f t₁ x₀) :=
      (_root_.Orientation.map_eq_iff_det_pos _ C (Fintype.card_fin _)).2 hpos
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h' : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f s x₀)) (D s) := h
      have hL : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₁ x₀)) (L s) :=
        CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'.symm
          (by rw [_root_.Orientation.map_refl]; rfl) (hsymm B' hB'o) h' (fun v => by
            rw [hLs]
            exact (B'.symm_apply_apply _).symm)
      exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) C
        (by rw [_root_.Orientation.map_refl]; rfl) hC hL hCD
    · have h' : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₁ x₀))
        (D t₁) := h
      have hL : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₁ x₀)) (L s) :=
        CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) C.symm
          (by rw [_root_.Orientation.map_refl]; rfl) (hsymm C hC) h' (fun v => by
            rw [hCD]
            exact (C.symm_apply_apply _).symm)
      exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
        (by rw [_root_.Orientation.map_refl]; rfl) hB'o hL hDx
  exact (hloc.apply_eq_of_preconnectedSpace t₀ t).mp h₀

end Manifold

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A member of a core family carries a tube to a tube of the same knot. -/
theorem exists_tube_comp_isCoreFamily (A : Knot.Tube K) {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : Knot.IsCoreFamily Γ) (u : ℝ) :
    ∃ T : Knot.Tube K, ∀ p, T 0 p = A 0 (Γ u p) := by
  have hΓu : ContDiff ℝ ∞ (Γ u) := hΓ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => A 0 (Γ u p) :=
    (A.contMDiff_self 0).comp hΓu.contMDiff
  refine ⟨⟨fun _ p => A 0 (Γ u p), fun _ => ?_, fun _ t w => ?_, fun _ p => ?_,
    fun i j s t w w' h => ?_, fun i t => ?_⟩, fun p => rfl⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hc
  · rw [hΓ.map_add, A.periodic]
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hd : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A 0 ∘ Γ u) p =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A 0) (Γ u p)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (Γ u) p) :=
      mfderiv_comp p ((A.contMDiff_self 0).mdifferentiableAt (by simp))
        (hΓu.contMDiff.mdifferentiableAt (by simp))
    show Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A 0 ∘ Γ u) p)
    rw [hd, mfderiv_eq_fderiv]
    exact (A.mfderiv_self_injective 0 _).comp (hΓ.fderiv_inj u p)
  · obtain ⟨-, h2, h1⟩ := A.injective h
    exact ⟨Subsingleton.elim i j, hΓ.inj u (s, w) (t, w') h2 h1⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hΓ.core, A.core]

/-- The collars of the tubes of a core family form a smooth family. -/
theorem contMDiff_tubeCollar_family (A : Knot.Tube K) {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : Knot.IsCoreFamily Γ) {T : ℝ → Knot.Tube K} (hT : ∀ u p, T u 0 p = A 0 (Γ u p)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
      fun q : ℝ × (Circle × Circle) × ℝ => tubeCollar (T q.1) q.2 := by
  rintro ⟨u, q⟩
  obtain ⟨p, rfl⟩ := surjective_thickTorus q
  have hthick : IsLocalDiffeomorph ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ SmoothCover.thickTorus :=
    IsLocalDiffeomorph.prodMap
      (IsLocalDiffeomorph.prodMap Manifold.isLocalDiffeomorph_circleExp
        Manifold.isLocalDiffeomorph_circleExp)
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  have ha : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))) ∞
      (Prod.map (id : ℝ → ℝ) SmoothCover.thickTorus) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph hthick
  have hl : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞ tubeCollarLift := by
    have h := contDiff_tubeCollarLift.contMDiff
    rw [modelWithCornersSelf_prod (E := ℝ × ℝ), ← chartedSpaceSelf_prod (H := ℝ × ℝ),
      modelWithCornersSelf_prod (E := ℝ) (F := ℝ), ← chartedSpaceSelf_prod (H := ℝ) (H' := ℝ)] at h
    exact h
  have hm' : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
      fun z : ℝ × (ℝ × ℝ) × ℝ => A 0 (Γ z.1 (tubeCollarLift z.2)) :=
    (A.contMDiff_self 0).comp
      (hΓ.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space (hl.comp contMDiff_snd)))
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hj := ha (u, p)
  have hg : hj.localInverse (Prod.map id SmoothCover.thickTorus (u, p)) = (u, p) :=
    hj.localInverse_left_inv hj.localInverse_mem_target
  refine (ContMDiffAt.comp_of_eq hm'.contMDiffAt hj.localInverse_contMDiffAt hg).congr_of_eventuallyEq
    ?_
  filter_upwards [hj.localInverse_eventuallyEq_right] with y hy
  have hy' : ((hj.localInverse y).1, SmoothCover.thickTorus (hj.localInverse y).2) = y := hy
  conv_lhs => rw [← hy']
  show (tubeCollar (T (hj.localInverse y).1) (SmoothCover.thickTorus (hj.localInverse y).2) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
  rw [coe_tubeCollar_thickTorus, hT]
  rfl

variable {o : Manifold.Orientation (𝓡 3) K.complement}

/-- **Invariance along a core family.**  If the tubes `T₀` and `T₁` are `A` composed with the
times `0` and `1` of a core family, the collar of `T₁` serves the orientation that the collar of
`T₀` serves, with the same action, and the parallels of both are null-homologous or neither. -/
theorem exists_collarAction_eq_of_isCoreFamily (A : Knot.Tube K) {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : Knot.IsCoreFamily Γ) {T₀ T₁ : Knot.Tube K} (h₀ : ∀ p, T₀ 0 p = A 0 (Γ 0 p))
    (h₁ : ∀ p, T₁ 0 p = A 0 (Γ 1 p)) (R : Type*) [CommRing R] (q : Rˣ)
    (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar T₀)) :
    (∃ h' : IsCollarOfEnd Surface.torusOrientation o (tubeCollar T₁),
      collarAction h' R q = collarAction h R q) ∧
      (T₀.parallelHomology 0 = 1 ↔ T₁.parallelHomology 0 = 1) := by
  choose T hT using exists_tube_comp_isCoreFamily A hΓ
  have hcol : ∀ {S S' : Knot.Tube K}, (∀ p, S 0 p = S' 0 p) → tubeCollar S = tubeCollar S' :=
    fun hS => funext fun p => Subtype.ext (by rw [coe_tubeCollar, coe_tubeCollar, hS])
  have e₀ : tubeCollar T₀ = tubeCollar (T 0) := hcol fun p => by rw [h₀, hT]
  have e₁ : tubeCollar T₁ = tubeCollar (T 1) := hcol fun p => by rw [h₁, hT]
  have hsm := contMDiff_tubeCollar_family A hΓ hT
  have hT0 : ∀ x, (thickenedOrientation Surface.torusOrientation).PreservesAt o
      (tubeCollar (T 0)) x := e₀ ▸ h.2.2.1
  have hor : ∀ u, (thickenedOrientation Surface.torusOrientation).Preserves o
      (tubeCollar (T u)) := fun u x =>
    Manifold.Orientation.PreservesAt.of_family (f := fun s => tubeCollar (T s)) (t₀ := 0)
      (fun s => (hsm.of_le (by simp)).contMDiffAt)
      (fun s => ((isLocalDiffeomorph_tubeCollar (T s) x).mfderivToContinuousLinearEquiv
        (by simp)).bijective) (hT0 x) u
  have hu : ∀ u, IsCollarOfEnd Surface.torusOrientation o (tubeCollar (T u)) := fun u =>
    ⟨isLocalDiffeomorph_tubeCollar _, injective_tubeCollar _, hor u, isClosed_image_tubeCollar _⟩
  have h' : IsCollarOfEnd Surface.torusOrientation o (tubeCollar T₁) := e₁ ▸ hu 1
  refine ⟨⟨h', AlgHom.toLinearMap_injective (SkeinModule.hom_ext _ R q fun L₁ =>
    SkeinModule.hom_ext o R q fun L₂ => ?_)⟩, ?_⟩
  · have hC : IsClosed (Subtype.val '' (L₂ : Set K.complement)) :=
      (L₂.isCompact_coe.image continuous_subtype_val).isClosed
    have hCK : Disjoint (Subtype.val '' (L₂ : Set K.complement)) K.carrier := by
      refine disjoint_left.2 ?_
      rintro _ ⟨y, -, rfl⟩ hy
      exact y.2 hy
    obtain ⟨ρ, hρ, hsmall⟩ := A.exists_pos_forall_apply_isCoreFamily_notMem 0 hΓ hC hCK
    set c : ℝ := max 1 (-Real.log ρ)
    have hoff : ∀ u ∈ Icc (0 : ℝ) 1,
        Disjoint (tubeCollar (T u) '' {p | c ≤ p.2}) (L₂ : Set K.complement) := fun u hu' => by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ hL
      have hp' : c ≤ p.2 := hp
      refine hsmall u hu' _ ((Real.exp (-p.2) : ℂ) * (p.1.1 : ℂ)) ?_
        ⟨_, hL, (coe_tubeCollar (T u) p).trans (hT u _)⟩
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ← Real.exp_log hρ]
      exact Real.exp_le_exp.2 (by linarith [le_max_right 1 (-Real.log ρ)])
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    obtain ⟨M₀, hM₀, hv₀⟩ := h.exists_collarAction_mk_level R q (le_max_left _ _) L₁
      (by rw [e₀]; exact hoff 0 z0)
    obtain ⟨M₁, hM₁, hv₁⟩ := h'.exists_collarAction_mk_level R q (le_max_left _ _) L₁
      (by rw [e₁]; exact hoff 1 z1)
    show collarAction h' R q _ _ = collarAction h R q _ _
    rw [hv₀, hv₁]
    rw [e₀] at hM₀
    rw [e₁] at hM₁
    obtain ⟨m, b, hb, hLb⟩ := L₂.exists_bands
    have hLb : (L₂ : Set K.complement) = bandSet b := hLb
    rw [hLb] at hM₀ hM₁
    refine (SkeinModule.mk_eq_of_isotopic o R q (FramedLink.BandIsotopic.isotopic
      (FramedLink.bandIsotopic_of_family_union (o := thickenedOrientation Surface.torusOrientation)
        (o' := o) (G := fun u (p : (Circle × Circle) × ℝ) =>
          tubeCollar (T u) (p.1, Collar.lift p.2 + c)) ?_ ?_ ?_ hb ?_ L₁ hM₀ hM₁))).symm
    · have hin : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)))
          (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))) ∞
          fun z : ℝ × (Circle × Circle) × ℝ => (z.1, (z.2.1, Collar.lift z.2.2 + c)) :=
        contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
          ((Collar.contDiff_lift_add c).contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
      exact hsm.comp hin
    · exact fun u _ => Collar.injective_level (hu u).2.1 (Collar.deriv_lift_add_pos c)
    · intro u _
      have hp := Collar.preserves_level (oF := Surface.torusOrientation)
        (hu u).1.contMDiff (hor u) (Collar.contDiff_lift_add c) (Collar.deriv_lift_add_pos c)
      exact hp
    · intro u hu'
      rw [← hLb]
      refine (hoff u hu').mono_left ?_
      rintro _ ⟨p, rfl⟩
      have := Collar.one_lt_lift p.2
      exact ⟨_, show c ≤ Collar.lift p.2 + c by linarith, rfl⟩
  · obtain ⟨F, hF, hFv⟩ := A.exists_isSmoothFamily_of_isCoreFamily 0 hΓ
      (c := fun t => ((t, 1) : ℝ × ℂ)) (contDiff_id.prodMk contDiff_const) 0
      (D := T₀.longKnot 0 0 1) (fun t => by rw [← h₀]; simp)
    refine T₀.parallelHomology_eq_one_iff_of_isSmoothFamily T₁ 0 F hF (fun u t hx => ?_)
      (fun t => by rw [hFv, h₀]) (fun t => by rw [hFv, h₁])
    rw [hFv] at hx
    exact A.apply_notMem_range 0 (Γ u (t, 1)).1
      (hΓ.snd_ne_zero u (p := ((t, 1) : ℝ × ℂ)) one_ne_zero) hx

/-- **Independence of the tube.**  Two zero-framed tubes of a knot of the 3-sphere whose collars
serve the same orientation give the same action of the skein algebra of the torus. -/
theorem collarAction_eq_of_isZeroFramed {A B : Knot.Tube K} (hA : A.IsZeroFramed)
    (hB : B.IsZeroFramed) (hAo : IsCollarOfEnd Surface.torusOrientation o (tubeCollar A))
    (hBo : IsCollarOfEnd Surface.torusOrientation o (tubeCollar B)) (R : Type*) [CommRing R]
    (q : Rˣ) : collarAction hAo R q = collarAction hBo R q := by
  obtain ⟨S, G, k, ε, Γ₃, Γ₄, hS, -, hAG, -, hΓ₃, hΓ₄, h3G, h43, h4⟩ :=
    A.exists_isCoreFamily_change B 0
  have hΓ₁ := Knot.isCoreFamily_radialShrink hS
  obtain ⟨T₁, hT₁⟩ := exists_tube_comp_isCoreFamily B hΓ₁ 1
  obtain ⟨T₂, hT₂⟩ := exists_tube_comp_isCoreFamily A hΓ₄ 0
  obtain ⟨T₃, hT₃⟩ := exists_tube_comp_isCoreFamily A hΓ₄ 1
  obtain ⟨⟨o₁, e₁⟩, f₁⟩ := exists_collarAction_eq_of_isCoreFamily B hΓ₁
    (fun p => by simp [Real.smoothTransition.zero]) hT₁ R q hBo
  obtain ⟨⟨o₂, e₂⟩, f₂⟩ := exists_collarAction_eq_of_isCoreFamily A
    (hΓ₃.reparam (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id)) (T₀ := T₁) (T₁ := T₂)
    (fun p => by rw [sub_zero, h3G, hAG, hT₁]; simp [Real.smoothTransition.one])
    (fun p => by rw [sub_self, ← h43, hT₂]) R q o₁
  obtain ⟨⟨o₃, e₃⟩, f₃⟩ := exists_collarAction_eq_of_isCoreFamily A hΓ₄ hT₂ hT₃ R q o₂
  have hT₃' : ∀ p : ℝ × ℂ, T₃ 0 p = A 0 (p.1, Complex.exp (k * p.1 * Complex.I) *
      (if ε then p.2 else (starRingEnd ℂ) p.2)) := fun p => by rw [hT₃, h4]
  have hk : k = 0 := by
    have h3 : T₃.parallelHomology 0 = 1 := f₃.1 (f₂.1 (f₁.1 (hB 0)))
    have htw : (A.twist fun _ => k).parallelHomology 0 = 1 := by
      refine (T₃.parallelHomology_eq_one_iff_of_isSmoothFamily (A.twist fun _ => k) 0
        (fun _ => T₃.longKnot 0 0 1) (fun _ => (T₃.longKnot 0 0 1).contMDiff 0 |>.comp
          contMDiff_snd) (fun u t => ?_) (fun t => by simp) (fun t => ?_)).1 h3
      · rw [Knot.Tube.longKnot_apply]
        exact T₃.apply_notMem_range 0 t (by simp)
      · rw [Knot.Tube.longKnot_apply, hT₃', Knot.Tube.twist_apply]
        cases ε <;> simp
    have h1 : (A.twist fun _ => k).HasFraming 0 (-k + k) := by
      unfold Knot.Tube.HasFraming
      rw [neg_add_cancel, zpow_zero]
      exact htw
    have h2 : A.HasFraming 0 (-k) := (A.hasFraming_twist_iff (fun _ => k) 0 (-k)).1 h1
    have h4 : A.HasFraming 0 0 := by
      unfold Knot.Tube.HasFraming
      rw [zpow_zero]
      exact hA 0
    exact neg_eq_zero.1 (h2.unique_sphere h4)
  subst hk
  cases ε with
  | true =>
    have e : tubeCollar T₃ = tubeCollar A := funext fun p => Subtype.ext (by
      rw [coe_tubeCollar, coe_tubeCollar, hT₃']
      simp)
    have key : ∀ {e' : (Circle × Circle) × ℝ → K.complement}, e' = tubeCollar A →
        ∀ h' : IsCollarOfEnd Surface.torusOrientation o e',
          collarAction h' R q = collarAction hAo R q := by
      rintro _ rfl h'
      rfl
    rw [← key e o₃, e₃, e₂, e₁]
  | false =>
    have e : tubeCollar T₃ = tubeCollar A.conj := funext fun p => Subtype.ext (by
      rw [coe_tubeCollar, coe_tubeCollar, hT₃', Knot.Tube.conj_apply]
      simp)
    exfalso
    rw [e, tubeCollar_conj] at o₃
    set p : (Circle × Circle) × ℝ := ((1, 1), 0)
    have hinv : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map (Prod.map (fun z : Circle => z⁻¹) id) (id : ℝ → ℝ)) :=
      ((contMDiff_inv (𝓡 1) ∞).prodMap (contMDiff_id (I := 𝓡 1) (M := Circle))).prodMap
        contMDiff_id
    exact (o₃.2.2.1 p).not_neg ((hAo.2.2.1 _).neg.comp (preservesAt_neg_prodMap_inv_fst p)
      ((hAo.1 _).mdifferentiableAt (by simp)) (hinv.mdifferentiableAt (by simp)))

end Skein

end
