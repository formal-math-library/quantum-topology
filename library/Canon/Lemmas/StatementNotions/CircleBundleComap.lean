/-
Prequantum circle bundles along diffeomorphisms.
-/
import Canon.Lemmas.StatementNotions.Manifold.ConnectionCurvature
import Canon.Lemmas.StatementNotions.PrequantumLineBundle

/-!
# Circle bundles along diffeomorphisms

A manifold that is diffeomorphic to the circle bundle of a prequantum line bundle, with the same
rotations, is one as well, with the same sections.

* `StatementNotions.PrequantumCircleBundle.comap`: the circle bundle.
* `StatementNotions.PrequantumCircleBundle.IsUnitBundle.comap`: its sections.
-/

open Bundle Manifold QuantumRep.SUn
open scoped Manifold ContDiff InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.PrequantumCircleBundle

variable {E H E' H' E'' H'' M P P' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace P] [ChartedSpace H' P]
  [IsManifold I' ∞ P] [T2Space P] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [I''.Boundaryless] [TopologicalSpace P'] [ChartedSpace H'' P'] [IsManifold I'' ∞ P'] [T2Space P']
  [MulAction Circle P'] (L : PrequantumCircleBundle I M I' P) (ψ : P' ≃ₘ⟮I'', I'⟯ P)
  (hψ : ∀ (c : Circle) p, ψ (c • p) = L.action.smul c (ψ p))

/-- The circle bundle on a diffeomorphic manifold. -/
def comap : PrequantumCircleBundle I M I'' P' :=
  let := L.action
  have hψ' (c : Circle) (p : P') : ψ (c • p) = c • ψ p := hψ c p
  have hi : Function.Injective ψ := ψ.injective
  have hd (p : P') : MDifferentiableAt I'' I' ψ p := ψ.mdifferentiable (by simp) p
  have hrot : ContMDiff (𝓘(ℝ).prod I'') I'' ∞ fun q : ℝ × P' => Circle.exp q.1 • q.2 := by
    refine (ψ.symm.contMDiff.comp (L.contMDiff_rotation.comp
      (contMDiff_fst.prodMk (ψ.contMDiff.comp contMDiff_snd)))).congr fun q => ?_
    exact (ψ.symm_apply_apply _).symm.trans (congrArg ψ.symm (hψ' _ _))
  have hα : covectorForm (fun p => (L.θ (ψ p)).comp (mfderiv I'' I' ψ p)) =
    pullback I'' I' ψ (covectorForm L.θ) := rfl
  have hθ (X : Π p : P', TangentSpace I'' p)
      (hX : ContMDiff I'' I''.tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle I'' P')) :
      ContMDiff I'' 𝓘(ℝ) ∞ fun p => (L.θ (ψ p)).comp (mfderiv I'' I' ψ p) (X p) :=
    ((isSmoothForm_covectorForm L.contMDiff_θ).pullback ψ.contMDiff).contMDiff_apply_vectorField hX
  have hproj (p : P') (v : E'') : (mfderiv I'' I (fun p => L.proj (ψ p)) p v : E) =
      mfderiv I' I L.proj (ψ p) (mfderiv I'' I' ψ p v) :=
    mfderiv_comp_apply p (L.contMDiff_proj.mdifferentiableAt (by simp)) (hd p) v
  { form := L.form
    free := fun c p h => L.free c (ψ p) ((hψ' c p).symm.trans (congrArg ψ h))
    contMDiff_rotation := hrot
    proj := fun p => L.proj (ψ p)
    surjective_proj := L.surjective_proj.comp ψ.surjective
    proj_eq_iff := fun p q => (L.proj_eq_iff _ _).trans (exists_congr fun c => by
      rw [← hψ', hi.eq_iff])
    contMDiff_proj := L.contMDiff_proj.comp ψ.contMDiff
    surjective_mfderiv_proj := fun p v => by
      obtain ⟨w, rfl⟩ := L.surjective_mfderiv_proj (ψ p) v
      obtain ⟨u, rfl⟩ := (ψ.mfderivToContinuousLinearEquiv (by simp) p).surjective w
      exact ⟨u, hproj p u⟩
    θ := fun p => (L.θ (ψ p)).comp (mfderiv I'' I' ψ p)
    contMDiff_θ := hθ
    θ_vertical := fun p => by
      have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ)) (0 : ℝ) (g := ψ) (hd p)
        ((hrot.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp))
        (show Circle.exp (0 : ℝ) • p = p by simp) (1 : ℝ)
      have h2 : (ψ ∘ fun t : ℝ => Circle.exp t • p) = fun t => Circle.exp t • ψ p :=
        funext fun t => hψ' _ _
      exact ((congrArg (L.θ (ψ p) : E' →L[ℝ] ℝ) h1).symm.trans (congrArg (fun f : ℝ → P =>
        L.θ (ψ p) (mfderiv 𝓘(ℝ) I' f 0 (1 : ℝ) : E')) h2)).trans (L.θ_vertical (ψ p))
    θ_invariant := fun c p v => by
      have h1 : ContMDiff I'' I'' ∞ fun q : P' => c • q := by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective c
        exact hrot.comp (contMDiff_const.prodMk contMDiff_id)
      have h2 : ContMDiff I' I' ∞ fun q : P => c • q := by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective c
        exact L.contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id)
      have h3 := mfderiv_comp_apply p (hd (c • p)) (h1.mdifferentiableAt (by simp)) v
      have h4 := mfderiv_comp_apply p (h2.mdifferentiableAt (by simp)) (hd p) v
      have h5 : (ψ ∘ fun q => c • q) = (fun q => c • q) ∘ ψ := funext (hψ' c)
      exact ((congrArg (L.θ (ψ (c • p)) : E' →L[ℝ] ℝ) h3).symm.trans
        (congrArg (fun f : P' → P => (L.θ (f p) : E' →L[ℝ] ℝ) (mfderiv I'' I' f p v)) h5)).trans
          ((congrArg (L.θ (c • ψ p) : E' →L[ℝ] ℝ) h4).trans (L.θ_invariant c (ψ p) _))
    curvature := hasCurvatureForm_of_extDeriv hθ fun p u v => by
      rw [hα, extDeriv_pullback (isSmoothForm_covectorForm L.contMDiff_θ) ψ.contMDiff,
        pullback_apply, extDeriv_covectorForm L.contMDiff_θ L.curvature]
      exact congrArg₂ (fun a b : E => -(2 * Real.pi) * (L.form (L.proj (ψ p)) a b / (2 * Real.pi)))
        (hproj p u).symm (hproj p v).symm }

variable {L} [IsManifold I ∞ M] {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle ℂ V]
  [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
  {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {D : PrequantumConnection I V Ω}
  {e : Π p, V (L.proj p)}

/-- The circle bundle on a diffeomorphic manifold belongs to the same line bundle. -/
theorem IsUnitBundle.comap (h : L.IsUnitBundle D e) :
    (L.comap ψ hψ).IsUnitBundle D fun p => e (ψ p) := by
  let := L.action
  refine ⟨fun p => h.norm_eq_one (ψ p), fun s => ?_, fun σ hσ p v => ?_⟩
  · have h1 : (L.comap ψ hψ).IsSmoothSection 1 s ↔ L.IsSmoothSection 1 (s ∘ ψ.symm) := by
      refine and_congr ⟨fun h => h.comp ψ.symm.contMDiff, fun h =>
        (h.comp ψ.contMDiff).congr fun p => congrArg s (ψ.symm_apply_apply p).symm⟩
          (forall_congr' fun c => Iff.trans (forall_congr' fun p => ?_) ψ.surjective.forall.symm)
      have h2 : ψ.symm (c • ψ p) = c • p :=
        (congrArg ψ.symm (hψ c p)).symm.trans (ψ.symm_apply_apply _)
      exact iff_of_eq (congrArg₂ (fun a b => s a * (c : ℂ) ^ 1 = s b) h2
        (ψ.symm_apply_apply p)).symm
    rw [h1, h.isSmoothSection_iff]
    refine exists_congr fun σ => and_congr_right fun _ => ⟨fun h p => ?_, fun h q => ?_⟩
    · exact (congrArg s (ψ.symm_apply_apply p)).symm.trans (h (ψ p))
    · obtain ⟨p, rfl⟩ := ψ.surjective q
      exact (congrArg s (ψ.symm_apply_apply p)).trans (h p)
  · have h1 := ((h.isSmoothSection_iff _).2 ⟨σ, hσ, fun _ => rfl⟩).1
    have hd : MDifferentiableAt I'' I' ψ p := ψ.mdifferentiable (by simp) p
    have h2 := mfderiv_comp_apply p (h1.mdifferentiableAt (by simp)) hd v
    have h3 := mfderiv_comp_apply p (L.contMDiff_proj.mdifferentiableAt (by simp)) hd v
    exact (congrArg (fun z : ℂ => z + ((1 : ℕ) * L.θ (ψ p) (mfderiv I'' I' ψ p v) : ℝ) * Complex.I *
      ⟪e (ψ p), σ (L.proj (ψ p))⟫_ℂ) h2).trans ((h.cov_eq σ hσ (ψ p) (mfderiv I'' I' ψ p v)).trans
        (congrArg (fun w : E => ⟪e (ψ p), D.cov σ (L.proj (ψ p)) w⟫_ℂ) h3.symm))

end StatementNotions.PrequantumCircleBundle
