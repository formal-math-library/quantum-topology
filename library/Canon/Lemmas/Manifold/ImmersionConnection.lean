/-
Connections on manifolds immersed in codimension zero in a vector space.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Connections through an immersion into a vector space

A smooth map `ι` of a manifold, possibly with boundary, into a vector space `V` whose differential
is bijective everywhere reads vector fields as functions with values in `V`.  A one-form `A` on
`V` with values in the endomorphisms of `V` then gives the connection `d + ι^* A` on the tangent
bundle, which is smooth when `A` is.

## Main result

* `Manifold.exists_covariantDerivative_of_immersion`.
* `Manifold.flatForm`: the one-form for which the fields of a trivialisation of `V` are parallel.
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : M → V}

omit [CompleteSpace E] in
/-- In the chart at `x₀` the differential of a map into a vector space at `x` is the differential
after the change of coordinates. -/
theorem inTangentCoordinates_mvfderiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : M → W) {x₀ x : M} (hx : x ∈ (chartAt H x₀).source) :
    inTangentCoordinates I 𝓘(ℝ, W) id f (fun y => mfderiv I 𝓘(ℝ, W) f y) x₀ x =
      (show E →L[ℝ] W from mvfderiv I f x) ∘L tangentCoordChange I x₀ x x := by
  refine (inTangentCoordinates_eq id f _ hx (Set.mem_univ _)).trans
    (ContinuousLinearMap.ext fun v => ?_)
  exact congrArg (fun L : W →L[ℝ] W => L (mvfderiv I f x (tangentCoordChange I x₀ x x v)))
    (tangentBundleCore_coordChange_model_space _ _ _)

omit [CompleteSpace E] in
/-- The image in `V` of a smooth vector field under the differential of a smooth map is
smooth. -/
theorem contMDiff_mvfderiv_section {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : M → W} (hf : ContMDiff I 𝓘(ℝ, W) ∞ f) {s : (x : M) → TangentSpace I x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x => Bundle.TotalSpace.mk' E x (s x)) :
    ContMDiff I 𝓘(ℝ, W) ∞ fun x => mvfderiv I f x (s x) :=
  (contMDiff_snd_tangentBundle_modelSpace W 𝓘(ℝ, W)).comp
    ((hf.contMDiff_tangentMap (by simp)).comp hs)

/-- **The connection `d + ι^* A`.**  If the differential of the smooth map `ι` into a vector space
is the equivalence `D x` at every point `x` and `A` is a smooth one-form on the space with values
in its endomorphisms, there is a smooth connection which, read through `ι`, is `d + A`. -/
theorem exists_covariantDerivative_of_immersion (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι)
    (D : M → E ≃L[ℝ] V) (hD : ∀ x v, D x v = mvfderiv I ι x v)
    {A : V → V →L[ℝ] V →L[ℝ] V} (hA : ContDiff ℝ ∞ A) :
    ∃ cov : CovariantDerivative I E (fun x : M => TangentSpace I x),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      ∀ (s : (x : M) → TangentSpace I x) (x : M) (v : TangentSpace I x),
        mvfderiv I ι x (cov s x v) = mvfderiv I (fun y => mvfderiv I ι y (s y)) x v +
          A (ι x) (mvfderiv I ι x v) (mvfderiv I ι x (s x)) := by
  let F (s : (x : M) → TangentSpace I x) (x : M) : V := mvfderiv I ι x (s x)
  let c (s : (x : M) → TangentSpace I x) (x : M) : E →L[ℝ] E :=
    ((D x).symm : V →L[ℝ] E) ∘L ((show E →L[ℝ] V from mvfderiv I (F s) x) +
      (A (ι x)).flip (F s x) ∘L (D x : E →L[ℝ] V))
  have hc : ∀ s x v, D x (c s x v) =
      mvfderiv I (F s) x v + A (ι x) (mvfderiv I ι x v) (F s x) := fun s x v => by
    show D x ((D x).symm _) = _
    rw [(D x).apply_symm_apply, ← hD x v]
    rfl
  have hsec : ∀ {s : (x : M) → TangentSpace I x} {x : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y => Bundle.TotalSpace.mk' E y (s y)) x →
      MDifferentiableAt I 𝓘(ℝ, V) (F s) x := fun {s x} hs =>
    ((contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V)).mdifferentiableAt (n := 1)
      one_ne_zero).comp x
      (((hι.contMDiff_tangentMap (m := ∞) (by simp)).mdifferentiableAt (by simp)).comp x hs)
  let cov : CovariantDerivative I E (fun x : M => TangentSpace I x) :=
    { toFun := fun s x => c s x
      isCovariantDerivativeOnUniv := by
        refine IsCovariantDerivativeOn.mk (fun {s s' x} hs hs' _ => ?_)
          (fun {s g x} hs hg _ => ?_)
        · refine ContinuousLinearMap.ext fun v => (D x).injective ?_
          show D x (c (s + s') x v) = D x (c s x v + c s' x v)
          have hF : F (s + s') = F s + F s' := funext fun y => map_add _ _ _
          rw [map_add, hc, hc, hc, hF, mvfderiv_add (hsec hs) (hsec hs')]
          show _ + A (ι x) _ (F s x + F s' x) = _
          rw [map_add]
          exact add_add_add_comm _ _ _ _
        · refine ContinuousLinearMap.ext fun v => (D x).injective ?_
          show D x (c (g • s) x v) = D x (g x • c s x v + mvfderiv I g x v • (show E from s x))
          have hF : F (g • s) = g • F s := funext fun y => map_smul _ _ _
          rw [map_add, map_smul, map_smul, hc, hc, hF, mvfderiv_smul hg (hsec hs), hD x (s x)]
          show _ + A (ι x) _ (g x • F s x) = _
          rw [map_smul]
          exact (add_right_comm _ _ _).trans
            (congrArg (· + _) (smul_add _ _ _).symm) }
  refine ⟨cov, ⟨⟨fun {s} hs => ?_⟩⟩, fun s x v => (hD x _).symm.trans (hc s x v)⟩
  rw [contMDiffOn_univ] at hs ⊢
  have hs' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x => Bundle.TotalSpace.mk' E x (s x) :=
    hs.of_le (by simp)
  have hF : ContMDiff I 𝓘(ℝ, V) ∞ (F s) := contMDiff_mvfderiv_section hι hs'
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let P := inTangentCoordinates I 𝓘(ℝ, V) id ι (fun y => mfderiv I 𝓘(ℝ, V) ι y) x₀
  let Q := inTangentCoordinates I 𝓘(ℝ, V) id (F s) (fun y => mfderiv I 𝓘(ℝ, V) (F s) y) x₀
  have hP : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) ∞ P x₀ := (hι x₀).mfderiv_const (by simp)
  have hQ : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) ∞ Q x₀ := (hF x₀).mfderiv_const (by simp)
  have hB : ∀ x ∈ (chartAt H x₀).source, ∃ B : E ≃L[ℝ] E,
      (∀ v, B v = tangentCoordChange I x₀ x x v) ∧
        ∀ v, B.symm v = tangentCoordChange I x x₀ x v := by
    intro x hx
    have hx0 : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    have hxx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    exact ⟨ContinuousLinearEquiv.equivOfInverse (tangentCoordChange I x₀ x x)
      (tangentCoordChange I x x₀ x)
      (fun v => (tangentCoordChange_comp ⟨⟨hx0, hxx⟩, hx0⟩).trans (tangentCoordChange_self hx0))
      (fun v => (tangentCoordChange_comp ⟨⟨hxx, hx0⟩, hxx⟩).trans (tangentCoordChange_self hxx)),
      fun _ => rfl, fun _ => rfl⟩
  have hev : ∀ᶠ x in 𝓝 x₀, ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      x₀ x x₀ x (cov s x) =
      (P x).inverse ∘L (Q x + (A (ι x)).flip (F s x) ∘L P x) := by
    filter_upwards [chart_source_mem_nhds H x₀] with x hx
    obtain ⟨B, hB₁, hB₂⟩ := hB x hx
    have hPx : P x = ((B.trans (D x) : E ≃L[ℝ] V) : E →L[ℝ] V) := by
      refine (inTangentCoordinates_mvfderiv ι hx).trans (ContinuousLinearMap.ext fun v => ?_)
      show mvfderiv I ι x (tangentCoordChange I x₀ x x v) = D x (B v)
      rw [hB₁, hD]
    have hQx := inTangentCoordinates_mvfderiv (I := I) (F s) hx
    refine ((tangentBundleCore I M).inCoordinates_eq (tangentBundleCore I M)
      (show E →L[ℝ] E from c s x) hx hx).trans ?_
    rw [show Q x = _ from hQx, hPx, ContinuousLinearMap.inverse_equiv]
    ext v
    show tangentCoordChange I x x₀ x (c s x (tangentCoordChange I x₀ x x v)) =
      B.symm ((D x).symm (mvfderiv I (F s) x (tangentCoordChange I x₀ x x v) +
        A (ι x) (D x (B v)) (F s x)))
    rw [hB₁, hB₂, hD, ← hc]
    rw [(D x).symm_apply_apply]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have hx₀ := mem_chart_source H x₀
  obtain ⟨B, hB₁, -⟩ := hB x₀ hx₀
  have hP₀ : P x₀ = ((B.trans (D x₀) : E ≃L[ℝ] V) : E →L[ℝ] V) := by
    refine (inTangentCoordinates_mvfderiv ι hx₀).trans (ContinuousLinearMap.ext fun v => ?_)
    show mvfderiv I ι x₀ (tangentCoordChange I x₀ x₀ x₀ v) = D x₀ (B v)
    rw [hB₁, hD]
  have hinv : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] E) ∞ (fun x => (P x).inverse) x₀ := by
    refine ContDiffAt.comp_contMDiffAt (g := ContinuousLinearMap.inverse) ?_ hP
    rw [hP₀]
    exact contDiffAt_map_inverse _
  have hflip : ContDiff ℝ ∞ fun p : (V →L[ℝ] V →L[ℝ] V) × V => p.1.flip p.2 :=
    (((ContinuousLinearMap.flipₗᵢ ℝ V V V).toContinuousLinearEquiv.contDiff).comp
      contDiff_fst).clm_apply contDiff_snd
  have hAF : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (fun x => (A (ι x)).flip (F s x)) x₀ :=
    hflip.contDiffAt.comp_contMDiffAt
      ((hA.contDiffAt.comp_contMDiffAt (hι x₀)).prodMk_space (hF x₀))
  exact hinv.clm_comp (hQ.add (hAF.clm_comp hP))

section FlatForm

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The one-form `-dG G⁻¹` on `V` of the trivialisation `G`. -/
def flatForm (G : V → B →L[ℝ] V) (y : V) : V →L[ℝ] V →L[ℝ] V :=
  -(((ContinuousLinearMap.compL ℝ V B V).flip (G y).inverse).comp (fderiv ℝ G y))

/-- Where the cutoff is one, the fields of the trivialisation are annihilated by `d + A` for the
form `A` cut off from `flatForm G`. -/
theorem smul_flatForm_apply {χ : V → ℝ} {G : V → B →L[ℝ] V} {y : V} (hχ : χ y = 1)
    (hy : (G y).IsInvertible) (v : V) (b : B) :
    (flatForm G y).comp (χ y • ContinuousLinearMap.id ℝ V) v (G y b) = -fderiv ℝ G y v b := by
  rw [hχ, one_smul, ContinuousLinearMap.comp_id]
  show -(fderiv ℝ G y v ((G y).inverse (G y b))) = _
  rw [hy.inverse_apply_self]

/-- The one-form of a smooth trivialisation is smooth. -/
theorem contDiffAt_flatForm [CompleteSpace B] {G : V → B →L[ℝ] V} {y : V}
    (hG : ContDiffAt ℝ ∞ G y) (hy : (G y).IsInvertible) : ContDiffAt ℝ ∞ (flatForm G) y := by
  obtain ⟨e, he⟩ := hy
  have h₀ : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (B →L[ℝ] V) → V →L[ℝ] B) (G y) := by
    rw [← he]
    exact contDiffAt_map_inverse e
  have hinv : ContDiffAt ℝ ∞ (fun y => (G y).inverse) y := h₀.comp y hG
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ G) y := hG.fderiv_right (by simp)
  let C : (V →L[ℝ] B) →L[ℝ] (B →L[ℝ] V) →L[ℝ] V →L[ℝ] V :=
    (ContinuousLinearMap.compL ℝ V B V).flip
  have hC : ContDiffAt ℝ ∞ (fun y => C (G y).inverse) y :=
    ContDiffAt.clm_apply contDiffAt_const hinv
  exact (ContDiffAt.clm_comp hC hd).neg

/-- The form cut off from `flatForm G` is smooth if near every point the cutoff vanishes or `G`
is a smooth trivialisation. -/
theorem contDiff_smul_flatForm [CompleteSpace B] {χ : V → ℝ} {G : V → B →L[ℝ] V}
    (hχ : ContDiff ℝ ∞ χ)
    (hG : ∀ y, χ =ᶠ[𝓝 y] 0 ∨ ContDiffAt ℝ ∞ G y ∧ (G y).IsInvertible) :
    ContDiff ℝ ∞ fun y => (flatForm G y).comp (χ y • ContinuousLinearMap.id ℝ V) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases hG y with h | ⟨h₁, h₂⟩
  · refine (contDiffAt_const (c := (0 : V →L[ℝ] V →L[ℝ] V))).congr_of_eventuallyEq ?_
    filter_upwards [h] with z hz
    rw [hz, Pi.zero_apply, zero_smul, ContinuousLinearMap.comp_zero]
  · exact (contDiffAt_flatForm h₁ h₂).clm_comp (hχ.contDiffAt.smul contDiffAt_const)

end FlatForm

end Manifold

end
