/-
A framed three-manifold in a Euclidean space, and bounds for all derivatives on its product with the
line.
-/
import Canon.Lemmas.Analysis.DerivBound.Comp
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# Framed three-manifolds in Euclidean spaces

Analysis on the product of the line with a compact three-manifold `Y`, with bounds for all
derivatives along a frame, is reduced to that on Euclidean spaces: `Y` is a smooth retract of an
open subset of a Euclidean space `V`, and functions on `ℝ × Y` have bounded derivatives along the
frame exactly if those on `ℝ × V` that they give by the retraction have.

## Main definitions

* `SeibergWitten.VortexSurface.Ambient`: a three-manifold as a retract.
* `SeibergWitten.VortexSurface.HasPathBound`: bounds for all derivatives along the frame.

## Main results

* `SeibergWitten.VortexSurface.exists_ambient`: compact three-manifolds are retracts.
* `SeibergWitten.VortexSurface.Ambient.derivBoundOn_comp`,
  `SeibergWitten.VortexSurface.Ambient.hasPathBound`: the bounds in the two spaces.
-/

open Manifold Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A three-manifold with the frame `e` in the Euclidean space `V`, as a smooth retract of the open
set `dom`. The linear maps `coframe` are the differential of the retraction in the frame. -/
structure Ambient (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  emb : Y → V
  retract : V → Y
  dom : Set V
  coframe : V → ℝ × V →L[ℝ] ℍ[ℝ]
  isOpen_dom : IsOpen dom
  contMDiff_emb : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ emb
  contMDiffOn_retract : ContMDiffOn 𝓘(ℝ, V) (𝓡 3) ∞ retract dom
  contDiffOn_coframe : ContDiffOn ℝ ∞ coframe dom
  emb_mem (y : Y) : emb y ∈ dom
  retract_emb (y : Y) : retract (emb y) = y
  mfderiv_retract (t : ℝ) {x : V} (hx : x ∈ dom) (a : ℝ × V) :
    mfderiv 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q : ℝ × V => (q.1, retract q.2)) (t, x) a =
      tangentVector e (t, retract x) (coframe x a)

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- Compact three-manifolds are smooth retracts in Euclidean spaces. -/
theorem exists_ambient [T2Space Y] [CompactSpace Y] [Nonempty Y] :
    ∃ m : ℕ, Nonempty (Ambient e (EuclideanSpace ℝ (Fin m))) := by
  obtain ⟨m, ι, U, r, hι, hU, hr, hιU, hrι⟩ := exists_smooth_retraction (M := Y) (n := 3)
  let L (x : EuclideanSpace ℝ (Fin m)) : ℝ × EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℍ[ℝ] :=
    Algebra.linearMap ℝ ℍ[ℝ] ∘ₗ LinearMap.fst ℝ ℝ _ + imQCLM.toLinearMap ∘ₗ LinearMap.pi fun i =>
      he.coeff i (r x) ∘ₗ (mfderiv (𝓡 m) (𝓡 3) r x).toLinearMap ∘ₗ LinearMap.snd ℝ ℝ _
  refine ⟨m, ⟨⟨ι, r, U, fun x => (L x).toContinuousLinearMap, hU, hι, hr, ?_, hιU, hrι, ?_⟩⟩⟩
  · refine contDiffOn_clm_apply.2 fun a => ?_
    have h1 : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x : EuclideanSpace ℝ (Fin m) =>
        (⟨x, a.2⟩ : TangentBundle (𝓡 m) (EuclideanSpace ℝ (Fin m))) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    have h2 := ((contMDiff_frame_coeff_totalSpace he).comp_contMDiffOn
      (hr.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn)).comp h1.contMDiffOn
      (s := U) fun x hx => hx
    have h3 := contMDiffOn_iff_contDiffOn.1 h2
    refine ((contDiffOn_const (c := (a.1 : ℍ[ℝ]))).add (imQCLM.contDiff.comp_contDiffOn h3)).congr
      fun x hx => ?_
    simp only [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hU hx]
    rfl
  · intro t x hx a
    have h1 := he.coeff_sum_eq (fun _ => mfderiv (𝓡 m) (𝓡 3) r x a.2) (mem_univ (r x))
    rw [Fin.sum_univ_three] at h1
    have h2 : L x a = (a.1 : ℍ[ℝ]) +
      imQ fun i => he.coeff i (r x) (mfderiv (𝓡 m) (𝓡 3) r x a.2) := rfl
    have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, x))).hasMFDerivAt.prodMk
      ((hr.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp (t, x)
        (hasFDerivAt_snd (p := (t, x))).hasMFDerivAt)
    refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
      L a) h3.mfderiv).trans (Eq.symm (Prod.ext ?_ (.trans ?_ h1.symm))) <;>
      simp only [LinearMap.coe_toContinuousLinearMap', h2]
    · simp [tangentVector, imQ_re]
      rfl
    · simp [tangentVector, imQ_imI, imQ_imJ, imQ_imK]
      rfl

/-- All derivatives of the path of functions `f` are bounded on `S` by multiples of the weight
`w`. -/
def HasPathBound (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (w : ℝ → ℝ) (f : ℝ → Y → W) (S : Set (ℝ × Y)) : Prop :=
  ∀ l, ∃ C, ∀ p ∈ S, ‖pathDerivs e f l p.1 p.2‖ ≤ C * w p.1

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Derivatives of a derivative. -/
theorem pathDerivs_append {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ → Y → W)
    (l l' : List (Fin 4)) : pathDerivs e f (l ++ l') = pathDerivs e (pathDerivs e f l') l := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.cons_append, pathDerivs, ih]

include he in
/-- The components of tangent vectors are unique. -/
theorem injective_tangentVector {p : ℝ × Y} : Function.Injective (tangentVector e p) := by
  have h1 (h : ℍ[ℝ]) : (tangentVector e p h).2 =
      (he.toBasisAt (mem_univ p.2)).equivFun.symm ![h.imI, h.imJ, h.imK] := by
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
    simp only [he.toBasisAt_coe]
    rfl
  intro a b h
  have h2 := (he.toBasisAt (mem_univ p.2)).equivFun.symm.injective
    ((h1 a).symm.trans ((congrArg Prod.snd h).trans (h1 b)))
  exact Quaternion.ext a b (congrArg Prod.fst h) (congrFun h2 0) (congrFun h2 1) (congrFun h2 2)

namespace Ambient

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Ambient e V) {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The retraction onto the product with the line. -/
theorem contMDiffOn_prod : ContMDiffOn 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
    (fun q : ℝ × V => (q.1, A.retract q.2)) (univ ×ˢ A.dom) :=
  contDiff_fst.contMDiff.contMDiffOn.prodMk (A.contMDiffOn_retract.comp
    contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of this retraction. -/
theorem hasMFDerivAt_prod (t : ℝ) {x : V} (hx : x ∈ A.dom) :
    HasMFDerivAt 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q : ℝ × V => (q.1, A.retract q.2)) (t, x)
      (mfderiv 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q : ℝ × V => (q.1, A.retract q.2)) (t, x)) :=
  ((A.contMDiffOn_prod.contMDiffAt ((isOpen_univ.prod A.isOpen_dom).mem_nhds
    ⟨trivial, hx⟩)).mdifferentiableAt (by simp)).hasMFDerivAt

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The embedding of the product with the line. -/
theorem contMDiff_prod_emb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × V) ∞
    fun p : ℝ × Y => (p.1, A.emb p.2) :=
  contMDiff_fst.prodMk_space (A.contMDiff_emb.comp contMDiff_snd)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Functions on the ambient space that are constant along the retraction are smooth. -/
theorem contDiffOn_comp {f : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × V => f q.1 (A.retract q.2)) (univ ×ˢ A.dom) :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn A.contMDiffOn_prod)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Their derivatives. -/
theorem fderiv_comp {f : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) (t : ℝ) {x : V}
    (hx : x ∈ A.dom) (a : ℝ × V) : fderiv ℝ (fun q : ℝ × V => f q.1 (A.retract q.2)) (t, x) a =
      pathDeriv e f t (A.retract x) (A.coframe x a) := by
  have h1 := (hf.mdifferentiableAt (by simp) (x := (t, A.retract x))).hasMFDerivAt
  rw [← mfderiv_eq_fderiv]
  refine (congrArg (fun L : ℝ × V →L[ℝ] W => L a)
    (h1.comp (t, x) (A.hasMFDerivAt_prod t hx)).mfderiv).trans
    (Eq.trans ?_ (pathDeriv_eq_mfderiv (e := e) h1 (A.coframe x a)).symm)
  rw [← A.mfderiv_retract t hx]
  rfl

/-- The tangent vectors of the three-manifold and the line in the ambient space. -/
def frame (y : Y) : ℍ[ℝ] →L[ℝ] ℝ × V :=
  ∑ k, (innerSL ℝ (unit k)).smulRight (pathDeriv e (fun t y => (t, A.emb y)) 0 y (unit k))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- These vectors are the derivatives of the embedding. -/
theorem pathDeriv_emb (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    pathDeriv e (fun t y => (t, A.emb y)) t y h = A.frame y h := by
  have h1 (t : ℝ) : deriv (fun s => (s, A.emb y)) t = (1, 0) :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t _)).deriv
  have h2 (t : ℝ) (i : Fin 3) : frameDeriv e i (fun y => (t, A.emb y)) y =
      (0, frameDeriv e i A.emb y) := by
    have h3 := hasFDerivAt_prodMk_right (𝕜 := ℝ) t (A.emb y)
    refine (FrameHodge.frameDeriv_comp_fderiv (A.contMDiff_emb.mdifferentiableAt (by simp))
      h3.differentiableAt i).trans ?_
    rw [h3.fderiv]
    rfl
  have h3 (h : ℍ[ℝ]) : pathDeriv e (fun t y => (t, A.emb y)) t y h =
      pathDeriv e (fun t y => (t, A.emb y)) 0 y h := by simp only [pathDeriv, h1, h2]
  rw [pathDeriv_eq_sum, frame, sum_apply]
  simp only [h3, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

include he in
/-- The tangent vectors are smooth. -/
theorem contMDiff_frame : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℝ × V) ∞ A.frame := by
  have h1 (k : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × V) ∞ fun y =>
      pathDeriv e (fun t y => (t, A.emb y)) 0 y (unit k) := by
    have h2 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
      contMDiff_const.prodMk contMDiff_id
    have h3 := (contMDiff_pathDeriv he (f := fun t y => (t, A.emb y)) A.contMDiff_prod_emb
      (unit k)).comp h2
    exact h3
  have h2 (k : Fin 4) : ContDiff ℝ ∞ fun a : ℝ × V => (innerSL ℝ (unit k)).smulRight a :=
    (ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] (ℝ × V) (innerSL ℝ (unit k))).contDiff
  exact contMDiff_finsetSum fun k _ => (h2 k).comp_contMDiff (h1 k)

include he in
/-- The components of the tangent vectors. -/
theorem coframe_frame (y : Y) (h : ℍ[ℝ]) : A.coframe (A.emb y) (A.frame y h) = h := by
  have h2 := (A.contMDiff_prod_emb.mdifferentiableAt (by simp) (x := ((0 : ℝ), y))).hasMFDerivAt
  have h4 := hasMFDerivAt_unique ((A.hasMFDerivAt_prod 0 (A.emb_mem y)).comp ((0 : ℝ), y) h2)
    ((hasMFDerivAt_id ((0 : ℝ), y)).congr_of_eventuallyEq (.of_forall fun p => by
      simp [A.retract_emb]))
  have h5 := congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
    L (tangentVector e (0, y) h)) h4
  have h6 := pathDeriv_eq_mfderiv (e := e) (f := fun t y => (t, A.emb y)) h2 h
  rw [pathDeriv_emb] at h6
  have h7 := A.mfderiv_retract 0 (A.emb_mem y) (A.frame y h)
  have h8 := congrArg (fun z => (tangentVector e ((0 : ℝ), z) (A.coframe (A.emb y) (A.frame y h)) :
    ℝ × EuclideanSpace ℝ (Fin 3))) (A.retract_emb y)
  refine injective_tangentVector he (p := (0, y)) (h8.symm.trans (h7.symm.trans (.trans ?_ h5)))
  rw [h6]
  rfl

end Ambient

namespace Ambient

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Ambient e V)
  [NormedAddCommGroup W] [NormedSpace ℝ W] {w : ℝ → ℝ} {S : Set (ℝ × Y)} {K : Set V}

include he in
/-- **Bounds of derivatives** in the ambient space. -/
theorem derivBoundOn_comp {f : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (h : HasPathBound e w f S) (hw : ∀ t, 0 ≤ w t) (hK : IsCompact K) (hKA : K ⊆ A.dom) (N : ℕ) :
    DerivBoundOn N (fun q => w q.1) (fun q : ℝ × V => f q.1 (A.retract q.2))
      {q | q.2 ∈ K ∧ (q.1, A.retract q.2) ∈ S} := by
  have h0 (f : ℝ → Y → W) (h : HasPathBound e w f S) :
      ∃ C, ∀ q : ℝ × V, q ∈ {q : ℝ × V | q.2 ∈ K ∧ (q.1, A.retract q.2) ∈ S} →
        ‖f q.1 (A.retract q.2)‖ ≤ C * w q.1 :=
    (h []).imp fun C hC q hq => hC _ hq.2
  induction N generalizing f with
  | zero => exact .of_norm_le (h0 f h)
  | succ N ih =>
    have hO : IsOpen (univ ×ˢ A.dom : Set (ℝ × V)) := isOpen_univ.prod A.isOpen_dom
    have hSO : {q : ℝ × V | q.2 ∈ K ∧ (q.1, A.retract q.2) ∈ S} ⊆ univ ×ˢ A.dom :=
      fun q hq => ⟨trivial, hKA hq.1⟩
    have h1 (k : Fin 4) := contMDiff_pathDeriv he hf (unit k)
    have h2 (k : Fin 4) := ih (h1 k) fun l => by
      simpa only [pathDerivs_append, pathDerivs] using h (l ++ [k])
    have h3 (k : Fin 4) := (ContinuousLinearMap.compL ℝ (ℝ × V) ℍ[ℝ] ℝ
      (innerSL ℝ (unit k))).contDiff.comp_contDiffOn A.contDiffOn_coframe
    have h4 (k : Fin 4) := ((DerivBoundOn.comp_snd (E := ℝ) (N := N) A.isOpen_dom (h3 k) hK
      hKA).mono_set (S := {q : ℝ × V | q.2 ∈ K ∧ (q.1, A.retract q.2) ∈ S})
        fun q hq => ⟨trivial, hq.1⟩)
    have h5 (k : Fin 4) : ContDiffOn ℝ ∞ _ (univ ×ˢ A.dom : Set (ℝ × V)) :=
      (h3 k).comp contDiffOn_snd fun q hq => hq.2
    set B := ContinuousLinearMap.smulRightL ℝ (ℝ × V) W
    have h7 (k : Fin 4) : ContDiffOn ℝ ∞ (fun q : ℝ × V => pathDeriv e f q.1 (A.retract q.2)
      (unit k)) (univ ×ˢ A.dom) :=
      A.contDiffOn_comp (f := fun t y => pathDeriv e f t y (unit k)) (h1 k)
    have h6 (k : Fin 4) := DerivBoundOn.bilinear hO hSO B (h5 k) (h7 k)
      (fun _ _ => zero_le_one) (fun q _ => hw q.1) (h4 k) (h2 k)
    refine .of_fderiv (h0 f h) ((DerivBoundOn.sum hO hSO Finset.univ (fun k _ =>
      B.isBoundedBilinearMap.contDiff.comp_contDiffOn ((h5 k).prodMk (h7 k)))
        fun k _ => (h6 k).mono_weight (K := 1) (fun q _ => by simpa using hw q.1)
          fun q _ => by simp).congr_eventuallyEq fun q hq => ?_)
    filter_upwards [hO.mem_nhds (hSO hq)] with q hq
    refine ContinuousLinearMap.ext fun a => (A.fderiv_comp hf q.1 hq.2 a).trans ?_
    rw [pathDeriv_eq_sum]
    simp [B]

include he in
/-- **Bounds of derivatives** for functions that are given on the ambient space. -/
theorem hasPathBound [CompactSpace Y] {g : ℝ × V → W} {O : Set (ℝ × V)} (hO : IsOpen O)
    (hOA : O ⊆ univ ×ˢ A.dom) (hg : ContDiffOn ℝ ∞ g O) (hSO : ∀ p ∈ S, (p.1, A.emb p.2) ∈ O)
    (hw : ∀ t, 0 ≤ w t)
    (h : ∀ N, DerivBoundOn N (fun q => w q.1) g ((fun p => (p.1, A.emb p.2)) '' S)) {f : ℝ → Y → W}
    (hf : ∀ p : ℝ × Y, (p.1, A.emb p.2) ∈ O → f p.1 p.2 = g (p.1, A.emb p.2)) :
    HasPathBound e w f S := by
  intro l
  have h1 := A.contMDiff_prod_emb
  have hSO' : (fun p : ℝ × Y => (p.1, A.emb p.2)) '' S ⊆ O := image_subset_iff.2 hSO
  obtain ⟨g', h2, h3, h4⟩ : ∃ g' : ℝ × V → W, ContDiffOn ℝ ∞ g' O ∧
      (∀ N, DerivBoundOn N (fun q => w q.1) g' ((fun p => (p.1, A.emb p.2)) '' S)) ∧
      ∀ p : ℝ × Y, (p.1, A.emb p.2) ∈ O → pathDerivs e f l p.1 p.2 = g' (p.1, A.emb p.2) := by
    induction l with
    | nil => exact ⟨g, hg, h, hf⟩
    | cons k l ih =>
      obtain ⟨g', h2, h3, h4⟩ := ih
      have h5 : ContDiffOn ℝ ∞ (fun x => A.frame (A.retract x) (unit k)) A.dom :=
        (contMDiffOn_iff_contDiffOn.1 ((A.contMDiff_frame he).comp_contMDiffOn
          A.contMDiffOn_retract)).clm_apply contDiffOn_const
      have h6 : ContDiffOn ℝ ∞ (fun q : ℝ × V => A.frame (A.retract q.2) (unit k)) O :=
        h5.comp contDiffOn_snd fun q hq => (hOA hq).2
      refine ⟨fun q => fderiv ℝ g' q (A.frame (A.retract q.2) (unit k)),
        (h2.fderiv_of_isOpen hO (by simp)).clm_apply h6, fun N => ?_, fun p hp => ?_⟩
      · have h7 := DerivBoundOn.bilinear hO hSO' (.id ℝ (ℝ × V →L[ℝ] W))
          (h2.fderiv_of_isOpen hO (by simp)) h6 (fun q _ => hw q.1) (fun _ _ => zero_le_one)
          (h3 (N + 1)).fderiv ((DerivBoundOn.comp_snd A.isOpen_dom h5
            (isCompact_range A.contMDiff_emb.continuous) (range_subset_iff.2 A.emb_mem)).mono_set
              (image_subset_iff.2 fun p _ => ⟨trivial, p.2, rfl⟩))
        simpa using h7
      · have h7 := h1.continuous.continuousAt.eventually (hO.mem_nhds hp)
        refine (congrFun (pathDeriv_congr (g := fun t y => g' (t, A.emb y)) (h7.mono h4))
          _).trans ?_
        rw [pathDeriv_comp (f := fun t y => (t, A.emb y)) (h1.mdifferentiableAt (by simp))
          ((h2.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)), pathDeriv_emb]
        simp only [A.retract_emb]
  obtain ⟨C, hC⟩ := (h3 0).exists_norm_le
  exact ⟨C, fun p hp => (h4 p (hSO p hp)).symm ▸ hC _ ⟨p, hp, rfl⟩⟩

end Ambient

end SeibergWitten.VortexSurface
