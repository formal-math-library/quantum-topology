/-
The first order variation of the curves at hyperbolic and elliptic crossings.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Lemmas.Manifold.C1Paths
import Canon.Lemmas.SkeinCount.Adapted.Family
import Canon.Lemmas.SkeinCount.NodeSigns.Degeneration
import Canon.Lemmas.SkeinCount.Stability.BoundaryHit
import Canon.Lemmas.SkeinCount.Walls.Direction

/-!
# The first order variation at a crossing

At a crossing the tangent vectors of the curve and the first order variation of the one-parameter
family of curves span a tangent space together.  At a hyperbolic crossing, for the vectors along the
boundary, it is that of the Lagrangian.  At an elliptic one, with the vectors tangent to the
Lagrangian, it is that of `X`.

## Main definitions

* `SkeinsOnBranes.IsFamilyAbout`: the one-parameter family of the curves about one of them.
* `SkeinsOnBranes.variation`: its first order variation at a point.

## Main results

* `SkeinsOnBranes.IsHyperbolicCrossing.span_variation_eq_range`.
* `SkeinsOnBranes.IsEllipticCrossing.sup_span_variation_eq_top`.
* `SkeinsOnBranes.IsFamilyAbout.im_mfderiv_variation`: the speed of the variation in the third
  coordinate of an elliptic crossing.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff
open Canon.Models.CayleyDisc (planeCoord planeCoord_apply)

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {P Ω R : Type*} [TopologicalSpace Ω]

/-- The **first order variation** at the point `p` of the maps `v t` at the time `t₀`. -/
def variation {S : Type} (v : ℝ → S → X) (t₀ : ℝ) (p : S) : E :=
  (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => v t p) t₀) 1

/-- The maps `v t` are **the family of the curves about** `c` at the times near `t₀`: they are
differentiable in both variables, `v t₀` is the map of `c`, and `v t` is, after a diffeomorphism of
the domains, the map of a curve of the time `t`, which tends to `c`. -/
structure IsFamilyAbout (curve : Ω → NodalMap E X) (moduli : P → Set Ω) (γ : ℝ → P) (t₀ : ℝ) (c : Ω)
    (v : ℝ → (curve c).carrier → X) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) 1 (uncurry v)
  eq_toFun : v t₀ = (curve c).toFun
  exists_curve : ∃ a : ℝ → Ω, Tendsto a (𝓝 t₀) (𝓝 c) ∧ ∀ᶠ t in 𝓝 t₀, a t ∈ moduli (γ t) ∧
    ∃ e : (curve c).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (curve (a t)).carrier,
      ∀ p, (curve (a t)).toFun (e p) = v t p

variable {curve : Ω → NodalMap E X} {moduli : P → Set Ω} {γ : ℝ → P} {t₀ : ℝ} {c : Ω}
  {v : ℝ → (curve c).carrier → X}

namespace IsFamilyAbout

variable (hv : IsFamilyAbout curve moduli γ t₀ c v)
include hv

/-- The maps depend continuously on the time and the point. -/
theorem continuous : Continuous (uncurry v) :=
  hv.contMDiff.continuous

/-- The path of a point is differentiable. -/
theorem mdifferentiableAt (p : (curve c).carrier) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => v t p) t₀ :=
  (hv.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable one_ne_zero t₀

/-- Where there is one curve near `c` at each time, the maps of the family are those of these
curves. -/
theorem eventually_exists_diffeomorph {a : ℝ → Ω} {O : Set Ω} {T : Set ℝ} (hO : IsOpen O)
    (hc : c ∈ O) (hT : T ∈ 𝓝 t₀) (ha : ∀ t ∈ T, O ∩ moduli (γ t) = {a t}) :
    ∀ᶠ t in 𝓝 t₀, ∃ e : (curve c).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (curve (a t)).carrier,
      ∀ p, (curve (a t)).toFun (e p) = v t p := by
  obtain ⟨a', hlim, hev⟩ := hv.exists_curve
  filter_upwards [hev, hlim.eventually (hO.mem_nhds hc), hT] with t ht hOt htT
  have h1 : a' t = a t := (ha t htT).subset ⟨hOt, ht.1⟩
  exact h1 ▸ ht.2

end IsFamilyAbout

/-- Where a curve is the model of an elliptic crossing, its tangent vectors are `(z, -i z, 0)`, and
`z` preserves the orientation of the curve. -/
theorem NodalMap.exists_mfderiv_eq_ellipticBranch {u : NodalMap E X} {U : Set X}
    {Φ : X → Fin 3 → ℂ} {r : ℝ} (hu : u.IsModelPiece U Φ univ fun _ : Unit => ellipticBranch r)
    {p : u.carrier} (hp : u.toFun p ∈ U)
    (hΦ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun p)) :
    ∃ A : ℂ ≃ₗ[ℝ] ℂ, 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
      (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p x)) =
        ![A (planeCoord x), -Complex.I * A (planeCoord x), 0] := by
  obtain ⟨ψ, hψ⟩ := NodalMap.isModelPiece_iff.1 hu
  obtain ⟨i, z₀, -, rfl⟩ := mem_iUnion.1 (hψ.iUnion_image.symm.subset hp)
  have hψd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) z₀ :=
    ((hψ.contMDiffOn i).contMDiffAt univ_mem).mdifferentiableAt (by simp)
  have h1 := hΦ.hasMFDerivAt.comp z₀
    (((u.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt).comp z₀ hψd.hasMFDerivAt)
  rw [show Φ ∘ u.toFun ∘ ψ i = ellipticBranch r from
    funext fun z => hψ.eq_model i z (mem_univ z)] at h1
  set A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ i) z₀
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (ψ i z₀)
  set D : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun (ψ i z₀))
  have h2 : HasFDerivAt (ellipticBranch r) (D.comp (L.comp A)) z₀ := h1.hasFDerivAt
  have h3 : HasFDerivAt (𝕜 := ℝ) (ellipticBranch r) (ContinuousLinearMap.pi
      ![ContinuousLinearMap.id ℝ ℂ, -Complex.I • ContinuousLinearMap.id ℝ ℂ, 0]) z₀ := by
    refine hasFDerivAt_pi.2 fun k => ?_
    fin_cases k
    · exact hasFDerivAt_id z₀
    · exact (hasFDerivAt_id z₀).const_smul (-Complex.I)
    · exact hasFDerivAt_const _ z₀
  have h4 := hψ.hasFDerivWithinAt_coord (i := i) (mem_univ z₀)
  rw [mfderivWithin_univ, hasFDerivWithinAt_univ] at h4
  have h5 : 0 < LinearMap.det (planeCoord.comp A : ℂ →ₗ[ℝ] ℂ) :=
    (hψ.det_pos i z₀ (by simp)).trans_eq (congrArg ContinuousLinearMap.det h4.fderiv)
  let Q := LinearMap.equivOfDetNeZero (planeCoord.comp A : ℂ →ₗ[ℝ] ℂ) h5.ne'
  refine ⟨Q.symm,
    pos_of_mul_pos_left (one_pos.trans_eq (LinearEquiv.det_symm_mul_det Q).symm) h5.le, fun x => ?_⟩
  have h6 : A (Q.symm (planeCoord x)) = x := by
    obtain ⟨h7, h8⟩ := Complex.mk.inj ((planeCoord_apply _).symm.trans
      ((Q.apply_symm_apply (planeCoord x)).trans (planeCoord_apply x)))
    ext k
    fin_cases k
    exacts [h8, h7]
  have h7 := DFunLike.congr_fun (h2.unique h3) (Q.symm (planeCoord x))
  refine (congrArg (fun y => D (L y)) h6.symm).trans (h7.trans ?_)
  funext k
  fin_cases k <;> simp

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- In an adapted chart the vectors tangent to the Lagrangian are the real ones. -/
theorem BraneFamily.IsAdaptedChart.mem_range_iff {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
    {Φ : X → Fin 3 → ℂ} (h : B.IsAdaptedChart s U Φ) {m : M} (hm : B.map s m ∈ U) {x : E} :
    x ∈ LinearMap.range (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) (B.map s) m).toLinearMap ↔
      ∀ i, ((show E →L[ℝ] Fin 3 → ℂ from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)) x i).im = 0 := by
  set D : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
  set L : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) m
  set K : F →L[ℝ] Fin 3 → ℝ := mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ) m
  have hL := ((B.contMDiff_map_time s).contMDiffAt (x := m)).mdifferentiableAt (by simp)
  have hcomp : ∀ f, D (L f) = realIncl (K f) := by
    have h1 : (Φ ∘ B.map s) =ᶠ[𝓝 m] realIncl ∘ B.lagrangianCoord s Φ := by
      filter_upwards [(B.contMDiff_map_time s).continuous.continuousAt.preimage_mem_nhds
        (h.1.mem_nhds hm)] with m' hm'
      exact h.chart_map_eq hm'
    have h2 := h1.mfderiv_eq (I := IM) (I' := 𝓘(ℝ, Fin 3 → ℂ))
    rw [mfderiv_comp m (h.isPointChart.mdifferentiableAt hm) hL, mfderiv_comp m
      realIncl.mdifferentiableAt ((h.contMDiffAt_lagrangianCoord hm).mdifferentiableAt (by simp)),
      ContinuousLinearMap.mfderiv_eq] at h2
    exact fun f => DFunLike.congr_fun h2 f
  constructor
  · rintro ⟨f, rfl⟩ i
    exact (congrArg (fun z => (z i).im) (hcomp f)).trans (realIncl_im _ i)
  · intro hx
    obtain ⟨f, hf⟩ := (h.bijective_mfderiv_lagrangianCoord hm).2 (realCoord (D x))
    refine ⟨f, (h.isPointChart.bijective_mfderiv hm).1 ?_⟩
    exact (hcomp f).trans ((congrArg realIncl hf).trans (realIncl_realCoord hx))

variable {B : RadialBraneFamily σ IM M} [Ring R] {time : P → ℝ} {w : P → Ω → R}

/-- In the coordinates of an elliptic crossing the variation of the family moves the third
coordinate with the speed of the change of time `g`. -/
theorem IsFamilyAbout.im_mfderiv_variation (hv : IsFamilyAbout curve moduli γ t₀ c v)
    {a : ℝ → Ω} {O : Set Ω} {T : Set ℝ} {g : ℝ → ℝ} {U : ℝ → Set X} {Φ : ℝ → X → Fin 3 → ℂ}
    (ha : a t₀ = c) (hO : IsOpen O) (hg : IsTimeChange g T t₀)
    (hΦ : IsMovingChart B.toBraneFamily time γ T U Φ)
    (hall : ∀ t ∈ T, O ∩ moduli (γ t) = {a t} ∧
      (curve (a t)).IsModelPiece (U t) (Φ t) univ fun _ : Unit => ellipticBranch (g t))
    {p : (curve c).carrier} (hU : (curve c).toFun p ∈ U t₀) {m : M}
    (hm : B.map (time (γ t₀)) m = (curve c).toFun p)
    (hy : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => B.map (time (γ t)) m) t₀) :
    ((show E →L[ℝ] Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ t₀) ((curve c).toFun p))
      (variation v t₀ p - variation (fun t => B.map (time (γ t))) t₀ m) 2).im = deriv g t₀ := by
  obtain ⟨hTo, hTt, -⟩ := hg
  obtain ⟨hch, hopen, hcont⟩ := hΦ
  have hC1 := ChartFamily.tendstoC1At_chart (τ := fun t => time (γ t)) hopen
    (fun t ht x => ⟨fun hx => ⟨ht, hx⟩, And.right⟩) (hcont.mono fun q hq => hq.2) hch hTt hU
  rw [hTo.nhdsWithin_eq hTt] at hC1
  have hd := hC1.hasDerivAt_sub (x := fun t => v t p) (y := fun t => B.map (time (γ t)) m)
    (congrFun hv.eq_toFun p) hm (hv.mdifferentiableAt p) hy
  have hev : (fun t => ((Φ t (v t p) - Φ t (B.map (time (γ t)) m)) 2).im) =ᶠ[𝓝 t₀] g := by
    have h1 : ∀ᶠ t in 𝓝 t₀, (t, v t p) ∈ {q : ℝ × X | q.1 ∈ T ∧ q.2 ∈ U q.1} :=
      (continuous_id.prodMk (hv.continuous.comp (continuous_id.prodMk continuous_const))
        ).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds ⟨hTt, show v t₀ p ∈ U t₀ from (congrFun hv.eq_toFun p).symm ▸ hU⟩)
    have h2 : ∀ᶠ t in 𝓝 t₀, (t, B.map (time (γ t)) m) ∈ {q : ℝ × X | q.1 ∈ T ∧ q.2 ∈ U q.1} :=
      (continuousAt_id.prodMk hy.continuousAt).preimage_mem_nhds
        (hopen.mem_nhds ⟨hTt, hm.symm ▸ hU⟩)
    filter_upwards [h1, h2, hv.eventually_exists_diffeomorph hO
      ((hall t₀ hTt).1.symm.subset ha.symm).1 (hTo.mem_nhds hTt) fun t ht => (hall t ht).1]
      with t ht ht' ⟨e, he⟩
    obtain ⟨ψ, hψ⟩ := NodalMap.isModelPiece_iff.1 (hall t ht.1).2
    obtain ⟨i, z, hz, hzp⟩ := mem_iUnion.1 (hψ.iUnion_image.symm.subset
      (show (curve (a t)).toFun (e p) ∈ U t from (he p).symm ▸ ht.2))
    have h3 : Φ t (v t p) = ellipticBranch (g t) z := by
      rw [← he p, ← hzp]
      exact hψ.eq_model i z hz
    have h4 := ((hch t ht.1).2.2.2.2.1 _ ht'.2).1 ⟨m, rfl⟩ 2
    simp [h3, h4, ellipticBranch]
  exact (((Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 2)
    ).hasFDerivAt.comp_hasDerivAt t₀ hd).congr_of_eventuallyEq hev.symm).deriv.symm

/-- **The first order variation at an elliptic crossing.**  Where the curve meets the Lagrangian, no
direction of `X` is missed by the following three taken together: the directions tangent to the
curve, those tangent to the Lagrangian, and the variation of the family to first order, from which
the variation of the Lagrangian is subtracted if it moves. -/
theorem IsEllipticCrossing.sup_span_variation_eq_top
    (h : IsEllipticCrossing B.toBraneFamily time curve moduli w γ t₀ c)
    (hv : IsFamilyAbout curve moduli γ t₀ c v)
    (hτ : DifferentiableAt ℝ (fun t => time (γ t)) t₀) {p : (curve c).carrier}
    (hp : p ∈ (𝓡∂ 2).interior (curve c).carrier) {m : M}
    (hm : B.map (time (γ t₀)) m = (curve c).toFun p) :
    LinearMap.range (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (curve c).toFun p).toLinearMap ⊔
      LinearMap.range (show F →L[ℝ] E from
        mfderiv IM 𝓘(ℝ, E) (B.map (time (γ t₀))) m).toLinearMap ⊔
      Submodule.span ℝ {variation v t₀ p - variation (fun t => B.map (time (γ t))) t₀ m} = ⊤ := by
  obtain ⟨-, p₀, -, -, hoff, -, hdeg⟩ := h
  obtain rfl : p = p₀ := by
    by_contra hne
    exact (hoff.2.2 p ⟨hp, hne⟩).1 ⟨m, hm⟩
  obtain ⟨a, b, O, r, T, W, ε, g, U, Φ, ha₀, -, -, -, hO, -, hg, hΦ, hnode, hall⟩ := hdeg
  have hTt : t₀ ∈ T := hg.2.1
  have hU : (curve c).toFun p ∈ U t₀ := hnode p (Sym2.mem_mk_left _ _)
  have hch := hΦ.1 t₀ hTt
  set D : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ t₀) ((curve c).toFun p)
  set δ : E := variation v t₀ p - variation (fun t => B.map (time (γ t))) t₀ m
  have hy : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => B.map (time (γ t)) m) t₀ := by
    have h1 := (B.contMDiff_map.contMDiffAt (x := (time (γ t₀), m))).mdifferentiableAt (by simp)
    exact h1.comp t₀ (f := fun t => (time (γ t), m))
      (hτ.mdifferentiableAt.prodMk mdifferentiableAt_const)
  have hDδ : (D δ 2).im ≠ 0 := (hv.im_mfderiv_variation ha₀ (hO false) hg hΦ
    (fun t ht => ⟨(hall t ht).1, (hall t ht).2.2.1⟩) hU hm hy).trans_ne hg.2.2.2.2.2
  obtain ⟨A, -, hA⟩ := NodalMap.exists_mfderiv_eq_ellipticBranch (ha₀ ▸ (hall t₀ hTt).2.2.1) hU
    (hch.isPointChart.mdifferentiableAt hU)
  refine Submodule.eq_top_iff'.2 fun y => ?_
  set κ : ℝ := (D y 2).im / (D δ 2).im
  set z := A.symm ⟨-(D (y - κ • δ) 1).im, (D (y - κ • δ) 0).im⟩ with hz
  set x := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (curve c).toFun p) !₂[z.im, z.re]
  have hx : D x = ![A z, -Complex.I * A z, 0] :=
    (hA _).trans (by rw [show planeCoord !₂[z.im, z.re] = z from planeCoord_apply _])
  have hL : y - κ • δ - x ∈ LinearMap.range (show F →L[ℝ] E from
      mfderiv IM 𝓘(ℝ, E) (B.map (time (γ t₀))) m).toLinearMap := by
    refine (hch.mem_range_iff (hm.symm ▸ hU)).2 fun k => ?_
    rw [hm]
    show (D (y - κ • δ - x) k).im = 0
    rw [map_sub, hx, hz, A.apply_symm_apply]
    fin_cases k
    · simp
    · simp
    · simp [κ, hDδ]
  have he : y = x + (y - κ • δ - x) + κ • δ := by abel
  rw [he]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨_, rfl⟩ hL)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self δ))

/-- Near a hyperbolic crossing the centre of a branch stays on this branch, as the family moves: its
third coordinate is the height of the branch, and its coordinates are real. -/
private theorem eventually_height {a : ℝ → Ω} {T : Set ℝ} {g : ℝ → ℝ} {U : ℝ → Set X}
    {Φ : ℝ → X → Fin 3 → ℂ} (hv : IsFamilyAbout curve moduli γ t₀ c v)
    (hfam : ∀ᶠ t in 𝓝 t₀, ∃ e : (curve c).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (curve (a t)).carrier,
      ∀ p, (curve (a t)).toFun (e p) = v t p)
    (hopen : IsOpen {q : ℝ × X | q.1 ∈ T ∧ q.2 ∈ U q.1}) (ht₀ : t₀ ∈ T)
    (hch : ∀ t ∈ T, B.IsAdaptedChart (time (γ t)) (U t) (Φ t))
    (hcont : ∀ x ∈ U t₀, Tendsto (fun q : ℝ × X => Φ q.1 q.2) (𝓝 t₀ ×ˢ 𝓝 x) (𝓝 (Φ t₀ x)))
    (hmod : ∀ t ∈ T, (curve (a t)).IsModelPiece (U t) (Φ t) upperPlane (hyperbolicBranches (g t)))
    {ψ : Bool → ℂ → (curve c).carrier}
    (hψ : (curve c).IsModelParam (U t₀) (Φ t₀) upperPlane (hyperbolicBranches 0) ψ) (i : Bool) :
    ∀ᶠ t in 𝓝 t₀, Φ t (v t (ψ i 0)) 2 = hyperbolicBranches (g t) i 0 2 ∧
      ∀ k, (Φ t (v t (ψ i 0)) k).im = 0 := by
  set I : Set ℂ := Complex.ofReal '' Icc 0 1
  have hI : I ⊆ upperPlane := by
    rintro _ ⟨x, -, rfl⟩
    exact (Complex.ofReal_im x).ge
  have h0 : (0 : ℂ) ∈ I := ⟨0, by simp, by simp⟩
  have h1 : (1 : ℂ) ∈ I := ⟨1, by simp, by simp⟩
  have hψc : ContinuousOn (ψ i) I := (hψ.contMDiffOn i).continuousOn.mono hI
  have hK : IsCompact (ψ i '' I) :=
    (isCompact_Icc.image Complex.continuous_ofReal).image_of_continuousOn hψc
  have hKc : IsPreconnected (ψ i '' I) :=
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).image _ hψc
  have hmem : ∀ z ∈ I, v t₀ (ψ i z) ∈ U t₀ := fun z hz =>
    (congrFun hv.eq_toFun _).symm ▸ hψ.toFun_mem (hI hz)
  have hin : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ ψ i '' I, (t, v t p) ∈ {q : ℝ × X | q.1 ∈ T ∧ q.2 ∈ U q.1} := by
    refine hK.eventually_forall_of_forall_eventually ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (continuous_fst.prodMk hv.continuous).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds ⟨ht₀, hmem z hz⟩)
  -- a second point of the branch tells it from the other
  have hne : ∀ᶠ t in 𝓝 t₀, Φ t (v t (ψ i 1)) (cond i 1 0) ≠ 0 := by
    have h2 : Tendsto (fun t => Φ t (v t (ψ i 1)) (cond i 1 0)) (𝓝 t₀)
        (𝓝 (Φ t₀ (v t₀ (ψ i 1)) (cond i 1 0))) := by
      have h3 : Tendsto (fun t => v t (ψ i 1)) (𝓝 t₀) (𝓝 (v t₀ (ψ i 1))) :=
        (hv.continuous.comp (continuous_id.prodMk continuous_const)).tendsto t₀
      exact ((continuous_apply _).tendsto _).comp
        ((hcont _ (hmem 1 h1)).comp (tendsto_id.prodMk h3))
    refine h2.eventually_ne ?_
    rw [congrFun hv.eq_toFun, hψ.eq_model i 1 (hI h1)]
    cases i <;> simp [hyperbolicBranches]
  filter_upwards [hfam, hin, hne] with t ⟨e, he⟩ hint hnet
  have htT : t ∈ T := (hint _ ⟨0, h0, rfl⟩).1
  have hΦ : ContinuousOn (Φ t) (U t) := (hch t htT).2.2.1.continuousOn
  obtain ⟨θ, hθ⟩ := NodalMap.isModelPiece_iff.1 (hmod t htT)
  have hbranch : ∀ p, v t p ∈ U t → ∃ j, ∃ z ∈ upperPlane, θ j z = e p ∧
      Φ t (v t p) = hyperbolicBranches (g t) j z := fun p hp => by
    obtain ⟨j, z, hz, hzp⟩ := mem_iUnion.1 (hθ.iUnion_image.symm.subset
      (show (curve (a t)).toFun (e p) ∈ U t from (he p).symm ▸ hp))
    exact ⟨j, z, hz, hzp, by rw [← he p, ← hzp]; exact hθ.eq_model j z hz⟩
  refine ⟨?_, fun k => ?_⟩
  · have hc : ContinuousOn (fun p => Φ t (v t p) 2) (ψ i '' I) :=
      (continuous_apply 2).comp_continuousOn (hΦ.comp
        (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun p hp => (hint p hp).2)
    have hT : MapsTo (fun p => Φ t (v t p) 2) (ψ i '' I) {0, -(g t : ℂ)} := fun p hp => by
      obtain ⟨j, z, -, -, hj⟩ := hbranch p (hint p hp).2
      cases j <;> simp [hj, hyperbolicBranches]
    refine (hKc.constant_of_mapsTo (Set.toFinite _).isDiscrete hc hT (mem_image_of_mem (ψ i) h0)
      (mem_image_of_mem (ψ i) h1)).trans ?_
    obtain ⟨j, z, hz, -, hj⟩ := hbranch (ψ i 1) (hint _ ⟨1, h1, rfl⟩).2
    rw [hj] at hnet ⊢
    cases i <;> cases j <;> simp_all [hyperbolicBranches]
  · obtain ⟨j, z, hz, hzp, hj⟩ := hbranch (ψ i 0) (hint _ ⟨0, h0, rfl⟩).2
    have hb : ψ i 0 ∈ (𝓡∂ 2).boundary (curve c).carrier :=
      (hψ.mem_boundary_iff (isModelDomain_hyperbolicBranches 0) (hch t₀ ht₀).1
        (hch t₀ ht₀).2.2.1.continuousOn (hI h0)).2 (by simp [interior_upperPlane])
    have hb' : θ j z ∈ (𝓡∂ 2).boundary (curve (a t)).carrier := by
      rw [hzp]
      exact (e.preimage_boundary (by simp)).symm.subset hb
    rw [hj]
    exact (isModelDomain_hyperbolicBranches (g t) j).im_eq_zero z hz
      ((hθ.mem_boundary_iff (isModelDomain_hyperbolicBranches (g t)) (hch t htT).1 hΦ hz).1 hb') k

/-- **The frame of a hyperbolic crossing.**  In coordinates at the node the tangent vectors of the
boundary at its two points and the first order variation of the family, that of the one point less
that of the other, are the rows of a real matrix `A` with `det A ≠ 0`.  The weights of the smoothed
curves are those of the curves near `c`, times the sign of `-det A (t - t₀)`. -/
theorem IsHyperbolicCrossing.exists_frame (h :
    IsHyperbolicCrossing B.toBraneFamily time curve moduli w γ t₀ c)
    (hv : IsFamilyAbout curve moduli γ t₀ c v) {p q : (curve c).carrier} (hpq : p ≠ q)
    (he : (curve c).toFun p = (curve c).toFun q) :
    ∃ (U : Set X) (Φ : X → Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℝ),
      B.IsAdaptedChart (time (γ t₀)) U Φ ∧ (curve c).toFun p ∈ U ∧ A.det ≠ 0 ∧
      (∀ i, (show E →L[ℝ] Fin 3 → ℂ from
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ ((curve c).toFun p))
        (![(curve c).partialDeriv p 1, (curve c).partialDeriv q 1,
          variation v t₀ p - variation v t₀ q] i) = realIncl (A i)) ∧
      ∃ c₁, (curve c₁).IsomorphicWithNodes (curve c) {s(p, q)} ∧ ∃ N ∈ 𝓝 c, ∃ N₁ ∈ 𝓝 c₁,
        ∀ᶠ t in 𝓝[≠] t₀, ∀ a ∈ N ∩ moduli (γ t), ∀ b ∈ N₁ ∩ moduli (γ t), ∀ ε : ℤˣ,
          0 < (ε : ℝ) * (A.det * (t - t₀)) → w (γ t) b = -ε • w (γ t) a := by
  obtain ⟨-, -, -, p₀, q₀, hpq₀, -, -, huniq, -, hdeg⟩ := h
  obtain ⟨a, O, T, g, U, Φ, ha₀, hO, ⟨hTo, hTt, -, -, hg₀, hg'⟩, ⟨hch, hopen, hcont⟩, hnode, hall,
    c₁, hc₁, N, hN, N₁, hN₁, hw⟩ := hdeg.exists_weight_eq
  have hT : T ∈ 𝓝 t₀ := hTo.mem_nhds hTt
  have hs : s(p, q) = s(p₀, q₀) := ((huniq p q).1 he).resolve_left hpq
  have hU : (curve c).toFun p ∈ U t₀ := hnode p (hs ▸ Sym2.mem_mk_left p q)
  have hC1 : ∀ x ∈ U t₀, Manifold.TendstoC1At 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (𝓝 t₀) Φ (Φ t₀) x :=
    fun x hx => by
      have := ChartFamily.tendstoC1At_chart (τ := fun t => time (γ t)) hopen
        (fun t ht x => ⟨fun hx => ⟨ht, hx⟩, And.right⟩) (hcont.mono fun q hq => hq.2) hch hTt hx
      rwa [hTo.nhdsWithin_eq hTt] at this
  set D : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ t₀) ((curve c).toFun p)
  set δ : E := variation v t₀ p - variation v t₀ q
  have hd := (hC1 _ hU).hasDerivAt_sub (x := fun t => v t p) (y := fun t => v t q)
    (congrFun hv.eq_toFun p) ((congrFun hv.eq_toFun q).trans he.symm) (hv.mdifferentiableAt p)
    (hv.mdifferentiableAt q)
  have hfam := hv.eventually_exists_diffeomorph hO ((hall t₀ hTt).1.symm.subset ha₀.symm).1 hT
    fun t ht => (hall t ht).1
  have hmod : (curve c).IsModelPiece (U t₀) (Φ t₀) upperPlane (hyperbolicBranches 0) :=
    hg₀ ▸ ha₀ ▸ (hall t₀ hTt).2
  obtain ⟨ψ, hψ⟩ := NodalMap.isModelPiece_iff.1 hmod
  have hheight := eventually_height hv hfam hopen hTt hch (fun x hx => (hC1 x hx).tendsto)
    (fun t ht => (hall t ht).2) hψ
  -- the two points are the centres of the two branches
  obtain ⟨i, rfl, rfl⟩ : ∃ i : Bool, p = ψ i 0 ∧ q = ψ (!i) 0 := by
    have h0 : (0 : ℂ) ∈ upperPlane := le_refl (0 : ℝ)
    have h1 : (curve c).toFun (ψ false 0) = (curve c).toFun (ψ true 0) :=
      (hch t₀ hTt).2.1.injOn (hψ.toFun_mem h0) (hψ.toFun_mem h0) (by
        rw [hψ.eq_model false 0 h0, hψ.eq_model true 0 h0]
        simp [hyperbolicBranches])
    have h2 : ψ false 0 ≠ ψ true 0 := fun h2 => Bool.false_ne_true
      (congrArg Prod.fst (hψ.injOn (x₁ := (false, 0)) h0 (x₂ := (true, 0)) h0 h2))
    rcases Sym2.eq_iff.1 (hs.trans (((huniq _ _).1 h1).resolve_left h2).symm) with ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [⟨false, h, h'⟩, ⟨true, h, h'⟩]
  have hDδ : (D δ 2).re = cond i (-1) 1 * deriv g t₀ ∧ ∀ k, (D δ k).im = 0 := by
    let π (k : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) k
    refine ⟨?_, fun k => ?_⟩
    · have h1 := (Complex.reCLM.comp (π 2)).hasFDerivAt.comp_hasDerivAt t₀ hd
      have h2 : (fun t => ((Φ t (v t (ψ i 0)) - Φ t (v t (ψ (!i) 0))) 2).re) =ᶠ[𝓝 t₀]
          fun t => cond i (-1) 1 * g t := by
        filter_upwards [hheight i, hheight (!i)] with t ht ht'
        rw [Pi.sub_apply, ht.1, ht'.1]
        cases i <;> simp [hyperbolicBranches]
      exact (h1.congr_of_eventuallyEq h2.symm).deriv.symm.trans (deriv_const_mul_field _)
    · have h1 := (Complex.imCLM.comp (π k)).hasFDerivAt.comp_hasDerivAt t₀ hd
      have h2 : (fun t => ((Φ t (v t (ψ i 0)) - Φ t (v t (ψ (!i) 0))) k).im) =ᶠ[𝓝 t₀]
          fun _ => 0 := by
        filter_upwards [hheight i, hheight (!i)] with t ht ht'
        rw [Pi.sub_apply, Complex.sub_im, ht.2, ht'.2, sub_zero]
      exact (h1.congr_of_eventuallyEq h2.symm).deriv.symm.trans (deriv_const _ _)
  obtain ⟨l, hl, hdir⟩ :=
    hψ.exists_pos_smul_partialDeriv_branch (hch t₀ hTt).1 (hch t₀ hTt).2.2.1 i 0
  obtain ⟨l', hl', hdir'⟩ :=
    hψ.exists_pos_smul_partialDeriv_branch (hch t₀ hTt).1 (hch t₀ hTt).2.2.1 (!i) 0
  simp only [Complex.ofReal_zero] at hdir hdir'
  rw [← he] at hdir'
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![l • cond i ![0, -1, 0] ![1, 0, 0],
    l' • cond i ![1, 0, 0] ![0, -1, 0], realCoord (D δ)]
  have hA : A.det = -(l * l' * deriv g t₀) := by
    have h2 : realCoord (D δ) 2 = cond i (-1) 1 * deriv g t₀ := hDδ.1
    rw [Matrix.det_fin_three]
    cases i <;> simp [A, h2]
  refine ⟨U t₀, Φ t₀, A, hch t₀ hTt, hU, ?_, fun k => ?_, c₁, hs ▸ hc₁, N, hN, N₁, hN₁, ?_⟩
  · rw [hA]
    exact neg_ne_zero.2 (mul_ne_zero (mul_pos hl hl').ne' hg')
  · fin_cases k
    · refine hdir.trans (funext fun j => ?_)
      cases i <;> fin_cases j <;> simp [A, realIncl]
    · refine hdir'.trans (funext fun j => ?_)
      cases i <;> fin_cases j <;> simp [A, realIncl]
    · exact (realIncl_realCoord hDδ.2).symm
  · filter_upwards [hw] with t ht x hx y hy ε hε
    refine ht x hx y hy (-ε) (pos_of_mul_pos_right (a := l * l') ?_ (mul_pos hl hl').le)
    rw [hA] at hε
    push_cast
    linarith

/-- **The first order variation at a hyperbolic crossing.**  At the two boundary points with one
image the tangent vectors of the boundary, together with the first order variation of the family,
that of the one point less that of the other, span the tangent space of the Lagrangian. -/
theorem IsHyperbolicCrossing.span_variation_eq_range
    (h : IsHyperbolicCrossing B.toBraneFamily time curve moduli w γ t₀ c)
    (hv : IsFamilyAbout curve moduli γ t₀ c v) {p q : (curve c).carrier} (hpq : p ≠ q)
    (he : (curve c).toFun p = (curve c).toFun q) {m : M}
    (hm : B.map (time (γ t₀)) m = (curve c).toFun p) :
    Submodule.span ℝ {(curve c).partialDeriv p 1, (curve c).partialDeriv q 1,
        variation v t₀ p - variation v t₀ q} =
      LinearMap.range (show F →L[ℝ] E from
        mfderiv IM 𝓘(ℝ, E) (B.map (time (γ t₀))) m).toLinearMap := by
  obtain ⟨U, Φ, A, hch, hU, hA, hD, -⟩ := h.exists_frame hv hpq he
  set D : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ ((curve c).toFun p)
  set f : Fin 3 → E := ![(curve c).partialDeriv p 1, (curve c).partialDeriv q 1,
    variation v t₀ p - variation v t₀ q]
  have hf : LinearIndependent ℝ f := by
    refine .of_comp (realCoord.comp D).toLinearMap ?_
    rw [show ⇑(realCoord.comp D).toLinearMap ∘ f = A.row from
      funext fun i => (congrArg realCoord (hD i)).trans (realCoord_realIncl _)]
    exact Matrix.linearIndependent_rows_of_det_ne_zero hA
  have hrange : {(curve c).partialDeriv p 1, (curve c).partialDeriv q 1,
      variation v t₀ p - variation v t₀ q} = range f := by
    simp only [f, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
  rw [hrange]
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    refine (hch.mem_range_iff (hm.symm ▸ hU)).2 fun k => ?_
    rw [hm]
    exact (congrArg (fun z => (z k).im) (hD i)).trans (realIncl_im _ k)
  · rw [finrank_span_eq_card hf, Fintype.card_fin]
    exact ((LinearMap.finrank_range_of_inj ((B.isLagrangian _).1.injective_mfderiv m)).trans
      B.finrank_eq_three).symm

end SkeinsOnBranes
