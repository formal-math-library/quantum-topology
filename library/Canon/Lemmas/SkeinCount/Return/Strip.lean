/-
The strip swept out by moving the boundary of a curve in the Lagrangian.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop
import Canon.Lemmas.SkeinCount.Bands.Near
import Canon.Lemmas.SkeinCount.Return.Lifts
import Canon.Lemmas.SkeinCount.Return.Number
import Canon.Lemmas.SkeinCount.Return.Sign

/-!
# Moving the boundary of a curve

The boundary of a curve is moved along a fixed vector in the cover of the solid torus.

## Main definitions

* `SkeinsOnBranes.BraneFamily.sweep`: the strip swept out in the Lagrangian.

## Main results

* `SkeinsOnBranes.NodalMap.PassesAt.exists_direction`: along some vector the strip continues the
  curve up to vectors tangent to the returning chain.
* `SkeinsOnBranes.NodalMap.PassesAt.exists_eventually_return`: the chain comes back to the strips
  only near the passing point.
-/

open Set Filter Function Manifold Module Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

theorem strip_ofReal_mul_I (a : ℝ → ℝ × ℂ) (v : ℝ × ℂ) (θ : ℝ) :
    strip a v (θ * Complex.I) = a θ := by
  simp [strip]

namespace BraneFamily

variable (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))

/-- The strip in `L_s` swept out by moving the curve under `a` along the vector `v`. -/
def sweep (s : ℝ) (a : ℝ → ℝ × ℂ) (v : ℝ × ℂ) (z : ℂ) : X :=
  B.map s (SolidTorus.cover (strip a v z))

variable {Λ : Type*} {l : Filter Λ} {s : Λ → ℝ} {s₀ : ℝ} {a : Λ → ℝ → ℝ × ℂ} {a₀ : ℝ → ℝ × ℂ}

/-- The strips converge with their tangent maps. -/
theorem tendstoC1At_sweep (hs : Tendsto s l (𝓝 s₀)) (ha₀ : ContDiff ℝ ∞ a₀)
    (ha : Tendsto a l (nearLifts a₀)) (v : ℝ × ℂ) (z₀ : ℂ) :
    TendstoC1At 𝓘(ℝ, ℂ) 𝓘(ℝ, E) l (fun x => B.sweep (s x) (a x) v) (B.sweep s₀ a₀ v) z₀ := by
  have h1 := (tendstoC1At_strip ha₀ v z₀).comp_tendsto ha
  have h2 : TendstoC1At 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) l (fun _ => SolidTorus.cover)
      SolidTorus.cover (strip a₀ v z₀) :=
    (tendstoC1At_slice (G := fun (_ : ℝ) => SolidTorus.cover) (n := ∞)
      (SolidTorus.contMDiff_cover.comp contMDiff_snd) (by simp) 0 _).comp_tendsto
        (tendsto_const_nhds : Tendsto (fun _ : Λ => (0 : ℝ)) l (𝓝 0))
  have hd := SolidTorus.contMDiff_cover.mdifferentiableAt (by simp) (x := strip a₀ v z₀)
  have hd' := (contDiff_strip ha₀ v).contMDiff.mdifferentiableAt (by simp) (x := z₀)
  exact (B.tendstoC1At_map hs _).comp (h2.comp h1 hd hd')
    ((B.isLagrangian s₀).1.contMDiff.mdifferentiableAt (by simp)) (hd.comp z₀ hd')

/-- The differential of the strip. -/
theorem mfderiv_sweep (s₀ : ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (v : ℝ × ℂ) (θ : ℝ) (w : ℂ) :
    (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (B.sweep s₀ a₀ v) (θ * Complex.I)) w =
      (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E from
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s₀) (SolidTorus.cover (a₀ θ)))
      ((show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (a₀ θ))
        (w.im • deriv a₀ θ + w.re • v)) := by
  let L : Circle × ℂ → EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E := fun m =>
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s₀) m
  let C : ℝ × ℂ → ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ := fun x =>
    mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover x
  set z₀ : ℂ := θ * Complex.I with hz₀
  have h1 := ((B.isLagrangian s₀).1.contMDiff.mdifferentiableAt (by simp)
    (x := SolidTorus.cover (strip a₀ v z₀))).hasMFDerivAt.comp z₀
      ((SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)
        (x := strip a₀ v z₀)).hasMFDerivAt.comp z₀ (hasFDerivAt_strip ha₀ v z₀).hasMFDerivAt)
  have h2 : (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (B.sweep s₀ a₀ v) z₀) w =
      L (SolidTorus.cover (strip a₀ v z₀)) (C (strip a₀ v z₀)
        (w.im • deriv a₀ z₀.im + w.re • v)) :=
    DFunLike.congr_fun h1.mfderiv w
  rw [h2, hz₀, strip_ofReal_mul_I, show (θ * Complex.I : ℂ).im = θ by simp]

end BraneFamily

namespace NodalMap.PassesAt

variable {u : NodalMap E X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {s₀ : ℝ}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {p₀ : u.carrier} {w₀ : B.Chain} (H : u.PassesAt B s₀ J p₀ w₀)
  {γ : ℝ → u.carrier} {θ₀ : ℝ} {a₀ : ℝ → ℝ × ℂ}
include H

/-- **The direction.**  Along some vector the strip continues the curve beyond its boundary, up to
vectors tangent to the returning chain. -/
theorem exists_direction (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hγ₀ : γ θ₀ = p₀)
    (ha₀ : ContDiff ℝ ∞ a₀)
    (hcore : ∀ θ, B.map s₀ (SolidTorus.cover (a₀ θ)) = u.toFun (γ θ)) :
    ∃ (v : ℝ × ℂ) (k : EuclideanSpace ℝ (Fin 4)), ∀ z : ℂ,
      (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (B.sweep s₀ a₀ v) (θ₀ * Complex.I)) z =
        (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (γ θ₀))
          (collarDeriv (BorderedRiemannSurface.boundarySpeed γ univ θ₀) z) +
        z.re • (show EuclideanSpace ℝ (Fin 4) →L[ℝ] E from
          mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s₀) w₀) k := by
  subst hγ₀
  set r := BorderedRiemannSurface.boundarySpeed γ univ θ₀
  set Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (γ θ₀)
  set DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s₀) w₀
  set DL : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s₀) (SolidTorus.cover (a₀ θ₀))
  set C : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (a₀ θ₀)
  obtain ⟨⟨f, k⟩, hkf⟩ := H.surjective_map (SolidTorus.cover (a₀ θ₀)) (hcore θ₀)
    (-Du (EuclideanSpace.single 0 1))
  have hkf' : DC k + DL f = -Du (EuclideanSpace.single 0 1) := (add_comm _ _).trans hkf
  obtain ⟨v, hv'⟩ : ∃ v : ℝ × ℂ, C v = f := (SolidTorus.bijective_mfderiv_cover (a₀ θ₀)).2 f
  have hτ : DL (C (deriv a₀ θ₀)) = Du (r • EuclideanSpace.single 1 1) := by
    have h1 := B.tangentMap_cover_deriv (s := s₀) (θ := θ₀) (ha₀.differentiable (by simp) θ₀)
      (hγ.mdifferentiableAt (by simp)) (u.contMDiff_toFun.mdifferentiableAt (by simp)) hcore
    have h2 := congrArg (fun t : TangentBundle 𝓘(ℝ, E) X => (show E from t.2)) h1
    refine (show DL (C (deriv a₀ θ₀)) = Du (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ θ₀ (1 : ℝ)) from h2).trans ?_
    exact congrArg Du (SkeinCount.mfderiv_eq_boundarySpeed_smul (hγ.mdifferentiableAt (by simp))
      H.mem_boundary)
  refine ⟨v, -k, fun z => (B.mfderiv_sweep s₀ ha₀ v θ₀ z).trans ?_⟩
  show DL (C (z.im • deriv a₀ θ₀ + z.re • v)) = Du (z.im • r • EuclideanSpace.single 1 1 -
    z.re • EuclideanSpace.single 0 1) + z.re • DC (-k)
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hτ, hv', map_sub, map_smul Du z.im,
    map_smul Du z.re, map_neg, eq_sub_of_add_eq' hkf']
  module

/-- The vector field has no zero on the boundary of the curve. -/
theorem vectorField_ne_zero {p : u.carrier} (hp : p ∈ (𝓡∂ 2).boundary u.carrier) {m : Circle × ℂ}
    (hm : B.map s₀ m = u.toFun p) : B.vectorField s₀ m ≠ 0 := fun h0 => by
  refine (H.linearIndependent p hp m hm).ne_zero 1 ?_
  show (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E from
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s₀) m) (B.vectorField s₀ m) = 0
  rw [h0]
  exact map_zero _

variable {Λ : Type*} {l : Filter Λ} {s : Λ → ℝ} {a : Λ → ℝ → ℝ × ℂ}

/-- **The returns to the strips.**  The chain comes back to narrow strips near the passing point
alone, and the vector field has no zero there. -/
theorem exists_eventually_return [T2Space X] (hγb : ∀ θ, γ θ ∈ (𝓡∂ 2).boundary u.carrier)
    (hθ : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ = p₀ → θ = θ₀) (ha₀ : ContDiff ℝ ∞ a₀)
    (hcore : ∀ θ, B.map s₀ (SolidTorus.cover (a₀ θ)) = u.toFun (γ θ))
    (hs : Tendsto s l (𝓝 s₀)) (ha : Tendsto a l (nearLifts a₀)) (v : ℝ × ℂ)
    {N : Set (ℂ × B.Chain)} (hN : N ∈ 𝓝 ((θ₀ * Complex.I : ℂ), w₀)) :
    ∃ δ > 0, ∀ᶠ x in l, ∀ z : ℂ, z.re ∈ Icc 0 δ → z.im ∈ Icc (0 : ℝ) 1 →
      B.vectorField (s x) (SolidTorus.cover (strip (a x) v z)) ≠ 0 ∧
      ∀ w ∉ range B.boundaryParam, B.sweep (s x) (a x) v z = B.chainMap (s x) w → (z, w) ∈ N := by
  set K := (fun θ : ℝ => (θ * Complex.I : ℂ)) '' Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hopen : IsOpen {q : ℝ × Circle × ℂ | B.vectorField q.1 q.2 ≠ 0} :=
    Manifold.isOpen_setOf_tangent_ne_zero (p := fun q : ℝ × Circle × ℂ => q.2)
      (σ := fun q => B.vectorField q.1 q.2) B.contMDiff_vectorField.continuous
  have key : ∀ z₀ ∈ K, {p : Λ × ℂ |
      B.vectorField (s p.1) (SolidTorus.cover (strip (a p.1) v p.2)) ≠ 0 ∧
      ∀ w ∉ range B.boundaryParam, B.sweep (s p.1) (a p.1) v p.2 = B.chainMap (s p.1) w →
        (p.2, w) ∈ N} ∈ l ×ˢ 𝓝 z₀ := by
    rintro _ ⟨θ, hθI, rfl⟩
    have hξ := H.vectorField_ne_zero (hγb θ) (hcore θ)
    have h1 := ((tendstoC1At_strip ha₀ v (θ * Complex.I)).comp_tendsto ha).tendsto
    rw [strip_ofReal_mul_I] at h1
    have h2 := (B.tendstoC1At_sweep hs ha₀ ha v (θ * Complex.I)).tendsto
    rw [BraneFamily.sweep, strip_ofReal_mul_I] at h2
    refine inter_mem (((hs.comp tendsto_fst).prodMk_nhds
      ((SolidTorus.contMDiff_cover.continuous.tendsto _).comp h1)).eventually (hopen.mem_nhds hξ))
      (B.eventually_forall_return (f := fun x z => B.sweep (s x) (a x) v z) hξ hs h2
        (Eventually.of_forall fun p => ⟨_, rfl⟩) (Q := fun p => p.2 ∈ N) fun w hw hwm => ?_)
    have h3 := H.eq_of_hit _ (hγb θ) w hw ((hcore θ).symm.trans hwm.symm)
    obtain rfl : θ = θ₀ := hθ θ hθI (congrArg Prod.fst h3)
    obtain rfl : w = w₀ := congrArg Prod.snd h3
    rw [← nhds_prod_eq]
    exact (tendsto_snd.eventually (show ∀ᶠ y in 𝓝 _, y ∈ N from hN)).mono fun p hp _ => hp
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hKc.mem_prod_nhdsSet_of_forall key)
  obtain ⟨U, hU, hKU, hUQ⟩ := mem_nhdsSet_iff_exists.1 hQ
  obtain ⟨ε, hε, hεU⟩ := hKc.exists_thickening_subset_open hU hKU
  refine ⟨ε / 2, half_pos hε, hP.mono fun x hx z hzr hzi => hPQ hx (hUQ (hεU ?_))⟩
  refine Metric.mem_thickening_iff.2 ⟨_, ⟨z.im, hzi, rfl⟩, ?_⟩
  have : z - z.im * Complex.I = z.re := by
    apply Complex.ext <;> simp
  rw [dist_eq_norm, this, Complex.norm_real, Real.norm_of_nonneg hzr.1]
  linarith [hzr.2]

end NodalMap.PassesAt

end SkeinsOnBranes
