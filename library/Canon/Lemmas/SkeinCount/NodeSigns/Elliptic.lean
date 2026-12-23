/-
The weights at an elliptic crossing and the sign of its frame.
-/
import Canon.Lemmas.SkeinCount.BareTerm
import Canon.Lemmas.SkeinCount.NodeSigns.Frame
import Canon.Lemmas.SkeinCount.Walls.Variation

/-!
# Weights at elliptic crossings

At an elliptic crossing an interior point of a holomorphic curve passes the brane, and a family of
curves with a small hole branches off.  Let `k` be the sign of the frame of the crossing.  The
weights of the curves with a hole, at times before or after the crossing, are those of the curve
times `k` or `-k`.  The signs of rigid holomorphic curves follow the same rule:
`Supplements.eventually_hasSign_hole`.

* `SkeinsOnBranes.NodeSigns.exists_weight_hole`: the weights of the curves with a hole.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Canon.Models.CayleyDisc (planeCoord planeCoord_apply)

noncomputable section

namespace SkeinsOnBranes.NodeSigns

/-- In coordinates in which the image of `L` is real, let the tangent vectors `L x + J L y` and
`J (L x + J L y)` of a curve be `(z, -i z, 0)` for `z = A 1` and `z = A i`.  Then the third
coordinate of `L x' + J L z` has the sign opposite to that of the frame `x`, `y`, `z`. -/
private theorem neg_mul_im_pos {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {D : E →ₗ[ℝ] Fin 3 → ℂ} {L : F →ₗ[ℝ] E} {J : E →ₗ[ℝ] E} {k : ℝ}
    (hJ : ∀ v, J (J v) = -v) (hL : ∀ y j, (D (L y) j).im = 0) {x y x' z : F} {u₀ u₁ v : E}
    (h₁ : u₁ = L x + J (L y)) (h₀ : u₀ = J u₁) (hv : v = L x' + J (L z)) {A : ℂ ≃ₗ[ℝ] ℂ}
    (hA : 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) (hA₁ : D u₁ = ![A 1, -Complex.I * A 1, 0])
    (hA₀ : D u₀ = ![A Complex.I, -Complex.I * A Complex.I, 0])
    (hk : 0 < k * (Matrix.of fun i j => (D (J (L (![x, y, z] i))) j).im).det) :
    0 < -(k * (D v 2).im) := by
  have hx (j) : (D (J (L x)) j).im = (D u₀ j).im := by
    rw [h₀, h₁, map_add, hJ, map_add, map_neg, Pi.add_apply, Pi.neg_apply, Complex.add_im,
      Complex.neg_im, hL, neg_zero, add_zero]
  have hy (j) : (D (J (L y)) j).im = (D u₁ j).im := by
    rw [h₁, map_add, Pi.add_apply, Complex.add_im, hL, zero_add]
  have hz (j) : (D (J (L z)) j).im = (D v j).im := by
    rw [hv, map_add, Pi.add_apply, Complex.add_im, hL, zero_add]
  have hdet : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
      (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
    ring
  rw [Matrix.det_fin_three] at hk
  simp [hx, hy, hz, hA₀, hA₁] at hk
  refine pos_of_mul_pos_left (hk.trans_eq ?_) hA.le
  rw [hdet]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M}
  {P Ω R : Type*} [TopologicalSpace Ω] [Ring R] {time : P → ℝ} {curve : Ω → NodalMap E X}
  {moduli : P → Set Ω} {w : P → Ω → R} {γ : ℝ → P} {t₀ : ℝ} {c : Ω}
  {v : ℝ → (curve c).carrier → X}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}

/-- **Weights at an elliptic node.**  The holomorphic curves `v t` about `c` move, and at the time
`t₀` the interior point `p` passes the brane, which is at rest, with the sign `k`.  At a time on the
side `ε` of `t₀` the weight of a curve with a hole is `-k ε` times that of the curve near `c`. -/
theorem exists_weight_hole (h : IsEllipticCrossing B.toBraneFamily time curve moduli w γ t₀ c)
    (hv : IsFamilyAbout curve moduli γ t₀ c v) (φ : N ≃ₘ^∞⟮𝓡 3, IM⟯ M)
    (ho : o.Preserves B.orientation φ) (hB : ∀ᶠ t in 𝓝 t₀, B.map (time (γ t)) = B.map (time (γ t₀)))
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : (σ (time (γ t₀))).IsTamed J) (hJB : B.IsCompatible (time (γ t₀)) J)
    (hu : (curve c).IsHolomorphicOn J univ)
    (hL : MapsTo (curve c).toFun ((𝓡∂ 2).boundary (curve c).carrier)
      (range fun x => B.map (time (γ t₀)) (φ x))) (hc : (curve c).IsBare) {p : (curve c).carrier}
    (hp : p ∈ (𝓡∂ 2).interior (curve c).carrier)
    (hpL : (curve c).toFun p ∈ range (B.map (time (γ t₀)))) {k : ℤˣ}
    (hk : BareCurves.HasHoleSign J (fun x => B.map (time (γ t₀)) (φ x)) o t₀
      ((curve c).bareMap hL hc) v (BareCurves.closedSign p * k)) :
    ∃ c₁, (curve c₁).IsomorphicWithNodes (curve c) {s(p, p)} ∧ ∃ O ∈ 𝓝 c, ∃ O₁ ∈ 𝓝 c₁,
      ∀ᶠ t in 𝓝[≠] t₀, ∀ a ∈ O ∩ moduli (γ t), ∀ b ∈ O₁ ∩ moduli (γ t), ∀ ε : ℤˣ,
        0 < (ε : ℝ) * (t - t₀) → w (γ t) b = -(k * ε) • w (γ t) a := by
  let i : N → X := fun x => B.map (time (γ t₀)) (φ x)
  let L (n : N) : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i n
  let J' (x : X) : E →L[ℝ] E := J x
  obtain ⟨q, hq, n, x, y, x', z, hn, hx, hz, hf⟩ : ∃ q ∈ (𝓡∂ 2).interior (curve c).carrier,
      ∃ (n : N) (x y x' z : EuclideanSpace ℝ (Fin 3)), i n = (curve c).toFun q ∧
        (curve c).partialDeriv q 1 = L n x + J' (i n) (L n y) ∧
        variation v t₀ q = L n x' + J' (i n) (L n z) ∧ BareCurves.HasFrameSign o n x y z
          (BareCurves.closedSign q * (BareCurves.closedSign p * k)) := hk
  obtain ⟨-, p₀, -, -, hoff, -, hdeg⟩ := h
  have huniq {q} (hq : q ∈ (𝓡∂ 2).interior (curve c).carrier)
      (hqL : (curve c).toFun q ∈ range (B.map (time (γ t₀)))) : q = p₀ := by
    by_contra hne
    exact (hoff.2.2 q ⟨hq, hne⟩).1 hqL
  obtain rfl := huniq hp hpL
  obtain rfl := huniq hq ⟨φ n, hn⟩
  rw [← mul_assoc, Int.units_mul_self, one_mul] at hf
  obtain ⟨a, O, T, g, U, Φ, ha₀, hO, hg, hΦ, hnode, hall, c₁, hc₁, O', hO', O₁, hO₁, hw⟩ :=
    hdeg.exists_weight_eq
  refine ⟨c₁, hc₁, O', hO', O₁, hO₁, hw.mono fun t ht a ha b hb ε hε => ht a ha b hb _ ?_⟩
  suffices h1 : 0 < -((k : ℝ) * deriv g t₀) by
    have h2 := mul_pos h1 hε
    push_cast
    linarith
  have hU : (curve c).toFun q ∈ U t₀ := hnode q (Sym2.mem_mk_left _ _)
  have hch := hΦ.1 t₀ hg.2.1
  have hconst := hB.mono fun t ht => congrFun ht (φ n)
  have hd := hv.im_mfderiv_variation ha₀ hO hg hΦ hall hU hn
    (mdifferentiableAt_const.congr_of_eventuallyEq hconst)
  have h0 : variation (fun t => B.map (time (γ t))) t₀ (φ n) = (0 : E) := by
    rw [variation, Filter.EventuallyEq.mfderiv_eq hconst, mfderiv_const]
    rfl
  rw [h0, sub_zero] at hd
  obtain ⟨A, hA, hA'⟩ := NodalMap.exists_mfderiv_eq_ellipticBranch (ha₀ ▸ (hall t₀ hg.2.1).2) hU
    (hch.isPointChart.mdifferentiableAt hU)
  have hdet := hch.mul_det_im_pos φ ho hf hn hU (fun _ => rfl) hJ hJB
  have hDL := hch.im_mfderiv_map φ (hn.symm ▸ hU)
  change i n = (curve c).toFun q at hn
  change ∀ y j, ((show E →L[ℝ] Fin 3 → ℂ from
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Φ t₀) (i n)) (L n y) j).im = 0 at hDL
  rw [hn] at hDL hx hz
  have hcoord (j : Fin 2) : planeCoord (EuclideanSpace.single j 1) = ![Complex.I, 1] j := by
    rw [planeCoord_apply]
    fin_cases j <;> apply Complex.ext <;> simp
  have hpart (j : Fin 2) := (hA' (EuclideanSpace.single j 1)).trans (by rw [hcoord])
  exact (neg_mul_im_pos (L := (L n).toLinearMap) (J := (J' ((curve c).toFun q)).toLinearMap)
    (fun v => DFunLike.congr_fun (hJ.comp_self _) v) hDL hx (hu q trivial) hz hA (hpart 1) (hpart 0)
    hdet).trans_eq (congrArg (fun r => -((k : ℝ) * r)) hd)

end SkeinsOnBranes.NodeSigns
