/-
The almost complex structure of a moving unit field in coordinates along the lines of a field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineTurn
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceChart

/-!
# Almost complex structures in coordinates along lines

Let coordinates on a three-manifold run along the lines of an exact field, and let another field
move in the time. On the product with the line of the times the left multiplication by the moving
field is an almost complex structure. We give its formula in these coordinates.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.exists_isComplexChart_line`: the almost complex structure.
-/

open Complex Manifold Set SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The left multiplication at one point. -/
private theorem ExactField.IsLineMap.leftMul_eq_lineTurn {N : ExactField o} {σ : ℝ} (hσ : |σ| = 1)
    {n : ℂ × ℝ → M} {ν : ℂ} {p : ℂ × ℝ} (h : N.IsLineMap (-σ) ν n p) {v : M → Fin 3 → ℝ}
    {V : ℂ × ℝ} (hv : N.vector (v (n p)) (n p) = -σ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p V) (z w : ℂ) :
    let D (u : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u
    let y := lineTurn σ ν V (z, w)
    leftMul N.isFrame v (n p) (z.im, D (w, -z.re)) = (y.1.im, D (y.2, -y.1.re)) := by
  obtain ⟨K, h1, h2⟩ := h.exists_coord_eq h.im_pos
  have h0 : N.field (n p) ⬝ᵥ N.field (n p) = 1 := h.dotProduct_self
  intro D y
  set u := N.field (n p)
  have hσσ : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have h3 : v (n p) = -σ • K V.1 + V.2 • u := by
    rw [← N.coord_vector (n p) (v (n p)), hv, map_smul, h1, smul_add, smul_smul]
    congr 2
    linear_combination V.2 * hσσ
  have h4 : N.coord (n p) (D (w, -z.re)) = K w + (σ * z.re) • u := (h1 _).trans (by simp)
  have h5 : K V.1 ⬝ᵥ K w = (conj V.1 * quarterTurn ν w).im := by
    have h5 := congrArg (u ⬝ᵥ ·) (h2 V.1 (quarterTurn ν w)).2.2
    simp only [← (h2 w 0).2.1, cross_cross_eq_smul_sub_smul', dotProduct_sub, dotProduct_smul, h0,
      (h2 w 0).1, smul_eq_mul, mul_one, mul_zero, sub_zero] at h5
    exact h5
  have h6 : K V.1 ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans (h2 V.1 0).1
  refine (VortexSurface.leftMul_apply N.isFrame v (n p) _).trans (Prod.ext ?_ ?_)
  · change -(v (n p) ⬝ᵥ N.coord (n p) (D (w, -z.re))) = y.1.im
    rw [h3, h4]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h0,
      h5, h6, (h2 w 0).1]
    simp [y, lineTurn]
    ring
  · refine (N.coord (n p)).injective ((N.coord_vector (n p)
      (z.im • v (n p) + v (n p) ⨯₃ N.coord (n p) (D (w, -z.re)))).trans ?_)
    refine Eq.trans ?_ (h1 (y.2, -y.1.re)).symm
    have h7 : y.2 = V.2 • quarterTurn ν w + z.re • quarterTurn ν V.1 - (σ * z.im) • V.1 := by
      simp [y, lineTurn]
    have h8 : y.1.re = -(conj V.1 * w).im + σ * V.2 * z.im := by simp [y, lineTurn]
    rw [h3, h4, h7, h8]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
      (h2 w 0).2.1, (h2 V.1 w).2.2, ← cross_anticomm u (K V.1), (h2 V.1 0).2.1]
    match_scalars
    · ring
    · linear_combination (-z.im * V.2) * hσσ
    · ring
    · linear_combination z.re * hσσ

/-- The quarter turn is smooth in both numbers. -/
theorem contDiffOn_quarterTurn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {ν a : E → ℂ} (hν : ContDiffOn ℝ ∞ ν s) (ha : ContDiffOn ℝ ∞ a s)
    (h0 : ∀ x ∈ s, 0 < (ν x).im) : ContDiffOn ℝ ∞ (fun x => quarterTurn (ν x) (a x)) s := by
  have hre {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (fun x => ((f x).re : ℂ)) s :=
    (ofRealCLM.comp reCLM).contDiff.comp_contDiffOn hf
  have him {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (fun x => ((f x).im : ℂ)) s :=
    (ofRealCLM.comp imCLM).contDiff.comp_contDiffOn hf
  simp only [quarterTurn, div_eq_mul_inv]
  exact ((hre ha).mul hν).sub (((him ha).mul ((him hν).inv fun x hx =>
    ofReal_ne_zero.2 (h0 x hx).ne')).mul (((hre hν).mul hν).add contDiffOn_const))

/-- **The almost complex structure in coordinates along lines**, for a moving field `v`. -/
theorem ExactField.exists_isComplexChart_line (N : ExactField o) {σ c : ℝ} (hσ : |σ| = 1)
    (hc : 0 < c) {n : ℂ × ℝ → M} {ν : ℂ × ℝ → ℂ} {W : Set (ℝ × ℂ × ℝ)} (hW : IsOpen W)
    {v : ℝ → M → Fin 3 → ℝ} {V : ℝ × ℂ × ℝ → ℂ × ℝ} (hV : ContDiffOn ℝ ∞ V W)
    (hν : ContDiffOn ℝ ∞ (fun x => ν x.2) W) (hn : ∀ x ∈ W, N.IsLineMap (-σ) (ν x.2) n x.2)
    (hv : ∀ x ∈ W, N.vector (v x.1 (n x.2)) (n x.2) =
      -σ • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n x.2 (V x)) :
    let f (x : ℂ × ℂ) : ℝ × ℂ × ℝ := (c * x.1.im, x.2, -c * x.1.re)
    ∃ J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      IsComplexChart N.isFrame v (f ⁻¹' W) (fun x => ((f x).1, n (f x).2)) J ∧
        ∀ x, f x ∈ W → ∀ a, J x a =
          let y := lineTurn σ (ν (f x).2) (V (f x)) (c * a.1, a.2)
          (y.1 / c, y.2) := by
  intro f
  let f' : ℂ × ℂ →L[ℝ] ℝ × ℂ × ℝ := (c • imCLM.comp (.fst ℝ ℂ ℂ)).prod
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (-c • reCLM.comp (.fst ℝ ℂ ℂ)))
  have hf : ContDiff ℝ ∞ f := f'.contDiff
  have hν' : ContDiffOn ℝ ∞ (fun x => ν (f x).2) (f ⁻¹' W) :=
    hν.comp hf.contDiffOn fun _ hx => hx
  have hV' : ContDiffOn ℝ ∞ (fun x => V (f x)) (f ⁻¹' W) := hV.comp hf.contDiffOn fun _ hx => hx
  have h0 (x : ℂ × ℂ) (hx : x ∈ f ⁻¹' W) : 0 < (ν (f x).2).im := (hn _ hx).im_pos
  let L (ν : ℂ) (V : ℂ × ℝ) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun a => ((lineTurn σ ν V (c * a.1, a.2)).1 / c, (lineTurn σ ν V (c * a.1, a.2)).2)
      map_add' := fun a b => Prod.ext (by simp [lineTurn, quarterTurn]; ring)
        (by simp [lineTurn, quarterTurn]; ring)
      map_smul' := fun r a => Prod.ext (by simp [lineTurn, quarterTurn]; ring)
        (by simp [lineTurn, quarterTurn]; ring) }
  refine ⟨fun x => (L (ν (f x).2) (V (f x))).toContinuousLinearMap, ⟨hW.preimage hf.continuous,
    fun x hx => ?_, contDiffOn_clm_apply.2 fun a => ?_, fun x hx a => ?_⟩, fun _ _ _ => rfl⟩
  · exact (((contDiff_fst.comp hf).contMDiff x).prodMk (((hn _ hx).contMDiffAt).comp x
      ((contDiff_snd.comp hf).contMDiff x))).contMDiffWithinAt
  · have hi {b : ℂ × ℂ → ℂ} (hb : ContDiffOn ℝ ∞ b (f ⁻¹' W)) :
        ContDiffOn ℝ ∞ (fun x => ((b x).im : ℂ)) (f ⁻¹' W) :=
      (ofRealCLM.comp imCLM).contDiff.comp_contDiffOn hb
    have h1 := contDiff_fst.comp_contDiffOn hV'
    have h2 := ofRealCLM.contDiff.comp_contDiffOn (contDiff_snd.comp_contDiffOn hV')
    have h3 := conjCLE.contDiff.comp_contDiffOn h1
    have h4 : ContDiffOn ℝ ∞ (fun x => quarterTurn (ν (f x).2) a.2) (f ⁻¹' W) :=
      contDiffOn_quarterTurn hν' contDiffOn_const h0
    exact ContDiffOn.prodMk (ContDiffOn.mul ((((contDiffOn_const.mul (hi (h3.mul h4))).mul
      contDiffOn_const).sub (hi (h3.mul contDiffOn_const))).sub (((contDiffOn_const.mul h2).mul
        contDiffOn_const).mul contDiffOn_const)) contDiffOn_const) (((h2.mul h4).add
          (contDiffOn_const.mul (contDiffOn_quarterTurn hν' h1 h0))).sub (contDiffOn_const.mul h1))
  · have h1 := ((f'.hasFDerivAt (x := x)).fst.hasMFDerivAt).prodMk
      (((hn _ hx).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        (f'.hasFDerivAt (x := x)).snd.hasMFDerivAt)
    let D (w : ℂ) (r : ℝ × ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
      (r.1, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (f x).2 (w, r.2))
    have h2 (b : ℂ × ℂ) : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun x => ((f x).1, n (f x).2)) x b = D b.2 (c * b.1.im, -c * b.1.re) :=
      congrArg (fun A : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => A b) h1.mfderiv
    set y := lineTurn σ (ν (f x).2) (V (f x)) (c * a.1, a.2)
    have h3 : (c * a.1.im, -c * a.1.re) = ((c * a.1).im, -(c * a.1).re) := by simp
    have h4 : (y.1.im, -y.1.re) = (c * (y.1 / c).im, -c * (y.1 / c).re) := by
      simp [mul_div_cancel₀ _ hc.ne']
    exact (congrArg _ ((h2 a).trans (congrArg (D a.2) h3))).trans
      (((hn _ hx).leftMul_eq_lineTurn hσ (hv _ hx) (c * a.1) a.2).trans
        ((congrArg (D y.2) h4).trans (h2 (y.1 / c, y.2)).symm))

end SeibergWitten.HeegaardPlug
