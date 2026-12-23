/-
Motions of the plane with the turning angles of the frames at finitely many points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.FramedPush
import Canon.Lemmas.Tangle.FramingClass

/-!
# Motions of the plane at finitely many points

A motion of the plane is a smooth family of diffeomorphisms, all the identity outside one disc,
which begins at the identity.  At each of finitely many points it turns upward by a continuous
angle, which begins at zero; two ends of motions are compared through families which move none
of the points and turn none of their upward rays.

## Main definitions and results

* `FarTopology.ConformalBlocks.PlanarMotion.IsPlaneFamily F`: a smooth family of diffeomorphisms
  of the plane which are the identity outside one disc.
* `FarTopology.ConformalBlocks.PlanarMotion.Carries x q θ f`: `f` carries the points `x` to `q`
  and upward there to upward turned by `θ`.
* `FarTopology.ConformalBlocks.PlanarMotion.IsMotion x F a`: a motion with the turning angles
  `a`; `FarTopology.ConformalBlocks.PlanarMotion.exists_isMotion` finds the angles.
* `FarTopology.ConformalBlocks.PlanarMotion.Joined x q θ f g`: one family through maps carrying
  alike joins `f` to `g`.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.PlanarMotion

variable {ι : Type*}

/-- A smooth family of diffeomorphisms of the plane, with smooth inverses, which are the identity
outside one disc. -/
structure IsPlaneFamily (F : ℝ → ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ fun q : ℝ × ℂ => F q.1 q.2
  exists_inverse : ∃ H : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℂ => H q.1 q.2) ∧
    (∀ τ z, H τ (F τ z) = z) ∧ ∀ τ z, F τ (H τ z) = z
  exists_radius : ∃ R, ∀ τ z, R ≤ ‖z‖ → F τ z = z

/-- The map carries the points `x` to `q`, and the upward vectors there to positive multiples of
the upward vectors turned by the angles `θ`. -/
def Carries (x q : ι → ℂ) (θ : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ k, f (x k) = q k ∧ ∃ c : ℝ, 0 < c ∧
    fderiv ℝ f (x k) Complex.I = c • (Complex.exp ((θ k : ℂ) * Complex.I) * Complex.I)

/-- A motion from the identity which turns upward at the points `x` by the angles `a`. -/
structure IsMotion (x : ι → ℂ) (F : ℝ → ℂ → ℂ) (a : ι → ℝ → ℝ) : Prop extends IsPlaneFamily F where
  apply_zero : ∀ z, F 0 z = z
  contDiff_angle : ∀ k, ContDiff ℝ ∞ (a k)
  angle_zero : ∀ k, a k 0 = 0
  carries : ∀ τ, Carries x (fun k => F τ (x k)) (fun k => a k τ) (F τ)

/-- Two maps are joined by a family of maps which carry the points and their upward rays alike. -/
def Joined (x q : ι → ℂ) (θ : ι → ℝ) (f g : ℂ → ℂ) : Prop :=
  ∃ E : ℝ → ℂ → ℂ, IsPlaneFamily E ∧ (∀ τ, Carries x q θ (E τ)) ∧ E 0 = f ∧ E 1 = g

/-- The stages of a family are injective. -/
theorem IsPlaneFamily.injective {F : ℝ → ℂ → ℂ} (h : IsPlaneFamily F) (τ : ℝ) :
    Injective (F τ) := by
  obtain ⟨H, -, hl, -⟩ := h.exists_inverse
  exact fun z w he => by rw [← hl τ z, ← hl τ w, he]

/-- The stages of a family are differentiable. -/
theorem IsPlaneFamily.differentiable {F : ℝ → ℂ → ℂ} (h : IsPlaneFamily F) (τ : ℝ) :
    Differentiable ℝ (F τ) :=
  (h.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

/-- A family read at a smooth function of the parameter. -/
theorem IsPlaneFamily.reparam {F : ℝ → ℂ → ℂ} (h : IsPlaneFamily F) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) : IsPlaneFamily fun τ => F (σ τ) := by
  obtain ⟨H, hH, hl, hr⟩ := h.exists_inverse
  obtain ⟨R, hR⟩ := h.exists_radius
  exact ⟨h.contDiff.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd),
    ⟨fun τ => H (σ τ), hH.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd),
      fun τ => hl _, fun τ => hr _⟩, R, fun τ => hR _⟩

/-- Two families in turn. -/
theorem IsPlaneFamily.comp {F G : ℝ → ℂ → ℂ} (hF : IsPlaneFamily F) (hG : IsPlaneFamily G) :
    IsPlaneFamily fun τ z => G τ (F τ z) := by
  obtain ⟨H, hH, hl, hr⟩ := hF.exists_inverse
  obtain ⟨K, hK, hl', hr'⟩ := hG.exists_inverse
  obtain ⟨R, hR⟩ := hF.exists_radius
  obtain ⟨S, hS⟩ := hG.exists_radius
  refine ⟨hG.contDiff.comp (contDiff_fst.prodMk hF.contDiff),
    ⟨fun τ z => H τ (K τ z), hH.comp (contDiff_fst.prodMk hK), fun τ z => by simp only [hl', hl],
      fun τ z => by simp only [hr, hr']⟩, max R S, fun τ z hz => ?_⟩
  rw [hR τ z (le_of_max_le_left hz), hS τ z (le_of_max_le_right hz)]

/-- The inverse family. -/
theorem IsPlaneFamily.exists_symm {F : ℝ → ℂ → ℂ} (h : IsPlaneFamily F) :
    ∃ H, IsPlaneFamily H ∧ (∀ τ z, H τ (F τ z) = z) ∧ ∀ τ z, F τ (H τ z) = z := by
  obtain ⟨H, hH, hl, hr⟩ := h.exists_inverse
  obtain ⟨R, hR⟩ := h.exists_radius
  exact ⟨H, ⟨hH, ⟨F, h.contDiff, hr, hl⟩, R, fun τ z hz => by
    conv_lhs => rw [← hR τ z hz]
    exact hl τ z⟩, hl, hr⟩

/-- The map after one which carries. -/
theorem Carries.comp {x q u : ι → ℂ} {θ η : ι → ℝ} {f g : ℂ → ℂ} (hf : Carries x q θ f)
    (hd : ∀ k, DifferentiableAt ℝ f (x k))
    (hg : ∀ k, g (q k) = u k ∧ ∃ c : ℝ, 0 < c ∧
      HasFDerivAt g (c • ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((η k : ℂ) * Complex.I))) (q k)) :
    Carries x u (fun k => θ k + η k) (g ∘ f) := fun k => by
  obtain ⟨hfk, c, hc, hfc⟩ := hf k
  obtain ⟨hgk, b, hb, hgb⟩ := hg k
  refine ⟨by rw [comp_apply, hfk, hgk], b * c, mul_pos hb hc, ?_⟩
  rw [← hfk] at hgb
  rw [(hgb.comp (x k) (hd k).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hfc]
  simp [add_mul, Complex.exp_add]
  ring

/-- **The turning angles of a motion exist.** -/
theorem exists_isMotion (x : ι → ℂ) {F : ℝ → ℂ → ℂ} (hF : IsPlaneFamily F)
    (h₀ : ∀ z, F 0 z = z) : ∃ a, IsMotion x F a := by
  have hw : ∀ k, ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧ L 0 = 0 ∧
      ∀ τ, fderiv ℝ (F τ) (x k) Complex.I = Complex.exp (L τ) * Complex.I := fun k => by
    set w : ℝ → ℂ := fun τ => fderiv ℝ (F τ) (x k) Complex.I * -Complex.I with hwdef
    have hw : ContDiff ℝ ∞ w :=
      (ContDiff.fderiv_apply (f := F) hF.contDiff contDiff_const contDiff_const (by simp)).mul
        contDiff_const
    have hne : ∀ τ, w τ ≠ 0 := fun τ h => by
      obtain ⟨H, hH, hl, -⟩ := hF.exists_inverse
      have hH' : ContDiff ℝ ∞ (H τ) := hH.comp (contDiff_const.prodMk contDiff_id)
      have hd := (hH'.differentiable (by simp)
        (F τ (x k))).hasFDerivAt.comp (x k) ((hF.differentiable τ (x k)).hasFDerivAt)
      have he := hd.unique ((hasFDerivAt_id (x k)).congr_of_eventuallyEq (.of_forall (hl τ)))
      have h' : fderiv ℝ (F τ) (x k) Complex.I = 0 := by
        simpa [hwdef] using h
      have := congrArg (fun A : ℂ →L[ℝ] ℂ => A Complex.I) he
      rw [ContinuousLinearMap.comp_apply, h', map_zero] at this
      exact Complex.I_ne_zero this.symm
    have h1 : w 0 = 1 := by
      rw [hwdef]
      simp only
      rw [show F 0 = id from funext h₀]
      simp
    obtain ⟨L, hL, hL0, hLe⟩ := TangleB.Curve.exists_contDiff_log hw hne
    refine ⟨L, hL, hL0, fun τ => ?_⟩
    have := hLe τ
    rw [h1, one_mul] at this
    rw [← this, hwdef]
    simp [mul_assoc]
  choose L hL hL0 hLe using hw
  refine ⟨fun k τ => (L k τ).im, hF, h₀, fun k => Complex.imCLM.contDiff.comp (hL k),
    fun k => by simp [hL0], fun τ k => ⟨rfl, Real.exp (L k τ).re, Real.exp_pos _, ?_⟩⟩
  rw [hLe, Complex.real_smul, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

end FarTopology.ConformalBlocks.PlanarMotion
