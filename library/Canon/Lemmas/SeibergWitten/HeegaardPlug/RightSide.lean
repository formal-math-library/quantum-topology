/-
Right sides of the linearised equation of the curve of a disc, in the coordinate of the strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetVectors

/-!
# Right sides in upright charts

A holomorphic disc in a symmetric product of the surface gives a holomorphic curve between the pages
of a plug.  A right side of its linearised equation with a small support comes from a field along
the disc.  The field gives the right side also in the coordinate of the strip.

## Main result

* `SeibergWitten.HeegaardPlug.IsSheetChart.exists_rightSide`
-/

open Complex EmbeddedContact Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR
open HeegaardFloer Manifold Metric FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ComplexConjugate ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A right side at a point of a curve does not depend on the coordinate of the curve.  Here `D` is
the derivative of the section, and `b` is tangent to the curve. -/
private theorem mul_eq_of_mul_eq {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hD : ∀ h, D (imQ v * h) = -(imQ v * D h)) {B : ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    (hB : ∀ a, B (I • a) = imQ v * B a) {b : ℂ × ℂ} (hb : D (B b) = 0) {a a' w : ℂ} {y : ℍ[ℝ]}
    (ha : a ≠ 0) (h : B (a • b) * y = imQ v * D (B ((0, conj a * (I * w)) - a' • b))) :
    B b * y = D (B (0, w)) := by
  let q : ℂ →ₐ[ℝ] ℍ[ℝ] := liftAux (imQ v) (imQ_mul_self_of_dotProduct_self hv)
  have hq (a : ℂ) : q a = a.re • 1 + a.im • imQ v := by
    rw [← Algebra.algebraMap_eq_smul_one]
    rfl
  have h1 (a : ℂ) (b : ℂ × ℂ) : B (a • b) = q a * B b := by
    have h2 : a • b = a.re • b + a.im • I • b := by
      conv_lhs => rw [← re_add_im a, add_smul, mul_smul]
      rfl
    rw [h2, map_add, map_smul, map_smul, hB, hq, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have h2 (a : ℂ) (x : ℍ[ℝ]) : D (q a * x) = q (conj a) * D x := by
    simp [hq, add_mul, hD]
  have h3 : ((0 : ℂ), conj a * (I * w)) = (conj a * I) • (0, w) := by simp [mul_assoc]
  have h4 : imQ v = q I := by simp [hq]
  rw [h3, map_sub, map_sub, h1, h1, h1, h2, h2, hb, mul_zero, sub_zero, h4, ← mul_assoc, ← map_mul,
    mul_assoc] at h
  rw [show I * conj (conj a * I) = a by simp [mul_left_comm I]] at h
  exact mul_left_cancel₀ ((map_ne_zero q).2 ha) h

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a section is zero along a curve of zeros. -/
private theorem derivMap_eq_zero {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {σ : ℝ → M → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => σ p.1 p.2) {p : ℂ → ℝ × M}
    {ζ a : ℂ} {w : ℍ[ℝ]} (hp : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ)
    (h0 : ∀ᶠ ζ in 𝓝 ζ, σ (p ζ).1 (p ζ).2 = 0)
    (h : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ a = tangentVector e (p ζ) w) :
    derivMap e σ (p ζ) w = 0 := by
  have h1 := hσ.mdifferentiableAt (x := p ζ) (by simp)
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun ζ => σ (p ζ).1 (p ζ).2) ζ = 0 :=
    (Filter.EventuallyEq.mfderiv_eq h0).trans (mfderiv_const ..)
  rw [derivMap_apply, pathDeriv_eq_mfderiv_apply h1, ← h]
  exact (DFunLike.congr_fun (mfderiv_comp ζ h1 hp) a).symm.trans (DFunLike.congr_fun h2 a)

variable {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} [RiemannSurface S] [Nonempty S]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : SymmetricProductSpace S g}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- **A right side** in coordinates of a sheet comes from a field along the disc, also in upright
charts. -/
theorem IsSheetChart.exists_rightSide (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) {N₀ : Set (ℂ × ℂ)} {G₀ : ℂ × ℂ → ℂ × S}
    {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hG : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N₀ G₀ J₀) {f : ℂ → ℂ}
    (hf : IsPlaneTest {z | (z, 0) ∈ N₀} f)
    (hfG : ∀ z ∈ tsupport f, (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧
      (points (stripForm u ((G₀ (z, 0)).1.re, (G₀ (z, 0)).1.im))).Nodup) :
    ∃ X : ℝ × ℝ → Fin g → ℂ, Continuous X ∧ HasCompactSupport X ∧
      ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
        {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {Y : ℝ → M → ℍ[ℝ]},
        μ ∈ Ioc 0 (ε / 2) → IsCurveSetting he τ v Ω σ P B d foot R' →
        let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (G₀ x))
        (∀ t y, σ t y = 0 → Y t y ≠ 0 → ∃ z ∈ tsupport f, G₁ (z, 0) = (t, y)) →
        (∀ z ∈ tsupport f, ∀ h h' : ℍ[ℝ],
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => G₁ (z, 0)) z (1 : ℂ) =
            tangentVector e (G₁ (z, 0)) h →
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), f z) =
            tangentVector e (G₁ (z, 0)) h' →
          h * Y (G₁ (z, 0)).1 (G₁ (z, 0)).2 =
            imQ (v (G₁ (z, 0)).1 (G₁ (z, 0)).2) * derivMap e σ (G₁ (z, 0)) h') →
        (∀ z ∈ tsupport f, ε - μ + (1 - 2 * ε + 2 * μ) * (G₀ (z, 0)).1.re ∈ Ioo ε (1 - ε) ∧
          (G₀ (z, 0)).2 ≠ c.symm 0) →
        ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
        stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
        let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
        let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
        let p (ζ : ℂ) : ℝ × M := G (ζ, s ζ)
        φ.symm (s ζ) ≠ c.symm 0 → p ζ ∈ interior Ω → (∀ᶠ ζ' in 𝓝 ζ, σ (p ζ').1 (p ζ').2 = 0) →
        (∀ᶠ x in 𝓝 (p ζ), v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
        ∀ h w : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h →
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), pointVelocity Φ φ c' r
            ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X (ζ.re, ζ.im))) = tangentVector e (p ζ) w →
          h * Y (p ζ).1 (p ζ).2 = derivMap e σ (p ζ) w := by
  obtain ⟨X, hX, hXc, hX'⟩ := hG.exists_tangent h hsm hhol hξ hf fun z hz => by
    obtain ⟨h1, h2⟩ := hfG z hz
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (hG.mem_points z (hf.tsupport_subset hz))
    exact ⟨h1, t, ht, (Multiset.nodup_cons.1 (ht ▸ h2)).1⟩
  refine ⟨X, hX, hXc, fun {μ e he v τ Ω σ P B d foot R' Y} hμ hS => ?_⟩
  intro G₁ h0 hY hfc ζ hζ φ hφ c' r hc hq s G p hpc hpΩ hσp hpv h w hh hw
  have hζ' : ζ ∈ verticalStrip 0 1 := by
    have h1 : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
    constructor
    · exact pos_of_mul_pos_right (by linarith [hζ.1, hμ.1]) h1.le
    · exact lt_of_mul_lt_mul_left (by linarith [hζ.2, hμ.1]) h1.le
  obtain ⟨hX0, hX1⟩ := hX' ζ hζ' φ hφ c' r hc hq
  obtain ⟨B', t, hB1, hB, hpd, hBt, hBz⟩ := hG.exists_vectors F hε hF hhol hζ' hζ hφ hc hq hpc
  obtain ⟨hv, he'⟩ := hpv.self_of_nhds
  have he' (w : ℍ[ℝ]) : tangentVector F.frame (p ζ) w = tangentVector e (p ζ) w := by
    simp only [tangentVector, he']
    rfl
  obtain rfl := injective_tangentVector he (hw.symm.trans ((hB _).trans (he' _)))
  by_cases hz : ∃ z ∈ tsupport f, G₀ (z, 0) = (ζ, φ.symm (s ζ))
  swap
  · push Not at hz
    have hY0 : Y (p ζ).1 (p ζ).2 = 0 := by
      by_contra hY0
      obtain ⟨z, hz1, hz2⟩ := h0 _ _ hσp.self_of_nhds hY0
      exact hz z hz1 (F.pageMap_narrowPoint_inj hε (hfc z hz1) hμ.1 ⟨hζ, hpc⟩ hz2)
    rw [hX0 hz, hY0, mul_zero, ← Prod.zero_eq_mk, map_zero, map_zero]
  obtain ⟨z, hzf, hz⟩ := hz
  have hzN : (z, 0) ∈ N₀ := hf.tsupport_subset hzf
  obtain ⟨-, hL0, hLt, hG₁, hG₁'⟩ := hBz z hzN hz
  obtain rfl : h = B' t := injective_tangentVector he (hh.symm.trans (hBt.trans (he' _)))
  have hσ1 := derivMap_eq_zero hS.isNormalSection.contMDiff hpd hσp hh
  obtain ⟨a, ha⟩ := hX1 z hzN hz
  have hG₁z : G₁ (z, 0) = p ζ := congrArg (fun y => F.pageMap (narrowPoint ε μ y)) hz
  set L := fderiv ℝ (fun x => ((G₀ x).1, φ (G₀ x).2)) (z, 0)
  have h1 := hY z hzf (B' (L (1, 0))) (B' (L (0, f z))) (by
    rw [hG₁z, ← he']
    exact hG₁ 1) (by
    rw [hG₁z, ← he']
    exact hG₁' _)
  refine mul_eq_of_mul_eq (hS.dotProduct_self _ _) (hS.isNormalSection.derivMap_imQ_mul
    (contMDiff_direction he τ hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he τ (hS.field_ne_zero y)) hS.contMDiff hS.dotProduct_self
    hσp.self_of_nhds (interior_subset hpΩ)) (fun a => hv ▸ hB1 a) hσ1 (a := (L (1, 0)).1)
    (a' := (L (a, 0)).1) (fun h0 => one_ne_zero (hL0 1 h0)) ?_
  rw [← hLt, ← hLt, ← ha, ← map_sub, Prod.mk_sub_mk, sub_self, sub_zero, ← hG₁z]
  exact h1

end SeibergWitten.HeegaardPlug
