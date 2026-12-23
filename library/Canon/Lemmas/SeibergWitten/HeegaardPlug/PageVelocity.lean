/-
The fields along a holomorphic disc move its surface with bounded velocity between the pages.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.VelocityBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetSurface

/-!
# Velocities in the pages

The fields along a holomorphic disc in a symmetric product of the Heegaard surface move the points
of its tuples, and so they move the surface of the disc in the product of the line and the
three-manifold. The velocities of the points are not bounded near the branch points of the disc, but
those of the surface are, if one does not count motions along the surface.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_norm_pointVelocity_le`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold Metric Set SeibergWitten.LargeField SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

section Charts

variable {φ φ' : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
include hφ

/-- Charts of the surface are smooth. -/
private theorem contMDiffAt_symm {w : ℂ} (hw : w ∈ φ.target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm w := by
  have h := (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds hw)
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

/-- The derivatives of two charts of the surface. -/
private theorem mfderiv_symm_eq (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S}
    (hp : p ∈ φ.source) (hp' : p ∈ φ'.source) (b : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ p) b) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ'.symm (φ' p) (deriv (φ' ∘ φ.symm) (φ p) * b) := by
  have h₁ : DifferentiableAt ℂ (φ' ∘ φ.symm) (φ p) := by
    have h₂ := (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hp))
    have h₃ := (contMDiffOn_of_mem_maximalAtlas hφ').contMDiffAt (φ'.open_source.mem_nhds hp')
    rw [← φ.left_inv hp] at h₃
    exact (contMDiffAt_iff_contDiffAt.1 (h₃.comp (φ p) h₂)).differentiableAt (by simp)
  have h₂ : φ'.symm ∘ (φ' ∘ φ.symm) =ᶠ[𝓝 (φ p)] φ.symm := by
    filter_upwards [(φ.continuousAt_symm (φ.map_source hp)).eventually_mem
      (φ'.open_source.mem_nhds ((φ.left_inv hp).symm ▸ hp'))] with w hw using φ'.left_inv hw
  have h₃ : (φ' ∘ φ.symm) (φ p) = φ' p := congrArg φ' (φ.left_inv hp)
  have h₄ := ((contMDiffAt_symm hφ' (h₃ ▸ φ'.map_source hp')).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp (φ p) (h₁.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  let P (w : ℂ) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ'.symm w
  rw [← h₂.mfderiv_eq, h₄.mfderiv]
  exact congrArg₂ (fun w v => P w v) h₃ (mul_comm b _)

/-- The derivative of coordinates on the product of the strip and the surface. -/
private theorem hasMFDerivAt_prod {x : ℂ × ℂ} (hx : x.2 ∈ φ.target) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun x : ℂ × ℂ => (x.1, φ.symm x.2)) x
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm x.2).comp (.snd ℝ ℂ ℂ))) :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt.prodMk
    (((contMDiffAt_symm hφ hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasMFDerivAt)

end Charts

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

variable (hh : ∀ p, p ≠ c.symm 0 → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F.height p)
include hh

/-- The map of the pages is smooth. -/
private theorem contMDiffAt_pageMap {q : ℂ × S} (hq : 2 - q.1.re ∈ Ioo 1 2)
    (hq' : q.2 ≠ c.symm 0) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F.pageMap q :=
  contMDiffAt_discMap (hh _ hq') (F.isSmoothChart_page.contMDiffOn.contMDiffAt
    (F.page.open_source.mem_nhds (mem_page_source_of_mem_Ioo (q := (q.2, 2 - q.1.re)) hq' hq)))

/-- The derivative of the map of the pages. -/
private theorem mfderiv_pageMap {q : ℂ × S} (hq : 2 - q.1.re ∈ Ioo 1 2) (hq' : q.2 ≠ c.symm 0)
    (v : ℂ × ℂ) : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap q v =
      ((v.1.im - (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F.height q.2 v.2),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (q.2, 2 - q.1.re) (v.2, -v.1.re)) :
          ℝ × EuclideanSpace ℝ (Fin 3)) :=
  DFunLike.congr_fun (hasMFDerivAt_discMap ((hh _ hq').mdifferentiableAt (by simp))
    ((F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds
      (mem_page_source_of_mem_Ioo (q := (q.2, 2 - q.1.re)) hq' hq))).mdifferentiableAt
        (by simp))).mfderiv v

/-- The map of the pages moves the strip along the field. -/
private theorem mfderiv_pageMap_fst {q : ℂ × S} (hq : 2 - q.1.re ∈ Ioo 1 2) (hq' : q.2 ≠ c.symm 0)
    (h : F.toExactField.IsProductAt F.height F.page (q.2, 2 - q.1.re)) (z : ℂ) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap q (z, (0 : ℂ)) =
      tangentVector F.frame (F.pageMap q)
        ((z.im : ℝ) - z.re • imQ (F.field (F.page (q.2, 2 - q.1.re)))) := by
  set n := F.field (F.page (q.2, 2 - q.1.re))
  have h₁ (A : ℂ →L[ℝ] ℝ) (B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (e₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (hB : B (0, 1) = n 0 • e₀ + n 1 • e₁ + n 2 • e₂) :
      (z.im - A 0, B (0, -z.re)) =
        (z.im, (-z.re * n 0) • e₀ + (-z.re * n 1) • e₁ + (-z.re * n 2) • e₂) := by
    rw [map_zero, sub_zero, show ((0 : ℂ), -z.re) = -z.re • ((0 : ℂ), (1 : ℝ)) by simp,
      map_smul, hB]
    exact congrArg _ (by module)
  have h₂ : ((z.im : ℝ) - z.re • imQ n : ℍ[ℝ]) =
      ⟨z.im, -z.re * n 0, -z.re * n 1, -z.re * n 2⟩ := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [h₂]
  exact (F.mfderiv_pageMap hh hq hq' _).trans
    (h₁ _ _ _ _ _ (h.mfderiv_apply.trans (Fin.sum_univ_three _)))

/-- The map of the pages has bounded derivatives in a closed disc of the surface. -/
private theorem exists_norm_le [T1Space S] {ε : ℝ} (hε : 0 < ε) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ} (hc' : closedBall c' r ⊆ φ.target)
    (h0 : c.symm 0 ∉ φ.symm '' closedBall c' r) : ∃ K : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) →
      ∀ w ∈ closedBall c' r, ∀ (b : ℂ) (h : ℍ[ℝ]),
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap (ζ, φ.symm w)
        ((0 : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w b)) =
          tangentVector F.frame (F.pageMap (ζ, φ.symm w)) h → ‖h‖ ≤ K * ‖b‖ := by
  let f (x : ℂ × ℂ) : ℝ × M := F.pageMap (x.1, φ.symm x.2)
  let N : Set (ℂ × ℂ) := {x | 2 - x.1.re ∈ Ioo 1 2 ∧ x.2 ∈ φ.target ∩ φ.symm ⁻¹' {c.symm 0}ᶜ}
  have hN : IsOpen N :=
    (isOpen_Ioo.preimage (continuous_const.sub (continuous_re.comp continuous_fst))).inter
      ((φ.symm.isOpen_inter_preimage isOpen_compl_singleton).preimage continuous_snd)
  have hf : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f N := fun x hx =>
    ((F.contMDiffAt_pageMap hh (q := (x.1, φ.symm x.2)) hx.1 hx.2.2).comp x
      (contDiff_fst.contMDiff.contMDiffAt.prodMk ((contMDiffAt_symm hφ hx.2.1).comp x
        contDiff_snd.contMDiff.contMDiffAt))).contMDiffWithinAt
  let Q : Set (ℂ × ℂ) := (Icc ε (1 - ε) ×ℂ {0}) ×ˢ closedBall c' r
  have hQ : IsCompact Q :=
    (isCompact_Icc.reProdIm isCompact_singleton).prod (isCompact_closedBall _ _)
  have hN' {ζ w : ℂ} (hζ : ζ.re ∈ Icc ε (1 - ε)) (hw : w ∈ closedBall c' r) : (ζ, w) ∈ N :=
    ⟨⟨by linarith [hζ.2], by linarith [hζ.1]⟩, hc' hw, fun h => h0 ⟨_, hw, h⟩⟩
  obtain ⟨K, hK⟩ := hQ.exists_bound_of_continuousOn (f := boxQuaternion F.isFrame f)
    ((continuousOn_boxQuaternion hN hf).mono fun x (hx : x ∈ Q) => hN' hx.1.1 hx.2)
  refine ⟨K, fun ζ hζ w hw b h hh' => ?_⟩
  have hζ' : ((ζ.re : ℂ), w) ∈ N := hN' (ζ := ζ.re) hζ hw
  have h₁ : h = boxQuaternion F.isFrame f ((ζ.re : ℂ), w) (0, b) := by
    have h₂ := ((F.contMDiffAt_pageMap hh (q := (ζ.re, φ.symm w)) hζ'.1 hζ'.2.2).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (f := fun x : ℂ × ℂ => (x.1, φ.symm x.2)) ((ζ.re : ℂ), w)
        (hasMFDerivAt_prod hφ hζ'.2.1)
    refine injective_tangentVector F.isFrame (p := f (ζ.re, w)) (hh'.symm.trans (Eq.trans ?_
      ((boxDeriv_eq_mfderiv h₂.mdifferentiableAt _).symm.trans
        (tangentVector_boxQuaternion f _ _).symm)))
    refine Eq.trans ?_ (DFunLike.congr_fun h₂.mfderiv (0, b)).symm
    exact (F.mfderiv_pageMap hh (q := (ζ, φ.symm w)) hζ'.1 hζ'.2.2 _).trans
      (F.mfderiv_pageMap hh (q := (ζ.re, φ.symm w)) hζ'.1 hζ'.2.2 _).symm
  rw [h₁]
  refine ((boxQuaternion F.isFrame f _).le_of_opNorm_le
    (hK (ζ.re, w) ⟨⟨hζ, by simp⟩, hw⟩) _).trans_eq ?_
  simp

end PlugField

variable [RiemannSurface S] [CompactSpace S] [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- **The velocities in the pages are bounded**, up to motions along the surface of the disc. -/
theorem PlugField.exists_norm_pointVelocity_le (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ) :
    ∃ K : ℝ, ∀ μ ∈ Icc 0 (ε / 2), ∀ ζ : ℂ,
      (ε - μ : ℝ) + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
      let q : (ℝ × ℝ) × (Fin g → ℂ) := ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
      let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
      φ.symm (s ζ) ≠ c.symm 0 →
      let G (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (x.1, φ.symm x.2))
      ∀ D : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ‖D‖ ≤ 1 → (∀ (z : ℂ) (h : ℍ[ℝ]),
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) (z, deriv s ζ * z) =
            tangentVector F.frame (G (ζ, s ζ)) h → D h = 0) →
        ∀ (v : Fin g → ℂ) (h : ℍ[ℝ]),
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ)
            ((0 : ℂ), pointVelocity Φ φ c' r q v) = tangentVector F.frame (G (ζ, s ζ)) h →
          ‖D h‖ ≤ K * ‖v‖ := by
  obtain ⟨C, A, hA, hA', hC⟩ := FloerAnalysis.GenericCurves.exists_norm_pointVelocity_le ha hb hu h
    hhol hξ hca hz
  have hh (p : S) (hp : p ≠ c.symm 0) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F.height p :=
    (hF (p, 3 / 2) (mem_page_source_of_mem_Ioo hp (by norm_num))
      ⟨by linarith [hε.2], by linarith [hε.2]⟩).1.contMDiffAt
  have hK (k) (hk : k ∈ A) :=
    F.exists_norm_le hh hε.1 (hA' k hk).1 (hA' k hk).2.1 (hA' k hk).2.2
  choose! K hK using hK
  obtain ⟨K₀, hK₀⟩ := (hA.image K).bddAbove
  refine ⟨max (2 * |C|) (max K₀ 0 * |C|), ?_⟩
  intro μ hμ ζ hζ φ hφ c' r hc' hr q s hs G D hD hD₀ v w hw
  -- the point of the strip and the only point of the tuple
  set κ : ℝ := 1 - 2 * ε + 2 * μ
  have hκ : κ ∈ Ioc 0 1 := ⟨by linarith [hε.2, hμ.1], by linarith [hε.1, hμ.2]⟩
  have hζs : ζ ∈ verticalStrip 0 1 :=
    ⟨by nlinarith [hζ.1, hμ.1, hκ.1], by nlinarith [hζ.2, hμ.1, hκ.1]⟩
  set ζ' : ℂ := (ε - μ : ℝ) + (κ : ℝ) * ζ with hζ'
  have hζre : ζ'.re ∈ Ioo ε (1 - ε) := by simpa [hζ'] using hζ
  have hζ₀ : 2 - ζ'.re ∈ Ioo 1 2 := ⟨by linarith [hζre.2, hε.1], by linarith [hζre.1, hε.1]⟩
  obtain ⟨pt, t, hpt, hp, hp', ht⟩ := id hr
  have hsp : s ζ = φ pt := by
    rw [show s ζ = c' + coordinate φ c' r _ from rfl, coordinate_eq hpt hp hp' ht, add_sub_cancel]
  have hsφ : s ζ ∈ φ.target := hsp ▸ φ.map_source hp
  have hζq : (ζ.re, ζ.im) ∈ strip := ⟨⟨hζs.1.le, hζs.2.le⟩, mem_univ _⟩
  -- the derivative of the coordinates
  let P : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (s ζ)
  let L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap (ζ', φ.symm (s ζ))
  have h₀ := hasMFDerivAt_prod hφ (x := (ζ, s ζ)) hsφ
  have hGd := F.hasMFDerivAt_pageMap h₀.mdifferentiableAt ((F.contMDiffAt_pageMap hh
      (q := (ζ', φ.symm (s ζ))) hζ₀ hs).mdifferentiableAt (by simp))
  have hG (a : ℂ × ℂ) : (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) a :
      ℝ × EuclideanSpace ℝ (Fin 3)) = L (κ • a.1, P a.2) := by
    rw [hGd.mfderiv, h₀.mfderiv]
    exact congrArg L (narrowDeriv_apply ε μ _)
  replace hGd := hGd.mdifferentiableAt
  obtain hV | ⟨k, hk, hk₁, hk₂, hk₃⟩ := hC ζ hζs φ hφ c' r hc' hr
  · -- the velocity is a multiple of that along the disc
    set z : ℂ := pointVelocity Φ φ c' r q v / deriv s ζ with hz
    have hVs : ‖pointVelocity Φ φ c' r q v‖ ≤ |C| * ‖v‖ * ‖deriv s ζ‖ := by
      rw [show deriv s ζ = _ from deriv_const_add _]
      refine (hV v).trans ?_
      gcongr
      exact le_abs_self C
    have hz₁ : deriv s ζ * z = pointVelocity Φ φ c' r q v := mul_div_cancel_of_imp' fun h =>
      norm_le_zero_iff.1 (hVs.trans_eq (by rw [h, norm_zero, mul_zero]))
    have hz₂ : ‖z‖ ≤ |C| * ‖v‖ := by
      rw [hz, norm_div]
      exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) hVs
    have hn := hF (φ.symm (s ζ), 2 - ζ'.re) (mem_page_source_of_mem_Ioo hs hζ₀)
      ⟨by linarith [hζre.2], by linarith [hζre.1]⟩
    set h₁ : ℍ[ℝ] := ((κ • z).im : ℝ) -
      (κ • z).re • imQ (F.field (F.page (φ.symm (s ζ), 2 - ζ'.re)))
    let B : ℂ × ℂ →L[ℝ] ℍ[ℝ] := boxQuaternion F.isFrame G (ζ, s ζ)
    have hB (a : ℂ × ℂ) (h : ℍ[ℝ]) (hh : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) a =
        tangentVector F.frame (G (ζ, s ζ)) h) : h = B a := injective_tangentVector F.isFrame
      (hh.symm.trans ((boxDeriv_eq_mfderiv hGd a).symm.trans
        (tangentVector_boxQuaternion G _ a).symm))
    have h₂ : D (B (z, deriv s ζ * z)) = 0 := hD₀ z _ ((boxDeriv_eq_mfderiv hGd _).symm.trans
      (tangentVector_boxQuaternion G _ _).symm)
    have h₄ : w + h₁ = B (z, deriv s ζ * z) := by
      rw [hB _ _ hw, hB (z, 0) h₁ ?_, ← map_add, hz₁]
      · simp
      · exact (hG _).trans ((congrArg (fun b => L (κ • z, b)) (map_zero P)).trans
          (F.mfderiv_pageMap_fst hh hζ₀ hs hn.1 _))
    rw [← h₄, map_add, add_eq_zero_iff_eq_neg] at h₂
    have h₃ : ‖h₁‖ ≤ 2 * ‖z‖ := by
      refine (norm_sub_le _ _).trans ?_
      have h₅ : ‖κ • z‖ ≤ ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hκ.1.le]
        exact mul_le_of_le_one_left (norm_nonneg z) hκ.2
      rw [norm_smul, norm_imQ hn.2, mul_one, Quaternion.norm_coe, two_mul]
      exact add_le_add ((abs_im_le_norm _).trans h₅) ((abs_re_le_norm _).trans h₅)
    rw [h₂, norm_neg]
    calc ‖D h₁‖ ≤ 1 * ‖h₁‖ := D.le_of_opNorm_le hD h₁
      _ ≤ 2 * |C| * ‖v‖ := by linarith
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · -- the velocity is bounded in a chart
    obtain ⟨p₂, t₂, hpt₂, hp₂, hp₂', ht₂⟩ := id hk₁
    obtain rfl : pt = p₂ := by
      rwa [show c' + coordinate φ c' r _ = φ pt from hsp, coordinate_eq hpt₂ hp₂ hp₂' ht₂,
        add_sub_cancel, φ.left_inv hp, k.1.left_inv hp₂] at hk₂
    obtain rfl : t = t₂ := (Multiset.cons_inj_right _).1 (hpt.symm.trans hpt₂)
    have hqV : q ∈ V := h.subset_source ⟨hζq, hξ.mem_ball _⟩
    have hV := pointVelocity_eq h hφ hc' (hA' k hk).1 (hA' k hk).2.1 hqV
      ((congrArg points (hξ.2 _ hζq)).symm.trans hpt) ⟨hp, hp'⟩ ⟨hp₂, hp₂'⟩
      (fun p hp => ⟨ht p hp, ht₂ p hp⟩) v
    have h₁ := hK k hk ζ' ⟨hζre.1.le, hζre.2.le⟩ (k.1 pt) (mem_closedBall_iff_norm.2 hp₂'.le)
      (pointVelocity Φ k.1 k.2.1 k.2.2 q v) w ?_
    · calc ‖D w‖ ≤ 1 * ‖w‖ := D.le_of_opNorm_le hD w
        _ ≤ K k * ‖pointVelocity Φ k.1 k.2.1 k.2.2 q v‖ := by rwa [one_mul]
        _ ≤ max K₀ 0 * (|C| * ‖v‖) := mul_le_mul
          ((hK₀ (mem_image_of_mem K hk)).trans (le_max_left _ _))
          ((hk₃ v).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg v)))
          (norm_nonneg _) (le_max_right _ _)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
    · let H (p : S) (b : ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap (ζ', p) ((0 : ℂ), b)
      let H' (p : S) : ℝ × EuclideanSpace ℝ (Fin 3) := tangentVector F.frame (F.pageMap (ζ', p)) w
      have h₂ : φ.symm (s ζ) = k.1.symm (k.1 pt) := by rw [hsp, φ.left_inv hp, k.1.left_inv hp₂]
      have h₃ := mfderiv_symm_eq hφ (hA' k hk).1 hp hp₂ (pointVelocity Φ φ c' r q v)
      rw [← hV, ← hsp] at h₃
      have h₄ : H (φ.symm (s ζ)) (P (pointVelocity Φ φ c' r q v)) = H' (φ.symm (s ζ)) :=
        (congrArg (fun a => L (a, P _)) (smul_zero κ).symm).trans ((hG _).symm.trans hw)
      exact (congrArg₂ H h₂.symm h₃.symm).trans (h₄.trans (congrArg H' h₂))

end SeibergWitten.HeegaardPlug
