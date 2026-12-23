/-
The surfaces of holomorphic discs in the product of the line and a three-manifold with a plug.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingField

/-!
# Surfaces of holomorphic discs

The almost complex structure on the product of the line and a three-manifold with a plug is that of
the product of a strip and the Heegaard surface. So the points of the tuples of a holomorphic disc
in the symmetric product are a holomorphic curve, which is immersed if the curve of the disc is
clean.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.surface`: the surface of a disc.
* `SeibergWitten.HeegaardPlug.PlugField.isCurveAt`: it is a holomorphic curve.
-/

open Complex Complex.HadamardThreeLines SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The point of the product of the line and the manifold `M` that belongs to a point of the strip
and a point of the surface. -/
def discMap (h : S → ℝ) (f : S × ℝ → M) (q : ℂ × S) : ℝ × M := (q.1.im - h q.2, f (q.2, 2 - q.1.re))

variable {h : S → ℝ} {f : S × ℝ → M} {ζ : ℂ} {p : S}

/-- The derivative of the map from the strip times the surface. -/
theorem hasMFDerivAt_discMap (hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h p)
    (hf : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (p, 2 - ζ.re)) :
    HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (discMap h f) (ζ, p)
      (let A : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h p
      let B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (p, 2 - ζ.re)
      (imCLM.comp (.fst ℝ ℂ ℂ) - A.comp (.snd ℝ ℂ ℂ)).prod
        (B.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (-(reCLM.comp (.fst ℝ ℂ ℂ)))))) := by
  have h₁ : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Prod.fst : ℂ × S → ℂ) (ζ, p)
    (.fst ℝ ℂ ℂ) := hasMFDerivAt_fst _
  have h₂ : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Prod.snd : ℂ × S → S) (ζ, p)
    (.snd ℝ ℂ ℂ) := hasMFDerivAt_snd _
  have h₃ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun ζ => 2 - re ζ) ζ (-reCLM) :=
    (reCLM.hasFDerivAt.const_sub 2).hasMFDerivAt
  have h₄ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) im ζ imCLM := imCLM.hasMFDerivAt
  refine HasMFDerivAt.prodMk ?_ ?_
  · exact (h₄.comp (ζ, p) h₁).sub (hh.hasMFDerivAt.comp (ζ, p) h₂)
  · exact hf.hasMFDerivAt.comp (ζ, p) (h₂.prodMk (h₃.comp (ζ, p) h₁))

theorem injective_mfderiv_discMap (hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h p)
    (hf : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (p, 2 - ζ.re))
    (hi : Function.Injective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (p, 2 - ζ.re))) :
    Function.Injective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (discMap h f)
      (ζ, p)) := by
  rw [(hasMFDerivAt_discMap hh hf).mfderiv]
  intro (a : ℂ × ℂ) (b : ℂ × ℂ) hab
  have h₁ : ((a.2, -a.1.re) : ℂ × ℝ) = (b.2, -b.1.re) := hi (congrArg Prod.snd hab)
  have h₂ : a.2 = b.2 := congrArg Prod.fst h₁
  have h₃ : a.1.im - (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h p a.2) =
    b.1.im - (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h p b.2) := congrArg Prod.fst hab
  rw [h₂, sub_left_inj] at h₃
  exact Prod.ext (Complex.ext (neg_injective (congrArg Prod.snd h₁)) h₃) h₂

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : ExactField o}

namespace ExactField

/-- The almost complex structure on the span of the field and the line. -/
theorem leftMul_vector {x : M} (h₁ : F.field x ⬝ᵥ F.field x = 1) (a : ℂ) :
    leftMul F.isFrame F.field x (a.re, a.im • F.vector (F.field x) x) =
      ((I * a).re, (I * a).im • F.vector (F.field x) x) := by
  refine (F.leftMul_eq x _).trans (Prod.ext ?_ ?_)
  · change -(F.field x ⬝ᵥ F.coord x (a.im • F.vector (F.field x) x)) = (I * a).re
    rw [map_smul, F.coord_vector, dotProduct_smul, h₁]
    simp
  · change F.vector (a.re • F.field x + F.field x ⨯₃ F.coord x (a.im • F.vector (F.field x) x)) x =
      (I * a).im • F.vector (F.field x) x
    rw [map_smul, F.coord_vector, map_smul, cross_self, smul_zero, add_zero, I_mul_im,
      ← F.coord_symm_apply, ← F.coord_symm_apply, map_smul]

/-- Where the structure is a product, the map from the strip times the surface is holomorphic. -/
theorem IsProductAt.leftMul_mfderiv (hF : F.IsProductAt h f (p, 2 - ζ.re))
    (hf : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (p, 2 - ζ.re))
    (h₁ : F.field (f (p, 2 - ζ.re)) ⬝ᵥ F.field (f (p, 2 - ζ.re)) = 1) (a : ℂ × ℂ) :
    leftMul F.isFrame F.field (f (p, 2 - ζ.re)) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) (discMap h f) (ζ, p) a) =
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (discMap h f) (ζ, p) (I • a) := by
  let D (b : ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
    (-(show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h p b),
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (p, 2 - ζ.re) (b, (0 : ℝ)))
  let V : EuclideanSpace ℝ (Fin 3) := F.vector (F.field (f (p, 2 - ζ.re))) (f (p, 2 - ζ.re))
  let B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (p, 2 - ζ.re)
  have hB (b : ℂ) (t : ℝ) : B (b, t) = t • V + B (b, 0) := by
    have h₂ : B (0, 1) = V := hF.mfderiv_apply
    rw [← h₂, ← map_smul, ← map_add]
    simp
  have hD (b : ℂ × ℂ) : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (discMap h f)
      (ζ, p) b = (((-I * b.1).re, (-I * b.1).im • V) : ℝ × EuclideanSpace ℝ (Fin 3)) + D b.2 := by
    rw [(hasMFDerivAt_discMap (hF.contMDiffAt.mdifferentiableAt (by simp)) hf).mfderiv]
    refine Prod.ext ?_ ?_
    · rw [show (-I * b.1).re = b.1.im by simp]
      exact sub_eq_add_neg _ _
    · change B (b.2, -b.1.re) = (-I * b.1).im • V + B (b.2, 0)
      rw [hB, show (-I * b.1).im = -b.1.re by simp]
  rw [hD, hD]
  refine (map_add _ _ _).trans (congrArg₂ _ ((F.leftMul_vector h₁ _).trans ?_)
    (hF.leftMul_apply a.2))
  rw [Prod.smul_fst, smul_eq_mul, mul_left_comm]
  rfl

end ExactField

variable [RiemannSurface S] [Nonempty S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

namespace PlugField

/-- The surface in the product of the line and the manifold that belongs to a map `v` of the strip
to the symmetric product of the Heegaard surface. -/
def surface (F : PlugField o ι a b c thin T L) {d : ℕ} (v : ℂ → SymmetricProductSpace S d) :
    Set (ℝ × M) :=
  {q | ∃ ζ ∈ verticalStrip 0 1, ∃ p ∈ points (v ζ), p ≠ c.symm 0 ∧
    discMap F.height F.page (ζ, p) = q}

/-- **The surface of a clean disc** is a holomorphic curve between the pages, also for a moving
field that is equal to the field of the plug there. -/
theorem isCurveAt (F : PlugField o ι a b c thin T L) {d : ℕ}
    {v : ℂ → SymmetricProductSpace S d} {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1)
    (hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω v ζ)
    (h : FloerAnalysis.GenericCurves.IsCleanAt (c.symm 0) v ζ) {p : S} (hp : p ∈ points (v ζ))
    (hpc : p ≠ c.symm 0)
    (hF : ∀ᶠ q in 𝓝 (p, 2 - ζ.re), F.toExactField.IsProductAt F.height F.page q ∧
      F.field (F.page q) ⬝ᵥ F.field (F.page q) = 1) {G : ℝ → ExactField o}
    (hG : ∀ᶠ q in 𝓝 (discMap F.height F.page (ζ, p)),
      (∀ k, (G q.1).frame k q.2 = F.frame k q.2) ∧ (G q.1).field q.2 = F.field q.2)
    {S' : Set (ℝ × M)}
    (hS : ∀ᶠ q in 𝓝 (discMap F.height F.page (ζ, p)), q ∈ S' ↔ q ∈ F.surface v) :
    IsCurveAt G S' (discMap F.height F.page (ζ, p)) := by
  -- the part of the strip times the surface where the structure is a product
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 hF
  let m (q : ℂ × S) : S × ℝ := (q.2, 2 - q.1.re)
  have hm : Continuous m := by fun_prop
  let U : Set (ℂ × S) := m ⁻¹' (F.page.source ∩ V)
  have hU : IsOpen U := (F.page.open_source.inter hVo).preimage hm
  have hs (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) (p : S) (hpc : p ≠ c.symm 0) :
      m (ζ, p) ∈ F.page.source := by
    rw [F.page_source]
    have h₁ : 0 < ζ.re ∧ ζ.re < 1 := hζ
    exact ⟨hpc, ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩,
      fun h₂ => absurd h₂ (by simp only [m]; linarith),
      fun h₂ => absurd h₂ (by simp only [m]; linarith)⟩
  have hO : U ∩ verticalStrip 0 1 ×ˢ {c.symm 0}ᶜ ∈ 𝓝 (ζ, p) :=
    (hU.inter ((isOpen_Ioo.preimage continuous_re).prod isOpen_compl_singleton)).mem_nhds
      ⟨⟨hs ζ hζ p hpc, hpV⟩, hζ, hpc⟩
  obtain ⟨γ, hγ₀, hγ, hγd, hγv, hγr⟩ := h.exists_immersion hv hp hO
  have hγU (z : ℂ) : γ z ∈ U := (hγv z).1.1
  have hprod (q : ℂ × S) (hq : q ∈ U) : F.toExactField.IsProductAt F.height F.page (m q) :=
    (hV _ hq.2).1
  have hpage (q : ℂ × S) (hq : q ∈ U) : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F.page (m q) :=
    F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds hq.1)
  have hγ' : ∀ᶠ z in 𝓝 0, HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) γ z
      ((mfderiv 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) γ z : ℂ →L[ℂ] ℂ × ℂ).restrictScalars ℝ) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hγ] with z hz
    have hz := (hz.mdifferentiableAt (by simp)).hasMFDerivAt
    exact ⟨hz.1, hz.2.restrictScalars ℝ⟩
  have hpi : F.page.MDifferentiable (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) :=
    ⟨F.isSmoothChart_page.contMDiffOn.mdifferentiableOn (by simp),
      F.isSmoothChart_page.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  let w (z : ℂ) : ℝ × M := discMap F.height F.page (γ z)
  have hw : ∀ᶠ z in 𝓝 0, HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) w z
      ((mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (discMap F.height F.page) (γ z)).comp
      ((mfderiv 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) γ z : ℂ →L[ℂ] ℂ × ℂ).restrictScalars ℝ)) := by
    filter_upwards [hγ'] with z hz
    exact ((hasMFDerivAt_discMap ((hprod _ (hγU z)).contMDiffAt.mdifferentiableAt (by simp))
      ((hpage _ (hγU z)).mdifferentiableAt (by simp))).mdifferentiableAt.hasMFDerivAt).comp z hz
  have hw₀ : w 0 = discMap F.height F.page (ζ, p) := congrArg (discMap F.height F.page) hγ₀
  rw [← hw₀] at hG hS
  have hwc : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w z := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hγ] with z hz
    have h₁ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ γ z :=
      ⟨hz.1, (hz.2.restrict_scalars ℝ).of_le le_top⟩
    have h₂ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ im (γ z).1 := imCLM.contDiff.contMDiff.contMDiffAt
    have h₃ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun ζ => 2 - re ζ) (γ z).1 :=
      (contDiff_const.sub reCLM.contDiff).contMDiff.contMDiffAt
    exact (((h₂.comp z h₁.fst).sub ((hprod _ (hγU z)).contMDiffAt.comp z h₁.snd)).prodMk
      ((hpage _ (hγU z)).comp z (h₁.snd.prodMk
        (ContMDiffAt.comp z (g := fun ζ : ℂ => 2 - ζ.re) h₃ h₁.fst))))
  refine ⟨w, hw₀, hwc, ?_, ?_, fun r hr => ?_⟩
  · rw [hw.self_of_nhds.mfderiv]
    exact (injective_mfderiv_discMap ((hprod _ (hγU 0)).contMDiffAt.mdifferentiableAt (by simp))
      ((hpage _ (hγU 0)).mdifferentiableAt (by simp)) (hpi.mfderiv_injective (hγU 0).1)).comp hγd
  · filter_upwards [hw, hwc.self_of_nhds.continuousAt.eventually hG] with z hz hzG a
    refine ⟨I * a, ?_⟩
    rw [hz.mfderiv, EmbeddedContact.Flat.leftMul_congr (he := F.isFrame) hzG.1 hzG.2]
    refine Eq.trans ?_ ((hprod _ (hγU z)).leftMul_mfderiv
      ((hpage _ (hγU z)).mdifferentiableAt (by simp)) (hV _ (hγU z).2).2 _).symm
    exact congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (discMap F.height F.page) (γ z)) ((mfderiv 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) γ z).map_smul I a)
  · -- nearby points of the surface belong to nearby points of the strip times the surface
    let N (q : ℝ × M) : ℂ × S := let s := F.page.symm q.2; (⟨2 - s.2, q.1 + F.height s.1⟩, s.1)
    have hN (q : ℂ × S) (hq : m q ∈ F.page.source) : N (discMap F.height F.page q) = q := by
      have h₁ : F.page.symm (F.page (m q)) = m q := F.page.left_inv hq
      simp only [N, discMap]
      rw [h₁]
      simp [m]
    have hNc : ContinuousAt N (w 0) := by
      have h₁ : ContinuousAt (fun q : ℝ × M => F.page.symm q.2) (w 0) :=
        ContinuousAt.comp (g := F.page.symm) (f := Prod.snd)
          (F.page.continuousAt_symm (F.page.map_source (hγU 0).1)) continuousAt_snd
      have h₂ : ContinuousAt F.height (F.page.symm (w 0).2).1 := by
        rw [show F.page.symm (w 0).2 = m (γ 0) from F.page.left_inv (hγU 0).1]
        exact (hprod _ (hγU 0)).contMDiffAt.continuousAt
      have h₃ : ContinuousAt (fun q : ℝ × M => F.height (F.page.symm q.2).1) (w 0) :=
        ContinuousAt.comp (g := F.height) (f := fun q : ℝ × M => (F.page.symm q.2).1) h₂ h₁.fst
      exact (equivRealProdCLM.symm.continuous.continuousAt.comp
        ((continuousAt_const.sub h₁.snd).prodMk (continuousAt_fst.add h₃))).prodMk h₁.fst
    have hN₀ : N (w 0) = (ζ, p) := by rw [hN _ (hγU 0).1, hγ₀]
    filter_upwards [hNc.eventually (hN₀ ▸ hγr r hr), hS] with q hq hqS
    rw [hqS]
    constructor
    · rintro ⟨ζ', hζ', p', hp', hpc', rfl⟩
      rw [hN _ (hs ζ' hζ' p' hpc')] at hq
      obtain ⟨z, hz, hzq⟩ := hq hp'
      exact ⟨z, hz, congrArg (discMap F.height F.page) hzq⟩
    · rintro ⟨z, -, rfl⟩
      exact ⟨_, (hγv z).1.2.1, _, (hγv z).2, (hγv z).1.2.2, rfl⟩

end PlugField

end SeibergWitten.HeegaardPlug
