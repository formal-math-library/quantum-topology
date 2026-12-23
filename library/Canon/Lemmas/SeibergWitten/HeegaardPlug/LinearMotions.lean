/-
Complex linear fields along the surface of a holomorphic disc in a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLifts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetVectors
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.LinearLifts

/-!
# Complex linear fields along the surface of a disc

Functions on the wide strip of a holomorphic disc are normal fields along its surface. We show that
these fields are complex linear: multiplication of the functions with `I` turns the spinors by the
direction of the vector field. Over the pages they are motions of the points of the disc, and behind
the edges they are given by the linearised equation.

## Main results

* `SeibergWitten.HeegaardPlug.pageMotion_eq_neg_mul`: motions of the points in the pages.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve.apply_smul_I`: the fields on the wide strip.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Manifold
open Metric SeibergWitten.VortexSurface Set SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **Behind the edges** the fields of functions are complex linear. -/
theorem DiscSetting.IsEdgeSheet.apply_I_mul [MeasurableSpace M] [BorelSpace M]
    {q : ℂ → SymmetricProductSpace S g} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t}
    {A : EdgeAxis w d} {j : Fin g ⊕ Fin g} {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M}
    {E k : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B : Set ℝ} {m c' : ℂ → ℝ}
    (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k n n' S₀ B m c') {z : ℂ}
    (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) (b : ℂ) :
    let D' := derivMap D.field.frame D.σ (F₁ z)
    let n₀ := imQ (direction D.field.isFrame D.u (F₁ z).2)
    D' (E z (I * b)) = -(D' (E z b) * n₀) ∧ k z (I * b) = -(k z b * n₀) := by
  obtain ⟨A₁, A', Q, hF, hA⟩ := h.exists_isSurfaceChart
  obtain ⟨hn, -, -, -, hk⟩ := h.factors z hz
  have hS := D.isDiscSection.isCurveSetting
  have h0 (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) :
      F₁ z ∈ interior D.domain ∧ D.σ (F₁ z).1 (F₁ z).2 = 0 :=
    ⟨D.region_subset (h.mem_region z hz).1, (h.mem_region z hz).2.1⟩
  exact ⟨hF.derivMap_I_mul hS h0 hz hn (fun b => (hA z hz b).1) (fun b => (hA z hz b).2) b,
    hF.apply_I_mul hS h0 hz hn (fun b => (hA z hz b).1) (fun b => (hA z hz b).2) hk b⟩

variable [RiemannSurface S] [Nonempty S] {Tα Tβ : Set (SymmetricProductSpace S g)}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}

/-- **The velocity of a point** of a tuple is complex linear. -/
theorem pointVelocity_eq_I_mul (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ}
    (hc : closedBall c' r ⊆ φ.target) {q : (ℝ × ℝ) × (Fin g → ℂ)} (hq : q ∈ V)
    (hqs : Φ q ∈ onePoint φ c' r g) {X Y : Fin g → ℂ}
    (hXY : GLUB.fibreDeriv Φ q Y = I • GLUB.fibreDeriv Φ q X) :
    pointVelocity Φ φ c' r q Y = I * pointVelocity Φ φ c' r q X := by
  have h1 : MDifferentiableAt 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, ℂ) (coordinate φ c' r) (Φ q) :=
    ((contMDiffOn_coordinate hφ hc).contMDiffAt
      ((isOpen_onePoint hc).mem_nhds hqs)).mdifferentiableAt (by simp)
  have h2 := h1.hasMFDerivAt
  set D : (Fin g → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, ℂ) (coordinate φ c' r) (Φ q)
  have h3 : HasMFDerivAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c' r) (Φ q) (D.restrictScalars ℝ) :=
    ⟨h2.1, h2.2.restrictScalars ℝ⟩
  have h4 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × (Fin g → ℂ)) 𝓘(ℝ, Fin g → ℂ) Φ q
      (GLUB.flatDeriv (E := Fin g → ℂ) Φ q) :=
    ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h5 : HasMFDerivAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, (ℝ × ℝ) × (Fin g → ℂ)) (fun v => (q.1, v)) q.2
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin g → ℂ)) :=
    (hasFDerivAt_prodMk_right q.1 q.2).hasMFDerivAt
  have h6 : HasFDerivAt (fun v => coordinate φ c' r (Φ (q.1, v)))
      ((D.restrictScalars ℝ).comp (GLUB.fibreDeriv Φ q)) q.2 :=
    hasMFDerivAt_iff_hasFDerivAt.1 (h3.comp q.2 (f := fun v => Φ (q.1, v))
      (HasMFDerivAt.comp q.2 (g := Φ) (f := fun v => (q.1, v)) h4 h5))
  rw [pointVelocity, h6.fderiv]
  exact (congrArg D hXY).trans (D.map_smul I _)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {ξ : StripSections g p}

/-- **Motions in the pages** are complex linear: the normal planes are turned like the spinors. -/
theorem pageMotion_eq_neg_mul (F : PlugField o ι a b c thin T L) {ε μ : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R') (hσ : IsPageSection F ε μ u e v Ω σ) {ζ : ℂ}
    (hζ' : ζ ∈ verticalStrip 0 1) (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ}
    (hc : closedBall c' r ⊆ φ.target) (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
    let s : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
    let p := F.pageMap (narrowPoint ε μ (ζ, s))
    s ≠ c.symm 0 → p ∈ interior Ω → ∀ {X Y : Fin g → ℂ},
      GLUB.fibreDeriv Φ ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) Y =
        I • GLUB.fibreDeriv Φ ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X →
      pageMotion F ε μ σ Φ u ξ φ c' r ζ Y =
        -(pageMotion F ε μ σ Φ u ξ φ c' r ζ X * imQ (direction he τ p.2)) := by
  intro s p h0 hp X Y hXY
  have hs : s ∈ points (stripForm u (ζ.re, ζ.im)) := by
    obtain ⟨t, h1, -⟩ := exists_points_eq_cons_coordinate hq rfl
    exact h1 ▸ Multiset.mem_cons_self _ _
  obtain ⟨hp0, hpv⟩ := hσ ζ hζ s hs h0 hp
  obtain ⟨hv, he'⟩ : v p.1 p.2 = F.field p.2 ∧ ∀ k, e k p.2 = F.frame k p.2 := hpv.self_of_nhds
  have hn := contMDiff_direction he τ hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self he τ (hS.field_ne_zero y)
  obtain ⟨E, -, hE, hEG, -⟩ := (isSheetChart_of_onePoint hhol hφ hc).exists_vectors F hε hF hhol hζ'
    hζ hφ hc hq h0
  have htan : tangentVector F.frame p = tangentVector e p := by
    funext w
    simp only [tangentVector, he']
    rfl
  have key (X : Fin g → ℂ) := derivMap_eq_pageMotion_chart (Φ := Φ) (ξ := ξ) F hε
    (fun x hx hx' => (hF x hx hx').1) hS.isNormalSection.contMDiff hζ hφ hq (X := X) h0
    (.inl ((hEG _).trans (congrFun htan _)))
  have hζs : (ζ.re, ζ.im) ∈ strip := ⟨Ioo_subset_Icc_self hζ', mem_univ _⟩
  have hζV : ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) ∈ V := h.subset_source ⟨hζs, hξ.mem_ball _⟩
  have h1 := pointVelocity_eq_I_mul h hφ hc hζV (by rwa [← hξ.2 _ hζs]) hXY
  have h2 : ((0 : ℂ), I * pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X) =
      I • (0, pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X) := by simp
  rw [← key Y, ← key X, h1, h2, hE, ← hv]
  refine (hS.isNormalSection.derivMap_imQ_mul hn hn1 hS.contMDiff hS.dotProduct_self hp0
    (interior_subset hp) _).trans ?_
  rw [hS.isNormalSection.imQ_mul_derivMap hn hS.contMDiff hp0]

/-- **Motions over the pages**, as functions on the surface, are complex linear. -/
theorem DiscSetting.IsMotionMap.apply_smul_I (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap Φ ξ E π N N')
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : IsDiscFrame Φ ξ G) (z : ℝ × M)
    (b : Fin g → ℂ) : let G₀ := G ((π z).re, (π z).im)
    let n := imQ (direction D.field.isFrame D.u z.2)
    N z (G₀ (I • b)) = -(N z (G₀ b) * n) ∧ N' z (G₀ (I • b)) = -(N' z (G₀ b) * n) := by
  intro G₀ n
  obtain ⟨hπ, s, hs, hp⟩ | ⟨-, hN, hN'⟩ := hm.exists_eq z
  · obtain ⟨φ, hφ, c', r', hc, hq, rfl⟩ := exists_onePoint_chart (hE.nodup _ hπ) hs
    obtain ⟨h1, h2, -⟩ := hE.mem_region _ hπ _ hs
    obtain ⟨-, h3, h', h4, -, h5⟩ := hm.eq_pageMotion _ hπ φ hφ c' r' hc hq
    have hζ := hE.mem_strip hP.mem_Ioc _ hπ
    have hζs : ((π z).re, (π z).im) ∈ strip := ⟨Ioo_subset_Icc_self hζ, mem_univ _⟩
    have h6 := pageMotion_eq_neg_mul F hP.mem_Ioc hP.isProductAt h hhol hξ
      D.isDiscSection.isCurveSetting hE.isPageSection hζ (hE.mem_Ioo _ hπ) hφ hc hq h1
      (D.region_subset h2) (hG.fibreDeriv_smul _ hζs b)
    simp only [hp] at h3 h5 h6
    refine ⟨by rw [h3, h6], mul_left_cancel₀ h4 ?_⟩
    rw [h5, h6, mul_neg, ← mul_assoc, h5]
  · simp [hN, hN']

/-- **The fields on the wide strip of a disc are complex linear**: multiplication with `I` is
multiplication with the direction of the vector field on the right, up to the sign. -/
theorem DiscSetting.IsWideCurve.apply_smul_I [MeasurableSpace M] [BorelSpace M] {s : S} {n : ℕ}
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {R₀ : RegularDisc p a b s x y u n} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : IsDiscFrame R₀.chart R₀.curve G) {A : Fin g ⊕ Fin g → EdgeAxis w d} {K₁ ℓ' : ℝ}
    (hℓ' : ℓ' ≤ 1) {x₀ x₁ : Fin g ⊕ Fin g → ℝ} {X : WideCurve M g}
    (h : D.IsWideCurve R₀ G A K₁ ℓ' x₀ x₁ X) (z : ℝ × M) (b : EuclideanSpace ℂ (Fin g)) :
    let n := imQ (direction D.field.isFrame D.u z.2)
    X.L z (I • b) = -(X.L z b * n) ∧ X.L' z (I • b) = -(X.L' z b * n) := by
  obtain ⟨r, E, π, N, N', F₁, E', k, n₁, n₂, S₀, B, m, c', -, -, hE, hm, hs, -, -, -, hj⟩ :=
    h.exists_isAtlas
  refine hj.apply_smul_I (n := fun z => imQ (direction D.field.isFrame D.u z.2)) (fun z b => ?_)
    (fun i e z hz hz' => (hs (edgeHandle i e)).apply_I_mul ?_) z b
  · have h1 := hm.apply_smul_I R₀.isDiscChart R₀.isHolomorphicDisk R₀.isSectionOf hP hE hG z
    let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
    have h2 := (h1 (((1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε) * I : ℂ) • e b)).2
    rw [smul_comm] at h2
    refine ⟨(h1 (e b)).1, ?_⟩
    push_cast
    exact h2
  · rw [mem_sheetPart_edgePlaces] at hz
    have h1 : (edgeCoord (zeroSign (edgeHandle i e)) z).re ≤ 0 := by
      by_contra! h1
      have h2 := hz.2.trans_le hℓ'
      rw [re_edgeCoord_edgeHandle] at h1 h2
      refine hz' ?_
      cases e <;> simp only [if_true, Bool.false_eq_true, if_false] at h1 h2 <;> constructor <;>
        linarith
    exact ⟨by linarith [hz.1, D.pos], by linarith [hP.edge_mem_Ioc.1]⟩

end SeibergWitten.HeegaardPlug
