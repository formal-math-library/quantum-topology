/-
The normal fields of functions on a wide strip are complex linear.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideLift

/-!
# Complex structures on wide strips

Functions on a wide strip with values in `ℂ^g` are normal fields along the surface of a holomorphic
disc. The multiplication by `I` is the complex structure of the normal planes, and this is the right
multiplication of spinors by a unit.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideLift.apply_I_smul`: the part over the pages.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer MeasureTheory Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

omit [CompactSpace S] in
/-- The velocity of a point of a tuple is complex linear in the motion. -/
private theorem pointVelocity_of_smul_I {Tα Tβ : Set (SymmetricProductSpace S g)}
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : ℂ} {r : ℝ} (hc : closedBall c r ⊆ φ.target)
    {q : (ℝ × ℝ) × (Fin g → ℂ)} (hq : q ∈ V) (hqs : Φ q ∈ onePoint φ c r g) {X X' : Fin g → ℂ}
    (hX : GLUB.fibreDeriv Φ q X' = I • GLUB.fibreDeriv Φ q X) :
    pointVelocity Φ φ c r q X' = I * pointVelocity Φ φ c r q X := by
  have h1 := ((contMDiffOn_coordinate hφ hc).contMDiffAt
    ((isOpen_onePoint hc).mem_nhds hqs)).mdifferentiableAt (by simp)
  obtain ⟨B, hB⟩ : ∃ B : (Fin g → ℂ) →L[ℂ] ℂ,
    HasMFDerivAt 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, ℂ) (coordinate φ c r) (Φ q) B := ⟨_, h1.hasMFDerivAt⟩
  have hB' : HasMFDerivAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c r) (Φ q)
    (B.restrictScalars ℝ) := ⟨hB.1, hB.2.restrictScalars ℝ⟩
  have h2 : HasFDerivAt (fun v => coordinate φ c r (Φ (q.1, v)))
      ((B.restrictScalars ℝ).comp (GLUB.fibreDeriv Φ q)) q.2 := by
    have h3 : HasFDerivAt (fun q => coordinate φ c r (Φ q))
        ((B.restrictScalars ℝ).comp (GLUB.flatDeriv Φ q)) q :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hB'.comp q ((h.contMDiffOn.contMDiffAt
        (h.isOpen_source.mem_nhds hq)).mdifferentiableAt (by simp)).hasMFDerivAt)
    exact HasFDerivAt.comp q.2 (f := fun v => (q.1, v)) h3 (hasFDerivAt_prodMk_right q.1 q.2)
  rw [pointVelocity, h2.fderiv]
  exact (congrArg B hX).trans (B.map_smul I _)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- Motions over the pages are complex linear. -/
private theorem DiscSetting.IsMotionMap.apply_of_smul_I
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap Φ ξ E π N N') {p : ℝ × M}
    (hp : π p ∈ E) {X X' : Fin g → ℂ}
    (hX : GLUB.fibreDeriv Φ (((π p).re, (π p).im), CR.rep ξ ((π p).re, (π p).im)) X' =
      I • GLUB.fibreDeriv Φ (((π p).re, (π p).im), CR.rep ξ ((π p).re, (π p).im)) X) :
    let n := imQ (direction D.field.isFrame D.u p.2)
    N p X' = -(N p X * n) ∧ N' p X' = -(N' p X * n) := by
  obtain ⟨-, s, hs, hps⟩ | ⟨h1, -⟩ := hm.exists_eq p
  swap
  · exact (h1 hp).elim
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = π p := ⟨_, rfl⟩
  rw [← hζ] at hp hX hs hps
  have hε := hP.mem_Ioc
  have hS := D.isDiscSection.isCurveSetting
  have hn := contMDiff_direction D.field.isFrame D.u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self D.field.isFrame D.u (hS.field_ne_zero y)
  obtain ⟨r', hr', hc, hq⟩ := exists_mem_onePoint (hE.nodup ζ hp) hs (mem_chart_source ℂ s)
  have hφ : chartAt ℂ s ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas s
  have hsφ := mem_chart_source ℂ s
  generalize chartAt ℂ s = φ at hc hq hφ hsφ
  have hst : φ.symm (φ s + coordinate φ (φ s) r' (stripForm u (ζ.re, ζ.im))) = s := by
    rw [coordinate_eq_of_mem hq hs hsφ (by simpa using hr'), sub_self, add_zero, φ.left_inv hsφ]
  obtain ⟨hs0, hreg, -⟩ := hE.mem_region ζ hp s hs
  obtain ⟨h0, hv⟩ := hE.isPageSection ζ (hE.mem_Ioo ζ hp) s hs hs0 (D.region_subset hreg)
  obtain ⟨hv, he⟩ := hv.self_of_nhds
  obtain ⟨B, -, hB, hB', -⟩ := (isSheetChart_of_onePoint hhol hφ hc).exists_vectors F hε
    hP.isProductAt hhol (hE.mem_strip hε ζ hp) (hE.mem_Ioo ζ hp) hφ hc hq (hst.trans_ne hs0)
  obtain ⟨-, hN, h₀, hh₀, -, hN'⟩ := hm.eq_pageMotion ζ hp φ hφ (φ s) r' hc hq
  simp only [hst, hps] at hN hN' hB h0 hreg hv
  let V (X : Fin g → ℂ) : ℂ :=
    pointVelocity Φ φ (φ s) r' ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X
  have h1 (X : Fin g → ℂ) : derivMap D.field.frame D.σ p (B (0, V X)) = N p X := by
    have h2 := derivMap_eq_pageMotion_chart (Φ := Φ) (ξ := ξ) (X := X) F hε
      (fun x hx hx' => (hP.isProductAt x hx hx').1) hS.isNormalSection.contMDiff
      (hE.mem_Ioo ζ hp) hφ hq (hst.trans_ne hs0) (e := D.field.frame) (w := B (0, V X))
      (.inl ((hB' (0, V X)).trans ?_))
    · simp only [hst, hps] at h2
      rw [h2, hN]
    · rw [← hst] at he
      simp only [tangentVector, he]
      rfl
  have hζs : (ζ.re, ζ.im) ∈ strip :=
    ⟨Ioo_subset_Icc_self (hE.mem_strip hε ζ hp), mem_univ _⟩
  rw [hξ.2 _ hζs] at hq
  have hζV : ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) ∈ _ := h.subset_source ⟨hζs, hξ.mem_ball _⟩
  have h2 : V X' = I * V X := pointVelocity_of_smul_I h hφ hc hζV hq hX
  have h3 : N p X' = -(N p X * imQ (direction D.field.isFrame D.u p.2)) := by
    have h3 : ((0 : ℂ), I * V X) = I • (0, V X) := by simp
    rw [← h1, ← h1, h2, h3, hB, ← hv, hS.isNormalSection.derivMap_imQ_mul hn hn1 hS.contMDiff
      hS.dotProduct_self h0 (interior_subset (D.region_subset hreg)),
      hS.isNormalSection.imQ_mul_derivMap hn hS.contMDiff h0]
  have h4 : h₀ * N' p X' = h₀ * -(N' p X * imQ (direction D.field.isFrame D.u p.2)) := by
    rw [mul_neg, ← mul_assoc, hN', hN', ← hN, h3]
  exact ⟨h3, mul_left_cancel₀ hh₀ h4⟩

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- **The complex structure of the normal planes** is the multiplication by `I`, for the normal
fields of functions on a wide strip, at the points over the pages.

This is weaker than the statement for all points over `D.stripPart Z s i`: the places near the edges
are left out. There `IsWideLift` determines the maps `Λ` and `Λ'` only at the points of the sheets,
so that the statement for all points does not follow from it. -/
theorem DiscSetting.IsWideLift.apply_I_smul
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ℓ₁ : ℝ} (hG : IsCollarGauge Φ u ξ P ν δ ℓ₁ G)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {R' : Fin g ⊕ Fin g → RaySheet w d} {K₁ h₀ r₀ ℓ' s N : ℝ} {K' : ℝ → ℝ}
    {Z : ∀ j, D.EdgeSheet (R' j) K₁ h₀ r₀ j} {π : ℝ × M → ℂ}
    {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hΛ : D.IsWideLift Z Φ ξ G ℓ' s N K' π Λ Λ' A C) {i : Fin g} {p : ℝ × M}
    (hp : π p ∈ widePart c (fun ζ => stripForm u (ζ.re, ζ.im)) (fun _ => ℓ' / 2) s i)
    (v : EuclideanSpace ℂ (Fin g)) :
    let n := imQ (direction D.field.isFrame D.u p.2)
    Λ p (I • v) = -(Λ p v * n) ∧ Λ' p (I • v) = -(Λ' p v * n) := by
  obtain ⟨x₁, r, E, π₀, N₁, N₂, hE, hl⟩ := hΛ.exists_isPageLift
  obtain ⟨h3, h4⟩ := (hl i).motion_eq p hp
  have hq : ((π₀ p).re, (π₀ p).im) ∈ strip :=
    ⟨Ioo_subset_Icc_self (hE.mem_strip hP.mem_Ioc _ h3), mem_univ _⟩
  have h5 (v : Fin g → ℂ) :=
    (hl i).isMotionMap.apply_of_smul_I h hhol hξ hP hE h3 (hG.smul_I _ hq v)
  refine ⟨?_, ?_⟩
  · rw [(h4 _).1, (h4 v).1]
    exact (h5 v.ofLp).1
  · rw [(h4 _).2, (h4 v).2, WithLp.ofLp_smul, smul_comm]
    exact (h5 _).2

end SeibergWitten.HeegaardPlug
