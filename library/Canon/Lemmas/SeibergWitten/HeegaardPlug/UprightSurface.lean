/-
Charts of the surface of a holomorphic disc in the pages of a plug, which keep the position in the
strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageVelocity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UprightChart
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartProducts

/-!
# Upright charts of the surface in the pages

The points of the tuples of a holomorphic disc give a surface between the pages of a plug. Where a
tuple has one point in a coordinate disc, the position in the strip is a coordinate of the surface.
The linearised equation is the Cauchy-Riemann equation there, and motions of the tuples give bounded
normal fields, also near the branch points of the disc.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_uprightDualChart`: with products.
* `SeibergWitten.HeegaardPlug.PlugField.exists_uprightChart`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- The derivative of a normal section does not make vectors longer. -/
private theorem norm_le_one {v n : Fin 3 → ℝ} {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {N : ℂ × ℂ →L[ℝ] ℍ[ℝ]} {K : ℝ}
    (h : IsCurvePoint v n D N K) : ‖D‖ ≤ 1 := by
  refine D.opNorm_le_bound zero_le_one fun x => ?_
  have h₁ : ‖D x‖ * ‖D x‖ ≤ ‖x‖ * ‖D x‖ := by
    have h₂ := real_inner_le_norm x (D.adjoint (D x))
    rwa [h.norm_adjoint (h.imQ_mul x), ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_mul_norm] at h₂
  rw [one_mul]
  rcases (norm_nonneg (D x)).eq_or_lt with h₂ | h₂
  · exact h₂ ▸ norm_nonneg x
  · exact le_of_mul_le_mul_right h₁ h₂

section Congr

variable {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {v v' : ℝ → M → Fin 3 → ℝ}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Coordinates for one field and frame are coordinates for another where these are the same. -/
private theorem isComplexChart_congr {N N' : Set (ℂ × ℂ)} {G : ℂ × ℂ → ℝ × M}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsComplexChart he v N G J) (hN' : IsOpen N')
    (hN : N' ⊆ N) (hev : ∀ x ∈ N', v' (G x).1 (G x).2 = v (G x).1 (G x).2 ∧
      ∀ k, e' k (G x).2 = e k (G x).2) : IsComplexChart he' v' N' G J :=
  ⟨hN', h.contMDiffOn.mono hN, h.contDiffOn.mono hN, fun x hx a => by
    rw [EmbeddedContact.Flat.leftMul_congr (he := he) (hev x hx).2 (hev x hx).1]
    exact h.leftMul_apply x (hN hx) a⟩

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Charts of a surface for one field and frame are charts for another if these are the same near
the surface. -/
private theorem isSurfaceChart_congr {K : ℝ} {U : Set ℂ} {f : ℂ → ℝ × M} {E E' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsSurfaceChart he v K U f E A A' C)
    (hev : ∀ z ∈ U, ∀ᶠ x in 𝓝 (f z), v' x.1 x.2 = v x.1 x.2 ∧ ∀ k, e' k x.2 = e k x.2)
    (hE : ∀ z ∈ U, E' z = E z) : IsSurfaceChart he' v' K U f E' A A' C := by
  have h0 (z : ℂ) (hz : z ∈ U) : tangentVector e' (f z) = tangentVector e (f z) := by
    funext x
    simp only [tangentVector, (hev z hz).self_of_nhds.2]
    rfl
  refine ⟨h.isOpen, h.injOn, fun z hz => ?_, fun z hz x y w hw => ?_⟩
  · obtain ⟨N, G, J, hN, hzN, h1⟩ := h.exists_isComplexChart z hz
    set O := interior {x : ℝ × M | v' x.1 x.2 = v x.1 x.2 ∧ ∀ k, e' k x.2 = e k x.2} with hO
    refine ⟨N ∩ G ⁻¹' O, G, J, isComplexChart_congr hN
      (hN.contMDiffOn.continuousOn.isOpen_inter_preimage hN.isOpen isOpen_interior)
      inter_subset_left fun x hx => interior_subset (s := {x : ℝ × M | v' x.1 x.2 = v x.1 x.2 ∧
        ∀ k, e' k x.2 = e k x.2}) hx.2, ⟨hzN, ?_⟩, fun x hx => ?_⟩
    · show G (z, 0) ∈ O
      rw [(h1 z hzN).2.1]
      exact mem_interior_iff_mem_nhds.2 (hev z hz)
    · obtain ⟨h2, h3, h4, h5⟩ := h1 x hx.1
      exact ⟨h2, h3, fun b => by rw [h0 x h2, hE x h2]; exact h4 b, h5⟩
  · rw [hE z hz]
    exact h.norm_le z hz x y w (hw.trans (congrFun (h0 z hz) w))

end Congr

/-- **Upright charts of the surface** in the pages, with products. Its linearised equation is the
Cauchy-Riemann equation there, and motions of the tuples give bounded normal fields. -/
theorem PlugField.exists_uprightDualChart (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ) :
    ∃ K : ℝ, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ),
      closedBall c' r ⊆ φ.target →
      let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
      ∀ Q : Set (ℝ × ℂ), IsCompact Q → (∀ y ∈ Q, y.1 ∈ Icc 0 (ε / 2) ∧
        ε - y.1 + (1 - 2 * ε + 2 * y.1) * y.2.re ∈ Ioo ε (1 - ε) ∧
        stripForm u (y.2.re, y.2.im) ∈ onePoint φ c' r g ∧ φ.symm (s y.2) ≠ c.symm 0) →
      ∃ K' : ℝ, ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
        {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, 0 < μ →
        IsCurveSetting he τ v Ω σ P B d foot R' →
        let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
        let p (ζ : ℂ) : ℝ × M := G (ζ, s ζ)
        (∀ ζ, (μ, ζ) ∈ Q → p ζ ∈ interior Ω ∧ σ (p ζ).1 (p ζ).2 = 0 ∧
          ∀ᶠ x in 𝓝 (p ζ), v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
        ∃ (k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (α : ℂ → ℝ),
          IsCurveChart he τ v σ P B d foot K' (interior {ζ | (μ, ζ) ∈ Q}) p
            k k' (fun _ => .mul ℝ ℂ I) (fun _ => -.id ℝ ℂ) (fun _ => 0) ∧
          IsDualChart he τ v σ d foot Ω K' (interior {ζ | (μ, ζ) ∈ Q}) p k k' α ∧
          ∀ ζ ∈ interior {ζ | (μ, ζ) ∈ Q}, ∃ h : ℍ[ℝ], α ζ = ‖h‖ ^ 2 ∧ 1 ≤ K' * ‖h‖ ∧ ‖h‖ ≤ K' ∧
            (∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ z = tangentVector e (p ζ)
              (z.re • h + z.im • (imQ (v (p ζ).1 (p ζ).2) * h))) ∧
            (∀ z : ℂ, h * k' ζ (I * z) = k ζ z ∧ ∀ w : ℍ[ℝ],
              mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), z) =
                tangentVector e (p ζ) w → k ζ z = derivMap e σ (p ζ) w) ∧
            ∀ X : Fin g → ℂ,
              ‖k ζ (pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X)‖ ≤ K * ‖X‖ := by
  obtain ⟨K, hK⟩ := F.exists_norm_pointVelocity_le hε hF ha hb hu h hhol hξ hca hz
  refine ⟨K, fun φ hφ c' r hc => ?_⟩
  intro s Q hQ hQN
  let N₀ : Set (ℂ × ℂ) := {x | x.1 ∈ verticalStrip 0 1 ∧
    stripForm u (x.1.re, x.1.im) ∈ onePoint φ c' r g ∧ s x.1 + x.2 ∈ ball c' r}
  let G₀ (x : ℂ × ℂ) : ℂ × S := (x.1, φ.symm (s x.1 + x.2))
  let J₀ (_ : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := I • .id ℝ (ℂ × ℂ)
  have hs : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N₀ G₀ J₀ :=
    isSheetChart_of_onePoint hhol hφ hc
  have hQ₀ (y : ℝ × ℂ) (hy : y ∈ Q) : (y.2, 0) ∈ N₀ ∧
      (narrowPoint ε y.1 (G₀ (y.2, 0))).1.re ∈ Ioo ε (1 - ε) ∧ (G₀ (y.2, 0)).2 ≠ c.symm 0 := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hQN y hy
    have h₆ : 0 < 1 - 2 * ε + 2 * y.1 := by linarith [hε.2]
    refine ⟨⟨⟨?_, ?_⟩, h₄, ?_⟩, ?_, ?_⟩
    · by_contra h₇
      linarith [mul_nonpos_of_nonneg_of_nonpos h₆.le (not_lt.1 h₇), h₃.1]
    · by_contra h₇
      linarith [mul_le_mul_of_nonneg_left (not_lt.1 h₇) h₆.le, h₃.2]
    · obtain ⟨p, t, h₇, h₈, h₉, h₁₀⟩ := h₄
      show c' + coordinate φ c' r _ + 0 ∈ ball c' r
      rw [add_zero, coordinate_eq h₇ h₈ h₉ h₁₀, add_sub_cancel]
      exact mem_ball_iff_norm.2 h₉
    · simpa [narrowPoint, G₀] using h₃
    · simpa [G₀] using h₅
  obtain ⟨K₀, hK₀, hKQ⟩ := hs.exists_isSurfaceChart_of_isCompact F hε hQ
    (fun y hy => ⟨(hQN y hy).1.1, hQ₀ y hy⟩) hF
  refine ⟨K₀ ^ 6, fun {μ e he v τ Ω σ P B d foot R'} hμ hS => ?_⟩
  intro G p hp
  let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (G₀ x))
  have hG₂ := hs.isComplexChart F (μ := μ) (he := F.isFrame) (v := fun _ => F.field) hε.1 hF
    fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  have hpG : (fun z => G₁ (z, 0)) = p := funext fun z => by
    simp only [G₁, G₀, p, G, add_zero]
  have hp' (z : ℂ) (hz : (μ, z) ∈ Q) : G₁ (z, 0) ∈ interior Ω ∧ σ (G₁ (z, 0)).1 (G₁ (z, 0)).2 = 0 ∧
      ∀ᶠ x in 𝓝 (G₁ (z, 0)), v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2 := by
    have h₁ := hp z hz
    rwa [← congrFun hpG z] at h₁
  have hc₁ : IsSurfaceChart he v K₀ (interior {z | (μ, z) ∈ Q}) (fun z => G₁ (z, 0))
      (fun z => (boxQuaternion he G₁ (z, 0)).comp (.inr ℝ ℂ ℂ)) (curveLead J₀) (curveTurn J₀)
      (curveTerm J₀) := isSurfaceChart_congr (hKQ (μ := μ) (he := F.isFrame) (v := fun _ => F.field)
        fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩)
        (fun z hz => (hp' z (interior_subset (s := {z | (μ, z) ∈ Q}) hz)).2.2) fun z hz => by
    have h₀ := (hp' z (interior_subset (s := {z | (μ, z) ∈ Q}) hz)).2.2.self_of_nhds.2
    refine congrArg (ContinuousLinearMap.comp · _) (ContinuousLinearMap.ext fun a => ?_)
    refine injective_tangentVector he ((tangentVector_boxQuaternion G₁ (z, 0) a).trans
      ((tangentVector_boxQuaternion (he := F.isFrame) G₁ (z, 0) a).symm.trans ?_))
    simp only [tangentVector, h₀]
    rfl
  have hJ₁ : curveLead J₀ = fun _ => .mul ℝ ℂ I := funext fun z => by
    ext; simp [curveLead, J₀]
  have hJ₂ : curveTurn J₀ = fun _ => -.id ℝ ℂ := funext fun z => by
    ext; simp [curveTurn, J₀]
  have hJ₃ : curveTerm J₀ = fun _ => 0 := funext fun z => by
    ext; simp [curveTerm, J₀]
  have hQi (z : ℂ) (hz : z ∈ interior {z | (μ, z) ∈ Q}) : (μ, z) ∈ Q :=
    interior_subset (s := {z | (μ, z) ∈ Q}) hz
  obtain ⟨k', hk, hk'⟩ := hc₁.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK₀
    fun z hz => ⟨(hp' z (hQi z hz)).1, (hp' z (hQi z hz)).2.1⟩
  rw [hJ₁, hJ₂, hJ₃] at hk
  obtain ⟨α, hα⟩ := hc₁.exists_isDualChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK₀ (fun z hz => ⟨(hp' z (hQi z hz)).1, (hp' z (hQi z hz)).2.1⟩) hk'
  rw [hpG] at hα
  refine ⟨_, k', α, hpG ▸ hk, hpG ▸ hα, fun ζ hζ => ?_⟩
  have hζ₀ := hQ₀ _ (hQi ζ hζ)
  let O := interior {x : ℝ × M | v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2}
  have hG₁ := isComplexChart_congr (he' := he) (v' := v) hG₂
    (hG₂.contMDiffOn.continuousOn.isOpen_inter_preimage hG₂.isOpen (isOpen_interior : IsOpen O))
    inter_subset_left fun x hx => interior_subset (s := {x : ℝ × M | v x.1 x.2 = F.field x.2 ∧
      ∀ k, e k x.2 = F.frame k x.2}) hx.2
  have hζ₁ : (ζ, (0 : ℂ)) ∈ {x | x ∈ N₀ ∧ (narrowPoint ε μ (G₀ x)).1.re ∈ Ioo ε (1 - ε) ∧
      (G₀ x).2 ≠ c.symm 0} ∩ G₁ ⁻¹' O :=
    ⟨hζ₀, mem_interior_iff_mem_nhds.2 (hp' ζ (hQi ζ hζ)).2.2⟩
  -- the tangent vectors and the normal vectors
  let N := boxQuaternion he G₁ (ζ, 0)
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (ζ, 0) :=
    (hG₁.contMDiffOn.contMDiffAt (hG₁.isOpen.mem_nhds hζ₁)).mdifferentiableAt (by simp)
  have hN (x : ℂ × ℂ) : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (ζ, 0) x =
      tangentVector e (p ζ) (N x) := by
    rw [← congrFun hpG ζ]
    exact (boxDeriv_eq_mfderiv hd _).symm.trans (tangentVector_boxQuaternion _ _ _).symm
  have hpN (z : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ z =
      tangentVector e (p ζ) (N (z, 0)) := by
    have h₁ := hd.hasMFDerivAt.comp ζ (f := fun z : ℂ => (z, (0 : ℂ)))
      (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt.hasMFDerivAt
    refine Eq.trans ?_ (hN (z, 0))
    rw [← hpG]
    exact DFunLike.congr_fun h₁.mfderiv z
  have hNv (x : ℂ × ℂ) : N (I • x) = imQ (v (p ζ).1 (p ζ).2) * N x := by
    rw [← congrFun hpG ζ]
    exact hG₁.boxQuaternion_apply hζ₁ x
  have hcp : IsCurvePoint (v (p ζ).1 (p ζ).2) (direction he τ (p ζ).2) (derivMap e σ (p ζ)) N
      K₀ := by
    rw [← congrFun hpG ζ]
    refine hG₁.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
      hS.isNormalSection hζ₁ (fun x => ?_) ?_
    · have h₀ := hpN x.1
      rw [← hpG] at h₀
      have h₁ := hc₁.norm_le ζ hζ x.1 x.2 (N (x.1, 0)) h₀
      have h₂ : N x = N (x.1, 0) + N (0, x.2) := by
        rw [← map_add]
        simp
      change _ ≤ _ * ‖N x‖ ∧ ‖N x‖ ≤ _
      rw [h₂]
      exact h₁
    · filter_upwards [isOpen_interior.mem_nhds hζ] with z hz
      exact ⟨(hp' z (hQi z hz)).1, (hp' z (hQi z hz)).2.1⟩
  obtain ⟨h₁, h₂⟩ := hcp.norm_apply_one
  have hK₁ : K₀ ≤ K₀ ^ 6 := le_self_pow₀ hK₀ (by norm_num)
  -- the coordinates which do not follow the surface
  have hsd : DifferentiableAt ℂ s ζ := by
    obtain ⟨h₃, h₄, -⟩ := onePoint_props (d := g) hφ hc
    exact (contDiffAt_const.add ((h₄.contMDiffAt (h₃.mem_nhds hζ₀.1.2.1)).comp ζ
      (contMDiffAt_stripForm hhol hζ₀.1.1)).contDiffAt).differentiableAt (by simp)
  have hGN (z w : ℂ) : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) (z, w) =
      tangentVector e (p ζ) (N (z, w - deriv s ζ * z)) := by
    let f (x : ℂ × ℂ) : ℂ × ℂ := (x.1, x.2 - s x.1)
    have h₃ : HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (.snd ℝ ℂ ℂ -
        (deriv s ζ • (1 : ℂ →L[ℝ] ℂ)).comp (.fst ℝ ℂ ℂ))) (ζ, s ζ) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub
        (HasFDerivAt.comp (ζ, s ζ) (g := s) hsd.hasDerivAt.complexToReal_fderiv hasFDerivAt_fst))
    have h₄ : f (ζ, s ζ) = (ζ, 0) := by simp [f]
    have h₅ : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (f (ζ, s ζ))
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (ζ, 0)) := by
      rw [h₄]
      exact hd.hasMFDerivAt
    have h₆ : G₁ ∘ f = G := funext fun x => by simp [G₁, G₀, G, f]
    have h₇ := (h₅.comp (ζ, s ζ) h₃.hasMFDerivAt).mfderiv
    rw [h₆] at h₇
    exact (DFunLike.congr_fun h₇ (z, w)).trans (hN (z, w - deriv s ζ * z))
  refine ⟨N (1, 0), ?_, h₂.trans (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _)), h₁.trans hK₁,
    fun z => ?_, fun z => ⟨?_, fun w hw => ?_⟩, fun X => ?_⟩
  · have h₃ := inner_imQ_mul (v (p ζ).1 (p ζ).2) (N (1, 0)) (N (1, 0))
    rw [real_inner_comm, self_eq_neg] at h₃
    have h₄ := hNv (1, 0)
    rw [show I • ((1 : ℂ), (0 : ℂ)) = (I, 0) by simp] at h₄
    rw [hα.density_eq ζ hζ _ _ (hpN 1) (hpN I), h₄, h₃, norm_mul, norm_imQ hcp.dotProduct_self]
    rw [one_mul, sq (0 : ℝ), mul_zero, sub_zero, ← sq, Real.sqrt_sq (sq_nonneg _)]
  · rw [hpN, ← hNv, ← map_smul, ← map_smul, ← map_add]
    congr 3 <;> simp
  · have h₃ := hpN 1
    rw [← hpG] at h₃
    have h₄ : N (1, 0) * k' ζ (I * z) =
        imQ (v (p ζ).1 (p ζ).2) * derivMap e σ (p ζ) (N (0, I * z)) := by
      rw [← congrFun hpG ζ]
      exact hk' ζ hζ (I * z) _ h₃
    have h₅ : N (0, I * z) = imQ (v (p ζ).1 (p ζ).2) * N (0, z) := by
      rw [← hNv]
      simp
    rw [h₄, h₅, hcp.apply_imQ_mul, mul_neg, ← mul_assoc,
      imQ_mul_self_of_dotProduct_self hcp.dotProduct_self, neg_one_mul, neg_neg, ← congrFun hpG ζ]
    rfl
  · have h₃ := injective_tangentVector he ((hGN 0 z).symm.trans hw)
    rw [mul_zero, sub_zero] at h₃
    rw [← h₃, ← congrFun hpG ζ]
    rfl
  · obtain ⟨h₃, h₄, h₅, h₆⟩ := hQN _ (hQi ζ hζ)
    have h₇ : tangentVector F.frame (p ζ) = tangentVector e (p ζ) := by
      have h₉ := (hp' ζ (hQi ζ hζ)).2.2.self_of_nhds.2
      refine funext fun x => ?_
      rw [← congrFun hpG ζ]
      simp only [tangentVector, h₉]
      rfl
    have h₈ := hK μ h₃ ζ (by simpa using h₄) φ hφ c' r hc h₅ h₆ (derivMap e σ (p ζ))
      (norm_le_one hcp) (fun z x hx => ?_) X
      (N (0, pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X)) ?_
    · rw [← congrFun hpG ζ] at h₈
      exact h₈
    · have h₈ := injective_tangentVector he ((hGN z (deriv s ζ * z)).symm.trans (hx.trans
        (congrFun h₇ x)))
      rw [← h₈, sub_self]
      exact hcp.apply_tangent z
    · refine (hGN 0 _).trans ((congrFun h₇ _).symm.trans ?_)
      rw [mul_zero, sub_zero]

/-- **Upright charts of the surface** in the pages. Its linearised equation is the Cauchy-Riemann
equation there, and motions of the tuples give bounded normal fields. -/
theorem PlugField.exists_uprightChart (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ) :
    ∃ K : ℝ, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ),
      closedBall c' r ⊆ φ.target →
      let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
      ∀ Q : Set (ℝ × ℂ), IsCompact Q → (∀ y ∈ Q, y.1 ∈ Icc 0 (ε / 2) ∧
        ε - y.1 + (1 - 2 * ε + 2 * y.1) * y.2.re ∈ Ioo ε (1 - ε) ∧
        stripForm u (y.2.re, y.2.im) ∈ onePoint φ c' r g ∧ φ.symm (s y.2) ≠ c.symm 0) →
      ∃ K' : ℝ, ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
        {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, 0 < μ →
        IsCurveSetting he τ v Ω σ P B d foot R' →
        let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
        let p (ζ : ℂ) : ℝ × M := G (ζ, s ζ)
        (∀ ζ, (μ, ζ) ∈ Q → p ζ ∈ interior Ω ∧ σ (p ζ).1 (p ζ).2 = 0 ∧
          ∀ᶠ x in 𝓝 (p ζ), v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
        ∃ k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ], IsCurveChart he τ v σ P B d foot K' (interior {ζ | (μ, ζ) ∈ Q}) p
            k k' (fun _ => .mul ℝ ℂ I) (fun _ => -.id ℝ ℂ) (fun _ => 0) ∧
          ∀ ζ ∈ interior {ζ | (μ, ζ) ∈ Q}, ∃ h : ℍ[ℝ], 1 ≤ K' * ‖h‖ ∧ ‖h‖ ≤ K' ∧
            (∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ z = tangentVector e (p ζ)
              (z.re • h + z.im • (imQ (v (p ζ).1 (p ζ).2) * h))) ∧
            (∀ z : ℂ, h * k' ζ (I * z) = k ζ z ∧ ∀ w : ℍ[ℝ],
              mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), z) =
                tangentVector e (p ζ) w → k ζ z = derivMap e σ (p ζ) w) ∧
            ∀ X : Fin g → ℂ,
              ‖k ζ (pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X)‖ ≤ K * ‖X‖ := by
  obtain ⟨K, hK⟩ := F.exists_uprightDualChart hε hF ha hb hu h hhol hξ hca hz
  refine ⟨K, fun φ hφ c' r hc => ?_⟩
  intro s Q hQ hQN
  obtain ⟨K', hK'⟩ := hK φ hφ c' r hc Q hQ hQN
  refine ⟨K', fun {μ e he v τ Ω σ P B d foot R'} hμ hS => ?_⟩
  intro G p hp
  obtain ⟨k, k', α, hk, -, h⟩ := hK' hμ hS hp
  exact ⟨k, k', hk, fun ζ hζ => (h ζ hζ).imp fun _ h => h.2⟩

end SeibergWitten.HeegaardPlug
