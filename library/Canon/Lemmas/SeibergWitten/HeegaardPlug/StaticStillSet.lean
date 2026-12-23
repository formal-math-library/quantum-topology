/-
The set where nothing moves, for a generator of a Heegaard diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FilledField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedShort
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticSurface
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink

/-!
# The set where nothing moves, for a generator

The static section of a generator of a Heegaard diagram gives a set where nothing moves, with
functions that cut off the zeros of the field. It serves for all surfaces that continue the static
section: for the lines of the generator, for the surfaces of the holomorphic discs that begin there,
and for the pages.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_stillSet`: the set, from an open set in
  which the fields that follow discs do not move.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_hasSurface_const`: the set and the
  surface of a generator.
-/

open Complex Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o} {V V' : Set M}
  {n : M → Fin 3 → ℝ} {m : M → ℝ}

/-- The closed set of a global unit field can be made larger. -/
theorem ExactField.IsFilled.mono (h : G.IsFilled V n m) (hV : V ⊆ V') (hV' : IsClosed V') :
    G.IsFilled V' n m :=
  ⟨hV', h.contMDiff_unit, h.contMDiff_length, h.dotProduct_self, h.pos,
    fun x hx => h.field_eq x fun h => hx (hV h)⟩

/-- The length of a field with a global unit field. -/
private theorem ExactField.IsFilled.sqrt_field (h : G.IsFilled V n m) {x : M} (hx : x ∉ V) :
    √(G.field x ⬝ᵥ G.field x) = m x := by
  rw [h.field_eq x hx, smul_dotProduct, dotProduct_smul, h.dotProduct_self, smul_eq_mul,
    smul_eq_mul, mul_one, Real.sqrt_mul_self (h.pos x).le]

/-- Where a moving field has the length one up to the second order, so has the length function. -/
private theorem length_eq_one {G : ℝ → ExactField o} {v : ℝ → M → Fin 3 → ℝ} {l : ℝ → M → ℝ}
    (h : ∀ t, (G t).IsFilled V (v t) (l t))
    (hl : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => l q.1 q.2) {p : ℝ × M}
    (hp : p.2 ∉ V) (h1 : (G p.1).field p.2 ⬝ᵥ (G p.1).field p.2 = 1)
    (h2 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) p = 0) :
    l p.1 p.2 = 1 ∧
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × M => l q.1 q.2) p = 0 := by
  have h3 : ∀ᶠ q in 𝓝 p, √((G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) = l q.1 q.2 := by
    filter_upwards [(continuous_snd.tendsto p).eventually ((h 0).isClosed.isOpen_compl.mem_nhds hp)]
      with q hq using (h q.1).sqrt_field hq
  have h4 : l p.1 p.2 = 1 := by rw [← h3.self_of_nhds, h1, Real.sqrt_one]
  refine ⟨h4, ?_⟩
  let D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × M => l q.1 q.2) p
  have h5 := (hl.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  have h6 : (fun q : ℝ × M => l q.1 q.2) * (fun q : ℝ × M => l q.1 q.2) =ᶠ[𝓝 p]
      fun q => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2 := by
    filter_upwards [h3] with q hq
    rw [Pi.mul_apply, ← hq]
    exact Real.mul_self_sqrt (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
  have h7 : l p.1 p.2 • D + l p.1 p.2 • D = 0 :=
    (h5.mul h5).mfderiv.symm.trans (h6.mfderiv_eq.trans h2)
  rw [h4, one_smul, ← two_smul ℝ] at h7
  exact (smul_eq_zero.1 h7).resolve_left two_ne_zero

/-- A field that does not move. -/
theorem isMovingField_const (G : ExactField o) (A : Set M) : IsMovingField (fun _ => G) A G G where
  frame_eq _ := rfl
  frame_end_eq := rfl
  contMDiff_form := (contMDiff_formField G.isFrame G.isSmoothForm).comp contMDiff_snd
  form_eq _ _ _ := rfl
  hasEnd_neg := ⟨1, one_pos, fun l => ⟨0, fun t _ y => by simp [pathDerivs_zero]⟩⟩
  hasEnd := ⟨1, one_pos, fun l => ⟨0, fun t _ y => by simp [pathDerivs_zero]⟩⟩

/-- Sections near a point do not depend on the radius of the tubes. -/
private theorem isSectionAt_shrink {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e} {k : ι → ℕ}
    {Z : Set (ℝ × M)} {s : ℝ → M → ℍ[ℝ]} {p : ℝ × M} (h : IsSectionAt he u n T k Z s p) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hrT : ∀ i, r i ≤ (T i).radius) :
    IsSectionAt he u n (fun i => (T i).shrink (hr i) (hrT i)) k Z s p :=
  ⟨h.eventually_contMDiffAt, h.eventually_imQ_mul, h.eventually_eq_zero_iff, h.eventually_defect,
    h.exists_ne_zero, h.exists_eq⟩

/-- Along a curve that does not move, the length of the field is one up to the second order. -/
theorem IsMovingCurve.dotProduct_self_const {Ω S : Set (ℝ × M)}
    (h : IsMovingCurve (fun _ => G) Ω S) {p : ℝ × M} (hp : (0, p.2) ∈ S ∩ Ω) :
    G.field p.2 ⬝ᵥ G.field p.2 = 1 ∧ mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × M => G.field q.2 ⬝ᵥ G.field q.2) p = 0 := by
  refine ⟨h.dotProduct_self (0, p.2) hp, ?_⟩
  have h1 := contMDiff_pi_space.1 G.contMDiff
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => G.field y ⬝ᵥ G.field y :=
    contMDiff_finsetSum fun k _ => (h1 k).mul (h1 k)
  have h3 (q : ℝ × M) := mfderiv_comp (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) q
    (h2.mdifferentiable (by simp) q.2) (mdifferentiableAt_snd (x := q))
  have h4 := (h3 (0, p.2)).symm.trans (h.mfderiv_dotProduct_self _ hp)
  refine (h3 p).trans ?_
  rw [mfderiv_snd] at h4 ⊢
  exact h4

end General

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- A set `C` that does not meet the ends of the axes has a neighbourhood in which the surface of a
disc consists of the rest of the axes. -/
theorem AlignedField.IsGuided.exists_isOpen_subset {K κ ℓ η κ₀ r r' r₁ : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K κ ℓ η q G ξ X) {V C : Set M}
    {U : Set S} (hV : N.IsOutside κ₀ η r r' V U) (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 2))
    (hr' : r' ≤ H.radius 0) (hB : H.radius 1 + 1 ≤ B)
    (hqU : ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ), p ∉ U)
    (hPU : ∀ j, ∀ z : ℂ, |z.im| < δ → P j z ∉ U) (hr₁ : 0 ≤ r₁) (hC : C ⊆ V)
    (hCr : ∀ j, ∀ r ∈ Icc r₁ (H.radius 1), N.handle j (spacePoint (r, 0)) ∉ C) :
    ∃ W ⊆ V, IsOpen W ∧ C ⊆ W ∧ ∀ p ∈ N.surface q ξ, p.2 ∈ W → ∃ j, ∃ r ∈ Icc 0 r₁,
      N.handle j (spacePoint (r, 0)) = p.2 := by
  have hR := H.strictMono_radius one_pos
  let X : Set M := ⋃ j, (fun s : ℝ => N.handle j (spacePoint (s, 0))) '' Icc r₁ (H.radius 1)
  have hX : IsClosed X := isClosed_iUnion_of_finite fun j =>
    (isCompact_Icc.image_of_continuousOn fun s hs => (N.continuousAt_axis j (abs_lt.2
      ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩)).continuousWithinAt).isClosed
  refine ⟨V \ X, sdiff_subset, hV.isOpen.sdiff hX, fun y hy => ⟨hC hy, fun h => ?_⟩,
    fun p hp hpW => ?_⟩
  · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 h
    exact hCr j s hs hy
  · obtain ⟨j, t, ht, h1⟩ :=
      (hG.eq_of_mem_of_notMem hV hμ hδ hε hr' hB hqU hPU p.1 p.2 hpW.1).2.2.1 hp
    refine ⟨j, t, ⟨ht.1, le_of_not_ge fun h => hpW.2 (mem_iUnion.2 ⟨j, t, ⟨h, ?_⟩, h1⟩)⟩, h1⟩
    linarith [ht.2]

/-- A set `C` that does not meet the ends of the axes has a neighbourhood in which the surface of a
disc consists of the rest of the axes. It does not meet the pages. -/
theorem AlignedField.IsGuided.exists_isOpen {K κ ℓ η κ₀ r r' r₁ : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K κ ℓ η q G ξ X) {V C : Set M}
    (hV : N.IsOutside κ₀ η r r' V) (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 2))
    (hr' : r' ≤ H.radius 0) (hB : H.radius 1 + 1 ≤ B) (hr₁ : 0 ≤ r₁) (hC : C ⊆ V)
    (hCr : ∀ j, ∀ r ∈ Icc r₁ (H.radius 1), N.handle j (spacePoint (r, 0)) ∉ C) :
    ∃ W, IsOpen W ∧ C ⊆ W ∧ (∀ p ∈ N.surface q ξ, p.2 ∈ W → ∃ j, ∃ r ∈ Icc 0 r₁,
      N.handle j (spacePoint (r, 0)) = p.2) ∧
      ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ W := by
  obtain ⟨W, hWV, hW, hCW, h1⟩ := hG.exists_isOpen_subset hV hμ hδ hε hr' hB
    (fun _ _ p _ => notMem_empty p) (fun _ _ _ => notMem_empty _) hr₁ hC hCr
  refine ⟨W, hW, hCW, h1, fun x hx hxt h => ?_⟩
  have h1 := hV.im_notMem _ (subset_closure (hWV h)) _ (F.winding_page x hx)
  rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add] at h1
  exact h1 ⟨by linarith [hxt.1], by linarith [hxt.2]⟩

variable [CompactSpace M] (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
  {r₀ l₀ η₀ δ' : ℝ} (hr₀ : 1 ≤ r₀) (hη₀ : 0 < η₀) (hl₀ : 16 ≤ η₀ * l₀)
  (hk : ∀ r ≥ r₀, H.speed r = 1) (hm : ∀ r ≤ r₀ + l₀ + 3, H.rate r = 1)
  {r₁ : ℝ} (hr₁ : r₀ + l₀ + 2 ≤ r₁) (hH₁ : r₁ + 2 ≤ H.tubeLength)
  (hH₂ : H.toExactField.IsFlatRay 1 1 (r₀ + l₀ + 3) (1 / 2) H.speed H.rate spacePoint)
  (hδ' : ∀ r, deriv H.speed r ≤ δ' / 40 * H.rate r) {u : (x : M) → TangentSpace (𝓡 3) x}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
  (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
  {n₀ : Fin g ⊕ Fin g → Fin 3 → ℝ}
  (hn₀ : ∀ j, ∀ y ∈ (N.handle j).target, direction N.isFrame u y = n₀ j)
  {x₀ : Fin g ⊕ Fin g → ℍ[ℝ]}
  (hx₀ : ∀ j, ‖x₀ j‖ = 1 ∧ imQ ![zeroSign j, 0, 0] * x₀ j = -(x₀ j * imQ (n₀ j)))
  (hD : IsPlugDiagram a b c T) (hw : 0 < w) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 4)) (hμε : μ ≤ ε)
  (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖ ∧
    ∀ z : ℂ, F.winding x = exp (2 * π / T * z) → z.im ∉ Icc (1 + ε / 2) (2 - ε / 2))
  (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
  (huT : ∀ y ∈ F.short.image F.short.radius, direction N.isFrame u y = ![-1, 0, 0])
  {x : SymmetricProductSpace S g} {K κ ℓ η : ℝ} {G₁ : ExactField o}
  {ξ₁ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {X₁ : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
  (hG₁ : N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G₁) ξ₁ X₁) {k : ℕ} {s : M → ℍ[ℝ]}
  (hs : ∀ y, G₁.field y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧
    imQ ((√(G₁.field y ⬝ᵥ G₁.field y))⁻¹ • G₁.field y) * s y =
      s y * imQ (direction N.isFrame u y) ∧
    (s y = 0 ↔ (0, y) ∈ N.surface (fun _ => x) ξ₁ ∨ (k ≠ 0 ∧ ∃ t, y = F.short (t, 0))))
  (hsS : ∀ y, (∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint (r, 0)) ≠ y) →
    IsSectionAt N.isFrame u (fun y => (√(G₁.field y ⬝ᵥ G₁.field y))⁻¹ • G₁.field y)
      (fun _ : Unit => F.short.congr hFN) (fun _ => k)
      (univ ×ˢ {y | (0, y) ∈ N.surface (fun _ => x) ξ₁}) (fun _ => s) (0, y))
  (hsD : ∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) (r₀ + l₀ + 7 / 4) → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)), G₁.field y ≠ 0 → s y =
      alphaPart ((√(G₁.field y ⬝ᵥ G₁.field y))⁻¹ • G₁.field y) (n₀ j) ((2 * μ) • x₀ j))
  {i₀ : ℤ} (hsT : ∀ p : ℝ × ℂ, ‖p.2‖ < F.short.radius / 2 →
    s (F.short p) = orbitSpinor (exp (2 * π * I * i₀ * p.1) * p.2 ^ k))

include hμ hd hB hr₀ hη₀ hl₀ hk hm hr₁ hH₁ hH₂ hδ' hn hn1 hn₀ hx₀ hδ hε huT hG₁ hs hsS hsD

/-- **The set where nothing moves, for a generator**, from an open set in which the fields that
follow discs do not move. It serves for all surfaces that continue the static section `s`. -/
theorem AlignedField.IsGuided.exists_stillSet {κ₀ : ℝ} (hκ₀ : 0 < κ₀) {V V₀ : Set M} {U : Set S}
    (hV : N.IsOutside κ₀ η (r₁ + 1 / 2) (r₁ + 1) V U)
    (hxU : ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ (fun _ => x) ζ), p ∉ U)
    (hPU : ∀ j, ∀ z : ℂ, |z.im| < δ → P j z ∉ U) (hV₀ : V₀ ⊆ V) {n : M → Fin 3 → ℝ} {m : M → ℝ}
    (hN : N.IsFilled V₀ n m)
    (hV₀1 : ∀ j, ∀ t ∈ Icc 0 r₀, N.handle j (spacePoint (t, 0)) ∈ interior V₀)
    (hV₀2 : ∀ j, ∀ t ∈ Icc (r₀ + l₀ / 2 + 1) (H.radius 1), N.handle j (spacePoint (t, 0)) ∉ V₀)
    (hnV : ∀ j, ∀ t : ℝ, t ∈ Icc (-1 / 4) (r₁ + 1) →
      n (N.handle j (spacePoint (t, 0))) = zeroSign j • ![1, 0, 0]) :
    ∃ (v₁ : M → Fin 3 → ℝ) (l₁ : M → ℝ) (V₁ V₂ V' : Set M) (s' : M → ℍ[ℝ])
      (St : StillSet N.isFrame u (Fin g ⊕ Fin g)) (χ : Fin g ⊕ Fin g → M → ℝ),
      G₁.IsFilled V₀ v₁ l₁ ∧ (∀ y ∈ V, v₁ y = n y ∧ l₁ y = m y) ∧ IsClosed V₁ ∧ V₀ ⊆ V₁ ∧
      V₁ ⊆ V₂ ∧ V₂ ⊆ V' ∧ closure V' ⊆ V ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s' ∧
      (∀ y, imQ (v₁ y) * s' y = s' y * imQ (direction N.isFrame u y)) ∧
      (∀ y ∉ V₁, s' y = s y ∧ IsSectionAt N.isFrame u v₁ (fun _ : Unit => F.short.congr hFN)
        (fun _ => k) (univ ×ˢ {y | (0, y) ∈ N.surface (fun _ => x) ξ₁}) (fun _ => s') (0, y)) ∧
      (∀ y ∈ V₁, s' y = 0 → ∀ w : ℍ[ℝ], imQ (v₁ y) * w = w * imQ (direction N.isFrame u y) →
        normalVector N.frame (fun _ => s') 0 y w = 0 → w = 0) ∧
      St.field = N.field ∧ (∀ y, St.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖s y‖) • s y) ∧
      (∀ j, (St.chart j).toFun '' closure (St.chart j).region ⊆ (N.handle j).target) ∧
      (∀ j, IsRayChart (St.chart j) (N.handle j) H.speed (zeroSign j) μ (r₀ + l₀ + 3 / 2)
        (1 / 8)) ∧
      (∀ j, (St.chart j).spinor = x₀ j) ∧
      St.HasBoxes (fun j => rayBox (zeroSign j) μ (-1 / 8) (r₀ + l₀ / 2 + 9 / 8) (1 / 10)) ∧
      (∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
        V' ∈ 𝓝 (N.handle j (spacePoint p))) ∧
      (∀ j, ∀ r ∈ Icc (r₀ + l₀ / 2 + 9 / 8) (H.radius 1), N.handle j (spacePoint (r, 0)) ∉ V₂) ∧
      (∀ j, ∀ r ∈ Icc (r₀ + l₀ / 2 + 5 / 4) (H.radius 1),
        N.handle j (spacePoint (r, 0)) ∉ St.carrier) ∧
      St.carrier ∪ St.domain ⊆ V ∧ St.IsSlow δ' ∧ St.AreCutoffs η₀ χ ∧
      (∀ j, ∀ r ∈ Icc 0 (r₀ + 3 * l₀ / 4 + 5 / 4),
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) ∧
      ∀ {G : ℝ → ExactField o} {v : ℝ → M → Fin 3 → ℝ} {l : ℝ → M → ℝ} {ρ : ℝ} {hρ : 0 < ρ}
        {hρF : ρ ≤ F.short.radius} {i i' : ℕ} {Q : Set (ℝ × M)} {q : Fin i → ℂ → ℂ}
        {q' : Fin i' → ℂ → ℂ} {σ : ℝ → M → ℍ[ℝ]},
        IsSurfaceSection N.isFrame u v (fun _ : Unit => (F.short.congr hFN).shrink hρ hρF)
          (fun _ => k) (fun _ => i) (fun _ => i') (fun _ => F.short.rotation 0) V₁ Q (fun _ => q)
          (fun _ => q') σ →
        (∀ t, ∀ y ∈ V', σ t y = s' y) → (∀ t, (G t).IsFilled V₀ (v t) (l t)) →
        (∀ t, ∀ y ∈ V, v t y = n y ∧ l t y = m y) → IsSteady N.frame l →
        (∃ c > 0, ∀ t y, c ≤ l t y) →
        (∀ p ∈ Q ∩ N.offAxes, (G p.1).field p.2 ⬝ᵥ (G p.1).field p.2 = 1 ∧
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
            (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) p = 0) →
        Disjoint V (F.short.image ρ) → (∀ t, ∀ y ∈ F.short.image ρ, (G t).field y = ![1, 0, 0]) →
        St.HasSurface v l (fun _ : Unit => (F.short.congr hFN).shrink hρ hρF) (fun _ => k)
          (fun _ => i) (fun _ => i') (fun _ => F.short.rotation 0) V₂ Q (fun _ => q)
          (fun _ => q') σ := by
  have hR := H.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)
  have hR' : H.tubeLength ≤ H.core := H.tubeLength_le_core
  have hR0 : r₁ + 1 ≤ H.radius 0 := by linarith [H.le_radius 0 le_rfl]
  have hR1 : r₁ + 1 ≤ H.radius 1 := by linarith [H.le_radius 1 zero_le_one]
  have hl₀' : 0 < l₀ := (mul_pos_iff_of_pos_left hη₀).1 (by linarith)
  have hVT {y : M} (hy : y ∈ V) (t : ℝ) : y ≠ F.short (t, 0) := fun h =>
    (hκ₀.trans (hV.lt_norm_winding y (subset_closure hy))).ne'
      (norm_eq_zero.2 ((F.winding_eq_zero_iff y).2 ⟨t, h⟩))
  -- the static section in `V`
  have hG₁V (y : M) (hy : y ∈ V) := (hG₁.eq_of_mem_of_notMem hV hμ hδ ⟨hε.1, by linarith [hε.2]⟩
    hR0 (by linarith) hxU hPU 0 y hy).2
  have h1 (y : M) (hy : y ∈ V) (hy0 : G₁.field y ≠ 0) (hsy : s y = 0) :
      ∃ j, ∃ t ∈ Ioc 0 (H.radius 1), N.handle j (spacePoint (t, 0)) = y := by
    obtain h1 | ⟨-, t, ht⟩ := (hs y hy0).2.2.1 hsy
    · obtain ⟨j, t, ht, rfl⟩ := (hG₁V y hy).2.1 h1
      refine ⟨j, t, ⟨lt_of_le_of_ne ht.1 fun h2 => hy0 ?_, by linarith [ht.2]⟩, rfl⟩
      have h3 : spacePoint (((0 : ℝ) : ℂ), 0) = 0 := by
        ext k
        fin_cases k <;> simp [spacePoint]
      rw [(hG₁V _ hy).1, ← h2, h3, (N.isScaled j).field_apply 0 (mem_ball_self (by linarith)),
        H.field_zero, smul_zero]
    · exact absurd ht (hVT hy t)
  have h2 (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p.1.re ∈ Icc (-1 / 2) r₁)
      (hp' : p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16) : N.handle j (spacePoint p) ∈ V :=
    hV.box_mem j p ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩,
      abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.2]) (by norm_num),
      abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.1.im]) (by norm_num)⟩
  -- the unit field
  obtain ⟨v', l', -, -, -, hv', hv'n, -, -⟩ :=
    hG₁.exists_isFilled hV (isMovingField_const G₁ ∅) hN hV₀
  have h3 (j : Fin g ⊕ Fin g) (t : ℝ) (ht : t ∈ Icc (-1 / 4) (r₀ + l₀ + 2)) :
      v' 0 (N.handle j (spacePoint (t, 0))) = zeroSign j • ![1, 0, 0] :=
    (hv'n 0 _ (hV.box_mem j _ ⟨⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_lt (by linarith)⟩,
      by simp, by simp⟩)).1.trans (hnV j t ⟨ht.1, by linarith [ht.2]⟩)
  obtain ⟨V₁, V₂, V', s', St, χ, hV₁, hV'o, hV₀₁, hV₁₂, hV₂, hV', hs', hs'v, hs's, hs'0, hSt, hStv,
    hStj, hStc, hStx, hStD, hStR, hStV₂, hStr, hStV, hSt1, hSt2, hχ, h4⟩ :=
      N.exists_stillSet hμ hd hB hr₀ hη₀ hl₀ hk hm (by linarith) hH₂ hδ' hn hn1 hn₀ hx₀ hV.isOpen
      hV₀ (hv' 0) (fun y hy => (hG₁V y hy).1) (fun j t ht => interior_subset (hV₀1 j t ht)) hV₀2 h3
      (T₀ := fun _ : Unit => F.short.congr hFN) (fun _ t _ h => hVT h t rfl)
      (fun y hy => ⟨(hs y hy).1, (hs y hy).2.1⟩) h1 hsS
      (fun j p hp hp' => ⟨h2 j p ⟨hp.1, by linarith [hp.2]⟩ hp', hsD j p hp hp'⟩) (r₁ := r₁)
      (by linarith) h2
  have hV'V : V' ⊆ V := subset_closure.trans hV'
  refine ⟨v' 0, l' 0, V₁, V₂, V', s', St, χ, hv' 0, hv'n 0, hV₁, hV₀₁, hV₁₂, hV₂, hV', hs', hs'v,
    hs's, hs'0, hSt, hStv, hStj, hStc, hStx, hStD,
    fun j p hp hp' => hV'o.mem_nhds (hStR j p hp hp'), hStV₂, hStr, hStV.trans hV'V, hSt1, hSt2, hχ,
    ?_⟩
  intro G v l ρ hρ hρF i i' Q q q' σ hσ hσs hGv hvn hl hl0 hQ hVρ hGρ
  -- the tube
  have h5 (t : ℝ) (y : M) (hy : y ∈ F.short.image ρ) : v t y = ![1, 0, 0] ∧ l t y = 1 := by
    have h5 : y ∉ V₀ := fun h => disjoint_left.1 hVρ (hV₀ h) hy
    have h6 := (hGv t).sqrt_field h5
    have h7 := ((hGv t).unit_eq h5).2
    have h8 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp
    rw [hGρ t y hy, h8, Real.sqrt_one] at h6 h7
    exact ⟨by rw [← h7, inv_one, one_smul], h6.symm⟩
  have h6 {p : ℝ × M} (hp : p ∈ Q) (hp1 : p.2 ∉ V₁) : p ∈ Q ∩ N.offAxes := ⟨hp, fun j r hr hr1 h =>
    hp1 (hV₀₁ (h ▸ interior_subset (hV₀1 j r ⟨hr, le_of_not_ge fun h5 => hr1.ne (hk r h5)⟩)))⟩
  exact h4 hσ (fun t y hy => ⟨(hvn t y (hV'V hy)).1.trans (hv'n 0 y (hV'V hy)).1.symm,
    (hvn t y (hV'V hy)).2.trans (hv'n 0 y (hV'V hy)).2.symm, hσs t y hy⟩) hl hl0
    (fun p hp hp1 => length_eq_one hGv hl.contMDiff (fun h => hp1 (hV₀₁ h)) (hQ p (h6 hp hp1)).1
      (hQ p (h6 hp hp1)).2) (fun i t => ⟨⟨fun p hp => huT _ ⟨p, lt_of_lt_of_le hp hρF, rfl⟩,
      fun p hp => (h5 t _ ⟨p, hp, rfl⟩).1, fun _ _ => rfl⟩, fun p hp => (h5 t _ ⟨p, hp, rfl⟩).2⟩)
    (fun i j hij => absurd rfl hij) fun i => hVρ.mono_left hV'V

variable [RiemannSurface S] [CompactSpace S] [Nonempty S]

include hD hw hμε hH hsT

/-- **The set where nothing moves, and the surface of a generator.** Off a closed set the section is
the static section `s`. -/
theorem AlignedField.IsGuided.exists_hasSurface_const
    (hS₁ : IsMovingCurve (fun _ => G₁) N.offAxes (N.surface (fun _ => x) ξ₁)) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (hρF : ρ ≤ F.short.radius) (V : Set M) (v : M → Fin 3 → ℝ) (l : M → ℝ)
      (s' : M → ℍ[ℝ]) (St : StillSet N.isFrame u (Fin g ⊕ Fin g)) (χ : Fin g ⊕ Fin g → M → ℝ),
      G₁.IsFilled V v l ∧ (∀ y ∉ V, s' y = s y) ∧
      (∀ y ∈ St.carrier ∪ St.domain, G₁.field y = St.field y) ∧
      (∀ y, St.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖s y‖) • s y) ∧
      (∀ j, (St.chart j).toFun '' closure (St.chart j).region ⊆ (N.handle j).target) ∧
      (∀ j, IsRayChart (St.chart j) (N.handle j) H.speed (zeroSign j) μ (r₀ + l₀ + 3 / 2)
        (1 / 8)) ∧
      (∀ j, (St.chart j).spinor = x₀ j) ∧
      St.HasBoxes (fun j => rayBox (zeroSign j) μ (-1 / 8) (r₀ + l₀ / 2 + 9 / 8) (1 / 10)) ∧
      (∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)),
          G₁.field y = N.field y ∧ (y ∉ V → s' y = s y)) ∧
      (∀ j, ∀ r ∈ Icc (r₀ + l₀ / 2 + 9 / 8) (H.radius 1), N.handle j (spacePoint (r, 0)) ∉ V) ∧
      (∃ W, IsOpen W ∧ St.carrier ⊆ W ∧ (∀ p ∈ N.surface (fun _ => x) ξ₁, p.2 ∈ W →
        ∃ j, ∃ r ∈ Icc 0 (r₀ + l₀ / 2 + 3 / 2), N.handle j (spacePoint (r, 0)) = p.2) ∧
        ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ W) ∧
      St.IsSlow δ' ∧ St.AreCutoffs η₀ χ ∧
      (∀ j, ∀ r ∈ Icc 0 (r₀ + 3 * l₀ / 4 + 5 / 4),
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) ∧
      St.HasSurface (fun _ => v) (fun _ => l)
        (fun _ : Unit => (F.short.congr hFN).shrink hρ hρF) (fun _ => k) (fun _ => k) (fun _ => k)
        (fun _ => F.short.rotation 0) V (univ ×ˢ {y | (0, y) ∈ N.surface (fun _ => x) ξ₁})
        (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ => s' := by
  have hl₀' : 0 < l₀ := (mul_pos_iff_of_pos_left hη₀).1 (by linarith)
  have hR := H.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)
  have hR1 : H.tubeLength ≤ H.core := H.tubeLength_le_core
  have hR2 : H.core ≤ H.radius 0 := H.le_radius 0 le_rfl
  have hR3 : H.radius 0 < H.radius 1 := H.strictMono_radius one_pos
  have hF : 0 < F.short.radius := F.short.radius_pos
  have hε' : ε ∈ Ioo 0 (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  obtain ⟨κ₀, hκ₀, V, V₀, n, m, hV, hV₀, hN, hV₀1, hV₀2, hnV⟩ := N.exists_isFilled hD hw hd hδ hμ hB
    hε' hμε hH hG₁.mem_lineDomain (r₀ := r₀) (r₁ := r₀ + l₀ / 2 + 1) (r := r₁ + 1 / 2)
    (r' := r₁ + 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨ρ₀, hρ₀, hVρ, hGρ⟩ := hG₁.exists_field_short hμ (by linarith)
    (fun j x hx => (hH j x hx).1) hFN hκ₀ (V := V)
    fun x hx => hV.lt_norm_winding x (subset_closure hx)
  obtain ⟨v, l, V₁, V₂, V', s', St, χ, hv, hvn, hV₁, hV₀₁, hV₁₂, hV₂, hV', hs', hs'v, hs's, hs'0,
    hSt, hStv, hStj, hStc, hStx, hStD, hStR, hStV₂, hStr, hStV, hSt1, hSt2, hχ, h1⟩ :=
      hG₁.exists_stillSet hμ hd hB hr₀ hη₀ hl₀ hk hm hr₁ hH₁ hH₂ hδ' hn hn1 hn₀ hx₀ hδ hε hFN huT hs
      hsS hsD hκ₀ hV
      (fun _ _ p _ => notMem_empty p) (fun _ _ _ => notMem_empty _) hV₀ hN hV₀1 hV₀2 hnV
  let ρ := min ρ₀ (F.short.radius / 2)
  have hρ : 0 < ρ := lt_min hρ₀.1 (half_pos hF)
  have hρF : ρ ≤ F.short.radius := (min_le_right _ _).trans (half_le_self hF.le)
  have hρ₀ρ : F.short.image ρ ⊆ F.short.image ρ₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, show ‖p.2‖ < ρ₀ from lt_of_lt_of_le hp (min_le_left _ _), rfl⟩
  have h2 (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) :
      s' (F.short p) = orbitSpinor (exp (2 * π * I * i₀ * p.1 / F.short.period) * p.2 ^ k) := by
    rw [(hs's _ fun h => disjoint_right.1 hVρ (hρ₀ρ ⟨p, hp, rfl⟩) (hV' (subset_closure (hV₂
      (hV₁₂ h))))).1, hsT p (lt_of_lt_of_le hp (min_le_right _ _)), F.short_period, ofReal_one,
      div_one]
  obtain ⟨j, hj⟩ := F.short_rotation
  have h3 := isSurfaceSection_const (T := fun _ : Unit => (F.short.congr hFN).shrink hρ hρF)
    (k := fun _ => k) (ν := fun _ => F.short.rotation 0) (V := V₁)
    (Z := {y | (0, y) ∈ N.surface (fun _ => x) ξ₁}) hn hv.contMDiff_unit hv.dotProduct_self
    hs' hs'v (fun y hy => isSectionAt_shrink (hs's y hy).2 _ _) hs'0
    (fun y hy i t _ =>
      hG₁.ne_short_of_mem_surface hD.lt hD.irrational hμ hd (by linarith) hε.1 hy t)
    (fun i => ⟨i₀, h2⟩) fun i hi t => ⟨(hj t).trans (hj 0).symm, F.short_shear t⟩
  obtain ⟨c₀, hc₀, hl0⟩ := isCompact_univ.exists_forall_le'
    hv.contMDiff_length.continuous.continuousOn fun x _ => hv.pos x
  have h4 := h1 h3 (G := fun _ => G₁) (l := fun _ => l) (fun _ _ _ => rfl) (fun _ => hv)
    (fun _ => hvn) (.const N.isFrame hv.contMDiff_length) ⟨c₀, hc₀, fun _ y => hl0 y trivial⟩
    (fun p hp => hS₁.dotProduct_self_const ⟨hp.1.2, hp.2⟩) (hVρ.mono_right hρ₀ρ)
    fun t y hy => hGρ t y (hρ₀ρ hy)
  refine ⟨ρ, hρ, hρF, V₂, v, l, s', St, χ, hv.mono (hV₀₁.trans hV₁₂) h4.isClosed,
    fun y hy => (hs's y fun h => hy (hV₁₂ h)).1, fun y hy => by
      rw [hSt, (hG₁.eq_of_mem hV hμ hδ hε' (by linarith) (by linarith) 0 y (hStV hy)).2.1],
    hStv, hStj, hStc, hStx, hStD, fun j p hp hp' => ?_, hStV₂,
    hG₁.exists_isOpen hV hμ hδ hε' (by linarith) (by linarith)
      (by linarith) (subset_union_left.trans hStV) fun j r hr =>
        hStr j r ⟨by linarith [hr.1], hr.2⟩,
    hSt1, hSt2, hχ, h4⟩
  filter_upwards [hStR j p hp hp'] with y hy
  exact ⟨(hG₁.eq_of_mem hV hμ hδ hε' (by linarith) (by linarith) 0 y
    (hV' (subset_closure hy))).2.1, fun h => (hs's y fun h' => h (hV₁₂ h')).1⟩

end SeibergWitten.HeegaardPlug
