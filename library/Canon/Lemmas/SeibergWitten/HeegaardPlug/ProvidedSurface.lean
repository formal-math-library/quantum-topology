/-
The set where nothing moves, for the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SectionOfDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStillSet

/-!
# The set where nothing moves, for a disc

The field that follows a holomorphic disc does not move near the zeros of the handles. So the static
section of the generator where the disc begins gives a set where nothing moves, and the surface of
the disc with its section ends there.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_hasSurface`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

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

variable [RiemannSurface S] [CompactSpace S] [Nonempty S]

include hμ hd hB hr₀ hη₀ hl₀ hk hm hr₁ hH₁ hH₂ hδ' hn hn1 hn₀ hx₀ hD hw hδ hε hμε hH huT hG₁ hs hsS
  hsD hsT

/-- **The set where nothing moves, for a disc**, and the surface of the disc. -/
theorem AlignedField.IsGuided.exists_hasSurface {y : SymmetricProductSpace S g}
    {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
    (hfJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) f)
    (hfe : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) f x y)
    (hfc : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm f (ζ.re, ζ.im)) ζ)
    (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A) {K' κ' ℓ' : ℝ}
    (hκ' : 0 < κ') (hℓ' : 0 < ℓ') {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (hG : N.IsGuided K' κ' ℓ' η (fun ζ => stripForm f (ζ.re, ζ.im)) G ξ X) {A' : Set M}
    {G₂ : ExactField o} (hGG : IsMovingField G A' G₁ G₂)
    (hS : IsMovingCurve G N.offAxes (N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ))
    (hξ : ∀ j, ∀ t ∈ Ico 0 (N.delay j), Tendsto (fun s => ξ j (s, t)) atBot (𝓝 (ξ₁ j (0, t)))) :
    let q (ζ : ℂ) := stripForm f (ζ.re, ζ.im)
    let m := {ζ : ℂ | ζ.re ∈ Icc ε (1 - ε) ∧ c.symm 0 ∈ points (narrowDisc ε μ q ζ)}.ncard
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (hρF : ρ ≤ F.short.radius) (V : Set M) (v : ℝ → M → Fin 3 → ℝ)
      (l : ℝ → M → ℝ) (a' : Fin (k + m) → ℂ → ℂ) (σ : ℝ → M → ℍ[ℝ])
      (St : StillSet N.isFrame u (Fin g ⊕ Fin g)) (χ : Fin g ⊕ Fin g → M → ℝ),
      (∀ t, (G t).IsFilled V (v t) (l t)) ∧ St.field = N.field ∧
      (∀ t, ∀ y ∈ St.carrier ∪ St.domain, (G t).field y = St.field y) ∧
      (∀ y, St.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖s y‖) • s y) ∧
      (∀ j, (St.chart j).toFun '' closure (St.chart j).region ⊆ (N.handle j).target) ∧
      (∀ j, IsRayChart (St.chart j) (N.handle j) H.speed (zeroSign j) μ (r₀ + l₀ + 3 / 2)
        (1 / 8)) ∧
      (∀ j, (St.chart j).spinor = x₀ j) ∧
      St.HasBoxes (fun j => rayBox (zeroSign j) μ (-1 / 8) (r₀ + l₀ / 2 + 9 / 8) (1 / 10)) ∧
      (∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)), G₁.field y = N.field y ∧
          (∀ t, (G t).field y = N.field y) ∧ (y ∉ V → ∀ t, σ t y = s y)) ∧
      (∀ j, ∀ r ∈ Icc (r₀ + l₀ / 2 + 9 / 8) (H.radius 1), N.handle j (spacePoint (r, 0)) ∉ V) ∧
      (∃ W, IsOpen W ∧ St.carrier ⊆ W ∧ (∀ p ∈ N.surface q ξ, p.2 ∈ W →
        ∃ j, ∃ r ∈ Icc 0 (r₀ + l₀ / 2 + 3 / 2), N.handle j (spacePoint (r, 0)) = p.2) ∧
        ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ W) ∧
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ St.domain) ∧
      St.IsSlow δ' ∧ St.AreCutoffs η₀ χ ∧
      (∀ j, ∀ r ∈ Icc 0 (r₀ + 3 * l₀ / 4 + 5 / 4),
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) ∧
      (∃ R, HasRate (2 * π / T) R a' m) ∧
      St.HasSurface v l (fun _ : Unit => (F.short.congr hFN).shrink hρ hρF)
        (fun _ => k) (fun _ => k) (fun _ => k + m) (fun _ => F.short.rotation 0) V (N.surface q ξ)
        (fun _ _ _ => 0) (fun _ => a') σ := by
  intro q m₁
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
  obtain ⟨ρ₀, hρ₀, hVρ, hGρ⟩ := hG.exists_field_short hμ (by linarith)
    (fun j x hx => (hH j x hx).1) hFN hκ₀ (V := V)
    fun x hx => hV.lt_norm_winding x (subset_closure hx)
  obtain ⟨v₁, l₁, V₁, V₂, V', s', St, χ, hv₁, hv₁n, hV₁, hV₀₁, hV₁₂, hV₂, hV', hs', hs'v, hs's,
    hs'0, hSt, hStv, hStj, hStc, hStx, hStD, hStR, hStV₂, hStr, hStV, hSt1, hSt2, hχ, h1⟩ :=
      hG₁.exists_stillSet hμ hd hB hr₀ hη₀ hl₀ hk hm hr₁ hH₁ hH₂ hδ' hn hn1 hn₀ hx₀ hδ hε hFN huT hs
      hsS hsD hκ₀ hV
      (fun _ _ p _ => notMem_empty p) (fun _ _ _ => notMem_empty _) hV₀ hN hV₀1 hV₀2 hnV
  obtain ⟨v, l, hv, hl, hl0, hGv, hvn, hv₀, -⟩ := hG.exists_isFilled hV hGG hN hV₀
  let ρ := min ρ₀ (F.short.radius / 2)
  have hρ : 0 < ρ := lt_min hρ₀.1 (half_pos hF)
  have hρF : ρ ≤ F.short.radius := (min_le_right _ _).trans (half_le_self hF.le)
  have hρ₀ρ : F.short.image ρ ⊆ F.short.image ρ₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, show ‖p.2‖ < ρ₀ from lt_of_lt_of_le hp (min_le_left _ _), rfl⟩
  have h2 (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) :
      s' (F.short p) = orbitSpinor (exp (2 * π * I * i₀ * p.1) * p.2 ^ k) := by
    rw [(hs's _ fun h => disjoint_right.1 hVρ (hρ₀ρ ⟨p, hp, rfl⟩) (hV' (subset_closure (hV₂
      (hV₁₂ h))))).1, hsT p (lt_of_lt_of_le hp (min_le_right _ _))]
  -- the set `V` does not meet the part of the surface that moves
  have h3 (q : S × ℝ) (hq : q ∈ F.page.source) (hq2 : q.2 ∈ Icc (1 + ε) (2 - ε)) :
      F.page q ∉ V := by
    intro h
    have h2 := hV.im_notMem _ (subset_closure h) _ (F.winding_page q hq)
    rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add] at h2
    exact h2 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩
  have h4 (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ N.strip η j) (hpt : p.2 ≤ N.delay j - μ) :
      N.line j p ∉ V := by
    obtain h4 | h4 := le_or_gt (μ / 32) p.2
    · exact fun h => hV.line_notMem j p ⟨h4, hpt⟩ hp.2.le (subset_closure h)
    · have h5 := hG₁.mem_lineDomain j p hp.1 hp.2.le
      have h6 : |p.1.im| < δ := h5.2.trans_le (mul_le_of_le_one_right hδ.le
        (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) hμ.le)))
      have h7 : p.2 ∈ Ioo (-δ) (μ / 16) := ⟨by linarith [hp.1.1], by linarith⟩
      intro h
      have h8 := hV.im_notMem _ (subset_closure h) _
        ((N.line_eq_page j _ _ h6 h7).symm ▸ F.winding_page _ (N.page_mem j _ _ h6 h7))
      rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add] at h8
      refine h8 ?_
      have h9 := hp.1.1
      obtain h10 | h10 := zeroSign_eq j <;> rw [h10] <;> constructor <;> linarith [hε.2]
  have h6 (t : ℝ) (y : M) (hy : y ∈ F.short.image ρ) : v t y = ![1, 0, 0] := by
    have h6 := (hGv t).field_eq y fun h => disjoint_right.1 hVρ (hρ₀ρ hy)
      (hV' (subset_closure (hV₂ (hV₁₂ (hV₀₁ h)))))
    rw [hGρ t y (hρ₀ρ hy)] at h6
    have h7 := congrArg (fun v => v ⬝ᵥ v) h6
    simp only [smul_dotProduct, dotProduct_smul, (hGv t).dotProduct_self y,
      Matrix.cons_dotProduct_cons, Matrix.dotProduct_of_isEmpty, smul_eq_mul] at h7
    have h8 : l t y = 1 := by nlinarith [(hGv t).pos y]
    rw [h6, h8, one_smul]
  obtain ⟨a', σ, hσ, hσR, hσs⟩ := hG.exists_isSurfaceSection hD hκ' hℓ' hμ hd hε' (by linarith) hFA
    h3 h4 hf hfe hfJ hfc hS hFN hn hn1 huT hv (fun t => (hGv t).dotProduct_self) hV₁
    isClosed_closure hV.isOpen (hV₁₂.trans (hV₂.trans subset_closure)) hV'
    (fun t y hy j r hr hr1 h => hy (hV₀₁ (interior_subset (Eq.mp (congrArg (· ∈ interior V₀) h)
      (hV₀1 j r ⟨hr, le_of_not_ge fun h => hr1.ne (hk r h)⟩))))) hρ hρF (hVρ.mono_right hρ₀ρ)
    h6 (fun t y hy => (hvn t y hy).1.trans (hvn 0 y hy).1.symm)
    (fun t y hy => ⟨l t y, (hGv t).pos y, (hGv t).field_eq y fun h => hy (hV₀₁ h)⟩) hξ
    (hv₀ _ _ hv₁ fun y hy => (hv₁n y hy).1) hs' hs'v (k := k) (fun y hy => (hs's y hy).2) h2 hs'0
  have h5 := h1 hσ (fun t y hy => hσs t y (subset_closure hy)) hGv hvn hl hl0 (fun p hp =>
    ⟨hS.dotProduct_self p hp, hS.mfderiv_dotProduct_self p hp⟩) (hVρ.mono_right hρ₀ρ)
    fun t y hy => hGρ t y (hρ₀ρ hy)
  refine ⟨ρ, hρ, hρF, V₂, v, l, a', σ, St, χ, fun t => (hGv t).mono (hV₀₁.trans hV₁₂) h5.isClosed,
    hSt, fun t y hy => ?_, hStv, hStj, hStc, hStx, hStD, fun j p hp hp' => ?_, hStV₂,
    hG.exists_isOpen hV hμ hδ hε' (by linarith)
      (by linarith) (by linarith) (subset_union_left.trans hStV) fun j r hr =>
        hStr j r ⟨by linarith [hr.1], hr.2⟩, fun x hx hx2 h =>
          h3 x hx (Ioo_subset_Icc_self hx2) (hStV (.inr h)), hSt1, hSt2, hχ, hσR, h5⟩
  · rw [hSt, (hG.eq_of_mem hV hμ hδ hε' (by linarith) (by linarith) t y (hStV hy)).2.1]
  · filter_upwards [hStR j p hp hp'] with y hy
    have hyV := hV' (subset_closure hy)
    exact ⟨(hG₁.eq_of_mem hV hμ hδ hε' (by linarith) (by linarith) 0 y hyV).2.1,
      fun t => (hG.eq_of_mem hV hμ hδ hε' (by linarith) (by linarith) t y hyV).2.1,
      fun h t => (hσs t y (subset_closure hy)).trans (hs's y fun h' => h (hV₁₂ h')).1⟩

end SeibergWitten.HeegaardPlug
