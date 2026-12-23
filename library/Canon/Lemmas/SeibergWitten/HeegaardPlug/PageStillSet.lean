/-
The set where nothing moves, for the lines of a generator and a page outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BetweenLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStillSet

/-!
# The set where nothing moves, for lines and a page

The map `U` counts solutions whose spinors vanish along the lines of a generator and along one page
outside the plug. The zeros of the field are joined between these lines, so the set where nothing
moves does not meet the pages outside the plug. One such set serves for all of them.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.disjoint_plane`: the surface of a disc does not
  meet the pages outside the plug.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_hasSurface_plane`: the set.
-/

open Complex Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- Points with another time do not lie on a closed page. -/
theorem PlugField.notMem_slice (F : PlugField o ι a b c thin T L) (hT : 0 < T) {y : M}
    {h t t' : ℝ} (hy : F.winding y = exp (2 * π / T * (h + t * I))) (ht : t < t')
    (ht' : t' < t + T) : y ∉ F.slice t' := fun h1 => by
  obtain ⟨h', t'', ht'', h2⟩ := F.exists_winding_eq hT (s := t') (t := t')
    (mem_biUnion (left_mem_Icc.2 le_rfl) h1) (hy ▸ exp_ne_zero _)
  obtain rfl := le_antisymm ht''.2 ht''.1
  exact ht.ne (eq_of_exp_eq hT (abs_lt.2 ⟨by linarith, by linarith⟩) (hy.symm.trans h2))

/-- Points at the times of the edges do not lie on the closed pages outside the plug. -/
theorem PlugField.notMem_of_mem_slice (F : PlugField o ι a b c thin T L) (hT : 0 < T) {A : Set M}
    (hA : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      F.winding y = exp (2 * π / T * (t * I))) {t : ℝ} (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) {y : M}
    (hy : y ∈ F.slice t) : y ∉ A := fun h => by
  obtain ⟨t', ht', h2⟩ := hA y h
  refine F.notMem_slice hT (h := 0) (t := t') (by simpa using h2) ?_ ?_ hy <;>
    obtain h3 | h3 := ht' <;> linarith [(abs_lt.1 h3).1, (abs_lt.1 h3).2, ht.1, ht.2]

variable {F : PlugField o ι a b c thin T L} {A : Set M} {w d : ℝ} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}

/-- The surface of a disc is closed if it is a moving curve off the axes of the handles. -/
theorem AlignedField.isClosed_surface (h : IsMovingCurve G N.offAxes (N.surface q ξ)) :
    IsClosed (N.surface q ξ) := by
  have h1 : N.offAxesᶜ ⊆ N.surface q ξ := fun p hp => by
    simp only [AlignedField.offAxes, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨j, r, hr, hr1, h2⟩ := hp
    exact .inr ⟨j, r, ⟨hr, le_of_not_gt fun h3 => hr1.ne (H.isRayProfile.eq_of_le r (by
      linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl])).1⟩, h2⟩
  exact union_eq_left.2 h1 ▸ h.isClosed

section

variable {K κ ℓ η : ℝ} {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ X)
  (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius 0 < B)
  (hA : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
    F.winding y = exp (2 * π / T * (t * I)))

include h hμ hε hB hA

/-- The surface of a disc lies at the times of the plug. -/
theorem AlignedField.IsGuided.exists_winding_eq {p : ℝ × M} (hp : p ∈ N.surface q ξ) :
    ∃ s t : ℝ, t ∈ Ioo (3 / 4) (9 / 4) ∧ F.winding p.2 = exp (2 * π / T * (s + t * I)) := by
  have h1 (x : S × ℝ) (hx : x ∈ F.page.source) (hxp : F.page x = p.2) :
      ∃ s t : ℝ, t ∈ Ioo (3 / 4) (9 / 4) ∧ F.winding p.2 = exp (2 * π / T * (s + t * I)) :=
    ⟨_, x.2, (F.page_source ▸ hx).2.1, hxp ▸ F.winding_page x hx⟩
  obtain (⟨ζ, hζ, x, -, hxc, h2⟩ | ⟨j, t, ht, h2⟩) | ⟨j, r, hr, h2⟩ := hp
  · exact h1 (x, 2 - ζ.re) (PlugField.mem_page_source_of_mem_Ioo hxc
      ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩) (congrArg Prod.snd h2)
  · obtain ⟨t', ht', h3⟩ := N.exists_page_eq_line j _ (h.curve_mem j hμ p.1 ht).2
    exact h1 _ ht' (h3.trans h2)
  · rw [← h2]
    obtain ⟨t, ht, h3⟩ := hA _ (N.handle_subset j ((N.handle j).map_source
      (N.axis_mem_source j (r := r) (abs_lt.2 ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩))))
    refine ⟨0, t, ?_, by rw [h3, ofReal_zero, zero_add]⟩
    obtain h4 | h4 := ht <;> constructor <;> linarith [(abs_lt.1 h4).1, (abs_lt.1 h4).2]

/-- The surface of a disc does not meet the closed pages outside the plug. -/
theorem AlignedField.IsGuided.notMem_slice (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) {p : ℝ × M} (hp : p ∈ N.surface q ξ) : p.2 ∉ F.slice t := by
  obtain ⟨s, t', ht', h1⟩ := h.exists_winding_eq hμ hε hB hA hp
  exact F.notMem_slice hT h1 (by linarith [ht'.2, ht.1]) (by linarith [ht'.1, ht.2])

/-- The surface of a disc does not meet the planes outside the plug. -/
theorem AlignedField.IsGuided.disjoint_plane (hT : 0 < T) {σ₀ : ℂ}
    (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) : Disjoint (N.surface q ξ) (F.plane σ₀) :=
  disjoint_left.2 fun _ hp h1 =>
    h.notMem_slice hμ hε hB hA hT hσ₀ hp (PlugField.mem_slice_of_mem_plane h1)

end

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {N : AlignedField F A H P ν ε δ μ B}

/-- **Lines and a page.** The set where nothing moves can be such that it serves for the lines of a
generator together with any page outside the plug. At late times the page is one more sheet at the
short orbit. The set crosses the other pages on lines through the open set `U` only. -/
theorem AlignedField.IsGuided.exists_hasSurface_plane
    (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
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
    (hsD : ∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) (r₀ + l₀ + 7 / 4) →
      p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
      ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)), G₁.field y ≠ 0 → s y =
        alphaPart ((√(G₁.field y ⬝ᵥ G₁.field y))⁻¹ • G₁.field y) (n₀ j) ((2 * μ) • x₀ j))
    {i₀ : ℤ} (hsT : ∀ p : ℝ × ℂ, ‖p.2‖ < F.short.radius / 2 →
      s (F.short p) = orbitSpinor (exp (2 * π * I * i₀ * p.1) * p.2 ^ k))
    (hS₁ : IsMovingCurve (fun _ => G₁) N.offAxes (N.surface (fun _ => x) ξ₁))
    (hAc : IsClosed A) (hA : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      F.winding y = exp (2 * π / T * (t * I))) {U : Set S} (hU : IsOpen U)
    (hxU : ∀ p ∈ points x, p ∉ U) (hPU : ∀ j, ∀ z : ℂ, |z.im| < δ → P j z ∉ U) {p₀ : S}
    (hp₀ : p₀ ∈ U) (hp₀c : p₀ ≠ c.symm 0) (hp₀j : ∀ j, p₀ ∉ range (Sum.elim a b j)) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (hρF : ρ ≤ F.short.radius) (V : Set M) (v : M → Fin 3 → ℝ) (l : M → ℝ)
      (St : StillSet N.isFrame u (Fin g ⊕ Fin g)) (χ : Fin g ⊕ Fin g → M → ℝ),
      G₁.IsFilled V v l ∧ St.field = N.field ∧
      (∀ y ∈ St.carrier ∪ St.domain, G₁.field y = St.field y) ∧
      (∀ y, St.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖s y‖) • s y) ∧
      (∀ j, (St.chart j).toFun '' closure (St.chart j).region ⊆ (N.handle j).target) ∧
      (∀ j, IsRayChart (St.chart j) (N.handle j) H.speed (zeroSign j) μ (r₀ + l₀ + 3 / 2)
        (1 / 8)) ∧
      (∀ j, (St.chart j).spinor = x₀ j) ∧
      St.HasBoxes (fun j => rayBox (zeroSign j) μ (-1 / 8) (r₀ + l₀ / 2 + 9 / 8) (1 / 10)) ∧
      (∃ W, IsOpen W ∧ St.carrier ⊆ W ∧ (∀ p ∈ N.surface (fun _ => x) ξ₁, p.2 ∈ W →
        ∃ j, ∃ r ∈ Icc 0 (r₀ + l₀ / 2 + 3 / 2), N.handle j (spacePoint (r, 0)) = p.2) ∧
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∈ W → x.1 ∈ U) ∧
        ∀ t ∈ Icc (5 / 2) (T + 1 / 2), Disjoint (W ∪ St.domain) (F.slice t)) ∧
      (∀ j, ∀ r ∈ Icc (r₀ + l₀ / 2 + 9 / 8) (H.radius 1), N.handle j (spacePoint (r, 0)) ∉ V) ∧
      Disjoint {y | (0, y) ∈ N.surface (fun _ => x) ξ₁} (F.short.image ρ) ∧
      (∀ t ∈ Ioo (5 / 2) (T + 1 / 2), ∀ᶠ y in 𝓝ˢ (F.slice t),
        v y = F.field y ∧ l y = 1 ∧ ∀ i, N.frame i y = F.frame i y) ∧
      St.IsSlow δ' ∧ St.AreCutoffs η₀ χ ∧
      (∀ j, ∀ r ∈ Icc 0 (r₀ + 3 * l₀ / 4 + 5 / 4),
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) ∧
      ∀ σ₀ : ℂ, σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2) →
        ∃ (a' : Fin (k + 1) → ℂ → ℂ) (σ : ℝ → M → ℍ[ℝ]), (∃ R, HasRate (2 * π / T) R a' 1) ∧
          (∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
            ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)),
              G₁.field y = N.field y ∧ (y ∉ V → ∀ t, σ t y = s y)) ∧
          St.HasSurface (fun _ => v) (fun _ => l)
            (fun _ : Unit => (F.short.congr hFN).shrink hρ hρF) (fun _ => k) (fun _ => k)
            (fun _ => k + 1) (fun _ => F.short.rotation 0) V
            (univ ×ˢ {y | (0, y) ∈ N.surface (fun _ => x) ξ₁} ∪ F.plane σ₀) (fun _ _ _ => 0)
            (fun _ => a') σ := by
  have hT := hD.lt
  have hl₀' : 0 < l₀ := (mul_pos_iff_of_pos_left hη₀).1 (by linarith)
  have hR := H.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)
  have hR1 : H.tubeLength ≤ H.core := H.tubeLength_le_core
  have hR2 : H.core ≤ H.radius 0 := H.le_radius 0 le_rfl
  have hR3 : H.radius 0 < H.radius 1 := H.strictMono_radius one_pos
  have hF : 0 < F.short.radius := F.short.radius_pos
  have hε' : ε ∈ Ioo 0 (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  have hxU' (ζ : ℂ) (_ : ζ.re ∈ Icc ε (1 - ε)) (p : S)
      (hp : p ∈ points (narrowDisc ε μ (fun _ => x) ζ)) : p ∉ U := hxU p hp
  -- the lines of the generator
  set Z : Set M := {y | (0, y) ∈ N.surface (fun _ => x) ξ₁}
  have hZc : IsClosed Z := (N.isClosed_surface hS₁).preimage (Continuous.prodMk_right 0)
  have hZ0 (y : M) (hy : y ∈ Z) : 0 < ‖F.winding y‖ := norm_pos_iff.2 fun h => by
    obtain ⟨t, ht⟩ := (F.winding_eq_zero_iff y).1 h
    exact hG₁.ne_short_of_mem_surface hT hD.irrational hμ hd (by linarith) hε.1 hy t ht
  obtain ⟨κ₁, hκ₁, hκZ⟩ := hZc.isCompact.exists_forall_le' (f := fun y => ‖F.winding y‖)
    F.contMDiff_winding.continuous.norm.continuousOn hZ0
  obtain ⟨κ₀, hκ₀, V, V₀, n, m, hV, hVt, hV₀, hN, hV₀1, hV₀2, hnV⟩ := N.exists_isFilled_of_mem hD
    hw hd hδ hμ hB hε' hμε hH hA hG₁.mem_lineDomain hU hPU hp₀ hp₀c hp₀j (r₀ := r₀)
    (r₁ := r₀ + l₀ / 2 + 1) (r := r₁ + 1 / 2) (r' := r₁ + 1) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨ρ₀, hρ₀, hVρ, hGρ⟩ := hG₁.exists_field_short hμ (by linarith)
    (fun j x hx => (hH j x hx).1) hFN (lt_min hκ₀ (half_pos hκ₁)) (V := V ∪ Z) (by
      rintro y (hy | hy)
      · exact (min_le_left _ _).trans_lt (hV.lt_norm_winding y (subset_closure hy))
      · exact (min_le_right _ _).trans_lt ((half_lt_self hκ₁).trans_le (hκZ y hy)))
  obtain ⟨v, l, V₁, V₂, V', s', St, χ, hv, hvn, hV₁, hV₀₁, hV₁₂, hV₂, hV', hs', hs'v, hs's, hs'0,
    hSt, hStv, hStj, hStc, hStx, hStD, hStR, hStV₂, hStr, hStV, hSt1, hSt2, hχ, h1⟩ :=
      hG₁.exists_stillSet hμ hd hB hr₀ hη₀ hl₀ hk hm hr₁ hH₁ hH₂ hδ' hn hn1 hn₀ hx₀ hδ hε hFN huT hs
      hsS hsD hκ₀ hV hxU' hPU hV₀ hN hV₀1 hV₀2 hnV
  let ρ := min ρ₀ (F.short.radius / 2)
  have hρ : 0 < ρ := lt_min hρ₀.1 (half_pos hF)
  have hρF : ρ ≤ F.short.radius := (min_le_right _ _).trans (half_le_self hF.le)
  have hρ₀ρ : F.short.image ρ ⊆ F.short.image ρ₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, show ‖p.2‖ < ρ₀ from lt_of_lt_of_le hp (min_le_left _ _), rfl⟩
  have hVρ' := (disjoint_union_left.1 hVρ).1.mono_right hρ₀ρ
  have hZρ := (disjoint_union_left.1 hVρ).2.mono_right hρ₀ρ
  -- the pages outside the plug
  have hVs (t : ℝ) (ht : t ∈ Icc (5 / 2) (T + 1 / 2)) : Disjoint V (F.slice t) :=
    disjoint_left.2 fun y hy h => by
      obtain ⟨h', t', ht', h2⟩ := F.exists_winding_eq (by linarith) (s := t) (t := t)
        (mem_biUnion (left_mem_Icc.2 le_rfl) h)
        (norm_pos_iff.1 (hκ₀.trans (hV.lt_norm_winding y (subset_closure hy))))
      refine hVt y (subset_closure hy) _ h2 ?_
      rwa [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add, le_antisymm ht'.2 ht'.1]
  have hs_A (t : ℝ) (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) (y : M) (hy : y ∈ F.slice t) : y ∉ A :=
    F.notMem_of_mem_slice (by linarith) hA ht hy
  have hoff (y : M) (hy : y ∉ A) (hy' : y ∉ V₀) :
      v y = F.field y ∧ l y = 1 ∧ ∀ i, N.frame i y = F.frame i y := by
    obtain ⟨h2, h3⟩ := N.field_eq_of_notMem hAc (by linarith) hy
    have h4 := (hG₁.eventually_field_eq_of_notMem hμ hy).self_of_nhds 0
    have h5 := hv.field_eq y hy'
    rw [h4, h2] at h5
    rw [h5, smul_dotProduct, dotProduct_smul, hv.dotProduct_self, smul_eq_mul, smul_eq_mul,
      mul_one] at h3
    have h6 := (mul_self_eq_one_iff.1 h3).resolve_right (by linarith [hv.pos y])
    exact ⟨by rw [h5, h6, one_smul], h6, N.frame_eq y hy⟩
  have hsl (t : ℝ) (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) : ∀ᶠ y in 𝓝ˢ (F.slice t),
      v y = F.field y ∧ l y = 1 ∧ ∀ i, N.frame i y = F.frame i y := by
    filter_upwards [(hAc.isOpen_compl.inter hv.isClosed.isOpen_compl).mem_nhdsSet.2 fun y hy =>
      ⟨hs_A t ht y hy, fun h => disjoint_left.1 (hVs t (Ioo_subset_Icc_self ht)) (hV₀ h) hy⟩]
      with y hy using hoff y hy.1 hy.2
  obtain ⟨W, hWV, hW, hStW, hWS⟩ := hG₁.exists_isOpen_subset (r₁ := r₀ + l₀ / 2 + 3 / 2) hV hμ hδ
    hε' (by linarith) (by linarith) hxU' hPU (by linarith) (subset_union_left.trans hStV)
    fun j r hr => hStr j r ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨c₀, hc₀, hl0⟩ := isCompact_univ.exists_forall_le'
    hv.contMDiff_length.continuous.continuousOn fun x _ => hv.pos x
  have hvT (y : M) (hy : y ∈ F.short.image ρ) : v y = ![1, 0, 0] := by
    have h2 := (hv.unit_eq fun h => disjoint_left.1 hVρ' (hV₀ h) hy).2
    rw [hGρ 0 y (hρ₀ρ hy)] at h2
    simpa using h2.symm
  have hsT' (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) :
      s' (F.short p) = orbitSpinor (exp (2 * π * I * i₀ * p.1) * p.2 ^ k) := by
    rw [(hs's _ fun h => disjoint_right.1 hVρ' ⟨p, hp, rfl⟩ (hV' (subset_closure (hV₂
      (hV₁₂ h))))).1, hsT p (lt_of_lt_of_le hp (min_le_right _ _))]
  have h2 (σ₀ : ℂ) (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) :
      ∃ (a' : Fin (k + 1) → ℂ → ℂ) (σ : ℝ → M → ℍ[ℝ]), (∃ R, HasRate (2 * π / T) R a' 1) ∧
        (∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
          ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)),
            G₁.field y = N.field y ∧ (y ∉ V₂ → ∀ t, σ t y = s y)) ∧
        St.HasSurface (fun _ => v) (fun _ => l) (fun _ : Unit => (F.short.congr hFN).shrink hρ hρF)
          (fun _ => k) (fun _ => k) (fun _ => k + 1) (fun _ => F.short.rotation 0) V₂
          (univ ×ˢ Z ∪ F.plane σ₀) (fun _ _ _ => 0) (fun _ => a') σ := by
    have hZσ : Disjoint Z (F.slice σ₀.im) := disjoint_left.2 fun y hy =>
      hG₁.notMem_slice hμ hε' (by linarith) hA (by linarith) hσ₀ hy
    obtain ⟨a', σ, h3, h4, h5⟩ := PlugField.exists_isSurfaceSection_plane hT hD.irrational hFN hn
      hn1 huT hv.contMDiff_unit hv.dotProduct_self hσ₀
      ((hsl _ hσ₀).mono fun y hy => ⟨hy.1, hy.2.2⟩) isClosed_closure hV.isOpen
      (hV₁₂.trans (hV₂.trans subset_closure)) hV' (hVs _ (Ioo_subset_Icc_self hσ₀)) hρ hρF hvT hVρ'
      hZc hZσ hZρ hs' hs'v (fun y hy => (hs's y hy).2) hsT' hs'0
    refine ⟨a', σ, h4, fun j p hp hp' => Filter.mem_of_superset (hStR j p hp hp') fun y hy => ?_,
      h1 h3 (fun t y hy => h5 t y (subset_closure hy)) (fun _ => hv) (fun _ => hvn)
        (.const N.isFrame hv.contMDiff_length) ⟨c₀, hc₀, fun _ y => hl0 y trivial⟩ ?_ hVρ'
        fun t y hy => hGρ t y (hρ₀ρ hy)⟩
    · exact ⟨(hG₁.eq_of_mem_of_notMem hV hμ hδ hε' (by linarith) (by linarith) hxU' hPU 0 y
        (hV' (subset_closure hy))).2.1, fun h t => (h5 t y (subset_closure hy)).trans
          (hs's y fun h' => h (hV₁₂ h')).1⟩
    rintro p ⟨hp | hp, hp'⟩
    · exact hS₁.dotProduct_self_const ⟨hp.2, hp'⟩
    · have h6 := hs_A _ hσ₀ _ (PlugField.mem_slice_of_mem_plane hp)
      refine dotProduct_self_of_eventually (hG₁.eventually_field_eq_of_notMem hμ h6) ?_
      filter_upwards [hAc.isOpen_compl.mem_nhds h6] with y hy
      obtain ⟨h7, h8⟩ := N.field_eq_of_notMem hAc (by linarith) hy
      rwa [h7]
  refine ⟨ρ, hρ, hρF, V₂, v, l, St, χ, hv.mono (hV₀₁.trans hV₁₂) ?_, hSt, fun y hy => by
      rw [hSt, (hG₁.eq_of_mem_of_notMem hV hμ hδ hε' (by linarith) (by linarith) hxU' hPU 0 y
        (hStV hy)).2.1], hStv, hStj, hStc, hStx, hStD, ⟨W, hW, hStW, hWS, fun x hx hxt hxW => ?_,
      fun t ht => (hVs t ht).mono_left (union_subset hWV (subset_union_right.trans hStV))⟩, hStV₂,
      hZρ, hsl, hSt1, hSt2, hχ, h2⟩
  · obtain ⟨_, _, -, -, h3⟩ := h2 (3 * I) ⟨by norm_num, by norm_num; linarith⟩
    exact h3.isClosed
  · obtain ⟨q, hq, hqU, h3⟩ := hV.exists_page_eq _ (subset_closure (hWV hxW)) _
      (F.winding_page x hx) (by
        rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
        exact ⟨by linarith [hxt.1], by linarith [hxt.2]⟩)
    exact F.page.injOn hq hx h3 ▸ hqU

end SeibergWitten.HeegaardPlug
