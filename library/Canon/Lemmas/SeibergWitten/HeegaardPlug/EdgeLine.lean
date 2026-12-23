/-
Charts of the surface of a holomorphic disc along the lines behind the pages.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallUnion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeOperator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgePoint
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeSheet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineDirection

/-!
# The lines behind an edge

The surface of a holomorphic disc leaves the pages near the curves of the diagram and follows the
lines of a guided field to the handles. We give it coordinates there that begin in the pages. The
linearised equation in them is that of a plane with a wall. The bounds and the equation in the pages
do not depend on the field.

## Main result

* `SeibergWitten.HeegaardPlug.exists_edgeLine`: coordinates along the lines behind an edge.
-/

open Complex Metric Set SymmetricProductSpace Topology
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}

/-- In this frame the quarter turn is the multiplication by `I`. -/
private theorem quarterTurn_frame {ν : ℂ} (hν : 0 < ν.im) (y : ℂ) :
    quarterTurn ν ((√ν.im)⁻¹ • (y.re + y.im * ν : ℂ)) =
      (√ν.im)⁻¹ • ((I * y).re + (I * y).im * ν : ℂ) := by
  have h1 : quarterTurn ν (y.re + y.im * ν) = (I * y).re + (I * y).im * ν := by
    have h2 : ((ν.im : ℂ)) ≠ 0 := ofReal_ne_zero.2 hν.ne'
    simp [quarterTurn]
    field_simp
    ring
  rw [← h1]
  simp [quarterTurn]
  ring

/-- Coordinates of the sheet near an edge, with this frame. -/
private theorem exists_edgeSheet {σ δ ℓ : ℝ} (hσ : |σ| = 1) {P : ℂ → S} {ν : ℂ × ℝ → ℂ}
    (hP : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) (hν : IsSqueeze w δ P ν)
    {q : ℂ → SymmetricProductSpace S g} {X : ℂ → ℂ} (hX : ContDiffOn ℝ ∞ X {z | z.re ∈ Ioo 0 ℓ})
    (hXδ : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → |(X z).im| < δ) (hXq : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      P (X z) ∈ points (q ⟨1 / 2 + σ * (1 / 2 - z.re), z.im⟩)) {E : ℂ → ℂ →L[ℝ] ℂ}
    (hE : ContDiffOn ℝ ∞ E {z | z.re ∈ Ioo 0 ℓ}) (hEν : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → ∀ y : ℂ,
      E z y = (√(ν (X z, 0)).im)⁻¹ • (y.re + y.im * ν (X z, 0) : ℂ)) :
    ∃ (N₀ : Set (ℂ × ℂ)) (G₀ : ℂ × ℂ → ℂ × S) (J₀ J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
      IsSheetChart q N₀ G₀ J₀ ∧ (∀ z : ℂ, (z, 0) ∈ N₀ ↔ z.re ∈ Ioo 0 ℓ) ∧
      (∀ x, G₀ x = (⟨1 / 2 + σ * (1 / 2 - x.1.re), x.1.im⟩, P (X x.1 + E x.1 x.2))) ∧
      (∀ x a, J x a = (-σ * I * a.1, quarterTurn (ν (x.2, 0)) a.2)) ∧
      ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → Function.Injective (E z) ∧ ∀ b : ℂ,
        let T : ℂ × ℂ := (1, fderiv ℝ X z 1)
        let π (x : ℂ × ℂ) : ℂ := x.2 - fderiv ℝ X z x.1
        let j := J (z, X z)
        (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ (z, 0) ((0 : ℂ), b)) =
          (0, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (X z) (E z b)) ∧
        curveLead J₀ z b = I * b ∧ curveTurn J₀ z b = σ * b ∧
        E z (curveTerm J₀ z b) = π (fderiv ℝ J (z, X z) (0, E z b) T + j (0, fderiv ℝ E z 1 b)) -
          fderiv ℝ E z (j T).1 b := by
  have hO : IsOpen {z : ℂ | z.re ∈ Ioo 0 ℓ} := isOpen_Ioo.preimage continuous_re
  have h0 (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : 0 < (ν (X z, 0)).im := hν.im_pos _ _ (hXδ z hz)
  have hEi (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : Function.Injective (E z) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    rw [hEν z hz, smul_eq_zero_iff_right (inv_pos.2 (Real.sqrt_pos.2 (h0 z hz))).ne'] at hy
    have h1 := congrArg im hy
    simp [(h0 z hz).ne'] at h1
    have h2 := congrArg re hy
    simp [h1] at h2
    exact Complex.ext h2 h1
  have hν0 : ContDiffOn ℝ ∞ (fun z => ν (z, 0)) {z | |z.im| < δ} :=
    hν.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz => ⟨hz, trivial⟩
  obtain ⟨J₀, J, hJ₀, hJ, h1⟩ := exists_isSheetChart_collar hσ (fun z hz => ⟨(hP z hz).1,
    (hP z hz).2, hν.im_pos z 0 hz, hν.mfderiv_apply z 0 hz (by norm_num)⟩) hν0 hO hX hXδ hXq hE hEi
  refine ⟨_, _, J₀, J, hJ₀, fun z => ?_, fun _ => rfl, hJ, fun z hz => ⟨hEi z hz, fun b => ?_⟩⟩
  · change z.re ∈ Ioo 0 ℓ ∧ _ ↔ _
    rw [and_iff_left_iff_imp, map_zero, add_zero]
    exact hXδ z
  · obtain ⟨h2, h3, h4, h5⟩ := h1 z hz b
    refine ⟨h2, hEi z hz (h3.trans ?_), h4, h5⟩
    rw [hEν z hz, hEν z hz, quarterTurn_frame (h0 z hz)]

/-- The term of order zero after a translation. -/
private theorem term_comp_add {J J₁ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {ξ X : ℂ → ℂ}
    {E E₁ : ℂ → ℂ →L[ℝ] ℂ} {z t : ℂ} (hJ : J =ᶠ[𝓝 (z, ξ z)] J₁)
    (hJ₁ : ∀ x : ℂ × ℂ, J₁ (x + (t, 0)) = J₁ x) (hξ : ξ =ᶠ[𝓝 z] fun x => X (x + t))
    (hE : E =ᶠ[𝓝 z] fun x => E₁ (x + t)) (b : ℂ) :
    (fderiv ℝ J (z, ξ z) (0, E z b) (1, fderiv ℝ ξ z 1) +
        J (z, ξ z) (0, fderiv ℝ E z 1 b)).2 -
      fderiv ℝ ξ z (fderiv ℝ J (z, ξ z) (0, E z b) (1, fderiv ℝ ξ z 1) +
        J (z, ξ z) (0, fderiv ℝ E z 1 b)).1 -
      fderiv ℝ E z (J (z, ξ z) (1, fderiv ℝ ξ z 1)).1 b =
    (fderiv ℝ J₁ (z + t, X (z + t)) (0, E₁ (z + t) b) (1, fderiv ℝ X (z + t) 1) +
        J₁ (z + t, X (z + t)) (0, fderiv ℝ E₁ (z + t) 1 b)).2 -
      fderiv ℝ X (z + t) (fderiv ℝ J₁ (z + t, X (z + t)) (0, E₁ (z + t) b)
        (1, fderiv ℝ X (z + t) 1) + J₁ (z + t, X (z + t)) (0, fderiv ℝ E₁ (z + t) 1 b)).1 -
      fderiv ℝ E₁ (z + t) (J₁ (z + t, X (z + t)) (1, fderiv ℝ X (z + t) 1)).1 b := by
  have h1 : ((z + t, X (z + t)) : ℂ × ℂ) = (z, ξ z) + (t, 0) := by simp [hξ.self_of_nhds]
  have h2 : fderiv ℝ J₁ (z + t, X (z + t)) = fderiv ℝ J (z, ξ z) := by
    rw [h1, ← fderiv_comp_add_right, hJ.fderiv_eq]
    simp only [hJ₁]
  have h3 : J₁ (z + t, X (z + t)) = J (z, ξ z) := by rw [h1, hJ₁, hJ.self_of_nhds]
  rw [h2, h3, ← fderiv_comp_add_right, ← fderiv_comp_add_right, ← hξ.fderiv_eq, ← hE.fderiv_eq,
    hE.self_of_nhds]

/-- The sheets in the pages, in the coordinates of the lines. -/
private theorem pageMap_edge {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
    {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (j : Fin g ⊕ Fin g) {X : ℂ → ℂ}
    {E : ℂ → ℂ →L[ℝ] ℂ} {G₀ : ℂ × ℂ → ℂ × S} (hG₀ : ∀ x, G₀ x =
      (⟨1 / 2 + zeroSign j * (1 / 2 - x.1.re), x.1.im⟩, P j (X x.1 + E x.1 x.2))) {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (hE : DifferentiableAt ℝ E z) (hz : |(X z).im| < δ) {r : ℝ}
    (hr : r = 1 - 2 * ε + 2 * μ) (ht : μ - r * z.re ∈ Ioo (-δ) 0) (hD : 0 < N.delay j) :
    let G (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (G₀ x))
    G (z, 0) = (r * z.im, N.line j (X z, μ - r * z.re)) ∧ ∀ y : ℂ,
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) ((0 : ℂ), y) :
        ℝ × EuclideanSpace ℝ (Fin 3)) =
          (0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (X z, μ - r * z.re) (E z y, (0 : ℝ))) := by
  intro G
  have h1 (x : ℂ × ℂ) (hx : |(X x.1 + E x.1 x.2).im| < δ) (hxt : μ - r * x.1.re ∈ Ioo (-δ) 0) :
      G x = (r * x.1.im, N.line j (X x.1 + E x.1 x.2, μ - r * x.1.re)) := by
    rw [N.line_eq_page j _ _ hx ⟨hxt.1, hxt.2.trans (by positivity)⟩]
    simp only [G, PlugField.pageMap, discMap, narrowPoint, hG₀, N.height_eq_zero j _ hx]
    refine Prod.ext ?_ (congrArg F.page (Prod.ext rfl ?_))
    · simp [hr]
    · simp [hr]
      ring
  obtain ⟨L, h2, hL⟩ : ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℝ, HasFDerivAt (fun x : ℂ × ℂ =>
      (X x.1 + E x.1 x.2, μ - r * x.1.re)) L (z, 0) ∧ ∀ y, L (0, y) = (E z y, 0) :=
    ⟨_, ((HasFDerivAt.comp (z, (0 : ℂ)) (f := Prod.fst) hX.hasFDerivAt hasFDerivAt_fst).add
      ((HasFDerivAt.comp (z, (0 : ℂ)) (f := Prod.fst) hE.hasFDerivAt hasFDerivAt_fst).clm_apply
        hasFDerivAt_snd)).prodMk (((reCLM.hasFDerivAt.comp (z, (0 : ℂ)) hasFDerivAt_fst).const_mul
          r).const_sub μ), fun y => by simp⟩
  have h4 : G =ᶠ[𝓝 (z, 0)] fun x =>
      (r * x.1.im, N.line j (X x.1 + E x.1 x.2, μ - r * x.1.re)) := by
    filter_upwards [h2.continuousAt.eventually (((isOpen_lt (f := fun x : ℂ × ℝ => |x.1.im|)
      (by fun_prop) continuous_const).inter (isOpen_Ioo.preimage continuous_snd)).mem_nhds
        ⟨by simpa using hz, ht⟩)] with x hx
    exact h1 x hx.1 hx.2
  refine ⟨(h1 (z, 0) (by simpa using hz) ht).trans (by simp), fun y => ?_⟩
  have h5 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (X z + E z 0, μ - r * z.re) :=
    ((N.isLineStrip j).contMDiffAt _ ⟨⟨ht.1, ht.2.trans hD⟩,
      by simpa [max_eq_right ht.2.le] using hz⟩).mdifferentiableAt (by simp)
  have h3 : HasFDerivAt (fun x : ℂ × ℂ => r * x.1.im) (r • imCLM.comp (.fst ℝ ℂ ℂ)) (z, 0) :=
    (imCLM.hasFDerivAt.comp (z, (0 : ℂ)) hasFDerivAt_fst).const_mul r
  have h6 := h3.hasMFDerivAt.prodMk (HasMFDerivAt.comp (z, (0 : ℂ)) (f := fun x : ℂ × ℂ =>
    (X x.1 + E x.1 x.2, μ - r * x.1.re)) h5.hasMFDerivAt h2.hasMFDerivAt)
  refine (congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L (0, y))
    (h4.mfderiv_eq.trans h6.mfderiv)).trans ?_
  have h7 : (r • imCLM.comp (.fst ℝ ℂ ℂ)) ((0 : ℂ), y) = 0 := by simp
  exact Prod.ext h7 (congrArg₂ (fun (u : ℂ) (v : ℂ × ℝ) => (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j)
    (u, μ - r * z.re) v : EuclideanSpace ℝ (Fin 3))) (by simp) (hL y))

/-- The left multiplication by a field along the lines. -/
private theorem lineTurn_div {σ r : ℝ} (hr : r ≠ 0) (ν : ℂ) (a : ℂ × ℂ) :
    ((lineTurn σ ν (0, 1) (r * a.1, a.2)).1 / r, (lineTurn σ ν (0, 1) (r * a.1, a.2)).2) =
      (-σ * I * a.1, quarterTurn ν a.2) := by
  have h : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  simp [lineTurn, quarterTurn]
  field_simp

/-- The time in which a line comes near the axis. -/
private theorem log_eq {k s μ e : ℝ} (hk : 0 < k) (hμ : 0 < μ)
    (h : μ ^ 2 * s ^ 2 = k * Real.exp e) : Real.log (s ^ 2 / k) = e + 2 * Real.log μ⁻¹ := by
  have h1 : s ^ 2 / k = Real.exp e * μ⁻¹ ^ 2 := by
    field_simp
    linear_combination h
  rw [h1, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
  norm_num

/-- **The lines behind an edge**: the surface of a disc has coordinates that run from the page along
the lines. In them its linearised equation has a wall, and where the lines arrive on the axis of the
handle it is the equation of holomorphic functions. -/
theorem exists_edgeLine [T2Space M] {K κ ℓ δ a₀ : ℝ} (hw : 0 < w) (hd : 1 ≤ d) (hK : 1 ≤ K)
    (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d)
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {j : Fin g ⊕ Fin g}
    (hP : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z)) (hν : IsSqueeze w δ (P j) (ν j))
    {q : ℂ → SymmetricProductSpace S g} {X : ℂ → ℂ} (hX : ContDiffOn ℝ ∞ X {z | z.re ∈ Ioo 0 ℓ})
    (hXK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hXq : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      P j (X z) ∈ points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩)) :
    ∃ (K' : ℝ) (N₀ : Set (ℂ × ℂ)) (G₀ : ℂ × ℂ → ℂ × S) (J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
      1 ≤ K' ∧ IsSheetChart q N₀ G₀ J₀ ∧ (∀ z : ℂ, (z, 0) ∈ N₀ ↔ z.re ∈ Ioo 0 ℓ) ∧
      (∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
        G₀ (z, 0) = (⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩, P j (X z)) ∧
        ∀ y : ℂ, curveLead J₀ z y = I * y ∧ curveTurn J₀ z y = zeroSign j * y ∧
          let ν₀ := ν j (X z, 0)
          (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ (z, 0) ((0 : ℂ), y)) =
            (0, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) (X z) ((√ν₀.im)⁻¹ • (y.re + y.im * ν₀) : ℂ))) ∧
      ∃ μ₀ > 0, ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
        {H' : Handle w d} {ε μ η B : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
        {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
        {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {v : ℝ → M → Fin 3 → ℝ}, 0 < μ → μ ≤ μ₀ → μ ≤ ε →
        ε ≤ 1 / 4 → H'.stretch = H.stretch → a₀ ≤ H'.radius 0 → H'.radius 0 < B →
        N.IsGuided K κ ℓ η q G ξ V →
        let r : ℝ := 1 - 2 * ε + 2 * μ
        (∀ s : ℝ, ∀ t ∈ Ioc (-ℓ) 0, ξ j (s, t) = X ((μ - t + s * I) / r)) →
        (∀ t y, v t y ⬝ᵥ v t y = 1) →
        (∀ p ∈ N.surface q ξ, (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) →
          ∀ᶠ x in 𝓝 p, ∃ k : ℝ, 0 < k ∧ (G x.1).field x.2 = k • v x.1 x.2) →
        μ * (Real.log μ⁻¹ - K') ≤ N.delay j ∧
        ∃ (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B₁ : Set ℝ) (A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ),
          let F₁ (z : ℂ) : ℝ × M := (r * z.im, N.line j (ξ j (edgeTime r z), -r * z.re))
          let U : Set ℂ := {z | z.re ∈ Ioo (-N.delay j / r) (ℓ - 2 * μ)}
          let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
            else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x
          let m := edgeMass r d μ (N.delay j) (N.turn j) (ξ j) V₁
          let c' := edgeShear r (N.turn j) (ξ j)
          IsSurfaceChart N.isFrame v K' {z | z.re ∈ Ioo (-N.delay j / r) (ℓ / 2)} F₁ E A₁ A₁' Q ∧
          (∀ z : ℂ, z.re ∈ Ioo (-N.delay j / r) (ℓ / 2) → F₁ z ∈ N.surface q ξ ∧
            (ξ j (edgeTime r z), -r * z.re) ∈ lineDomain δ μ (-δ) (N.delay j)) ∧
          (∀ (J : Set ℝ) (κ' : ℝ), (∀ x ∈ J, K' * Real.exp (-κ / 2 * |x|) ≤ κ') →
            IsWallOperator K' κ' ℓ (2 * μ) (zeroSign j) 1 (-1) {z | z ∈ U ∧ z.im ∈ J}
              B₁ m c' A₁ A₁' Q) ∧
          (∀ z ∈ U, 0 < z.re → let G₁ x := F.pageMap (narrowPoint ε μ (G₀ x))
            let x : ℂ × ℂ := (z + μ / r, 0)
            F₁ z = G₁ x ∧ Q z = curveTerm J₀ (z + μ / r) ∧ ∀ y : ℂ,
              mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ x ((0 : ℂ), y) =
                tangentVector N.frame (G₁ x) (E z y)) ∧
          (∀ z ∈ U, z.re < 0 →
            (z.re ∉ B₁ → r / μ ≤ m z) ∧ |m z| ≤ K' / μ ∧ |c' z| ≤ K' / μ) ∧
          (∀ z ∈ U, ∀ b, tangentVector N.frame (F₁ z) (E z b) =
            ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (ξ j (edgeTime r z), -r * z.re)
              (guideFrame (zeroSign j) (N.turn j) (ξ j) V₁ (edgeTime r z) b, (0 : ℝ))) :
                ℝ × EuclideanSpace ℝ (Fin 3))) ∧
          ∀ z ∈ U, z.re < -(N.delay j - μ) / r → m z = 0 ∧ c' z = 0 ∧ Q z = 0 ∧
            ∀ b, A₁ z b = I * b ∧ A₁' z b = zeroSign j * b ∧
              tangentVector N.frame (F₁ z) (E z b) =
                ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (0, -r * z.re)
                  ((b.re / μ + μ * b.im * I : ℂ), (0 : ℝ))) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  have hσ : |zeroSign j| = 1 := by cases j <;> simp [zeroSign]
  have hν1 (z : ℂ) (t : ℝ) (hz : |z.im| < δ) (ht : t ≤ 1 / 8) : ν j (z, t) = ν j (z, 0) :=
    (hP z hz).2 ((hν.mfderiv_apply z t hz ht).trans (hν.mfderiv_apply z 0 hz (by norm_num)).symm)
  obtain ⟨k, hk, hkν, hkh⟩ := hν.exists_neckHeight_eq hδ H
  obtain ⟨K₁, E₀, S₀, hK₁, hE₀, hS₀, hEν, μ₁, hμ₁, h1⟩ := exists_isWallOperator_of_isGuide hσ hK hκ
    hℓ hd hw hδ hk hν.contDiffOn hν.add_period hν.im_pos hν1 hkν H.contDiff_stretch H.stretch_pos
      H.stretch_eq_one H.deriv_stretch hX hXK
  have hXδ (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : |(X z).im| < δ := (hXK z hz).1.trans_lt (half_lt_self hδ)
  obtain ⟨N₀, G₀, J₀, J₁, hJ₀, hN₀, hG₀, hJ₁, hterm⟩ := exists_edgeSheet hσ hP hν hX hXδ hXq hE₀ hEν
  obtain ⟨μ₂, hμ₂, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((hkh 1 1 one_pos).and (hν.eventually_contDiffOn_stripTurn hδ H))
  refine ⟨4 * K₁ + 1 + |Real.log (H.stretch (d + 1) ^ 2 / k)|, N₀, G₀, J₀, ?_, hJ₀, hN₀,
    fun z hz => ⟨?_, fun y => ?_⟩, min μ₁ (min μ₂ (ℓ / 4)),
      lt_min hμ₁ (lt_min hμ₂ (by positivity)), ?_⟩
  · linarith [abs_nonneg (Real.log (H.stretch (d + 1) ^ 2 / k))]
  · rw [hG₀, map_zero, add_zero]
  · obtain ⟨h3, h4, h5, -⟩ := (hterm z hz).2 y
    refine ⟨h4, h5, h3.trans ?_⟩
    rw [hEν z hz]
  intro thin F A H' ε μ η B N G ξ V v hμ hμ₀ hμε hε hst ha₀ hB hN r hξX hv1 hGv
  have hr : r ∈ Icc (1 / 2) 1 := ⟨by linarith, by linarith⟩
  have hr0 : 0 < r := one_half_pos.trans_le hr.1
  have hh : N.height j = neckHeight H.stretch μ (N.delay j) := by rw [AlignedField.height, hst]
  have hneck : IsNeck H μ (N.delay j) (ν j) := ⟨(N.lt_delay j).le, fun t ht => by
    rw [N.turn_eq j 0 t (by simpa using hδ) ht, neckHeight, hst]
    push_cast
    rfl⟩
  obtain ⟨⟨h3, h4, -⟩, h5⟩ := (h2 ⟨hμ, hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))⟩).imp
    (fun h => h _ hneck) fun h => h _ hneck
  rw [← hh] at h4 h5
  have hμℓ : μ ≤ ℓ / 4 := hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrμ : μ ≤ 2 * μ * r := by linarith [mul_le_mul_of_nonneg_left hr.1 hμ.le]
  have hrℓ : -ℓ ≤ -r * (ℓ - 2 * μ) := by
    linarith [(mul_le_of_le_one_left (by linarith) hr.2 : r * (ℓ - 2 * μ) ≤ ℓ - 2 * μ)]
  have hξD (s t : ℝ) (ht : t ∈ Ioo (-r * (ℓ - 2 * μ)) (N.delay j)) :
      (ξ j (s, t), t) ∈ lineDomain δ μ (-δ) (N.delay j) := by
    rcases le_or_gt 0 t with ht0 | ht0
    · exact (hN.curve_mem j hμ s ⟨ht0, ht.2⟩).2
    have h6 : ((μ - t + s * I) / r : ℂ).re = (μ - t) / r := by simp
    have h7 : ((μ - t + s * I) / r : ℂ).re ∈ Ioo 0 ℓ := by
      rw [h6]
      exact ⟨div_pos (by linarith) hr0, (div_lt_iff₀ hr0).2 (by linarith [ht.1])⟩
    refine ⟨⟨by linarith [ht.1], ht.2⟩, ?_⟩
    rw [hξX s t ⟨hrℓ.trans_lt ht.1, ht0.le⟩]
    simpa [max_eq_right ht0.le] using hXδ _ h7
  -- the field near the curve
  obtain ⟨v', hv1', hvv'⟩ := hN.exists_direction hμ hB ha₀ hv1 hGv (by linarith) hrℓ hξD
  set U : ℝ × ℂ × ℝ → ℂ × ℝ := fun x => if x.2.2 ≤ 0 then (0, 1)
    else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x
  have hU (x) : U x = if x.2.2 ≤ 0 then (0, 1)
    else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x := rfl
  obtain ⟨W, hW⟩ : ∃ W : Set (ℝ × ℂ × ℝ), ∀ x, x ∈ W ↔ x.2 ∈ lineDomain δ μ (-δ) (N.delay j) ∧
      (x.2.2 < 0 ∨ |x.2.1.im| < η * N.height j x.2.2) ∧ ∀ᶠ y : ℝ × M in 𝓝 (x.1, N.line j x.2),
        ∃ k : ℝ, 0 < k ∧ (G y.1).field y.2 = k • v' y.1 y.2 := ⟨{x | _}, fun _ => Iff.rfl⟩
  obtain ⟨hWo, hUW, hWn⟩ := hN.contDiffOn_direction hμ hδ j h5.1 hv1' hU hW
  have hξW (s t : ℝ) (ht : t ∈ Ioo (-r * (ℓ - 2 * μ)) (N.delay j)) : (s, ξ j (s, t), t) ∈ W := by
    refine (hW _).2 ⟨hξD s t ht, ?_, (hvv' s t ht).mono fun _ h => h.1⟩
    exact (lt_or_ge t 0).imp id fun ht0 => (hN.curve_mem j hμ s ⟨ht0, ht.2⟩).1
  have hνW : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => N.turn j x.2) W :=
    h5.1.comp contDiff_snd.contDiffOn fun x hx => ⟨(hWn x hx).1, trivial⟩
  obtain ⟨J, hJ, hJx⟩ := N.exists_isComplexChart_line hσ hr0 hWo hUW hνW
    (fun x hx => (hWn x hx).2.1) fun x hx => (hWn x hx).2.2
  obtain ⟨B₁, A₁, A₁', Q, hE, hwall, hz, hnorm⟩ := h1 hμ (hμ₀.trans (min_le_left _ _)) hr
    (N.lt_delay j) hN.mul_lt (h := N.height j) (fun t => by rw [hh, neckHeight])
      (fun t ht => h4 t ht.2) (hN.isGuide j) hξX hWo hUW hξW (fun x hx => ⟨(hWn x hx).1, hU x⟩)
        hJ.contDiffOn hJx
  have hneg (z : ℂ) (hz : 0 < z.re) : -r * z.re < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos hr0) hz
  have hzε (z : ℂ) (hz : z.re < ℓ / 2) : 2 * ε - 1 ≤ -r * z.re := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : z.re ≤ 1 / 2) hr0.le, hr.2]
  have hO : IsOpen {z : ℂ | z.re ∈ Ioo (-N.delay j / r) (ℓ - 2 * μ)} :=
    isOpen_Ioo.preimage continuous_re
  have hzt (z : ℂ) (hz : z.re ∈ Ioo (-N.delay j / r) (ℓ - 2 * μ)) :
      -r * z.re ∈ Ioo (-r * (ℓ - 2 * μ)) (N.delay j) := by
    have h6 := (div_lt_iff₀ hr0).1 hz.1
    exact ⟨mul_lt_mul_of_neg_left hz.2 (neg_neg_of_pos hr0), by linarith⟩
  have hξ' : ContDiffOn ℝ ∞ (fun z : ℂ => ξ j (r * z.im, -r * z.re))
      {z | z.re ∈ Ioo (-N.delay j / r) (ℓ - 2 * μ)} := by
    refine (hN.isGuide j).contDiffOn_curve.comp (f := fun z : ℂ => (r * z.im, -r * z.re))
      ((contDiff_const.mul imCLM.contDiff).prodMk
        (contDiff_const.mul reCLM.contDiff)).contDiffOn fun z hz => ⟨trivial, ?_⟩
    have h6 : r * (ℓ - 2 * μ) ≤ ℓ - 2 * μ := mul_le_of_le_one_left (by linarith) hr.2
    exact ⟨by linarith [(hzt z hz).1], (hzt z hz).2⟩
  have hi : InjOn (fun z : ℂ => (r * z.im, N.line j (ξ j (r * z.im, -r * z.re), -r * z.re)))
      {z | z.re ∈ Ioo (-N.delay j / r) (ℓ - 2 * μ)} := fun z hz z' hz' h => by
    obtain ⟨h6, h7⟩ := Prod.mk.inj h
    obtain ⟨n, hn⟩ := ((N.isLineStrip j).eq_iff _ _ ((hW _).1 (hξW _ _ (hzt z hz))).1
      ((hW _).1 (hξW _ _ (hzt z' hz'))).1).1 h7
    exact Complex.ext (mul_left_cancel₀ (neg_ne_zero.2 hr0.ne') (congrArg Prod.snd hn).symm)
      (mul_left_cancel₀ hr0.ne' h6)
  obtain ⟨E', hE', hE''⟩ := N.exists_isSurfaceChart_line hσ hr (fun x hx => (hWn x hx).2.1)
    (f := fun x => (r * x.1.im, x.2, -r * x.1.re)) (fun _ => rfl) hJ hO hξ'
      (fun z hz => hξW _ _ (hzt z hz)) hi (by linarith) hE hnorm
  refine ⟨?_, E', B₁, A₁, A₁', Q, (hE'.mono (isOpen_Ioo.preimage continuous_re)
    (fun z hz => ⟨hz.1, by linarith [hz.2]⟩) ?_).congr_field fun z hz => ?_, fun z hz => ?_,
      fun J κ' hJ => ?_, fun z hzU hz0 => ?_, fun z hzU hz0 => ?_, hE'', fun z hzU hzD => ?_⟩
  · have h6 := h4 (N.delay j - μ * (d + 1)) le_rfl
    have h7 : (N.delay j - (N.delay j - μ * (d + 1))) / μ = d + 1 := by
      field_simp
      ring
    rw [hh, neckHeight, h7] at h6
    have h8 := log_eq hk hμ h6
    have h9 : -2 * (N.delay j - μ * (d + 1)) / μ = 2 * (d + 1) - 2 * (N.delay j / μ) := by
      field_simp
      ring
    have h10 := le_abs_self (Real.log (H.stretch (d + 1) ^ 2 / k))
    rw [← le_div_iff₀' hμ]
    linarith [abs_nonneg (Real.log (H.stretch (d + 1) ^ 2 / k))]
  · linarith [abs_nonneg (Real.log (H.stretch (d + 1) ^ 2 / k))]
  · refine (hvv' _ _ (hzt z ⟨hz.1, by linarith [hz.2]⟩)).mono fun x hx => ⟨hx.2 ?_, fun _ => rfl⟩
    exact hzε z hz.2
  · have h6 := hzt z ⟨hz.1, by linarith [hz.2]⟩
    exact ⟨hN.line_mem_surface ⟨hrℓ.trans_lt h6.1, h6.2⟩ (hξD _ _ h6) hμ
      (hzε z hz.2), hξD _ _ h6⟩
  · have h6 : K₁ ≤ 4 * K₁ + 1 + |Real.log (H.stretch (d + 1) ^ 2 / k)| := by
      linarith [abs_nonneg (Real.log (H.stretch (d + 1) ^ 2 / k))]
    have h7 (x : ℝ) (hx : x ∈ J) : K₁ * Real.exp (-κ / 2 * |x|) ≤ κ' :=
      (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans (hJ x hx)
    exact (hwall J κ' h7).mono subset_rfl h6 (by positivity) le_rfl fun z hz =>
      ⟨by linarith [hz.1.2], (by positivity : 0 ≤ K₁ * Real.exp (-κ / 2 * |z.im|)).trans
        (h7 _ hz.2)⟩
  · have hD : 0 < N.delay j := (by positivity : 0 < μ * (d + 2)).trans (N.lt_delay j)
    have hξz (z : ℂ) (hzU : z.re ∈ Ioo (-N.delay j / r) (ℓ - 2 * μ)) (hz0 : 0 < z.re) :
        ξ j (r * z.im, -r * z.re) = X (z + μ / r) := by
      have h6 : r * z.re ≤ z.re := mul_le_of_le_one_left hz0.le hr.2
      rw [hξX _ _ ⟨by linarith [hzU.2], (hneg z hz0).le⟩]
      congr 1
      have h7 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
      field_simp
      apply Complex.ext
      · simp
        ring
      · simp
    have h6 : (z + μ / r).re = z.re + μ / r := by simp
    have h7 : (z + μ / r).im = z.im := by simp
    have h8 : (z + μ / r).re ∈ Ioo 0 ℓ := by
      have h8 : μ / r ≤ 2 * μ := (div_le_iff₀ hr0).2 hrμ
      rw [h6]
      exact ⟨by positivity, by linarith [hzU.2]⟩
    have h9 : μ - r * (z + μ / r).re = -r * z.re := by
      rw [h6]
      field_simp
      ring
    have hO₁ : IsOpen {z : ℂ | z.re ∈ Ioo 0 ℓ} := isOpen_Ioo.preimage continuous_re
    have h10 : r * z.re ≤ z.re := mul_le_of_le_one_left hz0.le hr.2
    obtain ⟨h11, h12⟩ := pageMap_edge N hμ j hG₀
      ((hX.contDiffAt (hO₁.mem_nhds h8)).differentiableAt (by simp))
      ((hE₀.contDiffAt (hO₁.mem_nhds h8)).differentiableAt (by simp)) (hXδ _ h8) rfl
      (h9 ▸ ⟨by linarith [hzU.2], hneg z hz0⟩) hD
    obtain ⟨h13, h14⟩ := (hz z hzU).2.2.1 hz0
    have h15 : (r * z.im, N.line j (ξ j (r * z.im, -r * z.re), -r * z.re)) =
        F.pageMap (narrowPoint ε μ (G₀ (z + μ / r, 0))) :=
      (h11.trans (by rw [h7, h9, hξz z hzU hz0])).symm
    refine ⟨h15, ?_, fun y => (h12 y).trans (Eq.trans ?_ ((hE'' z hzU y).symm.trans (congrArg
      (fun p => (tangentVector N.frame p (E' z y) : ℝ × EuclideanSpace ℝ (Fin 3))) h15)))⟩
    · refine ContinuousLinearMap.ext fun b => (hterm _ h8).1 ?_
      have h16 : ∀ᶠ x in 𝓝 z, x.re ∈ Ioo (-N.delay j / r) (ℓ - 2 * μ) ∧ 0 < x.re :=
        (hO.inter (isOpen_Ioi.preimage continuous_re)).mem_nhds ⟨hzU, hz0⟩
      have h17 : J =ᶠ[𝓝 (z, ξ j (r * z.im, -r * z.re))] J₁ := by
        filter_upwards [hJ.isOpen.mem_nhds (hξW _ _ (hzt z hzU)),
          (isOpen_lt continuous_const (g := fun x : ℂ × ℂ => x.1.re) (by fun_prop)).mem_nhds hz0]
          with x hx hx0
        have h18 := (hneg x.1 hx0).le
        have h19 : N.turn j (x.2, -r * x.1.re) = ν j (x.2, 0) := by
          refine (if_pos (h18.trans_lt hμ)).trans (hν1 _ _ (hWn _ hx).1 ?_)
          exact (div_nonpos_of_nonpos_of_nonneg h18 hμ.le).trans (by norm_num)
        refine ContinuousLinearMap.ext fun a => ?_
        rw [hJx x hx, hJ₁, hU, if_pos h18, h19]
        exact lineTurn_div hr0.ne' _ _
      refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L (Q z b)) h13.symm).trans
        ((hnorm z hzU 0 b).2.2.2.2.trans ((term_comp_add h17 (fun x => ?_)
          (h16.mono fun x hx => hξz x hx.1 hx.2) (h16.mono fun x hx => ((hz x hx.1).2.2.1 hx.2).1)
            b).trans ((hterm _ h8).2 b).2.2.2.symm))
      exact ContinuousLinearMap.ext fun a => by simp [hJ₁]
    · beta_reduce at h13
      rw [h13]
      exact congrArg₂ (fun (u : ℂ) (t : ℝ) => ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (u, t)
        (E₀ (z + μ / r) y, (0 : ℝ))) : ℝ × EuclideanSpace ℝ (Fin 3))) (hξz z hzU hz0).symm h9
  · obtain ⟨h6, h7, h8⟩ := (hz z hzU).2.1 hz0
    have h9 : K₁ / μ ≤ (4 * K₁ + 1 + |Real.log (H.stretch (d + 1) ^ 2 / k)|) / μ := by
      gcongr
      linarith [abs_nonneg (Real.log (H.stretch (d + 1) ^ 2 / k))]
    exact ⟨h6, h7.trans h9, h8.trans h9⟩
  · obtain ⟨h6, h7, h8, h9⟩ := (hz z hzU).2.2.2 hzD
    have h10 : ξ j (r * z.im, -r * z.re) = 0 := (hN.isGuide j).curve_eq_zero _ _
      ⟨by linarith [(lt_div_iff₀ hr0).1 hzD], (hzt z hzU).2⟩
    refine ⟨h6, h7, h8, fun b => ⟨(h9 b).1, (h9 b).2.1, (hE'' z hzU b).trans ?_⟩⟩
    exact congrArg₂ (fun y u : ℂ => ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (y, -r * z.re)
      (u, (0 : ℝ))) : ℝ × EuclideanSpace ℝ (Fin 3))) h10 (h9 b).2.2

end SeibergWitten.HeegaardPlug
