/-
The product of the classes of the two diagonals of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.SmoothingsNear
import Canon.Lemmas.Skein.Punctured.LineProduct
import Canon.Lemmas.Skein.Punctured.SquareLoop
import Canon.Lemmas.Skein.Punctured.NoWallSystem
import Canon.Lemmas.Skein.Punctured.Independent
import Canon.Lemmas.Skein.Punctured.Diagonals
import Canon.Lemmas.Skein.Punctured.RoundDiamond
import Canon.Lemmas.Skein.Punctured.RoundShadow
import Canon.Lemmas.Skein.Punctured.CrossArcs
import Canon.Lemmas.Skein.Punctured.CellState
import Canon.Lemmas.Skein.Punctured.QuarterTurn

/-!
# The product of the classes of the two diagonals

The curves of slopes `(1, -1)` and `(1, 1)` of the once-punctured torus cross twice.  Resolving
the two crossings of the product of their classes gives four states without crossings.  One of
them lies in a cell and is a multiple of the unit; one of them runs once round the puncture, and
its coefficient is a unit; the other two are multiples of monomials.

## Main results

* `Skein.Punctured.exists_typed_smoothings`: one resolution step, with its two states sorted by
  the corners in which their arcs lie.
* `Skein.Punctured.exists_isStd_slopeClass_mul_slopeClass_two`: the product of the classes of
  the two diagonals.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- One resolution step with its two states sorted by the corners in which their arcs
lie: the arcs of the first state lie in the corners with `σ a b ≤ 0`, those of the second are
corner arcs of the corners `(d₁, σ d₂)` and `(-d₁, -σ d₂)`. -/
theorem exists_typed_smoothings {n : ℕ} {c : Fin n → ℝ → Surface.puncturedTorus × ℝ}
    (hc : Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) c)
    (hreg : Fibred.IsRegularOver (thickenedOrientation o')
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) c univ)
    {b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
    (hL : (L : Set (Surface.puncturedTorus × ℝ)) = bandSet b)
    {X d₁ d₂ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hXl : ∀ z ∈ Metric.ball X ρ, z ∉ lattice)
    (hd : d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0)
    (hX : proj X ∈ Fibred.crossingSet
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) c)
    (hcross : ∀ z ∈ Metric.ball X ρ, (proj z ∈ shadowSet c ↔
      (∃ t : ℝ, z = X + t • d₁) ∨ ∃ t : ℝ, z = X + t • d₂))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (G E Y₁ Y₂ : Set (ℝ × ℝ)) (t₁ t₁' t₂ t₂' : ℝ) (nₑ : ℕ)
      (bₑ : Fin nₑ → ℝ × ℝ → Surface.puncturedTorus × ℝ) (nₚ : ℕ)
      (bₚ : Fin nₚ → ℝ × ℝ → Surface.puncturedTorus × ℝ)
      (Lₑ Lₚ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ))
      (uₑ uₚ : Rˣ),
      G ⊆ Metric.ball X ρ ∧ X ∈ G ∧
      IsResolved o' c X ρ bₑ Lₑ ∧ IsResolved o' c X ρ bₚ Lₚ ∧
      SkeinModule.mk (thickenedOrientation o') R A L =
        (uₑ : R) • SkeinModule.mk (thickenedOrientation o') R A Lₑ +
          (uₚ : R) • SkeinModule.mk (thickenedOrientation o') R A Lₚ ∧
      shadowSet (fun i s => bₑ i (s, 0)) = (shadowSet c \ proj '' G) ∪ proj '' E ∧
      shadowSet (fun i s => bₚ i (s, 0)) = (shadowSet c \ proj '' G) ∪ proj '' (Y₁ ∪ Y₂) ∧
      (∀ z ∈ E, z ∈ Metric.ball X ρ ∧ z ≠ X ∧
        ∃ a b : ℝ, z = X + a • d₁ + b • d₂ ∧ σ * (a * b) ≤ 0) ∧
      IsCornerArc X d₁ (σ • d₂) ρ G Y₁ t₁ t₁' ∧ IsCornerArc X (-d₁) (-(σ • d₂)) ρ G Y₂ t₂ t₂' := by
  obtain ⟨g, hcont, hinj, h0, hball, hgx, n₀, b₀, n₁, b₁, L₀, L₁, hr₀, hr₁, hmk, hs₀, hs₁⟩ :=
    exists_smoothings_near o' R A hc hreg hb hbc hL hρ hρ' hXl hX hcross
  obtain ⟨Ae, Ap, Y₁, Y₂, t₁, t₁', t₂, t₂', hA, hAe, hAp, hY₁, hY₂⟩ :=
    exists_arcs_of_cross hd hcont hinj h0 hball hgx hσ
  have h3 : (0, 0) ∈ sqBox 3 := by simp [sqBox]
  have h34 : sqBox 3 ⊆ sqBox 4 := fun q hq => ⟨hq.1.trans (by norm_num), hq.2.trans (by norm_num)⟩
  have hG : g '' sqBox 3 ⊆ Metric.ball X ρ := by
    rintro _ ⟨q, hq, rfl⟩
    exact hball q (h34 hq)
  have hXG : X ∈ g '' sqBox 3 := ⟨(0, 0), h3, h0⟩
  have hE : ∀ z ∈ g '' (Ae ∩ sqBox 3), z ∈ Metric.ball X ρ ∧ z ≠ X ∧
      ∃ a b : ℝ, z = X + a • d₁ + b • d₂ ∧ σ * (a * b) ≤ 0 := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := hz
    exact ⟨hball q (h34 hq.2), hAe _ ⟨q, hq, rfl⟩⟩
  rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, Y₁, Y₂, t₁, t₁', t₂, t₂', n₀, b₀, n₁, b₁, L₀, L₁, A, A⁻¹, hG, hXG, hr₀, hr₁,
      hmk, hs₀, by rw [hs₁, hAp], hE, hY₁, hY₂⟩
  · refine ⟨_, _, Y₁, Y₂, t₁, t₁', t₂, t₂', n₁, b₁, n₀, b₀, L₁, L₀, A⁻¹, A, hG, hXG, hr₁, hr₀,
      ?_, hs₁, by rw [hs₀, hAp], hE, hY₁, hY₂⟩
    rw [hmk, add_comm]

/-- The class of the loop round the puncture is not a torsion element. -/
theorem eq_one_of_smul_punctureClass {r : R}
    (h : punctureClass o' R A = r • punctureClass o' R A) : r = 1 := by
  have hli := linearIndependent_mono o' R A
  have hm : mono o' R A (1, none) = punctureClass o' R A := by
    simp [mono, slopeBasis]
  have h0 : Finsupp.linearCombination R (mono o' R A) (Finsupp.single (1, none) (1 - r)) = 0 := by
    rw [Finsupp.linearCombination_single, hm, sub_smul, one_smul, ← h, sub_self]
  have h1 := linearIndependent_iff.1 hli _ h0
  rw [Finsupp.single_eq_zero] at h1
  exact (sub_eq_zero.1 h1).symm

variable {o'}

/-- The shadow of the cores of a system of lifted curves. -/
theorem pSet_eq_shadowSet {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ}
    {b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ}
    (h : ∀ i s, proj (γ i s) = (b i (s, 0)).1) :
    pSet γ = shadowSet fun i s => b i (s, 0) := by
  ext y
  simp only [pSet, shadowSet, mem_iUnion, mem_range, Set.mem_ofPred_eq, h]

/-- After two resolution steps the two crossings of the diagonals are gone. -/
theorem crossingSet_eq_empty_of_isResolved {c : Fin 2 → ℝ → Surface.puncturedTorus × ℝ}
    {y₁ y₂ : Surface.puncturedTorus}
    (hcr : Fibred.crossingSet
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) c ⊆ {y₁, y₂})
    {X X' : ℝ × ℝ} {ρ ρ' : ℝ} {n' : ℕ} {b' : Fin n' → ℝ × ℝ → Surface.puncturedTorus × ℝ}
    {L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
    (hr : IsResolved o' c X ρ b' L') {n'' : ℕ}
    {b'' : Fin n'' → ℝ × ℝ → Surface.puncturedTorus × ℝ}
    {L'' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
    (hr' : IsResolved o' (fun i s => b' i (s, 0)) X' ρ' b'' L'') :
    Fibred.crossingSet (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
      (fun i s => b'' i (s, 0)) = ∅ := by
  have hE2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    simp
  have h2 : (Fibred.crossingSet
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) c).ncard ≤ 2 :=
    (Set.ncard_le_ncard hcr (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  have h1 := hr.ncard_lt
  have h0 := hr'.ncard_lt
  have hfin := Fibred.IsRegularOver.finite_crossingSet (Fibred.isFibred_fst hE2 o')
    (Fibred.isCoreSystem_of_isBandFamily hr'.isBandFamily) hr'.isRegularOver
  exact (Set.ncard_eq_zero hfin).1 (by omega)

variable (o')

/-- The second resolution step, at the corner `(0, 1/2)`, of a state of the first step at the
corner `(1/2, 0)`. -/
theorem exists_typed_smoothings_top {c : Fin 2 → ℝ → Surface.puncturedTorus × ℝ}
    (hc : Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) c)
    (h₀ : ∀ s : ℝ, (c 0 s).1 = proj (s, 1 / 2 - s))
    (h₁ : ∀ s : ℝ, (c 1 s).1 = proj (s, 1 / 2 + s))
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → Surface.puncturedTorus × ℝ}
    {L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
    (hr : IsResolved o' c (1 / 2, 0) (1 / 8) b' L') {G₁ F : Set (ℝ × ℝ)}
    (hG₁ : G₁ ⊆ Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8))
    (hF : F ⊆ Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8))
    (hs : shadowSet (fun i s => b' i (s, 0)) = (proj '' dia \ proj '' G₁) ∪ proj '' F) :
    ∃ (G E Y₁ Y₂ : Set (ℝ × ℝ)) (t₁ t₁' t₂ t₂' : ℝ) (nₑ : ℕ)
      (bₑ : Fin nₑ → ℝ × ℝ → Surface.puncturedTorus × ℝ) (nₚ : ℕ)
      (bₚ : Fin nₚ → ℝ × ℝ → Surface.puncturedTorus × ℝ)
      (Lₑ Lₚ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ))
      (uₑ uₚ : Rˣ),
      G ⊆ Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) (1 / 8) ∧ ((0 : ℝ), (1 / 2 : ℝ)) ∈ G ∧
      IsResolved o' (fun i s => b' i (s, 0)) (0, 1 / 2) (1 / 8) bₑ Lₑ ∧
      IsResolved o' (fun i s => b' i (s, 0)) (0, 1 / 2) (1 / 8) bₚ Lₚ ∧
      SkeinModule.mk (thickenedOrientation o') R A L' =
        (uₑ : R) • SkeinModule.mk (thickenedOrientation o') R A Lₑ +
          (uₚ : R) • SkeinModule.mk (thickenedOrientation o') R A Lₚ ∧
      shadowSet (fun i s => bₑ i (s, 0)) =
        (shadowSet (fun i s => b' i (s, 0)) \ proj '' G) ∪ proj '' E ∧
      shadowSet (fun i s => bₚ i (s, 0)) =
        (shadowSet (fun i s => b' i (s, 0)) \ proj '' G) ∪ proj '' (Y₁ ∪ Y₂) ∧
      (∀ z ∈ E, z ∈ Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) (1 / 8) ∧ z ≠ (0, 1 / 2) ∧
        ∃ a b : ℝ, z = (0, 1 / 2) + a • ((1 : ℝ), (-1 : ℝ)) + b • ((1 : ℝ), (1 : ℝ)) ∧
          (-1 : ℝ) * (a * b) ≤ 0) ∧
      IsCornerArc (0, 1 / 2) (1, -1) (-1, -1) (1 / 8) G Y₁ t₁ t₁' ∧
      IsCornerArc (0, 1 / 2) (-1, 1) (1, 1) (1 / 8) G Y₂ t₂ t₂' := by
  have hc' := Fibred.isCoreSystem_of_isBandFamily hr.isBandFamily
  have hoff : ∀ z ∈ Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) (1 / 8),
      proj z ∉ proj '' Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8) := fun z hz h =>
    Set.disjoint_left.1 disjoint_proj_image_ball h ⟨z, hz, rfl⟩
  have hQb : ((0 : ℝ), (1 / 2 : ℝ)) ∈ Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) (1 / 8) :=
    Metric.mem_ball_self (by norm_num)
  have hX : proj (0, 1 / 2) ∈ Fibred.crossingSet
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
      (fun i s => b' i (s, 0)) := by
    have hQ0 : (c 0 0).1 = proj (0, 1 / 2) := by simpa using h₀ 0
    have hQ1 : (c 1 0).1 = proj (0, 1 / 2) := by simpa using h₁ 0
    obtain ⟨i, s, hi⟩ := hr.retain (c 0 0) ⟨0, 0, rfl⟩ (by rw [hQ0]; exact hoff _ hQb)
    obtain ⟨j, s', hj⟩ := hr.retain (c 1 0) ⟨1, 0, rfl⟩ (by rw [hQ1]; exact hoff _ hQb)
    refine ⟨i, j, s, s', by simp only [hi, hQ0], by simp only [hj, hQ1], fun hh => ?_⟩
    have h := hc'.apply_eq_apply_iff.2 hh
    simp only [hi, hj] at h
    exact absurd (hc.apply_eq_apply_iff.1 h).1 (by decide)
  have hcross : ∀ z ∈ Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) (1 / 8),
      (proj z ∈ shadowSet (fun i s => b' i (s, 0)) ↔
        (∃ t : ℝ, z = (0, 1 / 2) + t • ((1 : ℝ), (-1 : ℝ))) ∨
          ∃ t : ℝ, z = (0, 1 / 2) + t • ((1 : ℝ), (1 : ℝ))) := by
    intro z hz
    rw [hs]
    constructor
    · rintro (⟨hd, -⟩ | hF')
      · exact (proj_mem_image_dia_iff_top hz).1 hd
      · exact absurd (Set.image_mono hF hF') (hoff z hz)
    · intro h
      exact Or.inl ⟨(proj_mem_image_dia_iff_top hz).2 h,
        fun hG => hoff z hz (Set.image_mono hG₁ hG)⟩
  obtain ⟨G, E, Y₁, Y₂, t₁, t₁', t₂, t₂', nₑ, bₑ, nₚ, bₚ, Lₑ, Lₚ, uₑ, uₚ, hG, hQG, hrₑ, hrₚ, hmk,
    hsₑ, hsₚ, hE, hY₁, hY₂⟩ := exists_typed_smoothings o' R A hc' hr.isRegularOver hr.isBandFamily
      (fun _ _ => rfl) hr.coe_eq (X := (0, 1 / 2)) (d₁ := (1, -1)) (d₂ := (1, 1)) (ρ := 1 / 8)
      (by norm_num) (by norm_num) (fun z hz => notMem_lattice_of_mem_ball (Or.inr hz))
      (by norm_num) hX hcross (σ := -1) (Or.inr rfl)
  refine ⟨G, E, Y₁, Y₂, t₁, t₁', t₂, t₂', nₑ, bₑ, nₚ, bₚ, Lₑ, Lₚ, uₑ, uₚ, hG, hQG, hrₑ, hrₚ, hmk,
    hsₑ, hsₚ, hE, ?_, ?_⟩
  · simpa using hY₁
  · simpa using hY₂

/-- The class of a state without crossings, as a multiple of the class of a system of lifted
curves with the same shadow. -/
theorem exists_pSet_eq_shadowSet {n : ℕ} {b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
    (hL : (L : Set (Surface.puncturedTorus × ℝ)) = bandSet b)
    (hreg : Fibred.IsRegularOver (thickenedOrientation o')
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
      (fun i s => b i (s, 0)) univ)
    (h0 : Fibred.crossingSet (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
      (fun i s => b i (s, 0)) = ∅) :
    ∃ γ : Fin n → ℝ → ℝ × ℝ, IsPMulti γ ∧ pSet γ = shadowSet (fun i s => b i (s, 0)) ∧
      ∃ r s : R, SkeinModule.mk (thickenedOrientation o') R A L = r • pClass o' R A γ ∧
        pClass o' R A γ = s • SkeinModule.mk (thickenedOrientation o') R A L := by
  obtain ⟨γ, hγ, hproj, r, s, h1, h2⟩ :=
    exists_isPMulti_smul_pClass_of_isBandFamily o' R A hb hL hreg h0
  exact ⟨γ, hγ, pSet_eq_shadowSet hproj, r, s, h1, h2⟩

/-- **The product of the classes of the two diagonals**: it is a combination of the unit, of
the class of the loop round the puncture with a unit coefficient, and of two multiples of
monomials. -/
theorem exists_isStd_slopeClass_mul_slopeClass_two :
    ∃ (n : ℕ) (r : R) (s : Rˣ) (y₃ y₄ : SkeinAlgebra o' R A),
      IsStd o' R A n y₃ ∧ IsStd o' R A n y₄ ∧
      slopeClass o' R A (1, -1) * slopeClass o' R A (1, 1) =
        r • (1 : SkeinAlgebra o' R A) + (s : R) • punctureClass o' R A + y₃ + y₄ := by
  obtain ⟨c, b, L, hc, hreg, hb, hbc, hL, h₀, h₁, hmk⟩ := exists_link_diagonals o' R A
  have hsh : shadowSet c = proj '' dia := shadowSet_eq_proj_image_dia h₀ h₁
  have hcr := (crossingSet_fst_diagonals h₀ h₁).subset
  have hPc : proj (1 / 2, 0) ∈ Fibred.crossingSet
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) c := by
    rw [crossingSet_fst_diagonals h₀ h₁]
    exact Set.mem_insert _ _
  -- the first step, at the corner `(1/2, 0)`
  obtain ⟨G₁, E₁, Y₁, Y₂, t₁, t₁', t₂, t₂', nₑ, bₑ, nₚ, bₚ, Lₑ, Lₚ, uₑ, uₚ, hG₁, hPG, hrₑ, hrₚ,
    hmk₁, hsₑ, hsₚ, hE₁, hY₁, hY₂⟩ := exists_typed_smoothings o' R A hc hreg hb hbc hL
      (X := (1 / 2, 0)) (d₁ := (1, -1)) (d₂ := (1, 1)) (ρ := 1 / 8)
      (by norm_num) (by norm_num) (fun z hz => notMem_lattice_of_mem_ball (Or.inl hz))
      (by norm_num) hPc (fun z hz => by rw [hsh]; exact proj_mem_image_dia_iff_right hz)
      (σ := 1) (Or.inl rfl)
  replace hY₁ : IsCornerArc (1 / 2, 0) (1, -1) (1, 1) (1 / 8) G₁ Y₁ t₁ t₁' := by simpa using hY₁
  replace hY₂ : IsCornerArc (1 / 2, 0) (-1, 1) (-1, -1) (1 / 8) G₁ Y₂ t₂ t₂' := by
    simpa using hY₂
  rw [hsh] at hsₑ hsₚ
  have hE₁b : E₁ ⊆ Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8) := fun z hz => (hE₁ z hz).1
  have hYb : Y₁ ∪ Y₂ ⊆ Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8) :=
    Set.union_subset hY₁.subset_ball hY₂.subset_ball
  -- the second step, at the corner `(0, 1/2)`, for the two states
  obtain ⟨G₂, E₂, -, -, -, -, -, -, nₑₑ, bₑₑ, nₑₚ, bₑₚ, Lₑₑ, Lₑₚ, uₑₑ, uₑₚ, -, hQG₂, hrₑₑ, hrₑₚ,
    hmkₑ, hsₑₑ, -, hE₂, -, -⟩ := exists_typed_smoothings_top o' R A hc h₀ h₁ hrₑ hG₁ hE₁b hsₑ
  obtain ⟨G₃, -, Y₃, Y₄, t₃, t₃', t₄, t₄', nₚₑ, bₚₑ, nₚₚ, bₚₚ, Lₚₑ, Lₚₚ, uₚₑ, uₚₚ, hG₃, -, hrₚₑ,
    hrₚₚ, hmkₚ, -, hsₚₚ, -, hY₃, hY₄⟩ :=
    exists_typed_smoothings_top o' R A hc h₀ h₁ hrₚ hG₁ hYb hsₚ
  rw [hsₑ] at hsₑₑ
  rw [hsₚ] at hsₚₚ
  -- the four states have no crossings
  obtain ⟨γₑₑ, hγₑₑ, hpₑₑ, rₑₑ, -, hclₑₑ, -⟩ := exists_pSet_eq_shadowSet o' R A hrₑₑ.isBandFamily
    hrₑₑ.coe_eq hrₑₑ.isRegularOver (crossingSet_eq_empty_of_isResolved hcr hrₑ hrₑₑ)
  obtain ⟨γₑₚ, hγₑₚ, -, rₑₚ, -, hclₑₚ, -⟩ := exists_pSet_eq_shadowSet o' R A hrₑₚ.isBandFamily
    hrₑₚ.coe_eq hrₑₚ.isRegularOver (crossingSet_eq_empty_of_isResolved hcr hrₑ hrₑₚ)
  obtain ⟨γₚₑ, hγₚₑ, -, rₚₑ, -, hclₚₑ, -⟩ := exists_pSet_eq_shadowSet o' R A hrₚₑ.isBandFamily
    hrₚₑ.coe_eq hrₚₑ.isRegularOver (crossingSet_eq_empty_of_isResolved hcr hrₚ hrₚₑ)
  obtain ⟨γₚₚ, hγₚₚ, hpₚₚ, rₚₚ, sₚₚ, hclₚₚ, hclₚₚ'⟩ := exists_pSet_eq_shadowSet o' R A
    hrₚₚ.isBandFamily hrₚₚ.coe_eq hrₚₚ.isRegularOver
    (crossingSet_eq_empty_of_isResolved hcr hrₚ hrₚₚ)
  -- the state inside the cell is a multiple of the unit
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (pClass_mem_span_one_of_no_wall o' R A hγₑₑ
    (not_isWall_of_square_state hγₑₑ hPG hQG₂ hE₁ hE₂ (hpₑₑ.trans hsₑₑ)))
  -- the state round the puncture is the loop round the puncture
  obtain ⟨hcomp, hconn, hsq, hlat, hround⟩ := roundSet_facts o' R A hY₁ hY₂ hY₃ hY₄
  obtain ⟨c₀, w, hc₀, hrange, hcl₀⟩ := exists_isPLoop_range_eq_of_pSet_eq o' R A hγₚₚ hcomp hconn
    hsq hlat ((hpₚₚ.trans hsₚₚ).trans (proj_image_roundSet hG₁ hG₃ hY₁ hY₂ hY₃ hY₄).symm)
  have hpun : pClass o' R A γₚₚ = punctureClass o' R A := hcl₀.trans (hround c₀ w hc₀ hrange)
  rw [hpun] at hclₚₚ hclₚₚ'
  have hunit : sₚₚ * rₚₚ = 1 := by
    refine eq_one_of_smul_punctureClass o' R A ?_
    rw [← smul_smul, ← hclₚₚ]
    exact hclₚₚ'
  obtain ⟨v, rfl⟩ : IsUnit rₚₚ := IsUnit.of_mul_eq_one _ (by rwa [mul_comm] at hunit)
  refine ⟨max nₑₚ nₚₑ, (uₑ : R) * (uₑₑ * (rₑₑ * a)), uₚ * (uₚₚ * v),
    ((uₑ : R) * (uₑₚ * rₑₚ)) • pClass o' R A γₑₚ, ((uₚ : R) * (uₚₑ * rₚₑ)) • pClass o' R A γₚₑ,
    ((isStd_pClass o' R A hγₑₚ).mono (le_max_left _ _)).smul _,
    ((isStd_pClass o' R A hγₚₑ).mono (le_max_right _ _)).smul _, ?_⟩
  rw [← hmk, hmk₁, hmkₑ, hmkₚ, hclₑₑ, hclₑₚ, hclₚₑ, hclₚₚ, ← ha]
  simp only [smul_add, smul_smul, Units.val_mul]
  abel

/-- **The product of the classes of the two diagonals, in the other order.** -/
theorem exists_isStd_slopeClass_mul_slopeClass_two' :
    ∃ (n : ℕ) (r : R) (s : Rˣ) (y₃ y₄ : SkeinAlgebra o' R A),
      IsStd o' R A n y₃ ∧ IsStd o' R A n y₄ ∧
      slopeClass o' R A (1, 1) * slopeClass o' R A (1, -1) =
        r • (1 : SkeinAlgebra o' R A) + (s : R) • punctureClass o' R A + y₃ + y₄ :=
  exists_isStd_slopeClass_mul_slopeClass_two'_of o' R A
    (exists_isStd_slopeClass_mul_slopeClass_two o' R A)

end Skein.Punctured
