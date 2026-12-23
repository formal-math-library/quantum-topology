/-
The matrices of the strips inside the ball of a crossing.
-/
import Canon.Lemmas.Skein.FrameSign.BallFrame
import Canon.Lemmas.Skein.RogerYang.Classical.Spinor
import Canon.Lemmas.Skein.RogerYang.Classical.StripTransport
import Canon.Lemmas.Skein.RibbonSurgery.Defs

/-!
# The matrices of the strips inside the ball of a crossing

A ball over the punctured surface lifts to the upper half-plane, so the element and the frames of
a standing strip in the ball depend on its two ends alone: an entry of its matrix is a
determinant of one vector at each end.  Hence the matrices of the six strips of a crossing and of
its two smoothings satisfy the identity between the determinants of four vectors.

## Main definitions and statements

* `Skein.RogerYang.Classical.IsStandingStrip`: a standing strip in the ball from one end datum to
  another one.
* `Skein.RogerYang.Classical.exists_standingVectors`: its matrix from one vector at each end.
* `Skein.RogerYang.Classical.stripMatrix_crossing`: **the relation of a crossing**.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller FundamentalGroup Skein.FrameSign
open Skein.RibbonSurgery (IsStrip portRibbon)

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {U : Type*} [TopologicalSpace U]

/-- The strip `S` is a standing strip of the chart `φ` in the ball, running from the data `a` to
the data `b`: its frames are the standing frames of a curve of data in the ball under which its
core runs. -/
def IsStandingStrip (ι : U → Sbar) (j N : Sbar → EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (e : ℝ) (S : ℝ × ℝ → Sbar × ℝ) (ℓ : ℝ)
    (a b : StandingSpace) : Prop :=
  IsStrip ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.fst ⁻¹' range ι) S ℓ ∧
    ∃ c : ℝ → StandingSpace, ContinuousOn c (Icc 0 ℓ) ∧ c 0 = a ∧ c ℓ = b ∧
      ∀ x ∈ Icc 0 ℓ, (c x).1 ∈ standardBall ∧ (S (x, 0)).1 = (φ (c x).1).1 ∧
        stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S ℓ x =
          standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ e (c x)

/-- The datum at the port `d` of a crossing with the direction of angle `θ`. -/
def portDatum (d : Fin 4) (θ : ℝ) : StandingSpace :=
  (portRibbon d (9 / 4, 0), θ, 0)

variable [IsManifold (𝓡 2) ∞ Sbar] {ι : U → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → U} {Γ : Subgroup SL(2, ℝ)} {σ : Sbar → ℍ}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {e : ℝ}
  (hι : IsOpenEmbedding ι) (hu : IsUniformization Γ p) (hneg : (-1 : SL(2, ℝ)) ∉ Γ)
  (hσ : IsLiftSection ι p σ)
  (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
  (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ)
  (hinj : ∀ q, Function.Injective
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ q))
  (he : e ≠ 0) (hV : ∀ q ∈ standardBall, (φ q).1 ∈ range ι)
include hι hu hσ hφ hV

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A ball over the punctured surface lifts to the upper half-plane. -/
theorem exists_ballLift : ∃ (Φ : C(EuclideanSpace ℝ (Fin 3), ℍ))
    (g : EuclideanSpace ℝ (Fin 3) → SL(2, ℝ)), ∀ q ∈ standardBall,
      ι (p (Φ q)) = (φ q).1 ∧ g q ∈ Γ ∧ Φ q = g q • σ (φ q).1 := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hu.2.1 hu.2.2.1 hu.2.2.2
  let r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    WithLp.toLp 2 fun k => max (-3) (min 3 (q k))
  have hr : Continuous r := by fun_prop
  have hrmem : ∀ q, r q ∈ standardBall := fun q k =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hrid : ∀ q ∈ standardBall, r q = q := fun q hq => by
    ext k
    obtain ⟨h1, h2⟩ := abs_le.1 (hq k)
    simp [r, min_eq_right h2, max_eq_right h1]
  choose f hf using fun q => hV (r q) (hrmem q)
  have hfc : Continuous f := by
    rw [hι.isInducing.continuous_iff]
    exact (continuous_fst.comp (hφ.continuous.comp hr)).congr fun q => (hf q).symm
  obtain ⟨z, hz⟩ := hu.2.1.surjective (f 0)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨f, hfc⟩ 0 z hz
  have hlift : ∀ q ∈ standardBall, ι (p (Φ q)) = (φ q).1 := fun q hq => by
    rw [show p (Φ q) = f q from congrFun hΦ q, hf, hrid q hq]
  have hg : ∀ q, ∃ g : SL(2, ℝ), q ∈ standardBall → g ∈ Γ ∧ Φ q = g • σ (φ q).1 := fun q => by
    by_cases hq : q ∈ standardBall
    · obtain ⟨u, hu'⟩ := hV q hq
      obtain ⟨g, hg, hge⟩ := (hu.2.2.2 (σ (φ q).1) (Φ q)).1 (hι.injective (by
        rw [hlift q hq, ← hu', hσ u]))
      exact ⟨g, fun _ => ⟨hg, hge.symm⟩⟩
    · exact ⟨1, fun h => absurd h hq⟩
  choose g hg using hg
  exact ⟨Φ, g, fun q hq => ⟨hlift q hq, hg q hq⟩⟩

include hneg hτ hinj he

/-- **The matrix of a standing strip in the ball.**  Its entries are determinants of vectors of
the two ends, the vectors of an end changing their signs with a turn of the angle. -/
theorem exists_standingVectors : ∃ (δ : ℤˣ) (X : StandingSpace → Fin 2 → ℝ × ℝ),
    (∀ q θ h i, X (q, θ + 2 * Real.pi, h) i = -X (q, θ, h) i) ∧
    ∀ S ℓ a b, IsStandingStrip ι j N φ e S ℓ a b → ∀ i k,
      stripMatrix ι j N p Γ σ S ℓ i k =
        ((δ : ℤ) : ℝ) * vecDet (X a i) (X (standingFlip b) k) := by
  obtain ⟨Φ, g, hg⟩ := exists_ballLift hι hu hσ hφ hV
  obtain ⟨δ, hδ⟩ := exists_halfTurnSign_standingFrame hτ hφ hinj he
  let A : StandingSpace → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
    (((standingSign ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ e x : ℤˣ) : ℤ)
      : ℝ) • (halfTurn (standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (thickenedParallelization (𝓡 2) j N) φ e x) *
        (((g x.1)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
  refine ⟨δ, fun x i => (A x i 0, A x i 1), fun q θ h i => ?_, ?_⟩
  · simp only [A, standingSign_turn hτ hφ hinj he, standingFrame_turn, Units.val_neg,
      Int.cast_neg, Matrix.smul_apply, smul_eq_mul, neg_mul, Prod.neg_mk]
  intro S ℓ a b hS i k
  obtain ⟨hS, c, hc, rfl, rfl, hx⟩ := hS
  have hℓ : (0 : ℝ) ≤ ℓ := hS.pos.le
  have h0 := hx 0 ⟨le_rfl, hℓ⟩
  have h1 := hx ℓ ⟨hℓ, le_rfl⟩
  -- the element
  let l : C(ℝ, ℍ) := ⟨fun x => Φ (c (projIcc 0 ℓ hℓ x)).1,
    Φ.continuous.comp (continuous_fst.comp (hc.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun x => Subtype.prop _))⟩
  have hl : ∀ x ∈ Icc 0 ℓ, l x = Φ (c x).1 := fun x hx' => by
    simp [l, projIcc_of_mem hℓ hx']
  have hd : stripDeck ι p Γ σ S ℓ = (g (c 0).1)⁻¹ * g (c ℓ).1 := by
    refine stripDeck_eq hι.injective hu hneg hℓ (l := l)
      (fun x hx' => by rw [hl x hx', (hg _ (hx x hx').1).1, (hx x hx').2.1])
      (hg _ h0.1).2.1 (hg _ h1.1).2.1 ?_ ?_
    · rw [hl 0 ⟨le_rfl, hℓ⟩, (hg _ h0.1).2.2, h0.2.1]
    · rw [hl ℓ ⟨hℓ, le_rfl⟩, (hg _ h1.1).2.2, h1.2.1]
  -- the frames
  have hseg : seg (stripFrame ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) S ℓ) 0 ℓ =
      standingSign ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ e (c 0) *
        standingSign ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ e (c ℓ) :=
    (segValue_congr fun x hx' => (hx x (uIcc_of_le hℓ ▸ hx')).2.2).trans
      (seg_standingFrame hτ hφ hinj he (uIcc_of_le hℓ ▸ hc))
  simp only [stripMatrix]
  rw [hseg, hd, h0.2.2, h1.2.2]
  simp only [A, standingFrame_flip hτ hinj he, halfTurn_rot, hδ,
    show (standingFlip (c ℓ)).1 = (c ℓ).1 from rfl, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  generalize halfTurn (standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (thickenedParallelization (𝓡 2) j N) φ e (c 0)) = H₀
  generalize halfTurn (standingFrame ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (thickenedParallelization (𝓡 2) j N) φ e (c ℓ)) = H₁
  generalize standingSign ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ e
    (c 0) = z₀
  generalize standingSign ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ e
    (c ℓ) = z₁
  generalize standingSign ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) φ e
    (standingFlip (c ℓ)) = z₂
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : ℝ) ^ 2 = 1 := fun u => by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, smul_eq_mul, vecDet,
    Units.val_mul, Int.cast_mul]
  ring_nf
  simp only [hsq, mul_one]

/-- **The relation of a crossing.**  The strips from port to port of a crossing and of its two
smoothings have matrices whose products of entries satisfy the relation, for every choice of the
entries at the four ports. -/
theorem stripMatrix_crossing {S₀₂ S₁₃ S₂₁ S₃₀ S₃₂ S₀₁ : ℝ × ℝ → Sbar × ℝ}
    {l₀₂ l₁₃ l₂₁ l₃₀ l₃₂ l₀₁ : ℝ}
    (h₀₂ : IsStandingStrip ι j N φ e S₀₂ l₀₂ (portDatum 0 Real.pi) (portDatum 2 Real.pi))
    (h₁₃ : IsStandingStrip ι j N φ e S₁₃ l₁₃ (portDatum 1 (3 * Real.pi / 2))
      (portDatum 3 (3 * Real.pi / 2)))
    (h₂₁ : IsStandingStrip ι j N φ e S₂₁ l₂₁ (portDatum 2 (2 * Real.pi))
      (portDatum 1 (5 * Real.pi / 2)))
    (h₃₀ : IsStandingStrip ι j N φ e S₃₀ l₃₀ (portDatum 3 (5 * Real.pi / 2))
      (portDatum 0 (2 * Real.pi)))
    (h₃₂ : IsStandingStrip ι j N φ e S₃₂ l₃₂ (portDatum 3 (5 * Real.pi / 2))
      (portDatum 2 (3 * Real.pi)))
    (h₀₁ : IsStandingStrip ι j N φ e S₀₁ l₀₁ (portDatum 0 Real.pi) (portDatum 1 (Real.pi / 2)))
    (i : Fin 4 → Fin 2) :
    stripMatrix ι j N p Γ σ S₀₂ l₀₂ (i 0) (i 2) * stripMatrix ι j N p Γ σ S₁₃ l₁₃ (i 1) (i 3) =
      stripMatrix ι j N p Γ σ S₂₁ l₂₁ (i 2) (i 1) * stripMatrix ι j N p Γ σ S₃₀ l₃₀ (i 3) (i 0) +
      stripMatrix ι j N p Γ σ S₃₂ l₃₂ (i 3) (i 2) *
        stripMatrix ι j N p Γ σ S₀₁ l₀₁ (i 0) (i 1) := by
  obtain ⟨δ, X, hX, hK⟩ := exists_standingVectors hι hu hneg hσ hτ hφ hinj he hV
  have hflip : ∀ d θ, standingFlip (portDatum d θ) = portDatum d (θ + Real.pi) := fun d θ => by
    simp [standingFlip, portDatum]
  have hturn : ∀ d θ θ' k, θ' = θ + 2 * Real.pi → X (portDatum d θ') k = -X (portDatum d θ) k :=
    fun d θ θ' k h => h ▸ hX _ θ 0 k
  rw [hK _ _ _ _ h₀₂, hK _ _ _ _ h₁₃, hK _ _ _ _ h₂₁, hK _ _ _ _ h₃₀, hK _ _ _ _ h₃₂,
    hK _ _ _ _ h₀₁]
  simp only [hflip]
  -- the angles of the four ports are `π`, `3π/2`, `2π` and `5π/2`
  rw [show Real.pi + Real.pi = 2 * Real.pi by ring,
    show 3 * Real.pi / 2 + Real.pi = 5 * Real.pi / 2 by ring,
    show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring,
    hturn 1 (3 * Real.pi / 2) (5 * Real.pi / 2 + Real.pi) _ (by ring),
    hturn 0 Real.pi (2 * Real.pi + Real.pi) _ (by ring),
    hturn 2 (2 * Real.pi) (3 * Real.pi + Real.pi) _ (by ring)]
  have key := vecDet_mul_vecDet (X (portDatum 0 Real.pi) (i 0))
    (X (portDatum 1 (3 * Real.pi / 2)) (i 1)) (X (portDatum 2 (2 * Real.pi)) (i 2))
    (X (portDatum 3 (5 * Real.pi / 2)) (i 3))
  simp only [vecDet, Prod.fst_neg, Prod.snd_neg] at key ⊢
  linear_combination ((δ : ℤ) : ℝ) ^ 2 * key

end Skein.RogerYang.Classical

end
