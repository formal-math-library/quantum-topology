/-
The classes of the resolutions in all small chart balls of two straight top ends.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Straight

/-!
# Resolutions in small chart balls

For two straight top ends with polar data the chart balls depend on one small inverse speed.  The
class of a resolution in these balls does not depend on it, and stays when the link, the ends and
the heights move.  A full turn of the upper angle is the twist of the balls.

## Main definitions and statements

* `Skein.RogerYang.Quantum.sideBall`: the chart ball of two straight ends.
* `Skein.RogerYang.Quantum.ResolvesTo`: the class of a resolution in all small balls.
* `IsTopPair.exists_resolvesTo`, `IsTopPair.eventually_exists_isAxisTriple`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {v : Sbar} {χ : OpenPartialHomeomorph Sbar ℂ} {σ r δ : ℝ} {n m : ℕ}
  {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ} {a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ} {j₁ j₂ : Fin m}
  {e₁ e₂ : Bool} {θ₁ A₁ m₁ w₁ θ₂ A₂ m₂ w₂ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}

/-- The chart ball of two straight ends with the polar data `θ₁, A₁` and `θ₂, A₂`, for the inverse
speed `γ`. -/
def sideBall (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (r θ₁ A₁ θ₂ A₂ : ℝ) (H : ℝ → ℝ)
    (γ : ℝ) : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ :=
  chartBall φ₀ (blend (γ * A₂ / r) (γ * A₁ / r)) (blend θ₂ θ₁) H

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
theorem pairBall_eq (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (γ u : ℝ) :
    pairBall φ₀ r θ₁ A₁ θ₂ A₂ H γ u = sideBall φ₀ r (θ₁ u) (A₁ u) (θ₂ u) (A₂ u) (H u) γ :=
  rfl

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- One full number of turns of both angles does not change the ball. -/
theorem sideBall_add_turns (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (θ₁ A₁ θ₂ A₂ : ℝ)
    (H : ℝ → ℝ) (γ : ℝ) (k : ℤ) :
    sideBall φ₀ r (θ₁ + k * (2 * Real.pi)) A₁ (θ₂ + k * (2 * Real.pi)) A₂ H γ =
      sideBall φ₀ r θ₁ A₁ θ₂ A₂ H γ := by
  rw [sideBall, sideBall, show blend (θ₂ + k * (2 * Real.pi)) (θ₁ + k * (2 * Real.pi)) =
    fun z => blend θ₂ θ₁ z + k * (2 * Real.pi) from funext fun z => by simp only [blend]; ring]
  exact chartBall_add_two_pi φ₀ _ _ _ k

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- Full turns of the upper angle are the twists of the ball. -/
theorem sideBall_comp_twist (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (θ₁ A₁ θ₂ A₂ : ℝ)
    (H : ℝ → ℝ) (γ : ℝ) (k : ℤ) :
    sideBall φ₀ r θ₁ A₁ θ₂ A₂ H γ ∘ twist k =
      sideBall φ₀ r (θ₁ + k * (2 * Real.pi)) A₁ θ₂ A₂ H γ := by
  rw [sideBall, sideBall, chartBall_comp_twist, mul_comm (2 * Real.pi) (k : ℝ)]

theorem turnDir_add_turns (σ r θ : ℝ) (k : ℤ) :
    turnDir σ r (θ + k * (2 * Real.pi)) = turnDir σ r θ := by
  simp [turnDir, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The angles of a moving top pair may be changed by full turns. -/
theorem IsTopPair.add_turns [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
    (h : IsTopPair V χ σ r δ c a j₁ j₂ e₁ e₂ θ₁ A₁ m₁ w₁ θ₂ A₂ m₂ w₂) (k₁ k₂ : ℤ) :
    IsTopPair V χ σ r δ c a j₁ j₂ e₁ e₂ (fun u => θ₁ u + k₁ * (2 * Real.pi)) A₁ m₁ w₁
      (fun u => θ₂ u + k₂ * (2 * Real.pi)) A₂ m₂ w₂ where
  deformation := h.deformation
  isLinkParam := h.isLinkParam
  ne := h.ne
  contDiff_upper := ⟨h.contDiff_upper.1.add contDiff_const, h.contDiff_upper.2⟩
  contDiff_lower := ⟨h.contDiff_lower.1.add contDiff_const, h.contDiff_lower.2⟩
  speed_pos := h.speed_pos
  upper u hu := by simpa only [turnDir_add_turns] using h.upper u hu
  lower u hu := by simpa only [turnDir_add_turns] using h.lower u hu

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- In all small enough balls `B γ` the resolution of `S` on the side `e` has the class `K`. -/
def ResolvesTo (B : ℝ → EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (S : Set (Sbar × ℝ)) (e : ℝ)
    (K : LinkClass V) : Prop :=
  ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∃ L : Link V,
    L.1 = (S \ B γ '' standardBall) ∪ B γ '' (punctureResolution e ∩ standardBall) ∧
      LinkClass.mk L = K

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
theorem ResolvesTo.unique [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    {B : ℝ → EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {S : Set (Sbar × ℝ)} {e : ℝ}
    {K K' : LinkClass V} (h : ResolvesTo B S e K) (h' : ResolvesTo B S e K') : K = K' := by
  obtain ⟨γ, ⟨L, hL, rfl⟩, L', hL', rfl⟩ := (h.and h').exists
  rw [Subtype.ext (hL.trans hL'.symm)]

/-- **The classes of the resolutions along a moving top pair.**  In all small balls the class of a
resolution is one and the same at the two extreme times. -/
theorem IsTopPair.exists_resolvesTo
    (h : IsTopPair V χ σ r δ c a j₁ j₂ e₁ e₂ θ₁ A₁ m₁ w₁ θ₂ A₂ m₂ w₂)
    (hH : IsPairHeights v a j₁ j₂ e₁ e₂ m₁ w₁ m₂ w₂ H) (hb : IsBaseBall o χ σ r φ₀)
    (hχ : IsEndChart V χ v) (hv : v ∈ V) {e : ℝ} (he : |e| = 1) :
    ∃ K : LinkClass V, ∀ u ∈ ({0, 1} : Set ℝ),
      ResolvesTo (sideBall φ₀ r (θ₁ u) (A₁ u) (θ₂ u) (A₂ u) (H u))
        (bandSystemSet (c u) (a u)) e K := by
  obtain ⟨γ₀, hγ₀, hfam⟩ := h.exists_isStrandFamily hH hb hχ hv
  set τ := Real.smoothTransition
  -- along every speed the classes at the two ends agree
  have hmove : ∀ γ : ℝ → ℝ, ContDiff ℝ ∞ γ → (∀ u, γ u ∈ Ioc 0 γ₀) →
      ∃ L : ℝ → Link V, LinkClass.mk (L 0) = LinkClass.mk (L 1) ∧
        ∀ u ∈ ({0, 1} : Set ℝ), (L u).1 = (bandSystemSet (c u) (a u) \
          sideBall φ₀ r (θ₁ u) (A₁ u) (θ₂ u) (A₂ u) (H u) (γ u) '' standardBall) ∪
          sideBall φ₀ r (θ₁ u) (A₁ u) (θ₂ u) (A₂ u) (H u) (γ u) ''
            (punctureResolution e ∩ standardBall) := by
    intro γ hγ hγm
    obtain ⟨a', hF, hset, -, -⟩ := hfam γ hγ hγm
    choose n' m' c' a'' hP hm' hS using fun u => (hF.isStrandPair u).exists_isLinkParam_join he
    set L : ℝ → Link V := fun u => linkOf (hP u) with hLdef
    refine ⟨L, hF.mk_eq e he L hS, fun u hu => ?_⟩
    have hτu : τ u = u := by rcases hu with rfl | rfl <;> simp [τ]
    change bandSystemSet (c' u) (a'' u) = _
    rw [hS u, hset u]
    simp only [pairBall_eq, τ, hτu]
  obtain ⟨L, -, hL⟩ := hmove (fun _ => γ₀) contDiff_const fun _ => ⟨hγ₀, le_rfl⟩
  refine ⟨LinkClass.mk (L 0), fun u hu => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hγ₀] with γ hγ
  obtain ⟨L₁, h₁, hL₁⟩ := hmove (fun _ => γ) contDiff_const fun _ => hγ
  obtain ⟨L₂, h₂, hL₂⟩ := hmove (fun u => γ₀ + (γ - γ₀) * τ u)
    (contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)) fun u => by
      have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      constructor <;> nlinarith [hγ.1, hγ.2]
  have e0 : L₂ 0 = L 0 := Subtype.ext <| by
    rw [hL₂ 0 (Or.inl rfl), hL 0 (Or.inl rfl)]
    simp [τ]
  have e1 : L₂ 1 = L₁ 1 := Subtype.ext <| by
    rw [hL₂ 1 (Or.inr rfl), hL₁ 1 (Or.inr rfl)]
    simp [τ]
  refine ⟨L₁ u, hL₁ u hu, ?_⟩
  rw [← e0, h₂, e1]
  rcases hu with rfl | rfl
  · exact h₁
  · rfl

/-- **Axis triples of a top pair.**  In every small ball the link and its two resolutions are an
axis triple, with no end of the link above the ball. -/
theorem IsTopPair.eventually_exists_isAxisTriple
    (h : IsTopPair V χ σ r δ c a j₁ j₂ e₁ e₂ θ₁ A₁ m₁ w₁ θ₂ A₂ m₂ w₂)
    (hH : IsPairHeights v a j₁ j₂ e₁ e₂ m₁ w₁ m₂ w₂ H) (hb : IsBaseBall o χ σ r φ₀)
    (hχ : IsEndChart V χ v) (hv : v ∈ V) (Lp : Link V) (hLp : Lp.1 = bandSystemSet (c 0) (a 0))
    {K K' : LinkClass V}
    (hK : ResolvesTo (sideBall φ₀ r (θ₁ 0) (A₁ 0) (θ₂ 0) (A₂ 0) (H 0)) Lp.1 1 K)
    (hK' : ResolvesTo (sideBall φ₀ r (θ₁ 0) (A₁ 0) (θ₂ 0) (A₂ 0) (H 0)) Lp.1 (-1) K') :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∃ X Y : Link V,
      IsAxisTriple o v (sideBall φ₀ r (θ₁ 0) (A₁ 0) (θ₂ 0) (A₂ 0) (H 0) γ) Lp X Y ∧
      IsTop v (sideBall φ₀ r (θ₁ 0) (A₁ 0) (θ₂ 0) (A₂ 0) (H 0) γ) Lp ∧
      LinkClass.mk X = K ∧ LinkClass.mk Y = K' := by
  obtain ⟨γ₀, hγ₀, hfam⟩ := h.exists_isStrandFamily hH hb hχ hv
  filter_upwards [Ioc_mem_nhdsGT hγ₀, hK, hK'] with γ hγ ⟨X, hX, hXK⟩ ⟨Y, hY, hYK⟩
  obtain ⟨a', hF, hset, hball, htop⟩ := hfam (fun _ => γ) contDiff_const fun _ => hγ
  have hball0 := hball 0
  have hinter := (hF.isStrandPair 0).inter_ball
  have htop0 := htop 0 Lp
  rw [hset 0] at hinter
  simp only [pairBall_eq, Real.smoothTransition.zero] at hball0 hinter htop0
  rw [← hLp] at hinter
  have key : ∀ (B C D : Set (Sbar × ℝ)), C ⊆ B → (D \ B ∪ C) ∩ B = C ∧ D \ B = (D \ B ∪ C) \ B :=
    fun B C D hC => by
      constructor <;> ext x <;> have := @hC x <;>
        simp only [mem_inter_iff, mem_union, Set.mem_sdiff] <;> tauto
  have hsub : ∀ e' : ℝ, sideBall φ₀ r (θ₁ 0) (A₁ 0) (θ₂ 0) (A₂ 0) (H 0) γ ''
      (punctureResolution e' ∩ standardBall) ⊆
      sideBall φ₀ r (θ₁ 0) (A₁ 0) (θ₂ 0) (A₂ 0) (H 0) γ '' standardBall := fun e' =>
    image_mono inter_subset_right
  refine ⟨X, Y, ⟨hball0, hinter, ?_, ?_, ?_, ?_⟩, htop0 hLp, hXK, hYK⟩
  · rw [hX]; exact (key _ _ _ (hsub 1)).1
  · rw [hY]; exact (key _ _ _ (hsub (-1))).1
  · rw [hX]; exact (key _ _ _ (hsub 1)).2
  · rw [hY]; exact (key _ _ _ (hsub (-1))).2

end Skein.RogerYang.Quantum
