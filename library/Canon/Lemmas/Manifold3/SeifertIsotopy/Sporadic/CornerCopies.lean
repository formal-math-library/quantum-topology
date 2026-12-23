/-
Corners of a spanning level that are copies of one another or share a crossing.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelAlign
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleEnd
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnedStretch

/-!
# Copies of corners

Corners whose numbers differ by a multiple of the number `α · N` of arcs are one point of the
solid torus, and an arc class between corners is one between their copies. Corners whose numbers
differ by a multiple of `N` lie at one crossing of the knot, and only these, so their feet in a
level agree only then.

## Main results

* `Manifold3.SeifertIsotopy.IsBandGraph.coverMap_bandCorner`
* `Manifold3.SeifertIsotopy.IsBandPushed.IsArcClass.congr`
* `Manifold3.SeifertIsotopy.IsBandGraph.crossing_eq_iff`
* `Manifold3.SeifertIsotopy.IsBandPushed.foot_bandCorner_eq_iff`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {U : Set M}
  {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ} {q t₀ : ℤ} {c c' d d' t ta : ℝ} {η : I}
  {n : ℕ} {τ : ℤ} {θ θ' : ℤ → ℝ} {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}}
  {cc : ZMod n → C(I, {y : M // h y = ta})}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Corners a number of periods apart are copies. -/
theorem IsBandGraph.coverMap_bandCorner (G : IsBandGraph γ a h ta τ θ θ' w P cc)
    (hS : IsStripSide a U Φ ψ δ q t₀) (hta : ta ∈ Icc c' d') {l l' : ℤ} (hl : (n : ℤ) ∣ l' - l) :
    coverMap (ψ (G.bandCorner hta l' : ℝ × ℝ)) = coverMap (ψ (G.bandCorner hta l : ℝ × ℝ)) := by
  obtain ⟨k, hk⟩ := hl
  obtain rfl : l' = l + k * n := by rw [mul_comm k]; omega
  show coverMap (ψ (w (l + k * n) _)) = coverMap (ψ (w l _))
  rw [G.family.period_mul, hS.coverMap_add_int]

namespace IsBandPushed

variable {hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η}

/-- An arc class between corners is one between their copies. -/
theorem IsArcClass.congr {v : ℝ → ℝ × ℝ} {z₀ z₁ x₀ x₁ : ↥(bandDomain (h ∘ a) c' d')}
    {C : Path.Homotopic.Quotient (hp.push z₀) (hp.push z₁)} (hC : hp.IsArcClass v z₀ z₁ C)
    (e₀ : coverMap (ψ (x₀ : ℝ × ℝ)) = coverMap (ψ (z₀ : ℝ × ℝ)))
    (e₁ : coverMap (ψ (x₁ : ℝ × ℝ)) = coverMap (ψ (z₁ : ℝ × ℝ))) :
    hp.IsArcClass v x₀ x₁ (C.cast (hp.push_congr e₀) (hp.push_congr e₁)) := by
  obtain ⟨za, zb, W, K, K', hW, ⟨z', Y, he, h1, hY, rfl⟩, ⟨z'', Y', he', h1', hY', rfl⟩, rfl⟩ := hC
  refine ⟨za, zb, W, _, _, hW, ⟨z', Y, e₀.trans he, h1, hY, rfl⟩,
    ⟨z'', Y', e₁.trans he', h1', hY', rfl⟩, ?_⟩
  have key : ∀ {y₀ y₁ u v u' v' : LevelOff h γ t} (hu : u' = u) (hv : v' = v)
      (P : Path.Homotopic.Quotient u y₀) (R : Path.Homotopic.Quotient y₀ y₁)
      (P' : Path.Homotopic.Quotient v y₁),
      ((P.trans R).trans P'.symm).cast hu hv =
        ((P.cast hu rfl).trans R).trans (P'.cast hv rfl).symm := by
    rintro y₀ y₁ u v u' v' rfl rfl P R P'
    simp
  exact key (hp.push_congr e₀) (hp.push_congr e₁) _ _ _

end IsBandPushed

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **Corners at one crossing.** On an edge that runs `α` times round the knot, with `α · N`
crossings a period, the corners at one crossing of the knot are those `N` apart. -/
theorem IsBandGraph.crossing_eq_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (G : IsBandGraph γ a h ta τ θ θ' w P cc) (B : IsBandMap γ α a) (hθ : StrictMono θ) {N : ℕ}
    (hn : n = α * N) (l l' : ℤ) : a (-1, θ l) = a (-1, θ l') ↔ (N : ℤ) ∣ l' - l := by
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have hcross : IsCrossings (fun s => (h ∘ a) (-1, s)) ta θ :=
    ⟨hθ, fun s => ⟨fun hs => G.left_zero s hs, fun ⟨i, hi⟩ => hi ▸ by
      show h (a (-1, θ i)) = ta
      rw [← G.family.left]
      exact (G.family.arc i).level _ (left_mem_Icc.2 (by norm_num))⟩⟩
  have hper : ∀ s : ℝ, a (-1, s + (α : ℝ)⁻¹) = a (-1, s) := fun s => by
    rw [B.left_edge, B.left_edge, mul_add, mul_inv_cancel₀ hα, B.knot_period]
  obtain ⟨j, hj⟩ := hcross.exists_shift (φ := fun i => θ i - (α : ℝ)⁻¹)
    ⟨fun x y hxy => sub_lt_sub_right (hθ hxy) _, fun s => by
      show h (a (-1, s)) = ta ↔ _
      rw [← hper s]
      refine (hcross.iff _).trans (exists_congr fun i => ?_)
      constructor <;> intro hi <;> linarith⟩
  have hstep : ∀ (k : ℕ) i, θ (i + k * j) = θ i + k * (α : ℝ)⁻¹ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      have h1 := hj (i + k * j)
      rw [ih] at h1
      push_cast
      rw [show i + ((k : ℤ) + 1) * j = i + k * j + j by ring]
      linarith
  have hjN : j = N := by
    have h1 := hstep α 0
    rw [mul_inv_cancel₀ hα] at h1
    have h2 : θ (0 + (n : ℤ)) = θ 0 + 1 := by
      have := congrArg Prod.snd (G.family.period_mul 0 1 (-1))
      simpa [G.family.left] using this
    rw [← h2] at h1
    have h3 := hθ.injective h1
    rw [hn, Nat.cast_mul] at h3
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (by have := B.two_le; omega) : (α : ℤ) ≠ 0)
      (by linarith)
  have hall : ∀ k i : ℤ, θ (i + k * N) = θ i + k * (α : ℝ)⁻¹ := fun k i => by
    rcases Int.eq_nat_or_neg k with ⟨k', rfl | rfl⟩
    · simpa [hjN] using hstep k' i
    · have := hstep k' (i + -(k' : ℤ) * N)
      rw [hjN, show i + -(k' : ℤ) * N + k' * N = i by ring] at this
      push_cast
      linarith
  rw [B.left_edge, B.left_edge]
  constructor
  · intro he
    obtain ⟨k, hk⟩ := B.knot_injective _ _ he
    have : θ l' = θ (l + k * N) := by
      rw [hall]
      field_simp
      linarith
    exact ⟨k, by rw [hθ.injective this]; ring⟩
  · rintro ⟨k, hk⟩
    obtain rfl : l' = l + k * N := by rw [mul_comm k]; omega
    rw [hall, mul_add, show (α : ℝ) * ((k : ℝ) * (α : ℝ)⁻¹) = k by field_simp]
    exact ((B.knot_period.int_mul k _).symm.trans (by rw [mul_one]))

/-- **Feet of corners agree only at one crossing.** -/
theorem IsBandPushed.foot_bandCorner_eq_iff (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
    (G : IsBandGraph γ a h ta τ θ θ' w P cc) (B : IsBandMap γ α a) (hθ : StrictMono θ)
    (hta : ta ∈ Icc c' d') {N : ℕ} (hn : n = α * N) (l l' : ℤ) :
    hp.foot (G.bandCorner hta l) = hp.foot (G.bandCorner hta l') ↔ (N : ℤ) ∣ l' - l := by
  rw [← G.crossing_eq_iff B hθ hn, ← G.coe_bandCorner hta l, ← G.coe_bandCorner hta l']
  refine ⟨fun he => hp.flow.eq_of_levelProj_eq ?_ (congrArg Subtype.val he), fun he => ?_⟩
  · have hlev : ∀ i, h (a (G.bandCorner hta i : ℝ × ℝ)) = ta := fun i => by
      rw [G.coe_bandCorner, ← G.family.left]
      exact (G.family.arc i).level _ (left_mem_Icc.2 (by norm_num))
    rw [hlev, hlev]
  · exact Subtype.ext (congrArg (levelProj h Θ t) he)

end Manifold3.SeifertIsotopy

end
