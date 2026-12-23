/-
Bordered linearised equations along the simple part of a current.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Patches
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedGraphs
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCover
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCurrent

/-!
# Bordered equations along a current

A current consists of disjoint surfaces. The linearised equations of these surfaces, deformed and
with further unknowns and equations, give such equations for a normal section of the current where
it is simple. If the first are invertible, the second can be solved.

## Main result

* `SeibergWitten.VortexSurface.exists_isBorderedSolvable_current`
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}

include hu hu0 hv hv1

/-- Bordered equations along a current are solvable with larger bounds. -/
theorem IsBorderedSolvable.mono {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hN : VortexEnd.IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R) (hl : 0 ≤ l)
    {Ω : Set (ℝ × Y)} {θ : ℝ → ℝ} {δ : ℝ} {p q : ℕ} {g : Fin p → ℝ → Y → ℍ[ℝ]}
    {h : Fin q → ℝ → Y → ℍ[ℝ]} {M : Matrix (Fin q) (Fin p) ℝ} {K K' : ℝ}
    (hK : |K| ≤ K') (hs : IsBorderedSolvable he u (fun _ => v) σ P B d foot
      (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2))) Ω θ δ g h M K) :
    IsBorderedSolvable he u (fun _ => v) σ P B d foot
      (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2))) Ω θ δ g h M K' := by
  intro x y hx hx' hxc
  obtain ⟨η, w, w', s, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hs x y hx hx' hxc
  have hK2 : K ^ 2 ≤ K' ^ 2 := sq_le_sq' (by linarith [neg_abs_le K]) ((le_abs_self K).trans hK)
  refine ⟨η, w, w', s, k1, k2, k3, k4, k5, k6, k7.trans (mul_le_mul_of_nonneg_right hK2
    (add_nonneg ?_ (Finset.sum_nonneg fun j _ => sq_nonneg _))), k8⟩
  exact hx.isCompactPath.curveIntegral_norm_sq_nonneg (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) (hv.comp contMDiff_snd)
    (exists_norm_pathDerivs_const_le he hv) (fun _ => hv1) hN.isNormalSection hN.isRetraction
    hN.exists_norm_le (VortexEnd.isClosed_simpleRegion he k m m' _
      (fun i => by linarith [hN.lt_radius i, hN.pos]) (by norm_num))
    (fun p hp i => ⟨(hp i).1, fun h1 h2 => (hp i).2.1 h1 (by linarith),
      fun h1 h2 => (hp i).2.2 h1 (by linarith)⟩)
    fun _ _ => mem_of_isTestField_spread hN.isRetraction hx'

variable [Finite ι] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)
  (hG : Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
    ((G j).map '' (G j).curve.interior)) (hB : ∀ k, ∃ K, ∀ z ∈ (G k).curve.interior,
  ‖graphPart α J (leftMul he v) E (G k).curve (G k).frame (G k).field (G k).function 0 z‖ ≤ K)
  (δ : ℝ)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)

include hG hB hTd hk

/-- **Bordered equations where a current is simple.** -/
theorem exists_isBorderedSolvable_current {Z : Set (ℝ × Y)} {σ₀ : ℝ → Y → ℍ[ℝ]}
    (hGZ : ⋃ j, (G j).map '' (G j).curve.interior =
      Z ∪ {p | ∃ i t, k i = 1 ∧ p.2 = T i (t, 0)})
    (hZ : ∀ p ∈ Z, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) (hσ₀ : ∀ p, IsSectionAt he u v T k Z σ₀ p)
    {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {c' : (i : ι) → Fin (m' i) → ℝ × ℝ → ℂ}
    (hc : IsPolynomialEnd he u v T k Z (-1) c) (hc' : IsPolynomialEnd he u v T k Z 1 c') :
    ∃ K l₀ S₁ : ℝ, ∀ l S, l₀ ≤ l → S₁ ≤ S → ∃ r₀ > 0, ∀ {r ε d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
      {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, r ≤ r₀ →
      VortexEnd.IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      IsPositiveMultiple (simpleRegion T k m m' (S + 2 * l) r (1 / 2)) ε σ₀ σ →
      ∀ {θ : ℝ → ℝ} {κ : ℝ} {b : FunctionBorder Y} {X : Matrix (Fin b.n) (Fin b.m) ℝ},
        let Ω := simpleRegion T k m m' S (2 * r) (2 / 3)
        (∀ i, IsTestField Ω (b.unknown i)) → (∀ j, IsTestField Ω (b.equation j)) →
        Continuous θ → ∀ h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ), 0 < κ →
        let S' := b.lift (graphsOperator h) (functionVector G) (functionForm G) X
        S'.IsInvertible → (∀ x, κ * ‖x‖ ≤ ‖S' x‖) →
          IsBorderedSolvable he u (fun _ => v) σ P B d foot
            (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
            (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) θ δ b.unknown
            b.equation X (K * (1 + b.m) / κ) := by
  have hR (i : ι) := (T i).radius_pos
  obtain ⟨K, hK⟩ := exists_forall_isBorderedSolvable hu hu0 hv hv1 G hG hB δ
  obtain ⟨S₀, hS₀⟩ := exists_forall_mem_image hc hc'
  refine ⟨K, 5, max 0 S₀, fun l S hl hS => ?_⟩
  obtain ⟨hS0, hSS⟩ := max_le_iff.1 hS
  obtain ⟨r₀, hr₀, h1⟩ := exists_forall_notMem_image hσ₀ hZ (S + 2 * l)
  refine ⟨r₀ / 2, half_pos hr₀, ?_⟩
  intro r ε d σ P B foot R hr hN hσ θ κ b X Ω₀ hbu hbe hθ h hκ S' hS' hS'κ
  have hr0 := hN.pos
  have hrT := hN.lt_radius
  obtain ⟨A, hA⟩ : ∃ A, A = ⋃ j, (G j).map '' (G j).curve.interior := ⟨_, rfl⟩
  have hGA (j : Fin n) (z : (G j).curve.Domain) (hz : z ∈ (G j).curve.interior) :
      (G j).map z ∈ A := hA ▸ mem_iUnion.2 ⟨j, z, hz, rfl⟩
  have h0 (p : ℝ × Y) (hp : p ∈ A) : σ₀ p.1 p.2 = 0 := by
    rw [hA, hGZ] at hp
    exact (hσ₀ p).eventually_eq_zero_iff.self_of_nhds.2 (hp.imp_right fun ⟨i, t, hi, h⟩ =>
      ⟨i, t, by omega, h⟩)
  -- the surfaces near the cores
  have hA1 (p : ℝ × Y) (hp : p ∈ A) (hpS : S₀ < |p.1|) :
      ∃ i, p.2 ∈ (T i).image ((T i).radius / 4) := by
    rw [hA, hGZ] at hp
    rcases hp with hp | ⟨i, t, -, hp⟩
    · exact hS₀ p hp hpS
    · exact ⟨i, (t, 0), by simpa using hR i, hp.symm⟩
  have hA2 (p : ℝ × Y) (hp : p ∈ A) (hpS : |p.1| ≤ S + 2 * l) (i : ι) (hi : 1 < k i) :
      p.2 ∉ (T i).image (2 * r) := by
    rintro ⟨x, hx : ‖x.2‖ < 2 * r, hxp⟩
    rw [hA, hGZ] at hp
    rcases hp with hp | ⟨j, t, hj, hp⟩
    · exact h1 p hp hpS i (by omega) ⟨x, (by linarith : ‖x.2‖ < r₀), hxp⟩
    · exact disjoint_left.1 (hTd fun h : i = j => by rw [h, hj] at hi; omega)
        ⟨x, (by linarith [hrT i] : ‖x.2‖ < (T i).radius), hxp⟩
        ⟨(t, 0), by simpa using hR j, hp.symm⟩
  obtain ⟨β, hβ, hβφ, hβ1, hβ0⟩ := exists_slowCutoff he hTd hk hA1 hr0 hrT hSS (by linarith)
    hA2 (by linarith : 4 ≤ l)
  refine hK (β := β) hN.isNormalSection hN.isRetraction hN.exists_norm_le (fun p hp hpZ => ?_)
    (VortexEnd.simpleRegion_subset (by linarith) le_rfl le_rfl) (fun p hp h2 => ?_)
    (fun j z hz h2 => ?_) hβ (fun j z hz => ⟨hβ1 _ (hGA j z hz), fun i h2 => ?_, ?_,
      hβ0 _ (hGA j z hz)⟩) (fun i => ?_) (fun i => ?_) hθ h hκ hS' hS'κ
  · have h1 := (hN.mem_simpleRegion p (2 * l - 1) hp ⟨by linarith, le_rfl⟩).2
    rw [← add_sub_assoc, sub_add_cancel] at h1
    exact h1 hpZ
  · have hp' := VortexEnd.simpleRegion_subset (by linarith : S + l ≤ S + 2 * l) le_rfl le_rfl hp
    refine mem_iUnion.1 (hGZ ▸ ((hσ₀ p).eventually_eq_zero_iff.self_of_nhds.1
      ((hσ.eq_zero_iff hp').1 h2)).imp_right fun ⟨i, t, hi, h⟩ => ⟨i, t, ?_, h⟩)
    have h3 : ¬ 1 < k i := fun h3 => (hp i).1 h3 ⟨(t, 0), by simpa using hr0, h.symm⟩
    omega
  · have := (G j).t2Space
    have h3 := mem_interior_simpleRegion he hTd hk hA1 hr0 hrT hSS (by linarith) hA2 (by linarith)
      (hGA j z hz) h2
    refine ⟨h3, ?_⟩
    filter_upwards [isOpen_punctured.mem_nhds hz, ((G j).contMDiffOn_map.contMDiffAt
      (isOpen_punctured.mem_nhds hz)).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h3)]
      with z' h4 h5
    exact (hσ.eq_zero_iff (interior_subset h5)).2 (h0 _ (hGA j z' h4))
  · exact hβ1 _ (hGA j z hz) (VortexEnd.simpleRegion_subset (by linarith) (by linarith)
      (by norm_num) ((hbe i).2.2 (subset_tsupport _ h2)))
  · obtain ⟨φ, h2, h3, h4⟩ := hβφ _ (hGA j z hz)
    exact ⟨φ, h2, fun t => (h3 t).trans ((div_le_one (by linarith)).2 (by linarith)), h4⟩
  · exact ⟨(hbu i).1, (hbu i).2.1, subset_univ _⟩
  · exact ⟨(hbe i).1, (hbe i).2.1, subset_univ _⟩

end SeibergWitten.VortexSurface
