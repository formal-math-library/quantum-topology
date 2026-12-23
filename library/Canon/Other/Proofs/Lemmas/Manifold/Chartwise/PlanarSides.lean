import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarEnds

/-!
# The two sides of a band under a homomorphism

Edges tied off the cores are not null when the planar model is injective on loops, and a
homomorphism of surface groups taking both edges of a band to edges of the same band takes them
with the same sense.

## Main results

* `Canon.PlanarModel.tie_edge_ne_one`
* `Canon.units_side_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)

namespace Canon

open AxisPunctures

/-- An edge tied off the cores is not null. -/
theorem PlanarModel.tie_edge_ne_one {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g n : ℕ}
    {e : Fin g → ℝ × ℝ → S} (M : PlanarModel e n) (hn : 0 < n) (hinj : Injective M.hom)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (hc : IsConnected (coreCompl e)) {x : S} (hx : x ∈ coreCompl e) (i : Fin g) (b : Bool)
    {v : ℝ} (hv : 0 < coreSide b * v) (r : Path x (e i (0, v)))
    (hr : ∀ t, r t ∈ coreCompl e) :
    tie (Path.Homotopic.Quotient.mk r) (Path.Homotopic.Quotient.mk (bandEdge (he i) v)) ≠ 1 := by
  intro h1
  obtain ⟨c, hc0, rfl⟩ : ∃ c, 0 < c ∧ v = coreSide b * c :=
    ⟨_, hv, by rw [← mul_assoc, coreSide_mul_self, one_mul]⟩
  obtain ⟨u, hu⟩ := exists_path_coreCompl (a := M.chart (base n)) he hc
    (M.mapsTo_toFun (base n).2) hx
  let seg := (bandSeg (he i) (coreSide b * c) (coreSide b * 1)).cast rfl
    (show e i (0, coreSide b) = e i (0, coreSide b * 1) by rw [mul_one])
  have hseg : ∀ t, seg t ∈ coreCompl e := bandSeg_mem_coreCompl he hd i b hc0 one_pos
  obtain ⟨d, hd'⟩ := M.exists_hom_eq_tie he hd (i, b) (u.trans
    (r.trans seg)) (trans_apply_mem hu (trans_apply_mem hr hseg))
  have hsq : (Path.Homotopic.Quotient.mk (bandEdge (he i) (coreSide b * c))).trans
      (Path.Homotopic.Quotient.mk seg) =
      (Path.Homotopic.Quotient.mk seg).trans
        (Path.Homotopic.Quotient.mk (bandEdge (he i) (coreSide b))) := by
    have h : ∀ (v : ℝ) (hv : coreSide b = v),
        (Path.Homotopic.Quotient.mk (bandEdge (he i) (coreSide b * c))).trans
          (Path.Homotopic.Quotient.mk ((bandSeg (he i) (coreSide b * c) v).cast rfl
            (show e i (0, coreSide b) = e i (0, v) by rw [hv]))) =
        (Path.Homotopic.Quotient.mk ((bandSeg (he i) (coreSide b * c) v).cast rfl
            (show e i (0, coreSide b) = e i (0, v) by rw [hv]))).trans
          (Path.Homotopic.Quotient.mk (bandEdge (he i) (coreSide b))) := by
      rintro v rfl
      exact bandEdge_trans_bandSeg (he i) _ _
    exact h _ (mul_one _).symm
  have h2 : tie (Path.Homotopic.Quotient.mk (u.trans (r.trans seg)))
      (Path.Homotopic.Quotient.mk (bandEdge (he i) (coreSide b))) = 1 := by
    rw [Path.Homotopic.Quotient.mk_trans, ← tie_tie, Path.Homotopic.Quotient.mk_trans,
      tie_trans _ _ hsq, h1, map_one]
  refine endWord_ne_one hn (M.endEquiv (i, b)) ?_
  have h3 : d * endWord (M.endEquiv (i, b)) * d⁻¹ = 1 :=
    hinj (hd'.trans ((congrArg (· ^ _) h2).trans ((one_zpow _).trans (map_one _).symm)))
  exact conj_eq_one_iff.1 h3

/-- The edges at the two sides of a band go with one sense. -/
theorem units_side_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {S' : ClosedOrientedManifold 2}
    [ConnectedSpace S'.carrier] {g : ℕ} (hg : 2 ≤ g) (hS' : homTwoCard S'.carrier = 2 ^ (2 * g))
    {b : ℝ × ℝ → S} (hb : IsAnnularBand (𝓡 2) b) {b' : ℝ × ℝ → S'.carrier}
    (hb' : IsAnnularBand (𝓡 2) b') {x : S} {x' : S'.carrier}
    (θ : FundamentalGroup S x →* FundamentalGroup S'.carrier x') {u v : ℝ}
    {p : Quotient x (b (0, u))} {q : Quotient x (b (0, v))}
    {p' : Quotient x' (b' (0, u))} {q' : Quotient x' (b' (0, v))} {η₁ η₂ : ℤˣ}
    (h₁ : θ (tie p (Path.Homotopic.Quotient.mk (bandEdge hb u))) =
      tie p' (Path.Homotopic.Quotient.mk (bandEdge hb' u)) ^ (η₁ : ℤ))
    (h₂ : θ (tie q (Path.Homotopic.Quotient.mk (bandEdge hb v))) =
      tie q' (Path.Homotopic.Quotient.mk (bandEdge hb' v)) ^ (η₂ : ℤ))
    (hne : tie p' (Path.Homotopic.Quotient.mk (bandEdge hb' u)) ≠ 1) : η₁ = η₂ := by
  by_contra hη
  set a := tie p' (Path.Homotopic.Quotient.mk (bandEdge hb' u))
  set k := crossingLoop hb' u v p' q'
  have hk : k * a * k⁻¹ = tie q' (Path.Homotopic.Quotient.mk (bandEdge hb' v)) :=
    crossingLoop_conj hb' u v p' q'
  set G := θ (crossingLoop hb u v p q)
  have hG : G * a ^ (η₁ : ℤ) * G⁻¹ = k * a ^ (η₂ : ℤ) * k⁻¹ := by
    rw [← h₁, ← conj_zpow, hk, ← h₂, ← crossingLoop_conj hb u v p q, map_mul, map_mul, map_inv]
  have hη₁ : η₂ = -η₁ := by
    rcases Int.units_eq_one_or η₁ with rfl | rfl <;> rcases Int.units_eq_one_or η₂ with rfl | rfl
      <;> simp_all
  have hconj : k⁻¹ * G * a * (k⁻¹ * G)⁻¹ = a⁻¹ := by
    rcases Int.units_eq_one_or η₁ with rfl | rfl
    · rw [hη₁, Units.val_one, zpow_one, Units.val_neg, Units.val_one, zpow_neg_one] at hG
      rw [show k⁻¹ * G * a * (k⁻¹ * G)⁻¹ = k⁻¹ * (G * a * G⁻¹) * k by group, hG]
      group
    · rw [hη₁, Units.val_neg, neg_neg, Units.val_one, zpow_one, zpow_neg_one] at hG
      rw [show k⁻¹ * G * a * (k⁻¹ * G)⁻¹ = (k⁻¹ * (G * a⁻¹ * G⁻¹) * k)⁻¹ by group, hG]
      group
  exact ne_conj_inv_of_tie hg hS' hb' p' hne _ hconj

end Canon

end
