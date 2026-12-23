import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ClassExtension
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ClassRank
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ProductChild
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.Winding

/-!
# The ranks of the child of a product annulus

Classes of the child of a product annulus that vanish on its sutures extend to classes of the piece
that vanish on those of the piece, where the class of the annulus vanishes too; so they are fewer.
Of all classes of the child combinations with one fewer extend, as on the annulus a map to the
circle is given by one number, so they are not more.

## Main results

* `Canon.Sutured.IsProductAnnulus.classRank_sutures_child_lt`
* `Canon.Sutured.IsProductAnnulus.classRank_child_le`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval Real

namespace Canon.Sutured.IsProductAnnulus

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P P' : Piece N}
  {φ : N → ℂ} {ε : ℝ}

/-- Given a map to the circle without a lift on a product annulus, the product of a fixed power,
not the zeroth, of any other map with some power of it has a lift. -/
private theorem exists_hasLiftOn_combination (h : IsProductAnnulus P φ) {n : ℕ}
    {f : Fin n → N → Circle} (hf : ∀ i, ContinuousOn (f i) (P.sheet φ)) {j : Fin n}
    (hj : ¬ HasLiftOn (f j) (P.sheet φ)) :
    ∃ k : Fin n → ℤ, k j ≠ 0 ∧
      ∀ i, HasLiftOn (fun a => f i a ^ k j * f j a ^ (-k i)) (P.sheet φ) := by
  obtain ⟨e, he, her, hrim, hsign, -⟩ :=
    h.1.exists_annulus_ends h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  have hend : P.rim φ ∩ P.rPlus ⊆ range fun u => e (u, 0) := fun x hx => by
    rcases hrim.le hx.1 with h0 | ⟨u, rfl⟩
    · exact h0
    · exact absurd hx.2.2 (not_le.2 (hsign u).2)
  set C := range fun u => e (u, 0)
  set c : C ≃ₜ Circle := (he.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.symm
  choose L hL hLf using fun i => exists_circleExp_lift ((hf i).comp_continuous
    (he.continuous.comp ((Continuous.prodMk_left 0).comp Circle.exp.continuous))
    fun u => her.le (mem_range_self _)) (0 : ℝ)
  have hper : ∀ u, Circle.exp (u + 2 * π) = Circle.exp u := fun u =>
    Circle.exp_eq_exp.2 ⟨1, by simp⟩
  have hstep : ∀ i, ∃ k : ℤ, ∀ u, 2 * π * L i (u + 2 * π) - 2 * π * L i u = k * (2 * π) := by
    intro i
    obtain ⟨a, ha⟩ := exists_sub_eq_const_of_circleLift
      (g := fun u : ℝ => f i (e (Circle.exp u, 0))) isPreconnected_univ
      (θ := fun u => 2 * π * L i (u + 2 * π)) (θ' := fun u => 2 * π * L i u)
      (continuous_const.mul ((hL i).comp (continuous_id.add continuous_const))).continuousOn
      (continuous_const.mul (hL i)).continuousOn
      (fun u _ => by rw [hLf]; simp only [comp_apply, hper]) fun u _ => hLf i u
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp (2 * π * L i (0 + 2 * π)) =
      Circle.exp (2 * π * L i 0) by rw [hLf, hLf]; simp only [comp_apply, hper])
    exact ⟨k, fun u => by linarith [ha u (mem_univ _), ha 0 (mem_univ _)]⟩
  choose k hk using hstep
  refine ⟨k, fun h0 => hj ?_, fun i => ?_⟩
  · refine h.hasLiftOn_sheet_of_rim (hf j) (Or.inl (HasLiftOn.mono ?_ hend))
    refine (hasLiftOn_iff_periodic c (continuous_const.mul (hL j)) fun u => hLf j u).2 fun u => ?_
    have := hk j u
    rw [h0, Int.cast_zero, zero_mul] at this
    show 2 * π * L j (u + 2 * π) = 2 * π * L j u
    linarith
  · refine h.hasLiftOn_sheet_of_rim (((hf i).zpow _).mul ((hf j).zpow _))
      (Or.inl (HasLiftOn.mono ?_ hend))
    refine (hasLiftOn_iff_periodic c (θ := fun u => k j * (2 * π * L i u) + -k i * (2 * π * L j u))
      (by fun_prop) fun u => ?_).2 fun u => ?_
    · rw [Circle.exp_add, ← Int.cast_neg, ← zsmul_eq_mul, ← zsmul_eq_mul,
        Circle.exp_zsmul, Circle.exp_zsmul, hLf, hLf]
      rfl
    · linear_combination (k j : ℝ) * hk i u - (k i : ℝ) * hk j u

/-- The child of a product annulus has no more independent classes than the piece. -/
theorem classRank_child_le (h : IsProductAnnulus P φ) (hc : P.IsChildOfWidth φ ε P') :
    P'.classRank ∅ ≤ P.classRank ∅ := by
  obtain ⟨hφ, hconn, hne, -⟩ := id h
  obtain ⟨g, hg, hind⟩ := P'.exists_classes_card_eq ∅
  obtain ⟨p, m, hp, hm, hpm, hmm, hext, -⟩ := hc.1.exists_sides hφ
  have hside := hc.side_eq_cut hφ hconn.isPreconnected hne
  rw [hside] at hind
  have hgc : ∀ i, ContinuousOn (g i) {x | 0 ≤ P.cutHeight φ ε x} := fun i => hside ▸ (hg i).1
  have hempty : ∀ G : N → Circle, HasLiftOn G ∅ := fun G =>
    ⟨fun _ => 0, continuousOn_const, fun x hx => hx.elim⟩
  have hU : {x | 0 ≤ P.cutHeight φ ε x} ⊆ P.side \ P.sheet φ := fun x hx =>
    ⟨(show 0 < P.height x from (P.cutHeight_nonneg_subset hc.1.1 hx).1).le,
      (P.cutHeight_nonneg_subset hc.1.1 hx).2⟩
  have hf : ∀ i, ContinuousOn (fun a => g i (p a) * (g i (m a))⁻¹) (P.sheet φ) := fun i =>
    ((hgc i).comp hp hpm).mul ((hgc i).comp hm hmm).inv
  by_cases hall : ∀ i, HasLiftOn (fun a => g i (p a) * (g i (m a))⁻¹) (P.sheet φ)
  · choose G hG hGg _ using fun i => hext (g i) (hgc i) (hall i)
    exact (Piece.lt_classRank_of_extensions hφ hne (hempty _) hU (fun i => ⟨hG i, hempty _⟩) hGg
      hind).le
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  generalize P'.classRank ∅ = r at g hg hind hgc hf j hj ⊢
  rcases r with _ | r
  · exact j.elim0
  obtain ⟨k, hkj, hk⟩ := exists_hasLiftOn_combination h hf hj
  -- combinations with one fewer extend
  set g' : Fin r → N → Circle := fun i x => g (j.succAbove i) x ^ k j * g j x ^ (-k (j.succAbove i))
  have hzc : ∀ i (z : ℤ), ContinuousOn (fun x => g i x ^ z) {x | 0 ≤ P.cutHeight φ ε x} :=
    fun i z => (hgc i).zpow z
  choose G hG hGg _ using fun i => hext (g' i) ((hzc _ _).mul (hzc _ _))
    ((hk (j.succAbove i)).congr fun a _ => by
      simp only [g', ← div_eq_mul_inv, div_zpow, div_mul_div_comm])
  refine Nat.succ_le_of_lt (Piece.lt_classRank_of_extensions hφ hne (hempty _) hU
    (fun i => ⟨hG i, hempty _⟩) hGg fun c hc' => ?_)
  have hprod : ∀ x, ∏ i, g' i x ^ c i = ∏ i, g i x ^
      (Fin.insertNth j (∑ l, -k (j.succAbove l) * c l) (fun l => k j * c l) : Fin (r + 1) → ℤ) i :=
    fun x => by
    rw [Fin.prod_univ_succAbove _ j]
    simp only [g', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zpow, ← zpow_mul,
      Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    exact (map_prod (zpowersHom Circle (g j x))
      (fun l => Multiplicative.ofAdd (-k (j.succAbove l) * c l)) _).symm
  refine funext fun i => ?_
  have := congrFun (hind _ (hc'.congr fun x _ => hprod x)) (j.succAbove i)
  simp only [Fin.insertNth_apply_succAbove, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left hkj

/-- Fewer independent classes of the child of a product annulus vanish on its sutures than of the
piece on its own. -/
theorem classRank_sutures_child_lt (h : IsProductAnnulus P φ) (hc : P.IsChildOfWidth φ ε P') :
    P'.classRank P'.sutures < P.classRank P.sutures := by
  obtain ⟨hφ, hconn, hne, -, hdis, -⟩ := id h
  obtain ⟨g, hg, hind⟩ := P'.exists_classes_card_eq P'.sutures
  obtain ⟨p, m, hp, hm, hpm, hmm, hext, hrim⟩ := hc.1.exists_sides hφ
  have hside := hc.side_eq_cut hφ hconn.isPreconnected hne
  rw [hside] at hind
  have hgc : ∀ i, ContinuousOn (g i) {x | 0 ≤ P.cutHeight φ ε x} := fun i => hside ▸ (hg i).1
  have hgS : ∀ i, HasLiftOn (g i) {x | P.cutHeight φ ε x = 0 ∧ P.cutSign φ x = 0} := fun i =>
    (hg i).2.mono fun x hx => by
      rw [hc.sutures_eq, hc.edge_eq, hside]
      exact ⟨⟨hx.1.ge, hx.1⟩, hx.2⟩
  choose G hG hGg hGS using fun i => hext (g i) (hgc i)
    (((h.hasLiftOn_sheet_of_rim ((hgc i).comp hp hpm)
      (Or.inl (hrim hdis (g i) (hgc i) (hgS i)).1)).mul
    ((h.hasLiftOn_sheet_of_rim ((hgc i).comp hm hmm)
      (Or.inr (hrim hdis (g i) (hgc i) (hgS i)).2)).zpow (-1))).congr fun a _ => by simp)
  refine Piece.lt_classRank_of_extensions hφ hne (hφ.hasLiftOn_sheetClass.mono fun x hx => ?_)
    (fun x hx => ?_) (fun i => ⟨hG i, hGS i hdis (hgS i)⟩) hGg hind
  · exact ⟨hx.1.ge, fun hS => disjoint_left.1 hdis ⟨hx.1, hS.2⟩ hx⟩
  · exact ⟨(show 0 < P.height x from (P.cutHeight_nonneg_subset hc.1.1 hx).1).le,
      (P.cutHeight_nonneg_subset hc.1.1 hx).2⟩

end Canon.Sutured.IsProductAnnulus

end
