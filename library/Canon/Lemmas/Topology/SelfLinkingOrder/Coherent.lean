/-
A coherent family of small displacements resolving the singularities of a singular framed knot.
-/
import Canon.Lemmas.Topology.SelfLinkingOrder.Mixing
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A coherent family of displacements

Let `L N W`, framed by `fr N W`, be curves and fields whose displacements from a singular framed
knot `K` have, at the double points and at the zeros of the framing of `K`, the signs prescribed
by the sets `N` and `W`.  `SelfLinkingOrder.exists_coherent_displacements` mixes the displacements
for `(∅, ∅)`, `({p}, ∅)` and `(∅, {w})` with cut-off functions supported in balls of radius `r`
around the singular points.  The result is a family of displacements `e N W`, `ge N W` with the
same signs, in which adding a singular point to `N` or `W` changes the displacement only over the
ball of radius `r` around that point.
-/

open Set Function
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SelfLinkingOrder

/-- A singular knot passes through each point only finitely often. -/
theorem finite_fibre (K : SingularKnot) (p : EuclideanSpace ℝ (Fin 3)) :
    {z : Circle | K.toFun z = p}.Finite := by
  by_cases h : ∃ z w, z ≠ w ∧ K.toFun z = p ∧ K.toFun w = p
  · obtain ⟨z, w, hzw, hz, hw⟩ := h
    obtain ⟨a, b, -, hpre, -⟩ := K.isDoublePoint' z w hzw (hz.trans hw.symm)
    refine (Set.toFinite ({a, b} : Set Circle)).subset fun z' hz' => ?_
    rw [← hpre]
    show K.toFun z' = K.toFun z
    rw [hz', hz]
  · refine Set.Subsingleton.finite fun z hz w hw => ?_
    by_contra hzw
    exact h ⟨z, w, hzw, hz, hw⟩

variable (K : SingularFramedKnot) {doubles : Finset (EuclideanSpace ℝ (Fin 3))}
  {zeros : Finset Circle}

/-- The common value at two different points of the circle is a double point. -/
theorem mem_doubles_of_eq (hd : (doubles : Set (EuclideanSpace ℝ (Fin 3))) = K.doublePoints)
    {z w : Circle} (hzw : z ≠ w) (h : K.toFun z = K.toFun w) : K.toFun z ∈ doubles := by
  rw [← Finset.mem_coe, hd]
  exact K.isDoublePoint' z w hzw h

/-- The knot does not pass through a double point at a zero of the framing. -/
theorem toFun_notMem_doubles (hd : (doubles : Set (EuclideanSpace ℝ (Fin 3))) = K.doublePoints)
    (hz : (zeros : Set Circle) = {z | K.frame.toFun z = 0}) {w : Circle} (hw : w ∈ zeros) :
    K.toFun w ∉ doubles := by
  intro h
  have h1 : K.toFun w ∈ K.doublePoints := by rwa [← hd, Finset.mem_coe]
  have h2 : w ∈ {z | K.frame.toFun z = 0} := by rwa [← hz, Finset.mem_coe]
  exact Set.disjoint_left.1 K.disjoint' ⟨w, h2, rfl⟩ h1

/-- The knot is injective on the zeros of the framing. -/
theorem toFun_injOn_zeros (hd : (doubles : Set (EuclideanSpace ℝ (Fin 3))) = K.doublePoints)
    (hz : (zeros : Set Circle) = {z | K.frame.toFun z = 0}) {w w' : Circle} (hw : w ∈ zeros)
    (h : K.toFun w = K.toFun w') : w = w' := by
  by_contra hne
  exact toFun_notMem_doubles K hd hz hw (mem_doubles_of_eq K hd hne h)

/-- **A coherent family of displacements.**  Given curves `L N W` and fields `fr N W` whose
displacements from `K` have the signs prescribed by `N` and `W`, and `r > 0` not exceeding the
distances between the singular points, there are displacements `e N W`, `ge N W` with the same
signs such that adding a point `p₀` to `N` (or `w₀` to `W`) does not change them at the points of
the circle that `K` sends to distance at least `r` from `p₀` (or from `K w₀`). -/
theorem exists_coherent_displacements
    (hd : (doubles : Set (EuclideanSpace ℝ (Fin 3))) = K.doublePoints)
    (hz : (zeros : Set Circle) = {z | K.frame.toFun z = 0})
    (L : Finset (EuclideanSpace ℝ (Fin 3)) → Finset Circle → ParametrizedKnot)
    (fr : Finset (EuclideanSpace ℝ (Fin 3)) → Finset Circle → Circle → EuclideanSpace ℝ (Fin 3))
    (hfr : ∀ N W, ContDiff ℝ ∞ fun t => fr N W (Circle.exp t))
    (hdbl : ∀ N ⊆ doubles, ∀ W ⊆ zeros, ∀ a b, Circle.exp a ≠ Circle.exp b →
      K.toFun (Circle.exp a) = K.toFun (Circle.exp b) →
      (K.toFun (Circle.exp a) ∈ N → det3E (deriv (fun t => K.toFun (Circle.exp t)) a)
        (deriv (fun t => K.toFun (Circle.exp t)) b)
        ((L N W).toFun (Circle.exp a) - (L N W).toFun (Circle.exp b)) < 0) ∧
      (K.toFun (Circle.exp a) ∉ N → 0 < det3E (deriv (fun t => K.toFun (Circle.exp t)) a)
        (deriv (fun t => K.toFun (Circle.exp t)) b)
        ((L N W).toFun (Circle.exp a) - (L N W).toFun (Circle.exp b))))
    (hzero : ∀ N ⊆ doubles, ∀ W ⊆ zeros, ∀ t, K.frame.toFun (Circle.exp t) = 0 →
      (Circle.exp t ∈ W → 0 < det3E (deriv (fun t => K.toFun (Circle.exp t)) t)
        (deriv (fun t => K.frame.toFun (Circle.exp t)) t) (fr N W (Circle.exp t))) ∧
      (Circle.exp t ∉ W → det3E (deriv (fun t => K.toFun (Circle.exp t)) t)
        (deriv (fun t => K.frame.toFun (Circle.exp t)) t) (fr N W (Circle.exp t)) < 0))
    {r : ℝ} (hr : 0 < r) (hsep₁ : ∀ p ∈ doubles, ∀ q ∈ doubles, p ≠ q → r ≤ dist p q)
    (hsep₂ : ∀ p ∈ doubles, ∀ w ∈ zeros, r ≤ dist p (K.toFun w))
    (hsep₃ : ∀ w ∈ zeros, ∀ w' ∈ zeros, w ≠ w' → r ≤ dist (K.toFun w) (K.toFun w')) :
    ∃ e ge : Finset (EuclideanSpace ℝ (Fin 3)) → Finset Circle → Circle → EuclideanSpace ℝ (Fin 3),
      (∀ N W, ContDiff ℝ ∞ fun t => e N W (Circle.exp t)) ∧
      (∀ N W, ContDiff ℝ ∞ fun t => ge N W (Circle.exp t)) ∧
      (∀ [DecidableEq (EuclideanSpace ℝ (Fin 3))] (N : Finset (EuclideanSpace ℝ (Fin 3)))
        (W : Finset Circle) (p₀ : EuclideanSpace ℝ (Fin 3)), p₀ ∉ N → ∀ z,
        r ≤ dist (K.toFun z) p₀ →
          e (insert p₀ N) W z = e N W z ∧ ge (insert p₀ N) W z = ge N W z) ∧
      (∀ [DecidableEq Circle] (N : Finset (EuclideanSpace ℝ (Fin 3))) (W : Finset Circle)
        (w₀ : Circle), w₀ ∉ W → ∀ z,
        r ≤ dist (K.toFun z) (K.toFun w₀) →
          e N (insert w₀ W) z = e N W z ∧ ge N (insert w₀ W) z = ge N W z) ∧
      ∀ N ⊆ doubles, ∀ W ⊆ zeros,
        (∀ a b, Circle.exp a ≠ Circle.exp b → K.toFun (Circle.exp a) = K.toFun (Circle.exp b) →
          0 < det3E (deriv (fun t => K.toFun (Circle.exp t)) a)
              (deriv (fun t => K.toFun (Circle.exp t)) b)
              (((L N W).toFun (Circle.exp a) - K.toFun (Circle.exp a)) -
                ((L N W).toFun (Circle.exp b) - K.toFun (Circle.exp b))) *
            det3E (deriv (fun t => K.toFun (Circle.exp t)) a)
              (deriv (fun t => K.toFun (Circle.exp t)) b)
              (e N W (Circle.exp a) - e N W (Circle.exp b))) ∧
        ∀ t, K.frame.toFun (Circle.exp t) = 0 →
          0 < det3E (deriv (fun t => K.toFun (Circle.exp t)) t)
              (deriv (fun t => K.frame.toFun (Circle.exp t)) t)
              (fr N W (Circle.exp t) - K.frame.toFun (Circle.exp t)) *
            det3E (deriv (fun t => K.toFun (Circle.exp t)) t)
              (deriv (fun t => K.frame.toFun (Circle.exp t)) t) (ge N W (Circle.exp t)) := by
  classical
  set ψ : ∀ p : EuclideanSpace ℝ (Fin 3), ContDiffBump p := fun p =>
    ⟨r / 2, r, half_pos hr, half_lt_self hr⟩ with hψ
  set χ : EuclideanSpace ℝ (Fin 3) → Circle → ℝ := fun p z => ψ p (K.toFun z) with hχ
  have hχs : ∀ p, ContDiff ℝ ∞ fun t => χ p (Circle.exp t) := fun p =>
    (ψ p).contDiff.comp K.contDiff'
  have hχ1 : ∀ z, χ (K.toFun z) z = 1 := fun z =>
    (ψ _).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
  have hχ0 : ∀ p z, r ≤ dist (K.toFun z) p → χ p z = 0 := fun p z h => (ψ p).zero_of_le_dist h
  set D : Finset (EuclideanSpace ℝ (Fin 3)) → Finset Circle → Circle → EuclideanSpace ℝ (Fin 3) :=
    fun N W z => (L N W).toFun z - K.toFun z with hD
  set G : Finset (EuclideanSpace ℝ (Fin 3)) → Finset Circle → Circle → EuclideanSpace ℝ (Fin 3) :=
    fun N W z => fr N W z - K.frame.toFun z with hG
  have hDs : ∀ N W, ContDiff ℝ ∞ fun t => D N W (Circle.exp t) := fun N W =>
    (L N W).contDiff'.sub K.contDiff'
  have hGs : ∀ N W, ContDiff ℝ ∞ fun t => G N W (Circle.exp t) := fun N W =>
    (hfr N W).sub K.frame.contDiff'
  refine ⟨mixed K.toFun χ D, mixed K.toFun χ G, contDiff_mixed hχs hDs, contDiff_mixed hχs hGs,
    ?_, ?_, ?_⟩
  · intro _ N W p₀ hp z hzr
    exact ⟨mixed_insert_left hp (hχ0 _ _ hzr), mixed_insert_left hp (hχ0 _ _ hzr)⟩
  · intro _ N W w₀ hw z hzr
    exact ⟨mixed_insert_right hw (hχ0 _ _ hzr), mixed_insert_right hw (hχ0 _ _ hzr)⟩
  · intro N hN W hW
    constructor
    · intro a b hne heq
      have hq : K.toFun (Circle.exp a) ∈ doubles := mem_doubles_of_eq K hd hne heq
      have ea : mixed K.toFun χ D N W (Circle.exp a) =
          if K.toFun (Circle.exp a) ∈ N then D {K.toFun (Circle.exp a)} ∅ (Circle.exp a)
          else D ∅ ∅ (Circle.exp a) :=
        mixed_eq_of_left (hχ1 _)
          (fun p hp hpq => hχ0 _ _ (hsep₁ _ hq p (hN hp) (Ne.symm hpq)))
          (fun w hw => hχ0 _ _ (hsep₂ _ hq w (hW hw)))
      have eb : mixed K.toFun χ D N W (Circle.exp b) =
          if K.toFun (Circle.exp a) ∈ N then D {K.toFun (Circle.exp a)} ∅ (Circle.exp b)
          else D ∅ ∅ (Circle.exp b) :=
        mixed_eq_of_left (by rw [heq]; exact hχ1 _)
          (fun p hp hpq => hχ0 _ _ (by
            rw [← heq]
            exact hsep₁ _ hq p (hN hp) (Ne.symm hpq)))
          (fun w hw => hχ0 _ _ (by
            rw [← heq]
            exact hsep₂ _ hq w (hW hw)))
      have esub : ∀ N' W', D N' W' (Circle.exp a) - D N' W' (Circle.exp b) =
          (L N' W').toFun (Circle.exp a) - (L N' W').toFun (Circle.exp b) := fun N' W' => by
        simp only [hD]
        rw [heq]
        abel
      have e1 : ((L N W).toFun (Circle.exp a) - K.toFun (Circle.exp a)) -
          ((L N W).toFun (Circle.exp b) - K.toFun (Circle.exp b)) =
          (L N W).toFun (Circle.exp a) - (L N W).toFun (Circle.exp b) := esub N W
      rw [e1, ea, eb]
      split_ifs with hqN
      · rw [esub]
        exact mul_pos_of_neg_of_neg ((hdbl N hN W hW a b hne heq).1 hqN)
          ((hdbl {K.toFun (Circle.exp a)} (Finset.singleton_subset_iff.2 hq) ∅
            (Finset.empty_subset _) a b hne heq).1 (Finset.mem_singleton_self _))
      · rw [esub]
        exact mul_pos ((hdbl N hN W hW a b hne heq).2 hqN)
          ((hdbl ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _) a b hne heq).2
            (Finset.notMem_empty _))
    · intro t ht
      have hw : Circle.exp t ∈ zeros := by
        rw [← Finset.mem_coe, hz]
        exact ht
      have eg : mixed K.toFun χ G N W (Circle.exp t) =
          if Circle.exp t ∈ W then G ∅ {Circle.exp t} (Circle.exp t)
          else G ∅ ∅ (Circle.exp t) :=
        mixed_eq_of_right (hχ1 _)
          (fun p hp => hχ0 _ _ (by
            rw [dist_comm]
            exact hsep₂ p (hN hp) _ hw))
          (fun w hw' hww => hχ0 _ _ (hsep₃ _ hw w (hW hw') (Ne.symm hww)))
      have esub : ∀ N' W', G N' W' (Circle.exp t) = fr N' W' (Circle.exp t) := fun N' W' => by
        simp only [hG]
        rw [ht, sub_zero]
      rw [eg, ht, sub_zero]
      split_ifs with htW
      · rw [esub]
        exact mul_pos ((hzero N hN W hW t ht).1 htW)
          ((hzero ∅ (Finset.empty_subset _) {Circle.exp t} (Finset.singleton_subset_iff.2 hw)
            t ht).1 (Finset.mem_singleton_self _))
      · rw [esub]
        exact mul_pos_of_neg_of_neg ((hzero N hN W hW t ht).2 htW)
          ((hzero ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _) t ht).2
            (Finset.notMem_empty _))

end SelfLinkingOrder
