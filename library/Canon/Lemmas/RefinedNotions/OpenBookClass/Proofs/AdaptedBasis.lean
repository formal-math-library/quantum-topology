/-
Periodic domains of a system that slides adapt to a framing.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EvenSystem
import Canon.Lemmas.RefinedNotions.OpenBookClass.AdaptedVector

/-!
# Periodic domains adapted to a framing

Let a periodic domain jump by one across one circle of the second system, the framing.  After slides
of the other circles over each other, the periodic domains have a basis that jumps by one across the
framing and some other circles.  The other circles can be chosen such that a given functional of the
first boundary, as the first Chern class, vanishes on their domains but for one (Ozsváth and Szabó,
*Holomorphic disks and three-manifold invariants: properties and applications*, Section 10).

## Main result

* `RefinedNotions.OpenBookClass.exists_adaptedBasis`: the basis.
-/

open Set Function Matrix HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.GenusDetection
  FloerTheory.GradingAgreement FloerTheory.TorsionNonvanishing
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {a b : Fin g → Circle → S} {z : S}

/-- **The basis adapted to a framing.**  Let the periodic domain `P₀` jump by one across `b m`.  For
some unimodular matrix `U` that slides the other circles among themselves, the slid system has a
basis of periodic domains that jumps by the identity matrix across `m` and some other circles.  A
functional `v` of the jumps across the first system is zero on the domains of these other circles
but for one. -/
theorem exists_adaptedBasis (hS : _root_.Surface.IsOfType S g 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) {m : Fin g} {P₀ : S → ℤ}
    (hP₀ : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P₀)
    (h₁ : ∀ θ, b m (Circle.exp θ) ∉ circleSet a → HasJump P₀ (b m) θ 1) (v : Fin g → ℤ) :
    ∃ (U : Matrix (Fin g) (Fin g) ℤ) (k : ℕ) (e : Fin (k + 1) ↪ Fin g), IsUnit U.det ∧
      U m = Pi.single m 1 ∧ (∀ j ≠ m, U j m = 0) ∧ e (Fin.last k) = m ∧
      ∀ (b' : Fin g → Circle → S) (hb' : IsAttachingFamily b' z) (s : Fin g → ℤ),
        IsTransversePair a b' → (∀ j, s j * s j = 1) →
        (∀ j (u : C(S, Circle)), Circle.degree (u.comp ⟨b' j, hb'.isCurveFamily.continuous j⟩) =
          s j * ∑ l, U j l * Circle.degree (u.comp ⟨b l, hb.isCurveFamily.continuous l⟩)) →
        ∃ (P : Fin (k + 1) → S → ℤ) (c : Fin (k + 1) → ℤ),
          (∀ q, IsPeriodicDomain univ (circleSet a) (circleSet b') {z} (P q)) ∧
          (∀ p q θ, b' (e p) (Circle.exp θ) ∉ circleSet a →
            HasJump (P q) (b' (e p)) θ (if p = q then 1 else 0)) ∧
          (∀ f : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b') {z} f →
            ∃ n : Fin (k + 1) → ℤ, ∀ x ∉ circleSet a ∪ circleSet b', f x = ∑ q, n q * P q x) ∧
          (∀ i j : Fin k, c i.castSucc ≠ 0 → c j.castSucc ≠ 0 → i = j) ∧
          ∀ q x, (∀ i θ, a i (Circle.exp θ) ∉ circleSet b' → HasJump (P q) (a i) θ (x i)) →
            x ⬝ᵥ v = c q := by
  have := hS.connectedSpace
  obtain ⟨w, hw⟩ := exists_degree_eq hS ha v
  obtain ⟨x₀, y₀, hxy, -, hy₀, -⟩ := exists_null_jumps hS ha hb hab hP₀
  have hm : y₀ m = 1 := by
    obtain ⟨θ, hθ⟩ := DomainDetermines.exists_angle_notMem hb.isCurveFamily ha.isCurveFamily
      (isTransversePair_comm hab).crosses m
    have hθ' : b m (Circle.exp θ) ∉ circleSet a := fun h =>
      let ⟨j, hj⟩ := mem_iUnion.1 h; hθ j hj
    exact (hy₀ m θ hθ').unique (h₁ θ hθ')
  obtain ⟨U, k, e, v', hU, hUm, hU0, hem, hv, hve, hker, hone⟩ := exists_adapted_vector
    (hxy.mulVec_eq_zero ha hb hab) hm
    fun j => Circle.degree (w.comp ⟨b j, hb.isCurveFamily.continuous j⟩)
  refine ⟨U, k, e, hU, hUm, hU0, hem, fun b' hb' s hab' hs hd => ?_⟩
  obtain ⟨x, y, hx, hyi, hbasis, -, hdeg⟩ := exists_nullBasis hS ha hb hab hb' hab' hs hd hv hve
    hker
  obtain ⟨P, hP, hPj, hspan⟩ := exists_periodicBasis_of_null hS ha hb' hab' hx hyi hbasis
  refine ⟨P, fun q => -s (e q) * (v' q ⬝ᵥ U *ᵥ fun j =>
    Circle.degree (w.comp ⟨b j, hb.isCurveFamily.continuous j⟩)), hP, hPj, hspan,
    fun i j hi hj => hone i j (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj),
    fun q x₁ hx₁ => ?_⟩
  obtain ⟨x', y', hxy', hx', hy', -⟩ := exists_null_jumps hS ha hb' hab' (hP q)
  have hxx : x₁ = x' := funext fun i => by
    obtain ⟨θ, hθ⟩ := DomainDetermines.exists_angle_notMem ha.isCurveFamily hb'.isCurveFamily
      hab'.crosses i
    have hθ' : a i (Circle.exp θ) ∉ circleSet b' := fun h =>
      let ⟨j, hj⟩ := mem_iUnion.1 h; hθ j hj
    exact (hx₁ i θ hθ').unique (hx' i θ hθ')
  have hyq (p) : y' (e p) = if p = q then 1 else 0 := by
    obtain ⟨θ, hθ⟩ := DomainDetermines.exists_angle_notMem hb'.isCurveFamily ha.isCurveFamily
      (isTransversePair_comm hab').crosses (e p)
    have hθ' : b' (e p) (Circle.exp θ) ∉ circleSet a := fun h =>
      let ⟨j, hj⟩ := mem_iUnion.1 h; hθ j hj
    exact (hy' _ θ hθ').unique (hPj p q θ hθ')
  refine Eq.trans ?_ (hdeg q w)
  rw [hxx, (hbasis x' y' hxy').1]
  simp only [hyq, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    dotProduct, hw]

end RefinedNotions.OpenBookClass

end
