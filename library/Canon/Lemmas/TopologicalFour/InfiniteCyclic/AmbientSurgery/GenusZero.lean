/-
A surface with one boundary circle and only null maps to the circle has genus zero.
-/
import Canon.Lemmas.Surface.StandardCup
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.BruschlinskySurgery

/-!
# Genus zero from maps to the circle

On the standard surface of positive genus the angle round the first hole is not null.  If every
map to the circle on the surface with one open disc removed is null, so is this angle, as its
logarithm extends over the disc.  So such a surface has genus zero.

## Main results

* `TopologicalFour.InfiniteCyclic.genus_eq_zero_of_forall_isNull`.
-/

open Set Metric Topology Bruschlinsky

noncomputable section

namespace TopologicalFour.InfiniteCyclic

/-- The angle round a hole of the standard surface has no logarithm. -/
theorem not_isNull_angleDir {g : ℕ} (i : Fin g) : ¬ IsNull (Surface.angleDir g i) := by
  classical
  rintro ⟨F, hF⟩
  set c : Fin g → ℝ := fun i => -1 + (2 * (i : ℝ) + 1) / g
  have h := Surface.isHoleData_standard g
  have hne : ∀ q : ↥(Surface.standard g), ContinuousLog.doubleAngle c i q.1 ≠ 0 := fun q =>
    ContinuousLog.doubleAngle_ne_zero h i q.2
  let Φ : ↥(Surface.standard g) → ℂ := fun q =>
    ((Real.log ‖ContinuousLog.doubleAngle c i q.1‖ : ℝ) : ℂ) + ((F q : ℝ) : ℂ) * Complex.I
  have hΦ : Continuous Φ := (Complex.continuous_ofReal.comp
    (((ContinuousLog.continuous_doubleAngle c i).comp continuous_subtype_val).norm.log
      fun q => norm_ne_zero_iff.2 (hne q))).add
    ((Complex.continuous_ofReal.comp F.continuous).mul continuous_const)
  have := (ContinuousLog.eq_zero_of_prod_zpow_eq_exp_double h (Pi.single i 1) 0 Φ hΦ
    fun q => ?_).1
  · simpa using congrFun this i
  · have hunit : ContinuousLog.doubleAngle c i q.1 /
        ((‖ContinuousLog.doubleAngle c i q.1‖ : ℝ) : ℂ) =
        Complex.exp (((F q : ℝ) : ℂ) * Complex.I) :=
      (congrArg (fun z : Circle => (z : ℂ)) (hF q)).trans (Circle.coe_exp _)
    rw [div_eq_iff (by simpa using hne q)] at hunit
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
      (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, zpow_one]
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one, Φ, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne q))]
    linear_combination hunit

/-- A surface of type `(g, 1, 0)` on which every map to the circle is null has genus zero. -/
theorem genus_eq_zero_of_forall_isNull {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : Surface.IsOfType S g 1 0) (hn : ∀ u : C(S, Circle), IsNull u) : g = 0 := by
  classical
  by_contra hg
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := h
  obtain rfl := Finset.card_eq_zero.1 hP
  have : CompactSpace ↥(Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.StandardModel.isCompact_carrier g)
  set K : Set ↥(Surface.standard g) :=
    ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset ↥(Surface.standard g)) : Set _))ᶜ with hK
  set E : Set ↥(Surface.standard g) := D 0 '' closedBall 0 1 with hE
  have hKc : IsClosed K := by
    rw [hK, Finset.coe_empty, union_empty]
    exact (isOpen_iUnion fun j => (hD j).isOpenMap _ isOpen_ball).isClosed_compl
  have hKE : E ∩ K = D 0 '' sphere 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hx⟩
      refine ⟨v, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hv).eq_of_not_lt
        fun hlt => hx (Or.inl (mem_iUnion.2 ⟨0, v, mem_ball_zero_iff.2 hlt, rfl⟩))), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨v, sphere_subset_closedBall hv, rfl⟩, ?_⟩
      simp only [hK, Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion]
      rintro ⟨j, w, hw, hjw⟩
      rw [Subsingleton.elim j 0] at hjw
      rw [(hD 0).injective hjw, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hw
      exact lt_irrefl _ hw
  let i₀ : Fin g := ⟨0, Nat.pos_of_ne_zero hg⟩
  let u : C(↥(univ : Set ↥(Surface.standard g)), Circle) :=
    (Surface.angleDir g i₀).comp ⟨Subtype.val, continuous_subtype_val⟩
  let ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ E :=
    (hD 0).isEmbedding.homeomorphImage _
  have hnullE : ∀ v : C(↥E, Circle), IsNull v := fun v => by
    have : ContractibleSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have := (isNull_of_contractibleSpace (v.comp ⟨ψ, ψ.continuous⟩)).comp
      ⟨ψ.symm, ψ.symm.continuous⟩
    convert this using 1
    ext x
    simp
  have hsph : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (isPathConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 zero_le_one).isConnected.isPreconnected
  have hnull := isNull_of_isNull_inter_of_caps (X := K) (X' := univ) (D₁ := E) (D₂ := ∅)
    hKc.isCompact isCompact_univ ((isCompact_closedBall _ _).image (hD 0).continuous)
    isCompact_empty ?_ (subset_univ _) (disjoint_bot_right) hnullE
    (fun v => ⟨0, fun x => x.2.elim⟩)
    (by rw [hKE]; exact hsph.image _ (hD 0).continuous.continuousOn)
    (by rw [empty_inter]; exact isPreconnected_empty) u ?_
  · refine not_isNull_angleDir i₀ ?_
    obtain ⟨F, hF⟩ := hnull
    exact ⟨F.comp ⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩, fun x => hF ⟨x, mem_univ x⟩⟩
  · intro x _
    by_cases hx : x ∈ K
    · exact Or.inl hx
    · simp only [hK, Finset.coe_empty, union_empty, mem_compl_iff, not_not, mem_iUnion] at hx
      obtain ⟨j, v, hv, rfl⟩ := hx
      rw [Subsingleton.elim j 0]
      exact Or.inr (Or.inl ⟨v, ball_subset_closedBall hv, rfl⟩)
  · let j : C(↥(K ∩ univ), ↥K) := ⟨fun x => ⟨x, x.2.1⟩, by fun_prop⟩
    have := ((hn (((Surface.angleDir g i₀).comp ⟨Subtype.val, continuous_subtype_val⟩).comp
      ⟨e, e.continuous⟩)).comp ⟨e.symm, e.symm.continuous⟩).comp j
    convert this using 1
    ext x
    simp [u, j]

end TopologicalFour.InfiniteCyclic
