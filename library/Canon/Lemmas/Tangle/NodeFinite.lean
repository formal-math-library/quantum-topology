/-
A member of a family of tangles with nondegenerate defects and generic heights has finitely many
nodes, hence finitely many levels that are not regular, and it is cut into slabs with at most
one exceptional level.
-/
import Canon.Lemmas.Tangle.HeightLevels
import Canon.Lemmas.Tangle.IsolatedCrossings

/-!
# Finitely many nodes at every time

Let `G` be a smooth family of tangles whose defects are nondegenerate and whose heights are
generic at the time `e`; the time may be an event time. This file shows that the projection of
the member `G e` has finitely many nodes, so that all but finitely many of its levels are
regular.

The critical points of the height of a component are isolated: at each of them the second or
the third derivative of the height does not vanish. The pairs of parameters of the unit
interval that give two points of the member over one point of the plane accumulate at no pair
`z`: if `z` gives two different points of the member with transversal projected velocities, the
two branches do not meet near `z`; if the velocities are parallel, `z` is a nondegenerate
tangency, which is isolated at its time (`Reidemeister.Smooth.exists_tangency`); and if `z`
gives one point of the member, the projection is injective near it at this time, also at a
nondegenerate cusp (`Reidemeister.Smooth.exists_cusp`).

## Main results

* `TangleB.finite_setOf_crossing`: finitely many pairs of parameters over double points.
* `TangleB.HasGenericHeights.finite_setOf_isNodeOver`: finitely many nodes.
* `TangleB.HasGenericHeights.finite_setOf_not_isLevelWord`: all but finitely many levels are
  regular.
* `TangleB.slab_induction`: a property of pairs of
  levels that holds for the slabs with at most one exceptional level and passes to unions of
  adjacent slabs holds for all slabs between regular levels.
-/

open Set Filter Topology Reidemeister Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ} {G : ℝ → TangleB a c} {e : ℝ}

/-! ### Parameters with the same image at one time -/

/-- At the time of a nondegenerate cusp of the projection of a component, two parameters near
the cusp that have the same image in the plane give the same point of the tangle. -/
theorem eventually_familyCurve_eq_of_cusp (hG : IsSmoothFamily G) {k : Fin a ⊕ Fin c} {t₀ : ℝ}
    (h0 : deriv (projCurve G k e) t₀ = 0)
    (hnd : Function.Injective (fderiv ℝ (cuspMap (projCurve G k)) (e, t₀)))
    (h23 : det2 (iteratedDeriv 2 (projCurve G k e) t₀)
      (iteratedDeriv 3 (projCurve G k e) t₀) ≠ 0)
    {X : Type*} {l : Filter X} {σ₁ σ₂ : X → ℝ} {t₁ t₂ : ℝ} {m₁ m₂ : ℤ}
    (hσ₁ : Tendsto σ₁ l (𝓝 t₁)) (hσ₂ : Tendsto σ₂ l (𝓝 t₂))
    (h₁ : t₁ + m₁ * familyPeriod k = t₀) (h₂ : t₂ + m₂ * familyPeriod k = t₀) :
    ∀ᶠ x in l, projCurve G k e (σ₁ x) = projCurve G k e (σ₂ x) →
      familyCurve G k e (σ₁ x) = familyCurve G k e (σ₂ x) := by
  obtain ⟨κ, -, H⟩ := exists_cusp isAreaForm_det2L (hG.contDiff_projCurve k) h0 hnd
    (by rwa [det2L_apply])
  obtain ⟨δ, hδ, -, ε, hε, -, hinj, -⟩ := H 1 one_pos
  have hI := hinj e (by simpa using hε) (by simp)
  filter_upwards [eventually_add_int_mul_mem_Icc hσ₁ h₁ hδ,
    eventually_add_int_mul_mem_Icc hσ₂ h₂ hδ] with x hw₁ hw₂ heq
  have hper := periodic_projCurve G k e
  refine familyCurve_eq_of_add_int_mul_eq G k e (hI hw₁ hw₂ ?_)
  rw [hper.int_mul m₁, hper.int_mul m₂]
  exact heq

/-- In a family with nondegenerate defects, two parameter points near parameter points that
give the same point of the tangle, with the same image in the plane at the same time, give the
same point of the tangle. -/
theorem eventually_familyCurve_eq_of_familyCurve_eq (hG : IsSmoothFamily G)
    (hd : HasNondegenerateDefects G e) {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ familyDomain k₁) (ht₂ : t₂ ∈ familyDomain k₂)
    (hsp : familyCurve G k₁ e t₁ = familyCurve G k₂ e t₂)
    {X : Type*} {l : Filter X} {σ₁ σ₂ : X → ℝ}
    (hσ₁ : Tendsto σ₁ l (𝓝 t₁)) (hσ₂ : Tendsto σ₂ l (𝓝 t₂)) :
    ∀ᶠ x in l, projCurve G k₁ e (σ₁ x) = projCurve G k₂ e (σ₂ x) →
      familyCurve G k₁ e (σ₁ x) = familyCurve G k₂ e (σ₂ x) := by
  obtain ⟨rfl, m, hm⟩ := sameParam_of_familyCurve_eq G e ht₁ ht₂ hsp
  have h₁ : t₁ + ((0 : ℤ) : ℝ) * familyPeriod k₁ = t₁ := by simp
  have h₂ : t₂ + (m : ℝ) * familyPeriod k₁ = t₁ := by linarith
  by_cases hv : deriv (projCurve G k₁ e) t₁ = 0
  · obtain ⟨hinj, h23⟩ := hd.cusp k₁ t₁ ht₁ hv
    exact eventually_familyCurve_eq_of_cusp hG hv hinj h23 hσ₁ hσ₂ h₁ h₂
  · exact eventually_familyCurve_eq_of_deriv_ne_zero hG hv (τ := fun _ => e)
      tendsto_const_nhds hσ₁ hσ₂ h₁ h₂

/-! ### Finitely many double points and critical points -/

/-- At a time with nondegenerate defects, two components of the member have finitely many
pairs of parameters in the unit interval that give different points of the tangle over one
point of the plane. -/
theorem finite_setOf_crossing (hG : IsSmoothFamily G) (hd : HasNondegenerateDefects G e)
    (k₁ k₂ : Fin a ⊕ Fin c) :
    {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      familyCurve G k₁ e z.1 ≠ familyCurve G k₂ e z.2 ∧
      projCurve G k₁ e z.1 = projCurve G k₂ e z.2}.Finite := by
  refine finite_of_forall_eventually_notMem (isCompact_Icc.prod isCompact_Icc)
    (fun z hz => hz.1) fun z hz => ?_
  obtain ⟨ht₁, ht₂⟩ := hz
  have hd₁ := mem_familyDomain_of_mem_Icc k₁ ht₁
  have hd₂ := mem_familyDomain_of_mem_Icc k₂ ht₂
  by_cases hsp : familyCurve G k₁ e z.1 = familyCurve G k₂ e z.2
  · have key := eventually_familyCurve_eq_of_familyCurve_eq hG hd hd₁ hd₂ hsp (l := 𝓝 z)
      (σ₁ := Prod.fst) (σ₂ := Prod.snd) (continuous_fst.tendsto z) (continuous_snd.tendsto z)
    refine (key.mono ?_).filter_mono nhdsWithin_le_nhds
    intro z' hz' hmem
    exact hmem.2.1 (hz' hmem.2.2)
  by_cases hp : projCurve G k₁ e z.1 = projCurve G k₂ e z.2
  · by_cases hdet : det2 (deriv (projCurve G k₁ e) z.1) (deriv (projCurve G k₂ e) z.2) = 0
    · have hv₁ : deriv (projCurve G k₁ e) z.1 ≠ 0 := fun h0 =>
        hsp (hd.cusp_alone k₁ z.1 k₂ z.2 hd₁ hd₂ h0 hp.symm).symm
      obtain ⟨κ, -, H⟩ := exists_tangency isAreaForm_det2L (hG.contDiff_projCurve k₁)
        (hG.contDiff_projCurve k₂) hp hv₁ (by rwa [det2L_apply])
        (hd.tangency k₁ z.1 k₂ z.2 hd₁ hd₂ hsp hp hdet)
      obtain ⟨δ, hδ, -, ε, hε, hiso, -⟩ := H 1 one_pos
      have hnb : ∀ᶠ z' : ℝ × ℝ in 𝓝 z, |z'.1 - z.1| < δ ∧ |z'.2 - z.2| < δ := by
        have h1 : ∀ᶠ z' : ℝ × ℝ in 𝓝 z, |z'.1 - z.1| < δ := by
          have := (continuous_fst.tendsto z).eventually (Metric.ball_mem_nhds z.1 hδ)
          simpa [Real.dist_eq] using this
        have h2 : ∀ᶠ z' : ℝ × ℝ in 𝓝 z, |z'.2 - z.2| < δ := by
          have := (continuous_snd.tendsto z).eventually (Metric.ball_mem_nhds z.2 hδ)
          simpa [Real.dist_eq] using this
        exact h1.and h2
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hnb] with z' hz' hne hmem
      obtain ⟨e1, e2⟩ := hiso z'.1 z'.2 hz'.1 hz'.2 hmem.2.2
      exact hne (Prod.ext e1 e2)
    · have hs₁ : ContDiff ℝ ∞ (projCurve G k₁ e) :=
        contDiff_moving_right (hG.contDiff_projCurve k₁) e
      have hs₂ : ContDiff ℝ ∞ (projCurve G k₂ e) :=
        contDiff_moving_right (hG.contDiff_projCurve k₂) e
      have key := eventually_ne_of_det2_ne_zero (hs₁.differentiable (by simp) z.1).hasDerivAt
        (hs₂.differentiable (by simp) z.2).hasDerivAt hdet
      rw [eventually_nhdsWithin_iff]
      filter_upwards [key] with z' hz' hne hmem
      exact hz' hne hmem.2.2.symm
  · have hopen : ∀ᶠ z' : ℝ × ℝ in 𝓝 z, projCurve G k₁ e z'.1 ≠ projCurve G k₂ e z'.2 :=
      (isOpen_ne_fun ((continuous_projCurve G k₁ e).comp continuous_fst)
        ((continuous_projCurve G k₂ e).comp continuous_snd)).mem_nhds hp
    refine (hopen.mono ?_).filter_mono nhdsWithin_le_nhds
    intro z' hz' hmem
    exact hz' hmem.2.2

/-- A component of a member of a smooth family with generic heights has finitely many critical
points of the height with parameter in the unit interval. -/
theorem HasGenericHeights.finite_setOf_crit (hh : HasGenericHeights G e) (hG : IsSmoothFamily G)
    (k : Fin a ⊕ Fin c) : {t ∈ Icc (0 : ℝ) 1 | (deriv ((G e).comp k) t).2.2 = 0}.Finite := by
  have hds : ContDiff ℝ ∞ (deriv fun τ => ((G e).comp k τ).2.2) :=
    (contDiff_infty_iff_deriv.1 ((G e).contDiff_comp_height k)).2
  have hfin := finite_level_of_iteratedDeriv_ne_zero hds (z := 0) (a := 0) (b := 1)
    fun t ht h0 => by
      rw [(G e).deriv_comp_height] at h0
      by_cases h2 : iteratedDeriv 2 (fun τ => ((G e).comp k τ).2.2) t = 0
      · refine ⟨1, ?_⟩
        rw [← iteratedDeriv_succ', ← snd_iteratedDeriv_projCurve]
        exact (hh.isBirthEvent hG (mem_familyDomain_of_mem_Icc k ht)
          (by rw [snd_deriv_projCurve]; exact h0)
          (by rw [snd_iteratedDeriv_projCurve]; exact h2)).deriv3_ne_zero
      · refine ⟨0, ?_⟩
        rw [← iteratedDeriv_succ']
        exact h2
  refine hfin.subset fun t ht => ⟨ht.1, ?_⟩
  show deriv (fun τ => ((G e).comp k τ).2.2) t = 0
  rw [(G e).deriv_comp_height]
  exact ht.2

/-- A member of a smooth family with nondegenerate defects and generic heights has finitely
many points that are critical points of the height or lie over a point of the plane together
with another point of the member. -/
theorem HasGenericHeights.finite_setOf_node_jets (hh : HasGenericHeights G e)
    (hG : IsSmoothFamily G) (hd : HasNondegenerateDefects G e) :
    {j | j ∈ (G e).jets ∧
      (j.2.2.2 = 0 ∨ ∃ j' ∈ (G e).jets, j'.1 ≠ j.1 ∧ proj j'.1 = proj j.1)}.Finite := by
  have h1 := fun k => (hh.finite_setOf_crit hG k).image
    fun t => ((G e).comp k t, deriv ((G e).comp k) t)
  have h2 := fun k₁ k₂ => (finite_setOf_crossing hG hd k₁ k₂).image
    fun z : ℝ × ℝ => ((G e).comp k₁ z.1, deriv ((G e).comp k₁) z.1)
  refine ((finite_iUnion h1).union (finite_iUnion fun k₁ => finite_iUnion (h2 k₁))).subset ?_
  rintro j ⟨hj, h0 | ⟨j', hj', hne, hp⟩⟩
  · obtain ⟨k, t, ht, rfl⟩ := (G e).mem_jets_iff_comp.1 hj
    exact Or.inl (mem_iUnion.2 ⟨k, t, ⟨ht, h0⟩, rfl⟩)
  · obtain ⟨k, t, ht, rfl⟩ := (G e).mem_jets_iff_comp.1 hj
    obtain ⟨k', t', ht', rfl⟩ := (G e).mem_jets_iff_comp.1 hj'
    refine Or.inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨k', (t, t'), ⟨⟨ht, ht'⟩, ?_, ?_⟩, rfl⟩⟩)
    · rw [← comp_eq_familyCurve, ← comp_eq_familyCurve]
      exact Ne.symm hne
    · show proj (familyCurve G k e t) = proj (familyCurve G k' e t')
      rw [← comp_eq_familyCurve, ← comp_eq_familyCurve]
      exact hp.symm

/-- **Finitely many nodes.**  The projection of a member of a smooth family with nondegenerate
defects and generic heights has finitely many nodes: critical points of the height and double
points. -/
theorem HasGenericHeights.finite_setOf_isNodeOver (hh : HasGenericHeights G e)
    (hG : IsSmoothFamily G) (hd : HasNondegenerateDefects G e) : {x | IsNodeOver G e x}.Finite := by
  refine ((hh.finite_setOf_node_jets hG hd).image fun j => proj j.1).subset fun x hx => ?_
  obtain ⟨j₀, hj₀, hq, hn⟩ := IsNodeOver.exists_mem_jets hx
  refine ⟨j₀, ⟨hj₀, ?_⟩, hq⟩
  rcases hn with h0 | ⟨j, hj, hne, hjq⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj, hne, hjq.trans hq.symm⟩

/-! ### Regular levels and slabs -/

/-- All but finitely many levels of a member of a smooth family with nondegenerate defects and
generic heights are regular. -/
theorem HasGenericHeights.finite_setOf_not_isLevelWord (hh : HasGenericHeights G e)
    (hG : IsSmoothFamily G) (hd : HasNondegenerateDefects G e) :
    {z | ¬ ∃ l, (G e).IsLevelWord 0 (G e).width z l}.Finite := by
  refine ((hh.finite_setOf_isNodeOver hG hd).image Prod.snd).subset fun z hz => ?_
  by_contra hcon
  exact hz (exists_isLevelWord_of_forall_not_isNodeOver fun x hx hxz => hcon ⟨x, hx, hxz⟩)

/-- **Induction over slabs.**  Let `E` be a finite set of exceptional levels and `R` a set of
regular levels that meets every open interval. A property of pairs of levels holds for every
pair of regular levels, if it holds for the pairs of regular levels with at most one
exceptional level strictly between them and passes from two adjacent pairs to their union. -/
theorem slab_induction {E R : Set ℝ} (hE : E.Finite)
    (hR : ∀ p q : ℝ, p < q → ∃ r ∈ Ioo p q, r ∈ R) {P : ℝ → ℝ → Prop}
    (hstep : ∀ p q, p < q → p ∈ R → q ∈ R → (E ∩ Ioo p q).Subsingleton → P p q)
    (htrans : ∀ p q r, p < q → q < r → p ∈ R → q ∈ R → r ∈ R → P p q → P q r → P p r)
    {p q : ℝ} (hpq : p < q) (hp : p ∈ R) (hq : q ∈ R) : P p q := by
  have hfin : ∀ p q : ℝ, (E ∩ Ioo p q).Finite := fun p q => hE.subset inter_subset_left
  have key : ∀ n : ℕ, ∀ p q, p < q → p ∈ R → q ∈ R → (E ∩ Ioo p q).ncard ≤ n → P p q := by
    intro n
    induction n with
    | zero =>
      intro p q hpq hp hq hn
      refine hstep p q hpq hp hq ?_
      rw [(Set.ncard_eq_zero (hfin p q)).1 (Nat.le_zero.1 hn)]
      exact subsingleton_empty
    | succ n ih =>
      intro p q hpq hp hq hn
      by_cases hs : (E ∩ Ioo p q).Subsingleton
      · exact hstep p q hpq hp hq hs
      · obtain ⟨z₁, hz₁, z₂, hz₂, hlt⟩ : ∃ z₁ ∈ E ∩ Ioo p q, ∃ z₂ ∈ E ∩ Ioo p q, z₁ < z₂ := by
          obtain ⟨x, hx, y, hy, hne⟩ := Set.not_subsingleton_iff.1 hs
          rcases lt_or_gt_of_ne hne with h | h
          · exact ⟨x, hx, y, hy, h⟩
          · exact ⟨y, hy, x, hx, h⟩
        obtain ⟨r, hr, hrR⟩ := hR z₁ z₂ hlt
        have hpr : p < r := hz₁.2.1.trans hr.1
        have hrq : r < q := hr.2.trans hz₂.2.2
        refine htrans p r q hpr hrq hp hrR hq (ih p r hpr hp hrR ?_) (ih r q hrq hrR hq ?_)
        · have hss : E ∩ Ioo p r ⊂ E ∩ Ioo p q :=
            ⟨inter_subset_inter_right _ (Ioo_subset_Ioo_right hrq.le),
              fun h => absurd (h hz₂).2.2 (not_lt.2 hr.2.le)⟩
          have := Set.ncard_lt_ncard hss (hfin p q)
          omega
        · have hss : E ∩ Ioo r q ⊂ E ∩ Ioo p q :=
            ⟨inter_subset_inter_right _ (Ioo_subset_Ioo_left hpr.le),
              fun h => absurd (h hz₁).2.1 (not_lt.2 hr.1.le)⟩
          have := Set.ncard_lt_ncard hss (hfin p q)
          omega
  exact key _ p q hpq hp hq le_rfl

end TangleB
