/-
Pushing the complement of a link onto an adapted exterior.
-/
import Canon.Knot.AdaptedExterior
import Mathlib.Topology.UnitInterval

/-!
# The radial push onto an adapted exterior

The complement of a link deforms onto an exterior adapted to a surface along the radii of the
tubes, fixing the exterior and keeping the surface.

## Main results

* `SkeinStructure.exists_radialPush`
-/

open scoped Manifold unitInterval
open Metric Set

namespace SkeinStructure

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- An adapted exterior misses the link. -/
theorem exterior_subset_compl_carrier (h : L.IsExteriorAdaptedTo F E) : E ⊆ L.carrierᶜ := by
  obtain ⟨ν, -, hcore, -, -, rfl⟩ := h
  intro x hx hxL
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxL
  rw [← hcore i] at hi
  obtain ⟨p, hp, rfl⟩ := hi
  exact hx (mem_iUnion.2 ⟨i, p, by simp [show p.2 = 0 from hp], rfl⟩)

/-- The complement of a link deforms onto an exterior adapted to a surface by a deformation that
fixes the exterior and keeps the surface and its complement. -/
theorem exists_radialPush (h : L.IsExteriorAdaptedTo F E) :
    ∃ G : C(I × ↥(L.carrierᶜ), ↥(L.carrierᶜ)), (∀ x, G (0, x) = x) ∧
      (∀ x, (G (1, x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ E) ∧
      (∀ t (x : ↥(L.carrierᶜ)), (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ E →
        G (t, x) = x) ∧
      (∀ t (x : ↥(L.carrierᶜ)), (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ F →
        (G (t, x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ F) ∧
      ∀ t (x : ↥(L.carrierᶜ)), (G (t, x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ F →
        (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ F := by
  classical
  obtain ⟨ν, hν, hcore, hdis, hF, rfl⟩ := h
  set E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (⋃ i, ν i '' {p | ‖p.2‖ < 1})ᶜ with hE
  have huniq : ∀ {i j y y'}, ν i y = ν j y' → i = j ∧ y = y' := by
    intro i j y y' e
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.1 (hdis hne) (mem_range_self y) ⟨y', e.symm⟩
    subst hij
    exact ⟨rfl, (hν i).injective e⟩
  have hlink : ∀ i y, ν i y ∈ L.carrier ↔ y.2 = 0 := by
    intro i y
    refine ⟨fun hy => ?_, fun hy => mem_iUnion.2 ⟨i, (hcore i).subset ⟨y, hy, rfl⟩⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rw [← hcore j] at hj
    obtain ⟨y', hy', e⟩ := hj
    rw [← (huniq e).2]
    exact hy'
  have hext : ∀ i y, ν i y ∈ E ↔ 1 ≤ ‖y.2‖ := by
    intro i y
    rw [hE, mem_compl_iff, mem_iUnion]
    refine ⟨fun hy => not_lt.1 fun hlt => hy ⟨i, y, hlt, rfl⟩, ?_⟩
    rintro hy ⟨j, y', hy', e⟩
    rw [(huniq e).2] at hy'
    exact not_lt.2 hy hy'
  -- the radial stretching of a punctured disc
  let c : ℝ → ℂ → ℝ := fun t w => 1 - t + t * ‖w‖⁻¹
  have hnorm : ∀ (t : I) (w : ℂ), w ≠ 0 →
      ‖((c t w : ℝ) : ℂ) * w‖ = (1 - (t : ℝ)) * ‖w‖ + t := by
    intro t w hw
    have h0 : 0 ≤ c t w := add_nonneg (sub_nonneg.2 t.2.2)
      (mul_nonneg t.2.1 (inv_nonneg.2 (norm_nonneg w)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, add_mul, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), mul_one]
  let g : I × ↥(L.carrierᶜ) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun a =>
    if hx : ∃ q : Fin n × Circle × ℂ, ‖q.2.2‖ ≤ 1 ∧ ν q.1 q.2 = a.2 then
      ν hx.choose.1 (hx.choose.2.1, ((c a.1 hx.choose.2.2 : ℝ) : ℂ) * hx.choose.2.2)
    else a.2
  have hne : ∀ {a : I × ↥(L.carrierᶜ)} {i y}, ν i y = a.2 → y.2 ≠ 0 := fun {a i y} e hy =>
    a.2.2 (e ▸ (hlink i y).2 hy)
  have htube : ∀ (a : I × ↥(L.carrierᶜ)) i y, ‖y.2‖ ≤ 1 → ν i y = a.2 →
      g a = ν i (y.1, ((c a.1 y.2 : ℝ) : ℂ) * y.2) := by
    intro a i y hy e
    have hx : ∃ q : Fin n × Circle × ℂ, ‖q.2.2‖ ≤ 1 ∧ ν q.1 q.2 = a.2 := ⟨(i, y), hy, e⟩
    obtain ⟨h1, h2⟩ := huniq (hx.choose_spec.2.trans e.symm)
    simp only [g, dif_pos hx]
    rw [h1, h2]
  have hfix : ∀ a : I × ↥(L.carrierᶜ), (a.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ E →
      g a = a.2 := by
    intro a ha
    by_cases hx : ∃ q : Fin n × Circle × ℂ, ‖q.2.2‖ ≤ 1 ∧ ν q.1 q.2 = a.2
    · obtain ⟨⟨i, y⟩, hy, e⟩ := hx
      have h1 : ‖y.2‖ = 1 := le_antisymm hy ((hext i y).1 (e ▸ ha))
      rw [htube a i y hy e, show c a.1 y.2 = 1 by simp [c, h1], Complex.ofReal_one, one_mul]
      exact e
    · exact dif_neg hx
  have hcases : ∀ a : I × ↥(L.carrierᶜ),
      ((a.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ E) ∨
        ∃ i y, ‖y.2‖ ≤ 1 ∧ ν i y = a.2 := by
    intro a
    refine or_iff_not_imp_left.2 fun ha => ?_
    obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 (not_not.1 ha)
    exact ⟨i, y, (show ‖y.2‖ < 1 from hy).le, e⟩
  have hmem : ∀ a, g a ∈ L.carrierᶜ := by
    intro a
    rcases hcases a with ha | ⟨i, y, hy, e⟩
    · rw [hfix a ha]; exact a.2.2
    · rw [htube a i y hy e]
      intro h0
      have h0 := congrArg norm ((hlink _ _).1 h0)
      rw [hnorm a.1 y.2 (hne e), norm_zero] at h0
      rcases (show (0 : ℝ) ≤ a.1 from a.1.2.1).eq_or_lt with ht | ht
      · exact hne e (norm_eq_zero.1 (by rw [← ht] at h0; linarith))
      · nlinarith [norm_nonneg y.2, a.1.2.2]
  have hg : Continuous g := by
    have hE' : IsClosed E := (isOpen_iUnion fun i => (hν i).isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).isClosed_compl
    let T : Fin n → Set (I × ↥(L.carrierᶜ)) := fun i =>
      (fun a => (a.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⁻¹' (ν i '' {y | ‖y.2‖ ≤ 1})
    have hT : ∀ i, IsClosed (T i) := fun i => by
      refine IsClosed.preimage (by fun_prop) (IsCompact.isClosed ?_)
      rw [show {y : Circle × ℂ | ‖y.2‖ ≤ 1} = univ ×ˢ closedBall (0 : ℂ) 1 by
        ext y; simp]
      exact (isCompact_univ.prod (isCompact_closedBall 0 1)).image (hν i).continuous
    refine (locallyFinite_of_finite fun o : Option (Fin n) =>
      o.elim ((fun a => (a.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⁻¹' E) T).continuous
      (eq_univ_of_forall fun a => ?_) (fun o => ?_) fun o => ?_
    · rcases hcases a with ha | ⟨i, y, hy, e⟩
      · exact mem_iUnion.2 ⟨none, ha⟩
      · exact mem_iUnion.2 ⟨some i, y, hy, e⟩
    · cases o with
      | none => exact hE'.preimage (by fun_prop)
      | some i => exact hT i
    · cases o with
      | none => exact ((continuous_subtype_val.comp continuous_snd).continuousOn).congr hfix
      | some i =>
        let e := (hν i).toOpenPartialHomeomorph (ν i)
        have hinv : ∀ y, e.symm (ν i y) = y := fun y => e.left_inv (mem_univ y)
        have hcomp : ContinuousOn
            (fun a : I × ↥(L.carrierᶜ) => e.symm (a.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
            (T i) := by
          refine e.continuousOn_symm.comp (by fun_prop) ?_
          rintro a ⟨y, -, hy⟩
          rw [← hy]
          exact e.map_source (mem_univ y)
        refine ((hν i).continuous.comp_continuousOn (hcomp.fst.prodMk
          ((Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.add ((continuousOn_const (c := (1 : ℝ))).sub
              (continuous_subtype_val.comp continuous_fst).continuousOn)
              ((continuous_subtype_val.comp continuous_fst).continuousOn.mul
                (hcomp.snd.norm.inv₀ ?_)))).mul hcomp.snd))).congr ?_
        · rintro a ⟨y, -, hy⟩
          have hy : ν i y = a.2 := hy
          rw [← hy, hinv]
          exact norm_ne_zero_iff.2 (hne hy)
        · rintro a ⟨y, hy, hya⟩
          have hya : ν i y = a.2 := hya
          simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply]
          rw [htube a i y hy hya, ← hya, hinv]
  refine ⟨⟨fun a => ⟨g a, hmem a⟩, hg.subtype_mk hmem⟩, fun x => Subtype.ext ?_, fun x => ?_,
    fun t x hx => Subtype.ext (hfix (t, x) hx), fun t x hx => ?_, fun t x hx => ?_⟩
  · change g (0, x) = _
    rcases hcases (0, x) with ha | ⟨i, y, hy, e⟩
    · exact hfix _ ha
    · rw [htube _ i y hy e, show c ((0 : I) : ℝ) y.2 = 1 by simp [c], Complex.ofReal_one, one_mul]
      exact e
  · change g (1, x) ∈ E
    rcases hcases (1, x) with ha | ⟨i, y, hy, e⟩
    · rw [hfix _ ha]; exact ha
    · rw [htube _ i y hy e, hext, hnorm 1 y.2 (hne e)]
      simp
  · change g (t, x) ∈ F
    rcases hcases (t, x) with ha | ⟨i, y, hy, e⟩
    · rw [hfix _ ha]; exact hx
    · rw [htube _ i y hy e]
      obtain ⟨u, hu⟩ := hF i
      have hw := (hu y.1 y.2 hy).1 ((show ν i (y.1, y.2) = _ from e) ▸ hx)
      have hn := hnorm t y.2 (hne e)
      refine (hu y.1 _ ?_).2 ?_
      · rw [hn]
        nlinarith [t.2.2, t.2.1]
      · rw [hn]
        have h2 : c t y.2 * ‖y.2‖ = (1 - (t : ℝ)) * ‖y.2‖ + t := by
          simp only [c, add_mul, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne e)), mul_one]
        rw [← h2, Complex.ofReal_mul, mul_assoc, ← hw]
  · replace hx : g (t, x) ∈ F := hx
    rcases hcases (t, x) with ha | ⟨i, y, hy, e⟩
    · rwa [hfix _ ha] at hx
    · rw [htube _ i y hy e] at hx
      obtain ⟨u, hu⟩ := hF i
      have hn := hnorm t y.2 (hne e)
      have hny := norm_pos_iff.2 (hne e)
      have h2 : c t y.2 * ‖y.2‖ = (1 - (t : ℝ)) * ‖y.2‖ + t := by
        simp only [c, add_mul, mul_assoc, inv_mul_cancel₀ hny.ne', mul_one]
      have hw := (hu y.1 _ (by rw [hn]; nlinarith [t.2.2, t.2.1])).1 hx
      rw [hn, ← h2, Complex.ofReal_mul, mul_assoc] at hw
      have hc : 0 < c t y.2 := pos_of_mul_pos_left (by
        rw [h2]
        rcases t.2.1.eq_or_lt with h | h
        · rw [← h]; simpa using hny
        · nlinarith [t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) hny.le]) hny.le
      change (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ F
      rw [← show ν i (y.1, y.2) = _ from e]
      exact (hu y.1 y.2 hy).2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne') hw)

end SkeinStructure
