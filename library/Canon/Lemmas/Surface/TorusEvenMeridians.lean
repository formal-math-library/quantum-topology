/-
Two parallel meridians of the torus form an even diagram.
-/
import Canon.Surface.Even
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Surface.TorusMeridians
import Canon.Lemmas.Surface.TorusMeridianPush
import Canon.Lemmas.Surface.TorusDiscShrink
import Canon.Lemmas.Surface.TorusGridWalk
import Canon.Lemmas.Surface.TorusGridLoop
import Canon.Lemmas.Surface.TorusGridBeside
import Canon.Lemmas.Topology.CircleSignChanges

/-!
# Two parallel meridians of the torus form an even diagram

The two meridians `Circle × {1}` and `Circle × {-1}` of the torus `Circle × Circle` have an even
geometric intersection number with every simple closed curve `β` of the torus
(`Surface.TorusEven.isEvenDiagram_torus_two_meridians`).  No classification of the curves of the
torus is used.

* If `β` bounds a disc, it shrinks into a small neighbourhood of a point
  (`Surface.TorusEven.exists_isotopic_subset_of_boundsDisk`), off a rotated copy of the two
  meridians: the intersection number is zero.
* If `β` does not bound a disc, a closed walk on a fine grid of the torus runs beside it
  (`Surface.TorusEven.exists_walk_of_not_boundsDisk`); a shortest such walk is a simple closed
  curve, isotopic to `β`, that meets the two meridians in finitely many points
  (`Surface.TorusEven.exists_isotopic_finite_inter_two_meridians`).  So the intersection number
  is finite.
* The intersection number is attained by an isotopic copy of `β`
  (`Surface.exists_isotopic_encard_inter_eq`).  In such a copy the curve crosses the two
  meridians at each common point, for a point where it only touches them could be removed by
  pushing a meridian (`Surface.TorusEven.exists_isotopic_two_meridians_inter_subset`); and a
  closed curve crosses the two meridians, which together separate the torus into two halves, an
  even number of times (`Surface.TorusEven.even_ncard_zeros_of_sign_changes`).
-/

open Topology Set

namespace Surface.TorusEven

/-! ### Curves beside a curve that does not bound a disc -/

/-- A closed walk on the torus grid of even mesh number `N ≥ 4` which ends at the translate of
its starting point by `N • c`, `c ≠ 0`, and visits no two points that differ by a multiple of
`N`, runs along a simple closed curve that does not bound a disc and meets the two meridians
`Circle × {1}`, `Circle × {-1}` in finitely many points. -/
theorem exists_isSimpleClosedCurve_of_walk {N : ℕ} (hN : 4 ≤ N) (hNe : Even N) {n : ℕ}
    {f : ℕ → ℤ × ℤ} {c : ℤ × ℤ} (hc : c ≠ 0) (hclosed : f n = f 0 + (N : ℤ) • c)
    (hstep : ∀ k < n, IsUnitStep (f (k + 1) - f k))
    (hsimple : ∀ j k, j < k → k < n → ∀ d : ℤ × ℤ, f k ≠ f j + (N : ℤ) • d) :
    IsSimpleClosedCurve (⋃ k ∈ Finset.range n, gridEdge N (f k) (f (k + 1))) ∧
      ¬ BoundsDisk (⋃ k ∈ Finset.range n, gridEdge N (f k) (f (k + 1))) ∧
      ({p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∩
        ⋃ k ∈ Finset.range n, gridEdge N (f k) (f (k + 1))).Finite := by
  obtain ⟨γ, hγ, hr, hcl⟩ := exists_loop_of_walk hN hc hclosed hstep hsimple
  have hemb : IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  refine ⟨hr ▸ isSimpleClosedCurve_range_of_injective γ hγ, ?_, ?_⟩
  · rw [← hr, boundsDisk_range_torus_iff_loopClass_eq_zero hemb, hcl]
    intro h0
    apply hc
    have h1 : c.1 = 0 := by simpa using congrFun h0 0
    have h2 : c.2 = 0 := by simpa using congrFun h0 1
    exact Prod.ext h1 h2
  · rw [inter_iUnion₂]
    exact (Finset.range n).finite_toSet.biUnion fun k hk =>
      finite_two_meridians_inter_gridEdge hN hNe (hstep k (Finset.mem_range.1 hk))

/-- A simple closed curve of the torus that does not bound a disc is isotopic to a curve that
meets the two meridians `Circle × {1}`, `Circle × {-1}` in finitely many points. -/
theorem exists_isotopic_finite_inter_two_meridians {β : Set (Circle × Circle)}
    (hβ : IsSimpleClosedCurve β) (hess : ¬ BoundsDisk β) :
    ∃ β', IsotopicWithCompactSupport β β' ∧
      ({p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∩ β').Finite := by
  obtain ⟨N, hN, hNe, hex⟩ := exists_walk_of_not_boundsDisk hβ hess
  obtain ⟨n, f, c, hc, hclosed, hok, hsimple⟩ := exists_walk_forall_ne
    (N := (N : ℤ)) (ok := fun v w => IsUnitStep (w - v) ∧ Disjoint (gridEdge N v w) β) hex
  obtain ⟨h1, h2, h3⟩ := exists_isSimpleClosedCurve_of_walk hN hNe hc hclosed
    (fun k hk => (hok k hk).1) hsimple
  refine ⟨_, IsotopicWithCompactSupport.of_ambientIsotopic
    (ambientIsotopic_torus_of_disjoint hβ hess h1 h2 ?_), h3⟩
  rw [disjoint_iUnion₂_right]
  intro k hk
  exact ((hok k (Finset.mem_range.1 hk)).2).symm

/-! ### The intersection number with two meridians is even or infinite -/

/-- The geometric intersection number of two parallel meridians of the torus with a simple closed
curve is even, if it is finite. -/
theorem even_or_eq_top_geometricIntersection_two_meridians {β : Set (Circle × Circle)}
    (hβ : IsSimpleClosedCurve β) :
    geometricIntersection {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} β = ⊤ ∨
      ∃ n : ℕ, Even n ∧
        geometricIntersection {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} β = n := by
  by_cases htop : geometricIntersection {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} β = ⊤
  · exact Or.inl htop
  right
  obtain ⟨β', hβ', hcard⟩ :=
    exists_isotopic_encard_inter_eq {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} β
  obtain ⟨e, rfl⟩ := hβ'.exists_homeomorph
  obtain ⟨γ, hγ, hr⟩ := (isSimpleClosedCurve_image_homeomorph e β).2 hβ
  rw [← hr] at hβ' hcard
  have hf : Continuous fun ζ => ((γ ζ).2 : ℂ).im := by
    have := hγ.continuous
    fun_prop
  have himg : γ '' {ζ | ((γ ζ).2 : ℂ).im = 0} =
      {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∩ range γ := by
    ext p
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      exact ⟨(TorusMeridian.im_eq_zero_iff _).1 hζ, mem_range_self ζ⟩
    · rintro ⟨hp, ζ, rfl⟩
      exact ⟨ζ, (TorusMeridian.im_eq_zero_iff _).2 hp, rfl⟩
  have hfinI : ({p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∩ range γ).Finite := by
    rw [← encard_lt_top_iff, hcard]
    exact lt_top_iff_ne_top.2 htop
  have hfin : {ζ | ((γ ζ).2 : ℂ).im = 0}.Finite := by
    rw [← himg] at hfinI
    exact hfinI.of_finite_image hγ.injective.injOn
  have hncard : (({ζ | ((γ ζ).2 : ℂ).im = 0}.ncard : ℕ) : ℕ∞) =
      geometricIntersection {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} β := by
    rw [← hcard, ← himg, hγ.injective.encard_image, hfin.cast_ncard_eq]
  have hchange : ∀ ζ, ((γ ζ).2 : ℂ).im = 0 → ∀ U ∈ 𝓝 ζ,
      (∃ x ∈ U, 0 < ((γ x).2 : ℂ).im) ∧ ∃ x ∈ U, ((γ x).2 : ℂ).im < 0 := by
    intro ζ₀ h0 U hU
    by_contra hcon
    have hside : (∀ x ∈ U, 0 ≤ ((γ x).2 : ℂ).im) ∨ ∀ x ∈ U, ((γ x).2 : ℂ).im ≤ 0 := by
      by_contra h
      push Not at h
      obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := h
      exact hcon ⟨⟨y, hy, hy'⟩, x, hx, hx'⟩
    obtain ⟨α', hα', hsub⟩ := exists_isotopic_two_meridians_inter_subset hγ.continuous
      hγ.injective h0 ⟨U, hU, hside⟩
    have h1 := geometricIntersection_le_encard_inter hα' hβ'
    have h2 := encard_le_encard hsub
    have hmem : γ ζ₀ ∈ {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∩ range γ :=
      ⟨(TorusMeridian.im_eq_zero_iff _).1 h0, mem_range_self ζ₀⟩
    have h3 : (({p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∩ range γ) \ {γ ζ₀}).encard <
        ({p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∩ range γ).encard :=
      (hfinI.subset sdiff_subset).encard_lt_encard
        ⟨sdiff_subset, fun hsup => (hsup hmem).2 rfl⟩
    rw [hcard] at h3
    exact absurd (h1.trans h2) (not_le.2 h3)
  exact ⟨_, even_ncard_zeros_of_sign_changes hf hfin hchange, hncard.symm⟩

/-! ### The theorem -/

/-- Two parallel meridians of the torus form an even diagram. -/
theorem isEvenDiagram_torus_two_meridians :
    IsEvenDiagram {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} := by
  refine ⟨isMulticurve_torus_two_meridians, fun β hβ => ?_⟩
  by_cases hd : BoundsDisk β
  · -- a curve bounding a disc is moved off a rotated copy of the two meridians
    obtain ⟨x₀, hx₀⟩ := exists_isotopic_subset_of_boundsDisk hd
    refine ⟨0, Even.zero, ?_⟩
    set θ : ℝ := Complex.arg (x₀.2 : ℂ) + Real.pi / 2 with hθ
    have hrot := IsotopicWithCompactSupport.of_ambientIsotopic
      (ambientIsotopic_torus_rotate {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} θ)
    have hexp : Circle.exp θ = x₀.2 * Circle.exp (Real.pi / 2) := by
      rw [hθ, Circle.exp_add, Circle.exp_arg]
    have hI : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
      rw [Circle.coe_exp]
      have : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I := by
        push_cast
        ring
      rw [this, Complex.exp_pi_div_two_mul_I]
    have hclosed : IsClosed ((fun p : Circle × Circle => (p.1, p.2 * Circle.exp θ)) ''
        {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}) := by
      have hc : IsClosed {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} :=
        (isClosed_eq continuous_snd continuous_const).union
          (isClosed_eq continuous_snd continuous_const)
      exact hrot.isClosed hc
    have hmiss : x₀ ∉ (fun p : Circle × Circle => (p.1, p.2 * Circle.exp θ)) ''
        {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} := by
      rintro ⟨p, hp, hpx⟩
      have h2 : p.2 * Circle.exp θ = x₀.2 := congrArg Prod.snd hpx
      rw [hexp, mul_left_comm] at h2
      have h3 : p.2 * Circle.exp (Real.pi / 2) = 1 := mul_left_cancel (a := x₀.2) (by rw [h2, mul_one])
      have h4 : ((p.2 : Circle) : ℂ) * Complex.I = 1 := by
        rw [← hI, ← Circle.coe_mul, h3, Circle.coe_one]
      rcases hp with hp | hp
      · rw [hp, Circle.coe_one, one_mul] at h4
        exact Complex.I_ne_zero (by
          have := congrArg Complex.re h4
          simp at this)
      · rw [hp, Circle.coe_neg, Circle.coe_one, neg_one_mul] at h4
        exact Complex.I_ne_zero (by
          have := congrArg Complex.re h4
          simp at this)
    obtain ⟨β', hβ', hsub⟩ := hx₀ _ (hclosed.isOpen_compl.mem_nhds hmiss)
    have hle := geometricIntersection_le_encard_inter hrot hβ'
    have hd' : Disjoint ((fun p : Circle × Circle => (p.1, p.2 * Circle.exp θ)) ''
        {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}) β' :=
      disjoint_left.2 fun x hx hx' => hsub hx' hx
    rw [hd'.inter_eq, encard_empty, nonpos_iff_eq_zero] at hle
    rw [hle]
    rfl
  · obtain ⟨β', hiso, hfin⟩ := exists_isotopic_finite_inter_two_meridians hβ hd
    rcases even_or_eq_top_geometricIntersection_two_meridians hβ with htop | h
    · exfalso
      have hle := geometricIntersection_le_encard_inter
        (IsotopicWithCompactSupport.refl {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}) hiso
      rw [htop, top_le_iff] at hle
      exact hfin.encard_lt_top.ne hle
    · exact h

end Surface.TorusEven
