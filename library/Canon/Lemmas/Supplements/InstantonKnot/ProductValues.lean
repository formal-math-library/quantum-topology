/-
The instanton homology of the twisted product of a surface of genus two with the circle.
-/
import Canon.Lemmas.Supplements.InstantonKnot.GenusTwoParts
import Canon.Lemmas.Supplements.InstantonKnot.Similar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Diffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParityPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Orientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.Generators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ActionLaw
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.GenusTwo
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusValue

/-!
# The product of a surface of genus two with the circle

The homology of the product of a surface of genus two with the circle, for a bundle that is odd on
the surface and on a torus of orbits, has dimension eight.  The operators of the surface and of a
point have the common eigenvalues `(2, 2)`, `(-2, 2)`, `(2 i, -2)` and `(-2 i, -2)` once and
`(0, 2)` and `(0, -2)` twice.  The parity of the part for `(2 i, 2)` alternates with `i`.

## Main results

* `Supplements.mu_eq_zero_of_isOddSurface`: the operators of tori on which the bundle is odd.
* `Supplements.values_of_isTwistedProduct`: the dimension and the values.
* `Supplements.finrank_jointEigenspace_of_isTwistedProduct`: how often the values occur.
* `Supplements.exists_jointEigenspace_le_parityPart`: their parities.
-/

open scoped Manifold ContDiff Topology
open Module Filter InstantonFloer.Admissible FurtherProofs.InstantonKnot
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.AdmissibleFloer (apply_mem_maxGenEigenspace_iff)

noncomputable section

namespace Supplements

attribute [local instance] Marked.finiteDimensional_homology

/-- If an operator on a space vanishes, then so does that on each space on which it acts. -/
private theorem eq_zero_of_action {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {R : End ℂ V} {R' : End ℂ W} {m : W →ₗ[ℂ] V →ₗ[ℂ] V} {y : W}
    (hy : ∀ x, m y x = x) (hm : ∀ y x, m (R' y) x = m y (R x)) (h : R' = 0) : R = 0 :=
  LinearMap.ext fun x => by
    rw [← hy (R x), ← hm, h, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

variable {A : Marked}

/-- **Tori on which the bundle is odd** have the operator zero, and then the square of the operator
of a point is the number four. -/
theorem mu_eq_zero_of_isOddSurface (hF : Nonempty (OrientedFrame A.orientation)) {τ : A.Y → ℂ}
    (hτ : IsOddSurface A.curve τ 1) {a : FloerData A.orientation A.curve} (d : OrientationData a) :
    (d.muOfMap τ : End ℂ d.homology) = 0 ∧ ∀ x, d.muPoint (d.muPoint x) = (4 : ℂ) • x := by
  obtain ⟨V⟩ := nonempty_values
  obtain ⟨P, b, d', m, y₀, hP, h1, h2, h3⟩ :=
    V.exists_action (A := hτ.marked A.orientation) hτ hF d
  obtain ⟨-, h0, h4, -⟩ := hP.hasValues_one d'
  exact ⟨eq_zero_of_action h1 h2 h0, apply_apply_eq_of_action h1 h3 h4⟩

/-- The values of one twisted product of genus two, and their parities. -/
private theorem exists_model : ∃ (A : Marked) (a : FloerData A.orientation A.curve)
    (d : OrientationData a) (q : ZMod 2), A.IsTwistedProduct 2 ∧ finrank ℂ d.homology = 8 ∧
      HasValues (d.muOfMap A.surface) d.muPoint 2 ∧
        finrank ℂ ↥(jointEigenspace (d.muOfMap A.surface) d.muPoint 2 2) = 1 ∧
          ∀ i : ℤ, jointEigenspace (d.muOfMap A.surface) d.muPoint (2 * i) 2 ≤
            d.parityPart (q + i) := by
  obtain ⟨o₀, ho₀, hσ, hS⟩ := exists_isOfficial
  obtain ⟨p₁, q₁, p₂, q₂, p, q, h1, h2, h3, -, hp, hq⟩ := exists_areTwistedTraces ho₀ hσ hS
  obtain ⟨A, a, hA, h⟩ := Marked.exists_isTwistedProduct_finrank_le
  obtain ⟨f⟩ := hA.isProductOf.nonempty_orientedFrame
  obtain ⟨d⟩ := nonempty_orientationData f a
  obtain ⟨h8, hker, hcard⟩ := h d
  obtain ⟨_, hδ⟩ := d.exists_degree_eq_sub A.isTransverseCurve
  obtain ⟨T, hT, hT', hTε⟩ := d.exists_turn hδ
  have hP : ∀ x, d.muPoint (d.muPoint x) = (4 : ℂ) • x :=
    let ⟨_, _, _, _, hτ, _⟩ := hA
    (mu_eq_zero_of_isOddSurface ⟨f⟩ hτ d).2
  have hq' : Tendsto (fun n => q n / p n) atTop (𝓝 1) := hq.congr' <| by
    filter_upwards [h1, h2] with n h h'
    rw [h.eq_zero, h'.eq_zero, zero_div, zero_div, add_zero, sub_zero]
  obtain ⟨h4, h5⟩ := trace_eq_of_tendsto hP h8 hp hq' <| h3.mono fun n ⟨B, b, e, hB, hn⟩ =>
    have ⟨L, hL, hL', _⟩ := (isSimilar_of_isTwistedProduct hB hA).exists_equiv
      hB.isProductOf.nonempty_orientedFrame ⟨f⟩ e d
    hn.of_equiv L hL hL'
  have hc := hA.isProductOf.commute_muPoint d A.isCircleMap_surface
  obtain ⟨h6, h7⟩ := hasValues_two hc hP (hT _) hT' h8 (hker h4 _) h5
  rw [topEigenspace_natCast, show 2 * ((2 : ℕ) : ℂ) - 2 = 2 by norm_num] at h7
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity d
  have hε' := isParity_of_isCanonicalParity hε
  have h9 := d.isCompl_parityPart A.isTransverseCurve hε'
  have := GaugeAnalysis.finite_criticalClass_of_isTransverseCurve a A.isTransverseCurve
  obtain ⟨ρ⟩ := (numbers ho₀ hσ hS).nonempty_retraction (.ofData d hε' ⟨f⟩)
  have h10 := OrientationData.finrank_parityPart_add A.isTransverseCurve hε'
    ρ.differential_differential
  have h11 := Submodule.finrank_add_eq_of_isCompl h9
  rw [hcard ε hε'] at h10
  obtain ⟨r, hr⟩ := exists_jointEigenspace_le hc h6 (hT _) hT' h4 h7 h9.disjoint
    (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
    (fun p _ hx => d.mu_mem_parityPart A.isTransverseCurve hε' hx _)
    (fun p _ hx => d.muPoint_mem_parityPart A.isTransverseCurve hε' hx) (hTε ε)
  exact ⟨A, a, d, r, hA, h4, h6, h7, parityPart_eq_degreePart hε ▸ hr⟩

/-- The values of all twisted products of genus two, and their common parity. -/
private theorem exists_parity : ∃ q : ZMod 2, ∀ {A : Marked}, A.IsTwistedProduct 2 →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a), finrank ℂ d.homology = 8 ∧
      HasValues (d.muOfMap A.surface) d.muPoint 2 ∧
        finrank ℂ ↥(jointEigenspace (d.muOfMap A.surface) d.muPoint 2 2) = 1 ∧
          ∀ i : ℤ, jointEigenspace (d.muOfMap A.surface) d.muPoint (2 * i) 2 ≤
            d.parityPart (q + i) := by
  obtain ⟨B, b, e, q, hB, h8, hv, h1, hq⟩ := exists_model
  refine ⟨q, fun {A} hA a d => ?_⟩
  obtain ⟨L, hL, hL', hLq⟩ := (isSimilar_of_isTwistedProduct hB hA).exists_equiv
    hB.isProductOf.nonempty_orientedFrame hA.isProductOf.nonempty_orientedFrame e d
  have h2 (z p : ℂ) : jointEigenspace (d.muOfMap A.surface) d.muPoint z p =
      (jointEigenspace (e.muOfMap B.surface) e.muPoint z p).map (L : _ →ₗ[ℂ] _) := by
    ext x
    obtain ⟨x, rfl⟩ := L.surjective x
    rw [Submodule.mem_map_equiv, L.symm_apply_apply]
    exact and_congr (apply_mem_maxGenEigenspace_iff L hL _ _)
      (apply_mem_maxGenEigenspace_iff L hL' _ _)
  refine ⟨L.finrank_eq.symm.trans h8, fun z p hz => hv z p fun h0 => hz ?_, ?_, fun i => ?_⟩
  · rw [h2, h0, Submodule.map_bot]
  · rw [h2, L.finrank_map_eq, h1]
  · rw [h2, Submodule.map_le_iff_le_comap]
    exact fun x hx => hLq _ _ (hq i hx)

variable (hA : A.IsTwistedProduct 2) {a : FloerData A.orientation A.curve} (d : OrientationData a)
include hA

/-- **The values of a surface of genus two** in its product with the circle, for a bundle that is
odd on a torus of orbits, too.  The homology has dimension eight. -/
theorem values_of_isTwistedProduct :
    finrank ℂ d.homology = 8 ∧ HasValues (d.muOfMap A.surface) d.muPoint 2 :=
  have ⟨_, h⟩ := exists_parity
  ⟨(h hA d).1, (h hA d).2.1⟩

/-- **How often the values occur**: `(0, 2)` and `(0, -2)` twice and the others once. -/
theorem finrank_jointEigenspace_of_isTwistedProduct (i : ℤ) :
    finrank ℂ ↥(jointEigenspace (d.muOfMap A.surface) d.muPoint (2 * i) 2) =
        (if i = 0 then 2 else if |i| = 1 then 1 else 0) ∧
      finrank ℂ ↥(jointEigenspace (d.muOfMap A.surface) d.muPoint (2 * i * Complex.I) (-2)) =
        if i = 0 then 2 else if |i| = 1 then 1 else 0 := by
  obtain ⟨_, h⟩ := exists_parity
  obtain ⟨h8, hv, h1, -⟩ := h hA d
  obtain ⟨_, hδ⟩ := d.exists_degree_eq_sub A.isTransverseCurve
  obtain ⟨T, hT, hT', -⟩ := d.exists_turn hδ
  exact finrank_jointEigenspace_eq (hA.isProductOf.commute_muPoint d A.isCircleMap_surface) hv
    (hT _) hT' h8 h1 i

/-- **The common eigenvalues** of the surface and of a point. -/
theorem exists_eigenvector_iff (z p : ℂ) :
    (∃ x ≠ 0, d.muOfMap A.surface x = z • x ∧ d.muPoint x = p • x) ↔
      p = 2 ∧ (z = 0 ∨ z = 2 ∨ z = -2) ∨
        p = -2 ∧ (z = 0 ∨ z = 2 * Complex.I ∨ z = -(2 * Complex.I)) := by
  have hc := hA.isProductOf.commute_muPoint d A.isCircleMap_surface
  have h1 (z p : ℂ) : (∃ x ≠ 0, d.muOfMap A.surface x = z • x ∧ d.muPoint x = p • x) ↔
      jointEigenspace (d.muOfMap A.surface) d.muPoint z p ≠ ⊥ :=
    ⟨fun ⟨_, hx, hz, hp⟩ => jointEigenspace_ne_bot_of_apply_eq hx hz hp, exists_eigenvector hc⟩
  have h2 (i : ℤ) (hi : |i| < (2 : ℕ)) :
      jointEigenspace (d.muOfMap A.surface) d.muPoint (2 * i) 2 ≠ ⊥ ∧
        jointEigenspace (d.muOfMap A.surface) d.muPoint (2 * i * Complex.I) (-2) ≠ ⊥ := by
    obtain ⟨h3, h4⟩ := finrank_jointEigenspace_of_isTwistedProduct hA d i
    have h5 : (if i = 0 then 2 else if |i| = 1 then 1 else 0) ≠ 0 := by
      split_ifs with h6 h7
      · exact two_ne_zero
      · exact one_ne_zero
      · have := abs_pos.2 h6
        push_cast at hi
        omega
    exact ⟨fun h6 => h5 (by rw [← h3, h6, finrank_bot]),
      fun h6 => h5 (by rw [← h4, h6, finrank_bot])⟩
  have h3 := h2 0 (by simp)
  have h4 := h2 1 (by simp)
  have h5 := h2 (-1) (by simp)
  rw [h1]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨k, hk, h⟩ := (values_of_isTwistedProduct hA d).2 z p h
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = -1 := by
      rw [abs_lt] at hk
      omega
    all_goals
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
      all_goals simp
  · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩)
    · simpa using h3.1
    · simpa using h4.1
    · simpa using h5.1
    · simpa using h3.2
    · simpa using h4.2
    · simpa using h5.2

omit hA d in
/-- **The parities of the values alternate**: in the canonical grading, the degree of the part for
the values `(2 i, 2)` is that of `i` and a number which is the same for all products. -/
theorem exists_jointEigenspace_le_parityPart : ∃ q : ZMod 2, ∀ {A : Marked}, A.IsTwistedProduct 2 →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a) (i : ℤ),
      jointEigenspace (d.muOfMap A.surface) d.muPoint (2 * i) 2 ≤ d.parityPart (q + i) :=
  have ⟨q, h⟩ := exists_parity
  ⟨q, fun hA _ d => (h hA d).2.2.2⟩

end Supplements
