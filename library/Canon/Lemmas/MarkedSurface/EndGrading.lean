/-
The skein algebra of the marked disc is graded by the number of strand ends at a marked point.
-/
import Canon.Lemmas.MarkedSurface.EndCount
import Canon.Lemmas.MarkedSurface.SimpleEnd
import Canon.Lemmas.MarkedSurface.Numbering.Eval
import Mathlib.Algebra.Polynomial.Coeff

/-!
# The grading of the skein algebra by the number of strand ends

The relations of the skein algebra of a marked surface do not change the number of strands of a
diagram that end at a given marked point: ambient isotopies fix the marked points, a crossing
is resolved and a loop is removed away from them, a diagram with a monogon has class `0`, and
the ends of a union of two transverse diagrams are the ends of the two.  So a function `deg` on
diagrams with these properties gives a ring homomorphism `Γ` from the skein algebra to the
polynomials over it with `Γ ⟨K⟩ = ⟨K⟩ X ^ deg K`: the skein algebra is graded by `deg`, and a
class of degree `n` is not a combination of classes of other degrees unless it is `0`.

In the closed unit disc with marked points on the unit circle this applies to the number of
arms of a diagram at a marked point (`MarkedSurface.armCount`).  The real diameter has one arm
at the marked point `1`, so its `n`-th power, the class of `n` parallel arcs, has degree `n`:
no power of the class of the diameter is an integer combination of the other powers.

* `MarkedSurface.SkeinAlgebra.exists_ringHom_polynomial_of_degree`: the grading of a degree.
* `MarkedSurface.SkeinAlgebra.exists_ringHom_polynomial_armCount`: the grading of the skein
  algebra of the marked disc by the number of arms at a marked point.
* `MarkedSurface.SkeinAlgebra.mk_eq_zero_of_mem_span_armCount_ne`: a class of a diagram that is
  a combination of classes of diagrams with other numbers of arms is `0`.
* `MarkedSurface.SkeinAlgebra.mk_disc_diameter_pow_notMem_span`: the powers of the class of the
  diameter.
-/

open Topology Set Metric

namespace MarkedSurface

/-- Let `Γ` be a ring homomorphism from a commutative ring to the polynomials over it, and call
`x` homogeneous of degree `n` if `Γ x = x X ^ n`.  An element that is homogeneous of degree `n`
and an integer combination of homogeneous elements of other degrees is `0`. -/
theorem eq_zero_of_mem_span_of_homogeneous {A : Type*} [CommRing A] (Γ : A →+* Polynomial A)
    {x : A} {n : ℕ} (hx : Γ x = Polynomial.C x * Polynomial.X ^ n) {s : Set A}
    (hs : ∀ y ∈ s, ∃ m, m ≠ n ∧ Γ y = Polynomial.C y * Polynomial.X ^ m)
    (h : x ∈ Submodule.span ℤ s) : x = 0 := by
  have key : ∀ y ∈ Submodule.span ℤ s, (Γ y).coeff n = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, hy'⟩ := hs y hy
      rw [hy', Polynomial.coeff_C_mul_X_pow, if_neg hm.symm]
    | zero => rw [map_zero, Polynomial.coeff_zero]
    | add y z _ _ hy hz => rw [map_add, Polynomial.coeff_add, hy, hz, add_zero]
    | smul a y _ hy => rw [map_zsmul, Polynomial.coeff_smul, hy, smul_zero]
  have hxn := key x h
  rwa [hx, Polynomial.coeff_C_mul_X_pow, if_pos rfl] at hxn

section general

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- **The grading of a degree.**  Let `deg` be a function on the subsets of a marked surface
that is the same for ambient isotopic diagrams, for a diagram and its two resolutions at a
crossing, and for a diagram and the diagram without a loop that bounds a disc, that is additive
on unions of transverse diagrams and vanishes on the empty diagram.  Then there is a ring
homomorphism `Γ` from the skein algebra to the polynomials over the skein algebra with
`Γ ⟨K⟩ = ⟨K⟩ X ^ deg K` for every diagram `K`. -/
theorem SkeinAlgebra.exists_ringHom_polynomial_of_degree (deg : Set S → ℕ)
    (hiso : ∀ K K', IsCurveDiagram M K → IsCurveDiagram M K' → AmbientIsotopic M K K' →
      deg K = deg K')
    (hC : ∀ K K₁ K₂ p, IsCurveDiagram M K → IsCurveDiagram M K₁ → IsCurveDiagram M K₂ →
      IsResolution M K p K₁ K₂ → deg K₁ = deg K ∧ deg K₂ = deg K)
    (hL : ∀ K K' P, IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' P →
      deg K = deg K')
    (hmul : ∀ K₁ K₂, IsCurveDiagram M K₁ → IsCurveDiagram M K₂ → IsCurveDiagram M (K₁ ∪ K₂) →
      Transverse M K₁ K₂ → deg (K₁ ∪ K₂) = deg K₁ + deg K₂)
    (hone : deg ∅ = 0) :
    ∃ Γ : SkeinAlgebra M →+* Polynomial (SkeinAlgebra M), ∀ K, IsCurveDiagram M K →
      Γ (SkeinAlgebra.mk M K) = Polynomial.C (SkeinAlgebra.mk M K) * Polynomial.X ^ deg K := by
  refine SkeinAlgebra.exists_lift
    (fun K => Polynomial.C (SkeinAlgebra.mk M K) * Polynomial.X ^ deg K) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro K K' hK hK' h
    rw [SkeinAlgebra.mk_eq_of_ambientIsotopic hK hK' h, hiso K K' hK hK' h]
  · intro K K₁ K₂ p hK hK₁ hK₂ h
    rw [(hC K K₁ K₂ p hK hK₁ hK₂ h).1, (hC K K₁ K₂ p hK hK₁ hK₂ h).2,
      SkeinAlgebra.mk_eq_add_of_isResolution hK hK₁ hK₂ h, map_add, add_mul]
  · intro K K' hK hK' h
    rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK hK' h, hL K K' ∅ hK hK' h, map_mul,
      map_neg, map_ofNat, mul_assoc]
  · intro K K' p hK hK' h
    rw [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval hK hK' h, hL K K' {p} hK hK' h, map_mul,
      map_ofNat, mul_assoc]
  · intro K hK h
    rw [SkeinAlgebra.mk_eq_zero_of_hasMonogon hK h, map_zero, zero_mul]
  · intro K₁ K₂ hK₁ hK₂ hK h
    rw [SkeinAlgebra.mk_union_of_transverse hK₁ hK₂ hK h, hmul K₁ K₂ hK₁ hK₂ hK h, map_mul,
      pow_add]
    ring
  · rw [SkeinAlgebra.mk_empty, hone, map_one, pow_zero, mul_one]

end general

section disc

variable {M : Set (closedBall (0 : ℂ) 1)} {K : Set (closedBall (0 : ℂ) 1)}
  {p : closedBall (0 : ℂ) 1}

/-- The star without rays is empty. -/
theorem star_empty : star (∅ : Finset ℂ) = ∅ := by
  ext z
  simp [star]

/-- A curve diagram of the closed unit disc with marked points on the unit circle is, in a
half-plane chart at a marked point, a star of rays in unit directions; the star has no ray if
the marked point is off the diagram. -/
theorem IsCurveDiagram.exists_halfPlanarAt_star (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (hK : IsCurveDiagram M K) (hp : p ∈ M) :
    ∃ D : Finset ℂ, (∀ u ∈ D, ‖u‖ = 1) ∧ (∀ u ∈ D, 0 ≤ u.im) ∧ HalfPlanarAt K p (star D) := by
  by_cases hpK : p ∈ K
  · obtain ⟨D, -, hD, h | ⟨hpos, h⟩⟩ := hK.marked p hpK hp
    · obtain ⟨e, he, -⟩ := h
      exact absurd ⟨e, he⟩ (not_exists_chart_closedBall_of_norm_eq_one (hM p hp))
    · exact ⟨D, hD, fun u hu => (hpos u hu).le, h⟩
  · refine ⟨∅, by simp, by simp, ?_⟩
    have h0 : HalfPlanarAt (∅ : Set (closedBall (0 : ℂ) 1)) p (star ∅) :=
      exists_halfPlane_chart_disk (hM p hp) isOpen_univ (mem_univ _) fun x _ _ => by
        simp [star_empty]
    refine h0.of_inter_eq hK.isCompact.isClosed.isOpen_compl hpK ?_
    rw [empty_inter, inter_compl_self]

/-- A curve diagram of the closed unit disc with marked points on the unit circle has a number
of arms at every marked point. -/
theorem IsCurveDiagram.exists_arms (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) (hK : IsCurveDiagram M K)
    (hp : p ∈ M) : ∃ n, ArmsLE K p n ∧ ArmsGE K p n := by
  obtain ⟨D, hD, hD', h⟩ := hK.exists_halfPlanarAt_star hM hp
  exact ⟨D.card, h.armsLE hD hD', h.armsGE hD hD'⟩

/-- **The grading by the ends at a marked point.**  In the closed unit disc with marked points
on the unit circle, let `p` be a marked point.  There is a ring homomorphism `Γ` from the skein
algebra to the polynomials over the skein algebra with `Γ ⟨K⟩ = ⟨K⟩ X ^ n` for every diagram
`K`, where `n` is the number of arms of `K` at `p`, the number of strands of `K` that end at
`p`. -/
theorem SkeinAlgebra.exists_ringHom_polynomial_armCount (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (hp : p ∈ M) :
    ∃ Γ : SkeinAlgebra M →+* Polynomial (SkeinAlgebra M), ∀ K, IsCurveDiagram M K →
      Γ (SkeinAlgebra.mk M K) =
        Polynomial.C (SkeinAlgebra.mk M K) * Polynomial.X ^ armCount K p := by
  refine SkeinAlgebra.exists_ringHom_polynomial_of_degree (fun K => armCount K p) ?_ ?_ ?_ ?_ ?_
  · -- an ambient isotopy fixes `p` and carries a chart to a chart
    rintro K K' hK - ⟨H, -, -, hfix, rfl⟩
    obtain ⟨D, hD, hD', h⟩ := hK.exists_halfPlanarAt_star hM hp
    have h' := h.image (H 1)
    rw [hfix 1 p hp] at h'
    rw [h.armCount_eq hD hD', h'.armCount_eq hD hD']
  · -- a resolution has the charts of the diagram at `p`
    intro K K₁ K₂ q hK _ _ h
    obtain ⟨D, hD, hD', hstar⟩ := hK.exists_halfPlanarAt_star hM hp
    have hiff := h.halfPlanarAt_iff hp (star D)
    rw [(hiff.1.2 hstar).armCount_eq hD hD', (hiff.2.2 hstar).armCount_eq hD hD',
      hstar.armCount_eq hD hD']
    exact ⟨rfl, rfl⟩
  · -- the removed loop is a closed set that misses `p`
    rintro K K' P - hK' ⟨B, C, hD, rfl, -, hBM, hPC⟩
    have hpC : p ∉ C := fun hpC => by
      have hmem : p ∈ P ∩ C := ⟨hBM ▸ ⟨hD.boundary_subset hpC, hp⟩, hpC⟩
      rw [hPC] at hmem
      exact hmem
    have hCcl : IsClosed C := by
      obtain ⟨f, hf, -, rfl⟩ := hD
      have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      exact ((isClosed_eq (continuous_norm.comp continuous_subtype_val)
        continuous_const).isCompact.image hf.continuous).isClosed
    obtain ⟨D', hD', hD'', hstar⟩ := hK'.exists_halfPlanarAt_star hM hp
    rw [((halfPlanarAt_union_iff hCcl hpC _).2 hstar).armCount_eq hD' hD'',
      hstar.armCount_eq hD' hD'']
  · -- the arms of a transverse union are the arms of the two diagrams
    intro K₁ K₂ hK₁ hK₂ _ ht
    obtain ⟨n₁, h₁, h₁'⟩ := hK₁.exists_arms hM hp
    obtain ⟨n₂, h₂, h₂'⟩ := hK₂.exists_arms hM hp
    obtain ⟨U, hU, hUsub⟩ : ∃ U ∈ 𝓝 p, K₁ ∩ K₂ ∩ U ⊆ {p} := by
      by_cases hpK : p ∈ K₁ ∩ K₂
      · obtain ⟨U, hU, hUe⟩ := ht.2 p hpK hp
        exact ⟨U, hU, hUe.subset⟩
      · exact ⟨(K₁ ∩ K₂)ᶜ,
          (hK₁.isCompact.isClosed.inter hK₂.isCompact.isClosed).isOpen_compl.mem_nhds hpK,
          fun x hx => absurd hx.1 hx.2⟩
    exact armCount_union h₁ h₁' h₂ h₂' hK₁.isCompact.isClosed hK₂.isCompact.isClosed hU hUsub
  · exact armCount_eq_zero_of_notMem isClosed_empty (notMem_empty p)

/-- **Classes with different numbers of ends.**  In the closed unit disc with marked points on
the unit circle, if the class of a diagram `K` is an integer combination of classes of subsets
whose number of arms at a marked point `p` is not that of `K`, then the class of `K` is `0`. -/
theorem SkeinAlgebra.mk_eq_zero_of_mem_span_armCount_ne (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (hp : p ∈ M) (hK : IsCurveDiagram M K)
    (h : SkeinAlgebra.mk M K ∈ Submodule.span ℤ
      (SkeinAlgebra.mk M '' {K' | armCount K' p ≠ armCount K p})) :
    SkeinAlgebra.mk M K = 0 := by
  obtain ⟨Γ, hΓ⟩ := SkeinAlgebra.exists_ringHom_polynomial_armCount hM hp
  refine eq_zero_of_mem_span_of_homogeneous Γ (hΓ K hK) ?_ h
  rintro _ ⟨K', hK', rfl⟩
  by_cases hd : IsCurveDiagram M K'
  · exact ⟨armCount K' p, hK', hΓ K' hd⟩
  · refine ⟨armCount K p + 1, Nat.succ_ne_self _, ?_⟩
    rw [SkeinAlgebra.mk_of_not_isCurveDiagram hd, map_zero, map_zero, zero_mul]

/-- The real diameter of the closed unit disc has one arm at its end point `1`. -/
theorem armCount_disc_real_diameter {x : closedBall (0 : ℂ) 1} (hx : (x : ℂ) = 1) :
    armCount {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} x = 1 := by
  have hstar : HalfPlanarAt {y : closedBall (0 : ℂ) 1 | (y : ℂ).im = 0} x
      (star {Complex.I}) := by
    have h := halfPlanarAt_diameter (p := 1) norm_one hx
    rwa [diameter_one] at h
  rw [hstar.armCount_eq (by simp) (by simp), Finset.card_singleton]

/-- **The powers of an arc.**  In the closed unit disc with finitely many marked points, all on
the unit circle and among them `1` and `-1`, no power of the class of the real diameter is an
integer combination of its other powers: the `n`-th power, the class of `n` parallel arcs from
`1` to `-1`, has `n` strand ends at `1` and is not `0`. -/
theorem SkeinAlgebra.mk_disc_diameter_pow_notMem_span (hfin : M.Finite)
    (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) (n : ℕ) :
    SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ^ n ∉ Submodule.span ℤ
      ((fun m : ℕ => SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ^ m) ''
        {m | m ≠ n}) := by
  intro h
  have hmem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hp : (⟨1, hmem⟩ : closedBall (0 : ℂ) 1) ∈ M := h1 _ (Or.inl rfl)
  obtain ⟨Γ, hΓ⟩ := SkeinAlgebra.exists_ringHom_polynomial_armCount hM hp
  have hpow : ∀ m : ℕ,
      Γ (SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ^ m) =
        Polynomial.C (SkeinAlgebra.mk M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} ^ m) *
          Polynomial.X ^ m := by
    intro m
    rw [map_pow, hΓ _ (isCurveDiagram_disc_real_diameter hM h1),
      armCount_disc_real_diameter rfl, pow_one, mul_pow, ← map_pow]
  refine SkeinAlgebra.mk_disc_diameter_pow_ne_zero hfin hM h1 n
    (eq_zero_of_mem_span_of_homogeneous Γ (hpow n) ?_ h)
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m, hm, hpow m⟩

end disc

end MarkedSurface
