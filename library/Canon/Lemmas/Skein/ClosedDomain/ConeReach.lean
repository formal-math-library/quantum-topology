/-
Reaching the cone of a pants pattern: the twists of a least lift of a multicurve.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeInstance
import Canon.Lemmas.Skein.ClosedDomain.LeastLift
import Canon.Lemmas.Surface.PantsPattern.PushOff

/-!
# Reaching the cone of a pants pattern by twists

Let the closed oriented surface `S` be triangulated by the pattern `Q` of a pants
decomposition, with one vertex on each pants curve, and let `lam` be the ideal triangulation
of the complement `U` of the vertices by the same triangles.  A smooth multicurve of `S` is
isotopic to subsets of `U` in normal position, its *lifts*; the lifts differ by slides across
the vertices.  The *cone* of `Q` consists of the edge numbers of the lifts which leave every
pants curve, at its vertex, on one side only: the first of the five corners at every port of
every pair of pants is empty.

A lift with the least number of points on the pants curves can be taken with empty first
corners in the pairs of pants of the colour `false`
(`Surface.IsSmoothClosedTriangulation.exists_isNormalCurve_forall_hole_eq_zero`).  This file
twists such a lift along the pants curves: the twist along the curve `c` adds, for every point
of the lift on `c`, a copy of the push-off of `c` into its pair of pants of the colour `false`
(`Surface.PantsPattern.pushOffNumbers`).  After enough twists along every pants curve, the
slides across the vertices empty the first corners in the pairs of pants of the colour `true`
as well (`Surface.PantsPattern.exists_forall_reflTransGen_forall_hole_eq_zero`), so the
twisted lift has the class of a subset with edge numbers in the cone.

## Main results

* `Surface.IsSmoothClosedTriangulation.exists_forall_exists_isNormalCurve_mem_coneVectors`:
  the twists of a least lift with empty first corners of the colour `false` have, in every
  skein algebra of `S`, the classes of subsets in normal position with edge numbers in the
  cone.
-/

open scoped Manifold ContDiff
open Set Sum TopologicalSpace

namespace Surface

open IdealRealization Skein

universe w

variable {P Γ : Type*} [Fintype Γ] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {V : Set S}

/-- **The twists of a least lift reach the cone.**  Let the oriented surface `S` without
boundary be triangulated by the closed triangles of a pants pattern `Q`, and let `lam` be the
ideal triangulation of the complement `U` of the vertices by the same triangles.  Let `C₀` be
a subset of `U` in normal position which is a smooth multicurve of `S` with the least number of
points on the pants curves among the subsets in normal position isotopic to it, with edge
numbers `k₀`, whose first corner at every port of every pair of pants of the colour `false` is
empty, and let `pf c`, `jf c` be the pair of pants of the colour `false` and its port on the
pants curve `c`.  Then there is a bound `R₀` such that for all numbers
`z c ≥ R₀` every subset in normal position with the edge numbers of `k₀` and
`z c * k₀ (inl c)` copies of the push-off of each pants curve `c` into `pf c` has the class,
in every skein algebra of `S`, of a subset in normal position with edge numbers in the cone of
`Q`. -/
theorem IsSmoothClosedTriangulation.exists_forall_exists_isNormalCurve_mem_coneVectors
    [Fintype P] {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side)
    {C₀ : Set U} {k₀ : Γ ⊕ P × Fin 3 × Bool → ℤ} {x₀ : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hC₀ : lam.IsNormalCurve C₀ k₀) (hx₀ : ∀ f l, k₀ (lam.side f l) = x₀ f l + x₀ f (l + 1))
    (hfalse : ∀ p j, Q.colour p = false → x₀ (p, inr j) 1 = 0)
    (hmc₀ : IsSmoothMulticurve (Subtype.val '' C₀ : Set S))
    (hmin₀ : ∀ (C' : Set U) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C' k' →
      SmoothIsotopic (Subtype.val '' C₀ : Set S) (Subtype.val '' C') →
      ∑ c, k₀ (inl c) ≤ ∑ c, k' (inl c))
    (pf : Γ → P) (jf : Γ → Fin 3)
    (hpf : ∀ c, Q.colour (pf c) = false ∧ Q.curve (pf c) (jf c) = c) :
    ∃ R₀ : ℕ, ∀ z : Γ → ℕ, (∀ c, R₀ ≤ z c) → ∀ C' : Set U,
      lam.IsNormalCurve C'
        (k₀ + ∑ c, (z c * k₀ (inl c)) • PantsPattern.pushOffNumbers (pf c) (jf c)) →
      ∃ (C'' : Set U) (k'' : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C'' k'' ∧
        k'' ∈ Q.coneVectors ∧ ∀ (R : Type w) [CommRing R] (A : Rˣ),
          curveClass o R A (Subtype.val '' C' : Set S) =
            curveClass o R A (Subtype.val '' C'') := by
  classical
  have hside : lam.side = Q.side := hST.side_eq.trans hQ
  have hb : ∀ f k, ¬ IsBoundarySide lam.side f k := by
    rw [hside]
    exact Q.not_isBoundarySide_side
  have hσ : cornerPerm lam.sideLeTwo hb =
      cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side :=
    Equiv.ext fun c => by rw [cornerPerm_apply, cornerPerm_apply, hside]
  obtain ⟨X, hx₀X, hcons, hzero, hstep, -⟩ :=
    hC₀.exists_slideClosed_of_forall_le hST hQ hx₀ hmc₀ hmin₀
  obtain ⟨N₀, hN₀⟩ := PantsPattern.exists_forall_reflTransGen_forall_hole_eq_zero (Q := Q)
    true X hcons hzero hstep hx₀X
  refine ⟨N₀, fun z hz C' hC' => ?_⟩
  have hk₀nn : ∀ c, 0 ≤ k₀ (inl c) := by
    obtain ⟨n, γ, -, -, hk⟩ := hC₀
    intro c
    rw [hk]
    exact Int.natCast_nonneg _
  -- the corner numbers of the twisted lift
  set μ : Γ → ℕ := fun c => z c * (k₀ (inl c)).toNat with hμ
  set y : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ := fun f l =>
    x₀ f l + ∑ c, μ c * Q.pushOffCorners (pf c) (jf c) f l with hy
  have hyk : ∀ f l,
      (k₀ + ∑ c, (z c * k₀ (inl c)) • PantsPattern.pushOffNumbers (pf c) (jf c) :
        Γ ⊕ P × Fin 3 × Bool → ℤ) (lam.side f l) = y f l + y f (l + 1) := by
    intro f l
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hy]
    rw [hx₀, hside]
    push_cast
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Q.pushOffNumbers_side, hμ]
    push_cast
    rw [Int.toNat_of_nonneg (hk₀nn c)]
    ring
  have hycons : ∀ f l, y f l + y f (l + 1) =
      y (partner Q.side f l).1 (partner Q.side f l).2 +
        y (partner Q.side f l).1 ((partner Q.side f l).2 + 1) := by
    intro f l
    have h1 := hyk f l
    have h2 := hyk (partner Q.side f l).1 (partner Q.side f l).2
    rw [hside] at h1 h2
    rw [(partner_spec (Q.not_isBoundarySide_side f l)).2, h1] at h2
    exact_mod_cast h2
  have hytrue : ∀ q t l, Q.colour q = true → y (q, t) l = x₀ (q, t) l := by
    intro q t l hq
    have h0 : ∀ c, μ c * Q.pushOffCorners (pf c) (jf c) (q, t) l = 0 := fun c => by
      have hne : q ≠ pf c := fun e => by
        rw [e, (hpf c).1] at hq
        exact Bool.false_ne_true hq
      simp [PantsPattern.pushOffCorners, hne]
    simp only [hy, h0, Finset.sum_const_zero, add_zero]
  have hloc1 : ∀ (c : Bool) (j l : Fin 3), PantsPattern.localPushOff c j (inr l) 1 = 0 := by
    decide
  have hloc2 : ∀ (c : Bool) (j l : Fin 3), PantsPattern.localPushOff c j (inr l) 2 = 0 := by
    decide
  have hpush1 : ∀ p j q l, Q.pushOffCorners p j (q, inr l) 1 = 0 := fun p j q l => by
    unfold PantsPattern.pushOffCorners
    split_ifs
    · exact hloc1 _ _ _
    · rfl
  have hpush2 : ∀ p j q l, Q.pushOffCorners p j (q, inr l) 2 = 0 := fun p j q l => by
    unfold PantsPattern.pushOffCorners
    split_ifs
    · exact hloc2 _ _ _
    · rfl
  have hyfalse : ∀ q l, Q.colour q = !true → y (q, inr l) 1 = 0 := by
    intro q l hq
    simp only [hy, hpush1, mul_zero, Finset.sum_const_zero, add_zero]
    exact hfalse q l hq
  have hybound : ∀ q l, Q.colour q = !true → 0 < y (q, inr l) 2 → ∀ i : Fin 5, i ≠ 0 → i ≠ 4 →
      N₀ ≤ y (Q.portCorner q l i).1 (Q.portCorner q l i).2 := by
    intro q l hq hpos i hi0 hi4
    have hpc : pf (Q.curve q l) = q ∧ jf (Q.curve q l) = l :=
      Q.curve_injective ((hpf (Q.curve q l)).1.trans hq.symm) (hpf (Q.curve q l)).2
    have h2 : y (q, inr l) 2 = x₀ (q, inr l) 2 := by
      simp only [hy, hpush2, mul_zero, Finset.sum_const_zero, add_zero]
    have h3 : k₀ (inl (Q.curve q l)) = x₀ (q, inr l) 1 + x₀ (q, inr l) 2 := by
      have h := hx₀ (q, inr l) 1
      rw [hside] at h
      exact h
    have h4 : 1 ≤ (k₀ (inl (Q.curve q l))).toNat := by
      rw [h2] at hpos
      omega
    have h5 : Q.pushOffCorners (pf (Q.curve q l)) (jf (Q.curve q l)) (Q.portCorner q l i).1
        (Q.portCorner q l i).2 = 1 := by
      rw [hpc.1, hpc.2, Q.pushOffCorners_portCorner]
      obtain ⟨-, l1, l2, l3, -, -⟩ := PantsPattern.localPushOff_localCorner (Q.colour q) l
      fin_cases i
      · exact absurd rfl hi0
      · exact l1
      · exact l2
      · exact l3
      · exact absurd rfl hi4
    calc N₀ ≤ z (Q.curve q l) := hz _
      _ ≤ μ (Q.curve q l) * Q.pushOffCorners (pf (Q.curve q l)) (jf (Q.curve q l))
          (Q.portCorner q l i).1 (Q.portCorner q l i).2 := by
        rw [h5, mul_one, hμ]
        exact Nat.le_mul_of_pos_right _ h4
      _ ≤ ∑ c, μ c * Q.pushOffCorners (pf c) (jf c) (Q.portCorner q l i).1
          (Q.portCorner q l i).2 :=
        Finset.single_le_sum (f := fun c => μ c * Q.pushOffCorners (pf c) (jf c)
          (Q.portCorner q l i).1 (Q.portCorner q l i).2) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
      _ ≤ y (Q.portCorner q l i).1 (Q.portCorner q l i).2 := Nat.le_add_left _ _
  -- the slides which empty the remaining first corners
  obtain ⟨x', hr, hx'⟩ := hN₀ y hycons hytrue hyfalse hybound
  have hr' : Relation.ReflTransGen (IsSlideStep lam.side (cornerPerm lam.sideLeTwo hb)) y x' := by
    rw [hσ, hside]
    exact hr
  obtain ⟨C'', k'', hC'', hk'', -⟩ :=
    exists_isNormalCurve_curveClass_eq_of_reflTransGen o ℤ 1 hST hb hC' hyk hr'
  refine ⟨C'', k'', hC'', ⟨x', fun f j => by rw [← hside]; exact hk'' f j, hx'⟩,
    fun R _ A => ?_⟩
  obtain ⟨C₃, k₃, hC₃, hk₃, e₃⟩ :=
    exists_isNormalCurve_curveClass_eq_of_reflTransGen o R A hST hb hC' hyk hr'
  exact e₃.trans (curveClass_image_val_eq_of_cornerNumbers o R A hST.isSmooth hC₃ hC'' hk₃ hk'')

end Surface
