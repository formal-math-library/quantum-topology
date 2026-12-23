import Canon.Lemmas.MainEquivalence.OpenCell.Factorisation

/-!
# Finitely many translates of open cells

Let `φ` be a torus in a connected affine algebraic group over an algebraically closed field of
characteristic zero.  For each cocharacter of the torus the products of its attractor and of the
points with limit `1` for the opposite cocharacter form an open cell.  Finitely many elements move
each point into the open cells of all cocharacters at once.

## Main results

* `MainEquivalence.exists_finite_translates`: finitely many translates of an open set.
* `MainEquivalence.exists_finite_cells`: finitely many translates of the open cells.
-/

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Finitely many translates of the complement of a hypersurface cover an algebraic group. -/
theorem exists_finite_translates [Algebra.FiniteType k H] {d : H}
    (hd : pointHom (1 : Points k H k) d ≠ 0) :
    ∃ S : Finset (Points k H k), ∀ g : Points k H k, ∃ h ∈ S, pointHom (g * h⁻¹) d ≠ 0 := by
  classical
  let t (h : Points k H k) : H :=
    pointHom (universalPoint k H * pointsMap k H (Algebra.ofId k H) h⁻¹) d
  have ht (g h : Points k H k) : pointHom g (t h) = pointHom (g * h⁻¹) d := by
    have e : pointsMap k H (pointHom g)
        (universalPoint k H * pointsMap k H (Algebra.ofId k H) h⁻¹) = g * h⁻¹ := by
      rw [map_mul]
      exact congrArg₂ (· * ·) (Units.ext rfl) (Units.ext (WithConv.ext (AlgHom.ext fun a =>
        (pointHom g).commutes (pointHom h⁻¹ a))))
    rw [← e]
    rfl
  have := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨s, hs, hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range t)).1
    (IsNoetherian.noetherian (Ideal.span (Set.range t)))
  rw [← Set.image_univ] at hs
  obtain ⟨S, -, rfl⟩ := Finset.subset_set_image_iff.1 hs
  refine ⟨S, fun g => ?_⟩
  by_contra! h
  have hle : Ideal.span (Set.range t) ≤ RingHom.ker (pointHom g) := by
    refine hs'.le.trans (Submodule.span_le.2 fun x hx => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact (ht g i).trans (h i hi)
  have hg : pointHom g (t g) = 0 := hle (Ideal.subset_span ⟨g, rfl⟩)
  rw [ht, mul_inv_cancel] at hg
  exact hd hg

variable [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {r : ℕ}

/-- The minors depend on the set of weights alone. -/
theorem lowMinor_congr (V : WeightRep φ r) {ν ν' : X →+ ℤ} {e e' : ℤ}
    (h : ∀ i, ν (V.χ i) < e ↔ ν' (V.χ i) < e') {B : Type u} [CommRing B] [Algebra k B]
    (g : Points k H B) :
    V.lowMinor ν e g = V.lowMinor ν' e' g :=
  Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight h)
    ((V.mat g).toSquareBlockProp fun i => ν' (V.χ i) < e')

/-- **Finitely many translates of the open cells** of all cocharacters cover the group. -/
theorem exists_finite_cells [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (V : WeightRep φ r) :
    ∃ S : Finset (Points k H k), ∀ (ν : X →+ ℤ) {B : Type u} [CommRing B] [Algebra k B]
      [IsLocalRing B], (B →ₐ[k] k) → ∀ g : Points k H B, ∃ h ∈ S, ∃ p u : Points k H B,
        (∀ a ∈ attractorIdeal (innerAction φ) ν, pointHom p a = 0) ∧
        (∀ a ∈ unipotentIdeal (innerAction φ) (-ν), pointHom u a = 0) ∧
        p * u * pointsMap k H (Algebra.ofId k B) h = g := by
  let f (x : (X →+ ℤ) × ℤ) : H := V.lowMinor x.1 x.2 (universalPoint k H)
  have hf : (Set.range f).Finite := by
    let q (x : (X →+ ℤ) × ℤ) : Set (Fin r) := {i | x.1 (V.χ i) < x.2}
    have hq : f.FactorsThrough q := fun x y h => lowMinor_congr V (fun i => Set.ext_iff.1 h i) _
    refine (Set.finite_range (Function.extend q f 0)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨q x, hq.extend_apply 0 x⟩
  have hv {R : Type u} [CommRing R] [Algebra k R] (ν : X →+ ℤ) (e : ℤ) (g : Points k H R) :
      pointHom g (f (ν, e)) = V.lowMinor ν e g := (V.lowMinor_pointsMap (pointHom g) _ _).symm
  obtain ⟨S, hS⟩ := exists_finite_translates (k := k) (d := ∏ a ∈ hf.toFinset, a) (by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun a ha => ?_
    obtain ⟨x, rfl⟩ := hf.mem_toFinset.1 ha
    rw [hv, V.lowMinor_one]
    exact one_ne_zero)
  refine ⟨S, fun ν B _ _ _ ε g => ?_⟩
  obtain ⟨h, hh, hd⟩ := hS (pointsMap k H ε g)
  rw [map_prod] at hd
  refine ⟨h, hh, ?_⟩
  obtain ⟨p, u, hp, hu, hg⟩ := V.exists_attractor_mul_unipotent ν
    (g * (pointsMap k H (Algebra.ofId k B) h)⁻¹) fun e => by
      have hε : pointsMap k H ε (g * (pointsMap k H (Algebra.ofId k B) h)⁻¹) =
          pointsMap k H ε g * h⁻¹ := by
        rw [map_mul, map_inv]
        exact congrArg (_ * ·⁻¹) (Units.ext (WithConv.ext (AlgHom.ext fun a =>
          ε.commutes (pointHom h a))))
      have h0 := Finset.prod_ne_zero_iff.1 hd _ (hf.mem_toFinset.2 ⟨(ν, e), rfl⟩)
      rw [hv, ← hε, V.lowMinor_pointsMap] at h0
      have hl : IsLocalHom (ε : B →+* k) :=
        .of_surjective _ fun c => ⟨algebraMap k B c, ε.commutes c⟩
      exact hl.map_nonunit _ h0.isUnit
  exact ⟨p, u, hp, hu, by rw [hg, inv_mul_cancel_right]⟩

end MainEquivalence
