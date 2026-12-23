/-
The residual coordinates of a BF-like theory are linear coordinates on the residual fields.
-/
import Canon.FieldTheory.BVBFV.CompositeFields
import Canon.FieldTheory.BVBFV.GradedLinearMap
import Canon.Lemmas.FurtherNotions.BVBFV.DarbouxBasis
import Canon.Lemmas.FurtherNotions.BVBFV.ResidualLaplacian
import Mathlib.Algebra.DirectSum.Finsupp

/-!
# Residual coordinates and residual fields

The space of residual coordinates `z^r`, `z⁺_r` is a sum of lines, one for each coordinate.  A
Darboux basis of an odd symplectic space `V` identifies it with `V`, the unit vectors going to the
basis vectors.  In this way it is the space of the residual fields of a manifold, for dual bases of
classes, and every odd symplectic space is of this form.

## Main results

* `Supplements.ResidualCoordinates.exists_linearEquiv_residualFields`: the residual fields of a
  manifold.
* `Supplements.ResidualCoordinates.exists_linearEquiv_of_isOddSymplectic`: every odd symplectic
  space.
-/

open Module BVBFV FurtherNotions.OddSymplectic

universe u

noncomputable section

namespace Supplements.ResidualCoordinates

variable {ρ : Type}

/-- The unit vector on the line of the residual coordinate `z`, among the vectors of its degree. -/
def unitVector (δ : ρ → ℕ) (z : Bool × Unit × ρ) {g : ℤ}
    (h : (residualCoordinates Unit ρ δ).degree z = g) :
    (residualCoordinates Unit ρ δ).degreePart g :=
  toDegreePart (W := residualCoordinates Unit ρ δ) z h (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1

/-- The vectors of one degree are the families of numbers on the coordinates of this degree. -/
theorem exists_linearEquiv_finsupp (δ : ρ → ℕ) (g : ℤ) :
    ∃ E : (residualCoordinates Unit ρ δ).degreePart g ≃ₗ[ℝ]
        ({z // (residualCoordinates Unit ρ δ).degree z = g} →₀ ℝ),
      ∀ z h, E (unitVector δ z h) = Finsupp.single ⟨z, h⟩ 1 := by
  let _ : DecidableEq (residualCoordinates Unit ρ δ).Index :=
    fun a b => Classical.propDecidable (a = b)
  exact ⟨(finsuppLEquivDirectSum ℝ ℝ {z // (residualCoordinates Unit ρ δ).degree z = g}).symm,
    fun z h => finsuppLEquivDirectSum_symm_lof ℝ ℝ
      {z // (residualCoordinates Unit ρ δ).degree z = g} ⟨z, h⟩ 1⟩

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {δ : ρ → ℕ}

/-- Vectors in the degrees of the residual coordinates that span `V`, each with a vector to which
only it is not orthogonal, identify the space of residual coordinates with `V`. -/
theorem exists_linearEquiv_of_span (w : Bool × Unit × ρ → Σ g, V g)
    (hw : ∀ z, (residualCoordinates Unit ρ δ).degree z = (w z).1)
    (hb : ∀ z, ∃ x : Σ g, V g, b (w z).1 x.1 (w z).2 x.2 ≠ 0 ∧
      ∀ z' ≠ z, b (w z').1 x.1 (w z').2 x.2 = 0)
    (hspan : ∀ g, Submodule.span ℝ {v : V g | ∃ z, w z = ⟨g, v⟩} = ⊤) :
    ∃ E : ∀ g, (residualCoordinates Unit ρ δ).degreePart g ≃ₗ[ℝ] V g,
      ∀ z g h, w z = ⟨g, E g (unitVector δ z h)⟩ := by
  suffices H : ∀ g, ∃ E : (residualCoordinates Unit ρ δ).degreePart g ≃ₗ[ℝ] V g,
      ∀ z h, w z = ⟨g, E (unitVector δ z h)⟩ by
    choose E hE using H
    exact ⟨E, fun z g => hE g z⟩
  intro g
  have h₁ : ∀ z : {z // (residualCoordinates Unit ρ δ).degree z = g}, ∃ v : V g, w z = ⟨g, v⟩ := by
    rintro ⟨z, h⟩
    have h' := (hw z).symm.trans h
    generalize w z = x at h'
    obtain ⟨g', v⟩ := x
    obtain rfl : g' = g := h'
    exact ⟨v, rfl⟩
  choose v hv using h₁
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_iff'.2 fun s c hc z hz => ?_
    obtain ⟨x, hx, hx'⟩ := hb z
    have h := congrArg (fun y => b g x.1 y x.2) hc
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply] at h
    rw [Finset.sum_eq_single z (fun y _ hy => ?_) (fun h => (h hz).elim)] at h
    · rw [hv z] at hx
      exact (smul_eq_zero.1 h).resolve_right hx
    · have := hx' y (Subtype.coe_ne_coe.2 hy)
      rw [hv y] at this
      rw [this, smul_zero]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← hspan g]
    refine Submodule.span_mono ?_
    rintro y ⟨z, hz⟩
    have h : (residualCoordinates Unit ρ δ).degree z = g := by rw [hw z, hz]
    exact ⟨⟨z, h⟩, by simpa using (hv ⟨z, h⟩).symm.trans hz⟩
  obtain ⟨E, hE⟩ := exists_linearEquiv_finsupp δ g
  refine ⟨E ≪≫ₗ (Basis.mk hli hsp).repr.symm, fun z h => ?_⟩
  rw [LinearEquiv.trans_apply, hE, Basis.repr_symm_single_one, Basis.mk_apply]
  exact hv ⟨z, h⟩

/-- Conjugate vectors `x r`, `ξ r` that span `V`, in the degrees of `z^r` and `z⁺_r`, identify the
space of residual coordinates with `V`. -/
theorem exists_linearEquiv_of_conjugate (hb : IsOddSymplectic b) [DecidableEq ρ]
    (x ξ : ρ → Σ g, V g) {ε : ρ → ℝ} (hx : ∀ r, 1 - (δ r : ℤ) = (x r).1)
    (hξ : ∀ r, (δ r : ℤ) - 2 = (ξ r).1) (hε : ∀ r, ε r ≠ 0)
    (h₁ : ∀ r s, b (x r).1 (ξ s).1 (x r).2 (ξ s).2 = if r = s then ε r else 0)
    (h₂ : ∀ r s, b (x r).1 (x s).1 (x r).2 (x s).2 = 0)
    (h₃ : ∀ r s, b (ξ r).1 (ξ s).1 (ξ r).2 (ξ s).2 = 0)
    (hspan : ∀ g, Submodule.span ℝ {v : V g | ∃ r, ⟨g, v⟩ = x r ∨ ⟨g, v⟩ = ξ r} = ⊤) :
    ∃ E : ∀ g, (residualCoordinates Unit ρ δ).degreePart g ≃ₗ[ℝ] V g,
      ∀ r, (∀ g h, x r = ⟨g, E g (unitVector δ (true, (), r) h)⟩) ∧
        ∀ g h, ξ r = ⟨g, E g (unitVector δ (false, (), r) h)⟩ := by
  have h₄ : ∀ r s, b (ξ r).1 (x s).1 (ξ r).2 (x s).2 = if s = r then ε s else 0 := fun r s =>
    (hb.2.2.2.1 _ _ _ _).trans (h₁ s r)
  let w : Bool × Unit × ρ → Σ g, V g := fun z => if z.1 then x z.2.2 else ξ z.2.2
  obtain ⟨E, hE⟩ := exists_linearEquiv_of_span (b := b) (δ := δ) w (by
    rintro ⟨_ | _, _, r⟩
    exacts [hξ r, hx r]) (by
    rintro ⟨_ | _, ⟨⟩, r⟩
    · refine ⟨x r, by simpa [w, h₄] using hε r, ?_⟩
      rintro ⟨_ | _, ⟨⟩, s⟩ hs
      · simpa [w, h₄] using fun h : r = s => absurd (by rw [h]) hs
      · simp [w, h₂]
    · refine ⟨ξ r, by simpa [w, h₁] using hε r, ?_⟩
      rintro ⟨_ | _, ⟨⟩, s⟩ hs
      · simp [w, h₃]
      · simpa [w, h₁] using fun h : s = r => absurd (by rw [h]) hs) fun g => by
    rw [← hspan g]
    refine congrArg _ (Set.ext fun v => ⟨?_, ?_⟩)
    · rintro ⟨⟨_ | _, _, r⟩, h⟩
      exacts [⟨r, Or.inr h.symm⟩, ⟨r, Or.inl h.symm⟩]
    · rintro ⟨r, h | h⟩
      exacts [⟨(true, (), r), h.symm⟩, ⟨(false, (), r), h.symm⟩]
  exact ⟨E, fun r => ⟨hE (true, (), r), hE (false, (), r)⟩⟩

/-- The degree of the coordinate of the class dual to one of degree `p`. -/
theorem dualDegree_eq {n : ℕ} (p : Fin (n + 2)) :
    ((p : ℕ) : ℤ) - 2 = (n : ℤ) - 1 - (n + 1 - p : ℕ) := by
  omega

/-- **The residual coordinates are coordinates on the residual fields.**  For dual bases `[χ_i]` of
`H(M, ∂₁M)` and `[χ^i]` of `H(M, ∂₂M)` the space of residual coordinates is in each degree that of
the residual fields: the unit vector of `z^i` is the class `[χ_i]`, that of `z⁺_i` the class
`[χ^i]`. -/
theorem exists_linearEquiv_residualFields {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) :
    ∃ E : ∀ g, (residualCoordinates Unit c.gaugeData.Res c.gaugeData.deg).degreePart g ≃ₗ[ℝ]
        ResidualFields P g,
      ∀ (p : Fin (n + 2)) (i : Fin (c.rank p)),
        E (1 - p) (unitVector c.gaugeData.deg (true, (), ⟨p, i⟩) rfl) =
          residualA P p (c.basisA p i) ∧
        E _ (unitVector c.gaugeData.deg (false, (), ⟨p, i⟩) (dualDegree_eq p)) =
          residualB P (n + 1 - p) (c.basisB p i) := by
  obtain ⟨b, hb, -⟩ := exists_unique_isResidualPairing P
  have h := isDarbouxBasis_residualBases hb c
  obtain ⟨E, hE⟩ := exists_linearEquiv_of_conjugate (ρ := Σ p : Fin (n + 2), Fin (c.rank p))
    (δ := c.gaugeData.deg) hb.isOddSymplectic (fun r => ⟨_, residualA P r.1 (c.basisA r.1 r.2)⟩)
    (fun r => ⟨_, residualB P (n + 1 - r.1) (c.basisB r.1 r.2)⟩) (fun _ => rfl)
    (fun r => dualDegree_eq r.1) (fun _ => pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h.pairing
    h.pairing_left h.pairing_right h.span
  exact ⟨E, fun p i => ⟨(eq_of_heq (Sigma.mk.inj_iff.1 ((hE ⟨p, i⟩).1 _ rfl)).2).symm,
    (eq_of_heq (Sigma.mk.inj_iff.1 ((hE ⟨p, i⟩).2 _ (dualDegree_eq p))).2).symm⟩⟩

/-- **Every odd symplectic space is a space of residual coordinates**: in each degree there is an
isomorphism under which the unit vectors of `z^r` and `z⁺_r` pair to one and all other pairs of unit
vectors to zero. -/
theorem exists_linearEquiv_of_isOddSymplectic (hb : IsOddSymplectic b) :
    ∃ (ρ : Type) (_ : Fintype ρ) (_ : DecidableEq ρ) (δ : ρ → ℕ)
      (E : ∀ g, (residualCoordinates Unit ρ δ).degreePart g ≃ₗ[ℝ] V g),
      let z : ∀ r, V (1 - δ r) := fun r => E _ (unitVector δ (true, (), r) rfl)
      let z' : ∀ r, V (δ r - 2) := fun r => E _ (unitVector δ (false, (), r) rfl)
      ∀ r s, b _ _ (z r) (z' s) = (if r = s then 1 else 0) ∧ b _ _ (z r) (z s) = 0 ∧
        b _ _ (z' r) (z' s) = 0 := by
  obtain ⟨ρ, _, _, d, d', x, ξ, h⟩ := exists_isDarbouxBasis hb
  let B : (Σ g, V g) → (Σ g, V g) → ℝ := fun u v => b u.1 v.1 u.2 v.2
  let X : ρ → Σ g, V g := fun r => ⟨d r, x r⟩
  let Ξ : ρ → Σ g, V g := fun r => ⟨d' r, ξ r⟩
  let p : ρ → Σ g, V g := fun r => if d r ≤ 1 then X r else Ξ r
  let q : ρ → Σ g, V g := fun r => if d r ≤ 1 then Ξ r else X r
  have h₁ : ∀ r s, B (X r) (Ξ s) = if r = s then 1 else 0 := h.pairing
  have h₁' : ∀ r s, B (Ξ r) (X s) = if s = r then 1 else 0 := fun r s =>
    (hb.2.2.2.1 _ _ _ _).trans (h.pairing s r)
  have h₂ : ∀ r s, B (X r) (X s) = 0 := h.pairing_left
  have h₃ : ∀ r s, B (Ξ r) (Ξ s) = 0 := h.pairing_right
  have hp : ∀ r, (p r).1 ≤ 1 ∧ (p r).1 + (q r).1 = -1 := fun r => by
    have := h.degree r
    by_cases hr : d r ≤ 1
    · simpa only [p, q, if_pos hr] using ⟨hr, this⟩
    · simp only [p, q, if_neg hr, X, Ξ]
      omega
  have hpq : ∀ r s, B (p r) (q s) = (if r = s then 1 else 0) ∧ B (p r) (p s) = 0 ∧
      B (q r) (q s) = 0 := fun r s => by
    by_cases hr : d r ≤ 1 <;> by_cases hs : d s ≤ 1
    · simp [p, q, hr, hs, h₁, h₂, h₃]
    · have hrs : r ≠ s := fun H => hs (H ▸ hr)
      simp [p, q, hr, hs, h₁, h₁', h₂, hrs, hrs.symm]
    · have hrs : r ≠ s := fun H => hr (H ▸ hs)
      simp [p, q, hr, hs, h₁, h₁', h₃, hrs, hrs.symm]
    · simp [p, q, hr, hs, h₁', h₂, h₃, eq_comm]
  obtain ⟨E, hE⟩ := exists_linearEquiv_of_conjugate (δ := fun r => (1 - (p r).1).toNat) hb p q
    (fun r => by have := hp r; omega) (fun r => by have := hp r; omega)
    (fun _ => one_ne_zero) (fun r s => (hpq r s).1) (fun r s => (hpq r s).2.1)
    (fun r s => (hpq r s).2.2) fun g => by
      rw [← h.span g]
      refine congrArg _ (Set.ext fun v => exists_congr fun r => ?_)
      by_cases hr : d r ≤ 1 <;> simp [p, q, hr, X, Ξ, or_comm]
  refine ⟨ρ, inferInstance, inferInstance, _, E, fun r s => ?_⟩
  have h := hpq r s
  rw [(hE r).1 _ rfl, (hE r).2 _ rfl, (hE s).1 _ rfl, (hE s).2 _ rfl] at h
  exact h

end Supplements.ResidualCoordinates
