import Canon.Lemmas.Hyperbolic.SphereMoebiusAction
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CompleteShape
import Canon.Lemmas.Links3.ThreeDIndex.LoopFlux
import Canon.ThreeDIndex.Invariance.Proofs.Development

/-!
# The holonomy of a development and that of its cusp loops

The proofs on the 3D index let a group act on the vertices of the lifted tetrahedra and add up the
shifts across the sides that a cycle on the cusps crosses.  For the scaling factors of Möbius
transformations this is the official holonomy of a normal loop, the product of the edge parameters
at the corners that it cuts off.

## Main results

* `Published3.Links.CuspHolonomy.linkSide_smul`
* `Published3.Links.CuspHolonomy.holonomy_scaling`
-/

open Finset Hyperbolic SpineCalculus TuraevViro TuraevViro.GluedTetrahedra
open TuraevViro.IdealDeveloping Published3.LoopFlux
open UpperHalfSpace (edgeParameters)
open scoped MatrixGroups OnePoint

noncomputable section

namespace Published3.Links.CuspHolonomy

attribute [local instance] sphereMoebiusAction

/-- The vector from the image of `r` to that of `q` when `p` is moved to infinity. -/
def linkSide (p q r : OnePoint ℂ) : ℂ :=
  idealBracket q r / (idealBracket p q * idealBracket p r)

/-- The vector in the other direction. -/
theorem linkSide_comm (p q r : OnePoint ℂ) : linkSide p r q = -linkSide p q r := by
  rw [linkSide, linkSide, idealBracket_comm q r, neg_div, mul_comm]

/-- Different points give a nonzero vector. -/
theorem linkSide_ne_zero {p q r : OnePoint ℂ} (hq : p ≠ q) (hr : p ≠ r) (h : q ≠ r) :
    linkSide p q r ≠ 0 :=
  div_ne_zero (mt idealBracket_eq_zero_iff.1 h) (mul_ne_zero (mt idealBracket_eq_zero_iff.1 hq)
    (mt idealBracket_eq_zero_iff.1 hr))

/-- A Möbius transformation acts on the link of a point by a similarity. -/
theorem exists_linkSide_smul (g : PSL(2, ℂ)) : ∃ s : OnePoint ℂ → ℂˣ, ∀ p q r,
    linkSide (g • p) (g • q) (g • r) = s p * linkSide p q r := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨l, hl, h⟩ := exists_idealBracket_smul A
  refine ⟨fun p => Units.mk0 (l p) (hl p) ^ 2, fun p q r => ?_⟩
  have hp := hl p
  have hq := hl q
  have hr := hl r
  change idealBracket (A.toGL • q) (A.toGL • r) /
    (idealBracket (A.toGL • p) (A.toGL • q) * idealBracket (A.toGL • p) (A.toGL • r)) = _
  rw [linkSide, h p q, h p r, h q r]
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
  rcases eq_or_ne (idealBracket (A.toGL • p) (A.toGL • q)) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (idealBracket (A.toGL • p) (A.toGL • r)) 0 with h1 | h1
  · simp [h1]
  field_simp

/-- The link of a point has nonzero vectors. -/
theorem exists_linkSide_ne_zero (p : OnePoint ℂ) : ∃ q r, linkSide p q r ≠ 0 := by
  induction p using OnePoint.rec with
  | infty => exact ⟨(0 : ℂ), (1 : ℂ), linkSide_ne_zero (by simp) (by simp) (by simp)⟩
  | coe z => exact ⟨∞, (z + 1 : ℂ), linkSide_ne_zero (by simp) (by simp) (by simp)⟩

/-- The factor by which a Möbius transformation scales the link of a point. -/
def scaling : Shift PSL(2, ℂ) (OnePoint ℂ) (Additive ℂˣ) where
  shift g p := .ofMul ((exists_linkSide_smul g).choose p)
  shift_mul g h p := by
    obtain ⟨q, r, hp⟩ := exists_linkSide_ne_zero p
    refine Additive.toMul.injective (Units.ext (mul_right_cancel₀ hp ?_))
    change ((exists_linkSide_smul (g * h)).choose p : ℂ) * _ =
      ((exists_linkSide_smul g).choose (h • p) : ℂ) * ((exists_linkSide_smul h).choose p : ℂ) * _
    rw [← (exists_linkSide_smul (g * h)).choose_spec, mul_assoc,
      ← (exists_linkSide_smul h).choose_spec, ← (exists_linkSide_smul g).choose_spec]
    simp only [mul_smul]

/-- The scaling factors act on the vectors of the links. -/
theorem linkSide_smul (g : PSL(2, ℂ)) (p q r : OnePoint ℂ) :
    linkSide (g • p) (g • q) (g • r) = (scaling.shift g p).toMul * linkSide p q r :=
  (exists_linkSide_smul g).choose_spec p q r

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The holonomy** of a development along the flux of a loop is the sum over its steps. -/
theorem holonomy_flux {G X A : Type*} [Group G] [MulAction G X] [AddCommGroup A]
    (D : Development T G X) (ξ : Shift G X A) (L : T.CuspLoop) :
    D.holonomy ξ ⟨flux L, flux_mem L⟩ =
      ∑ i, D.crossing ξ (L.step i).1 ((L.step i).2 0) ((L.step i).2 3) := by
  rw [Development.holonomy_apply]
  refine (sum_congr rfl fun f _ => sum_subset (filter_subset _ _) fun a _ ha => ?_).trans
    ((sum_flux L fun f a => D.crossing ξ (T.side (f, false)).1 a (T.side (f, false)).2).trans
      (sum_congr rfl fun i _ => ?_))
  · obtain rfl : a = (T.side (f, false)).2 := by simpa using ha
    exact (congrArg (· • _) ((flux_mem L).1 _ _)).trans (zero_smul ℤ _)
  · have h : T.side (crossing L i) = ((L.step i).1, (L.step i).2 3) :=
      T.side.apply_symm_apply _
    have hne : (L.step i).2 0 ≠ (L.step i).2 3 := (L.step i).2.injective.ne (by decide)
    generalize (L.step i).2 0 = a at hne ⊢
    generalize (L.step i).2 3 = b at h hne ⊢
    generalize (L.step i).1 = t at h ⊢
    generalize crossing L i = y at h ⊢
    obtain ⟨f, _ | _⟩ := y <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    · rfl
    · have e := D.crossing_neighbour ξ (T.side (f, true)).1 a _ hne
      rw [T.neighbourSide_side_true, T.gluingPerm_side_true] at e
      exact (congrArg Neg.neg e).trans (neg_neg _)

/-- The shape parameters of four different points, in any order. -/
theorem shapeParameter_comp_perm {p : Fin 4 → OnePoint ℂ} (hp : Function.Injective p)
    (π : Equiv.Perm (Fin 4)) : shapeParameter p ≠ 0 ∧ shapeParameter p ≠ 1 ∧
      shapeParameter (p ∘ π) = edgeParameters (shapeParameter p) (leadingEdge π).parameterIndex ^
        (Equiv.Perm.sign π : ℤ) := by
  obtain ⟨g, hg⟩ := exists_moebius_eq_infty_zero_one p (hp.ne (by decide)) (hp.ne (by decide))
    (hp.ne (by decide)) (hp.ne (by decide))
  have hi : Function.Injective (idealVertices (shapeParameter p)) := by
    rw [idealVertices, ← hg]
    exact (MulAction.injective _).comp hp
  have h0 : shapeParameter p ≠ 0 := fun h =>
    absurd (hi (a₁ := 3) (a₂ := 1) (congrArg ((↑) : ℂ → OnePoint ℂ) h)) (by decide)
  have h1 : shapeParameter p ≠ 1 := fun h =>
    absurd (hi (a₁ := 3) (a₂ := 2) (congrArg ((↑) : ℂ → OnePoint ℂ) h)) (by decide)
  refine ⟨h0, h1, ?_⟩
  rw [← shapeParameter_smul g (p ∘ π)]
  exact (congrArg (fun q => shapeParameter (q ∘ π)) hg).trans
    (shapeParameter_idealVertices h0 h1 π)

/-- **The holonomy of a normal loop** is the holonomy of its flux for the scaling factors. -/
theorem holonomy_scaling (D : Development T PSL(2, ℂ) (OnePoint ℂ))
    (hD : ∀ t, Function.Injective (D.vertex t)) (hT : T.IsOrientedIdeal)
    (L : T.CuspLoop) :
    ((D.holonomy scaling ⟨flux L, flux_mem L⟩).toMul : ℂ) =
      L.holonomy fun t => shapeParameter (D.vertex t) := by
  let p : Fin (L.n + 1) → Fin 4 → OnePoint ℂ := fun i j => D.vertex (L.step i).1 ((L.step i).2 j)
  have hp (i) : Function.Injective (p i) := (hD _).comp (L.step i).2.injective
  let s : Fin (L.n + 1) → ℂ := fun i => ((Equiv.Perm.sign (L.step i).2 : ℤ) : ℂ)
  let g : Fin (L.n + 1) → PSL(2, ℂ) := fun i => D.deck (L.step i).1 ((L.step i).2 3)
  let E : Fin (L.n + 1) → ℂ := fun i => s i * linkSide (p i 0) (p i 1) (p i 3)
  let F : Fin (L.n + 1) → ℂ := fun i => s i * linkSide (p i 0) (p i 1) (p i 2)
  -- the side through which a step leaves is the one through which the next one enters
  have hstep (i) : F i = (scaling.shift (g i) (p (i + 1) 0)).toMul * E (i + 1) := by
    have ht := congrArg Prod.fst (L.tet_step_succ i)
    have h2 : (L.step (i + 1)).2 2 = _ :=
      (congrArg Prod.snd (L.tet_step_succ i)).trans (T.gluingPerm_apply_self _ _).symm
    have h0 := L.vertex_step_succ i
    have hsign := hT.sign_gluingPerm (L.step i).1 ((L.step i).2 3)
    set γ := T.gluingPerm (L.step i).1 ((L.step i).2 3) with hγ
    let τ := (L.step i).2⁻¹ * γ⁻¹ * (L.step (i + 1)).2
    have hτ (c) : (L.step (i + 1)).2 c = γ ((L.step i).2 (τ c)) := by simp [τ]
    have h (c) (hc : τ c ≠ 3) : g i • p (i + 1) c = p i (τ c) := by
      have e := D.vertex_neighbour (L.step i).1 ((L.step i).2 3) ((L.step i).2 (τ c))
        ((L.step i).2.injective.ne hc)
      rw [← hγ, ← hτ, ← ht] at e
      exact e
    have hs : Equiv.Perm.sign τ =
        -(Equiv.Perm.sign (L.step i).2 * Equiv.Perm.sign (L.step (i + 1)).2) := by
      simp [τ, hsign]
    have hτ0 : τ 0 = 0 := by simp [τ, h0]
    have hτ2 : τ 2 = 3 := by simp [τ, h2]
    have key : F i = s (i + 1) * linkSide (g i • p (i + 1) 0) (g i • p (i + 1) 1)
        (g i • p (i + 1) 3) := by
      rcases transition_cases τ hτ0 hτ2 with ⟨h1, h3, h'⟩ | ⟨h1, h3, h'⟩
      · rw [h 0 (by simp [hτ0]), h 1 (by simp [h1]), h 3 (by simp [h3]), hτ0, h1, h3]
        rw [hs, neg_inj, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h'
        exact congrArg (fun ε : ℤˣ => ((ε : ℤ) : ℂ) * _) h'
      · rw [h 0 (by simp [hτ0]), h 1 (by simp [h1]), h 3 (by simp [h3]), hτ0, h1, h3,
          linkSide_comm, mul_neg, ← neg_mul]
        rw [hs, ← neg_mul, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h'
        simp only [F, s, ← h', Units.val_neg, Int.cast_neg, neg_neg]
    rw [key, linkSide_smul, mul_left_comm]
  have hs0 (i) : s i ≠ 0 := by simp [s]
  have hE (i) : E i ≠ 0 := mul_ne_zero (hs0 i) (linkSide_ne_zero ((hp i).ne (by decide))
    ((hp i).ne (by decide)) ((hp i).ne (by decide)))
  have hshape (i) : edgeParameters (shapeParameter (D.vertex (L.step i).1))
      (leadingEdge (L.step i).2).parameterIndex ^ (-(Equiv.Perm.sign (L.step i).2 : ℤ)) =
        F i / E i := by
    rw [zpow_neg, ← (shapeParameter_comp_perm (hD _) (L.step i).2).2.2,
      mul_div_mul_left _ _ (hs0 i)]
    have h01 := mt idealBracket_eq_zero_iff.1 ((hp i).ne (show (0 : Fin 4) ≠ 1 by decide))
    have h02 := mt idealBracket_eq_zero_iff.1 ((hp i).ne (show (0 : Fin 4) ≠ 2 by decide))
    have h03 := mt idealBracket_eq_zero_iff.1 ((hp i).ne (show (0 : Fin 4) ≠ 3 by decide))
    have h13 := mt idealBracket_eq_zero_iff.1 ((hp i).ne (show (1 : Fin 4) ≠ 3 by decide))
    change (shapeParameter (p i))⁻¹ = _
    simp only [shapeParameter, linkSide]
    field_simp
  rw [holonomy_flux, holonomy_eq_prod L (fun t => (shapeParameter_comp_perm (hD t) 1).1)
    (fun t => (shapeParameter_comp_perm (hD t) 1).2.1), prod_congr rfl fun i _ => hshape i,
    prod_div_distrib, prod_congr rfl fun i _ => hstep i, prod_mul_distrib,
    show ∏ i, E (i + 1) = ∏ i, E i from
      Equiv.prod_comp (Equiv.addRight (1 : Fin (L.n + 1))) E, mul_div_assoc,
    div_self (prod_ne_zero_iff.2 fun i _ => hE i), mul_one, toMul_sum, Units.coe_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Development.crossing, ← L.vertex_step_succ i, ← congrArg Prod.fst (L.tet_step_succ i)]

end Published3.Links.CuspHolonomy
