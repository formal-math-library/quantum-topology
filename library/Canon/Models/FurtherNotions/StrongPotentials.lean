/-
Potentials of strong flattenings of ideal triangulations, and ordered gluings.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Canon.Lemmas.SpineCalculus.OneLoop.CuspPotential
import Canon.Lemmas.FurtherNotions.ShapedTriangulation.CuspLoopSums
import Canon.FurtherNotions.ShapedTriangulation
import Canon.RingTheory.KTheory.FlattenedBloch.Sanity

/-!
# Potentials of strong flattenings

Flattenings of the shapes of an oriented ideal triangulation are strong exactly when each
log-parameter, with the sign of its corner, and each parity is a difference of the values of a
function at two sides.  Where the numbers of the vertices come from orders that agree on the faces,
they are the strong flattenings of the ordered gluing.

## Main definitions

* `FurtherNotions.IsNumbering`: an ordered gluing and the same gluing with other numbers.

## Main results

* `FurtherNotions.isStrongFlattening_of_potentials`, `FurtherNotions.exists_potentials`.
* `FurtherNotions.isStrongFlattening_iff_ordered`, `FurtherNotions.isNormalPath_iff_ordered`.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra FlattenedBloch StrongFlattening

namespace FurtherNotions

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N} {K : OrderedGluing}

/-- **Potentials.**  Flattenings of the shapes are strong when each log-parameter, with the sign of
its corner, and each parity is a difference of the values of a function at two sides. -/
theorem isStrongFlattening_of_potentials (hT : T.IsOrientedIdeal) {z : T.Tet → ℂ}
    {F : T.Tet → Flattening} (hz : ∀ t, (F t).z.1 = z t) {φ : T.Tet × Fin 4 × Fin 4 → ℂ}
    (hφ : ∀ s : T.Tet × Equiv.Perm (Fin 4), φ (nextSide T s) = φ (s.1, s.2 0, s.2 2) -
      ((Equiv.Perm.sign s.2 : ℤ) : ℂ) * (F s.1).logParam (leadingEdge s.2).parameterIndex)
    {ψ : T.Tet × Fin 4 → ZMod 2}
    (hψ : ∀ s : T.Tet × Equiv.Perm (Fin 4), ψ (T.neighbourSide s.1 (s.2 3)) =
      ψ (s.1, s.2 2) + (F s.1).parity (leadingEdge s.2).parameterIndex) :
    IsStrongFlattening T z F := by
  have h := sum_cornerCount_eq_zero (w := fun t => (F t).logParam) hφ
  refine ⟨hT, hz, fun e => ?_, h, fun m γ hγ => sum_passage_eq_zero hψ hγ⟩
  obtain ⟨L, hL⟩ := exists_edgeLoop hT e
  have h' := h L
  simp only [hL, Int.cast_natCast] at h'
  exact h'

open SpineCalculus.OneLoop in
/-- Strong flattenings have potentials. -/
theorem exists_potentials {z : T.Tet → ℂ} {F : T.Tet → Flattening} (h : IsStrongFlattening T z F) :
    (∃ φ : T.Tet × Fin 4 × Fin 4 → ℂ, ∀ s : T.Tet × Equiv.Perm (Fin 4),
      φ (nextSide T s) = φ (s.1, s.2 0, s.2 2) -
        ((Equiv.Perm.sign s.2 : ℤ) : ℂ) * (F s.1).logParam (leadingEdge s.2).parameterIndex) ∧
    ∃ ψ : T.Tet × Fin 4 → ZMod 2, ∀ s : T.Tet × Equiv.Perm (Fin 4),
      ψ (T.neighbourSide s.1 (s.2 3)) =
        ψ (s.1, s.2 2) + (F s.1).parity (leadingEdge s.2).parameterIndex := by
  obtain ⟨hT, hz, -, hL, hγ⟩ := h
  have find : ∀ a b d : Fin 4, b ≠ a → d ≠ a → d ≠ b →
      ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 3 = b ∧ π 2 = d := by decide +kernel
  constructor
  · let M : T.Tet → Fin 3 → ℂ := fun t => ![0, -(F t).logParam 2, (F t).logParam 1]
    have hM : ∀ (t : T.Tet) (s : Equiv.Perm (Fin 4)),
        ((Equiv.Perm.sign s : ℤ) : ℂ) * (F t).logParam (leadingEdge s).parameterIndex =
          M t (pairIndex (s 0) (s 2)) - M t (pairIndex (s 0) (s 3)) := fun t s => by
      have h : ∀ j, (F t).logParam j = M t (j + 1) - M t (j + 2) := fun j => by
        have := FlattenedBlochSanity.logParam_sum (F t)
        fin_cases j <;> simp [M]
        linear_combination this
      rcases pairIndex_of_sign s with ⟨hs, h2, h3⟩ | ⟨hs, h2, h3⟩ <;> rw [hs, h2, h3, h] <;> simp
    obtain ⟨c, hc⟩ := exists_invariant_potential (σ := back (T := T)) (ctx := fun x => x.1.1)
      (Q := fun x => M x.1.1.1 (pairIndex x.1.1.2 x.1.2)) (fun x hx => T.neighbourSide_ne _ _
        (congrArg (fun x : Crossing T => (x.1.1.1, x.1.2)) hx)) back_back fun m γ h => by
          have key : ∀ k, ∃ π : Equiv.Perm (Fin 4), π 0 = (γ k).1.1.1.2 ∧ π 3 = (γ k).2.1.2 ∧
              π 2 = (γ k).1.1.2 := fun k =>
            find _ _ _ (by rw [(h k).1]; exact (γ k).2.2) (γ k).1.2 fun e =>
              (h k).2.1 (Subtype.ext (Prod.ext (h k).1 e))
          choose π h0 h3 h2 using key
          let L : T.CuspLoop :=
            { n := m
              step := fun k => ((γ k).1.1.1.1, π k)
              ideal_step := fun k => hT.1 _ _
              tet_step_succ := fun k => by
                dsimp only
                rw [h2, h3, ← (h k).2.2, (h k).1]
                rfl
              vertex_step_succ := fun k => by
                dsimp only
                rw [h0, h0, h3, ← (h k).2.2, (h k).1]
                rfl }
          have hs := hL L
          rw [sum_cornerCount L fun t => (F t).logParam] at hs
          refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hs
          have := hM (γ k).1.1.1.1 (π k)
          rw [h0, h2, h3] at this
          rw [neg_mul]
          show M (γ k).2.1.1.1 (pairIndex (γ k).2.1.1.2 _) - _ = -(_ * _)
          rw [← (h k).1]
          exact (neg_eq_iff_eq_neg.2 (this.trans (neg_sub _ _).symm)).symm
    refine ⟨fun x => M x.1 (pairIndex x.2.1 x.2.2) + c (x.1, x.2.1), fun s => ?_⟩
    have h := hc ⟨((s.1, s.2 0), s.2 3), s.2.injective.ne (by decide)⟩
    refine h.symm.trans ?_
    dsimp only
    rw [hM]
    ring
  · have h2' : (2 : ZMod 2) = 0 := rfl
    let q : T.Tet → Fin 4 → ZMod 2 := fun t => ![0, (F t).p + 1, (F t).q + 1, (F t).p + (F t).q]
    have hq : ∀ (t : T.Tet) (s : Equiv.Perm (Fin 4)),
        (F t).parity (leadingEdge s).parameterIndex = q t (s 2) + q t (s 3) + 1 := fun t s => by
      have h : ∀ (x y : ZMod 2) (s : Equiv.Perm (Fin 4)),
          (![x, y, x + y + 1] : Fin 3 → ZMod 2) (leadingEdge s).parameterIndex =
            ![0, x + 1, y + 1, x + y] (s 2) + ![0, x + 1, y + 1, x + y] (s 3) + 1 := by
        decide +kernel
      exact h _ _ s
    let r : T.Tet × Fin 4 → ZMod 2 := fun x => if (T.side.symm x).2 then 1 else 0
    have hr : ∀ x : T.Tet × Fin 4, r (T.neighbourSide x.1 x.2) = r x + 1 := fun x => by
      simp only [r, neighbourSide, Equiv.symm_apply_apply]
      cases (T.side.symm x).2 <;> decide
    obtain ⟨c, hc⟩ := exists_invariant_potential (σ := fun x : T.Tet × Fin 4 =>
      T.neighbourSide x.1 x.2) (ctx := Prod.fst) (Q := fun x => q x.1 x.2 + r x)
      (fun x => T.neighbourSide_ne _ _) (fun x => T.neighbourSide_neighbourSide _ _)
      fun m γ h => by
        have key : ∀ k, ∃ π : Equiv.Perm (Fin 4), π 3 = (γ k).2.2 ∧ π 2 = (γ k).1.2 := fun k => by
          have h' : ∀ a b : Fin 4, a ≠ b → ∃ π : Equiv.Perm (Fin 4), π 3 = b ∧ π 2 = a := by
            decide +kernel
          exact h' _ _ fun e => (h k).2.1 (Prod.ext (h k).1 e)
        choose π h3 h2 using key
        have hs := hγ m (fun k => ((γ k).1.1, π k)) fun k => by
          dsimp only
          rw [h2, h3, (h k).1]
          exact (h k).2.2.symm
        simp only [hq, h2, h3, Finset.sum_add_distrib] at hs
        have hr' : ∑ k, r (γ k).1 = ∑ k, (r (γ k).2 + 1) :=
          (Equiv.sum_comp (Equiv.addRight 1) fun k => r (γ k).1).symm.trans
            (Finset.sum_congr rfl fun k _ =>
              (congrArg r (h k).2.2.symm).trans (hr (γ k).2))
        have h1 : ∀ k, q (γ k).2.1 (γ k).2.2 = q (γ k).1.1 (γ k).2.2 := fun k => by rw [(h k).1]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hr', h1]
        linear_combination hs - (∑ k, q (γ k).1.1 (γ k).1.2 + ∑ k : Fin (m + 1), 1) * h2'
    refine ⟨fun x => q x.1 x.2 + c x.1, fun s => ?_⟩
    have h := hc (s.1, s.2 3)
    have h' := hr (s.1, s.2 3)
    dsimp only at h h' ⊢
    rw [hq]
    linear_combination -h - h' - (q s.1 (s.2 2) + 1) * h2'

/-- The gluing `T` is the ordered gluing `K` with other numbers: the tetrahedron `t` is `e t`, and
the vertex `a` of `e t` has the number `τ t a`. -/
def IsNumbering (T : GluedTetrahedra N) (K : OrderedGluing) (e : T.Tet ≃ Fin K.numTet)
    (τ : T.Tet → Equiv.Perm (Fin 4)) : Prop :=
  ∀ t i, ∃ i', K.partner (e t, i) = (e (T.neighbourSide t (τ t i)).1, i') ∧
    τ (T.neighbourSide t (τ t i)).1 i' = (T.neighbourSide t (τ t i)).2 ∧
    ∀ l : Fin 3, T.gluingPerm t (τ t i) (τ t (i.succAbove l)) =
      τ (T.neighbourSide t (τ t i)).1 (i'.succAbove l)

variable {e : T.Tet ≃ Fin K.numTet} {τ : T.Tet → Equiv.Perm (Fin 4)}
  {F : Fin K.numTet → Flattening} {G : T.Tet → Flattening}

/-- The numbers in the order of a tetrahedron of the vertices of a passage. -/
theorem passage_spec : ∀ s : Equiv.Perm (Fin 4),
    OrderedGluing.cornerSign 1 (s 0) (s 2) (s 3) = Equiv.Perm.sign s ∧
      OrderedGluing.fourth (s 0) (s 2) (s 3) = s 1 ∧ edgePair (s 0) (s 1) = edgePair (s 2) (s 3) ∧
        (leadingEdge s).parameterIndex = pairIndex (s 0) (s 1) := by
  decide +kernel

/-- The signs of the numberings are an orientation of the ordered gluing. -/
theorem IsNumbering.sign_mul (hT : T.IsOrientedIdeal) (h : IsNumbering T K e τ) {t : T.Tet}
    {i i' : Fin 4} (h' : K.partner (e t, i) = (e (T.neighbourSide t (τ t i)).1, i')) :
    Equiv.Perm.sign (τ (T.neighbourSide t (τ t i)).1) * Equiv.Perm.sign (τ t) =
      (-1) ^ (i + i' + 1 : ℕ) := by
  have key : ∀ (s : Equiv.Perm (Fin 4)) (i i' : Fin 4), s i = i' →
      (∀ l : Fin 3, s (i.succAbove l) = i'.succAbove l) →
        Equiv.Perm.sign s = (-1) ^ (i + i' : ℕ) := by decide +kernel
  obtain ⟨j, h1, h2, h3⟩ := h t i
  obtain rfl : i' = j := (Prod.ext_iff.1 (h'.symm.trans h1)).2
  have h4 := key ((τ (T.neighbourSide t (τ t i)).1)⁻¹ * T.gluingPerm t (τ t i) * τ t) i i'
    (by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, gluingPerm_apply_self, ← h2,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    fun l => by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, hT.sign_gluingPerm, Equiv.Perm.sign_inv] at h4
  rw [pow_succ, ← h4]
  simp [mul_comm]

/-- The signs of the numberings, reversed, are an orientation of the ordered gluing. -/
theorem IsNumbering.isOrientation (hT : T.IsOrientedIdeal) (h : IsNumbering T K e τ) :
    K.IsOrientation fun k => -(Equiv.Perm.sign (τ (e.symm k)) : ℤ) := by
  refine ⟨fun k => ?_, fun f => ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (τ (e.symm k))) with h | h <;> simp [h]
  · obtain ⟨k, i⟩ := f
    obtain ⟨t, rfl⟩ := e.surjective k
    obtain ⟨i', h1, -⟩ := h t i
    have h2 := congrArg (Units.val (α := ℤ)) (h.sign_mul hT h1)
    rw [h1]
    simp only [Equiv.symm_apply_apply]
    push_cast [pow_succ, pow_add] at h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign (τ t)) with h3 | h3 <;>
      rcases neg_one_pow_eq_or ℤ (i : ℕ) with h4 | h4 <;>
        rcases neg_one_pow_eq_or ℤ (i' : ℕ) with h5 | h5 <;> rw [h3, h4, h5] at h2 <;>
          rw [h3, h4, h5] <;> push_cast at h2 ⊢ <;> linarith

/-- The side after a passage, in the numbers of the ordered gluing. -/
theorem IsNumbering.next (h : IsNumbering T K e τ) (t : T.Tet) (s : Equiv.Perm (Fin 4)) :
    ∃ (t' : T.Tet) (i' : Fin 4) (l : Fin 3), (s 3).succAbove l = s 0 ∧
      K.partner (e t, s 3) = (e t', i') ∧ T.neighbourSide t (τ t (s 3)) = (t', τ t' i') ∧
        nextSide T (t, τ t * s) = (t', τ t' (i'.succAbove l), τ t' i') := by
  obtain ⟨i', h1, h2, h3⟩ := h t (s 3)
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (s.injective.ne (by decide : (0 : Fin 4) ≠ 3))
  have h4 := h3 l
  rw [hl] at h4
  exact ⟨_, i', l, hl, h1, Prod.ext rfl h2.symm, Prod.ext rfl (Prod.ext h4 h2.symm)⟩

/-- The sign of a numbering as a number modulo `2`. -/
def signBit (s : Equiv.Perm (Fin 4)) : ZMod 2 :=
  if Equiv.Perm.sign s = 1 then 1 else 0

/-- Across a face the signs change by the numbers of its two sides. -/
theorem IsNumbering.signBit (hT : T.IsOrientedIdeal) (h : IsNumbering T K e τ) {t t' : T.Tet}
    {i i' : Fin 4} (h1 : K.partner (e t, i) = (e t', i'))
    (h2 : T.neighbourSide t (τ t i) = (t', τ t' i')) :
    FurtherNotions.signBit (τ t') + (i' : ℕ) = FurtherNotions.signBit (τ t) + (i : ℕ) + 1 := by
  obtain rfl : (T.neighbourSide t (τ t i)).1 = t' := congrArg Prod.fst h2
  have h3 := h.sign_mul hT h1
  simp only [FurtherNotions.signBit]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (τ t)) with h4 | h4 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (τ (T.neighbourSide t (τ t i)).1)) with h5 | h5 <;>
    rw [h4, h5] at h3 <;> rw [h4, h5] <;> clear h1 h2 h4 h5 <;> revert i i' <;> decide

/-- The log-parameter at a corner and the parity of a passage, by the numbers of the ordered
gluing. -/
theorem corner_spec {t : T.Tet}
    (hw : ∀ a b, a ≠ b → (G t).logParam (pairIndex (τ t a) (τ t b)) =
      -((Equiv.Perm.sign (τ t) : ℤ) : ℂ) * (F (e t)).edgeParam a b)
    (hp : ∀ a b, a ≠ b → (G t).parity (pairIndex (τ t a) (τ t b)) = (F (e t)).edgeParity a b)
    (s : Equiv.Perm (Fin 4)) :
    ((Equiv.Perm.sign (τ t * s) : ℤ) : ℂ) * (G t).logParam (leadingEdge (τ t * s)).parameterIndex =
        sideLog (F (e t)) (s 0) (s 2) - sideLog (F (e t)) (s 0) (s 3) ∧
      (G t).parity (leadingEdge (τ t * s)).parameterIndex =
        sideExponent (F (e t)) (s 2) + sideExponent (F (e t)) (s 3) +
          (((s 2 : Fin 4) : ℕ) + ((s 3 : Fin 4) : ℕ) + 1) := by
  obtain ⟨h1, h2, h3, -⟩ := passage_spec s
  have h4 := (passage_spec (τ t * s)).2.2.2
  have h5 := cornerSign_smul_edgeParam (F (e t)) (s.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (s.injective.ne (by decide : (0 : Fin 4) ≠ 3)) (s.injective.ne (by decide : (2 : Fin 4) ≠ 3))
  rw [h1, h2, zsmul_eq_mul] at h5
  rw [h4, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hw _ _ (s.injective.ne (by decide)),
    hp _ _ (s.injective.ne (by decide))]
  constructor
  · rw [Equiv.Perm.sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (τ t)) with hs | hs <;> rw [hs] <;>
      push_cast <;> linear_combination -h5
  · rw [← edgeParity_eq _ (s.injective.ne (by decide : (2 : Fin 4) ≠ 3)), Flattening.edgeParity,
      Flattening.edgeParity, h3]

/-- **Ordered gluings.**  A strong flattening of an ordered gluing is one of the same gluing with
other numbers. -/
theorem isStrongFlattening_of_ordered (hT : T.IsOrientedIdeal) (h : IsNumbering T K e τ)
    (hw : ∀ t a b, a ≠ b → (G t).logParam (pairIndex (τ t a) (τ t b)) =
      -((Equiv.Perm.sign (τ t) : ℤ) : ℂ) * (F (e t)).edgeParam a b)
    (hp : ∀ t a b, a ≠ b → (G t).parity (pairIndex (τ t a) (τ t b)) = (F (e t)).edgeParity a b)
    (hF : FlattenedBloch.IsStrongFlattening K (fun k => -(Equiv.Perm.sign (τ (e.symm k)) : ℤ)) F) :
    FurtherNotions.IsStrongFlattening T (fun t => (G t).z.1) G := by
  obtain ⟨c, g, hg, hc, hb⟩ := exists_potentials_of_isStrongFlattening hF.1 hF
  let b : Fin K.numTet → ZMod 2 := fun t => if g t = 1 then 0 else 1
  have hgb : ∀ t, paritySign (b t) = g t := fun t => by
    rcases mul_self_eq_one_iff.1 (hg t) with h | h <;> norm_num [b, h, paritySign, ZMod.val_one]
  have hb' : ∀ f : Fin K.numTet × Fin 4, b (K.partner f).1 +
      sideExponent (F (K.partner f).1) (K.partner f).2 = b f.1 + sideExponent (F f.1) f.2 :=
    fun f => paritySign_injective (by
      rw [paritySign_add, paritySign_add, hgb, hgb, paritySign_sideExponent,
        paritySign_sideExponent]
      exact (hb f).symm)
  refine isStrongFlattening_of_potentials hT (fun _ => rfl)
    (φ := fun x => sideLog (F (e x.1)) ((τ x.1).symm x.2.1) ((τ x.1).symm x.2.2) +
      c (e x.1) ((τ x.1).symm x.2.1))
    (ψ := fun x => sideExponent (F (e x.1)) ((τ x.1).symm x.2) + b (e x.1) +
      ((((τ x.1).symm x.2 : Fin 4) : ℕ) : ZMod 2) + signBit (τ x.1)) ?_ ?_
  · rintro ⟨t, s⟩
    obtain ⟨s, rfl⟩ : ∃ s', s = τ t * s' := ⟨(τ t)⁻¹ * s, by simp⟩
    obtain ⟨t', i', l, hl, h1, -, h2⟩ := h.next t s
    have h3 := hc (e t, s 3) l
    rw [h1, hl] at h3
    rw [h2, (corner_spec (hw t) (hp t) s).1]
    simp only [Equiv.symm_apply_apply, Equiv.Perm.mul_apply]
    exact h3.symm.trans (by ring)
  · rintro ⟨t, s⟩
    obtain ⟨s, rfl⟩ : ∃ s', s = τ t * s' := ⟨(τ t)⁻¹ * s, by simp⟩
    obtain ⟨t', i', l, hl, h1, h2, -⟩ := h.next t s
    have h3 := hb' (e t, s 3)
    rw [h1] at h3
    rw [(corner_spec (hw t) (hp t) s).2]
    have h4 := h.signBit hT h1 h2
    have h5 : (2 : ZMod 2) = 0 := rfl
    simp only [Equiv.symm_apply_apply, Equiv.Perm.mul_apply, h2]
    linear_combination h3 + h4 - (sideExponent (F (e t)) (s 2) + ((s 2 : Fin 4) : ℕ)) * h5

/-- Conversely, where the numbers of the vertices come from agreeing orders, a strong flattening is
one of the ordered gluing. -/
theorem ordered_of_isStrongFlattening (hT : T.IsOrientedIdeal) (h : IsNumbering T K e τ)
    (hw : ∀ t a b, a ≠ b → (G t).logParam (pairIndex (τ t a) (τ t b)) =
      -((Equiv.Perm.sign (τ t) : ℤ) : ℂ) * (F (e t)).edgeParam a b)
    (hp : ∀ t a b, a ≠ b → (G t).parity (pairIndex (τ t a) (τ t b)) = (F (e t)).edgeParity a b)
    {z : T.Tet → ℂ} (hG : FurtherNotions.IsStrongFlattening T z G) :
    FlattenedBloch.IsStrongFlattening K (fun k => -(Equiv.Perm.sign (τ (e.symm k)) : ℤ)) F := by
  obtain ⟨⟨φ, hφ⟩, ψ, hψ⟩ := exists_potentials hG
  have find : ∀ a i j : Fin 4, i ≠ a → j ≠ a → i ≠ j →
      ∃ s : Equiv.Perm (Fin 4), s 0 = a ∧ s 2 = i ∧ s 3 = j := by decide +kernel
  have find' : ∀ a i i' : Fin 4, i ≠ a → i' ≠ a → ∃ j, j ≠ a ∧ i ≠ j ∧ i' ≠ j := by decide
  let Φ : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a i =>
    φ (t, τ t a, τ t i) - sideLog (F (e t)) a i
  have hA : ∀ t (s : Equiv.Perm (Fin 4)), φ (nextSide T (t, τ t * s)) =
      sideLog (F (e t)) (s 0) (s 3) + Φ t (s 0) (s 2) := fun t s => by
    rw [hφ, (corner_spec (hw t) (hp t) s).1]
    simp only [Φ, Equiv.Perm.mul_apply]
    ring
  have hB : ∀ t a i i', i ≠ a → i' ≠ a → Φ t a i = Φ t a i' := fun t a i i' hi hi' => by
    obtain ⟨j, hj, hij, hij'⟩ := find' a i i' hi hi'
    obtain ⟨s, h0, h2, h3⟩ := find a i j hi hj hij
    obtain ⟨s', h0', h2', h3'⟩ := find a i' j hi' hj hij'
    have h4 := hA t s
    have h5 := hA t s'
    rw [show nextSide T (t, τ t * s) = nextSide T (t, τ t * s') by
      simp only [nextSide, Equiv.Perm.mul_apply, h0, h3, h0', h3'], h5, h0, h2, h3, h0', h2',
      h3'] at h4
    exact (add_left_cancel h4).symm
  let B : T.Tet → Fin 4 → ZMod 2 := fun t i =>
    ψ (t, τ t i) + sideExponent (F (e t)) i + (i : ℕ) + signBit (τ t)
  have h2z : (2 : ZMod 2) = 0 := rfl
  have hA' : ∀ t (s : Equiv.Perm (Fin 4)), ψ (T.neighbourSide t (τ t (s 3))) =
      B t (s 2) + signBit (τ t) + sideExponent (F (e t)) (s 3) + ((s 3 : Fin 4) : ℕ) + 1 :=
    fun t s => by
      have h1 := hψ (t, τ t * s)
      rw [(corner_spec (hw t) (hp t) s).2] at h1
      refine h1.trans ?_
      simp only [B, Equiv.Perm.mul_apply]
      linear_combination -signBit (τ t) * h2z
  have find₂ : ∀ i j : Fin 4, i ≠ j → ∃ s : Equiv.Perm (Fin 4), s 2 = i ∧ s 3 = j := by
    decide +kernel
  have find₂' : ∀ i i' : Fin 4, ∃ j, i ≠ j ∧ i' ≠ j := by decide
  have hB' : ∀ t i i', B t i = B t i' := fun t i i' => by
    obtain ⟨j, hj, hj'⟩ := find₂' i i'
    obtain ⟨s, h2, h3⟩ := find₂ i j hj
    obtain ⟨s', h2', h3'⟩ := find₂ i' j hj'
    have h4 := hA' t s
    have h5 := hA' t s'
    rw [h2, h3] at h4
    rw [h2', h3'] at h5
    linear_combination h5 - h4
  refine StrongFlattening.isStrongFlattening_of_potentials (h.isOrientation hT)
    (fun k a => Φ (e.symm k) a (a + 1)) (fun k => paritySign (B (e.symm k) 0)) (fun k => ?_)
    (fun f l => ?_) fun f => ?_
  · rw [← paritySign_add, CharTwo.add_self_eq_zero]
    simp [paritySign]
  · obtain ⟨k, i⟩ := f
    obtain ⟨t, rfl⟩ := e.surjective k
    have hi := Fin.succAbove_ne i l
    obtain ⟨j, hj, hij, -⟩ := find' (i.succAbove l) i i hi.symm hi.symm
    obtain ⟨s, h0, h2, h3⟩ := find (i.succAbove l) j i hj hi.symm hij.symm
    obtain ⟨t', i', l', hl, h4, -, h5⟩ := h.next t s
    have h6 := hA t s
    rw [h0, h3] at hl
    obtain rfl := Fin.succAbove_right_injective hl
    rw [h5, h0, h2, h3] at h6
    rw [h3] at h4
    have hne : ∀ a : Fin 4, a + 1 ≠ a := by decide
    dsimp only
    rw [h4, e.symm_apply_apply, e.symm_apply_apply, hB t _ _ j (hne _) hj,
      hB t' _ _ i' (hne _) (Fin.succAbove_ne i' l').symm]
    exact h6.symm.trans (by simp only [Φ]; ring)
  · obtain ⟨k, i⟩ := f
    obtain ⟨t, rfl⟩ := e.surjective k
    obtain ⟨j, hj, -⟩ := find₂' i i
    obtain ⟨s, h2, h3⟩ := find₂ j i hj.symm
    obtain ⟨t', i', -, -, h4, h5, -⟩ := h.next t s
    have h6 := hA' t s
    rw [h3] at h4 h5 h6
    have h7 := h.signBit hT h4 h5
    dsimp only
    rw [h4, e.symm_apply_apply, e.symm_apply_apply, ← paritySign_sideExponent,
      ← paritySign_sideExponent, ← paritySign_add, ← paritySign_add]
    congr 1
    rw [h5] at h6
    have h8 : B t' 0 = ψ (t', τ t' i') + sideExponent (F (e t')) i' + (i' : ℕ) + signBit (τ t') :=
      hB' t' 0 i'
    have h9 := hB' t 0 (s 2)
    linear_combination h9 - h8 - h6 - h7 -
      (signBit (τ t) + (i : ℕ) + 1 + sideExponent (F (e t')) i') * h2z

/-- **Ordered gluings.**  Where the numbers of the vertices come from agreeing orders, the strong
flattenings are those of the ordered gluing. -/
theorem isStrongFlattening_iff_ordered (hT : T.IsOrientedIdeal) (h : IsNumbering T K e τ)
    (hw : ∀ t a b, a ≠ b → (G t).logParam (pairIndex (τ t a) (τ t b)) =
      -((Equiv.Perm.sign (τ t) : ℤ) : ℂ) * (F (e t)).edgeParam a b)
    (hp : ∀ t a b, a ≠ b → (G t).parity (pairIndex (τ t a) (τ t b)) = (F (e t)).edgeParity a b) :
    FurtherNotions.IsStrongFlattening T (fun t => (G t).z.1) G ↔
      FlattenedBloch.IsStrongFlattening K (fun k => -(Equiv.Perm.sign (τ (e.symm k)) : ℤ)) F :=
  ⟨ordered_of_isStrongFlattening hT h hw hp, isStrongFlattening_of_ordered hT h hw hp⟩

/-- The closed normal paths are those of the ordered gluing. -/
theorem isNormalPath_iff_ordered (h : IsNumbering T K e τ) {m : ℕ}
    (γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4)) :
    FurtherNotions.IsNormalPath T γ ↔ K.IsNormalPath fun k =>
      (e (γ k).1, (τ (γ k).1).symm ((γ k).2 2), (τ (γ k).1).symm ((γ k).2 3)) := by
  refine forall_congr' fun k => ?_
  obtain ⟨i', h1, h2, -⟩ := h (γ k).1 ((τ (γ k).1).symm ((γ k).2 3))
  rw [finRotate_apply]
  dsimp only
  rw [h1]
  rw [Equiv.apply_symm_apply] at h2 ⊢
  rw [Prod.ext_iff, Prod.ext_iff]
  constructor
  · rintro ⟨h3, h4⟩
    dsimp only at h3 h4 ⊢
    rw [h3, h4]
    exact ⟨rfl, (Equiv.eq_symm_apply _).2 h2⟩
  · rintro ⟨h3, h4⟩
    have h5 := e.injective h3
    dsimp only at h4 ⊢
    refine ⟨h5.symm, ?_⟩
    rw [← h2, h4, h5, Equiv.apply_symm_apply]

end FurtherNotions
end
