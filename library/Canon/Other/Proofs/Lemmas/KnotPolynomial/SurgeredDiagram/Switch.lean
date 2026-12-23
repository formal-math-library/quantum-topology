import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Solutions
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.SwitchVisits
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The surgered matrix under a switch of a crossing of a component with itself

Switching a crossing of a component other than `K` with itself changes only the longitude of that
component. Modulo the other rows the change is a multiple of the colour at one visit, so the
determinant moves by `T ^ k + T ^ (-k) - 2` times the minor with that colour cut, where `k` is the
level of the loop at the crossing.

## Main results

* `Canon.LinkDiagram.det_surgeredMatrix_switchCrossing`
-/

noncomputable section

open scoped LaurentPolynomial Matrix
open LaurentPolynomial (T)
open Function Finset

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {x : Fin D.numCrossings} {v₀ : Fin D.numCrossings × Bool}
  (hx : D.componentAt (x, false) = D.componentAt (x, true))
  (hxK : D.componentAt (x, true) ≠ D.componentAt v₀)

theorem knotDegree_switchCrossing (v : Fin D.numCrossings × Bool) :
    (D.switchCrossing x).knotDegree ((D.switchCrossing x).componentAt (switchVisit x v₀))
      (switchVisit x v) = D.knotDegree (D.componentAt v₀) v :=
  if_congr (componentAt_switchCrossing_eq_iff x v v₀) rfl rfl

include hx in
theorem knotDegree_switchCrossing_crossing (d : Fin D.numCrossings) (b : Bool) :
    (D.switchCrossing x).knotDegree ((D.switchCrossing x).componentAt (switchVisit x v₀)) (d, b) =
      D.knotDegree (D.componentAt v₀) (d, b) :=
  if_congr (componentAt_switchCrossing_crossing_eq_iff x hx d b v₀) rfl rfl

include hx hxK in
theorem knotDegree_crossing (b : Bool) : D.knotDegree (D.componentAt v₀) (x, b) = 0 :=
  if_neg (by cases b <;> simp [hx, hxK])

theorem longitudeExponent_switchCrossing {v : Fin D.numCrossings × Bool} (h : v.1 ≠ x) :
    (D.switchCrossing x).longitudeExponent v = D.longitudeExponent v := by
  obtain ⟨d, b⟩ := v
  exact if_congr Iff.rfl rfl ((sign_switchCrossing x d).trans (if_neg h))

include hx hxK in
theorem levelStep_switchCrossing (v : Fin D.numCrossings × Bool) :
    (D.switchCrossing x).levelStep ((D.switchCrossing x).componentAt (switchVisit x v₀))
      (switchVisit x v) = D.levelStep (D.componentAt v₀) v := by
  obtain ⟨d, b⟩ := v
  refine (congrArg₂ (· * ·) rfl (knotDegree_switchCrossing_crossing hx d true)).trans ?_
  show _ = D.longitudeExponent (d, b) * _
  by_cases h : d = x
  · subst h
    simp [knotDegree_crossing hx hxK]
  · exact congrArg (· * _) ((congrArg (D.switchCrossing x).longitudeExponent
      (switchVisit_of_ne x h b)).trans (longitudeExponent_switchCrossing h))

include hx hxK in
theorem knotLevel_switchCrossing (v : Fin D.numCrossings × Bool) (j : ℕ) :
    (D.switchCrossing x).knotLevel ((D.switchCrossing x).componentAt (switchVisit x v₀))
      (switchVisit x v) j = D.knotLevel (D.componentAt v₀) v j :=
  sum_congr rfl fun i _ => (congrArg _ (iterate_nextVisit_switchCrossing x (i + 1) v)).trans
    (levelStep_switchCrossing hx hxK _)

theorem upperCoeff_lower (E : LinkDiagram) (K : E.Component) (d : Fin E.numCrossings) :
    E.upperCoeff K (d, false) =
      if E.isPositive d then 1 else -T (-E.knotDegree K (d, true)) := rfl

theorem upperCoeff_upper (E : LinkDiagram) (K : E.Component) (d : Fin E.numCrossings) :
    E.upperCoeff K (d, true) = 0 := rfl

include hx in
theorem upperCoeff_switchCrossing {v : Fin D.numCrossings × Bool} (h : v.1 ≠ x) :
    (D.switchCrossing x).upperCoeff ((D.switchCrossing x).componentAt (switchVisit x v₀)) v =
      D.upperCoeff (D.componentAt v₀) v := by
  obtain ⟨d, b⟩ := v
  cases b
  · have hp : (D.switchCrossing x).isPositive d = D.isPositive d := if_neg h
    have key : ∀ (p p' : Bool) (k k' : ℤ), p = p' → k = k' →
        (if p then (1 : ℤ[T;T⁻¹]) else -T (-k)) = if p' then 1 else -T (-k') := by
      rintro p _ k _ rfl rfl; rfl
    refine (upperCoeff_lower (D.switchCrossing x) _ d).trans ?_
    refine Eq.trans ?_ (upperCoeff_lower D _ d).symm
    exact key _ _ _ _ hp (knotDegree_switchCrossing_crossing hx d true)
  · exact (upperCoeff_upper (D.switchCrossing x) _ d).trans (upperCoeff_upper D _ d).symm

theorem upperStart_switchCrossing {d : Fin D.numCrossings} (h : d ≠ x) :
    (D.switchCrossing x).upperStart d = switchVisit x (D.upperStart d) :=
  (edgeStart_switchCrossing x (d, 1)).trans (congrArg (fun y => switchVisit x (D.edgeStart y))
    (switchSlot_apply_of_ne x h))

theorem single_switchVisit (a u : Fin D.numCrossings × Bool) :
    (Pi.single (M := fun _ => ℤ[T;T⁻¹]) (switchVisit x a) 1 :
        Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) (switchVisit x u) =
      (Pi.single a 1 : Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) u := by
  rw [Pi.single_apply, Pi.single_apply]
  exact if_congr (switchVisit_involutive x).injective.eq_iff rfl rfl

theorem relationRow_apply (E : LinkDiagram) (K : E.Component)
    (w u : Fin E.numCrossings × Bool) :
    E.relationRow K w u = (Pi.single w 1 : Fin E.numCrossings × Bool → ℤ[T;T⁻¹]) u -
        T (E.levelStep K w) *
          (Pi.single (E.nextVisit.symm w) 1 : Fin E.numCrossings × Bool → ℤ[T;T⁻¹]) u -
        E.upperCoeff K w * (1 - T (E.knotDegree K w)) *
          (Pi.single (E.upperStart w.1) 1 : Fin E.numCrossings × Bool → ℤ[T;T⁻¹]) u := by
  rw [relationRow_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

include hx hxK in
/-- The rows of the relations are kept. -/
theorem relationRow_switchCrossing (w u : Fin D.numCrossings × Bool) :
    (D.switchCrossing x).relationRow ((D.switchCrossing x).componentAt (switchVisit x v₀))
      (switchVisit x w) (switchVisit x u) = D.relationRow (D.componentAt v₀) w u := by
  refine (relationRow_apply (D.switchCrossing x) _ (switchVisit x w) (switchVisit x u)).trans ?_
  refine Eq.trans ?_ (relationRow_apply D _ w u).symm
  have key : ∀ (A A' B B' C C' q q' : ℤ[T;T⁻¹]) (l l' k k' : ℤ), A = A' → l = l' → B = B' →
      k = k' → (k' = 0 ∨ q = q' ∧ C = C') →
      A - T l * B - q * (1 - T k) * C = A' - T l' * B' - q' * (1 - T k') * C' := by
    rintro A _ B _ C C' q q' l _ k _ rfl rfl rfl rfl (rfl | ⟨rfl, rfl⟩) <;> simp
  refine key _ _ _ _ _ _ _ _ _ _ _ _ (single_switchVisit w u) (levelStep_switchCrossing hx hxK w)
    ((congrArg (fun a => Pi.single (M := fun _ => ℤ[T;T⁻¹]) a (1 : ℤ[T;T⁻¹]) (switchVisit x u))
      (nextVisit_symm_switchCrossing x w)).trans (single_switchVisit _ u))
    (knotDegree_switchCrossing w) ?_
  obtain ⟨d, b⟩ := w
  by_cases h : d = x
  · subst h
    exact Or.inl (knotDegree_crossing hx hxK b)
  · exact Or.inr ⟨(congrArg _ (switchVisit_of_ne x h b)).trans (upperCoeff_switchCrossing hx h),
      (congrArg (fun a => Pi.single (M := fun _ => ℤ[T;T⁻¹]) a (1 : ℤ[T;T⁻¹])
        (switchVisit x u)) (upperStart_switchCrossing h)).trans (single_switchVisit _ u)⟩

/-- The longitude as a row. -/
theorem longitudeRow_eq {K : D.Component} (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0)
    (f : D.Component → ℤ) {v : Fin D.numCrossings × Bool} (hv : D.componentAt v ≠ K)
    (u : Fin D.numCrossings × Bool) :
    D.longitudeRow K f v u =
      ((f (D.componentAt v) - D.selfWrithe (D.componentAt v) : ℤ) : ℤ[T;T⁻¹]) *
        (Pi.single v 1 : Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) u +
      ∑ i ∈ range (minimalPeriod D.nextVisit v),
        T (-D.knotLevel K v (i + 1)) * D.upperCoeff K (D.nextVisit^[i + 1] v) *
          (Pi.single (D.upperStart (D.nextVisit^[i + 1] v).1) 1 :
            Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) u := by
  rw [longitudeRow, framedLongitude_visitColouring hlk _ f hv, degreeColour_left]
  simp [Finset.sum_apply, zsmul_eq_mul]

include hx hxK in
/-- The longitude after the switch, in the names of the old visits. -/
theorem longitudeRow_switchCrossing (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0)
    {f : D.Component → ℤ} {f' : (D.switchCrossing x).Component → ℤ}
    (hf' : ∀ v, f' ((D.switchCrossing x).componentAt (switchVisit x v)) = f (D.componentAt v))
    {w : Fin D.numCrossings × Bool} (hw : D.componentAt w ≠ D.componentAt v₀)
    (u : Fin D.numCrossings × Bool) :
    (D.switchCrossing x).longitudeRow ((D.switchCrossing x).componentAt (switchVisit x v₀)) f'
        (switchVisit x w) (switchVisit x u) =
      ((f (D.componentAt w) - (D.selfWrithe (D.componentAt w) -
          if D.componentAt (x, true) = D.componentAt w then 2 * D.sign x else 0) : ℤ) : ℤ[T;T⁻¹]) *
        (Pi.single w 1 : Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) u +
      ∑ i ∈ range (minimalPeriod D.nextVisit w),
        T (-D.knotLevel (D.componentAt v₀) w (i + 1)) *
          (D.switchCrossing x).upperCoeff ((D.switchCrossing x).componentAt (switchVisit x v₀))
            (switchVisit x (D.nextVisit^[i + 1] w)) *
          (Pi.single (M := fun _ => ℤ[T;T⁻¹])
            ((D.switchCrossing x).upperStart (D.nextVisit^[i + 1] w).1) 1 :
              Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) (switchVisit x u) := by
  refine (longitudeRow_eq (fun i j h => underMatrix_switchCrossing_eq_zero x hlk hx h) f'
    (v := switchVisit x w) (fun e => hw ((componentAt_switchCrossing_eq_iff x w v₀).1 e))
    (switchVisit x u)).trans ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) (congrArg (fun k : ℤ => (k : ℤ[T;T⁻¹]))
    (congrArg₂ (· - ·) (hf' w) (selfWrithe_switchCrossing x hx w))) (single_switchVisit w u)) ?_
  refine Finset.sum_congr (congrArg range (minimalPeriod_switchCrossing x w)) fun i _ => ?_
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg (fun k => T (-k)) (knotLevel_switchCrossing hx hxK w (i + 1)))
    (congrArg _ (iterate_nextVisit_switchCrossing x (i + 1) w))) ?_
  exact congrArg (fun a => Pi.single (M := fun _ => ℤ[T;T⁻¹])
    ((D.switchCrossing x).upperStart a.1) (1 : ℤ[T;T⁻¹]) (switchVisit x u))
      (iterate_nextVisit_switchCrossing x (i + 1) w)

include hx hxK in
theorem upperCoeff_switchCrossing_lower :
    (D.switchCrossing x).upperCoeff ((D.switchCrossing x).componentAt (switchVisit x v₀))
      (x, false) = ((-D.sign x : ℤ) : ℤ[T;T⁻¹]) := by
  have hp : (D.switchCrossing x).isPositive x = !D.isPositive x := if_pos rfl
  show (if (D.switchCrossing x).isPositive x then (1 : ℤ[T;T⁻¹]) else -T (-_)) = _
  cases h : D.isPositive x
  · rw [h] at hp
    exact (if_pos hp).trans (by simp [sign, h])
  · rw [h] at hp
    refine (if_neg (by rw [hp]; simp)).trans ?_
    refine (congrArg (fun k => -T (-k)) ((knotDegree_switchCrossing_crossing hx x true).trans
      (knotDegree_crossing hx hxK true))).trans ?_
    simp [sign, h]

/-- After the switch the edge used by the relation at the crossing starts next to the visit that
was lower. -/
theorem upperStart_switchCrossing_self :
    (D.switchCrossing x).upperStart x = switchVisit x (x, false) ∨
      (D.switchCrossing x).upperStart x = switchVisit x (D.nextVisit.symm (x, false)) := by
  have h := edgeStart_switchCrossing x (x, 1)
  cases hp : D.isPositive x
  · left
    refine h.trans (congrArg (switchVisit x) ?_)
    rw [switchSlot_apply, if_pos rfl, hp]
    exact D.edgeStart_outSlot (x, false)
  · right
    refine h.trans (congrArg (switchVisit x) ?_)
    rw [switchSlot_apply, if_pos rfl, hp]
    exact D.edgeStart_inSlot (x, false)

theorem upperStart_self :
    D.upperStart x = (x, true) ∨ D.upperStart x = D.nextVisit.symm (x, true) := by
  cases hp : D.isPositive x
  · right
    rw [upperStart, show (1 : Fin 4) = D.inSlot x true by simp [inSlot, hp]]
    exact D.edgeStart_inSlot (x, true)
  · left
    rw [upperStart, show (1 : Fin 4) = D.outSlot x true by simp [outSlot, hp]]
    exact D.edgeStart_outSlot (x, true)

/-- The linear map that replaces one row and takes the determinant reads along a component the
colour at its cut visit moved by the level. -/
theorem cramer_single_iterate_nextVisit {K : D.Component} (f : D.Component → ℤ)
    (b : D.Component → Fin D.numCrossings × Bool) (S : Finset D.Component)
    {v : Fin D.numCrossings × Bool} (hbv : b (D.componentAt v) = v) (hv : D.componentAt v ≠ K)
    {j : ℕ} (hj : j < minimalPeriod D.nextVisit v) :
    (D.surgeredMatrix K f b S)ᵀ.cramer (Pi.single (D.nextVisit^[j] v) 1) v =
      (T (D.knotLevel K v j) : ℤ[T;T⁻¹]) *
        (D.surgeredMatrix K f b S)ᵀ.cramer (Pi.single v 1) v := by
  induction j with
  | zero => simp [knotLevel]
  | succ j ih =>
    set z := D.nextVisit^[j + 1] v with hz
    have hzc : D.componentAt z = D.componentAt v := D.componentAt_iterate_nextVisit _ v
    have hzv : z ≠ v := D.iterate_nextVisit_ne j.succ_ne_zero hj
    have hrow : (D.surgeredMatrix K f b S)ᵀ.cramer (D.surgeredMatrix K f b S z) v = 0 := by
      rw [Matrix.cramer_transpose_apply]
      exact Matrix.det_zero_of_row_eq hzv (by
        rw [Matrix.updateRow_self, Matrix.updateRow_ne hzv])
    rw [D.surgeredMatrix_apply_of_ne K f b S (fun e => hzv (by rw [← e, hzc, hbv])),
      relationRow_eq, knotDegree, if_neg (hzc ▸ hv), LaurentPolynomial.T_zero, sub_self, mul_zero,
      zero_smul, sub_zero, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, sub_eq_zero,
      smul_eq_mul] at hrow
    rw [hrow, hz, iterate_succ_apply', Equiv.symm_apply_apply, ih (Nat.lt_of_succ_lt hj),
      ← mul_assoc, ← LaurentPolynomial.T_add, knotLevel_succ, iterate_succ_apply', add_comm]

include hx hxK in
/-- The change of the determinant of the surgered matrix under a switch of a crossing of a
component other than `K` with itself. -/
theorem det_surgeredMatrix_switchCrossing (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0)
    (f : D.Component → ℤ) {f' : (D.switchCrossing x).Component → ℤ}
    (hf' : ∀ v, f' ((D.switchCrossing x).componentAt (switchVisit x v)) = f (D.componentAt v))
    {b : D.Component → Fin D.numCrossings × Bool}
    {b' : (D.switchCrossing x).Component → Fin D.numCrossings × Bool}
    (hb' : ∀ v, b' ((D.switchCrossing x).componentAt (switchVisit x v)) =
      switchVisit x (b (D.componentAt v)))
    (hbx : b (D.componentAt (x, true)) = (x, true))
    {n : ℕ} (hn : D.nextVisit^[n] (x, true) = (x, false))
    (hnN : n < minimalPeriod D.nextVisit (x, true)) :
    ((D.switchCrossing x).surgeredMatrix ((D.switchCrossing x).componentAt (switchVisit x v₀)) f' b'
        {(D.switchCrossing x).componentAt (switchVisit x v₀)}).det =
      (D.surgeredMatrix (D.componentAt v₀) f b {D.componentAt v₀}).det -
        (D.sign x : ℤ[T;T⁻¹]) * (T (D.knotLevel (D.componentAt v₀) (x, true) n) +
            T (-D.knotLevel (D.componentAt v₀) (x, true) n) - 2) *
          (D.surgeredMatrix (D.componentAt v₀) f b
            {D.componentAt v₀, D.componentAt (x, true)}).det := by
  set K := D.componentAt v₀ with hK
  set A := D.surgeredMatrix K f b {K} with hA
  set K' := (D.switchCrossing x).componentAt (switchVisit x v₀) with hK'
  set A' : Matrix (Fin D.numCrossings × Bool) (Fin D.numCrossings × Bool) ℤ[T;T⁻¹] :=
    (D.switchCrossing x).surgeredMatrix K' f' b' {K'} with hA'
  let τ : Equiv.Perm (Fin D.numCrossings × Bool) := (switchVisit_involutive x).toPerm
  set B := A'.submatrix τ τ with hB
  set v : Fin D.numCrossings × Bool := (x, true) with hv
  have hbase : ∀ w, b' ((D.switchCrossing x).componentAt (switchVisit x w)) = switchVisit x w ↔
      b (D.componentAt w) = w := fun w => by
    rw [hb']; exact (switchVisit_involutive x).injective.eq_iff
  have hrows : ∀ w, w ≠ v → B w = A w := by
    intro w hwv
    funext u
    show (D.switchCrossing x).surgeredMatrix K' f' b' {K'} (switchVisit x w) (switchVisit x u) =
      D.surgeredMatrix K f b {K} w u
    by_cases hw : b (D.componentAt w) = w
    · by_cases hwK : D.componentAt w = K
      · rw [D.surgeredMatrix_apply_of_mem K f b {K} hw (mem_singleton.2 hwK)]
        exact (congrFun ((D.switchCrossing x).surgeredMatrix_apply_of_mem K' f' b' {K'}
          ((hbase w).2 hw) (mem_singleton.2 ((componentAt_switchCrossing_eq_iff x w v₀).2 hwK)))
          _).trans (single_switchVisit w u)
      · rw [D.surgeredMatrix_apply_of_notMem K f b {K} hw (by simpa using hwK),
          longitudeRow_eq hlk f hwK]
        refine (congrFun ((D.switchCrossing x).surgeredMatrix_apply_of_notMem K' f' b' {K'}
          ((hbase w).2 hw) fun e => hwK
            ((componentAt_switchCrossing_eq_iff x w v₀).1 (mem_singleton.1 e))) _).trans
          ((longitudeRow_switchCrossing hx hxK hlk hf' hwK u).trans ?_)
        have hc : D.componentAt (x, true) ≠ D.componentAt w := fun e =>
          hwv (by rw [← hw, ← e, hbx])
        rw [if_neg hc, sub_zero]
        refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
        set z := D.nextVisit^[i + 1] w with hz
        have hzx : z.1 ≠ x := fun e => hc (by
          rw [← D.componentAt_iterate_nextVisit (i + 1) w, ← hz,
            show z = (x, z.2) from Prod.ext e rfl]
          cases z.2 <;> simp [hx, hv])
        refine congrArg₂ (· * ·) (congrArg (_ * ·) ?_) ?_
        · exact (congrArg _ (switchVisit_of_ne x hzx z.2)).trans (upperCoeff_switchCrossing hx hzx)
        · exact (congrArg (fun a => Pi.single (M := fun _ => ℤ[T;T⁻¹]) a (1 : ℤ[T;T⁻¹])
            (switchVisit x u)) (upperStart_switchCrossing hzx)).trans (single_switchVisit _ u)
    · rw [D.surgeredMatrix_apply_of_ne K f b {K} hw]
      exact (congrFun ((D.switchCrossing x).surgeredMatrix_apply_of_ne K' f' b' {K'}
        fun e => hw ((hbase w).1 e)) _).trans (relationRow_switchCrossing hx hxK w u)
  -- the starts of the edges at the crossing whose colours enter the longitude
  obtain ⟨p, hp⟩ : ∃ p, (D.switchCrossing x).upperStart x = switchVisit x p ∧
      (p = (x, false) ∨ p = D.nextVisit.symm (x, false)) := by
    rcases upperStart_switchCrossing_self (D := D) (x := x) with h | h
    exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
  set N := minimalPeriod D.nextVisit v with hN
  set k := D.knotLevel K v n with hk
  have hlast : D.nextVisit^[N] v = v := iterate_minimalPeriod
  have hn0 : n ≠ 0 := fun e => by subst e; simp [hv] at hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn0
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_one_of_ne_zero (D.minimalPeriod_nextVisit_pos v).ne'
  rw [← hN] at hM
  have hlevN : D.knotLevel K v N = 0 := knotLevel_minimalPeriod hlk hxK
  have hstep : ∀ c, D.levelStep K (x, c) = 0 := fun c => by
    rw [levelStep, knotDegree_crossing hx hxK, mul_zero]
  have hlevM : D.knotLevel K v M = 0 := by
    rw [hM, knotLevel_succ, ← hM, hlast, hv, hstep, add_zero] at hlevN
    exact hlevN
  have hlevm : D.knotLevel K v m = k := by
    rw [hk, knotLevel_succ, hn, hstep, add_zero]
  let L : Fin D.numCrossings × Bool → ℤ[T;T⁻¹] := A v
  let Δ : Fin D.numCrossings × Bool → ℤ[T;T⁻¹] :=
    ((2 * D.sign x : ℤ) : ℤ[T;T⁻¹]) • Pi.single v 1 - (D.sign x : ℤ[T;T⁻¹]) • Pi.single p 1 -
      ((D.sign x : ℤ[T;T⁻¹]) * T (-k)) • Pi.single (D.upperStart x) 1
  have hvK : D.componentAt v ≠ K := hxK
  have hrowv : B v = A v + Δ := by
    funext u
    show (D.switchCrossing x).surgeredMatrix K' f' b' {K'} (switchVisit x v) (switchVisit x u) =
      D.surgeredMatrix K f b {K} v u + Δ u
    rw [D.surgeredMatrix_apply_of_notMem K f b {K} hbx (by simpa using hvK),
      longitudeRow_eq hlk f hvK]
    refine (congrFun ((D.switchCrossing x).surgeredMatrix_apply_of_notMem K' f' b' {K'}
      ((hbase v).2 hbx) fun e => hvK
        ((componentAt_switchCrossing_eq_iff x v v₀).1 (mem_singleton.1 e))) _).trans
      ((longitudeRow_switchCrossing hx hxK hlk hf' hvK u).trans ?_)
    rw [if_pos rfl]
    set e := fun a => (Pi.single a 1 : Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) u with he
    set t' := fun i => T (-D.knotLevel K v (i + 1)) *
      (D.switchCrossing x).upperCoeff K' (switchVisit x (D.nextVisit^[i + 1] v)) *
      (Pi.single (M := fun _ => ℤ[T;T⁻¹])
        ((D.switchCrossing x).upperStart (D.nextVisit^[i + 1] v).1) 1 :
          Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) (switchVisit x u) with ht'
    set t := fun i => T (-D.knotLevel K v (i + 1)) * D.upperCoeff K (D.nextVisit^[i + 1] v) *
      e (D.upperStart (D.nextVisit^[i + 1] v).1) with ht
    have hsum : ∑ i ∈ range N, t' i - ∑ i ∈ range N, t i =
        -(D.sign x : ℤ[T;T⁻¹]) * e p - (D.sign x : ℤ[T;T⁻¹]) * T (-k) * e (D.upperStart x) := by
      rw [← sum_sub_distrib, sum_eq_add_of_mem M m (mem_range.2 (by omega)) (mem_range.2 (by omega))
        (fun e => by subst e; omega)]
      · have hM' : D.nextVisit^[M + 1] v = (x, true) := by rw [← hM, hlast]
        have h₁ : t' M = -(D.sign x : ℤ[T;T⁻¹]) * e p := by
          have hc : (D.switchCrossing x).upperCoeff K' (switchVisit x (D.nextVisit^[M + 1] v)) =
              ((-D.sign x : ℤ) : ℤ[T;T⁻¹]) := by
            rw [hM']
            exact (congrArg _
              (show switchVisit x (x, true) = (x, false) by simp [switchVisit])).trans
              (upperCoeff_switchCrossing_lower hx hxK)
          refine (congrArg₂ (· * ·) (congrArg₂ (· * ·)
            (show T (-D.knotLevel K v (M + 1)) = (1 : ℤ[T;T⁻¹]) by
              rw [knotLevel_succ, hM', hstep, hlevM, add_zero, neg_zero, LaurentPolynomial.T_zero])
            hc) (((congrArg (fun a => Pi.single (M := fun _ => ℤ[T;T⁻¹])
              ((D.switchCrossing x).upperStart a.1) (1 : ℤ[T;T⁻¹]) (switchVisit x u)) hM').trans
              (congrArg (fun a => Pi.single (M := fun _ => ℤ[T;T⁻¹]) a (1 : ℤ[T;T⁻¹])
                (switchVisit x u)) hp.1)).trans (single_switchVisit p u))).trans ?_
          push_cast
          ring
        have h₂ : t M = 0 := by
          simp only [ht, hM']
          simp [upperCoeff]
        have h₃ : t' m = 0 := by
          have hc : (D.switchCrossing x).upperCoeff K'
              (switchVisit x (D.nextVisit^[m + 1] v)) = 0 := by
            rw [hn]
            exact (congrArg _
              (show switchVisit x (x, false) = (x, true) by simp [switchVisit])).trans rfl
          simp only [ht', hc, mul_zero, zero_mul]
        have h₄ : t m = (D.sign x : ℤ[T;T⁻¹]) * T (-k) * e (D.upperStart x) := by
          have hc : D.upperCoeff K (x, false) = (D.sign x : ℤ[T;T⁻¹]) := by
            rw [upperCoeff_lower, knotDegree_crossing hx hxK]
            cases hpos : D.isPositive x <;> simp [sign, hpos]
          simp only [ht, ← hk, hn, hc]
          ring
        rw [h₁, h₂, h₃, h₄]
        ring
      · intro i hi hne
        have hzx : (D.nextVisit^[i + 1] v).1 ≠ x := by
          intro h
          rcases hb : (D.nextVisit^[i + 1] v).2
          · have : D.nextVisit^[i + 1] v = D.nextVisit^[m + 1] v := by
              rw [hn]; exact Prod.ext h hb
            exact hne.2 (D.injOn_iterate_nextVisit v hi
              (mem_range.2 (show m < N by omega)) this)
          · have : D.nextVisit^[i + 1] v = D.nextVisit^[M + 1] v := by
              rw [← hM, hlast]; exact Prod.ext h hb
            exact hne.1 (D.injOn_iterate_nextVisit v hi
              (mem_range.2 (show M < N by omega)) this)
        refine sub_eq_zero.2 (congrArg₂ (· * ·) (congrArg (_ * ·) ?_) ?_)
        · exact (congrArg _ (switchVisit_of_ne x hzx _)).trans (upperCoeff_switchCrossing hx hzx)
        · exact (congrArg (fun a => Pi.single (M := fun _ => ℤ[T;T⁻¹]) a (1 : ℤ[T;T⁻¹])
            (switchVisit x u)) (upperStart_switchCrossing hzx)).trans (single_switchVisit _ u)
    show _ + ∑ i ∈ range N, t' i = (_ + ∑ i ∈ range N, t i) + Δ u
    simp only [Δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    linear_combination hsum
  have hBA : B = A.updateRow v (A v + Δ) := funext fun w => by
    rcases eq_or_ne w v with rfl | h
    · rw [Matrix.updateRow_self, hrowv]
    · rw [Matrix.updateRow_ne h, hrows w h]
  have hminor : Aᵀ.cramer (Pi.single v 1) v =
      (D.surgeredMatrix K f b {K, D.componentAt v}).det := by
    rw [Matrix.cramer_transpose_apply]
    refine congrArg Matrix.det (funext fun w => ?_)
    rcases eq_or_ne w v with rfl | h
    · rw [Matrix.updateRow_self, D.surgeredMatrix_apply_of_mem K f b _ hbx (by simp)]
    · rw [Matrix.updateRow_ne h, hA]
      show D.surgeredMatrix K f b {K} w = _
      by_cases hw : b (D.componentAt w) = w
      · have hwc : D.componentAt w ≠ D.componentAt v := fun e => h (by rw [← hw, e, hbx])
        by_cases hwK : D.componentAt w = K
        · rw [D.surgeredMatrix_apply_of_mem K f b {K} hw (by simp [hwK]),
            D.surgeredMatrix_apply_of_mem K f b _ hw (by simp [hwK])]
        · rw [D.surgeredMatrix_apply_of_notMem K f b {K} hw (by simp [hwK]),
            D.surgeredMatrix_apply_of_notMem K f b _ hw (by simp [hwK, hwc])]
      · rw [D.surgeredMatrix_apply_of_ne K f b {K} hw, D.surgeredMatrix_apply_of_ne K f b _ hw]
  have hlevel : ∀ j < N, Aᵀ.cramer (Pi.single (D.nextVisit^[j] v) 1) v =
      (T (D.knotLevel K v j) : ℤ[T;T⁻¹]) * Aᵀ.cramer (Pi.single v 1) v := fun j hj =>
    cramer_single_iterate_nextVisit f b {K} hbx hvK hj
  have hpc : Aᵀ.cramer (Pi.single p 1) v = T k * Aᵀ.cramer (Pi.single v 1) v := by
    rcases hp.2 with rfl | rfl
    · rw [← hn, hlevel _ hnN, hk]
    · have : D.nextVisit.symm (x, false) = D.nextVisit^[m] v := by
        rw [Equiv.symm_apply_eq, ← hn]; exact iterate_succ_apply' _ _ _
      rw [this, hlevel m (by omega), hlevm]
  have hqc : Aᵀ.cramer (Pi.single (D.upperStart x) 1) v = Aᵀ.cramer (Pi.single v 1) v := by
    rcases upperStart_self (D := D) (x := x) with h | h <;> rw [h]
    have : D.nextVisit.symm (x, true) = D.nextVisit^[M] v := by
      rw [Equiv.symm_apply_eq]
      exact (hlast.symm.trans (congrArg (D.nextVisit^[·] v) hM)).trans (iterate_succ_apply' _ _ _)
    rw [this, hlevel M (by omega), hlevM, LaurentPolynomial.T_zero, one_mul]
  show A'.det = _
  rw [← Matrix.det_submatrix_equiv_self τ A', ← hB, hBA, Matrix.det_updateRow_add,
    Matrix.updateRow_eq_self, ← Matrix.cramer_transpose_apply]
  simp only [Δ, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpc, hqc, hminor]
  push_cast
  ring

end Canon.LinkDiagram
