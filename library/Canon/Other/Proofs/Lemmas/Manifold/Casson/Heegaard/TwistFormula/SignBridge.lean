import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change.WordAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Relator
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.GaugeSign
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.MeetingSystem

/-!
# The local sign of a gauged meeting as the sign of a square system

At a meeting with first handle in gauge the local sign is the sign of the Jacobian of the gauge
system times that of the gauge and commutator of the first handle.

## Main results

* `Canon.CassonHeegaard.det_gauge_mul_orbitMatrix_pos`
* `Canon.CassonHeegaard.det_gaugeCompletion_gaugeDifferential`
* `Canon.CassonHeegaard.differentialMatrix_gaugeSystem`
* `Canon.CassonHeegaard.HasLocalSign.eq_sign_gaugeSystem`
-/

noncomputable section

open Matrix Function
open scoped commutatorElement

namespace Canon.CassonHeegaard

open CharacterVariety (toCoords suTwo_apply)

variable {g : ℕ} {i₀ : Fin g}

/-- The differential of the gauge of the handle at `i₀`. -/
def gaugeDifferential (i₀ : Fin g) (x : SUTwoTuple (Fin g × Fin 2)) :
    Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
  Matrix.of fun l c =>
    differentialMatrix (fun y (_ : Unit) => gauge (y (i₀, 0)) (y (i₀, 1))) x ((), l) c

theorem isSmoothFamily_handleGauge :
    IsSmoothFamily fun _ (y : SUTwoTuple (Fin g × Fin 2)) (_ : Unit) =>
      gauge (y (i₀, 0)) (y (i₀, 1)) := fun _ =>
  (isSmoothValue_apply (i₀, (0 : Fin 2))).gauge (isSmoothValue_apply (i₀, (1 : Fin 2)))

/-- The velocity of the gauge along a curve. -/
theorem gaugeDifferential_mulVec {c : ℝ → SUTwoTuple (Fin g × Fin 2)} (hc : HasTangents c)
    (l : Fin 3) :
    (gaugeDifferential i₀ (c 0) *ᵥ velocity c) l =
      velocity (fun t (_ : Unit) => gauge (c t (i₀, 0)) (c t (i₀, 1))) ((), l) :=
  (congrFun ((isSmoothFamily_handleGauge (i₀ := i₀)).velocity_comp 0 rfl hc) ((), l)).symm

/-- At a pair in gauge the orbit is positive in the gauge. -/
theorem det_gauge_mul_orbitMatrix_pos {x : SUTwoTuple (Fin g × Fin 2)}
    (hx : InGauge (x (i₀, 0)) (x (i₀, 1))) :
    0 < (gaugeDifferential i₀ x * orbitMatrix x).det := by
  set α := (firstRow (x (i₀, 0))).1 with hα
  set β := (firstRow (x (i₀, 1))).1
  set B := (firstRow (x (i₀, 1))).2.re
  have hxa : (x (i₀, 0) : Matrix (Fin 2) (Fin 2) ℂ) = !![α, 0; 0, star α] := by
    obtain ⟨h11, h10⟩ := suTwo_apply (x (i₀, 0))
    obtain ⟨h01, -⟩ := firstRow_of_gauge hx.1
    simp only [firstRow] at h01
    ext r c
    fin_cases r <;> fin_cases c <;> simp [α, firstRow, h11, h10, h01]
  have hxb : (x (i₀, 1) : Matrix (Fin 2) (Fin 2) ℂ) = !![β, (B : ℂ); -(B : ℂ), star β] := by
    obtain ⟨h11, h10⟩ := suTwo_apply (x (i₀, 1))
    obtain ⟨-, h01⟩ := firstRow_of_gauge hx.1
    have h01' : (x (i₀, 1) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (B : ℂ) := h01
    have h00 : (x (i₀, 1) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = β := rfl
    ext r c
    fin_cases r <;> fin_cases c <;> simp [h00, h01', h11, h10]
  have hone : ∀ (l : Fin 3) (j : Fin g × Fin 2),
      HasTangent (fun t => conjugate (oneParameter l t) x j)
        (suTwoUnit l * x j + x j * star (suTwoUnit l)) := fun l j => by
    simpa [conjugate, oneParameter_zero] using
      ((hasTangent_oneParameter l).mul (hasTangent_const (x j))).mul
        (hasTangent_oneParameter l).inv
  have e : ∀ k l, (gaugeDifferential i₀ x * orbitMatrix x) k l =
      ![((suTwoUnit l * x (i₀, 0) + x (i₀, 0) * star (suTwoUnit l) :
          Matrix (Fin 2) (Fin 2) ℂ) 0 1).re,
        ((suTwoUnit l * x (i₀, 0) + x (i₀, 0) * star (suTwoUnit l) :
          Matrix (Fin 2) (Fin 2) ℂ) 0 1).im,
        ((suTwoUnit l * x (i₀, 1) + x (i₀, 1) * star (suTwoUnit l) :
          Matrix (Fin 2) (Fin 2) ℂ) 0 1).im] k := fun k l => by
    have h0 : conjugate (oneParameter l 0) x = x := by
      funext j; simp [conjugate, oneParameter_zero]
    have h := gaugeDifferential_mulVec (i₀ := i₀) (hasTangents_orbit x l) k
    rw [h0] at h
    refine h.trans ?_
    obtain ⟨F, hF, hFc⟩ := hasTangent_gauge (hone l (i₀, 0)) (hone l (i₀, 1))
      (by simpa [h0] using hx.1)
    rw [velocity_eq (c := fun t (_ : Unit) => gauge (conjugate (oneParameter l t) x (i₀, 0))
      (conjugate (oneParameter l t) x (i₀, 1))) (fun _ => hF) () k]
    simp only [h0, hx.1, OneMemClass.coe_one, star_one, one_mul, hFc]
  have hU : ∀ l, star (suTwoUnit l) = -suTwoUnit l := fun l => by
    ext r c
    fin_cases l <;> fin_cases r <;> fin_cases c <;> simp [suTwoUnit]
  rw [Matrix.det_fin_three]
  simp only [e, hxa, hxb, hU]
  simp [suTwoUnit]
  have hA : 0 < α.im := hx.2.1
  have hB : 0 < B := hx.2.2
  nlinarith [mul_pos (mul_pos hA hA) hB]

/-- The members, with that at `(i₀, 1)` followed by the commutators of the later handles. -/
def restoreRelator (i₀ : Fin g) (y : SUTwoTuple (Fin g × Fin 2)) (j : Fin g × Fin 2) :
    SUTwoGroup :=
  if j = (i₀, 1) then y j * relatorValue (fun k => if (k.1 : ℕ) = 0 then 1 else y k) else y j

/-- The relator begins with the commutator of the first handle. -/
theorem relatorValue_eq_commutator_mul (hi₀ : (i₀ : ℕ) = 0) (x : SUTwoTuple (Fin g × Fin 2)) :
    relatorValue x = ⁅x (i₀, 0), x (i₀, 1)⁆ *
      relatorValue (fun k => if (k.1 : ℕ) = 0 then 1 else x k) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by have := i₀.isLt; omega⟩
  obtain rfl : i₀ = 0 := Fin.ext hi₀
  simp [relatorValue, SurfaceWord.orientableWord, map_list_prod, Function.comp_def,
    map_commutatorElement, List.ofFn_succ]

theorem isSmoothFamily_restoreRelator :
    IsSmoothFamily fun _ => restoreRelator i₀ := fun j => by
  have h := fun k => isSmoothValue_apply (κ := Fin g × Fin 2) k
  by_cases hj : j = (i₀, 1)
  · have h2 : IsSmoothFamily fun _ (y : SUTwoTuple (Fin g × Fin 2)) k =>
        if (k.1 : ℕ) = 0 then (1 : SUTwoGroup) else y k := fun k => by
      by_cases hk : (k.1 : ℕ) = 0
      · simpa [hk] using isSmoothValue_const (κ := Fin g × Fin 2) 1
      · simpa [hk] using h k
    simpa [restoreRelator, hj, relatorValue] using (h (i₀, 1)).mul
      ((isSmoothValue_lift (SurfaceWord.orientableWord g)).comp h2)
  · simpa [restoreRelator, hj] using h j

theorem restoreRelator_handleMap (hi₀ : (i₀ : ℕ) = 0) (x : SUTwoTuple (Fin g × Fin 2))
    (j : Fin g × Fin 2) :
    restoreRelator i₀ (handleMap x) j =
      if j = (i₀, 0) then gauge (x (i₀, 0)) (x (i₀, 1))
      else if j = (i₀, 1) then relatorValue x else x j := by
  have e : (fun k : Fin g × Fin 2 => if (k.1 : ℕ) = 0 then (1 : SUTwoGroup) else handleMap x k) =
      fun k => if (k.1 : ℕ) = 0 then 1 else x k := funext fun k => by
    by_cases hk : (k.1 : ℕ) = 0 <;> simp [handleMap, hk]
  unfold restoreRelator
  rw [e, relatorValue_eq_commutator_mul hi₀ x]
  obtain ⟨i, b⟩ := j
  by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = i₀ := Fin.ext (hi.trans hi₀.symm)
    fin_cases b <;> simp [handleMap, hi]
  · have : i ≠ i₀ := fun h => hi (h ▸ hi₀)
    simp [handleMap, hi, this]

/-- Following by the later commutators keeps the orientation. -/
theorem det_differentialMatrix_restoreRelator_pos (hi₀ : (i₀ : ℕ) = 0)
    (y : SUTwoTuple (Fin g × Fin 2)) : 0 < (differentialMatrix (restoreRelator i₀) y).det := by
  set r := relatorValue fun k : Fin g × Fin 2 => if (k.1 : ℕ) = 0 then 1 else y k
  have hrow : ∀ i c, i.1 ≠ (i₀, 1) → differentialMatrix (restoreRelator i₀) y i c =
      (1 : Matrix _ _ ℝ) i c := fun i c hi => by
    rw [differentialMatrix, Matrix.of_apply]
    have := velocity_eq_of_forall_apply_eq
      (c := fun t => restoreRelator i₀ (update y c.1 (y c.1 * oneParameter c.2 t))) (i := i.1)
      (d := fun t => update y c.1 (y c.1 * oneParameter c.2 t)) (j := i.1)
      (fun t => by simp [restoreRelator, hi]) i.2
    rw [this, velocity_update, Matrix.one_apply, Pi.single_apply]
  rw [Matrix.twoBlockTriangular_det _ fun i => i.1 = (i₀, 1)]
  · have e0 : (differentialMatrix (restoreRelator i₀) y).toSquareBlockProp
        (fun i => i.1 = (i₀, 1)) = (adMatrix r⁻¹).submatrix (fun i => i.1.2) fun i => i.1.2 := by
      ext ⟨⟨i, k⟩, hi⟩ ⟨⟨j, l⟩, hj⟩
      obtain rfl : i = (i₀, 1) := id hi
      obtain rfl : j = (i₀, 1) := id hj
      have hc : HasVelocity (fun t => update y (i₀, 1) (y (i₀, 1) * oneParameter l t) (i₀, 1) *
          r) (adCoords r⁻¹ (Pi.single l 1) + 0) := by
        simpa using (hasVelocity_mul_oneParameter (y (i₀, 1)) l).mul (hasVelocity_const r)
      simp only [toSquareBlockProp_def, differentialMatrix, Matrix.of_apply, submatrix_apply]
      rw [HasVelocity.velocity_single
        (c := fun t => restoreRelator i₀ (update y (i₀, 1) (y (i₀, 1) * oneParameter l t)))
        (i := (i₀, 1)) (a := adCoords r⁻¹ (Pi.single l 1) + 0) ?_ k]
      · simp [adMatrix, LinearMap.toMatrix'_apply]
      · refine (congrArg (fun F => HasVelocity F _) (funext fun t => ?_)).mpr hc
        simp only [restoreRelator, if_pos, r]
        congr 2
        funext k
        by_cases hk : (k.1 : ℕ) = 0
        · simp [hk]
        · rw [if_neg hk, if_neg hk, update_of_ne fun h => hk (by rw [h]; exact hi₀)]
    have e1 : (differentialMatrix (restoreRelator i₀) y).toSquareBlockProp
        (fun i => ¬ i.1 = (i₀, 1)) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [toSquareBlockProp_def, hrow i j hi, Matrix.one_apply]
    rw [e0, e1, det_one, mul_one]
    let e : {i : (Fin g × Fin 2) × Fin 3 // i.1 = (i₀, 1)} ≃ Fin 3 :=
      { toFun := fun i => i.1.2
        invFun := fun l => ⟨((i₀, 1), l), rfl⟩
        left_inv := fun i => Subtype.ext (Prod.ext i.2.symm rfl)
        right_inv := fun l => rfl }
    exact (det_submatrix_equiv_self e (adMatrix r⁻¹)).symm ▸ det_adMatrix_pos r⁻¹
  · intro i hi j hj
    rw [hrow i j hi, Matrix.one_apply_ne]
    exact fun h => hi (h ▸ hj)

/-- The gauge completed by the relation has the sign of the gauge and commutator. -/
theorem det_gaugeCompletion_gaugeDifferential (hi₀ : (i₀ : ℕ) = 0)
    (x : SUTwoTuple (Fin g × Fin 2)) :
    SignType.sign (gaugeCompletion (gaugeDifferential i₀ x) (relatorDifferential x)).det =
      SignType.sign (differentialMatrix handleMap x).det := by
  have e : gaugeCompletion (gaugeDifferential i₀ x) (relatorDifferential x) =
      differentialMatrix (fun z => restoreRelator i₀ (handleMap z)) x := by
    ext ⟨⟨i, b⟩, k⟩ c
    have hp : position ((i, b), k) = 2 * (i : ℕ) + b := rfl
    have hd : ∀ {f : SUTwoTuple (Fin g × Fin 2) → SUTwoGroup}
        (_ : ∀ z, restoreRelator i₀ (handleMap z) (i, b) = f z),
        differentialMatrix (fun z => restoreRelator i₀ (handleMap z)) x ((i, b), k) c =
          differentialMatrix (fun z (_ : Unit) => f z) x ((), k) c := fun {f} h => by
      simp only [differentialMatrix, Matrix.of_apply]
      exact velocity_eq_of_forall_apply_eq
        (c := fun t => restoreRelator i₀ (handleMap (update x c.1 (x c.1 * oneParameter c.2 t))))
        (d := fun t (_ : Unit) => f (update x c.1 (x c.1 * oneParameter c.2 t))) (i := (i, b))
        (j := ()) (fun t => h _) k
    simp only [gaugeCompletion, Matrix.of_apply, hp]
    split_ifs with h0 h1
    · have hb : b = 0 := Fin.ext (by omega)
      obtain rfl : i = i₀ := Fin.ext (by omega)
      subst hb
      rw [hd (f := fun z => gauge (z (i, 0)) (z (i, 1))) fun z => by
        rw [restoreRelator_handleMap hi₀, if_pos rfl]]
      rfl
    · have hb : b = 1 := Fin.ext (by omega)
      obtain rfl : i = i₀ := Fin.ext (by omega)
      subst hb
      rw [hd (f := relatorValue) fun z => by
        rw [restoreRelator_handleMap hi₀, if_neg (by simp), if_pos rfl]]
      rfl
    · have hne : ∀ s : Fin 2, ((i, b) : Fin g × Fin 2) ≠ (i₀, s) := fun s h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        fin_cases b <;> simp_all
      rw [hd (f := fun z => z (i, b)) fun z => by
          rw [restoreRelator_handleMap hi₀, if_neg (hne 0), if_neg (hne 1)],
        differentialMatrix, Matrix.of_apply,
        velocity_eq_of_forall_apply_eq (i := ())
          (c := fun t (_ : Unit) => update x c.1 (x c.1 * oneParameter c.2 t) (i, b))
          (d := fun t => update x c.1 (x c.1 * oneParameter c.2 t)) (j := (i, b)) (fun t => rfl) k,
        velocity_update, Matrix.one_apply, Pi.single_apply]
  rw [e, (isSmoothFamily_restoreRelator (i₀ := i₀)).differentialMatrix_comp
    isSmoothFamily_handleMap 0 0 x, Matrix.det_mul, sign_mul,
    sign_pos (det_differentialMatrix_restoreRelator_pos hi₀ _), one_mul]

theorem leftTuple_update (z : SUTwoTuple (Fin g × Fin 2)) (c : (Fin g × Fin 2) × Fin 3)
    (v : SUTwoGroup) :
    leftTuple (update z c.1 v) =
      if h : position c < g then update (leftTuple z) ⟨position c, h⟩ v else leftTuple z := by
  have key : ∀ i : Fin g, slot (g := g) (i : ℕ) (by omega) = c.1 ↔ (i : ℕ) = position c := fun i =>
    ⟨fun h => by rw [← position_slot (g := g) (i : ℕ) (by omega) c.2, h],
      fun h => congrArg Prod.fst (eq_of_position (c := (slot (i : ℕ) (by omega), c.2)) (c' := c)
        (by rw [position_slot]; exact h) rfl)⟩
  funext i
  by_cases hi : (i : ℕ) = position c
  · have hc : position c < g := hi ▸ i.isLt
    obtain rfl : i = ⟨position c, hc⟩ := Fin.ext hi
    simp [leftTuple, dif_pos hc, (key ⟨position c, hc⟩).2 rfl]
  · simp only [leftTuple, update_of_ne (fun h => hi ((key i).1 h))]
    split_ifs with hc
    · rw [update_of_ne fun h => hi (congrArg Fin.val h)]
      rfl
    · rfl

theorem rightTuple_update (z : SUTwoTuple (Fin g × Fin 2)) (c : (Fin g × Fin 2) × Fin 3)
    (v : SUTwoGroup) :
    rightTuple (update z c.1 v) = if h : position c < g then rightTuple z else
      update (rightTuple z) ⟨position c - g, by have := position_lt c; omega⟩ v := by
  have key : ∀ i : Fin g, slot (g + i : ℕ) (by omega) = c.1 ↔ g + (i : ℕ) = position c := fun i =>
    ⟨fun h => by rw [← position_slot (g := g) (g + i : ℕ) (by omega) c.2, h],
      fun h => congrArg Prod.fst (eq_of_position (c := (slot (g + i : ℕ) (by omega), c.2))
        (c' := c) (by rw [position_slot]; exact h) rfl)⟩
  funext i
  by_cases hi : g + (i : ℕ) = position c
  · have he : i = (⟨position c - g, by omega⟩ : Fin g) := Fin.ext (by simp only; omega)
    simp [rightTuple, show ¬ position c < g by omega, (key _).2 hi, ← he]
  · simp only [rightTuple, update_of_ne (fun h => hi ((key i).1 h))]
    split_ifs with hc
    · rfl
    · rw [update_of_ne fun h => hi (by rw [h]; simp only; omega)]
      rfl

/-- The Jacobian of the gauge system of two maps at a meeting. -/
theorem differentialMatrix_gaugeSystem {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    (hf : IsSmoothFamily fun _ => f) (hh : IsSmoothFamily fun _ => h) (hi₀ : (i₀ : ℕ) = 0)
    {u v : SUTwoTuple (Fin g)} (e : f u = h v) :
    differentialMatrix (gaugeSystem (fun z => f (leftTuple z)) fun z => h (rightTuple z))
        (pairTuple u v) =
      meetingMatrix (gaugeDifferential i₀ (h v)) (differentialMatrix f u)
        (differentialMatrix h v) := by
  ext ⟨⟨i, b⟩, k⟩ c
  set z := pairTuple u v
  set w : ℝ → SUTwoTuple (Fin g × Fin 2) := fun t => update z c.1 (z c.1 * oneParameter c.2 t)
  have hl : ∀ t, leftTuple (w t) = if hc : position c < g then
      update u ⟨position c, hc⟩ (u ⟨position c, hc⟩ * oneParameter c.2 t) else u := fun t => by
    rw [leftTuple_update, leftTuple_pairTuple]
    split_ifs with hc
    · congr 2
      have hs : c.1 = slot (position c) (position_lt c) :=
        congrArg Prod.fst (eq_of_position (c := c) (c' := (slot (position c) (position_lt c), c.2))
          (by rw [position_slot]) rfl)
      rw [hs]
      exact congrFun (leftTuple_pairTuple u v) ⟨position c, hc⟩
    · rfl
  have hr : ∀ t, rightTuple (w t) = if hc : position c < g then v else
      update v ⟨position c - g, by have := position_lt c; omega⟩
        (v ⟨position c - g, by have := position_lt c; omega⟩ * oneParameter c.2 t) := fun t => by
    rw [rightTuple_update, rightTuple_pairTuple]
    split_ifs with hc
    · rfl
    · congr 2
      have hs : c.1 = slot (g + (position c - g)) (by have := position_lt c; omega) :=
        congrArg Prod.fst (eq_of_position (c := c)
          (c' := (slot (g + (position c - g)) (by have := position_lt c; omega), c.2))
          (by rw [position_slot]; omega) rfl)
      rw [hs]
      exact congrFun (rightTuple_pairTuple u v) ⟨position c - g, _⟩
  have hp : position ((i, b), k) = 2 * (i : ℕ) + b := rfl
  have hvel : ∀ {p : ℝ → SUTwoGroup} {a : Fin 3 → ℝ}, HasVelocity p a →
      (∀ t, gaugeSystem (fun z => f (leftTuple z)) (fun z => h (rightTuple z)) (w t) (i, b) =
        p t) →
      differentialMatrix (gaugeSystem (fun z => f (leftTuple z)) fun z => h (rightTuple z)) z
        ((i, b), k) c = a k := fun {p a} hp' hpt => by
    refine HasVelocity.velocity_single (c := fun t =>
      gaugeSystem (fun z => f (leftTuple z)) (fun z => h (rightTuple z)) (w t)) (i := (i, b)) ?_ k
    simpa only [hpt] using hp'
  have hgv : ∀ (q : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)),
      IsSmoothFamily (fun _ => q) → ∀ (n : SUTwoTuple (Fin g)), q n = h v → ∀ m : Fin g,
      HasVelocity (fun t => gauge (q (update n m (n m * oneParameter c.2 t)) (i₀, 0))
          (q (update n m (n m * oneParameter c.2 t)) (i₀, 1)))
        fun l => (gaugeDifferential i₀ (h v) * differentialMatrix q n) l (m, c.2) := by
    intro q hq n hn m
    have hT := hq.hasTangents_comp 0 (hasTangents_update n m c.2)
    have hv := ((isSmoothFamily_handleGauge (i₀ := i₀)).hasTangents_comp 0 hT).hasVelocity ()
    convert hv using 1
    funext l
    have h0 : q (update n m (n m * oneParameter c.2 0)) = h v := by simp [oneParameter_zero, hn]
    have := gaugeDifferential_mulVec (i₀ := i₀) hT l
    rw [hq.velocity_comp 0 (u := n) (by simp [oneParameter_zero]) (hasTangents_update n m c.2),
      velocity_update, mulVec_mulVec, Matrix.mulVec_single_one] at this
    rw [h0] at this
    exact this
  simp only [meetingMatrix, Matrix.of_apply, hp]
  by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = i₀ := Fin.ext (hi.trans hi₀.symm)
    fin_cases b
    · by_cases hc : position c < g
      · rw [hvel (hgv f hf u e ⟨position c, hc⟩) fun t => by
          simp [gaugeSystem, hi, hl, dif_pos hc]]
        simp [hc, hi]
      · rw [hvel (hasVelocity_const (gauge (f u (i, 0)) (f u (i, 1)))) fun t => by
          simp [gaugeSystem, hi, hl, dif_neg hc]]
        simp [hc, hi]
    · by_cases hc : position c < g
      · rw [hvel (hasVelocity_const (gauge (h v (i, 0)) (h v (i, 1)))) fun t => by
          simp [gaugeSystem, hi, hr, dif_pos hc]]
        simp [hc, hi]
      · rw [hvel (hgv h hh v rfl ⟨position c - g, by have := position_lt c; omega⟩) fun t => by
          simp [gaugeSystem, hi, hr, dif_neg hc]]
        simp [hc, hi]
  · have n0 : ¬ 2 * (i : ℕ) + b = 0 := by omega
    have n1 : ¬ 2 * (i : ℕ) + b = 1 := by omega
    by_cases hc : position c < g
    · have hF := (hf.hasTangents_comp 0
        (hasTangents_update u ⟨position c, hc⟩ c.2)).hasVelocity (i, b)
      have hY := (hasVelocity_const ((h v (i, b))⁻¹)).mul hF
      rw [hvel hY fun t => by simp [gaugeSystem, hi, hl, hr, dif_pos hc]]
      simp [hc, hi, n1, hf.velocity_comp 0 (u := u)
        (c := fun t => update u ⟨position c, hc⟩ (u ⟨position c, hc⟩ * oneParameter c.2 t))
        (by simp [oneParameter_zero]) (hasTangents_update _ _ _), velocity_update]
    · set m : Fin g := ⟨position c - g, by have := position_lt c; omega⟩
      have hH := (hh.hasTangents_comp 0 (hasTangents_update v m c.2)).hasVelocity (i, b)
      have hY := hH.inv.mul (hasVelocity_const (f u (i, b)))
      rw [hvel hY fun t => by simp [gaugeSystem, hi, hl, hr, dif_neg hc, m]]
      simp [hc, hi, n1, hh.velocity_comp 0 (u := v)
        (c := fun t => update v m (v m * oneParameter c.2 t)) (by simp [oneParameter_zero])
        (hasTangents_update _ _ _), velocity_update, oneParameter_zero, congrFun e, m,
        ← LinearMap.comp_apply, ← adCoords_mul, adCoords_one]

/-- The local sign at a meeting in gauge. -/
theorem HasLocalSign.eq_sign_gaugeSystem
    {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    (hf : IsSmoothFamily fun _ => f) (hh : IsSmoothFamily fun _ => h) (hi₀ : (i₀ : ℕ) = 0)
    {u v : SUTwoTuple (Fin g)} {s : ℤ} (H : HasLocalSign f h u v s)
    (hg : InGauge (h v (i₀, 0)) (h v (i₀, 1)))
    (hσ : (differentialMatrix handleMap (h v)).det ≠ 0) :
    (differentialMatrix (gaugeSystem (fun z => f (leftTuple z)) fun z => h (rightTuple z))
        (pairTuple u v)).det ≠ 0 ∧
      s = (SignType.sign (differentialMatrix handleMap (h v)).det : ℤ) *
        SignType.sign (differentialMatrix
          (gaugeSystem (fun z => f (leftTuple z)) fun z => h (rightTuple z))
          (pairTuple u v)).det := by
  obtain ⟨e, ⟨⟨-, -, hRD, hDJ⟩, -, -, hRE, hEJ⟩, hs⟩ := H
  rw [e] at hRD hDJ
  have hsign := det_gaugeCompletion_gaugeDifferential hi₀ (h v)
  have hΘ : (gaugeCompletion (gaugeDifferential i₀ (h v)) (relatorDifferential (h v))).det ≠ 0 :=
    fun h0 => hσ (sign_eq_zero_iff.1 (by rw [← hsign, h0, sign_zero]))
  rw [differentialMatrix_gaugeSystem hf hh hi₀ e, ← hsign]
  exact hs.eq_sign_gauge (by have := i₀.isLt; omega) hDJ hEJ hRD hRE
    (by rw [← hEJ, ← Matrix.mul_assoc, hRE, Matrix.zero_mul])
    (det_gauge_mul_orbitMatrix_pos hg) hΘ

end Canon.CassonHeegaard

end
