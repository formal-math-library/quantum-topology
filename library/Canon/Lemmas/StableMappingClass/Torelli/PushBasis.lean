/-
The relations between the pushes along basis classes.
-/
import Canon.Lemmas.StableMappingClass.Torelli.PushRelations

/-!
# The pushes along the basis

In the quotient of genus `m + 2` by `M` the relations of `LevelRelations`, carried round by
permutations of the handles, express the pushes along sums of basis classes through those along
the basis classes, whose commutators are powers of the twist of the moving handle.

## Main results

* `StableMappingClass.Torelli.StepData.pushVal_add`, `pushVal_sub`, `pushVal_add_sub`
* `StableMappingClass.Torelli.StepData.pushVal_commutator`, `pushVal_commute`
-/

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (wordStabilizer Homology expo)
open StableMappingClass.Handles (ext firstHandles)
open StableMappingClass.Unimodular (topA topB)

variable {g m : ℕ}

variable (g) in
/-- The class `a` of the handle `i`. -/
abbrev classA (i : ℕ) : Homology g := expo (handleA g i)

variable (g) in
/-- The class `b` of the handle `i`. -/
abbrev classB (i : ℕ) : Homology g := expo (handleB g i)

/-- If `a` has the same central commutator with `b` and with `a⁻¹ b c z`, it commutes with
`c`. -/
theorem commute_of_commutator_eq {G : Type*} [Group G] {a b c z : G}
    (h₁ : a * b * a⁻¹ * b⁻¹ * (z * z) = 1)
    (h₂ : a * (a⁻¹ * b * c * z⁻¹) * a⁻¹ * (a⁻¹ * b * c * z⁻¹)⁻¹ * (z * z) = 1)
    (ha : Commute z a) : Commute a c := by
  set φ := MulAut.conj a
  have hw : Commute (z * z)⁻¹ a⁻¹ := ((ha.mul_left ha).inv_left).inv_right
  have hb' : φ b = (z * z)⁻¹ * b := by
    rw [mul_eq_one_iff_eq_inv, mul_inv_eq_iff_eq_mul] at h₁
    exact h₁
  have hX : φ (a⁻¹ * b * c * z⁻¹) = (z * z)⁻¹ * (a⁻¹ * b * c * z⁻¹) := by
    rw [mul_eq_one_iff_eq_inv, mul_inv_eq_iff_eq_mul] at h₂
    exact h₂
  have hz' : φ z⁻¹ = z⁻¹ := by rw [MulAut.conj_apply, ← ha.inv_left.eq, mul_inv_cancel_right]
  have ha' : φ a⁻¹ = a⁻¹ := by simp [φ]
  rw [map_mul, map_mul, map_mul, ha', hb', hz', ← mul_assoc a⁻¹, ← hw.eq] at hX
  simp only [mul_assoc, mul_right_inj, mul_left_inj] at hX
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hX
  exact hX

namespace StepData

variable {M : Subgroup (wordStabilizer (m + 2))} [M.Normal] (D : StepData M)
include D

omit [M.Normal] in
/-- Some element of genus `m + 1` carries two given handles to two others. -/
theorem exists_move {i j k l : ℕ} (hi : i < m + 1) (hj : j < m + 1) (hk : k < m + 1)
    (hl : l < m + 1) (hij : i = j ↔ k = l) :
    ∃ γ : wordStabilizer (m + 1),
      wordAction (m + 1) γ (classA (m + 1) i) = classA (m + 1) k ∧
      wordAction (m + 1) γ (classB (m + 1) i) = classB (m + 1) k ∧
      wordAction (m + 1) γ (classA (m + 1) j) = classA (m + 1) l ∧
      wordAction (m + 1) γ (classB (m + 1) j) = classB (m + 1) l := by
  set s : Equiv.Perm (Fin (m + 1)) :=
    Equiv.swap (Equiv.swap (⟨i, hi⟩ : Fin (m + 1)) ⟨k, hk⟩ ⟨j, hj⟩) ⟨l, hl⟩ *
      Equiv.swap ⟨i, hi⟩ ⟨k, hk⟩
  have hsj : s ⟨j, hj⟩ = ⟨l, hl⟩ := by simp [s]
  have hsi : s ⟨i, hi⟩ = ⟨k, hk⟩ := by
    rcases eq_or_ne i j with h | h
    · subst h
      rw [hsj]
      exact Fin.ext (hij.1 rfl).symm
    · have hkl : k ≠ l := fun e => h (hij.2 e)
      simp only [s, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      refine Equiv.swap_apply_of_ne_of_ne ?_ (by simpa [Fin.ext_iff] using hkl)
      intro e
      have := congrArg (Equiv.swap (⟨i, hi⟩ : Fin (m + 1)) ⟨k, hk⟩) e
      simp [Fin.ext_iff, h] at this
  obtain ⟨C, hC, hC'⟩ := exists_isometry_perm s
  obtain ⟨γ, rfl⟩ := D.surj C hC
  refine ⟨γ, ?_⟩
  obtain ⟨e₁, e₂⟩ := hC' ⟨i, hi⟩
  obtain ⟨e₃, e₄⟩ := hC' ⟨j, hj⟩
  rw [hsi] at e₁ e₂
  rw [hsj] at e₃ e₄
  exact ⟨e₁, e₂, e₃, e₄⟩

omit D in
/-- The class `a` of the last handle. -/
theorem classA_last : classA (m + 1) m = topA m := topA_eq_expo.symm

omit D in
/-- The class `b` of the last handle. -/
theorem classB_last : classB (m + 1) m = topB m := topB_eq_expo.symm

omit D in
/-- The half turn carries the class `a` of the last handle to the class `b`. -/
theorem halfTurn_topA :
    wordAction (m + 1) (halfTurn (m + 1) m) (classA (m + 1) m) = classB (m + 1) m := by
  rw [classA_last, classB_last]
  have h := homAction_halfTurn_inv_top (n := m).2
  rw [InvMemClass.coe_inv, map_inv] at h
  exact ((LinearEquiv.symm_apply_eq _).1 h).symm

omit [M.Normal] in
/-- The basis classes lie in the orbit. -/
theorem inOrbit_basis {i : ℕ} (hi : i < m + 1) :
    InOrbit (classA (m + 1) i) ∧ InOrbit (classB (m + 1) i) := by
  have hm : m < m + 1 := Nat.lt_succ_self m
  obtain ⟨γ, hA, hB, -⟩ := D.exists_move hm hm hi hi (iff_of_true rfl rfl)
  refine ⟨⟨γ, by rw [← classA_last]; exact hA⟩, ⟨γ * halfTurn (m + 1) m, ?_⟩⟩
  rw [map_mul, LinearEquiv.mul_apply, ← classA_last, halfTurn_topA, hB]

/-- The relations at the last two handles, before transport. -/
theorem pushVal_last :
    pushVal M (classA (m + 1) m) = QuotientGroup.mk (push (m + 2) m) ∧
    pushVal M (classB (m + 1) m) = QuotientGroup.mk (pushB (m + 2) m) := by
  have ha : pushVal M (classA (m + 1) m) = QuotientGroup.mk (push (m + 2) m) := by
    simpa [classA_last] using D.pushVal_apply 1
  refine ⟨ha, ?_⟩
  rw [← halfTurn_topA,
    ← (D.conj_pushVal _ (D.inOrbit_basis (Nat.lt_succ_self m)).1).1, ha]
  have e : wordExt (m + 1) (halfTurn (m + 1) m) = halfTurn (m + 2) m := by
    obtain ⟨eA, eB, -⟩ := levelTwist_eq_wordExt (n := m + 1) (Nat.lt_succ_self m)
    simp [halfTurn, eA, eB]
  simp [lowHom, e, pushB]

/-- The push along the sum of the two classes of a handle. -/
theorem pushVal_add {i : ℕ} (hi : i < m + 1) :
    pushVal M (classA (m + 1) i + classB (m + 1) i) =
      pushVal M (classA (m + 1) i) * pushVal M (classB (m + 1) i) * twistVal M := by
  have hm : m < m + 1 := Nat.lt_succ_self m
  obtain ⟨hoa, hob⟩ := D.inOrbit_basis hm
  obtain ⟨γ, hA, hB, -⟩ := D.exists_move hm hm hi hi (iff_of_true rfl rfl)
  obtain ⟨e, ho⟩ := D.conj_pushVal (levelB (m + 1) m) hoa
  obtain ⟨hP, hQ⟩ := D.pushVal_last
  have eAB : wordAction (m + 1) (levelB (m + 1) m) (classA (m + 1) m) =
      classA (m + 1) m + classB (m + 1) m :=
    (homAction_levelB_expo hm hm).1.trans (if_pos rfl)
  rw [eAB] at e ho
  have base : pushVal M (classA (m + 1) m + classB (m + 1) m) =
      pushVal M (classA (m + 1) m) * pushVal M (classB (m + 1) m) * twistVal M := by
    rw [← e, hP, hQ, lowHom, MonoidHom.comp_apply,
      ← (levelTwist_eq_wordExt (Nat.lt_succ_self m)).2.1, QuotientGroup.mk'_apply, twistVal]
    exact congrArg QuotientGroup.mk (levelB_mul_push (show m + 1 < m + 2 by omega))
  have := congrArg (fun q => lowHom M γ * q * (lowHom M γ)⁻¹) base
  simp only [(D.conj_pushVal γ ho).1, map_add, hA, hB] at this
  rw [this, ← MulAut.conj_apply, map_mul, map_mul, MulAut.conj_apply, MulAut.conj_apply,
    MulAut.conj_apply, (D.conj_pushVal γ hoa).1, (D.conj_pushVal γ hob).1, hA, hB,
    ← (commute_twistVal_lowHom γ).eq, mul_inv_cancel_right]

/-- The push along the difference of the two classes of a handle. -/
theorem pushVal_sub {i : ℕ} (hi : i < m + 1) :
    pushVal M (classB (m + 1) i - classA (m + 1) i) =
      (pushVal M (classA (m + 1) i))⁻¹ * pushVal M (classB (m + 1) i) * (twistVal M)⁻¹ := by
  have hm : m < m + 1 := Nat.lt_succ_self m
  obtain ⟨hoa, hob⟩ := D.inOrbit_basis hm
  obtain ⟨γ, hA, hB, -⟩ := D.exists_move hm hm hi hi (iff_of_true rfl rfl)
  set α := lowHom M (levelA (m + 1) m)
  set P := pushVal M (classA (m + 1) m)
  set Q := pushVal M (classB (m + 1) m)
  set t := twistVal M
  have hαP : α * P * α⁻¹ = P := by
    rw [(D.conj_pushVal _ hoa).1]
    exact congrArg _ ((homAction_levelA_expo hm hm).1)
  have hρP : lowHom M (halfTurn (m + 1) m) * P * (lowHom M (halfTurn (m + 1) m))⁻¹ = Q := by
    rw [(D.conj_pushVal _ hoa).1, halfTurn_topA]
  obtain ⟨e, ho⟩ := D.conj_pushVal (levelA (m + 1) m) hob
  have eAB : wordAction (m + 1) (levelA (m + 1) m) (classB (m + 1) m) =
      classB (m + 1) m - classA (m + 1) m :=
    (homAction_levelA_expo hm hm).2.trans (if_pos rfl)
  rw [eAB] at e ho
  obtain ⟨e', -⟩ := D.conj_pushVal (levelB (m + 1) m) hoa
  rw [show wordAction (m + 1) (levelB (m + 1) m) (classA (m + 1) m) =
      classA (m + 1) m + classB (m + 1) m from
    (homAction_levelB_expo hm hm).1.trans (if_pos rfl), D.pushVal_add hm] at e'
  have hQ : Q = P * (α * Q * α⁻¹) * t := by
    calc Q = α * (lowHom M (levelB (m + 1) m) * P * (lowHom M (levelB (m + 1) m))⁻¹) * α⁻¹ := by
            conv_lhs => rw [← hρP]
            conv_rhs => rw [← hαP]
            simp only [halfTurn, map_mul, α, mul_inv_rev, mul_assoc]
      _ = α * P * α⁻¹ * (α * Q * α⁻¹) * (α * t * α⁻¹) := by
            rw [e']; simp [mul_assoc, P, Q, t]
      _ = P * (α * Q * α⁻¹) * t := by
            rw [hαP, ← (commute_twistVal_lowHom (levelA (m + 1) m)).eq, mul_inv_cancel_right]
  have base : pushVal M (classB (m + 1) m - classA (m + 1) m) = P⁻¹ * Q * t⁻¹ := by
    rw [← e]
    show α * Q * α⁻¹ = _
    conv_rhs => rw [hQ]
    simp [mul_assoc]
  have := congrArg (fun q => lowHom M γ * q * (lowHom M γ)⁻¹) base
  simp only [(D.conj_pushVal γ ho).1, map_sub, hA, hB] at this
  rw [this, ← MulAut.conj_apply, map_mul, map_mul, map_inv, map_inv, MulAut.conj_apply,
    MulAut.conj_apply, MulAut.conj_apply, (D.conj_pushVal γ hoa).1, (D.conj_pushVal γ hob).1,
    hA, hB, ← (commute_twistVal_lowHom γ).eq, mul_inv_cancel_right]

/-- The commutator of the pushes along the two classes of a handle. -/
theorem pushVal_commutator {i : ℕ} (hi : i < m + 1) :
    pushVal M (classA (m + 1) i) * pushVal M (classB (m + 1) i) *
        (pushVal M (classA (m + 1) i))⁻¹ * (pushVal M (classB (m + 1) i))⁻¹ *
        (twistVal M * twistVal M) = 1 := by
  have hm : m < m + 1 := Nat.lt_succ_self m
  obtain ⟨hoa, hob⟩ := D.inOrbit_basis hm
  obtain ⟨γ, hA, hB, -⟩ := D.exists_move hm hm hi hi (iff_of_true rfl rfl)
  obtain ⟨hP, hQ⟩ := D.pushVal_last
  have base : pushVal M (classA (m + 1) m) * pushVal M (classB (m + 1) m) *
      (pushVal M (classA (m + 1) m))⁻¹ * (pushVal M (classB (m + 1) m))⁻¹ *
      (twistVal M * twistVal M) = 1 := by
    rw [hP, hQ, twistVal]
    exact (QuotientGroup.eq_one_iff _).2 (pushDefect_mem D.seeds (show m + 1 < m + 2 by omega))
  have := congrArg (MulAut.conj (lowHom M γ)) base
  simp only [map_mul, map_inv, map_one, MulAut.conj_apply, (D.conj_pushVal γ hoa).1,
    (D.conj_pushVal γ hob).1, hA, hB, ← (commute_twistVal_lowHom γ).eq,
    mul_inv_cancel_right] at this
  exact this

/-- The push along the class moved by the twist between two handles. -/
theorem pushVal_add_sub {i j : ℕ} (hi : i < m + 1) (hj : j < m + 1) (hij : i ≠ j) :
    pushVal M (classB (m + 1) i + classA (m + 1) j - classA (m + 1) i) =
      (pushVal M (classA (m + 1) i))⁻¹ * pushVal M (classB (m + 1) i) *
        pushVal M (classA (m + 1) j) * (twistVal M)⁻¹ := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hm : r + 1 < r + 1 + 1 := Nat.lt_succ_self _
  have hr : r < r + 1 + 1 := by omega
  obtain ⟨hoa, hob⟩ := D.inOrbit_basis hm
  obtain ⟨hor, -⟩ := D.inOrbit_basis hr
  obtain ⟨γ, hA, hB, hAr, -⟩ := D.exists_move hm hr hi hj (by simp [hij])
  obtain ⟨e, ho⟩ := D.conj_pushVal (levelD (r + 1 + 1) r) hob
  rw [show wordAction (r + 1 + 1) (levelD (r + 1 + 1) r) (classB (r + 1 + 1) (r + 1)) =
      classB (r + 1 + 1) (r + 1) + classA (r + 1 + 1) r - classA (r + 1 + 1) (r + 1) from
    (homAction_levelD_expo hm hm).2.trans (by rw [if_neg (by omega), if_pos rfl])] at e ho
  obtain ⟨hP, hQ⟩ := D.pushVal_last
  have hswap : wordExt (r + 1 + 1) (swapHandles r (show r + 1 + 1 ≤ r + 1 + 1 from le_rfl)) =
      swapHandles r (show r + 1 + 1 ≤ r + 1 + 2 by omega) := by
    have e := ext_window_swapHandles (r := 0) (k := r + 1 + 1) (g := r + 1 + 2) (j := r)
      (by omega) le_rfl
    simp only [window_zero (Nat.le_succ (r + 1 + 1)), Nat.zero_add] at e
    exact Subtype.ext e
  have hfar : pushVal M (classA (r + 1 + 1) r) =
      QuotientGroup.mk (pushFar r (show r + 2 < r + 1 + 2 by omega)) := by
    set x : wordStabilizer (r + 1 + 1) := swapHandles r le_rfl
    have hx : wordAction (r + 1 + 1) x (classA (r + 1 + 1) (r + 1)) = classA (r + 1 + 1) r := by
      rw [wordAction_apply]
      simp only [x, swapHandles, InvMemClass.coe_inv, map_inv]
      refine (LinearEquiv.symm_apply_eq _).2 ?_
      rw [Johnson.homAction_expo, (rot_mem_fst le_rfl (Nat.lt_succ_self r)).1]
    rw [← hx, ← (D.conj_pushVal x hoa).1, hP]
    simp [lowHom, x, hswap, pushFar]
  have base : pushVal M (classB (r + 1 + 1) (r + 1) + classA (r + 1 + 1) r -
      classA (r + 1 + 1) (r + 1)) = (pushVal M (classA (r + 1 + 1) (r + 1)))⁻¹ *
        pushVal M (classB (r + 1 + 1) (r + 1)) * pushVal M (classA (r + 1 + 1) r) *
        (twistVal M)⁻¹ := by
    rw [← e, hP, hQ, hfar, twistVal]
    have hD : wordExt (r + 1 + 1) (levelD (r + 1 + 1) r) = levelD (r + 1 + 2) r := by
      obtain ⟨-, b₁, c₁⟩ := levelTwist_eq_wordExt (n := r + 1 + 1) hr
      simp [levelD, b₁, c₁ hm, (levelTwist_eq_wordExt (n := r + 1 + 1) hm).2.1]
    rw [lowHom, MonoidHom.comp_apply, hD]
    exact congrArg QuotientGroup.mk (levelD_mul_pushB (show r + 2 < r + 1 + 2 by omega))
  have := congrArg (MulAut.conj (lowHom M γ)) base
  simp only [map_mul, map_inv, MulAut.conj_apply, (D.conj_pushVal γ ho).1,
    (D.conj_pushVal γ hoa).1, (D.conj_pushVal γ hob).1, (D.conj_pushVal γ hor).1, map_add,
    map_sub, hA, hB, hAr, ← (commute_twistVal_lowHom γ).eq, mul_inv_cancel_right] at this
  exact this

/-- The pushes along classes of different handles commute. -/
theorem pushVal_commute {i j : ℕ} (hi : i < m + 1) (hj : j < m + 1) (hij : i ≠ j) :
    Commute (pushVal M (classA (m + 1) i)) (pushVal M (classA (m + 1) j)) ∧
      Commute (pushVal M (classA (m + 1) i)) (pushVal M (classB (m + 1) j)) ∧
      Commute (pushVal M (classB (m + 1) i)) (pushVal M (classB (m + 1) j)) := by
  have aa : ∀ {i j : ℕ}, i < m + 1 → j < m + 1 → i ≠ j →
      Commute (pushVal M (classA (m + 1) i)) (pushVal M (classA (m + 1) j)) := by
    intro i j hi hj hij
    obtain ⟨hoa, hob⟩ := D.inOrbit_basis hi
    obtain ⟨hr, hs, hrs⟩ : m - 1 < m + 1 ∧ m < m + 1 ∧ m - 1 + 1 = m := by omega
    obtain ⟨hma, hmb⟩ := D.inOrbit_basis hs
    set δ := levelD (m + 1) (m - 1)
    have hd : m - 1 + 1 < m + 1 := by omega
    have hDA : ∀ k, k < m + 1 →
        wordAction (m + 1) δ (classA (m + 1) k) = classA (m + 1) k := fun k hk =>
      (homAction_levelD_expo hd hk).1
    have hDB : wordAction (m + 1) δ (classB (m + 1) m) =
        classB (m + 1) m + classA (m + 1) (m - 1) - classA (m + 1) m := by
      refine (homAction_levelD_expo hd hs).2.trans ?_
      rw [if_neg (show m ≠ m - 1 by omega), if_pos hrs.symm, hrs]
    obtain ⟨γ, hA, hB, hAr, -⟩ := D.exists_move hs hr hi hj
      ⟨fun e => by omega, fun e => absurd e hij⟩
    obtain ⟨e, ho⟩ := D.conj_pushVal δ hmb
    rw [hDB] at e ho
    have he : lowHom M γ * pushVal M (classB (m + 1) m + classA (m + 1) (m - 1) -
        classA (m + 1) m) * (lowHom M γ)⁻¹ =
        pushVal M (classB (m + 1) i + classA (m + 1) j - classA (m + 1) i) := by
      rw [(D.conj_pushVal γ ho).1, map_sub, map_add, hA, hB, hAr]
    have hc := congrArg (MulAut.conj (lowHom M γ))
      (congrArg (MulAut.conj (lowHom M δ)) (D.pushVal_commutator hs))
    simp only [map_mul, map_inv, map_one, MulAut.conj_apply, (D.conj_pushVal δ hma).1, hDA m hs,
      e, he, (D.conj_pushVal γ hma).1, hA, ← (commute_twistVal_lowHom γ).eq,
      ← (commute_twistVal_lowHom δ).eq, mul_inv_cancel_right] at hc
    rw [D.pushVal_add_sub hi hj hij] at hc
    exact commute_of_commutator_eq (D.pushVal_commutator hi) hc (D.commute_twistVal_pushVal hoa)
  have ab : ∀ {i j : ℕ}, i < m + 1 → j < m + 1 → i ≠ j →
      Commute (pushVal M (classA (m + 1) i)) (pushVal M (classB (m + 1) j)) := by
    intro i j hi hj hij
    obtain ⟨hoa, -⟩ := D.inOrbit_basis hi
    obtain ⟨hoj, -⟩ := D.inOrbit_basis hj
    have hc := (aa hi hj hij).map (MulAut.conj (lowHom M (levelB (m + 1) j)))
    rw [MulAut.conj_apply, MulAut.conj_apply, (D.conj_pushVal _ hoa).1,
      (D.conj_pushVal _ hoj).1, wordAction_apply, (homAction_levelB_expo hj hi).1,
      if_neg hij, (homAction_levelB_expo hj hj).1, if_pos rfl, D.pushVal_add hj] at hc
    have := ((aa hi hj hij).inv_right.mul_right hc).mul_right
      (D.commute_twistVal_pushVal hoa).symm.inv_right
    simpa [mul_assoc] using this
  refine ⟨aa hi hj hij, ab hi hj hij, ?_⟩
  obtain ⟨hoa, -⟩ := D.inOrbit_basis hi
  obtain ⟨-, hob⟩ := D.inOrbit_basis hj
  have hc := (ab hi hj hij).map (MulAut.conj (lowHom M (levelB (m + 1) i)))
  rw [MulAut.conj_apply, MulAut.conj_apply, (D.conj_pushVal _ hoa).1,
    (D.conj_pushVal _ hob).1, wordAction_apply, (homAction_levelB_expo hi hi).1, if_pos rfl,
    (homAction_levelB_expo hi hj).2, D.pushVal_add hi] at hc
  have := ((ab hi hj hij).inv_left.mul_left hc).mul_left
    (D.commute_twistVal_pushVal hob).inv_left
  simpa [mul_assoc] using this

end StepData

end StableMappingClass.Torelli
