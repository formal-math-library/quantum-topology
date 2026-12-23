/-
Periodic solutions of the recursion of the T-Cartan matrix.
-/
import Canon.Lemmas.QuantumGroup.TCartanInverse.Graph

/-!
# Periodic solutions of the recursion of the `T`-Cartan matrix

At the time `t` the residue of `t + dᵢ` over each node `i` is reflected in an affine form whose
quadratic part is coercive on the covering graph.  These residues are pairwise not joined, so a
step is an involution that keeps the form, and the orbit of `0` stays in a finite set: it is
periodic.  The reflected values, read along time, solve the recursion of the `T`-Cartan matrix
with one unit source.

## Main result

* `QuantumGroup.CartanDatum.IsFiniteType.exists_periodic_solution`
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The residue of an integer over a node. -/
def tResidue (C : CartanDatum I) (i : I) (s : ℤ) : Fin (2 * C.d i) :=
  ⟨(s % ((2 * C.d i : ℕ) : ℤ)).toNat, by
    have h : 0 < ((2 * C.d i : ℕ) : ℤ) := by
      have := C.d_pos i
      omega
    have := Int.emod_lt_of_pos s h
    have := Int.emod_nonneg s h.ne'
    omega⟩

omit [Fintype I] [DecidableEq I] in
theorem dvd_sub_tResidue (i : I) (s : ℤ) :
    ((2 * C.d i : ℕ) : ℤ) ∣ s - ((C.tResidue i s : ℕ) : ℤ) := by
  have h : 0 ≤ s % ((2 * C.d i : ℕ) : ℤ) := Int.emod_nonneg s (by have := C.d_pos i; omega)
  rw [tResidue, Int.toNat_of_nonneg h]
  exact Int.dvd_self_sub_emod

omit [Fintype I] [DecidableEq I] in
theorem tResidue_eq_iff (i : I) (s : ℤ) (n : Fin (2 * C.d i)) :
    C.tResidue i s = n ↔ ((2 * C.d i : ℕ) : ℤ) ∣ s - ((n : ℕ) : ℤ) := by
  refine ⟨fun h => h ▸ dvd_sub_tResidue i s, fun h => Fin.ext ?_⟩
  have h' := dvd_sub h (dvd_sub_tResidue i s)
  rw [sub_sub_sub_cancel_left] at h'
  have : ((C.tResidue i s : ℕ) : ℤ) - (n : ℕ) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h' ?_
    have := (C.tResidue i s).2
    have := n.2
    rw [abs_lt]; omega
  omega

omit [Fintype I] [DecidableEq I] in
theorem tResidue_eq_tResidue_iff (i : I) (s s' : ℤ) :
    C.tResidue i s = C.tResidue i s' ↔ ((2 * C.d i : ℕ) : ℤ) ∣ s - s' := by
  have h' := dvd_sub_tResidue (C := C) i s'
  refine (tResidue_eq_iff i s _).trans ⟨fun h => ?_, fun h => ?_⟩
  · have := dvd_sub h h'
    rwa [sub_sub_sub_cancel_right] at this
  · have := dvd_add h h'
    rwa [sub_add_sub_cancel] at this

omit [Fintype I] [DecidableEq I] in
/-- A sum over a period of a function seen at one residue. -/
theorem sum_Ico_ite_dvd {g a c : ℤ} (G : ℤ → ℤ) (h₁ : a ≤ c) (h₂ : c < a + g) :
    ∑ s ∈ Finset.Ico a (a + g), (if g ∣ s - c then G s else 0) = G c := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro s hs hne
    refine if_neg fun hdvd => hne ?_
    have hs := Finset.mem_Ico.1 hs
    have : s - c = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
    omega
  · intro h
    exact absurd (Finset.mem_Ico.2 ⟨h₁, h₂⟩) h

/-- One step: the residues of `t + dᵢ` are reflected. -/
noncomputable def tStep (C : CartanDatum I) (f : C.TVertex → ℤ) (t : ℕ) (X : C.TVertex → ℤ)
    (u : C.TVertex) : ℤ :=
  if u.2 = C.tResidue u.1 ((t : ℤ) + C.d u.1) then X u - C.tAction X u + f u else X u

/-- The orbit of `0`. -/
noncomputable def tOrbit (C : CartanDatum I) (f : C.TVertex → ℤ) : ℕ → C.TVertex → ℤ
  | 0 => 0
  | t + 1 => C.tStep f t (C.tOrbit f t)

omit [DecidableEq I] in
/-- The residues reflected at one time are not joined. -/
theorem IsFiniteType.not_tAdjacent_tResidue (hC : C.IsFiniteType) {u w : C.TVertex} (t : ℤ)
    (hu : u.2 = C.tResidue u.1 (t + C.d u.1)) (hw : w.2 = C.tResidue w.1 (t + C.d w.1)) :
    ¬ C.tAdjacent u w := by
  rintro ⟨hne, ha, hdvd⟩
  have hmm := hC.min_dvd_max hne ha
  have hi := C.d_pos u.1
  have hk := C.d_pos w.1
  have hg : ∀ (i : I) (s : ℤ), min (C.d u.1) (C.d w.1) ∣ C.d i →
      ((2 * min (C.d u.1) (C.d w.1) : ℕ) : ℤ) ∣ s - ((C.tResidue i s : ℕ) : ℤ) := fun i s h =>
    dvd_trans (Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 h)) (dvd_sub_tResidue i s)
  rcases le_total (C.d u.1) (C.d w.1) with h | h
  · rw [min_eq_left h, max_eq_right h] at hdvd hmm
    rw [min_eq_left h] at hg
    have e := dvd_sub (dvd_add hdvd (hg w.1 (t + C.d w.1) hmm)) (hg u.1 (t + C.d u.1) dvd_rfl)
    rw [← hu, ← hw] at e
    have : ((2 * C.d u.1 : ℕ) : ℤ) ∣ -(C.d u.1 : ℤ) := by
      refine Eq.mp (congrArg (_ ∣ ·) ?_) e
      ring
    have := Nat.le_of_dvd hi (Int.natCast_dvd_natCast.1 (dvd_neg.1 this))
    omega
  · rw [min_eq_right h, max_eq_left h] at hdvd hmm
    rw [min_eq_right h] at hg
    have e := dvd_sub (dvd_add hdvd (hg w.1 (t + C.d w.1) dvd_rfl)) (hg u.1 (t + C.d u.1) hmm)
    rw [← hu, ← hw] at e
    have h2 : ((2 * C.d w.1 : ℕ) : ℤ) ∣ ((2 * C.d u.1 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 hmm)
    have : ((2 * C.d w.1 : ℕ) : ℤ) ∣ (C.d w.1 : ℤ) := by
      refine Eq.mp (congrArg (_ ∣ ·) ?_) (dvd_add e h2)
      push_cast
      ring
    have := Nat.le_of_dvd hk (Int.natCast_dvd_natCast.1 this)
    omega

omit [DecidableEq I] in
theorem tAction_add (X Y : C.TVertex → ℤ) (u : C.TVertex) :
    C.tAction (X + Y) u = C.tAction X u + C.tAction Y u := by
  classical
  simp only [tAction, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
  ring

omit [DecidableEq I] in
theorem IsFiniteType.sum_mul_tAction_comm (hC : C.IsFiniteType) (X Y : C.TVertex → ℤ) :
    ∑ u, X u * C.tAction Y u = ∑ u, Y u * C.tAction X u := by
  classical
  simp only [tAction, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero]
  congr 1
  · exact Finset.sum_congr rfl fun u _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases h : C.tAdjacent u w
    · rw [if_pos h, if_pos (hC.tAdjacent_symm h), mul_comm]
    · rw [if_neg h, if_neg fun h' => h (hC.tAdjacent_symm h')]

variable (f : C.TVertex → ℤ)

omit [DecidableEq I] in
/-- A step adds a vector on the reflected residues. -/
theorem IsFiniteType.exists_tStep_eq_add (hC : C.IsFiniteType) (t : ℕ) (X : C.TVertex → ℤ) :
    ∃ D : C.TVertex → ℤ, C.tStep f t X = X + D ∧
      (∀ u : C.TVertex, u.2 ≠ C.tResidue u.1 ((t : ℤ) + C.d u.1) → D u = 0) ∧
      ∀ u : C.TVertex, u.2 = C.tResidue u.1 ((t : ℤ) + C.d u.1) →
        D u = f u - C.tAction X u ∧ C.tAction D u = 2 * D u := by
  classical
  refine ⟨fun u => if u.2 = C.tResidue u.1 ((t : ℤ) + C.d u.1) then f u - C.tAction X u else 0,
    funext fun u => ?_, fun u hu => if_neg hu, fun u hu => ⟨if_pos hu, ?_⟩⟩
  · simp only [tStep, Pi.add_apply]
    split_ifs <;> ring
  · refine (congrArg (2 * _ - ·) (Finset.sum_eq_zero fun w _ => ?_)).trans (sub_zero _)
    by_cases h : C.tAdjacent u w
    · rw [if_pos h]
      exact if_neg fun h' => hC.not_tAdjacent_tResidue _ hu h' h
    · exact if_neg h

omit [DecidableEq I] in
/-- A step is an involution. -/
theorem IsFiniteType.tStep_tStep (hC : C.IsFiniteType) (t : ℕ) (X : C.TVertex → ℤ) :
    C.tStep f t (C.tStep f t X) = X := by
  obtain ⟨D, hD, hoff, hon⟩ := hC.exists_tStep_eq_add f t X
  rw [hD]
  funext u
  by_cases hu : u.2 = C.tResidue u.1 ((t : ℤ) + C.d u.1)
  · rw [tStep, if_pos hu, tAction_add, (hon u hu).2, Pi.add_apply]
    linarith [(hon u hu).1]
  · rw [tStep, if_neg hu, Pi.add_apply, hoff u hu, add_zero]

omit [DecidableEq I] in
/-- The orbit keeps the affine form. -/
theorem IsFiniteType.tForm_tOrbit (hC : C.IsFiniteType) (t : ℕ) :
    ∑ u, C.tOrbit f t u * C.tAction (C.tOrbit f t) u = 2 * ∑ u, f u * C.tOrbit f t u := by
  induction t with
  | zero => simp [tOrbit]
  | succ t ih =>
    set X := C.tOrbit f t
    obtain ⟨D, hD, hoff, hon⟩ := hC.exists_tStep_eq_add f t X
    have hkey : ∀ u, D u * C.tAction X u + D u * C.tAction X u + D u * C.tAction D u =
        2 * (f u * D u) := fun u => by
      by_cases hu : u.2 = C.tResidue u.1 ((t : ℤ) + C.d u.1)
      · rw [(hon u hu).2, (hon u hu).1]; ring
      · rw [hoff u hu]; ring
    show ∑ u, C.tStep f t X u * C.tAction (C.tStep f t X) u = 2 * ∑ u, f u * C.tStep f t X u
    rw [hD]
    simp only [Pi.add_apply, tAction_add, mul_add, add_mul, Finset.sum_add_distrib]
    rw [hC.sum_mul_tAction_comm X D]
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset C.TVertex) = _) fun u _ => hkey u
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    linarith

/-- The orbit of `0` with a unit source is periodic, the period a multiple of all `2 dᵢ`. -/
theorem IsFiniteType.exists_period (hC : C.IsFiniteType) (v : C.TVertex) :
    ∃ N : ℕ, 0 < N ∧ (∀ i, 2 * C.d i ∣ N) ∧
      ∀ t, C.tOrbit (Pi.single v 1) (t + N) = C.tOrbit (Pi.single v 1) t := by
  classical
  set f : C.TVertex → ℤ := Pi.single v 1
  set X := C.tOrbit f
  obtain ⟨S, hS⟩ := hC.exists_sum_sq_le_tForm
  have hbound : ∀ t u, X t u ∈ Finset.Icc (-(2 * S : ℤ)) (2 * S) := fun t u => by
    have h := hS (X t)
    rw [hC.tForm_tOrbit f t, Finset.sum_eq_single_of_mem (f := fun w => f w * X t w) v
      (Finset.mem_univ _) fun w _ hw => by simp [f, hw]] at h
    simp only [f, Pi.single_eq_same, one_mul] at h
    have hv : X t v ^ 2 ≤ ∑ w, X t w ^ 2 :=
      Finset.single_le_sum (fun w _ => sq_nonneg _) (Finset.mem_univ v)
    have hu : X t u ^ 2 ≤ ∑ w, X t w ^ 2 :=
      Finset.single_le_sum (fun w _ => sq_nonneg _) (Finset.mem_univ u)
    have hS0 : (0 : ℤ) ≤ S := Int.natCast_nonneg S
    have hv' : X t v ≤ 2 * S := by nlinarith
    have hu' : X t u ^ 2 ≤ (2 * S : ℤ) ^ 2 := by nlinarith
    rw [Finset.mem_Icc]
    exact abs_le.1 (abs_le_of_sq_le_sq hu' (by positivity))
  let P : ℕ := 2 * ∏ i, C.d i
  have hP : 0 < P := by
    have := Finset.prod_pos fun i (_ : i ∈ (Finset.univ : Finset I)) => C.d_pos i
    positivity
  have hPi : ∀ i, 2 * C.d i ∣ P := fun i =>
    Nat.mul_dvd_mul_left 2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hstep : ∀ a b Y, a % P = b % P → C.tStep f a Y = C.tStep f b Y := fun a b Y h => by
    funext u
    simp only [tStep]
    rw [show C.tResidue u.1 ((a : ℤ) + C.d u.1) = C.tResidue u.1 ((b : ℤ) + C.d u.1) from
      (tResidue_eq_tResidue_iff _ _ _).2 (by
        rw [add_sub_add_right_eq_sub]
        exact Nat.modEq_iff_dvd.1 ((Nat.ModEq.symm h).of_dvd (hPi u.1)))]
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun t : ℕ =>
    ((⟨t % P, Nat.mod_lt _ hP⟩ : Fin P),
      fun u => (⟨X t u, hbound t u⟩ : {z // z ∈ Finset.Icc (-(2 * S : ℤ)) (2 * S)})))
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (by omega)
  obtain ⟨hmod, hX⟩ := Prod.ext_iff.1 hab
  replace hmod : a % P = b % P := congrArg Fin.val hmod
  replace hX : X a = X b := funext fun u => congrArg Subtype.val (congrFun hX u)
  have hback : ∀ a N, a % P = (a + N) % P → X a = X (a + N) → X 0 = X N := by
    intro a
    induction a with
    | zero => intro N _ h; rwa [Nat.zero_add] at h
    | succ a ih =>
      intro N hm h
      rw [Nat.succ_add] at hm h
      have hm' : a % P = (a + N) % P := Nat.ModEq.add_right_cancel' 1 hm
      refine ih N hm' ?_
      have h' := congrArg (C.tStep f a) h
      show C.tOrbit f a = C.tOrbit f (a + N)
      rw [show X (a + 1) = C.tStep f a (X a) from rfl,
        show X ((a + N).succ) = C.tStep f (a + N) (X (a + N)) from rfl, hC.tStep_tStep] at h'
      rw [hstep a (a + N) (C.tStep f (a + N) (X (a + N))) hm', hC.tStep_tStep] at h'
      exact h'
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  have hN : P ∣ N := by
    have h := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
    rw [Nat.add_sub_cancel_left] at h
    exact Nat.dvd_of_mod_eq_zero h
  refine ⟨N, by omega, fun i => (hPi i).trans hN, fun t => ?_⟩
  induction t with
  | zero => rw [Nat.zero_add]; exact (hback a N hmod hX).symm
  | succ t ih =>
    rw [Nat.succ_add]
    show C.tStep f (t + N) (X (t + N)) = C.tStep f t (X t)
    rw [ih]
    exact hstep _ _ _ (by rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.1 hN]; simp)

/-- The sum over the neighbours over `k` of the residue of `t + dᵢ`, in terms of a function that
gives the values of the current window. -/
noncomputable def tWindowSum (C : CartanDatum I) (y : I → ℤ → ℤ) (i k : I) (t : ℤ) : ℤ :=
  if k ≠ i ∧ C.cartan i k ≠ 0 then
    ∑ s ∈ Finset.Ico (t - C.d k) (t + C.d k),
      if ((2 * min (C.d i) (C.d k) : ℕ) : ℤ) ∣ s - (t + C.d i) - (max (C.d i) (C.d k) : ℕ)
      then y k s else 0
  else 0

omit [Fintype I] in
theorem tWindowSum_self (y : I → ℤ → ℤ) (i : I) (t : ℤ) : C.tWindowSum y i i t = 0 := by
  simp [tWindowSum]

/-- Two windows at distance `2 dᵢ` differ by the two values at distance `max dᵢ dₖ`. -/
theorem IsFiniteType.tWindowSum_sub (hC : C.IsFiniteType) (y : I → ℤ → ℤ) {i k : I} (hk : k ≠ i)
    (t : ℤ) : C.tWindowSum y i k (t + C.d i) - C.tWindowSum y i k (t - C.d i) =
      y k (t - C.pairing i k) - y k (t + C.pairing i k) := by
  by_cases ha : C.cartan i k = 0
  · simp [tWindowSum, pairing, ha]
  simp only [tWindowSum, if_pos (And.intro hk ha)]
  have hi := C.d_pos i
  have hk' := C.d_pos k
  rcases hC.edge hk.symm ha with ⟨hd, hle, e⟩ | ⟨m, hm, hd, e⟩
  · rw [min_eq_right hle, max_eq_left hle, pairing, e]
    have h2 : ((2 * C.d k : ℕ) : ℤ) ∣ ((2 * C.d i : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 hd)
    have key : ∀ τ : ℤ, (∑ s ∈ Finset.Ico (τ - C.d k) (τ + C.d k),
        if ((2 * C.d k : ℕ) : ℤ) ∣ s - (τ + C.d i) - (C.d i : ℕ) then y k s else 0) = y k τ := by
      intro τ
      have hiff : ∀ s : ℤ, ((2 * C.d k : ℕ) : ℤ) ∣ s - (τ + C.d i) - (C.d i : ℕ) ↔
          ((2 * C.d k : ℕ) : ℤ) ∣ s - τ := fun s => by
        rw [show s - (τ + C.d i) - ((C.d i : ℕ) : ℤ) = (s - τ) - ((2 * C.d i : ℕ) : ℤ) by
          push_cast; ring]
        exact dvd_sub_left h2
      simp only [hiff]
      rw [show τ + (C.d k : ℤ) = τ - C.d k + ((2 * C.d k : ℕ) : ℤ) by push_cast; ring]
      exact sum_Ico_ite_dvd _ (by omega) (by push_cast; omega)
    rw [key, key]
    congr 2 <;> ring
  · have hle : C.d i ≤ C.d k := hd ▸ Nat.le_mul_of_pos_left _ (by omega)
    rw [min_eq_left hle, max_eq_right hle, pairing, e]
    have hb : (C.d i : ℤ) * -(m : ℤ) = -(C.d k : ℤ) := by rw [hd]; push_cast; ring
    rw [hb]
    set g : ℤ := ((2 * C.d i : ℕ) : ℤ) with hg
    have hgD : g ∣ 2 * (C.d k : ℤ) := ⟨m, by rw [hg, hd]; push_cast; ring⟩
    set G : ℤ → ℤ := fun s => if g ∣ s - (t + C.d k) then y k s else 0 with hG
    have hplus : ∀ s : ℤ, g ∣ s - (t + C.d i + C.d i) - (C.d k : ℕ) ↔ g ∣ s - (t + C.d k) :=
      fun s => by
        rw [show s - (t + C.d i + C.d i) - ((C.d k : ℕ) : ℤ) = (s - (t + C.d k)) - g by
          rw [hg]; push_cast; ring]
        exact dvd_sub_left dvd_rfl
    have hminus : ∀ s : ℤ, g ∣ s - (t - C.d i + C.d i) - (C.d k : ℕ) ↔ g ∣ s - (t + C.d k) :=
      fun s => by rw [sub_add_cancel, sub_sub]
    simp only [hplus, hminus]
    set a : ℤ := t - C.d i - C.d k with ha'
    set b : ℤ := t - C.d i + C.d k with hb'
    rw [show t + C.d i - (C.d k : ℤ) = a + g by rw [ha', hg]; push_cast; ring,
      show t + C.d i + (C.d k : ℤ) = b + g by rw [hb', hg]; push_cast; ring]
    have hab : a + g ≤ b := by simp only [ha', hb', hg]; push_cast; omega
    have hg0 : 0 ≤ g := Int.natCast_nonneg _
    have hsplit : (∑ s ∈ Finset.Ico a b, G s) + ∑ s ∈ Finset.Ico b (b + g), G s =
        (∑ s ∈ Finset.Ico a (a + g), G s) + ∑ s ∈ Finset.Ico (a + g) (b + g), G s := by
      rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
        ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
        Finset.Ico_union_Ico_eq_Ico (by omega) (by omega),
        Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    have htop : ∑ s ∈ Finset.Ico b (b + g), G s = y k (t + C.d k) :=
      sum_Ico_ite_dvd _ (by omega) (by simp only [hb', hg]; push_cast; omega)
    have hbot : ∑ s ∈ Finset.Ico a (a + g), G s = y k (t - C.d k) := by
      refine (Finset.sum_congr rfl fun s _ => ?_).trans
        (sum_Ico_ite_dvd (y k) (c := t - C.d k) (by omega)
          (by simp only [ha', hg]; push_cast; omega))
      refine if_congr ?_ rfl rfl
      rw [show s - (t - (C.d k : ℤ)) = s - (t + C.d k) + 2 * C.d k by ring]
      exact (dvd_add_left hgD).symm
    show ∑ s ∈ Finset.Ico (a + g) (b + g), G s - ∑ s ∈ Finset.Ico a b, G s = _
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    linarith

open scoped Classical in
/-- The neighbour sum at the reflected residue is the window sum. -/
theorem IsFiniteType.sum_tAdjacent_eq (hC : C.IsFiniteType) (y : I → ℤ → ℤ) (t : ℤ)
    (X : C.TVertex → ℤ)
    (h : ∀ k s, t - C.d k ≤ s → s < t + C.d k → X ⟨k, C.tResidue k s⟩ = y k s) (i k : I) :
    (∑ n, if C.tAdjacent ⟨i, C.tResidue i (t + C.d i)⟩ ⟨k, n⟩ then X ⟨k, n⟩ else 0) =
      C.tWindowSum y i k t := by
  by_cases hk : k ≠ i ∧ C.cartan i k ≠ 0
  swap
  · rw [tWindowSum, if_neg hk]
    exact Finset.sum_eq_zero fun n _ => if_neg fun h' => hk ⟨h'.1.symm, h'.2.1⟩
  rw [tWindowSum, if_pos hk]
  have hmm := hC.min_dvd_max hk.1.symm hk.2
  have hgi : ((2 * min (C.d i) (C.d k) : ℕ) : ℤ) ∣ ((2 * C.d i : ℕ) : ℤ) := by
    refine Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 ?_)
    rcases le_total (C.d i) (C.d k) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      rwa [min_eq_right h, max_eq_left h] at hmm
  have hgk : ((2 * min (C.d i) (C.d k) : ℕ) : ℤ) ∣ ((2 * C.d k : ℕ) : ℤ) := by
    refine Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 ?_)
    rcases le_total (C.d i) (C.d k) with h | h
    · rw [min_eq_left h]
      rwa [min_eq_left h, max_eq_right h] at hmm
    · rw [min_eq_right h]
  symm
  refine Finset.sum_bij (fun s _ => C.tResidue k s) (fun s _ => Finset.mem_univ _)
    (fun s hs s' hs' e => ?_) (fun n _ => ?_) (fun s hs => ?_)
  · have := (tResidue_eq_tResidue_iff k s s').1 e
    have hs := Finset.mem_Ico.1 hs
    have hs' := Finset.mem_Ico.1 hs'
    have : s - s' = 0 := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; push_cast; omega)
    omega
  · have hpos : (0 : ℤ) < ((2 * C.d k : ℕ) : ℤ) := by have := C.d_pos k; omega
    refine ⟨t - C.d k + (((n : ℕ) : ℤ) - (t - C.d k)) % ((2 * C.d k : ℕ) : ℤ), ?_, ?_⟩
    · have := Int.emod_lt_of_pos (((n : ℕ) : ℤ) - (t - C.d k)) hpos
      have := Int.emod_nonneg (((n : ℕ) : ℤ) - (t - C.d k)) hpos.ne'
      rw [Finset.mem_Ico]
      push_cast at *
      omega
    · refine (tResidue_eq_iff k _ n).2 ?_
      have := dvd_neg.2 (Int.dvd_self_sub_emod
        (x := ((n : ℕ) : ℤ) - (t - C.d k)) (m := ((2 * C.d k : ℕ) : ℤ)))
      refine Eq.mp (congrArg (_ ∣ ·) ?_) this
      ring
  · have hs' := Finset.mem_Ico.1 hs
    rw [h k s hs'.1 hs'.2]
    refine if_congr ?_ rfl rfl
    have e₁ := hgk.trans (dvd_sub_tResidue (C := C) k s)
    have e₂ := hgi.trans (dvd_sub_tResidue (C := C) i (t + C.d i))
    constructor
    · intro hd
      refine ⟨hk.1.symm, hk.2, ?_⟩
      refine Eq.mp (congrArg (_ ∣ ·) ?_) (dvd_add (dvd_sub hd e₁) e₂)
      ring
    · rintro ⟨-, -, hd⟩
      refine Eq.mp (congrArg (_ ∣ ·) ?_) (dvd_sub (dvd_add hd e₁) e₂)
      ring

/-- **Periodic solutions.**  For every `j` the recursion of the `T`-Cartan matrix with the source
`j` has a solution that vanishes below `dₖ` and is periodic from there on. -/
theorem IsFiniteType.exists_periodic_solution (hC : C.IsFiniteType) (j : I) :
    ∃ (N : ℕ) (y : I → ℤ → ℤ), 0 < N ∧ 2 ∣ N ∧ (∀ k (s : ℤ), s < C.d k → y k s = 0) ∧
      (∀ k (s : ℤ), (C.d k : ℤ) ≤ s → y k (s + N) = y k s) ∧
      ∀ i (t : ℤ), ∑ k, (y k (t + C.pairing i k) - y k (t - C.pairing i k)) =
        if i = j ∧ t = -(C.d j : ℤ) then 1 else 0 := by
  classical
  set v : C.TVertex := ⟨j, C.tResidue j (C.d j)⟩
  set f : C.TVertex → ℤ := Pi.single v 1
  set X := C.tOrbit f with hXdef
  obtain ⟨N, hN, hdN, hper⟩ := hC.exists_period v
  let y : I → ℤ → ℤ := fun k s =>
    if s < C.d k then 0 else X ((s - C.d k).toNat + 1) ⟨k, C.tResidue k s⟩
  have hwin : ∀ (t : ℕ) k s, (t : ℤ) - C.d k ≤ s → s < t + C.d k →
      X t ⟨k, C.tResidue k s⟩ = y k s := by
    intro t
    induction t with
    | zero =>
      intro k s _ h2
      simp only [Nat.cast_zero, zero_add] at h2
      simp [y, h2, hXdef, tOrbit]
    | succ t ih =>
      intro k s h1 h2
      push_cast at h1 h2
      rcases lt_or_ge s ((t : ℤ) + C.d k) with h | h
      · refine Eq.trans (if_neg fun e => ?_) (ih k s (by omega) h)
        have := (tResidue_eq_tResidue_iff k s _).1 e
        have : s - ((t : ℤ) + C.d k) = -((2 * C.d k : ℕ) : ℤ) ∨ s - ((t : ℤ) + C.d k) = 0 := by
          obtain ⟨q, hq⟩ := this
          have hq1 : -1 ≤ q := by
            by_contra hcon
            have : q ≤ -2 := by omega
            push_cast at hq
            nlinarith [C.d_pos k]
          have hq2 : q ≤ 0 := by
            by_contra hcon
            have : 1 ≤ q := by omega
            push_cast at hq
            nlinarith [C.d_pos k]
          rcases (show q = -1 ∨ q = 0 by omega) with rfl | rfl
          · left; rw [hq]; ring
          · right; rw [hq]; ring
        push_cast at this
        omega
      · obtain rfl : s = (t : ℤ) + C.d k := by omega
        have h0 : ¬ ((t : ℤ) + C.d k < C.d k) := by omega
        simp only [y]
        rw [if_neg h0, add_sub_cancel_right, Int.toNat_natCast]
  refine ⟨N, y, hN, (dvd_mul_right 2 _).trans (hdN j), fun k s h => if_pos h, fun k s h => ?_,
    fun i t => ?_⟩
  · simp only [y]
    rw [if_neg (by omega), if_neg (by omega)]
    have e : ((s + N - C.d k).toNat + 1 : ℕ) = (s - C.d k).toNat + 1 + N := by omega
    rw [e]
    refine (congrFun (hper _) _).trans ?_
    congr 2
    refine (tResidue_eq_tResidue_iff k _ _).2 ?_
    rw [add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.2 (hdN k)
  -- the recursion at one time
  let E : ℤ → ℤ := fun τ => y i (τ + C.d i) + y i (τ - C.d i) - ∑ k, C.tWindowSum y i k τ
  have hE : ∀ τ, E τ = if i = j ∧ 0 ≤ τ ∧ ((2 * C.d j : ℕ) : ℤ) ∣ τ then 1 else 0 := by
    intro τ
    rcases lt_or_ge τ 0 with hτ | hτ
    · have h0 : ∀ k, C.tWindowSum y i k τ = 0 := fun k => by
        simp only [tWindowSum]
        split_ifs
        · refine Finset.sum_eq_zero fun s hs => ?_
          have := Finset.mem_Ico.1 hs
          have hy : y k s = 0 := if_pos (by omega)
          simp [hy]
        · rfl
      simp only [E, h0, Finset.sum_const_zero, sub_zero]
      rw [if_neg fun h => absurd h.2.1 (not_le.2 hτ)]
      simp only [y]
      rw [if_pos (by omega), if_pos (by omega), add_zero]
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hτ
    set u : C.TVertex := ⟨i, C.tResidue i ((t : ℤ) + C.d i)⟩
    have hold : X t u = y i ((t : ℤ) - C.d i) := by
      rw [← hwin t i _ le_rfl (by have := C.d_pos i; omega)]
      refine congrArg (fun n => X t ⟨i, n⟩) ((tResidue_eq_tResidue_iff i _ _).2 ⟨1, ?_⟩)
      push_cast; ring
    have hnew : X (t + 1) u = y i ((t : ℤ) + C.d i) :=
      hwin (t + 1) i ((t : ℤ) + C.d i) (by have := C.d_pos i; push_cast; omega)
        (by push_cast; omega)
    have hsum : (∑ w, if C.tAdjacent u w then X t w else 0) =
        ∑ k, C.tWindowSum y i k t := by
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
      exact Finset.sum_congr rfl fun k _ => hC.sum_tAdjacent_eq y t (X t) (hwin t) i k
    have hstep : X (t + 1) u = X t u - C.tAction (X t) u + f u := if_pos rfl
    have hf : f u = if i = j ∧ 0 ≤ (t : ℤ) ∧ ((2 * C.d j : ℕ) : ℤ) ∣ (t : ℤ) then 1 else 0 := by
      simp only [f, Pi.single_apply]
      refine if_congr ⟨fun e => ?_, fun ⟨e, _, hd⟩ => ?_⟩ rfl rfl
      · obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 e
        refine ⟨rfl, hτ, ?_⟩
        have := (tResidue_eq_tResidue_iff i _ _).1 (eq_of_heq e')
        rwa [add_sub_cancel_right] at this
      · subst e
        refine Sigma.ext rfl (heq_of_eq ((tResidue_eq_tResidue_iff i _ _).2 ?_))
        rwa [add_sub_cancel_right]
    simp only [E]
    rw [← hnew, ← hold, hstep, hf]
    simp only [tAction, hsum]
    ring
  have hsum : ∑ k, (y k (t + C.pairing i k) - y k (t - C.pairing i k)) =
      E (t + C.d i) - E (t - C.d i) := by
    have hdiag : C.pairing i i = 2 * C.d i := by rw [pairing, C.cartan_diag]; ring
    have h : ∀ k, y k (t + C.pairing i k) - y k (t - C.pairing i k) =
        (if k = i then y i (t + 2 * C.d i) - y i (t - 2 * C.d i) else 0) -
          (C.tWindowSum y i k (t + C.d i) - C.tWindowSum y i k (t - C.d i)) := fun k => by
      rcases eq_or_ne k i with rfl | hk
      · simp [hdiag, tWindowSum_self]
      · rw [if_neg hk, hC.tWindowSum_sub y hk]; ring
    rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    simp only [E]
    ring_nf
  rw [hsum, hE, hE]
  rcases eq_or_ne i j with rfl | hij
  swap
  · simp [hij]
  have hd := C.d_pos i
  have hiff : ((2 * C.d i : ℕ) : ℤ) ∣ t + C.d i ↔ ((2 * C.d i : ℕ) : ℤ) ∣ t - C.d i := by
    rw [show t + (C.d i : ℤ) = t - C.d i + ((2 * C.d i : ℕ) : ℤ) by push_cast; ring]
    exact dvd_add_self_right.symm.symm
  simp only [true_and, hiff]
  by_cases hdvd : ((2 * C.d i : ℕ) : ℤ) ∣ t - C.d i
  · obtain ⟨q, hq⟩ := hdvd
    have hdvd' : ((2 * C.d i : ℕ) : ℤ) ∣ t - C.d i := ⟨q, hq⟩
    simp only [hdvd', and_true]
    push_cast at hq
    rcases lt_trichotomy q (-1) with h | rfl | h
    · rw [if_neg (by nlinarith), if_neg (by nlinarith), if_neg (by intro e; nlinarith)]; ring
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]; ring
    · rw [if_pos (by nlinarith), if_pos (by nlinarith), if_neg (by intro e; nlinarith)]; ring
  · simp only [hdvd, and_false, if_false, sub_zero]
    rw [if_neg]
    intro e
    refine hdvd ⟨-1, ?_⟩
    push_cast
    omega

end QuantumGroup.CartanDatum
