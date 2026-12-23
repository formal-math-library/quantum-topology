/-
The null homotopy of the slope of a block on every edge of the resolution of a family.
-/
import Canon.Lemmas.Dowlin.Family.EdgeHomotopy
import Mathlib.Algebra.DualNumber

/-!
# Null homotopies on all edges

The derivative in the variable of a block `j` gives a null homotopy of the slope of the crossing
at `j` in the family resolved at `j`, and it commutes with the intertwiners of the other blocks.
So it makes this family one over dual numbers, and resolving the other blocks in the dual numbers
carries it to the slots over both ends of every edge at `j`, whatever the bits of the later
blocks are.

## Main results

* `FarTopology.KH.exists_dualFamily_edge`: the family over dual numbers on the slots of an edge.
* `FarTopology.KH.exists_nullHomotopy_every_edge`: the null homotopy on every edge.
-/

open MvPolynomial Function Matrix TrivSqZeroExt Dowlin

namespace FarTopology.KH

variable {R : Type*} [CommRing R] {m : ℕ}

section Substitution

variable {σ S : Type*} [DecidableEq σ] [CommRing S] (f : R →+* S)

/-- Substitution commutes with a change of coefficients. -/
theorem map_substVar (j : σ) (x p : MvPolynomial σ R) :
    MvPolynomial.map f (substVar j x p) =
      substVar j (MvPolynomial.map f x) (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases eq_or_ne i j with rfl | hi <;> simp_all

/-- The divided difference commutes with a change of coefficients. -/
theorem map_divDiff (j : σ) (p : MvPolynomial σ R) :
    MvPolynomial.map f (divDiff j p) = divDiff j (MvPolynomial.map f p) := by
  refine eq_of_X_mul_eq (j := j) ?_
  have h := congrArg (MvPolynomial.map f) (X_mul_divDiff j p)
  rw [map_mul, map_X, map_sub, map_substVar, map_zero] at h
  rw [h, X_mul_divDiff]

/-- A substitution of zero for one variable commutes with the derivative in another. -/
theorem pderiv_substVar_zero {i j : σ} (h : i ≠ j) (p : MvPolynomial σ R) :
    pderiv j (substVar i 0 p) = substVar i 0 (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    rcases eq_or_ne l i with rfl | hl
    · simp [pderiv_X_of_ne h]
    · rcases eq_or_ne l j with rfl | hlj <;> simp [*]

end Substitution

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A family over dual numbers lifts the restriction of a family along `e`, with `r` as the part
of its square at zero along the infinitesimal. -/
structure IsDualLift {ι' : Type} [Fintype ι'] [DecidableEq ι'] (Ξ : Family (DualNumber R) m ι')
    (Φ : Family R m ι) (e : ι' → ι) (r : R) : Prop where
  mat : ∀ c, (Ξ.mat c).map (MvPolynomial.map (fstHom R R R).toRingHom) = (Φ.mat c).submatrix e e
  slope : ∀ i b, Ξ.slope i b = inl (Φ.slope i b)
  gauge : ∀ i x, Ξ.gauge i x = inl (Φ.gauge i (e x))
  omega : Ξ.omega.snd = r

/-- **A null homotopy that commutes with the intertwiners is a family over dual numbers.** -/
theorem exists_isDualLift (Φ : Family R m ι)
    (H : (Fin m → Bool) → Matrix ι ι (MvPolynomial (Fin m) R)) (r : R)
    (hH : ∀ c, Φ.mat c * H c + H c * Φ.mat c = (C r : MvPolynomial (Fin m) R) • 1)
    (hi : ∀ c i, Family.Intertwines (fun x => C (Φ.gauge i x))
      ((H (update c i false)).map (substVar i 0)) ((H (update c i true)).map (substVar i 0))) :
    ∃ Ξ : Family (DualNumber R) m ι, IsDualLift Ξ Φ id r := by
  let L : MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) (DualNumber R) :=
    MvPolynomial.map (inlHom R R)
  let E : MvPolynomial (Fin m) (DualNumber R) := C DualNumber.eps
  have hE : E * E = 0 := by simp [E, ← C_mul]
  let M := fun c => (Φ.mat c).map L + E • (H c).map L
  let Ξ : Family (DualNumber R) m ι :=
    { mat := M
      omega := inl Φ.omega + inr r
      slope := fun i b => inl (Φ.slope i b)
      gauge := fun i x => inl (Φ.gauge i x)
      sq := fun c => by
        have h₁ := congrArg (fun A : Matrix ι ι (MvPolynomial (Fin m) R) => A.map L) (Φ.sq c)
        have h₂ := congrArg (fun A : Matrix ι ι (MvPolynomial (Fin m) R) => A.map L) (hH c)
        simp only [Matrix.map_add _ (map_add L), Matrix.map_mul] at h₁ h₂
        have expand : ∀ A B : Matrix ι ι (MvPolynomial (Fin m) (DualNumber R)),
            (A + E • B) * (A + E • B) = A * A + E • (A * B + B * A) := fun A B => by
          simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, hE,
            zero_smul, add_zero]
          abel
        simp only [M, expand, h₁, h₂]
        refine Matrix.ext fun x y => ?_
        have hr : r • (DualNumber.eps : DualNumber R) = DualNumber.eps * inl r := by
          ext <;> simp
        by_cases hxy : x = y
        · subst hxy
          simp [L, E]
          rw [hr, C_mul]
          ring
        · simp [hxy]
      intertwine := fun c i => by
        refine Matrix.ext fun x y => ?_
        have h₁ := congrArg L (Φ.intertwine_apply i c x y)
        have h₂ := congrArg L (congrFun (congrFun (hi c i) x) y)
        simp only [diagonal_mul, mul_diagonal, Matrix.map_apply, map_mul, L, map_C, map_substVar,
          map_zero] at h₁ h₂
        simp only [M, diagonal_mul, mul_diagonal, Matrix.map_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, map_add, map_mul, L, E, substVar_C]
        simp only [inlHom_apply] at h₁ h₂
        linear_combination h₁ + (C DualNumber.eps) * h₂ }
  refine ⟨Ξ, ⟨fun c => Matrix.ext fun x y => ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩⟩
  · simp [Ξ, M, L, E, MvPolynomial.map_map]
    rw [show ((fstHom R R R : DualNumber R →ₐ[R] R) : DualNumber R →+* R).comp (inlHom R R) =
      RingHom.id R from RingHom.ext fun a => rfl, MvPolynomial.map_id]
  · simp [Ξ]

/-- **Resolution keeps dual lifts** of restrictions to a fibre of a height. -/
theorem IsDualLift.res {V : Type*} [PartialOrder V] {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {Ξ : Family (DualNumber R) m ι'} {Φ : Family R m ι} {e : ι' → ι} {r : R}
    (h : IsDualLift Ξ Φ e r) (he : Injective e) {ht : ι → V} {v : V} (hF : Φ.IsTriangular ht)
    (hr : ∀ x, x ∈ Set.range e ↔ ht x = v) (κ : R) (j : Fin m) (s : Bool) :
    IsDualLift (Ξ.res (inl κ) j s) (Φ.res κ j s) (Prod.map id e) r := by
  set σ := MvPolynomial.map (σ := Fin m) (fstHom R R R).toRingHom with hσ
  set Ψ := Φ.restrict e he hF hr with hΨ
  have hm : ∀ c x y, σ (Ξ.mat c x y) = Ψ.mat c x y := fun c x y =>
    congrFun (congrFun (h.mat c) x) y
  have hC : ∀ a : DualNumber R, σ (C a) = C a.fst := fun a => by simp [hσ]
  have hev : ∀ c b, (Ξ.evalMat (inl κ) j c b).map σ = Ψ.evalMat κ j c b := fun c b =>
    Matrix.ext fun x y => by
      simp only [Family.evalMat, Matrix.map_apply, hσ, map_substVar]
      rw [← hσ, hm, hC, h.slope]
      simp [hΨ, Family.restrict]
  have hdf : ∀ c b, (Ξ.evalDiff (inl κ) j c b).map σ = Ψ.evalDiff κ j c b := fun c b =>
    Matrix.ext fun x y => by
      simp only [Family.evalDiff, Matrix.map_apply, hσ, map_substVar, map_divDiff]
      rw [← hσ, hm, hC, h.slope]
      simp [hΨ, Family.restrict]
  have hedge : ∀ c, (Ξ.edgeMap (inl κ) j c).map σ = Ψ.edgeMap κ j c := fun c => by
    have hd : (diagonal fun x => (C (Ξ.gauge j x) : MvPolynomial (Fin m) (DualNumber R))).map σ =
        diagonal fun x => C (Ψ.gauge j x) := by
      rw [diagonal_map (map_zero σ)]
      exact congrArg _ (funext fun x => by simp [hC, h.gauge, hΨ, Family.restrict])
    have hs : ∀ (a : MvPolynomial (Fin m) (DualNumber R)) (A : Matrix ι' ι' _),
        (a • A).map σ = σ a • A.map σ := fun a A => Matrix.ext fun _ _ => map_mul σ _ _
    simp [Family.edgeMap, Matrix.map_add _ (map_add σ), hs, Matrix.map_mul, hd, hdf, hC]
  refine ⟨fun c => Matrix.ext fun x y => ?_, fun i b => ?_, fun i x => ?_, ?_⟩
  · obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    have hslot : (Ξ.slotMatrix (inl κ) j c s a b).map σ = Ψ.slotMatrix κ j c s a b := by
      have hn : ∀ M : Matrix ι' ι' (MvPolynomial (Fin m) (DualNumber R)),
          (-M).map σ = -M.map σ := fun M => Matrix.ext fun _ _ => map_neg σ _
      cases s <;> fin_cases a <;> fin_cases b <;>
        simp [Family.slotMatrix, hn, hev, hedge]
    rw [Family.slotMatrix_restrict] at hslot
    exact congrFun (congrFun hslot x) y
  · show update Ξ.slope j 0 i b = inl (update Φ.slope j 0 i b)
    rcases eq_or_ne i j with rfl | hne
    · simp
    · simp [hne, h.slope]
  · show (if i = j then fun _ => 1 else fun z : Fin 3 × ι' => Ξ.gauge i z.2) x =
      inl ((if i = j then fun _ => 1 else fun z : Fin 3 × ι => Φ.gauge i z.2) (Prod.map id e x))
    split_ifs
    · simp
    · exact h.gauge i x.2
  · show (Ξ.omega + inl κ * Ξ.slope j true * Ξ.slope j false).snd = r
    simp [h.slope, h.omega, ← inl_mul]

/-- The null homotopy on the three slots at the block `j` that comes from one of the choice
of the crossing. -/
noncomputable def slotHomotopy (Φ : Family R m ι) (κ : R) (j : Fin m) (c : Fin m → Bool)
    (s : Bool) (h : Matrix ι ι (MvPolynomial (Fin m) R)) :
    Matrix (Fin 3) (Fin 3) (Matrix ι ι (MvPolynomial (Fin m) R)) :=
  let r := (C (Φ.slope j s) : MvPolynomial (Fin m) R) • (1 : Matrix ι ι _)
  if s then !![0, 0, 0; 0, h, 0; r, -(Φ.edgeMap κ j c * h), 0]
  else !![0, 0, 0; r, 0, 0; -(h * Φ.edgeMap κ j c), 0, h]

/-- The derivative in the variable of a block is a null homotopy of its slope. -/
theorem evalMat_mul_evalPderiv (Φ : Family R m ι) (κ : R) (j : Fin m) (c : Fin m → Bool)
    (b : Bool) :
    let D := (Φ.mat (update c j b)).map fun p =>
      substVar j (C (κ * Φ.slope j (!b))) (pderiv j p)
    Φ.evalMat κ j c b * D + D * Φ.evalMat κ j c b =
      (C (Φ.slope j b) : MvPolynomial (Fin m) R) • 1 := by
  intro D
  refine Matrix.ext fun x y => ?_
  have h := congrArg (fun p => substVar j (C (κ * Φ.slope j (!b))) (pderiv j p))
    (congrFun (congrFun (Φ.sq (update c j b)) x) y)
  simp only [Matrix.mul_apply, map_sum, pderiv_mul, map_add, map_mul (substVar j _)] at h
  simp only [D, Family.evalMat, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun z _ => add_comm _ _, h]
  by_cases hxy : x = y <;>
    simp [hxy, pderiv_X, Pi.single_apply, Finset.sum_ite_eq']

/-- **The resolution at a block lifts to dual numbers** by the derivative in its variable. -/
theorem exists_isDualLift_res (Φ : Family R m ι) (κ : R) (j : Fin m) (s : Bool) :
    ∃ Ξ : Family (DualNumber R) m (Fin 3 × ι),
      IsDualLift Ξ (Φ.res κ j s) id (Φ.slope j s) := by
  let h := fun c => (Φ.mat (update c j s)).map fun p =>
    substVar j (C (κ * Φ.slope j (!s))) (pderiv j p)
  refine exists_isDualLift _ (fun c => compRingEquiv (Fin 3) ι _ (slotHomotopy Φ κ j c s (h c)))
    _ (fun c => ?_) fun c i => ?_
  · rw [show (Φ.res κ j s).mat c = compRingEquiv (Fin 3) ι _ (Φ.slotMatrix κ j c s) from rfl,
      ← map_mul, ← map_mul, ← map_add]
    have hh : Φ.evalMat κ j c s * h c + h c * Φ.evalMat κ j c s =
        (C (Φ.slope j s) : MvPolynomial (Fin m) R) • 1 := evalMat_mul_evalPderiv Φ κ j c s
    have hF := Φ.evalMat_mul_edgeMap κ j c
    have key : Φ.slotMatrix κ j c s * slotHomotopy Φ κ j c s (h c) +
        slotHomotopy Φ κ j c s (h c) * Φ.slotMatrix κ j c s =
          Matrix.diagonal fun _ => (C (Φ.slope j s) : MvPolynomial (Fin m) R) • 1 := by
      refine Matrix.ext fun a b => ?_
      cases s
      · have h' := congrArg (fun A => A * Φ.edgeMap κ j c) hh
        simp only [add_mul, mul_assoc, hF, smul_mul_assoc, one_mul] at h'
        fin_cases a <;> fin_cases b <;>
          simp [slotHomotopy, Family.slotMatrix, hh, mul_assoc, ← h']
      · have h' := congrArg (fun A => Φ.edgeMap κ j c * A) hh
        simp only [mul_add, ← mul_assoc, ← hF, mul_smul_comm, mul_one] at h'
        fin_cases a <;> fin_cases b <;>
          simp [slotHomotopy, Family.slotMatrix, hh, ← mul_assoc, ← h']
    rw [key]
    refine Matrix.ext fun x y => ?_
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    by_cases ha : a = b
    · subst ha; simp [Matrix.one_apply]
    · simp [ha]
  · rcases eq_or_ne i j with rfl | hi
    · have he : ∀ b, h (update c i b) = h c := fun b => by simp only [h, update_idem]
      have he' : ∀ b,
          slotHomotopy Φ κ i (update c i b) s (h c) = slotHomotopy Φ κ i c s (h c) := fun b => by
        simp only [slotHomotopy, Family.edgeMap_update]
      show diagonal _ * _ = _ * diagonal _
      simp [Family.res, he, he', diagonal_one]
    · have hp : Family.Intertwines (fun x => C (Φ.gauge i x))
          ((h (update c i false)).map (substVar i 0))
          ((h (update c i true)).map (substVar i 0)) := by
        refine Matrix.ext fun x y => ?_
        have hb := congrArg (fun p => substVar j (C (κ * Φ.slope j (!s))) (pderiv j p))
          (Φ.intertwine_apply i (update c j s) x y)
        have hc := fun p => substVar_comm hi 0 (κ * Φ.slope j (!s)) p
        simp only [map_zero] at hc
        simp only [mul_comm _ (C (Φ.gauge i y)), pderiv_C_mul, map_mul (substVar j _),
          substVar_C, pderiv_substVar_zero hi] at hb
        simp only [h, diagonal_mul, mul_diagonal, Matrix.map_apply, hc, update_comm hi]
        rw [hb, mul_comm]
      have hF := Φ.intertwines_edgeMap κ j c hi
      have hr : Family.Intertwines (fun x => C (Φ.gauge i x))
          (((C (Φ.slope j s) : MvPolynomial (Fin m) R) • (1 : Matrix ι ι _)).map
            (substVar i 0))
          (((C (Φ.slope j s) : MvPolynomial (Fin m) R) • (1 : Matrix ι ι _)).map
            (substVar i 0)) := by
        simpa [Dowlin.map_smul_one] using Family.Intertwines.one.smul _
      have hn : ∀ M : Matrix ι ι (MvPolynomial (Fin m) R),
          (-M).map (substVar i 0) = -M.map (substVar i 0) := fun M =>
        Matrix.ext fun _ _ => map_neg (substVar i 0) _
      have key : ∀ a b, Family.Intertwines (fun x => C (Φ.gauge i x))
          ((slotHomotopy Φ κ j (update c i false) s (h (update c i false)) a b).map
            (substVar i 0))
          ((slotHomotopy Φ κ j (update c i true) s (h (update c i true)) a b).map
            (substVar i 0)) := by
        intro a b
        cases s <;> fin_cases a <;> fin_cases b <;>
          simp [slotHomotopy, hn, Matrix.map_mul, Family.Intertwines.zero,
            Family.Intertwines.neg, hp, hr, hF.mul hp, hp.mul hF]
      refine Matrix.ext fun x y => ?_
      have hk := congrFun (congrFun (key x.1 y.1) x.2) y.2
      simpa [diagonal_mul, mul_diagonal, Family.res, hi] using hk

omit [Fintype ι] [DecidableEq ι] in
/-- The slots of the resolution of the first blocks over an edge are those of a height. -/
theorem mem_range_val_onEdge {crossing : Fin m → Bool} {j : Fin m} {s : Fin m → Bool} {k : ℕ}
    (h : k ≤ m) (x : (Fin k → Fin 3) × ι) :
    x ∈ Set.range (Subtype.val : {x // Family.OnEdge crossing j s h x} → _) ↔
      (fun i : {i : Fin k // Fin.castLE h i ≠ j} => Family.cubeVertex crossing k h x i.1) =
        fun i => s (Fin.castLE h i.1) := by
  simp [funext_iff]

variable (F : Family R m ι) (κ : R) (crossing : Fin m → Bool) (j : Fin m) (s : Fin m → Bool)

/-- The resolution of the first blocks never lowers the height of an edge. -/
theorem isTriangular_edgeHeight (k : ℕ) (h : k ≤ m) :
    (F.resUpTo κ crossing k h).IsTriangular fun x => fun i : {i : Fin k // Fin.castLE h i ≠ j} =>
      Family.cubeVertex crossing k h x i.1 :=
  fun c x y hxy => F.isTriangular_cubeVertex κ crossing k h c x y fun hle => hxy fun i => hle i.1

/-- The slots over an edge at one more block, inside those at the blocks before it. -/
def edgeSlots {k : ℕ} (h : k < m) (w : {x // Family.OnEdge (ι := ι) crossing j s h x}) :
    Fin 3 × {x // Family.OnEdge (ι := ι) crossing j s h.le x} :=
  (((Family.slotsEquiv k ι).symm w.1).1, ⟨((Family.slotsEquiv k ι).symm w.1).2,
    ((Family.onEdge_slotsEquiv crossing j s h _ _).1
      (((Family.slotsEquiv k ι).apply_symm_apply w.1).symm ▸ w.2)).1⟩)

omit [Fintype ι] [DecidableEq ι] in
/-- The slots over an edge at one more block. -/
theorem slotsEquiv_edgeSlots {k : ℕ} (h : k < m)
    (w : {x // Family.OnEdge (ι := ι) crossing j s h x}) :
    Family.slotsEquiv k ι
      (Prod.map id Subtype.val (edgeSlots crossing j s h w)) = w.1 :=
  (Family.slotsEquiv k ι).apply_symm_apply w.1

omit [Fintype ι] [DecidableEq ι] in
/-- The slots over an edge at one more block are those with the bit of `s` there. -/
theorem mem_range_edgeSlots {k : ℕ} (h : k < m)
    (z : Fin 3 × {x // Family.OnEdge (ι := ι) crossing j s h.le x}) :
    z ∈ Set.range (edgeSlots crossing j s h) ↔
      ((⟨k, h⟩ : Fin m) ≠ j → slotBit (crossing ⟨k, h⟩) z.1 = s ⟨k, h⟩) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ((Family.onEdge_slotsEquiv crossing j s h _ _).1
      (((Family.slotsEquiv k ι).apply_symm_apply w.1).symm ▸ w.2)).2
  · intro hz
    exact ⟨⟨Family.slotsEquiv k ι (z.1, z.2.1),
      (Family.onEdge_slotsEquiv crossing j s h _ _).2 ⟨z.2.2, hz⟩⟩, by simp [edgeSlots]⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The slots over an edge at one more block are distinct. -/
theorem edgeSlots_injective {k : ℕ} (h : k < m) :
    Injective (edgeSlots (ι := ι) crossing j s h) := fun w w' hw => Subtype.ext <| by
  rw [← slotsEquiv_edgeSlots crossing j s h w, hw, slotsEquiv_edgeSlots crossing j s h w']

/-- **One more block**: a lift over the resolved slots gives one over the slots of the edge. -/
theorem IsDualLift.edgeStep {V : Type*} [PartialOrder V] {k : ℕ} (h : k < m) {r : R}
    {Ξ : Family (DualNumber R) m (Fin 3 × {x // Family.OnEdge (ι := ι) crossing j s h.le x})}
    (hl : IsDualLift Ξ ((F.resUpTo κ crossing k h.le).res κ ⟨k, h⟩ (crossing ⟨k, h⟩))
      (Prod.map id Subtype.val) r)
    {ht : Fin 3 × {x // Family.OnEdge (ι := ι) crossing j s h.le x} → V} {v : V}
    (hT : Ξ.IsTriangular ht)
    (hv : ∀ z, ((⟨k, h⟩ : Fin m) ≠ j →
      slotBit (crossing ⟨k, h⟩) z.1 = s ⟨k, h⟩) ↔ ht z = v) :
    ∃ Ξ' : Family (DualNumber R) m {x // Family.OnEdge (ι := ι) crossing j s h x},
      IsDualLift Ξ' (F.resUpTo κ crossing (k + 1) h) Subtype.val r := by
  refine ⟨Ξ.restrict (edgeSlots crossing j s h) (edgeSlots_injective crossing j s h) hT
    fun z => (mem_range_edgeSlots crossing j s h z).trans (hv z), ?_, hl.slope, ?_, hl.omega⟩
  · intro c
    refine Matrix.ext fun x y => ?_
    refine (congrFun (congrFun (hl.mat c) _) _).trans ?_
    show _ = ((F.resUpTo κ crossing k h.le).res κ ⟨k, h⟩ (crossing ⟨k, h⟩)).mat c
      ((Family.slotsEquiv k ι).symm x.1) ((Family.slotsEquiv k ι).symm y.1)
    rfl
  · intro i x
    exact hl.gauge i _

/-- **The null homotopy of the slope on the slots of an edge, as a family over dual numbers.** -/
theorem exists_dualFamily_edge : ∀ (k : ℕ) (h : k ≤ m), (j : ℕ) < k →
    ∃ Ξ : Family (DualNumber R) m {x // Family.OnEdge (ι := ι) crossing j s h x},
      IsDualLift Ξ (F.resUpTo κ crossing k h) Subtype.val (F.slope j (crossing j))
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, h, hk => by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | hjk
    · set Φ := F.resUpTo κ crossing j (Nat.le_of_lt j.2)
      set Ψ := Φ.restrict Subtype.val Subtype.val_injective
        (isTriangular_edgeHeight F κ crossing j j (Nat.le_of_lt j.2))
        (mem_range_val_onEdge (s := s) (Nat.le_of_lt j.2))
      have hsl : Φ.slope j (crossing j) = F.slope j (crossing j) := by
        show (F.resUpTo κ crossing j _).slope j _ = _
        rw [Family.slope_resUpTo, if_neg (lt_irrefl _)]
      obtain ⟨Ξ, hΞ⟩ := exists_isDualLift_res Ψ κ j (crossing j)
      refine IsDualLift.edgeStep F κ crossing j s j.2 (Ξ := Ξ) ?_
        (ht := fun _ => ()) (v := ()) (fun _ _ _ h' => absurd le_rfl h') (by simp)
      refine ⟨fun c => Matrix.ext fun x y => (congrFun (congrFun (hΞ.mat c) x) y).trans ?_,
        hΞ.slope, fun i x => (hΞ.gauge i x).trans ?_, hΞ.omega.trans hsl⟩
      · exact congrFun (congrFun (Family.slotMatrix_restrict Φ κ Subtype.val
          Subtype.val_injective _ _ _ _ _ _ _) x.2) y.2
      · show inl ((if i = j then fun _ => 1 else fun z : Fin 3 × _ => Ψ.gauge i z.2) x) =
          inl ((if i = j then fun _ => 1 else fun z : Fin 3 × _ => Φ.gauge i z.2)
            (Prod.map id Subtype.val x))
        split_ifs <;> rfl
    · obtain ⟨Ξ, hΞ⟩ := exists_dualFamily_edge k (Nat.le_of_succ_le h) hjk
      have hl := hΞ.res Subtype.val_injective (isTriangular_edgeHeight F κ crossing j k
        (Nat.le_of_succ_le h)) (mem_range_val_onEdge (s := s) (Nat.le_of_succ_le h)) κ ⟨k, h⟩
        (crossing ⟨k, h⟩)
      have hne : (⟨k, h⟩ : Fin m) ≠ j := fun e => hjk.ne' (congrArg Fin.val e)
      have hT : (Ξ.res (inl κ) ⟨k, h⟩ (crossing ⟨k, h⟩)).IsTriangular
          fun x => slotBit (crossing ⟨k, h⟩) x.1 := fun c x y hxy =>
        (Family.IsTriangular.res (κ := inl κ) (h := fun _ => ())
          (fun _ _ _ h' => absurd le_rfl h') ⟨k, h⟩ (crossing ⟨k, h⟩)) c x y fun h' =>
            hxy h'.1
      exact IsDualLift.edgeStep F κ crossing j s h hl hT (v := s ⟨k, h⟩) (by simp [hne])

/-- **The slope of a block is null-homotopic on each of its edges** in the resolution at all
blocks, whatever the bits of the other blocks. -/
theorem exists_nullHomotopy_every_edge :
    ∃ H, (F.total κ crossing).submatrix
          (Subtype.val : {x // Family.OnEdge crossing j s le_rfl x} → _) Subtype.val * H +
        H * (F.total κ crossing).submatrix
          (Subtype.val : {x // Family.OnEdge crossing j s le_rfl x} → _) Subtype.val =
      F.slope j (crossing j) • (1 : Matrix _ _ R) := by
  obtain ⟨Ξ, hΞ⟩ := exists_dualFamily_edge F κ crossing j s m le_rfl j.2
  set T := (Ξ.mat crossing).map constantCoeff with hT
  have hfst : ∀ x y, (T x y).fst = F.total κ crossing x.1 y.1 := fun x y => by
    have h := congrArg constantCoeff (congrFun (congrFun (hΞ.mat crossing) x) y)
    simpa [hT, Family.total, constantCoeff_map] using h
  have hsq : T * T = Ξ.omega • 1 := by
    rw [hT, ← Matrix.map_mul, Ξ.sq]
    refine Matrix.ext fun x y => ?_
    by_cases hxy : x = y <;> simp [hxy]
  refine ⟨T.map snd, Matrix.ext fun x y => ?_⟩
  have h := congrArg snd (congrFun (congrFun hsq x) y)
  rw [Matrix.mul_apply, snd_sum] at h
  simp only [DualNumber.snd_mul, hfst] at h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun z _ => show
    F.total κ crossing x.1 z.1 * (T z y).snd +
      (T x z).snd * F.total κ crossing z.1 y.1 = _ from rfl, h]
  by_cases hxy : x = y <;> simp [hxy, hΞ.omega]

end FarTopology.KH
