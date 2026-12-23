import Canon.Lemmas.RingTheory.FixedTensor
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.FinCases

/-!
# Tensor powers of a commutative ring with neighbouring slots glued over fixed subrings

For a commutative ring `R`, a family `s` of ring endomorphisms of `R` and a word `x` of `m`
letters, this file studies the quotient of the `(m + 1)`-fold tensor power of `R` over `ℤ` by the
ideal that identifies, for every letter `j`, the slots `j` and `j + 1` on the elements fixed by
`s (x j)`. It is the ring `R ⊗ R ⊗ ⋯ ⊗ R` with the `j`-th tensor sign taken over the subring
fixed by the `j`-th letter.

* `SlotTensor.single`, `SlotTensor.lift`, `SlotTensor.mapSlots`: the slot maps of a tensor power,
  ring maps out of it and between tensor powers.
* `SlotTensor.relIdeal`, `SlotTensor.slotHom`, `SlotTensor.quotientLift`, `SlotTensor.factorHom`:
  the ideal of relations, the slot maps to the quotient, ring maps out of the quotient, and the
  ring map from the tensor square over the fixed subring of a letter.
-/

open PiTensorProduct TensorProduct

namespace SlotTensor

variable {R : Type*} [CommRing R]

/-- The `n`-fold tensor power of the commutative ring `R` over `ℤ`. -/
def Power (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  ⨂[ℤ] _ : Fin n, R

/-- Multiplication slot by slot. -/
noncomputable instance Power.instCommRing (n : ℕ) : CommRing (Power R n) :=
  inferInstanceAs (CommRing (⨂[ℤ] _ : Fin n, R))

/-- The ring map putting an element in slot `j` of the `n`-fold tensor power of `R` over `ℤ`. -/
noncomputable def single (n : ℕ) (j : Fin n) : R →+* Power R n :=
  (singleAlgHom (R := ℤ) (A := fun _ : Fin n => R) j).toRingHom

/-- A pure tensor is the product of its entries, each put in its slot. -/
theorem tprod_eq_prod_single (n : ℕ) (r : Fin n → R) :
    (tprod ℤ r : Power R n) = ∏ j, single n j (r j) := by
  have h : (tprod ℤ r : ⨂[ℤ] _ : Fin n, R) =
      ∏ j, tprod ℤ (Pi.mulSingle (M := fun _ : Fin n => R) j (r j)) := by
    rw [← tprod_prod]
    congr 1
    exact (Finset.univ_prod_mulSingle r).symm
  exact h

/-- Every element of a tensor power is a sum of products of elements put in the slots. -/
theorem mem_closure_prod_single {n : ℕ} (t : Power R n) :
    t ∈ AddSubgroup.closure {u : Power R n | ∃ r : Fin n → R, u = ∏ j, single n j (r j)} := by
  have key : ∀ t : ⨂[ℤ] _ : Fin n, R,
      (t : Power R n) ∈
        AddSubgroup.closure {u : Power R n | ∃ r : Fin n → R, u = ∏ j, single n j (r j)} := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod z r =>
      have hr : (tprod ℤ r : Power R n) ∈
          {u : Power R n | ∃ r : Fin n → R, u = ∏ j, single n j (r j)} :=
        ⟨r, tprod_eq_prod_single n r⟩
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hr) z
    | add a b ha hb => exact AddSubgroup.add_mem _ ha hb
  exact key t

/-- Two ring maps out of a tensor power agree when they agree on every slot. -/
theorem ringHom_ext {n : ℕ} {S : Type*} [CommRing S] {f g : Power R n →+* S}
    (h : ∀ j r, f (single n j r) = g (single n j r)) : f = g := by
  refine RingHom.ext fun t => ?_
  refine AddSubgroup.closure_induction (p := fun t _ => f t = g t) ?_ ?_ ?_ ?_
    (mem_closure_prod_single t)
  · rintro _ ⟨r, rfl⟩
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun j _ => h j (r j)
  · rw [map_zero, map_zero]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb]
  · intro a _ ha
    rw [map_neg, map_neg, ha]

/-- The ring map out of a tensor power given by a ring map to a commutative ring for every
slot. -/
noncomputable def lift {n : ℕ} {S : Type*} [CommRing S] (g : Fin n → R →+* S) :
    Power R n →+* S :=
  (liftAlgHom (R := ℤ) (A := fun _ : Fin n => R)
    ((MultilinearMap.mkPiAlgebra ℤ (Fin n) S).compLinearMap fun j => (g j).toIntAlgHom.toLinearMap)
    (by simp) (by intro x y; simp [Finset.prod_mul_distrib])).toRingHom

@[simp]
theorem lift_single {n : ℕ} {S : Type*} [CommRing S] (g : Fin n → R →+* S) (j : Fin n) (r : R) :
    lift g (single n j r) = g j r := by
  have h : lift g (single n j r) =
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Fin n) S).compLinearMap
        fun j => (g j).toIntAlgHom.toLinearMap)
        (tprod ℤ (Pi.mulSingle (M := fun _ : Fin n => R) j r)) := rfl
  rw [h, lift.tprod]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.mulSingle_eq_of_ne hk]
  · simp

/-- The ring map of tensor powers induced by a map of slots: the entries sent to one slot are
multiplied. -/
noncomputable def mapSlots {a b : ℕ} (f : Fin a → Fin b) : Power R a →+* Power R b :=
  lift fun j => single b (f j)

@[simp]
theorem mapSlots_single {a b : ℕ} (f : Fin a → Fin b) (j : Fin a) (r : R) :
    mapSlots f (single a j r) = single b (f j) r :=
  lift_single _ j r

theorem mapSlots_mapSlots {a b c : ℕ} (f : Fin a → Fin b) (g : Fin b → Fin c)
    (t : Power R a) : mapSlots g (mapSlots f t) = mapSlots (g ∘ f) t := by
  have h : (mapSlots (R := R) g).comp (mapSlots f) = mapSlots (g ∘ f) :=
    ringHom_ext fun j r => by simp
  exact DFunLike.congr_fun h t

theorem mapSlots_id {a : ℕ} (t : Power R a) : mapSlots id t = t := by
  have h : mapSlots (R := R) (id : Fin a → Fin a) = RingHom.id _ := ringHom_ext fun j r => by simp
  exact DFunLike.congr_fun h t

/-- If `c * f` and `c * g` agree on every slot, for ring maps `f` and `g` out of a tensor power,
then they agree. -/
theorem mul_ringHom_eq {n : ℕ} {S : Type*} [CommRing S] (c : S) {f g : Power R n →+* S}
    (h : ∀ j r, c * f (single n j r) = c * g (single n j r)) (t : Power R n) :
    c * f t = c * g t := by
  have key : (Ideal.Quotient.mk (LinearMap.ker (LinearMap.mul S S c))).comp f =
      (Ideal.Quotient.mk (LinearMap.ker (LinearMap.mul S S c))).comp g := by
    refine ringHom_ext fun j r => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, LinearMap.mem_ker,
      LinearMap.mul_apply', mul_sub, h, sub_self]
  have h2 := DFunLike.congr_fun key t
  rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, LinearMap.mem_ker,
    LinearMap.mul_apply', mul_sub, sub_eq_zero] at h2
  exact h2

variable {ι : Type*} (s : ι → R →+* R) {m : ℕ} (x : Fin m → ι)

/-- The ideal of the `(m + 1)`-fold tensor power of `R` generated by the differences of an
element fixed by the `j`-th letter of the word `x` put in slot `j` and put in slot `j + 1`. -/
noncomputable def relIdeal : Ideal (Power R (m + 1)) :=
  Ideal.span {t | ∃ (j : Fin m) (r : R), s (x j) r = r ∧
    t = single (m + 1) j.castSucc r - single (m + 1) j.succ r}

/-- The quotient of the `(m + 1)`-fold tensor power of `R` by the ideal of relations of the
word `x`: the ring `R ⊗ R ⊗ ⋯ ⊗ R` with the `j`-th tensor sign taken over the subring fixed by the
`j`-th letter. -/
abbrev Glued : Type _ :=
  Power R (m + 1) ⧸ relIdeal s x

/-- The ring map putting an element in slot `k` of the quotient by the ideal of relations. -/
noncomputable def slotHom (k : Fin (m + 1)) : R →+* Glued s x :=
  (Ideal.Quotient.mk (relIdeal s x)).comp (single (m + 1) k)

theorem mk_single (k : Fin (m + 1)) (r : R) :
    Ideal.Quotient.mk (relIdeal s x) (single (m + 1) k r) = slotHom s x k r := rfl

variable {s x} in
/-- An element fixed by the `j`-th letter is the same in the slots `j` and `j + 1`. -/
theorem slotHom_castSucc_eq_succ (j : Fin m) {r : R} (h : s (x j) r = r) :
    slotHom s x j.castSucc r = slotHom s x j.succ r := by
  rw [slotHom, slotHom, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨j, r, h, rfl⟩

/-- Two ring maps out of the quotient agree when they agree on every slot. -/
theorem quotient_ringHom_ext {S : Type*} [CommRing S]
    {f g : Glued s x →+* S}
    (h : ∀ k r, f (slotHom s x k r) = g (slotHom s x k r)) : f = g :=
  Ideal.Quotient.ringHom_ext (ringHom_ext fun k r => h k r)

/-- The ring map out of the quotient given by a ring map to a commutative ring for every slot,
neighbouring ones agreeing on the elements fixed by the letter between them. -/
noncomputable def quotientLift {S : Type*} [CommRing S] (g : Fin (m + 1) → R →+* S)
    (hg : ∀ (j : Fin m) (r : R), s (x j) r = r → g j.castSucc r = g j.succ r) :
    Glued s x →+* S :=
  Ideal.Quotient.lift (relIdeal s x) (lift g) (by
    have : relIdeal s x ≤ RingHom.ker (lift g) := by
      refine Ideal.span_le.mpr ?_
      rintro t ⟨j, r, hr, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, lift_single, lift_single, hg j r hr,
        sub_self]
    exact fun a ha => RingHom.mem_ker.mp (this ha))

@[simp]
theorem quotientLift_slotHom {S : Type*} [CommRing S] (g : Fin (m + 1) → R →+* S)
    (hg : ∀ (j : Fin m) (r : R), s (x j) r = r → g j.castSucc r = g j.succ r)
    (k : Fin (m + 1)) (r : R) : quotientLift s x g hg (slotHom s x k r) = g k r := by
  rw [quotientLift, slotHom, RingHom.comp_apply, Ideal.Quotient.lift_mk, lift_single]

/-- The algebra structure of the quotient over the subring fixed by the `j`-th letter, through
slot `j`. -/
@[reducible]
noncomputable def fixedAlgebra (j : Fin m) : Algebra (RingHom.eqLocus (s (x j)) (RingHom.id R))
    (Glued s x) :=
  RingHom.toAlgebra'
    ((slotHom s x j.castSucc).comp (RingHom.eqLocus (s (x j)) (RingHom.id R)).subtype)
    fun _ _ => mul_comm (G := Glued s x) _ _

/-- The ring map from the tensor square of `R` over the subring fixed by the `j`-th letter to
the quotient, `a ⊗ b ↦ a` in slot `j` times `b` in slot `j + 1`. -/
noncomputable def factorHom (j : Fin m) :
    R ⊗[RingHom.eqLocus (s (x j)) (RingHom.id R)] R →+*
      Glued s x :=
  letI := fixedAlgebra s x j
  (Algebra.TensorProduct.lift
    ({ slotHom s x j.castSucc with commutes' := fun _ => rfl } :
      R →ₐ[RingHom.eqLocus (s (x j)) (RingHom.id R)] Glued s x)
    ({ slotHom s x j.succ with
        commutes' := fun c => (slotHom_castSucc_eq_succ j c.2).symm } :
      R →ₐ[RingHom.eqLocus (s (x j)) (RingHom.id R)] Glued s x)
    fun _ _ => Commute.all (S := Glued s x) _ _).toRingHom

@[simp]
theorem factorHom_tmul (j : Fin m) (a b : R) :
    factorHom s x j (a ⊗ₜ[RingHom.eqLocus (s (x j)) (RingHom.id R)] b) =
      slotHom s x j.castSucc a * slotHom s x j.succ b :=
  letI := fixedAlgebra s x j
  Algebra.TensorProduct.lift_tmul (R := RingHom.eqLocus (s (x j)) (RingHom.id R)) (C := Glued s x)
    _ _ _ a b

/-- Every element of the quotient is a sum of products of an element in slot `0` and elements
of the tensor squares of the letters. -/
theorem mem_closure_slotHom_mul_prod_factorHom (y : Glued s x) :
    y ∈ AddSubgroup.closure {z : Glued s x | ∃ (r : R)
      (b : ∀ j : Fin m, R ⊗[RingHom.eqLocus (s (x j)) (RingHom.id R)] R),
      z = slotHom s x 0 r * ∏ j, factorHom s x j (b j)} := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine AddSubgroup.closure_induction (p := fun t _ => Ideal.Quotient.mk (relIdeal s x) t ∈
    AddSubgroup.closure {z : Glued s x | ∃ (r : R)
      (b : ∀ j : Fin m, R ⊗[RingHom.eqLocus (s (x j)) (RingHom.id R)] R),
      z = slotHom s x 0 r * ∏ j, factorHom s x j (b j)}) ?_ ?_ ?_ ?_ (mem_closure_prod_single t)
  · rintro _ ⟨r, rfl⟩
    refine AddSubgroup.subset_closure ⟨r 0, fun j => (1 : R) ⊗ₜ r j.succ, ?_⟩
    rw [map_prod, Fin.prod_univ_succ]
    simp only [mk_single, factorHom_tmul, map_one, one_mul]
  · rw [map_zero]
    exact AddSubgroup.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact AddSubgroup.add_mem _ ha hb
  · intro a _ ha
    rw [map_neg]
    exact AddSubgroup.neg_mem _ ha

theorem predAbove_succAbove_castSucc (i : Fin (m + 1)) (z : Fin m) :
    i.predAbove (i.succAbove z).castSucc = z.castSucc := by
  rcases lt_or_ge z.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_castSucc_of_le _ _ h.le]
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_castSucc_of_lt _ _ (by
      rw [Fin.lt_def] at *; simp [Fin.le_def] at *; omega)]
    ext; simp

theorem predAbove_succAbove_succ (i : Fin (m + 1)) (z : Fin m) :
    i.predAbove (i.succAbove z).succ = z.succ := by
  rcases lt_or_ge z.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_succ_of_lt _ _ h]
    ext; simp
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_succ_of_le _ _ (by
      simp [Fin.le_def] at *; omega)]

theorem succ_succAbove_castSucc (i : Fin (m + 1)) (z : Fin m) (h : z.castSucc ≠ i) :
    i.succ.succAbove z.castSucc = (i.succAbove z).castSucc := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ (by
      simp [Fin.lt_def] at *; omega)]
  · rw [Fin.succAbove_of_le_castSucc _ _ h.le, Fin.succAbove_of_le_castSucc _ _ (by
      simp [Fin.lt_def, Fin.le_def] at *; omega)]
    ext; simp

theorem factorHom_mul_slotHom_castSucc (j : Fin m)
    (b : R ⊗[RingHom.eqLocus (s (x j)) (RingHom.id R)] R) (r : R) :
    factorHom s x j b * slotHom s x j.castSucc r = factorHom s x j (b * r ⊗ₜ 1) := by
  rw [map_mul, factorHom_tmul, map_one, mul_one]

theorem factorHom_mul_slotHom_succ (j : Fin m)
    (b : R ⊗[RingHom.eqLocus (s (x j)) (RingHom.id R)] R) (r : R) :
    factorHom s x j b * slotHom s x j.succ r = factorHom s x j (b * 1 ⊗ₜ r) := by
  rw [map_mul, factorHom_tmul, map_one, one_mul]

/-- The image of `½(α ⊗ 1 + 1 ⊗ α)` in the quotient, in terms of the slots. -/
theorem factorHom_half [Invertible (2 : R)] (j : Fin m) (α : R) :
    factorHom s x j (FixedTensor.half (s (x j)) α) =
      slotHom s x j.castSucc (⅟2 * α) + slotHom s x j.castSucc ⅟2 * slotHom s x j.succ α := by
  rw [FixedTensor.half, smul_add, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
    map_add, factorHom_tmul, factorHom_tmul, map_one, mul_one]

/-- Multiplying the `i`-th factor of a product of elements of the tensor squares of the
letters. -/
theorem prod_factorHom_update (b : ∀ j : Fin m, R ⊗[RingHom.eqLocus (s (x j)) (RingHom.id R)] R)
    (i : Fin m) (c : R ⊗[RingHom.eqLocus (s (x i)) (RingHom.id R)] R) :
    ∏ j, factorHom s x j (Function.update b i (b i * c) j) =
      factorHom s x i c * ∏ j, factorHom s x j (b j) := by
  have h : ∀ j, factorHom s x j (Function.update b i (b i * c) j) =
      Function.update (fun k => factorHom s x k (b k)) i (factorHom s x i (b i * c)) j :=
    fun j => Function.apply_update (fun k => factorHom s x k) b i (b i * c) j
  simp only [h]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), map_mul, mul_comm (factorHom s x i (b i)),
    mul_assoc, ← Finset.prod_erase_mul Finset.univ (fun k => factorHom s x k (b k))
      (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, mul_comm (∏ k ∈ _, _)]

/-- A product of elements `r_j ⊗ 1` of the tensor squares of some letters, all `r_j` but one
being `1`. -/
theorem prod_factorHom_ite {n : ℕ} (f : Fin n → Fin m) (j₀ : Fin n) (r : R) :
    ∏ j, factorHom s x (f j)
      ((if j = j₀ then r else 1) ⊗ₜ[RingHom.eqLocus (s (x (f j))) (RingHom.id R)] (1 : R)) =
      slotHom s x (f j₀).castSucc r := by
  rw [Finset.prod_eq_single j₀]
  · rw [if_pos rfl, factorHom_tmul, map_one, mul_one]
  · intro j _ hj
    rw [if_neg hj, factorHom_tmul, map_one, map_one, mul_one]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

/-- A product of elements `1 ⊗ r_j` of the tensor squares of some letters, all `r_j` but one
being `1`. -/
theorem prod_factorHom_one_tmul_ite {n : ℕ} (f : Fin n → Fin m) (j₀ : Fin n) (r : R) :
    ∏ j, factorHom s x (f j)
      ((1 : R) ⊗ₜ[RingHom.eqLocus (s (x (f j))) (RingHom.id R)] (if j = j₀ then r else 1)) =
      slotHom s x (f j₀).succ r := by
  rw [Finset.prod_eq_single j₀]
  · rw [if_pos rfl, factorHom_tmul, map_one, one_mul]
  · intro j _ hj
    rw [if_neg hj, factorHom_tmul, map_one, map_one, mul_one]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

/-- The ring map to `R` multiplying all slots. -/
noncomputable def mulAll : Glued s x →+* R :=
  quotientLift s x (fun _ => RingHom.id R) fun _ _ _ => rfl

@[simp]
theorem mulAll_slotHom (k : Fin (m + 1)) (r : R) : mulAll s x (slotHom s x k r) = r :=
  quotientLift_slotHom s x _ _ k r

@[simp]
theorem mulAll_factorHom (j : Fin m) (b : R ⊗[RingHom.eqLocus (s (x j)) (RingHom.id R)] R) :
    mulAll s x (factorHom s x j b) = FixedTensor.mulHom (s (x j)) b := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Multiplying a product of elements put in the slots by an element put in slot `k`. -/
theorem slotHom_mul_prod_slotHom (k : Fin (m + 1)) (a : R) (r : Fin (m + 1) → R) :
    slotHom s x k a * ∏ j, slotHom s x j (r j) =
      ∏ j, slotHom s x j (Function.update r k (a * r k) j) := by
  have h : ∀ j, slotHom s x j (Function.update r k (a * r k) j) =
      Function.update (fun l => slotHom s x l (r l)) k (slotHom s x k (a * r k)) j :=
    fun j => Function.apply_update (fun l => slotHom s x l) r k (a * r k) j
  simp only [h]
  rw [Finset.prod_update_of_mem (Finset.mem_univ k), map_mul, mul_assoc,
    ← Finset.prod_erase_mul Finset.univ (fun l => slotHom s x l (r l)) (Finset.mem_univ k),
    Finset.sdiff_singleton_eq_erase, mul_comm (∏ l ∈ _, _)]

theorem predAbove_succ_succAbove (i : Fin (m + 1)) (k : Fin (m + 1)) :
    i.predAbove (i.succ.succAbove k) = k := by
  rcases lt_or_ge k.castSucc i.succ with h | h
  · have hk : k ≤ i := Fin.le_def.mpr (by
      have := Fin.lt_def.mp h
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega)
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_castSucc_of_le _ _ hk]
  · have hk : i ≤ k := Fin.le_def.mpr (by
      have := Fin.le_def.mp h
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega)
    rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_succ_of_le _ _ hk]

/-- The ring map to `R` that multiplies all slots, those after the `j`-th letter twisted by the
`j`-th letter. -/
noncomputable def twistAt (j : Fin m) : Glued s x →+* R :=
  quotientLift s x (fun k => if k ≤ j.castSucc then RingHom.id R else s (x j)) (by
    intro l r hr
    by_cases h1 : l.succ ≤ j.castSucc
    · have h2 : l.castSucc ≤ j.castSucc := (Fin.castSucc_lt_succ).le.trans h1
      rw [if_pos h1, if_pos h2]
    · by_cases h2 : l.castSucc ≤ j.castSucc
      · have hl : l = j := by
          apply Fin.ext
          have a1 := Fin.le_def.mp h2
          have a2 : ¬ (l.succ.val ≤ j.castSucc.val) := fun h => h1 (Fin.le_def.mpr h)
          simp only [Fin.val_castSucc, Fin.val_succ] at a1 a2
          omega
        rw [if_neg h1, if_pos h2, RingHom.id_apply, ← hl, hr]
      · rw [if_neg h1, if_neg h2])

theorem twistAt_slotHom_castSucc (j : Fin m) (r : R) :
    twistAt s x j (slotHom s x j.castSucc r) = r := by
  rw [twistAt, quotientLift_slotHom, if_pos le_rfl, RingHom.id_apply]

theorem twistAt_slotHom_succ (j : Fin m) (r : R) :
    twistAt s x j (slotHom s x j.succ r) = s (x j) r := by
  rw [twistAt, quotientLift_slotHom, if_neg (not_le.mpr Fin.castSucc_lt_succ)]

/-- An element is the same in the slots `j` and `j + 1` exactly when the `j`-th letter fixes
it. -/
theorem slotHom_castSucc_eq_succ_iff (j : Fin m) (r : R) :
    slotHom s x j.castSucc r = slotHom s x j.succ r ↔ s (x j) r = r := by
  refine ⟨fun h => ?_, slotHom_castSucc_eq_succ j⟩
  have := congrArg (twistAt s x j) h
  rw [twistAt_slotHom_castSucc, twistAt_slotHom_succ] at this
  exact this.symm

/-- For the empty word the quotient is `R`, through slot `0`. -/
theorem slotHom_bijective_of_isEmpty (x : Fin 0 → ι) : Function.Bijective (slotHom s x 0) := by
  refine ⟨Function.LeftInverse.injective (g := mulAll s x) fun r => mulAll_slotHom s x 0 r,
    fun y => ⟨mulAll s x y, ?_⟩⟩
  have h : (slotHom s x 0).comp (mulAll s x) = RingHom.id _ :=
    quotient_ringHom_ext s x fun k r => by
      have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
      rw [hk, RingHom.comp_apply, mulAll_slotHom, RingHom.id_apply]
  exact DFunLike.congr_fun h y

/-- For a word of one letter the quotient is the tensor square of `R` over the subring fixed by
the letter. -/
theorem factorHom_bijective_of_one (x : Fin 1 → ι) : Function.Bijective (factorHom s x 0) := by
  have hg : ∀ (j : Fin 1) (r : R), s (x j) r = r →
      (![Algebra.TensorProduct.includeLeftRingHom,
        (Algebra.TensorProduct.includeRight :
          R →ₐ[RingHom.eqLocus (s (x 0)) (RingHom.id R)] _).toRingHom] :
        Fin 2 → R →+* R ⊗[RingHom.eqLocus (s (x 0)) (RingHom.id R)] R) j.castSucc r =
      (![Algebra.TensorProduct.includeLeftRingHom,
        (Algebra.TensorProduct.includeRight :
          R →ₐ[RingHom.eqLocus (s (x 0)) (RingHom.id R)] _).toRingHom] :
        Fin 2 → R →+* R ⊗[RingHom.eqLocus (s (x 0)) (RingHom.id R)] R) j.succ r := by
    intro j r hr
    rw [Subsingleton.elim j 0] at hr ⊢
    exact FixedTensor.tmul_one_of_fixed hr
  have h1 : ∀ b, quotientLift s x _ hg (factorHom s x 0 b) = b := by
    intro b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [factorHom_tmul, map_mul]
      have e0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      have e1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
      rw [e0, e1, quotientLift_slotHom, quotientLift_slotHom]
      change (a ⊗ₜ[RingHom.eqLocus (s (x 0)) (RingHom.id R)] (1 : R)) * ((1 : R) ⊗ₜ b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine ⟨Function.LeftInverse.injective h1, fun y => ⟨quotientLift s x _ hg y, ?_⟩⟩
  have h : (factorHom s x 0).comp (quotientLift s x _ hg) = RingHom.id _ :=
    quotient_ringHom_ext s x fun k r => by
      rw [RingHom.comp_apply, quotientLift_slotHom, RingHom.id_apply]
      have e0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      have e1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
      fin_cases k
      · change factorHom s x 0 (r ⊗ₜ 1) = slotHom s x 0 r
        rw [factorHom_tmul, map_one, mul_one, e0]
      · change factorHom s x 0 (1 ⊗ₜ r) = slotHom s x 1 r
        rw [factorHom_tmul, map_one, one_mul, e1]
  exact DFunLike.congr_fun h y

section Letter

variable (x : Fin (m + 1) → ι) (i : Fin (m + 1))

/-- The ring map to the quotient for the word without its `i`-th letter that multiplies the
slots `i` and `i + 1`. -/
noncomputable def mergeHom : Glued s x →+* Glued s (x ∘ i.succAbove) :=
  quotientLift (S := Glued s (x ∘ i.succAbove)) s x
    (fun k => slotHom s (x ∘ i.succAbove) (i.predAbove k)) (by
    intro j r hr
    rcases eq_or_ne j i with hj | hj
    · rw [hj, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [predAbove_succAbove_castSucc, predAbove_succAbove_succ]
      exact slotHom_castSucc_eq_succ z hr)

@[simp]
theorem mergeHom_slotHom (k : Fin (m + 2)) (r : R) :
    mergeHom s x i (slotHom s x k r) = slotHom s (x ∘ i.succAbove) (i.predAbove k) r :=
  quotientLift_slotHom s x _ _ k r

theorem mergeHom_mk (t : Power R (m + 2)) :
    mergeHom s x i (Ideal.Quotient.mk _ t) =
      Ideal.Quotient.mk (relIdeal s (x ∘ i.succAbove)) (mapSlots i.predAbove t) := by
  have h : (mergeHom s x i).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk (relIdeal s (x ∘ i.succAbove))).comp (mapSlots i.predAbove) :=
    ringHom_ext fun k r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, mk_single, mergeHom_slotHom, mapSlots_single,
        mk_single]
  exact DFunLike.congr_fun h t

theorem mergeHom_surjective : Function.Surjective (mergeHom s x i) := by
  intro y
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk _ (mapSlots i.castSucc.succAbove u), ?_⟩
  rw [mergeHom_mk, mapSlots_mapSlots]
  have h : i.predAbove ∘ i.castSucc.succAbove = id := funext fun k => Fin.predAbove_succAbove i k
  rw [h, mapSlots_id]

/-- Merging the slots of the `i`-th letter multiplies the two entries of its tensor square. -/
theorem mergeHom_factorHom_self
    (b : R ⊗[RingHom.eqLocus (s (x i)) (RingHom.id R)] R) :
    mergeHom s x i (factorHom s x i b) =
      slotHom s (x ∘ i.succAbove) i (FixedTensor.mulHom (s (x i)) b) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Merging the slots of the `i`-th letter does not change the tensor square of another
letter. -/
theorem mergeHom_factorHom_succAbove (z : Fin m)
    (b : R ⊗[RingHom.eqLocus (s (x (i.succAbove z))) (RingHom.id R)] R) :
    mergeHom s x i (factorHom s x (i.succAbove z) b) = factorHom s (x ∘ i.succAbove) z b := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [factorHom_tmul, map_mul, mergeHom_slotHom, mergeHom_slotHom, predAbove_succAbove_castSucc,
      predAbove_succAbove_succ]
    exact (factorHom_tmul s (x ∘ i.succAbove) z a b).symm
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The ring map from the tensor power of the word without its `i`-th letter that leaves the
slots up to `i` in place, moves the later ones up by one and leaves slot `i + 1` empty. -/
noncomputable def insertHom : Power R (m + 1) →+* Glued s x :=
  (Ideal.Quotient.mk (relIdeal s x)).comp (mapSlots i.succ.succAbove)

@[simp]
theorem insertHom_single (k : Fin (m + 1)) (r : R) :
    insertHom s x i (single (m + 1) k r) = slotHom s x (i.succ.succAbove k) r := by
  rw [insertHom, RingHom.comp_apply, mapSlots_single, mk_single]

variable {s x i} in
/-- An element that does not tell the slots `i` and `i + 1` apart kills the relations of the
word without its `i`-th letter, inserted. -/
theorem mul_insertHom_eq_zero {c : Glued s x}
    (hc : ∀ r, c * slotHom s x i.castSucc r = c * slotHom s x i.succ r) {t : Power R (m + 1)}
    (ht : t ∈ relIdeal s (x ∘ i.succAbove)) : c * insertHom s x i t = 0 := by
  have h : relIdeal s (x ∘ i.succAbove) ≤
      Ideal.comap (insertHom s x i) (LinearMap.ker (LinearMap.mul (Glued s x) (Glued s x) c)) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨z, r, hr, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, LinearMap.mem_ker, LinearMap.mul_apply', map_sub,
      insertHom_single, insertHom_single, Fin.succ_succAbove_succ]
    have h0 : slotHom s x (i.succAbove z).castSucc r = slotHom s x (i.succAbove z).succ r :=
      slotHom_castSucc_eq_succ (i.succAbove z) hr
    by_cases hz : z.castSucc = i
    · have h1 : i.succ.succAbove z.castSucc = i.castSucc := by
        rw [← hz, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ)]
      have h2 : (i.succAbove z).castSucc = i.succ := by
        rw [← hz, Fin.succAbove_of_le_castSucc _ _ le_rfl, Fin.succ_castSucc]
      rw [h1, ← h0, h2, mul_sub, hc, sub_self]
    · rw [succ_succAbove_castSucc i z hz, h0, sub_self, mul_zero]
  have := h ht
  rwa [Ideal.mem_comap, LinearMap.mem_ker, LinearMap.mul_apply'] at this

/-- For an element `c` that does not tell the slots `i` and `i + 1` apart: the additive map from
the quotient for the word without its `i`-th letter that inserts an empty slot `i + 1` and
multiplies by `c`. -/
noncomputable def insertMulHom (c : Glued s x)
    (hc : ∀ r, c * slotHom s x i.castSucc r = c * slotHom s x i.succ r) :
    Glued s (x ∘ i.succAbove) →+ Glued s x :=
  (Ideal.Quotient.mk (relIdeal s (x ∘ i.succAbove))).toAddMonoidHom.liftOfSurjective
    Ideal.Quotient.mk_surjective
    ⟨(AddMonoidHom.mulLeft c).comp (insertHom s x i).toAddMonoidHom, fun t ht => by
      have ht' : t ∈ relIdeal s (x ∘ i.succAbove) := Ideal.Quotient.eq_zero_iff_mem.mp ht
      exact mul_insertHom_eq_zero hc ht'⟩

theorem insertMulHom_mk (c : Glued s x)
    (hc : ∀ r, c * slotHom s x i.castSucc r = c * slotHom s x i.succ r) (t : Power R (m + 1)) :
    insertMulHom s x i c hc (Ideal.Quotient.mk _ t) = c * insertHom s x i t :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv _) ⟨_, _⟩ t

/-- Merging the slots `i` and `i + 1` and then inserting an empty slot `i + 1` and multiplying by
`c` is multiplication by `c`. -/
theorem insertMulHom_mergeHom (c : Glued s x)
    (hc : ∀ r, c * slotHom s x i.castSucc r = c * slotHom s x i.succ r) (y : Glued s x) :
    insertMulHom s x i c hc (mergeHom s x i y) = c * y := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [mergeHom_mk, insertMulHom_mk]
  refine mul_ringHom_eq c (f := (insertHom s x i).comp (mapSlots i.predAbove))
    (g := Ideal.Quotient.mk (relIdeal s x)) (fun k r => ?_) t
  rw [RingHom.comp_apply, mapSlots_single, insertHom_single, mk_single]
  by_cases hk : k = i.succ
  · rw [hk, Fin.predAbove_succ_self, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ),
      hc]
  · rw [Fin.succ_succAbove_predAbove hk]

/-- Inserting an empty slot `i + 1` and multiplying by `c`, on a product of elements of the
tensor squares of the letters. -/
theorem insertMulHom_prod_factorHom (c : Glued s x)
    (hc : ∀ r, c * slotHom s x i.castSucc r = c * slotHom s x i.succ r)
    (b : ∀ z : Fin m, R ⊗[RingHom.eqLocus (s (x (i.succAbove z))) (RingHom.id R)] R) :
    insertMulHom s x i c hc (∏ z, factorHom s (x ∘ i.succAbove) z (b z)) =
      c * ∏ z, factorHom s x (i.succAbove z) (b z) := by
  have h : ∏ z, factorHom s (x ∘ i.succAbove) z (b z) =
      mergeHom s x i (∏ z, factorHom s x (i.succAbove z) (b z)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun z _ => (mergeHom_factorHom_succAbove s x i z _).symm
  rw [h, insertMulHom_mergeHom]

theorem mergeHom_prod_factorHom
    (b : ∀ j : Fin (m + 1), R ⊗[RingHom.eqLocus (s (x j)) (RingHom.id R)] R) :
    mergeHom s x i (∏ j, factorHom s x j (b j)) =
      slotHom s (x ∘ i.succAbove) i (FixedTensor.mulHom (s (x i)) (b i)) *
        ∏ z, factorHom s (x ∘ i.succAbove) z (b (i.succAbove z)) := by
  rw [map_prod, Fin.prod_univ_succAbove _ i, mergeHom_factorHom_self]
  exact congrArg _ (Finset.prod_congr rfl fun z _ => mergeHom_factorHom_succAbove s x i z _)

theorem prod_factorHom_insertNth (c : R ⊗[RingHom.eqLocus (s (x i)) (RingHom.id R)] R)
    (b : ∀ z : Fin m, R ⊗[RingHom.eqLocus (s (x (i.succAbove z))) (RingHom.id R)] R) :
    ∏ j, factorHom s x j (i.insertNth
        (α := fun j => R ⊗[RingHom.eqLocus (s (x j)) (RingHom.id R)] R) c b j) =
      factorHom s x i c * ∏ z, factorHom s x (i.succAbove z) (b z) := by
  rw [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]

theorem insertMulHom_slotHom_zero_mul (c : Glued s x)
    (hc : ∀ r, c * slotHom s x i.castSucc r = c * slotHom s x i.succ r) (r : R)
    (y : Glued s (x ∘ i.succAbove)) :
    insertMulHom s x i c hc (slotHom s (x ∘ i.succAbove) 0 r * y) =
      slotHom s x 0 r * insertMulHom s x i c hc y := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← mk_single, ← map_mul, insertMulHom_mk, insertMulHom_mk, map_mul, insertHom_single,
    Fin.succ_succAbove_zero]
  ring

theorem insertMulHom_mul_slotHom_last (c : Glued s x)
    (hc : ∀ r, c * slotHom s x i.castSucc r = c * slotHom s x i.succ r) (r : R)
    (y : Glued s (x ∘ i.succAbove)) :
    insertMulHom s x i c hc (y * slotHom s (x ∘ i.succAbove) (Fin.last m) r) =
      insertMulHom s x i c hc y * slotHom s x (Fin.last (m + 1)) r := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← mk_single, ← map_mul, insertMulHom_mk, insertMulHom_mk, map_mul, insertHom_single]
  by_cases hi : i = Fin.last m
  · have h1 : i.succ.succAbove (Fin.last m) = i.castSucc := by
      rw [hi, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ)]
    have h2 : Fin.last (m + 1) = i.succ := by rw [hi, Fin.succ_last]
    rw [h1, h2, mul_left_comm, hc]
    ring
  · have h1 : i.succ.succAbove (Fin.last m) = Fin.last (m + 1) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by
        have := Fin.lt_last_iff_ne_last.mpr hi
        simp [Fin.le_def, Fin.lt_def] at *; omega), Fin.succ_last]
    rw [h1]
    ring

/-- Merging the slots `i` and `i + 1` of a product of elements put in the slots. -/
theorem mergeHom_prod_slotHom (r : Fin (m + 2) → R) :
    mergeHom s x i (∏ k, slotHom s x k (r k)) =
      slotHom s (x ∘ i.succAbove) i (r i.succ) *
        ∏ k, slotHom s (x ∘ i.succAbove) k (r (i.succ.succAbove k)) := by
  rw [map_prod, Fin.prod_univ_succAbove _ i.succ, mergeHom_slotHom, Fin.predAbove_succ_self]
  simp only [mergeHom_slotHom, predAbove_succ_succAbove]

/-- Inserting an empty slot `i + 1` and multiplying by `c`, on a product of elements put in the
slots. -/
theorem insertMulHom_prod_slotHom (c : Glued s x)
    (hc : ∀ r, c * slotHom s x i.castSucc r = c * slotHom s x i.succ r) (r : Fin (m + 1) → R) :
    insertMulHom s x i c hc (∏ k, slotHom s (x ∘ i.succAbove) k (r k)) =
      c * ∏ k, slotHom s x (i.succ.succAbove k) (r k) := by
  have h : ∏ k, slotHom s (x ∘ i.succAbove) k (r k) =
      Ideal.Quotient.mk (relIdeal s (x ∘ i.succAbove)) (∏ k, single (m + 1) k (r k)) := by
    rw [map_prod]
    rfl
  rw [h, insertMulHom_mk, map_prod]
  simp only [insertHom_single]

end Letter

end SlotTensor
