import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.SlotSlide

/-!
# Free slots leave a unimodular block

When the strands of a block beyond the overlap have a unimodular linking matrix, free slots slide
over them until they cross none of them, and are then pushed off them: up to units the value is
that of a pure braid of the slots beside those strands alone.

## Main definitions

* `Canon.BraidGroup.markedLoops`: the subgroup of the loops of the first slots.

## Main results

* `Canon.BraidGroup.SurgeryValuation.IsSlotFree.exists_split`: the splitting.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n r : ℕ} {κ : Type*}

/-- A braid on later positions crosses the labels there as itself. -/
theorem crossingCount_shift {l N : ℕ} (h : r + l ≤ N) (g : BraidGroup l) (f : Fin N → κ)
    (z : Sym2 κ) :
    crossingCount (shift r h g) f z = crossingCount g (f ∘ shiftPlace r h) z := by
  have h1 : ∀ {n : ℕ} (f : Fin n → κ), crossingCount (1 : BraidGroup n) f z = 0 := fun f => by
    rw [← ofWord_nil, crossingCount_ofWord]
    rfl
  have hσ : ∀ {n : ℕ} (j : Fin (n - 1)) (o : Bool) (f : Fin n → κ),
      crossingCount (cond o (σ j) (σ j)⁻¹) f z =
        (if o then (1 : ℤ) else -1) * pairIndicator z (f (left j)) (f (right j)) := fun j o f => by
    rw [show cond o (σ j) (σ j)⁻¹ = ofWord [(j, o)] by simp [ofWord], crossingCount_ofWord]
    simp [BraidWord.crossingLabelSum]
  have hplace : ∀ (x : BraidGroup l) (f : Fin N → κ),
      (f ∘ toPerm (shift r h x)) ∘ shiftPlace r h = (f ∘ shiftPlace r h) ∘ toPerm x := fun x f =>
    funext fun p => by
      simp only [Function.comp_apply, toPerm_shift, Equiv.Perm.viaEmbedding_apply]
  have hgen : ∀ (j : Fin (l - 1)) (o : Bool) (f : Fin N → κ),
      crossingCount (shift r h (cond o (σ j) (σ j)⁻¹)) f z =
        crossingCount (cond o (σ j) (σ j)⁻¹) (f ∘ shiftPlace r h) z := fun j o f => by
    rw [Bool.apply_cond (shift r h), map_inv, shift_σ, hσ, hσ]
    congr 3
  induction g using induction_on generalizing f with
  | one => rw [map_one, h1, h1]
  | σ_mul j g ih =>
    rw [map_mul, crossingCount_mul, crossingCount_mul, ih, hplace]
    congr 1
    exact hgen j true f
  | inv_σ_mul j g ih =>
    rw [map_mul, crossingCount_mul, crossingCount_mul, ih, hplace]
    congr 1
    exact hgen j false f

/-- The subgroup that the loops of the slots before position `r` generate. -/
def markedLoops (r n : ℕ) : Subgroup (BraidGroup (n + 1)) :=
  Subgroup.closure {x | ∃ i : Fin (n + 1), (i : ℕ) < r ∧ ∃ z, strandLoop i z = x}

theorem toPerm_eq_one_of_mem_markedLoops {q : BraidGroup (n + 1)} (hq : q ∈ markedLoops r n) :
    toPerm q = 1 := by
  induction hq using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, -, z, rfl⟩ := hx; exact toPerm_strandLoop i z
  | one => exact map_one _
  | mul a b _ _ ha hb => rw [map_mul, ha, hb, one_mul]
  | inv a _ ha => rw [map_inv, ha, inv_one]

/-- Pure braids normalise the loops of the first slots. -/
theorem conj_mem_markedLoops {b : BraidGroup (n + 1)} (hb : toPerm b = 1)
    {q : BraidGroup (n + 1)} (hq : q ∈ markedLoops r n) : b * q * b⁻¹ ∈ markedLoops r n := by
  induction hq using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, z, rfl⟩ := hx
    obtain ⟨z', hz', -⟩ := conj_strandLoop i hb z
    exact Subgroup.subset_closure ⟨i, hi, z', hz'.symm⟩
  | one => simp
  | mul a c _ _ ha hc =>
    rw [show b * (a * c) * b⁻¹ = b * a * b⁻¹ * (b * c * b⁻¹) by group]
    exact mul_mem ha hc
  | inv a _ ha =>
    rw [show b * a⁻¹ * b⁻¹ = (b * a * b⁻¹)⁻¹ by group]
    exact inv_mem ha

/-- A strand loop of a first slot around first slots is a pure braid of these slots. -/
theorem exists_inclusion_eq_strandLoop (h : r ≤ n + 1) (i : Fin (n + 1)) (hi : (i : ℕ) < r)
    (b : Fin n) (hb : (i.succAbove b : ℕ) < r) :
    ∃ Q : BraidGroup r, toPerm Q = 1 ∧ inclusion h Q = strandLoop i (FreeGroup.of b) := by
  induction n with
  | zero => exact b.elim0
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hr
    · exact ⟨_, toPerm_strandLoop i _, inclusion_le_refl _ _⟩
    · obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 1), i = i'.castSucc := ⟨⟨i, by omega⟩, rfl⟩
      have hbn : (b : ℕ) < n := by
        rcases lt_or_ge (b.castSucc : Fin (n + 2)) i.castSucc with hlt | hge
        · have : (b : ℕ) < (i : ℕ) := hlt
          omega
        · rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.val_succ] at hb
          omega
      obtain ⟨b, rfl⟩ : ∃ b' : Fin n, b = b'.castSucc := ⟨⟨b, hbn⟩, rfl⟩
      obtain ⟨Q, hQ, hQ'⟩ := ih (Nat.le_of_lt_succ hr) i hi b (by
        rw [Fin.castSucc_succAbove_castSucc] at hb
        simpa using hb)
      refine ⟨Q, hQ, ?_⟩
      rw [← FreeGroup.map.of (f := Fin.castSucc), strandLoop_castSucc, ← hQ', inclusion_inclusion]

namespace SurgeryValuation.IsSlotFree

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] {V : SurgeryValuation K Q} {m : ℕ}
  {R : BraidGroup (m + r)} {ψ : Fin m → ℤ}

variable (hE : V.IsSlotFree R ψ)

include hE

open scoped IsMulCommutative in
/-- Loops of the first slots that cross none of the later strands become a pure braid of the first
slots, up to units. -/
theorem exists_inclusion (h : r ≤ n + 1) {q : BraidGroup (n + 1)} (hq : q ∈ markedLoops r n)
    (hc : ∀ p p' : Fin (n + 1), (p : ℕ) < r → r ≤ (p' : ℕ) → crossingCount q id s(p, p') = 0)
    {b : BraidGroup (n + 1)} (hb : toPerm b = 1) (φ : Fin (n + 1) → ℤ) :
    ∃ x : BraidGroup r, toPerm x = 1 ∧
      Associated (V.blockVal R ψ h (q * b) φ) (V.blockVal R ψ h (inclusion h x * b) φ) := by
  classical
  -- the pure braids that change values by units wherever they stand
  let N : Subgroup (pureBraidGroup (n + 1)) :=
    { carrier := {x | ∀ (a c : pureBraidGroup (n + 1)) (φ : Fin (n + 1) → ℤ),
        Associated (V.blockVal R ψ h (a * x * c) φ) (V.blockVal R ψ h (a * c) φ)}
      one_mem' := fun a c φ => by simp
      mul_mem' := fun {x y} hx hy a c φ => by
        have h1 := hy (a * x) c φ
        simp only [Subgroup.coe_mul] at h1
        have h2 := hx a c φ
        simp only [Subgroup.coe_mul, ← mul_assoc] at h1 h2 ⊢
        exact h1.trans h2
      inv_mem' := fun {x} hx a c φ => by
        have h1 := hx (a * x⁻¹) c φ
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right] at h1
        simpa [mul_assoc] using h1.symm }
  have : N.Normal := ⟨fun x hx g a c φ => by
    have h1 := hx (a * g) (g⁻¹ * c) φ
    simpa [mul_assoc] using h1⟩
  let π := QuotientGroup.mk' N
  have hπ : ∀ {x y : pureBraidGroup (n + 1)}, π x = π y → ∀ (c : pureBraidGroup (n + 1)) φ,
      Associated (V.blockVal R ψ h (x * c) φ) (V.blockVal R ψ h (y * c) φ) := by
    intro x y hxy c φ
    have h1 := (QuotientGroup.eq.1 hxy.symm : y⁻¹ * x ∈ N) y c φ
    simpa using h1
  let L (i : Fin (n + 1)) : FreeGroup (Fin n) →* pureBraidGroup (n + 1) :=
    (strandLoop i).codRestrict (pureBraidGroup (n + 1))
      fun z => MonoidHom.mem_ker.2 (toPerm_strandLoop i z)
  have hL : ∀ i z, (L i z : BraidGroup (n + 1)) = strandLoop i z := fun _ _ => rfl
  have hker : ∀ i : Fin (n + 1), (i : ℕ) < r → ∀ z, loopExponent z = 1 → L i z ∈ N := by
    intro i hi z hz a c φ
    obtain ⟨z', hz', he'⟩ := conj_strandLoop i (b := (c : BraidGroup (n + 1))⁻¹)
      (by rw [map_inv, show toPerm (c : BraidGroup (n + 1)) = 1 from c.2, inv_one]) z
    have h1 := hE h i hi ((a : BraidGroup (n + 1)) * c)
      (by rw [map_mul, show toPerm (a : BraidGroup (n + 1)) = 1 from a.2,
        show toPerm (c : BraidGroup (n + 1)) = 1 from c.2, one_mul]) z' (he'.trans hz) φ
    rw [← hz', inv_inv] at h1
    convert h1 using 2
    simp [hL, mul_assoc]
  have hexp : ∀ i : Fin (n + 1), (i : ℕ) < r → ∀ z z', loopExponent z = loopExponent z' →
      π (L i z) = π (L i z') := fun i hi z z' he => by
    refine QuotientGroup.eq.2 ?_
    rw [← map_inv, ← map_mul]
    exact hker i hi _ (by rw [map_mul, map_inv, he, inv_mul_cancel])
  have hcen : ∀ i : Fin (n + 1), (i : ℕ) < r → ∀ z, π (L i z) ∈ Subgroup.center _ := by
    refine fun i hi z => Subgroup.mem_center_iff.2 fun y => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨z', hz', he'⟩ :=
      conj_strandLoop i (b := (y : BraidGroup (n + 1))) (MonoidHom.mem_ker.1 y.2) z
    have : y * L i z * y⁻¹ = L i z' := Subtype.ext (by simpa [hL] using hz')
    rw [← mul_inv_eq_iff_eq_mul, ← map_mul, ← map_inv, ← map_mul, this]
    exact hexp i hi z' z he'
  let γ : {i : Fin (n + 1) // (i : ℕ) < r} × Fin n → Subgroup.center _ := fun p =>
    ⟨π (L p.1 (FreeGroup.of p.2)), hcen p.1 p.1.2 _⟩
  let C (c : {i : Fin (n + 1) // (i : ℕ) < r} × Fin n → ℤ) : Subgroup.center _ :=
    ∏ p, γ p ^ c p
  let I : pureBraidGroup r →* pureBraidGroup (n + 1) :=
    ((inclusion h).comp (pureBraidGroup r).subtype).codRestrict _
      fun x => MonoidHom.mem_ker.2 (toPerm_inclusion h x (MonoidHom.mem_ker.1 x.2))
  -- the crossings with the later strands decide the class
  let P : BraidGroup (n + 1) → Prop := fun q => ∃ (hq : toPerm q = 1) (x : pureBraidGroup r)
    (c : {i : Fin (n + 1) // (i : ℕ) < r} × Fin n → ℤ),
    (∀ p, (p.1.1.succAbove p.2 : ℕ) < r → c p = 0) ∧
    (∀ p, r ≤ (p.1.1.succAbove p.2 : ℕ) →
      crossingCount q id s(p.1.1, p.1.1.succAbove p.2) = 2 * c p) ∧
    π ⟨q, MonoidHom.mem_ker.2 hq⟩ = π (I x) * C c
  have hC : ∀ c c', C (c + c') = C c * C c' := fun c c' => by
    simp [C, zpow_add, Finset.prod_mul_distrib]
  suffices key : P q by
    obtain ⟨hqp, x, c, hc0, hcount, hπq⟩ := key
    obtain rfl : c = 0 := funext fun p => by
      rcases lt_or_ge (p.1.1.succAbove p.2 : ℕ) r with hp | hp
      · exact hc0 p hp
      · have := hcount p hp
        rw [hc _ _ p.1.2 hp] at this
        simp only [Pi.zero_apply]
        omega
    rw [show C 0 = 1 by simp [C], OneMemClass.coe_one, mul_one] at hπq
    exact ⟨x, MonoidHom.mem_ker.1 x.2, hπ hπq ⟨b, MonoidHom.mem_ker.2 hb⟩ φ⟩
  clear hc
  induction hq using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, z, rfl⟩ := hy
    set e := (loopExponent z).toAdd with he
    -- the marked part is a braid of the first slots
    let X : Subgroup (BraidGroup (n + 1)) := (pureBraidGroup r).map (inclusion h)
    have hX : strandLoop i (loopWord fun b => if (i.succAbove b : ℕ) < r then e b else 0) ∈ X := by
      rw [loopWord, map_list_prod, List.map_ofFn]
      refine Subgroup.list_prod_mem _ fun y hy => ?_
      obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hy
      simp only [Function.comp_apply, map_zpow]
      by_cases hb : (i.succAbove b : ℕ) < r
      · obtain ⟨Q, hQ, hQ'⟩ := exists_inclusion_eq_strandLoop h i hi b hb
        rw [← hQ']
        exact Subgroup.zpow_mem _ (Subgroup.mem_map_of_mem _ (MonoidHom.mem_ker.2 hQ)) _
      · simp [hb]
    obtain ⟨x, hx, hx'⟩ := hX
    set c : {i : Fin (n + 1) // (i : ℕ) < r} × Fin n → ℤ := fun p =>
      if p.1.1 = i ∧ r ≤ (i.succAbove p.2 : ℕ) then e p.2 else 0 with hcdef
    refine ⟨toPerm_strandLoop i z, ⟨x, hx⟩, c, fun p hp => ?_, fun p hp => ?_, ?_⟩
    · rw [hcdef]
      refine if_neg fun hh => ?_
      rw [← hh.1] at hh
      omega
    · by_cases hpi : p.1.1 = i
      · rw [hpi, (crossingCount_strandLoop i z).1, hcdef]
        rw [hpi] at hp
        simp only [hpi, hp, and_self, if_true]
        rfl
      · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hpi
        obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (show p.1.1.succAbove p.2 ≠ i from fun e => by
          rw [e] at hp; omega)
        rw [hcdef]
        simp only [hpi, false_and, if_false, mul_zero]
        rw [← ha', ← ha, (crossingCount_strandLoop i z).2]
    · have hCc : (C c : pureBraidGroup (n + 1) ⧸ N) =
          π (L i (loopWord fun b => if r ≤ (i.succAbove b : ℕ) then e b else 0)) := by
        let κ : FreeGroup (Fin n) →* Subgroup.center (pureBraidGroup (n + 1) ⧸ N) :=
          (π.comp (L i)).codRestrict _ (hcen i hi)
        have hκ : κ (loopWord fun b => if r ≤ (i.succAbove b : ℕ) then e b else 0) = C c := by
          change _ = ∏ p, γ p ^ c p
          rw [loopWord, map_list_prod, List.map_ofFn, List.prod_ofFn, Fintype.prod_prod_type,
            Finset.prod_eq_single ⟨i, hi⟩ (fun p _ hp => Finset.prod_eq_one fun b _ => by
              rw [show c (p, b) = 0 from if_neg fun hh => hp (Subtype.ext hh.1), zpow_zero])
              (by simp)]
          refine Finset.prod_congr rfl fun b _ => ?_
          rw [show c (⟨i, hi⟩, b) = if r ≤ (i.succAbove b : ℕ) then e b else 0 by
            simp [hcdef], Function.comp_apply, map_zpow]
          rfl
        rw [← hκ]
        rfl
      have e₁ : I ⟨x, hx⟩ =
          L i (loopWord fun b => if (i.succAbove b : ℕ) < r then e b else 0) := Subtype.ext hx'
      rw [hCc, e₁, ← map_mul, ← map_mul]
      refine hexp i hi z _ (Multiplicative.toAdd.injective ?_)
      rw [map_mul, toAdd_mul, loopExponent_loopWord, loopExponent_loopWord, ← he]
      funext b
      by_cases hb : (i.succAbove b : ℕ) < r <;> simp [hb, not_le.2, not_lt.1]
  | one =>
    refine ⟨map_one _, 1, 0, fun p _ => rfl, fun p _ => ?_, ?_⟩
    · rw [← ofWord_nil, crossingCount_ofWord]
      rfl
    · rw [map_one I, show C 0 = 1 by simp [C], OneMemClass.coe_one, mul_one]
      rfl
  | mul y y' _ _ hy hy' =>
    obtain ⟨hyp, x, c, hc0, hcount, hcl⟩ := hy
    obtain ⟨hyp', x', c', hc0', hcount', hcl'⟩ := hy'
    refine ⟨by rw [map_mul, hyp, hyp', one_mul], x * x', c + c',
      fun p hp => by simp [hc0 p hp, hc0' p hp], fun p hp => ?_, ?_⟩
    · rw [crossingCount_mul_of_pure hyp, hcount p hp, hcount' p hp, Pi.add_apply, mul_add]
    · have hcc := Subgroup.mem_center_iff.1 (C c).2
        (π (I x'))
      rw [show (⟨y * y', _⟩ : pureBraidGroup (n + 1)) =
          ⟨y, MonoidHom.mem_ker.2 hyp⟩ * ⟨y', MonoidHom.mem_ker.2 hyp'⟩ from rfl, map_mul, hcl,
        hcl',
        map_mul I, map_mul, hC, Subgroup.coe_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (C c : pureBraidGroup (n + 1) ⧸ N), ← hcc, mul_assoc]
  | inv y _ hy =>
    obtain ⟨hyp, x, c, hc0, hcount, hcl⟩ := hy
    refine ⟨by rw [map_inv, hyp, inv_one], x⁻¹, -c,
      fun p hp => by simp [hc0 p hp], fun p hp => ?_, ?_⟩
    · rw [show (y⁻¹ : BraidGroup (n + 1)) =
        ((⟨y, MonoidHom.mem_ker.2 hyp⟩⁻¹ : pureBraidGroup (n + 1)) : BraidGroup (n + 1)) from rfl,
        crossingCount_coe_inv, hcount p hp, Pi.neg_apply, mul_neg]
    · rw [show (⟨y⁻¹, _⟩ : pureBraidGroup (n + 1)) = ⟨y, MonoidHom.mem_ker.2 hyp⟩⁻¹ from rfl,
        map_inv, hcl, map_inv I, map_inv, show C (-c) = (C c)⁻¹ by simp [C],
        Subgroup.coe_inv, mul_inv_rev]
      exact (Subgroup.mem_center_iff.1 ((C c)⁻¹).2 _).symm

variable (hR : toPerm R = 1)

include hR

/-- The slots are changed by loops until they cross none of the later strands, whose linking
matrix is unimodular. -/
theorem exists_crossingCount_eq_zero {L : ℕ} (hn : r + L = n + 1) {W : BraidGroup (n + 1)}
    (hW : toPerm W = 1) (φ : Fin (n + 1) → ℤ) {A : Matrix (Fin L) (Fin L) ℤ}
    (hd : ∀ j, A j j = φ (shiftPlace r hn.le j))
    (ho : ∀ j j', j ≠ j' →
      2 * A j j' = crossingCount W id s(shiftPlace r hn.le j, shiftPlace r hn.le j'))
    (hA : IsUnit A.det) :
    ∃ k ∈ markedLoops r n, ∃ φ' : Fin (n + 1) → ℤ,
      (∀ p : Fin (n + 1), r ≤ (p : ℕ) → φ' p = φ p) ∧
      Associated (V.blockVal R ψ (by omega) (W * k) φ') (V.blockVal R ψ (by omega) W φ) ∧
      ∀ p p' : Fin (n + 1), (p : ℕ) < r → r ≤ (p' : ℕ) →
        crossingCount (W * k) id s(p, p') = 0 := by
  classical
  suffices key : ∀ d ≤ r, ∃ k ∈ markedLoops r n, ∃ φ' : Fin (n + 1) → ℤ,
      (∀ p : Fin (n + 1), r ≤ (p : ℕ) → φ' p = φ p) ∧
      Associated (V.blockVal R ψ (by omega) (W * k) φ') (V.blockVal R ψ (by omega) W φ) ∧
      (∀ p p' : Fin (n + 1), r ≤ (p : ℕ) → r ≤ (p' : ℕ) → crossingCount k id s(p, p') = 0) ∧
      ∀ p p' : Fin (n + 1), (p : ℕ) < d → r ≤ (p' : ℕ) →
        crossingCount (W * k) id s(p, p') = 0 by
    obtain ⟨k, hk, φ', h1, h2, -, h3⟩ := key r le_rfl
    exact ⟨k, hk, φ', h1, h2, h3⟩
  intro d
  induction d with
  | zero =>
    refine fun _ => ⟨1, one_mem _, φ, fun _ _ => rfl, by rw [mul_one], fun p p' _ _ => ?_,
      fun p _ hp => absurd hp (Nat.not_lt_zero _)⟩
    rw [← ofWord_nil, crossingCount_ofWord]
    rfl
  | succ d ih =>
    intro hd'
    obtain ⟨k, hk, φ', hφ', hass, hk0, hclear⟩ := ih (Nat.le_of_succ_le hd')
    have hkp := toPerm_eq_one_of_mem_markedLoops hk
    have hWk : toPerm (W * k) = 1 := by rw [map_mul, hW, hkp, one_mul]
    set i : Fin (n + 1) := ⟨d, by omega⟩
    set pos := shiftPlace r hn.le
    have hpos : ∀ j : Fin L, r ≤ (pos j : ℕ) := fun j => by simp [pos]
    choose a ha using fun j : Fin L => Fin.exists_succAbove_eq (show pos j ≠ i from fun e => by
      have := hpos j; rw [e] at this; simp [i] at this; omega)
    have hainj : Function.Injective a := fun j j' e => pos.injective (by rw [← ha, ← ha, e])
    have hrange : ∀ b : Fin n, r ≤ (i.succAbove b : ℕ) → ∃ j, a j = b := fun b hb =>
      ⟨⟨(i.succAbove b : ℕ) - r, by omega⟩, Fin.succAbove_right_injective
        ((ha _).trans (Fin.ext (by simp [pos]; omega)))⟩
    obtain ⟨N, hN, -⟩ := ofMul_of_eq_sum ⟨W * k, MonoidHom.mem_ker.2 hWk⟩
    set l : Fin L → ℤ := fun j => N s(i, pos j) with hl
    set y : Fin n → ℤ := fun b => if hb : r ≤ (i.succAbove b : ℕ) then
      -Matrix.vecMul l A⁻¹ ⟨(i.succAbove b : ℕ) - r, by omega⟩ else 0 with hy
    obtain ⟨z, v, hz, hza⟩ := hE.exists_slides hR (by omega : r ≤ n + 1) i (by simp [i]; omega) y
      (fun b hb => by by_contra hne; exact hb (dif_neg hne)) hWk φ'
    refine ⟨k * strandLoop i z, mul_mem hk (Subgroup.subset_closure
        ⟨i, by simp [i]; omega, z, rfl⟩), Function.update φ' i v, fun p hp => ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (fun e => by rw [e] at hp; simp [i] at hp; omega), hφ' p hp]
    · rw [← mul_assoc]
      exact hza.trans hass
    · intro p p' hp hp'
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (show p ≠ i from fun e => by
        rw [e] at hp; simp [i] at hp; omega)
      obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (show p' ≠ i from fun e => by
        rw [e] at hp'; simp [i] at hp'; omega)
      rw [crossingCount_mul_of_pure hkp, hk0 p p' hp hp', ← hb, ← hb',
        (crossingCount_strandLoop i z).2, add_zero]
    · intro p p' hp hp'
      obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (show p' ≠ i from fun e => by
        rw [e] at hp'; simp [i] at hp'; omega)
      rw [← mul_assoc, crossingCount_mul_of_pure hWk]
      rcases eq_or_ne p i with rfl | hpi
      · obtain ⟨j, rfl⟩ := hrange b' (by rw [hb']; exact hp')
        have hsum : ∑ b, y b * (if a j = b then 2 * φ' (i.succAbove b) else
            crossingCount (W * k) id s(i.succAbove b, i.succAbove (a j))) =
              ∑ j', -Matrix.vecMul l A⁻¹ j' * (2 * A j' j) := by
          refine (Fintype.sum_of_injective a hainj _ _ (fun b hb => ?_) fun j' => ?_).symm
          · rw [show y b = 0 from dif_neg fun hr => hb (hrange b hr), zero_mul]
          · congr 1
            · have he : y (a j') = -Matrix.vecMul l A⁻¹
                  ⟨(i.succAbove (a j') : ℕ) - r, by omega⟩ := dif_pos (by rw [ha]; exact hpos j')
              rw [he]
              congr 2
              exact Fin.ext (by simp [ha, pos])
            · rcases eq_or_ne j j' with rfl | hne
              · rw [if_pos rfl, ha, hφ' _ (hpos j), hd]
              · rw [if_neg (hainj.ne hne), ha, ha, crossingCount_mul_of_pure hW,
                  hk0 _ _ (hpos _) (hpos _), add_zero, ho _ _ hne.symm]
        have hsolve : ∑ j', -Matrix.vecMul l A⁻¹ j' * (2 * A j' j) = -(2 * l j) := by
          have := congrFun (Matrix.vecMul_vecMul l A⁻¹ A) j
          rw [Matrix.nonsing_inv_mul A hA, Matrix.vecMul_one] at this
          rw [← this, Matrix.vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j' _ => by ring
        rw [← hb', (crossingCount_strandLoop i z).1, hz, hsum, hsolve, ha,
          show crossingCount (W * k) id s(i, pos j) = 2 * l j from hN _]
        ring
      · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hpi
        have hpd : (p : ℕ) < d := lt_of_le_of_ne (Nat.lt_succ_iff.1 hp)
          fun e => hpi (Fin.ext (by simpa [i] using e))
        rw [hclear p p' hpd hp', ← hb, ← hb', (crossingCount_strandLoop i z).2, add_zero]

/-- Free slots that loop around a block with a unimodular linking matrix are pushed off it: up to
units they become a pure braid of their own, with numbers of their own. -/
theorem exists_split {L : ℕ} (hn : r + L = n + 1) {q : BraidGroup (n + 1)}
    (hq : q ∈ markedLoops r n) {w : BraidGroup L} (hw : toPerm w = 1)
    (hq0 : ∀ p p' : Fin (n + 1), r ≤ (p : ℕ) → r ≤ (p' : ℕ) → crossingCount q id s(p, p') = 0)
    (φ : Fin (n + 1) → ℤ) {A : Matrix (Fin L) (Fin L) ℤ}
    (hd : ∀ j, A j j = φ (shiftPlace r hn.le j))
    (ho : ∀ j j', j ≠ j' → 2 * A j j' = crossingCount w id s(j, j')) (hA : IsUnit A.det) :
    ∃ x : BraidGroup r, toPerm x = 1 ∧ ∃ φ' : Fin (n + 1) → ℤ,
      (∀ p : Fin (n + 1), r ≤ (p : ℕ) → φ' p = φ p) ∧
      Associated (V.blockVal R ψ (by omega) (q * shift r hn.le w) φ)
        (V.blockVal R ψ (by omega) (inclusion (by omega) x * shift r hn.le w) φ') := by
  have hS : toPerm (shift r hn.le w) = 1 :=
    MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup _ (MonoidHom.mem_ker.2 hw))
  have hqp := toPerm_eq_one_of_mem_markedLoops hq
  have hW : toPerm (q * shift r hn.le w) = 1 := by rw [map_mul, hqp, hS, one_mul]
  have hpos : ∀ j : Fin L, r ≤ (shiftPlace r hn.le j : ℕ) := fun j => by simp
  obtain ⟨k, hk, φ', hφ', hass, hclear⟩ := hE.exists_crossingCount_eq_zero hR hn hW φ hd
    (fun j j' hne => by
      rw [crossingCount_mul_of_pure hqp, hq0 _ _ (hpos j) (hpos j'), zero_add,
        crossingCount_shift, ho j j' hne, Function.id_comp]
      exact (crossingCount_comp w id (shiftPlace r hn.le).injective s(j, j')).symm) hA
  -- the loops on the left of the block
  set s := shift r hn.le w
  set q' := q * (s * k * s⁻¹) with hq'
  have hq'm : q' ∈ markedLoops r n := mul_mem hq (conj_mem_markedLoops hS hk)
  have e : q * s * k = q' * s := by rw [hq']; group
  obtain ⟨x, hx, hxa⟩ := hE.exists_inclusion (by omega : r ≤ n + 1) hq'm (fun p p' hp hp' => by
    have h1 := hclear p p' hp hp'
    rw [e, crossingCount_mul_of_pure (toPerm_eq_one_of_mem_markedLoops hq'm), crossingCount_shift,
      Function.id_comp, crossingCount_eq_zero_of_forall_ne w _ (Sym2.mem_mk_left p p')
        (fun j hj => by have := congrArg Fin.val hj; simp at this; omega), add_zero] at h1
    exact h1) hS φ'
  refine ⟨x, hx, φ', hφ', ?_⟩
  rw [e] at hass
  exact hass.symm.trans hxa

end SurgeryValuation.IsSlotFree

end Canon.BraidGroup

end
