import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.PureSeries

/-!
# Borromean insertions in separate slots

A conjugate of the Borromean braid inserted in a braid may be moved to three new strands: three
strands are carried to the right and stabilised there three times. So an alternating sum with `d`
inserted Borromean braids is one with the insertions at a common height in `d` disjoint slots of
three consecutive positions, which commute.

## Main definitions

* `Canon.BraidGroup.boxAt`: the Borromean braid on three consecutive positions.
* `Canon.BraidGroup.slotProduct`: the product of the factors "Borromean braid minus one" over
  consecutive slots.
* `Canon.BraidGroup.slotBrackets`: the images of a braid times such a product.

## Main results

* `Canon.BraidGroup.exists_destabilise`: a letter of the last generator used once is removed.
* `Canon.BraidGroup.exists_slot`: a conjugate of the Borromean braid moves to three new strands.
* `Canon.BraidGroup.insertionBrackets_subset_slotBrackets`
-/

noncomputable section

open scoped commutatorElement
open MonoidAlgebra (of)

namespace Canon.BraidGroup

variable {n N : ℕ}

/-- The Borromean braid on the positions `a`, `a + 1`, `a + 2`. -/
def boxAt (N a : ℕ) : BraidGroup N :=
  ⁅natGen N a ^ 2, natGen N (a + 1) ^ 2⁆

/-- The product of the factors "Borromean braid minus one" in `d` slots from the position `n`
on. -/
def slotProduct (N n d : ℕ) : MonoidAlgebra ℚ (BraidGroup N) :=
  (List.ofFn fun k : Fin d => of ℚ _ (boxAt N (n + 3 * k)) - 1).prod

/-- The alternating sums of the classes of a braid followed by Borromean braids in `d` slots at
the right. -/
def slotBrackets (d : ℕ) : Set (HomologySphereClass →₀ ℚ) :=
  {x | ∃ (n N : ℕ) (φ : Fin N → ℤ) (β : BraidGroup N), N = n + 3 * d ∧
    classMap N φ (of ℚ _ β * slotProduct N n d) = x}

theorem inclusion_boxAt {m M : ℕ} (h : m ≤ M) {a : ℕ} (ha : a + 2 < m) :
    inclusion h (boxAt m a) = boxAt M a := by
  simp [boxAt, map_commutatorElement, inclusion_natGen h (show a < m - 1 by omega),
    inclusion_natGen h (show a + 1 < m - 1 by omega)]

@[simp]
theorem toPerm_boxAt (N a : ℕ) : toPerm (boxAt N a) = 1 := by
  simp [boxAt, map_commutatorElement]

/-- What commutes with both squares commutes with the Borromean braid. -/
theorem commute_boxAt_left {a : ℕ} {g : BraidGroup N} (h₀ : Commute (natGen N a) g)
    (h₁ : Commute (natGen N (a + 1)) g) : Commute (boxAt N a) g := by
  simp only [boxAt, commutatorElement_def]
  exact (((h₀.pow_left 2).mul_left (h₁.pow_left 2)).mul_left (h₀.pow_left 2).inv_left).mul_left
    (h₁.pow_left 2).inv_left

/-! ### Removing strands -/

/-- A braid in which the last generator occurs once has the class of the braid without it, for
suitable framing numbers, which do not depend on the part after that letter. -/
theorem exists_destabilise (φ : Fin (n + 1) → ℤ) (A : BraidGroup (n + 1)) :
    ∃ ψ : Fin (n + 2) → ℤ, ∀ B : BraidGroup (n + 1),
      closureClass (inclusion (Nat.le_succ _) A * natGen (n + 2) n * inclusion (Nat.le_succ _) B) ψ =
        closureClass (A * B) φ := by
  set φ' := φ ∘ toPerm A with hφ'
  refine ⟨Fin.snoc φ' (φ' (Fin.last n)) ∘
    toPerm (inclusion (Nat.le_succ _) A * natGen (n + 2) n)⁻¹, fun B => ?_⟩
  rw [← closureClass_conj (A * B) A φ, show A⁻¹ * (A * B) * A = B * A by group,
    ← closureClass_stabilization (B * A) φ' true, ← closureClass_conj (stabilization _ _ _)
      (inclusion (Nat.le_succ _) A * natGen (n + 2) n)⁻¹]
  have e : stabilization n.succ_pos (B * A) true =
      inclusion (Nat.le_succ _) B * inclusion (Nat.le_succ _) A * natGen (n + 2) n := by
    rw [stabilization, map_mul, natGen_of_lt (show n < n + 2 - 1 by omega)]
    rfl
  rw [e]
  congr 1
  group

/-- The grid in which three consecutive strands pass the next three. -/
def tripleGrid (N a : ℕ) : BraidGroup N :=
  natGen N (a + 2) * natGen N (a + 3) * natGen N (a + 4) *
    (natGen N (a + 1) * natGen N (a + 2) * natGen N (a + 3)) *
      (natGen N a * natGen N (a + 1) * natGen N (a + 2))

/-- The full twist of three consecutive strands. -/
def tripleTwist (N a : ℕ) : BraidGroup N :=
  natGen N (a + 1) * natGen N (a + 1) * natGen N a * natGen N (a + 1) * natGen N (a + 1) *
    natGen N a

theorem tripleGrid_conj {a : ℕ} (h : a + 5 < N) :
    natGen N (a + 3) * tripleGrid N a = tripleGrid N a * natGen N a ∧
      natGen N (a + 4) * tripleGrid N a = tripleGrid N a * natGen N (a + 1) := by
  obtain ⟨p₀, q₀⟩ := conj_natGen_mul_mul (n := N) a (by omega)
  obtain ⟨p₁, q₁⟩ := conj_natGen_mul_mul (n := N) (a + 1) (by omega)
  obtain ⟨p₂, q₂⟩ := conj_natGen_mul_mul (n := N) (a + 2) (by omega)
  simp only [mul_inv_eq_iff_eq_mul, show a + 1 + 1 = a + 2 by omega, show a + 1 + 2 = a + 3 by omega,
    show a + 2 + 2 = a + 4 by omega] at p₀ q₀ p₁ q₁ p₂ q₂
  unfold tripleGrid
  set P := natGen N (a + 2) * natGen N (a + 3) * natGen N (a + 4)
  set Q := natGen N (a + 1) * natGen N (a + 2) * natGen N (a + 3)
  set R := natGen N a * natGen N (a + 1) * natGen N (a + 2)
  have key : ∀ {u v w z : BraidGroup N}, P * v = u * P → Q * w = v * Q → R * z = w * R →
      u * (P * Q * R) = P * Q * R * z := fun {u v w z} hP hQ hR =>
    calc u * (P * Q * R) = u * P * Q * R := by simp only [mul_assoc]
      _ = P * (v * Q) * R := by rw [← hP]; simp only [mul_assoc]
      _ = P * Q * (w * R) := by rw [← hQ]; simp only [mul_assoc]
      _ = P * Q * R * z := by rw [← hR]; simp only [mul_assoc]
  exact ⟨key p₂ p₁ p₀, key q₂ q₁ q₀⟩

theorem commute_inclusion_boxAt (a : ℕ) (g : BraidGroup (a + 3)) :
    Commute (boxAt (a + 6) (a + 3)) (inclusion (show a + 3 ≤ a + 6 by omega) g) := by
  induction g using induction_on with
  | one => simp
  | σ_mul i β h =>
    rw [map_mul, inclusion_σ, ← natGen_of_lt (n := a + 6) (i := i) (by omega)]
    refine Commute.mul_right ?_ h
    exact commute_boxAt_left (commute_natGen (by omega)) (commute_natGen (by omega))
  | inv_σ_mul i β h =>
    rw [map_mul, map_inv, inclusion_σ, ← natGen_of_lt (n := a + 6) (i := i) (by omega)]
    refine Commute.mul_right (Commute.inv_right ?_) h
    exact commute_boxAt_left (commute_natGen (by omega)) (commute_natGen (by omega))

theorem commute_tripleTwist_boxAt (a : ℕ) :
    Commute (tripleTwist (a + 3) a) (boxAt (a + 3) a) := by
  have h := natGen_braid (n := a + 3) (i := a) (by omega)
  set x := natGen (a + 3) a
  set y := natGen (a + 3) (a + 1)
  set D := x * y * x with hD
  have hT : tripleTwist (a + 3) a = D * D := by
    calc y * y * x * y * y * x = y * (y * x * y) * y * x := by group
      _ = y * D * y * x := by rw [← h]
      _ = y * x * y * (x * y * x) := by simp only [hD]; group
      _ = D * D := by rw [← h]
  have hx : x * D = D * y :=
    calc x * D = x * (y * x * y) := by rw [h]
      _ = D * y := by simp only [hD, mul_assoc]
  have hy : y * D = D * x :=
    calc y * D = y * x * y * x := by simp only [hD, mul_assoc]
      _ = D * x := by rw [h]
  rw [hT]
  refine (commute_boxAt_left ?_ ?_).symm
  · show x * (D * D) = D * D * x
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  · show y * (D * D) = D * D * y
    rw [← mul_assoc, hy, mul_assoc, hx, ← mul_assoc]

/-- The grid followed by a braid on the old strands has the class of that braid followed by the
full twist of the last three old strands. -/
theorem exists_closureClass_tripleGrid (a : ℕ) (φ : Fin (a + 3) → ℤ) :
    ∃ ψ : Fin (a + 6) → ℤ, ∀ γ : BraidGroup (a + 3),
      closureClass (tripleGrid (a + 6) a * inclusion (by omega) γ) ψ =
        closureClass (tripleTwist (a + 3) a * γ) φ := by
  set g : ∀ N, ℕ → BraidGroup N := fun N i => natGen N (a + i)
  obtain ⟨ψ₁, h₁⟩ := exists_destabilise (n := a + 2) φ (g _ 1 * g _ 1 * g _ 0 * g _ 1)
  obtain ⟨ψ₂, h₂⟩ := exists_destabilise (n := a + 3) ψ₁ (g _ 2 * g _ 1 * g _ 2)
  obtain ⟨ψ₃, h₃⟩ := exists_destabilise (n := a + 4) ψ₂ (g _ 2 * g _ 3)
  refine ⟨ψ₃, fun γ => ?_⟩
  have inc : ∀ {m M : ℕ} (h : m ≤ M) {i : ℕ}, a + i < m - 1 → inclusion h (g m i) = g M i :=
    fun h _ hi => inclusion_natGen h hi
  have br : ∀ {M i : ℕ}, a + i + 2 < M → g M i * g M (i + 1) * g M i =
      g M (i + 1) * g M i * g M (i + 1) := fun {M i} h => natGen_braid h
  have cm : ∀ {M i j : ℕ}, i + 2 ≤ j → g M i * g M j = g M j * g M i := fun {M i j} h =>
    (commute_natGen (Or.inl (by omega))).eq
  calc closureClass (tripleGrid (a + 6) a * inclusion (by omega) γ) ψ₃
      = closureClass (inclusion (Nat.le_succ _) (g _ 2 * g _ 3) * g (a + 6) 4 *
          inclusion (Nat.le_succ _) (g _ 1 * g _ 2 * g _ 3 * (g _ 0 * g _ 1 * g _ 2) *
            inclusion (by omega) γ)) ψ₃ := by
        simp (discharger := omega) only [map_mul, inclusion_inclusion, inc]
        simp [tripleGrid, g, mul_assoc]
    _ = closureClass (inclusion (Nat.le_succ _) (g _ 2 * g _ 1 * g _ 2) * g (a + 5) 3 *
          inclusion (Nat.le_succ _) (g _ 2 * (g _ 0 * g _ 1 * g _ 2) *
            inclusion (by omega) γ)) ψ₂ := by
        rw [show g (a + 6) 4 = natGen (a + 4 + 2) (a + 4) from rfl, h₃]
        simp (discharger := omega) only [map_mul, inclusion_inclusion, inc]
        congr 1
        simp only [← mul_assoc]
        rw [mul_assoc (g _ 2) (g _ 3) (g _ 1), ← cm (show 1 + 2 ≤ 3 by omega), ← mul_assoc,
          mul_assoc (g _ 2 * g _ 1) (g _ 3) (g _ 2), mul_assoc (g _ 2 * g _ 1) _ (g _ 3),
          ← br (show a + 2 + 2 < a + 5 by omega), ← mul_assoc, ← mul_assoc]
    _ = closureClass (inclusion (Nat.le_succ _) (g _ 1 * g _ 1 * g _ 0 * g _ 1) * g (a + 4) 2 *
          inclusion (Nat.le_succ _) (g _ 1 * g _ 0 * γ)) ψ₁ := by
        rw [show g (a + 5) 3 = natGen (a + 3 + 2) (a + 3) from rfl, h₂]
        simp (discharger := omega) only [map_mul, inc]
        congr 1
        set x := g (a + 3 + 1) 0
        set y := g (a + 3 + 1) 1
        set z := g (a + 3 + 1) 2
        have hxy : x * y * x = y * x * y := br (by omega)
        have hyz : y * z * y = z * y * z := br (by omega)
        have hxz : x * z = z * x := cm le_rfl
        generalize inclusion (show a + 3 ≤ a + 3 + 1 by omega) γ = G
        calc z * y * z * (z * (x * y * z) * G)
            = z * y * z * z * x * y * z * G := by group
          _ = y * z * y * z * x * y * z * G := by rw [← hyz]
          _ = y * (z * y * z) * x * y * z * G := by group
          _ = y * y * z * (y * x * y) * z * G := by rw [← hyz]; group
          _ = y * y * (z * x) * y * (x * z) * G := by rw [← hxy]; group
          _ = y * y * (z * x) * y * (z * x) * G := by rw [hxz]
          _ = y * y * (x * z) * y * (z * x) * G :=
            congrArg (fun w => y * y * w * y * (z * x) * G) hxz.symm
          _ = y * y * x * (z * y * z) * x * G := by group
          _ = y * y * x * y * z * (y * x * G) := by rw [← hyz]; group
    _ = closureClass (tripleTwist (a + 3) a * γ) φ := by
        rw [show g (a + 4) 2 = natGen (a + 2 + 2) (a + 2) from rfl, h₁]
        simp [tripleTwist, g, mul_assoc]

/-- A conjugate of the Borromean braid at the left of a braid moves to three new strands on the
right. -/
theorem exists_slot (hN : 2 < N) (φ : Fin N → ℤ) (g : BraidGroup N) :
    ∃ (Z : BraidGroup (N + 3)) (ψ : Fin (N + 3) → ℤ),
      (∀ A : BraidGroup N, closureClass (Z * inclusion (N.le_add_right 3) A) ψ = closureClass A φ) ∧
      ∀ A : BraidGroup N,
        closureClass (Z * inclusion (N.le_add_right 3) A * boxAt (N + 3) N) ψ =
          closureClass (g * borromeanBraid N * g⁻¹ * A) φ := by
  obtain ⟨a, rfl⟩ : ∃ a, N = a + 3 := ⟨N - 3, by omega⟩
  obtain ⟨c, hc⟩ := exists_conj_commutator_natGen (n := a + 3) a (by omega)
  have hb : borromeanBraid (a + 3) = c⁻¹ * boxAt (a + 3) a * c := by
    rw [show boxAt (a + 3) a = c * borromeanBraid (a + 3) * c⁻¹ from hc.symm]
    group
  set R := g * c⁻¹
  obtain ⟨ψ, hψ⟩ := exists_closureClass_tripleGrid a (φ ∘ toPerm R)
  set T := tripleTwist (a + 3) a
  set ι := inclusion (n := a + 6) (m := a + 3) (by omega)
  have hgrid : ι (boxAt _ a) = boxAt (a + 6) a := inclusion_boxAt _ (by omega)
  have hmove : boxAt (a + 6) (a + 3) * tripleGrid (a + 6) a =
      tripleGrid (a + 6) a * boxAt (a + 6) a := by
    obtain ⟨h₀, h₁⟩ := tripleGrid_conj (N := a + 6) (a := a) (by omega)
    have e₀ := (show SemiconjBy (tripleGrid (a + 6) a) _ _ from h₀.symm).pow_right 2
    have e₁ := (show SemiconjBy (tripleGrid (a + 6) a) _ _ from h₁.symm).pow_right 2
    simp only [boxAt, commutatorElement_def]
    exact (((e₀.mul_right e₁).mul_right e₀.inv_right).mul_right e₁.inv_right).eq.symm
  refine ⟨ι R * tripleGrid (a + 6) a * ι T⁻¹ * ι R⁻¹, ψ ∘ toPerm (ι R⁻¹),
    fun A => ?_, fun A => ?_⟩
  · rw [← closureClass_conj A R φ, show R⁻¹ * A * R = T * (T⁻¹ * R⁻¹ * A * R) by group, ← hψ,
      ← closureClass_conj (tripleGrid _ _ * _) (ι R⁻¹) ψ]
    show closureClass (_ * ι A) _ = closureClass ((ι R⁻¹)⁻¹ * (_ * ι _) * ι R⁻¹) _
    simp [mul_assoc]
  · have hbox : toPerm (boxAt (a + 6) (a + 3)) = 1 := toPerm_boxAt _ _
    rw [← closureClass_conj (g * borromeanBraid _ * g⁻¹ * A) R φ,
      show R⁻¹ * (g * borromeanBraid (a + 3) * g⁻¹ * A) * R = T * (T⁻¹ * boxAt _ a * R⁻¹ * A * R) by
        rw [hb]; simp only [R]; group, ← hψ,
      ← closureClass_conj (tripleGrid _ _ * _) (ι R⁻¹) ψ]
    set B := boxAt (a + 6) (a + 3)
    have hcB : Commute B (ι R) := commute_inclusion_boxAt _ _
    have hTB : Commute T⁻¹ (boxAt (a + 3) a) := (commute_tripleTwist_boxAt a).inv_left
    refine (closureClass_conj _ B⁻¹ _).symm.trans ?_
    rw [map_inv toPerm B, hbox, inv_one, Equiv.Perm.coe_one, Function.comp_id]
    congr 1
    show B⁻¹⁻¹ * (_ * ι A * B) * B⁻¹ = (ι R⁻¹)⁻¹ * (_ * ι _) * ι R⁻¹
    rw [hTB.eq]
    simp only [map_mul, map_inv, hgrid, inv_inv, mul_inv_cancel_right, ← mul_assoc]
    rw [hcB.eq, mul_assoc (ι R) B, hmove, ← mul_assoc]

/-- Insertions followed by slots give a bracket of slots only. -/
theorem classMap_insertions_slots_mem (d : ℕ) :
    ∀ (m n N : ℕ), N = n + 3 * m → 2 < N → ∀ (φ : Fin N → ℤ) (β : BraidGroup N)
      (g : Fin d → BraidGroup N),
    classMap N φ (of ℚ _ β * (List.ofFn fun i => of ℚ _ (g i * borromeanBraid N * (g i)⁻¹) - 1).prod *
      slotProduct N n m) ∈ slotBrackets (m + d) := by
  induction d with
  | zero =>
    intro m n N hN _ φ β g
    exact ⟨n, N, φ, β, hN, by simp⟩
  | succ d ih =>
    intro m n N hN hN2 φ β g
    obtain ⟨Z, ψ, h₀, h₁⟩ := exists_slot hN2 φ (β * g 0)
    set c := β * g 0 * borromeanBraid N * (β * g 0)⁻¹ with hc
    set I := MonoidAlgebra.mapDomainRingHom ℚ (inclusion (n := N + 3) (N.le_add_right 3)) with hI
    have hmap : ∀ W : MonoidAlgebra ℚ (BraidGroup N),
        classMap (N + 3) ψ (of ℚ _ Z * I W * (of ℚ _ (boxAt (N + 3) N) - 1)) =
          classMap N φ ((of ℚ _ c - 1) * W) := fun W => by
      induction W using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
      | single A r =>
        simp [hI, mul_sub, sub_mul, MonoidAlgebra.of_apply, classMap_single, h₀, h₁, hc]
    rw [List.ofFn_succ, List.prod_cons]
    have hconj : of ℚ _ β * (of ℚ _ (g 0 * borromeanBraid N * (g 0)⁻¹) - 1) =
        (of ℚ _ c - 1) * of ℚ _ β := by
      simp only [hc, mul_sub, sub_mul, ← map_mul, mul_one, one_mul]
      congr 2
      group
    rw [← mul_assoc, hconj, mul_assoc, mul_assoc, ← mul_assoc (of ℚ _ β), ← hmap]
    have hb : inclusion (N.le_add_right 3) (borromeanBraid N) = borromeanBraid (N + 3) :=
      inclusion_boxAt _ (by omega)
    have e : of ℚ _ Z * I (of ℚ _ β * (List.ofFn fun i : Fin d =>
          of ℚ _ (g i.succ * borromeanBraid N * (g i.succ)⁻¹) - 1).prod * slotProduct N n m) *
          (of ℚ _ (boxAt (N + 3) N) - 1) =
        of ℚ _ (Z * inclusion (N.le_add_right 3) β) * (List.ofFn fun i : Fin d =>
          of ℚ _ (inclusion (N.le_add_right 3) (g i.succ) * borromeanBraid (N + 3) *
            (inclusion (N.le_add_right 3) (g i.succ))⁻¹) - 1).prod *
          slotProduct (N + 3) n (m + 1) := by
      have hI₁ : ∀ x, I (of ℚ _ x) = of ℚ _ (inclusion (N.le_add_right 3) x) := fun x => by
        simp [hI, MonoidAlgebra.of_apply]
      have hslot : ∀ k : Fin m, inclusion (N.le_add_right 3) (boxAt N (n + 3 * k)) =
          boxAt (N + 3) (n + 3 * k) := fun k => inclusion_boxAt _ (by omega)
      simp only [map_mul I, slotProduct, map_list_prod, List.map_ofFn, Function.comp_def, map_sub,
        map_one, hI₁, map_inv, hb, hslot, List.ofFn_succ' (n := m),
        List.concat_eq_append, List.prod_append, List.prod_singleton, map_mul, mul_assoc,
        Fin.val_castSucc, Fin.val_last, ← hN]
    rw [e, show m + (d + 1) = m + 1 + d by omega]
    exact ih (m + 1) n (N + 3) (by omega) (by omega) ψ _ _

/-- A bracket of insertions is zero or a bracket of slots. -/
theorem insertionBrackets_subset_slotBrackets (d : ℕ) :
    insertionBrackets d ⊆ insert 0 (slotBrackets d) := by
  rintro _ ⟨n, φ, β, g, rfl⟩
  rcases Nat.lt_or_ge 2 n with h | h
  · refine Or.inr ?_
    have := classMap_insertions_slots_mem d 0 n n (by omega) h φ β g
    simpa [insertionProduct, slotProduct] using this
  · rcases d with _ | d
    · exact Or.inr ⟨n, n, φ, β, by omega, by simp [insertionProduct, slotProduct]⟩
    · refine Or.inl ?_
      have hb : borromeanBraid n = 1 := by
        simp [borromeanBraid, natGen, show ¬ 1 < n - 1 by omega]
      simp [insertionProduct, hb, List.ofFn_succ, MonoidAlgebra.one_def]

end Canon.BraidGroup

end
