import Mathlib.GroupTheory.Index
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Equiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The index of the squares in subgroups of the multiplicative group of a field

The index of the squares of a subgroup containing `-1` does not change on passing to a subgroup of
finite index containing `-1`. For an involution, the two eigengroups determine it, which computes
the index of the norms when every element of norm one is a quotient `a / σ a`.
-/

namespace Subgroup

variable {K : Type*} [Field K]

/-- The index of the squares of a group of units of a field. -/
noncomputable abbrev sqIndex (A : Subgroup Kˣ) : ℕ := (A.map (powMonoidHom 2)).relIndex A

/-- The units killed by squaring are contained in a subgroup containing `-1`. -/
theorem ker_sq_le {B : Subgroup Kˣ} (hB : (-1 : Kˣ) ∈ B) :
    (powMonoidHom 2 : Kˣ →* Kˣ).ker ≤ B := by
  intro x hx
  rw [MonoidHom.mem_ker, powMonoidHom_apply] at hx
  rcases Units.eq_or_eq_neg_of_sq_eq_sq x 1 (by rw [hx, one_pow]) with rfl | rfl
  · exact one_mem B
  · exact hB

/-- The squares of a subgroup lie in it. -/
theorem map_sq_le (A : Subgroup Kˣ) : A.map (powMonoidHom 2) ≤ A := by
  rintro _ ⟨a, ha, rfl⟩
  exact pow_mem ha 2

/-- A subgroup of finite index containing `-1` has the same index of squares. -/
theorem sqIndex_eq_of_le {A B : Subgroup Kˣ} (hBA : B ≤ A) (hB : (-1 : Kˣ) ∈ B)
    (hfin : B.relIndex A ≠ 0) : A.sqIndex = B.sqIndex := by
  have h1 : (B.map (powMonoidHom 2)).relIndex (A.map (powMonoidHom 2)) = B.relIndex A := by
    rw [relIndex_map_map, sup_eq_left.2 (ker_sq_le hB), sup_eq_left.2 (ker_sq_le (hBA hB))]
  have h2 := relIndex_mul_relIndex (B.map (powMonoidHom 2)) B A (map_sq_le B) hBA
  have h3 := relIndex_mul_relIndex (B.map (powMonoidHom 2)) (A.map (powMonoidHom 2)) A
    (map_mono hBA) (map_sq_le A)
  rw [← h2, h1, mul_comm B.sqIndex] at h3
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfin) h3

/-- An injective homomorphism keeps the index of squares. -/
theorem sqIndex_eq_map_of_injective {L : Type*} [Field L] (f : Kˣ →* Lˣ)
    (hf : Function.Injective f) (A : Subgroup Kˣ) : (A.map f).sqIndex = A.sqIndex := by
  rw [sqIndex, sqIndex, map_map,
    show (powMonoidHom 2).comp f = f.comp (powMonoidHom 2) from MonoidHom.ext fun a => by simp,
    ← map_map, relIndex_map_map_of_injective _ _ hf]

/-- The modular law for subgroups of a commutative group. -/
theorem inf_sup_eq_of_le {G : Type*} [CommGroup G] {A B : Subgroup G} (C : Subgroup G)
    (hBA : B ≤ A) : A ⊓ (B ⊔ C) = B ⊔ A ⊓ C := by
  refine le_antisymm ?_ (sup_le (le_inf hBA le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro x ⟨hxA, hx⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := mem_sup.1 hx
  exact mul_mem_sup hb ⟨(mul_mem_cancel_left (hBA hb)).1 hxA, hc⟩

variable (σ : K ≃+* K) (A : Subgroup Kˣ)

/-- The norm map `a ↦ a σ(a)` of an involution on units. -/
def involutionNorm : Kˣ →* Kˣ :=
  MonoidHom.id Kˣ * Units.map (σ : K →* K)

/-- The map `a ↦ a / σ(a)` of an involution on units. -/
def involutionDiv : Kˣ →* Kˣ :=
  MonoidHom.id Kˣ / Units.map (σ : K →* K)

/-- The value of the norm map. -/
theorem involutionNorm_apply (a : Kˣ) :
    involutionNorm σ a = a * Units.map (σ : K →* K) a := rfl

/-- The value of the division map. -/
theorem involutionDiv_apply (a : Kˣ) :
    involutionDiv σ a = a / Units.map (σ : K →* K) a := rfl

/-- For an involution `σ` of a field and a stable group `A` of units containing `-1` in which
every element of norm one is `a / σ a`, the index of the norms of `A` in its fixed elements
satisfies this identity. -/
theorem relIndex_norm_mul [CharZero K] (hσ : ∀ x, σ (σ x) = x) (hσ1 : (-1 : Kˣ) ∈ A)
    (hA : ∀ a ∈ A, Units.map (σ : K →* K) a ∈ A) (hsq : A.sqIndex ≠ 0)
    (h90 : A ⊓ (involutionNorm σ).ker ≤ A.map (involutionDiv σ)) :
    (A.map (involutionNorm σ)).relIndex (A ⊓ (involutionDiv σ).ker) * (2 * A.sqIndex)
      = (A ⊓ (involutionDiv σ).ker).sqIndex ^ 2 := by
  set N := involutionNorm σ with hN
  set D := involutionDiv σ with hD
  set P := A ⊓ D.ker with hP
  set M := A ⊓ N.ker with hM
  set Q := (powMonoidHom 2 : Kˣ →* Kˣ) with hQdef
  set B := P ⊔ M
  have hσσ : ∀ a : Kˣ, Units.map (σ : K →* K) (Units.map (σ : K →* K) a) = a :=
    fun a => Units.ext (hσ a)
  have hσneg : Units.map (σ : K →* K) (-1 : Kˣ) = -1 := Units.ext (by simp)
  have hPfix : ∀ a ∈ P, Units.map (σ : K →* K) a = a := fun a ha =>
    (div_eq_one.1 (MonoidHom.mem_ker.1 ha.2)).symm
  have hMinv : ∀ a ∈ M, Units.map (σ : K →* K) a = a⁻¹ := fun a ha =>
    eq_inv_of_mul_eq_one_right (MonoidHom.mem_ker.1 ha.2)
  have hneg1P : (-1 : Kˣ) ∈ P := mem_inf.2 ⟨hσ1, MonoidHom.mem_ker.2 (by
    rw [hD, involutionDiv_apply, hσneg, div_self'])⟩
  have hneg1M : (-1 : Kˣ) ∈ M := mem_inf.2 ⟨hσ1, MonoidHom.mem_ker.2 (by
    rw [hN, involutionNorm_apply, hσneg, neg_mul_neg, one_mul])⟩
  have hgM : A.map D = M := by
    refine le_antisymm ?_ h90
    rintro _ ⟨a, ha, rfl⟩
    refine mem_inf.2 ⟨A.div_mem ha (hA a ha), MonoidHom.mem_ker.2 ?_⟩
    simp [hN, hD, involutionNorm_apply, involutionDiv_apply, hσσ, div_eq_mul_inv, mul_comm,
      mul_left_comm]
  have hNP : A.map N ≤ P := by
    rintro _ ⟨a, ha, rfl⟩
    refine mem_inf.2 ⟨A.mul_mem ha (hA a ha), MonoidHom.mem_ker.2 ?_⟩
    simp [hN, hD, involutionNorm_apply, involutionDiv_apply, hσσ, mul_comm]
  have hsqB : A.map Q ≤ B := by
    rintro _ ⟨a, ha, rfl⟩
    have e : Q a = N a * D a := by
      simp only [hQdef, powMonoidHom_apply, hN, hD, involutionNorm_apply, involutionDiv_apply,
        sq, mul_assoc, mul_div_cancel]
    rw [e]
    exact mul_mem_sup (hNP ⟨a, ha, rfl⟩) (hgM ▸ ⟨a, ha, rfl⟩)
  have hBA : B ≤ A := sup_le inf_le_left inf_le_left
  have hfin : B.relIndex A ≠ 0 := fun h => hsq (relIndex_eq_zero_of_le_left hsqB h)
  have hAB : A.sqIndex = B.sqIndex := sqIndex_eq_of_le hBA (mem_sup_left hneg1P) hfin
  -- `[A : B]` read through either map
  have hBN : B.map N = P.map Q := by
    rw [map_sup, (map_eq_bot_iff M).2 (inf_le_right : M ≤ N.ker), sup_bot_eq]
    ext x
    simp only [mem_map]
    refine ⟨?_, ?_⟩ <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, ?_⟩ <;>
      simp [hN, hQdef, involutionNorm_apply, hPfix a ha, sq]
  have hBD : B.map D = M.map Q := by
    rw [map_sup, (map_eq_bot_iff P).2 (inf_le_right : P ≤ D.ker), bot_sup_eq]
    ext x
    simp only [mem_map]
    refine ⟨?_, ?_⟩ <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, ?_⟩ <;>
      simp [hD, hQdef, involutionDiv_apply, hMinv a ha, sq]
  have hidx : ∀ f : Kˣ →* Kˣ, A ⊓ f.ker ≤ B → (B.map f).relIndex (A.map f) = B.relIndex A := by
    intro f hf
    rw [relIndex_map_map]
    have : A ⊔ f.ker = A ⊔ (B ⊔ f.ker) := by rw [← sup_assoc, sup_eq_left.2 hBA]
    rw [this, relIndex_sup_right, ← inf_relIndex_right, inf_comm, inf_sup_eq_of_le _ hBA,
      sup_eq_left.2 hf]
  have eN := hidx N le_sup_right
  have eD := hidx D le_sup_left
  rw [hBN] at eN
  rw [hBD, hgM] at eD
  have h1 := relIndex_mul_relIndex (P.map Q) (A.map N) P (hBN ▸ map_mono hBA) hNP
  rw [eN] at h1
  -- the squares of `B`
  have hne : (-1 : Kˣ) ≠ 1 := fun h => by
    have := congrArg Units.val h; norm_num at this
  set E := zpowers (-1 : Kˣ) with hE
  have hEmem : ∀ x : Kˣ, x ^ 2 = 1 → x ∈ E := by
    intro x hx
    rcases Units.eq_or_eq_neg_of_sq_eq_sq x 1 (by rw [hx, one_pow]) with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  have hPM : P ⊓ M = E := by
    refine le_antisymm (fun x hx => hEmem x ?_) (le_inf (zpowers_le.2 hneg1P) (zpowers_le.2 hneg1M))
    rw [sq]
    nth_rw 2 [← hPfix x hx.1]
    rw [hMinv x hx.2, mul_inv_cancel]
  have hE2 : ∀ H : Subgroup Kˣ, (-1 : Kˣ) ∉ H → H.relIndex E = 2 := by
    intro H hH
    rw [relIndex_eq_two_iff]
    refine ⟨-1, mem_zpowers _, fun b hb => ?_⟩
    obtain ⟨n, rfl⟩ := hb
    rcases Int.even_or_odd n with hn | hn
    · exact Or.inr ⟨by simp [hn.neg_one_zpow], by simp [hn.neg_one_zpow, hH]⟩
    · exact Or.inl ⟨by simp [hn.neg_one_zpow], by simp [hn.neg_one_zpow, hH]⟩
  have hB2 : B.sqIndex * 2 = P.sqIndex * M.sqIndex := by
    have e1 : (P.map Q ⊔ M.map Q).relIndex (P ⊔ M.map Q) * (P ⊔ M.map Q).relIndex (P ⊔ M)
        = B.sqIndex := by
      rw [relIndex_mul_relIndex _ _ _ (sup_le_sup_right (map_sq_le P) _)
        (sup_le_sup_left (map_sq_le M) _), sqIndex, map_sup]
    have e2 : (P.map Q ⊔ M.map Q).relIndex (P ⊔ M.map Q)
        = (P.map Q ⊔ P ⊓ M.map Q).relIndex P := by
      have : P ⊔ M.map Q = P ⊔ (P.map Q ⊔ M.map Q) := by
        rw [← sup_assoc, sup_eq_left.2 (map_sq_le P)]
      rw [this, relIndex_sup_right, ← inf_relIndex_right, inf_comm,
        inf_sup_eq_of_le _ (map_sq_le P)]
    have e3 : (P ⊔ M.map Q).relIndex (P ⊔ M) = (M.map Q ⊔ E).relIndex M := by
      have : P ⊔ M = M ⊔ (P ⊔ M.map Q) := by
        rw [sup_comm P (M.map Q), ← sup_assoc, sup_eq_left.2 (map_sq_le M), sup_comm]
      rw [this, relIndex_sup_right, sup_comm P, ← inf_relIndex_right, inf_comm,
        inf_sup_eq_of_le _ (map_sq_le M), inf_comm M P, hPM]
    have hsplit : ∀ H : Subgroup Kˣ, (-1 : Kˣ) ∈ H → (-1 : Kˣ) ∉ H.map Q →
        H.sqIndex = 2 * (H.map Q ⊔ E).relIndex H := by
      intro H hH hH'
      rw [sqIndex, ← relIndex_mul_relIndex (H.map Q) (H.map Q ⊔ E) H le_sup_left
        (sup_le (map_sq_le H) (zpowers_le.2 hH)), sup_comm, relIndex_sup_right, hE2 _ hH']
    rw [← e1, e2, e3]
    by_cases h : (-1 : Kˣ) ∈ M.map Q
    · have hP' : (-1 : Kˣ) ∉ P.map Q := by
        rintro ⟨b, hb, hb2⟩
        obtain ⟨c, hc, hc2⟩ := h
        simp only [hQdef, powMonoidHom_apply] at hb2 hc2
        have hbc : b ∈ M := by
          rcases Units.eq_or_eq_neg_of_sq_eq_sq b c (hb2.trans hc2.symm) with rfl | rfl
          · exact hc
          · rw [← neg_one_mul]; exact mul_mem hneg1M hc
        have hb1 : b ^ 2 = 1 := by
          rw [sq]; nth_rw 2 [← hPfix b hb]; rw [hMinv b hbc, mul_inv_cancel]
        exact hne (hb2.symm.trans hb1)
      have hPMsq : P ⊓ M.map Q = E :=
        le_antisymm (hPM ▸ inf_le_inf_left _ (map_sq_le M))
          (le_inf (zpowers_le.2 hneg1P) (zpowers_le.2 h))
      rw [hPMsq, sup_eq_left.2 (zpowers_le.2 h), hsplit P hneg1P hP', sqIndex]
      ring
    · have hPMsq : P ⊓ M.map Q ≤ P.map Q := by
        rintro x ⟨hxP, hx⟩
        have hxE : x ∈ E := hPM ▸ ⟨hxP, map_sq_le M hx⟩
        obtain ⟨n, rfl⟩ := hxE
        rcases Int.even_or_odd n with hn | hn
        · simp [hn.neg_one_zpow]
        · simp [hn.neg_one_zpow] at hx; exact absurd hx (by simpa using h)
      rw [sup_eq_left.2 hPMsq, hsplit M hneg1M h, sqIndex]
      ring
  calc (A.map N).relIndex P * (2 * A.sqIndex)
      = (A.map N).relIndex P * (P.sqIndex * M.sqIndex) := by rw [hAB, ← hB2, mul_comm 2]
    _ = (M.sqIndex * (A.map N).relIndex P) * P.sqIndex := by ring
    _ = P.sqIndex ^ 2 := by rw [sqIndex, eD, h1, sq]

end Subgroup
