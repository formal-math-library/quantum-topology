import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPairMap
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Span
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# The ideals of the twist as lattices of the germ

The substitution `y ↦ x y` carries the algebra of the twist onto the lattice of the algebra of
the germ spanned over `ℂ[[x]]` by `(x y) ^ i`.  In the coordinates `x ^ j y ^ i` this is the shift
`(j, i) ↦ (j + i, i)`: it carries the invariant subspaces of the twist onto the subspaces of this
lattice invariant under `x` and `x y`, with the same pair on the quotient by `x`.

## Main definitions

* `SkeinStructure.PlaneCurve.admissible`, `SkeinStructure.PlaneCurve.untwist`.
* `SkeinStructure.PlaneCurve.IsGoodLattice`.

## Main results

* `SkeinStructure.PlaneCurve.finrank_untwist_add`, `SkeinStructure.PlaneCurve.untwist_map_funLeft`.
* `SkeinStructure.PlaneCurve.isGoodLattice_untwist_iff`.
-/

open Set Module

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- A nilpotent operator to the power of the codimension carries the space into an invariant
subspace. -/
theorem range_pow_le {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : End ℂ V} (hT : IsNilpotent T) {U : Submodule ℂ V} (hU : U ≤ U.comap T) {l : ℕ}
    (hl : finrank ℂ U + l = finrank ℂ V) : LinearMap.range (T ^ l) ≤ U := by
  have hq : finrank ℂ (V ⧸ U) = l := by
    have := U.finrank_quotient_add_finrank
    omega
  have hnil : IsNilpotent (U.mapQ U T hU) := by
    obtain ⟨k, hk⟩ := hT
    refine ⟨k, ?_⟩
    rw [← Submodule.mapQ_pow]
    simp [hk]
  rintro _ ⟨v, rfl⟩
  have h0 : U.mapQ U T hU ^ finrank ℂ (V ⧸ U) = 0 := by
    have := (U.mapQ U T hU).aeval_self_charpoly
    rwa [hnil.charpoly_eq_X_pow_finrank, Polynomial.aeval_X_pow] at this
  have h := LinearMap.congr_fun h0 (Submodule.Quotient.mk v)
  rw [hq, ← Submodule.mapQ_pow] at h
  simpa [Submodule.Quotient.mk_eq_zero] using h

variable {L n l : ℕ}

/-- The vectors of the lattice spanned by `(x y) ^ i`. -/
def admissible (L n : ℕ) : Submodule ℂ (Fin L × Fin n → ℂ) :=
  LinearMap.ker (LinearMap.funLeft ℂ ℂ
    (Subtype.val : {q : Fin L × Fin n // (q.1 : ℕ) < q.2} → Fin L × Fin n))

/-- The lattice consists of the vectors with no coordinate `x ^ j y ^ i`, `j < i`. -/
theorem mem_admissible {v : Fin L × Fin n → ℂ} :
    v ∈ admissible L n ↔ ∀ q : Fin L × Fin n, (q.1 : ℕ) < q.2 → v q = 0 := by
  simp [admissible, funext_iff, LinearMap.funLeft_apply]

/-- The operator `x` keeps the lattice. -/
theorem mulX_mem_admissible {v : Fin L × Fin n → ℂ} (hv : v ∈ admissible L n) :
    mulX L n v ∈ admissible L n := by
  rw [mem_admissible] at hv ⊢
  intro q hq
  rw [← pow_one (mulX L n), mulX_pow_apply]
  split_ifs
  · exact hv _ (by simp only; omega)
  · rfl

/-- The operator `x y` keeps the lattice. -/
theorem mulX_mulY_mem_admissible (f : Polynomial (PowerSeries ℂ)) {v : Fin L × Fin n → ℂ}
    (hv : v ∈ admissible L n) : (mulX L n * mulY f L n) v ∈ admissible L n := by
  rw [mem_admissible] at hv ⊢
  intro q hq
  rw [Module.End.mul_apply, ← pow_one (mulX L n), mulX_pow_apply]
  split_ifs with h1
  swap
  · rfl
  simp only [mulY, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.sum_apply]
  rw [dif_pos (by omega), LinearMap.proj_apply, hv _ (by simp only; omega), zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with hk
  · rw [LinearMap.smul_apply, LinearMap.proj_apply, hv, smul_zero]
    simp only [Fin.le_iff_val_le_val] at hk
    simp only
    omega
  · rfl

/-- The lattice has codimension `n (n - 1) / 2`. -/
theorem finrank_admissible_add (hn : n ≤ L) :
    finrank ℂ (admissible L n) + n.choose 2 = L * n := by
  have hc : Fintype.card {q : Fin L × Fin n // (q.1 : ℕ) < q.2} = n.choose 2 := by
    rw [Fintype.card_congr ({
      toFun := fun q => ⟨q.1.2, ⟨q.1.1, q.2⟩⟩
      invFun := fun p => ⟨(⟨p.2, by omega⟩, p.1), p.2.isLt⟩
      left_inv := fun q => rfl
      right_inv := fun p => rfl } :
        {q : Fin L × Fin n // (q.1 : ℕ) < q.2} ≃ Σ i : Fin n, Fin i),
      Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Nat.choose_two_right]
  have h := (LinearMap.funLeft ℂ ℂ
    (Subtype.val : {q : Fin L × Fin n // (q.1 : ℕ) < q.2} → Fin L × Fin n)
      ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _
    Subtype.val_injective), finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, hc, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  exact (add_comm _ _).trans h

/-- The place of `x ^ j (x y) ^ i`. -/
def twistIndex (hL : l + n < L) (q : Fin (l + 1) × Fin n) : Fin L × Fin n :=
  (⟨q.1 + q.2, by omega⟩, q.2)

/-- The subspace of the lattice that goes with a subspace of the coordinates of the twist. -/
def untwist (hL : l + n < L) (W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)) :
    Submodule ℂ (Fin L × Fin n → ℂ) :=
  admissible L n ⊓ W.comap (LinearMap.funLeft ℂ ℂ (twistIndex hL))

variable (hL : l + n < L)

/-- The lattice of a subspace, spelt out on vectors. -/
theorem mem_untwist {W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)} {v : Fin L × Fin n → ℂ} :
    v ∈ untwist hL W ↔ v ∈ admissible L n ∧ LinearMap.funLeft ℂ ℂ (twistIndex hL) v ∈ W :=
  Iff.rfl

/-- Every vector of coordinates of the twist comes from the lattice. -/
theorem exists_admissible_funLeft (w : Fin (l + 1) × Fin n → ℂ) :
    ∃ v ∈ admissible L n, LinearMap.funLeft ℂ ℂ (twistIndex hL) v = w := by
  refine ⟨fun q => if h : (q.2 : ℕ) ≤ q.1 ∧ (q.1 : ℕ) < q.2 + (l + 1) then
    w (⟨q.1 - q.2, by omega⟩, q.2) else 0, mem_admissible.2 fun q hq => dif_neg (by omega),
    funext fun q => ?_⟩
  rw [LinearMap.funLeft_apply, twistIndex, dif_pos (by simp only; omega)]
  congr 1
  ext <;> simp

/-- A vector of the lattice with no coordinates of the twist is divisible by `x ^ (l + 1)`. -/
theorem exists_eq_mulX_pow {v : Fin L × Fin n → ℂ} (hv : v ∈ admissible L n)
    (h0 : LinearMap.funLeft ℂ ℂ (twistIndex hL) v = 0) :
    ∃ w ∈ admissible L n, v = (mulX L n ^ (l + 1)) w := by
  rw [mem_admissible] at hv
  have hz : ∀ q : Fin L × Fin n, (q.1 : ℕ) < q.2 + (l + 1) → v q = 0 := fun q hq => by
    rcases lt_or_ge (q.1 : ℕ) q.2 with h | h
    · exact hv q h
    have := congrFun h0 (⟨q.1 - q.2, by omega⟩, q.2)
    rw [LinearMap.funLeft_apply, Pi.zero_apply] at this
    refine Eq.trans ?_ this
    congr 1
    refine Prod.ext (Fin.ext ?_) rfl
    simp only [twistIndex]
    omega
  refine ⟨fun q : Fin L × Fin n =>
      if h : (q.1 : ℕ) + (l + 1) < L then v (⟨q.1 + (l + 1), h⟩, q.2) else 0,
    mem_admissible.2 fun q hq => ?_, funext fun q => ?_⟩
  · split_ifs
    · exact hz _ (by simp only; omega)
    · rfl
  · rw [mulX_pow_apply]
    split_ifs with h h'
    · refine congrArg v (Prod.ext (Fin.ext ?_) rfl)
      simp only
      omega
    · exact absurd h' (by simp only; omega)
    · exact hz q (by omega)

/-- Multiplication by `x` commutes with the change of coordinates on the lattice. -/
theorem funLeft_mulX {v : Fin L × Fin n → ℂ} (hv : v ∈ admissible L n) :
    LinearMap.funLeft ℂ ℂ (twistIndex hL) (mulX L n v) =
      mulX (l + 1) n (LinearMap.funLeft ℂ ℂ (twistIndex hL) v) := by
  funext q
  rw [LinearMap.funLeft_apply, ← pow_one (mulX L n), mulX_pow_apply, ← pow_one (mulX (l + 1) n),
    mulX_pow_apply]
  simp only [LinearMap.funLeft_apply]
  rw [mem_admissible] at hv
  rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h | h
  · rw [if_neg (show ¬ 1 ≤ (q.1 : ℕ) by omega)]
    split_ifs with h'
    · refine hv _ ?_
      have e1 : ((twistIndex hL q).1 : ℕ) = q.1 + q.2 := rfl
      have e2 : ((twistIndex hL q).2 : ℕ) = q.2 := rfl
      simp only
      omega
    · rfl
  · rw [if_pos (show 1 ≤ ((twistIndex hL q).1 : ℕ) by simp only [twistIndex]; omega),
      if_pos (show 1 ≤ (q.1 : ℕ) by omega)]
    refine congrArg v (Prod.ext (Fin.ext ?_) rfl)
    simp only [twistIndex]
    omega

/-- The operator `x y` goes to the operator of `y` of the twist. -/
theorem funLeft_mulX_mulY (f g : Polynomial (PowerSeries ℂ))
    (hg : ∀ i < n, g.coeff i = PowerSeries.X ^ (n - i) * f.coeff i) {v : Fin L × Fin n → ℂ}
    (hv : v ∈ admissible L n) :
    LinearMap.funLeft ℂ ℂ (twistIndex hL) ((mulX L n * mulY f L n) v) =
      mulY g (l + 1) n (LinearMap.funLeft ℂ ℂ (twistIndex hL) v) := by
  rw [mem_admissible] at hv
  funext ⟨j, i⟩
  have hi := i.isLt
  have hj := j.isLt
  rw [LinearMap.funLeft_apply, Module.End.mul_apply, ← pow_one (mulX L n), mulX_pow_apply]
  simp only [twistIndex, mulY, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    hg i i.isLt, PowerSeries.coeff_X_pow_mul']
  have hsum : (∑ k : Fin L, (if 1 ≤ (j : ℕ) + i ∧ (k : ℕ) ≤ (j : ℕ) + i - 1 then
      PowerSeries.coeff ((j : ℕ) + i - 1 - k) (f.coeff i) * v (k, ⟨n - 1, by omega⟩) else 0)) =
      ∑ k : Fin (l + 1), if (k : ℕ) ≤ j ∧ n - i ≤ (j : ℕ) - k then
        PowerSeries.coeff ((j : ℕ) - k - (n - i)) (f.coeff i) *
          v (⟨k + (n - 1), by omega⟩, ⟨n - 1, by omega⟩) else 0 := by
    symm
    refine Fintype.sum_of_injective (fun k : Fin (l + 1) => (⟨k + (n - 1), by omega⟩ : Fin L))
      (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) _ _ (fun k hk => ?_) (fun k => ?_)
    · split_ifs with h
      · rcases lt_or_ge (k : ℕ) (n - 1) with hk' | hk'
        · rw [hv _ (by simp only; omega), mul_zero]
        · exact absurd ⟨⟨(k : ℕ) - (n - 1), by omega⟩, Fin.ext (by simp only; omega)⟩ hk
      · rfl
    · simp only
      by_cases h : (k : ℕ) ≤ j ∧ n - i ≤ (j : ℕ) - k
      · rw [if_pos h, if_pos (by omega)]
        congr 3
        omega
      · rw [if_neg h, if_neg (by omega)]
  by_cases h : 1 ≤ (j : ℕ) + i
  · rw [if_pos h]
    simp only [Fin.le_iff_val_le_val]
    congr 1
    · split_ifs with hi0
      · simp only [LinearMap.proj_apply, LinearMap.funLeft_apply, twistIndex]
        congr 1
        ext <;> simp only
        omega
      · rfl
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
      (hsum.trans (Finset.sum_congr rfl fun k _ => ?_))
    · simp only [h, true_and]
      split_ifs <;> simp [LinearMap.smul_apply]
    · split_ifs <;>
        simp_all [LinearMap.smul_apply, LinearMap.proj_apply, twistIndex]
  · rw [if_neg h, dif_neg (by omega)]
    symm
    rw [LinearMap.zero_apply, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Fin.le_iff_val_le_val]
    split_ifs <;> first | (exfalso; omega) | simp

/-- Vectors with no top coefficient below `x ^ (n - 1)` in a subspace invariant under `x y` are in
the lattice. -/
theorem le_admissible (hn : n ≤ L) (f : Polynomial (PowerSeries ℂ))
    {F : Submodule ℂ (Fin L × Fin n → ℂ)} (hF : F ≤ F.comap (mulX L n * mulY f L n))
    (htop : ∀ v ∈ F, ∀ q : Fin L × Fin n, (q.2 : ℕ) + 1 = n → (q.1 : ℕ) + 1 < n → v q = 0) :
    F ≤ admissible L n := by
  suffices ∀ k : ℕ, ∀ v ∈ F, ∀ q : Fin L × Fin n, (q.2 : ℕ) + (k + 1) = n →
      (q.1 : ℕ) < q.2 → v q = 0 from
    fun v hv => mem_admissible.2 fun q hq => this (n - 1 - q.2) v hv q (by omega) hq
  intro k
  induction k with
  | zero => exact fun v hv q h1 h2 => htop v hv q h1 (by omega)
  | succ k ih =>
    intro v hv q h1 h2
    have h := ih _ (hF hv) (⟨q.1 + 1, by omega⟩, ⟨q.2 + 1, by omega⟩) (by simp only; omega)
      (by simp only; omega)
    rw [Module.End.mul_apply, ← pow_one (mulX L n), mulX_pow_apply, if_pos (by simp)] at h
    simp only [mulY, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.sum_apply] at h
    rw [dif_pos (by simp), LinearMap.proj_apply, Finset.sum_eq_zero, sub_zero] at h
    · simpa using h
    intro m _
    split_ifs with hm
    · rw [LinearMap.smul_apply, LinearMap.proj_apply, htop v hv _ (by simp only; omega) ?_,
        smul_zero]
      simp only [Fin.le_iff_val_le_val] at hm
      simp only
      omega
    · rfl

/-- Between the lattice and the coordinates of the twist a subspace containing what has no such
coordinates keeps its codimension. -/
theorem finrank_map_funLeft_add {F : Submodule ℂ (Fin L × Fin n → ℂ)} (hF : F ≤ admissible L n)
    (hker : ∀ v ∈ admissible L n, LinearMap.funLeft ℂ ℂ (twistIndex hL) v = 0 → v ∈ F) :
    finrank ℂ (F.map (LinearMap.funLeft ℂ ℂ (twistIndex hL))) + L * n =
      finrank ℂ F + n.choose 2 + (l + 1) * n := by
  set ψ := LinearMap.funLeft ℂ ℂ (twistIndex hL)
  have h1 := (ψ.domRestrict F).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h1
  have h2 := (ψ.domRestrict (admissible L n)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, show (admissible L n).map ψ = ⊤ from
    eq_top_iff.2 fun w _ => by
      obtain ⟨v, hv, e⟩ := exists_admissible_funLeft hL w
      exact ⟨v, hv, e⟩, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at h2
  have h3 : finrank ℂ (LinearMap.ker (ψ.domRestrict F)) =
      finrank ℂ (LinearMap.ker (ψ.domRestrict (admissible L n))) := by
    rw [LinearMap.ker_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq F, ← Submodule.finrank_map_subtype_eq (admissible L n),
      Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_comm F,
      inf_comm (admissible L n)]
    have : LinearMap.ker ψ ⊓ F = LinearMap.ker ψ ⊓ admissible L n :=
      le_antisymm (inf_le_inf_left _ hF) fun v hv => ⟨hv.1, hker v hv.2 hv.1⟩
    rw [this]
  have := finrank_admissible_add (L := L) (n := n) (by omega)
  omega

/-- The lattice of a subspace determines it. -/
theorem untwist_map_funLeft (W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)) :
    (untwist hL W).map (LinearMap.funLeft ℂ ℂ (twistIndex hL)) = W := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hv => hv.2) fun w hw => ?_
  obtain ⟨v, hv, e⟩ := exists_admissible_funLeft hL w
  exact ⟨v, ⟨hv, show _ ∈ W from e ▸ hw⟩, e⟩

/-- The codimension of the lattice of an invariant subspace of the twist. -/
theorem finrank_untwist_add {W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)}
    (hW : finrank ℂ W + l = (l + 1) * n) :
    finrank ℂ (untwist hL W) + l + n.choose 2 = L * n := by
  have h := finrank_map_funLeft_add hL (F := untwist hL W) inf_le_left
    fun v hv h0 => ⟨hv, show _ ∈ W from h0 ▸ W.zero_mem⟩
  rw [untwist_map_funLeft] at h
  omega

/-- A subspace of the lattice invariant under `x` and of codimension `l` there contains the
multiples of `x ^ l`. -/
theorem mulX_pow_mem {F : Submodule ℂ (Fin L × Fin n → ℂ)} (hF : F ≤ admissible L n)
    (hX : F ≤ F.comap (mulX L n)) (hcodim : finrank ℂ F + l + n.choose 2 = L * n) (hn : n ≤ L)
    {w : Fin L × Fin n → ℂ} (hw : w ∈ admissible L n) : (mulX L n ^ l) w ∈ F := by
  let T : End ℂ (admissible L n) := (mulX L n).restrict fun _ h => mulX_mem_admissible h
  have hT : IsNilpotent T :=
    ⟨L, by rw [Module.End.pow_restrict]; ext v; simp [mulX_pow_eq_zero le_rfl]⟩
  have h := range_pow_le hT (U := F.comap (admissible L n).subtype) (fun v hv => hX hv) (l := l)
    (by
      have := finrank_admissible_add hn
      rw [(Submodule.comapSubtypeEquivOfLe hF).finrank_eq]
      omega) ⟨⟨w, hw⟩, rfl⟩
  rw [Submodule.mem_comap, Module.End.pow_restrict] at h
  exact h

/-- The lattice of a subspace invariant under `x` and the operator of the twist is invariant. -/
theorem untwist_le_comap (f g : Polynomial (PowerSeries ℂ))
    (hg : ∀ i < n, g.coeff i = PowerSeries.X ^ (n - i) * f.coeff i)
    {W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)} (hX : W ≤ W.comap (mulX (l + 1) n))
    (hY : W ≤ W.comap (mulY g (l + 1) n)) :
    untwist hL W ≤ (untwist hL W).comap (mulX L n) ∧
      untwist hL W ≤ (untwist hL W).comap (mulX L n * mulY f L n) :=
  ⟨fun _ hv => ⟨mulX_mem_admissible hv.1, by
      show LinearMap.funLeft ℂ ℂ _ _ ∈ W
      rw [funLeft_mulX hL hv.1]; exact hX hv.2⟩,
    fun _ hv => ⟨mulX_mulY_mem_admissible f hv.1, by
      show LinearMap.funLeft ℂ ℂ _ _ ∈ W
      rw [funLeft_mulX_mulY hL f g hg hv.1]; exact hY hv.2⟩⟩

/-- An invariant subspace of the lattice of codimension `l` is the lattice of its image, which is
invariant and of codimension `l`. -/
theorem exists_eq_untwist (f g : Polynomial (PowerSeries ℂ))
    (hg : ∀ i < n, g.coeff i = PowerSeries.X ^ (n - i) * f.coeff i)
    {F : Submodule ℂ (Fin L × Fin n → ℂ)} (hF : F ≤ admissible L n)
    (hX : F ≤ F.comap (mulX L n)) (hY : F ≤ F.comap (mulX L n * mulY f L n))
    (hcodim : finrank ℂ F + l + n.choose 2 = L * n) :
    ∃ W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ), W ≤ W.comap (mulX (l + 1) n) ∧
      W ≤ W.comap (mulY g (l + 1) n) ∧ finrank ℂ W + l = (l + 1) * n ∧ F = untwist hL W := by
  set ψ := LinearMap.funLeft ℂ ℂ (twistIndex hL)
  have heq : F = untwist hL (F.map ψ) := by
    refine le_antisymm (fun v hv => ⟨hF hv, v, hv, rfl⟩) fun v hv => ?_
    obtain ⟨hva, u, hu, hue⟩ := hv
    obtain ⟨w, hw, hvw⟩ := exists_eq_mulX_pow hL (sub_mem hva (hF hu)) (by
      rw [map_sub, show ψ u = ψ v from hue, sub_self])
    have : v - u ∈ F := by
      rw [hvw, pow_succ', Module.End.mul_apply]
      exact hX (mulX_pow_mem hF hX hcodim (by omega) hw)
    simpa using add_mem this hu
  refine ⟨F.map ψ, ?_, ?_, ?_, heq⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hX hv, funLeft_mulX hL (hF hv)⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hY hv, funLeft_mulX_mulY hL f g hg (hF hv)⟩
  · have h := finrank_map_funLeft_add hL hF fun v hv h0 => heq ▸ ⟨hv, by
      show ψ v ∈ F.map ψ
      rw [show ψ v = 0 from h0]; exact zero_mem _⟩
    change finrank ℂ (F.map ψ) + L * n = _ at h
    omega

/-- The subspace `F` with its shift by `T` follows the pattern of `μ` under `z` and `η`. -/
def IsGoodLattice {V : Type*} [AddCommGroup V] [Module ℂ V] (μ : YoungDiagram) (T z : End ℂ V)
    (η : Dual ℂ V) (F : Submodule ℂ V) : Prop :=
  ∃ b : μ.cells → V, (∀ p, b p ∈ F) ∧ F = Submodule.span ℂ (range b) ⊔ F.map T ∧
    (∀ p, z (b p) - goodNext μ b p ∈ F.map T) ∧ ∀ p, η (b p) = diagValue p.1

/-- A subspace and its lattice follow the same patterns. -/
theorem isGoodLattice_untwist_iff (hn : 0 < n) (μ : YoungDiagram)
    (f g : Polynomial (PowerSeries ℂ))
    (hg : ∀ i < n, g.coeff i = PowerSeries.X ^ (n - i) * f.coeff i)
    {W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)} (hX : W ≤ W.comap (mulX (l + 1) n))
    (hY : W ≤ W.comap (mulY g (l + 1) n)) (hW : finrank ℂ W + l = (l + 1) * n) :
    IsGoodLattice μ (mulX L n) (mulX L n * mulY f L n)
        (LinearMap.proj (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)) (untwist hL W) ↔
      IsGoodLattice μ (mulX (l + 1) n) (mulY g (l + 1) n) (topCoeff (l + 1) n) W := by
  set ψ := LinearMap.funLeft ℂ ℂ (twistIndex hL)
  set F := untwist hL W
  obtain ⟨hFX, hFY⟩ := untwist_le_comap hL f g hg hX hY
  have hmap : ∀ {v}, v ∈ admissible L n → ψ (mulX L n v) = mulX (l + 1) n (ψ v) :=
    fun hv => funLeft_mulX hL hv
  -- what is zero in the coordinates of the twist is divisible by `x` in the lattice
  have hback : ∀ v ∈ admissible L n, ψ v ∈ W.map (mulX (l + 1) n) → v ∈ F.map (mulX L n) := by
    rintro v hv ⟨w, hw, e⟩
    obtain ⟨u, hu, rfl⟩ := exists_admissible_funLeft hL w
    obtain ⟨r, hr, hvr⟩ := exists_eq_mulX_pow hL (sub_mem hv (mulX_mem_admissible hu)) (by
      rw [map_sub, hmap hu]; exact sub_eq_zero.2 e.symm)
    refine ⟨u + (mulX L n ^ l) r, add_mem ⟨hu, hw⟩ (mulX_pow_mem inf_le_left hFX
      (finrank_untwist_add hL hW) (by omega) hr), ?_⟩
    rw [map_add, ← Module.End.mul_apply, ← pow_succ', ← hvr]
    abel
  have hfwd : ∀ v ∈ F.map (mulX L n), ψ v ∈ W.map (mulX (l + 1) n) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨ψ u, hu.2, (hmap hu.1).symm⟩
  have htop : ∀ v, topCoeff (l + 1) n (ψ v) = v (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) :=
    fun v => by simp [topCoeff, hn, ψ, twistIndex, LinearMap.funLeft_apply]
  constructor
  · rintro ⟨b, hb, hspan, hnext, hη⟩
    refine ⟨fun p => ψ (b p), fun p => (hb p).2, le_antisymm (fun w hw => ?_) ?_, fun p => ?_,
      fun p => (htop _).trans (hη p)⟩
    · obtain ⟨v, hv, rfl⟩ := exists_admissible_funLeft hL w
      have hvF : v ∈ F := ⟨hv, hw⟩
      rw [hspan] at hvF
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hvF
      rw [map_add]
      refine Submodule.add_mem_sup ?_ (hfwd t ht)
      rw [show range (fun p => ψ (b p)) = ψ '' range b from range_comp ψ b, Submodule.span_image]
      exact Submodule.mem_map_of_mem hs
    · refine sup_le (Submodule.span_le.2 (range_subset_iff.2 fun p => (hb p).2)) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hX hw
    · show mulY g (l + 1) n (ψ (b p)) - goodNext μ (fun q => ψ (b q)) p ∈ _
      rw [← funLeft_mulX_mulY hL f g hg (hb p).1, ← map_goodNext, ← map_sub]
      exact hfwd _ (hnext p)
  · rintro ⟨c, hc, hspan, hnext, hη⟩
    choose b hba hbc using fun p => exists_admissible_funLeft hL (c p)
    have hbF : ∀ p, b p ∈ F := fun p => ⟨hba p, show ψ (b p) ∈ W from (hbc p).symm ▸ hc p⟩
    have hfun : (fun p => ψ (b p)) = c := funext hbc
    refine ⟨b, hbF, le_antisymm (fun v hv => ?_) ?_, fun p => ?_,
      fun p => (htop _).symm.trans ((congrArg _ (hbc p)).trans (hη p))⟩
    · obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.1 (hspan ▸ hv.2)
      rw [← hfun, show range (fun p => ψ (b p)) = ψ '' range b from range_comp ψ b,
        Submodule.span_image] at hs
      obtain ⟨s, hs', rfl⟩ := hs
      have hsF : s ∈ F := Submodule.span_le.2 (range_subset_iff.2 hbF) hs'
      rw [← sub_add_cancel v s, add_comm]
      refine Submodule.add_mem_sup hs' (hback _ (sub_mem hv.1 hsF.1) ?_)
      rw [map_sub, ← e, add_sub_cancel_left]
      exact ht
    · refine sup_le (Submodule.span_le.2 (range_subset_iff.2 hbF)) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hFX hw
    · have hg' : goodNext μ b p ∈ F := by
        unfold goodNext
        split_ifs
        · exact hbF _
        · exact zero_mem _
      refine hback _ (sub_mem (mulX_mulY_mem_admissible f (hba p)) hg'.1) ?_
      rw [map_sub, funLeft_mulX_mulY hL f g hg (hba p), map_goodNext, hbc]
      simp only [show (fun q => ψ (b q)) = c from hfun]
      exact hnext p

end SkeinStructure.PlaneCurve

end
