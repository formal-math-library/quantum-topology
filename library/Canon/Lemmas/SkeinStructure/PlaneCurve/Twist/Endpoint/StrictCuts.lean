/-
Types at a cut as combinations of strict flags.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.StableCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Evaluation.Blocks

/-!
# Types at a cut by strict flags

Below an invariant subspace of a nilpotent operator the largest strict flag is that of the kernels
of the powers, above it that of the preimages.  It is the only strict flag of its dimensions, and
these dimensions give the two types.  So the strict flags of these dimensions count the subspaces
of these types and of types with larger kernels, and the types are combinations of strict flags.

## Main definitions

* `SkeinStructure.PlaneCurve.cutChain`: the largest strict flag through an invariant subspace.

## Main results

* `SkeinStructure.PlaneCurve.le_cutChain`.
* `SkeinStructure.PlaneCurve.exists_typeCut_eq_cutFlags`.
-/

open Set Module Matrix
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {n p : ℕ} {a : End ℂ (Fin n → ℂ)} {U : Submodule ℂ (Fin n → ℂ)}

/-- The kernels of the powers in `U`, and the preimages of `U` under the powers. -/
def cutChain (a : End ℂ (Fin n → ℂ)) (U : Submodule ℂ (Fin n → ℂ)) (i : Fin (2 * n + 1 + 1)) :
    Submodule ℂ (Fin n → ℂ) :=
  if (i : ℕ) ≤ n then U ⊓ LinearMap.ker (a ^ (i : ℕ)) else U.comap (a ^ ((i : ℕ) - n))

/-- The position of the subspace in its chain. -/
def cutPlace (n : ℕ) : Fin (2 * n + 1 + 1) := ⟨n, by omega⟩

/-- The powers of a nilpotent operator vanish from the dimension on. -/
theorem pow_eq_zero_of_isNilpotent (ha : IsNilpotent a) {k : ℕ} (hk : n ≤ k) : a ^ k = 0 := by
  obtain ⟨j, hj⟩ := ha
  have h := End.ker_pow_eq_ker_pow_finrank_of_le (f := a) (m := max j n)
    ((finrank_fin_fun (R := ℂ)).trans_le (le_max_right _ _))
  rw [show a ^ max j n = 0 from pow_eq_zero_of_le (le_max_left _ _) hj, LinearMap.ker_zero,
    finrank_fin_fun] at h
  exact pow_eq_zero_of_le hk (LinearMap.ker_eq_top.1 h.symm)

/-- The chain passes through its subspace. -/
theorem cutChain_cutPlace (ha : IsNilpotent a) : cutChain a U (cutPlace n) = U := by
  simp [cutChain, cutPlace, pow_eq_zero_of_isNilpotent ha le_rfl]

/-- The chain of an invariant subspace increases. -/
theorem cutChain_mono (hU : U ≤ U.comap a) : Monotone (cutChain a U) := by
  intro i j hij
  rw [Fin.le_def] at hij
  simp only [cutChain]
  split_ifs with hi hj hj
  · refine inf_le_inf_left _ fun v hv => ?_
    rw [LinearMap.mem_ker, ← Nat.sub_add_cancel hij, pow_add, End.mul_apply,
      LinearMap.mem_ker.1 hv, map_zero]
  · exact inf_le_left.trans (U.le_comap_pow_of_le_comap hU _)
  · omega
  · intro v hv
    rw [Submodule.mem_comap, show (j : ℕ) - n = (j - i : ℕ) + (i - n : ℕ) by omega, pow_add,
      End.mul_apply]
    exact U.le_comap_pow_of_le_comap hU _ hv

/-- The chain is a strict flag with the subspace at the cut. -/
theorem tupleSubspace_cutChain_mem_fibreFlags (ha : IsNilpotent a) (hU : U ≤ U.comap a) :
    tupleSubspace (cutChain a U) ∈ fibreFlags true (fun i => finrank ℂ (cutChain a U i))
      (cutPlace n) a U := by
  refine ⟨⟨cutChain a U, rfl, cutChain_mono hU, ?_, fun i => rfl, fun i => ?_,
    by rw [LinearMap.ker_zero]; exact le_top⟩, ?_⟩
  · simp only [cutChain, Fin.val_last]
    rw [if_neg (by omega), pow_eq_zero_of_isNilpotent ha (by omega), Submodule.comap_zero]
  · rw [if_pos rfl]
    rintro _ ⟨v, hv, rfl⟩
    rw [iSup_lt_eq (cutChain_mono hU) i]
    obtain ⟨i, hi⟩ := i
    rcases i with _ | i
    · simp only [cutChain, Nat.zero_le, if_true, pow_zero] at hv
      simp [show v = 0 by simpa using hv.2]
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      by_cases h : i + 1 ≤ n
      · simp only [cutChain, h, if_true, show i ≤ n by omega] at hv ⊢
        exact ⟨hU hv.1, by
          show (a ^ i) (a v) = 0
          rw [← End.mul_apply, ← pow_succ]
          exact hv.2⟩
      · simp only [cutChain, h, if_false] at hv
        by_cases h' : i ≤ n
        · simp only [cutChain, h', if_true, pow_eq_zero_of_isNilpotent ha (show n ≤ i by omega),
            LinearMap.ker_zero, inf_top_eq]
          simpa [show i + 1 - n = 1 by omega] using hv
        · simp only [cutChain, h', if_false, Submodule.mem_comap, ← End.mul_apply, ← pow_succ]
          rwa [show i - n + 1 = i + 1 - n by omega]
  · rw [flagMember_tupleSubspace, cutChain_cutPlace ha]

/-- **The chain is the largest strict flag**, among those that start with `⊥`. -/
theorem le_cutChain {d : Fin (2 * n + 1 + 1) → ℕ} (hd : d 0 = 0)
    {F : Fin (2 * n + 1 + 1) → Submodule ℂ (Fin n → ℂ)} (hF : Monotone F)
    (hdim : ∀ i, finrank ℂ (F i) = d i) (hstrict : ∀ i, (F i).map a ≤ ⨆ j, ⨆ _ : j < i, F j)
    (hr : F (cutPlace n) = U) (i : Fin (2 * n + 1 + 1)) : F i ≤ cutChain a U i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    rw [show F ⟨0, hi⟩ = ⊥ from Submodule.finrank_eq_zero.1 ((hdim _).trans hd)]
    exact bot_le
  | succ i ih =>
    have ih := ih (by omega)
    have hstep : ∀ v ∈ F ⟨i + 1, hi⟩, a v ∈ F ⟨i, by omega⟩ := fun v hv => by
      have := hstrict ⟨i + 1, hi⟩ ⟨v, hv, rfl⟩
      rwa [iSup_lt_eq hF, if_neg (Nat.succ_ne_zero i)] at this
    intro v hv
    have hav := ih (hstep v hv)
    simp only [cutChain] at hav ⊢
    by_cases h : i + 1 ≤ n
    · rw [if_pos (show i ≤ n by omega)] at hav
      rw [if_pos h]
      refine ⟨hr ▸ hF (show (⟨i + 1, hi⟩ : Fin (2 * n + 1 + 1)) ≤ cutPlace n from h) hv, ?_⟩
      show (a ^ (i + 1)) v = 0
      rw [pow_succ, End.mul_apply]
      exact hav.2
    · rw [if_neg h]
      by_cases h' : i ≤ n
      · rw [if_pos h'] at hav
        simpa [show i + 1 - n = 1 by omega] using hav.1
      · rw [if_neg h'] at hav
        rw [Submodule.mem_comap, show i + 1 - n = i - n + 1 by omega, pow_succ, End.mul_apply]
        exact hav

/-- The dimensions of a strict flag are at most those of the chain, and only the chain has its
dimensions. -/
theorem fibreFlags_dims_le {d : Fin (2 * n + 1 + 1) → ℕ} (hd : d 0 = 0)
    {P : Submodule ℂ (Fin (2 * n + 1 + 1) × Fin n → ℂ)}
    (hP : P ∈ fibreFlags true d (cutPlace n) a U) :
    (∀ i, d i ≤ finrank ℂ (cutChain a U i)) ∧
      ((∀ i, d i = finrank ℂ (cutChain a U i)) → P = tupleSubspace (cutChain a U)) := by
  obtain ⟨⟨F, rfl, hF, -, hdim, hs, -⟩, hr⟩ := hP
  rw [flagMember_tupleSubspace] at hr
  have hle := le_cutChain (a := a) hd hF hdim (fun i => by simpa using hs i) hr
  refine ⟨fun i => (hdim i).symm.trans_le (Submodule.finrank_mono (hle i)), fun h => ?_⟩
  rw [show F = cutChain a U from funext fun i =>
    Submodule.eq_of_le_of_finrank_eq (hle i) ((hdim i).trans (h i))]

/-- The chain starts with `⊥`. -/
theorem finrank_cutChain_zero : finrank ℂ (cutChain a U 0) = 0 := by
  have h : cutChain a U 0 = ⊥ := by simp [cutChain, Module.End.one_eq_id]
  rw [h, finrank_bot]

/-- A nilpotent operator has one strict flag of the dimensions of the chain. -/
theorem subspaceChi_fibreFlags_cutChain (ha : IsNilpotent a) (hU : U ≤ U.comap a) :
    subspaceChi (fibreFlags true (fun i => finrank ℂ (cutChain a U i)) (cutPlace n) a U) = 1 := by
  have h := eq_singleton_iff_unique_mem.2 ⟨tupleSubspace_cutChain_mem_fibreFlags ha hU,
    fun P hP => (fibreFlags_dims_le finrank_cutChain_zero hP).2 fun _ => rfl⟩
  rw [h, subspaceChi, image_singleton, chi_singleton]

/-- The dimensions of the chain give the two types. -/
theorem types_eq_of_finrank_cutChain_eq {N N' : End ℂ (Fin n → ℂ)} {x y x' y' : MvPolynomial ℕ ℤ}
    {p' : ℕ} (hN : IsTypeModel p N x y) (hN' : IsTypeModel p' N' x' y')
    (h : ∀ i, finrank ℂ (cutChain N (coordPiece n p) i) =
      finrank ℂ (cutChain N' (coordPiece n p') i)) : x = x' ∧ y = y' := by
  obtain ⟨hnil, hp, hs, rfl, rfl⟩ := hN
  obtain ⟨hnil', hp', hs', rfl, rfl⟩ := hN'
  obtain rfl : p = p' := by
    have := h (cutPlace n)
    rwa [cutChain_cutPlace hnil, cutChain_cutPlace hnil', hp, hp'] at this
  set U := coordPiece n p
  have hker : ∀ k, finrank ℂ (LinearMap.ker ((N.restrict hs : End ℂ U) ^ k)) =
      finrank ℂ (LinearMap.ker ((N'.restrict hs' : End ℂ U) ^ k)) := fun k => by
    have e : ∀ {M : End ℂ (Fin n → ℂ)} (hM : U ≤ U.comap M),
        finrank ℂ (LinearMap.ker ((M.restrict hM : End ℂ U) ^ k)) =
          finrank ℂ (U ⊓ LinearMap.ker (M ^ k) : Submodule ℂ (Fin n → ℂ)) := fun {M} hM => by
      rw [← (Submodule.comapSubtypeEquivOfLe
          (inf_le_left : U ⊓ LinearMap.ker (M ^ k) ≤ U)).finrank_eq]
      refine LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ ?_)
      rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq, Module.End.pow_restrict,
        LinearMap.ker_restrict]
    rw [e hs, e hs']
    by_cases hk : k ≤ n
    · have c : ∀ M : End ℂ (Fin n → ℂ),
          cutChain M U ⟨k, by omega⟩ = U ⊓ LinearMap.ker (M ^ k) := fun M => if_pos hk
      have := h ⟨k, by omega⟩
      rwa [c, c] at this
    · rw [pow_eq_zero_of_isNilpotent hnil (by omega), pow_eq_zero_of_isNilpotent hnil' (by omega)]
  have hcoker : ∀ k, finrank ℂ (LinearMap.ker ((U.mapQ U N hs) ^ k)) =
      finrank ℂ (LinearMap.ker ((U.mapQ U N' hs') ^ k)) := fun k => by
    have e : ∀ {M : End ℂ (Fin n → ℂ)} (hM : U ≤ U.comap M),
        finrank ℂ (LinearMap.ker ((U.mapQ U M hM) ^ k)) + finrank ℂ U =
          finrank ℂ (U.comap (M ^ k)) := fun {M} hM => by
      rw [← Submodule.mapQ_pow U hM k, Submodule.ker_mapQ, finrank_map_mkQ_add,
        sup_eq_left.2 (U.le_comap_pow_of_le_comap hM k)]
    have e₁ := e hs
    have e₂ := e hs'
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, pow_zero]
    by_cases hk : k ≤ n + 1
    · have c : ∀ M : End ℂ (Fin n → ℂ), cutChain M U ⟨n + k, by omega⟩ = U.comap (M ^ k) :=
        fun M => (if_neg (show ¬ n + k ≤ n by omega)).trans (by simp only [Nat.add_sub_cancel_left])
      have := h ⟨n + k, by omega⟩
      rw [c, c] at this
      omega
    · rw [pow_eq_zero_of_isNilpotent hnil (by omega : n ≤ k)] at e₁
      rw [pow_eq_zero_of_isNilpotent hnil' (by omega : n ≤ k)] at e₂
      omega
  have hrange : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      {f f' : End ℂ V}, (∀ k, finrank ℂ (LinearMap.ker (f ^ k)) =
        finrank ℂ (LinearMap.ker (f' ^ k))) →
      ∀ k, finrank ℂ (LinearMap.range (f ^ k)) = finrank ℂ (LinearMap.range (f' ^ k)) :=
    fun {V} _ _ _ {f f'} hf k => by
      have := (f ^ k).finrank_range_add_finrank_ker
      have := (f' ^ k).finrank_range_add_finrank_ker
      have := hf k
      omega
  exact ⟨blockProd_eq_of_finrank_range_eq _ (Module.End.isNilpotent.restrict hs hnil)
      (Module.End.isNilpotent.restrict hs' hnil') rfl (hrange hker),
    blockProd_eq_of_finrank_range_eq _ (Module.End.IsNilpotent.mapQ hs hnil)
      (Module.End.IsNilpotent.mapQ hs' hnil') rfl (hrange hcoker)⟩

/-- **On nilpotent pairs a type at the cut is a combination of strict flags.** -/
theorem exists_typeCut_eq_cutFlags (n : ℕ) (x y : MvPolynomial ℕ ℤ) :
    ∃ c : (Σ m : ℕ, (Fin (m + 1) → ℕ) × Fin (m + 1)) →₀ ℤ,
      ∀ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)), IsNilpotent a →
        subspaceChi (typeCutSet a η x y) =
          c.sum fun q k => k * subspaceChi (cutFlags true q.2.1 q.2.2 a η) := by
  classical
  by_cases hxy : ∃ p, ∃ N : End ℂ (Fin n → ℂ), IsTypeModel p N x y
  swap
  · refine ⟨0, fun a η ha => ?_⟩
    rw [show typeCutSet a η x y = ∅ from eq_empty_of_forall_notMem fun U ⟨_, hU, hx, hy⟩ => by
      obtain ⟨M, N, -, hN, -⟩ :=
        exists_cutModel true (fun _ : Fin 1 => 0) 0 (.inr ha) hU
      exact hxy ⟨_, N, hx ▸ hy ▸ hN⟩]
    simp [subspaceChi, chi_empty]
  obtain ⟨p, N, hN⟩ := hxy
  suffices ∀ b p (N : End ℂ (Fin n → ℂ)) x y, IsTypeModel p N x y →
      (2 * n + 1 + 1) * n - ∑ i, finrank ℂ (cutChain N (coordPiece n p) i) = b →
      ∃ c : (Σ m : ℕ, (Fin (m + 1) → ℕ) × Fin (m + 1)) →₀ ℤ,
        ∀ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)), IsNilpotent a →
          subspaceChi (typeCutSet a η x y) =
            Finsupp.linearCombination ℤ
              (fun q : Σ m : ℕ, (Fin (m + 1) → ℕ) × Fin (m + 1) =>
                subspaceChi (cutFlags true q.2.1 q.2.2 a η)) c by
    obtain ⟨c, hc⟩ := this _ p N x y hN rfl
    exact ⟨c, fun a η ha => by
      simpa [Finsupp.linearCombination_apply, smul_eq_mul] using hc a η ha⟩
  clear hN N p x y
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro p N x y hN hb
  obtain ⟨hnil, hp, hs, hx, hy⟩ := id hN
  set U := coordPiece n p
  set d := fun i => finrank ℂ (cutChain N U i) with hd
  have hdr : d (cutPlace n) = p :=
    (congrArg (fun W : Submodule ℂ (Fin n → ℂ) => finrank ℂ W) (cutChain_cutPlace hnil)).trans hp
  have hone : fibreValue true d (cutPlace n) n x y = 1 := by
    rw [fibreValue_eq true d (cutPlace n) (N := N) (hdr.symm ▸ hN), hdr]
    exact subspaceChi_fibreFlags_cutChain hnil hs
  set T := typeSet n ×ˢ typeSet n
  have hmem : (x, y) ∈ T := by
    have := types_mem_typeSet hs
    rw [Fintype.card_fin, hx, hy] at this
    exact Finset.mem_product.2 this
  have hother : ∀ q ∈ T.erase (x, y),
      ∃ c : (Σ m : ℕ, (Fin (m + 1) → ℕ) × Fin (m + 1)) →₀ ℤ,
        ∀ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)), IsNilpotent a →
          fibreValue true d (cutPlace n) n q.1 q.2 * subspaceChi (typeCutSet a η q.1 q.2) =
            Finsupp.linearCombination ℤ
              (fun q : Σ m : ℕ, (Fin (m + 1) → ℕ) × Fin (m + 1) =>
                subspaceChi (cutFlags true q.2.1 q.2.2 a η)) c := fun q hq => by
    by_cases h0 : fibreValue true d (cutPlace n) n q.1 q.2 = 0
    · exact ⟨0, fun _ _ _ => by simp [h0]⟩
    have hex : ∃ N' : End ℂ (Fin n → ℂ), IsTypeModel (d (cutPlace n)) N' q.1 q.2 := by
      by_contra h
      exact h0 (by rw [fibreValue, dif_neg h])
    obtain ⟨N', hN'⟩ := hex
    rw [hdr] at hN'
    obtain ⟨P, hP⟩ : (fibreFlags true d (cutPlace n) N' U).Nonempty := by
      by_contra h
      refine h0 ?_
      rw [fibreValue_eq true d (cutPlace n) (N := N') (hdr.symm ▸ hN'), hdr]
      simp [U, Set.not_nonempty_iff_eq_empty.1 h, subspaceChi, chi_empty]
    have hle := (fibreFlags_dims_le finrank_cutChain_zero hP).1
    have hlt : ∑ i, d i < ∑ i, finrank ℂ (cutChain N' U i) := by
      refine Finset.sum_lt_sum (fun i _ => hle i) ?_
      by_contra h
      simp only [Finset.mem_univ, true_and, not_exists, not_lt] at h
      obtain ⟨h1, h2⟩ := types_eq_of_finrank_cutChain_eq hN hN' fun i =>
        le_antisymm (hle i) (h i)
      exact (Finset.mem_erase.1 hq).1 (Prod.ext h1.symm h2.symm)
    have hB : ∑ i, finrank ℂ (cutChain N' U i) ≤ (2 * n + 1 + 1) * n :=
      (Finset.sum_le_card_nsmul _ _ n fun i _ =>
        (Submodule.finrank_le _).trans_eq (finrank_fin_fun ℂ)).trans_eq (by simp)
    obtain ⟨c, hc⟩ := ih _ (by simp only [d, U] at hlt hB hb ⊢; omega) p N' q.1 q.2 hN' rfl
    exact ⟨fibreValue true d (cutPlace n) n q.1 q.2 • c, fun a η ha => by
      rw [map_smul, smul_eq_mul, hc a η ha]⟩
  choose c hc using hother
  refine ⟨Finsupp.single ⟨2 * n + 1, d, cutPlace n⟩ 1 - ∑ q ∈ (T.erase (x, y)).attach, c q.1 q.2,
    fun a η ha => ?_⟩
  have hsum := subspaceChi_cutFlags_eq_sum_types true d (cutPlace n) (Or.inr ha) η
  rw [← Finset.add_sum_erase _ _ hmem, hone, one_mul, ← Finset.sum_attach] at hsum
  rw [map_sub, map_sum, Finsupp.linearCombination_single, one_smul, hsum]
  simp only [← hc _ _ a η ha, add_sub_cancel_right, T]

end SkeinStructure.PlaneCurve

end
