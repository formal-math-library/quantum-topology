import Canon.Lemmas.MainEquivalence.Frame.FilteredComplex
import Canon.Lemmas.MainEquivalence.Frame.FiltrationProduct
import Canon.Lemmas.MainEquivalence.ProjectiveLine.FiniteLength

/-!
# Lengths of symbols

The length at a prime of the symbols of a module with a good filtration bounds that of every
finitely generated module of symbols with respect to any other filtration. So it bounds the number
of elements of the module all relations of which have symbols in the prime.

## Main results

* `DifferentialFrame.Filtration.IsGood.lengthAt_le`
* `DifferentialFrame.exists_forall_card_le`
-/

noncomputable section

open Function Module MvPolynomial

namespace Module

variable {S : Type*} [CommRing S] (θ : Ideal S) [θ.IsPrime] {M : Type*} [AddCommGroup M]
  [Module S M]

/-- **Independent elements**: elements whose relations have all coefficients in a prime span a
module whose length at the prime is at least their number. -/
theorem card_le_lengthAt_span {ι : Type*} [DecidableEq ι] {v : ι → M} {s : Finset ι}
    (h : ∀ c : ι → S, ∑ i ∈ s, c i • v i = 0 → ∀ i ∈ s, c i ∈ θ) :
    (s.card : ℕ∞) ≤ lengthAt θ (Submodule.span S (v '' s)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hle : Submodule.span S (v '' s) ≤ Submodule.span S (v '' (insert i s : Finset ι)) :=
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (s.subset_insert i)))
    have hs := ih fun c hc j hj => by
      have h1 := h (fun j => if j = i then 0 else c j) (by
        rw [Finset.sum_insert hi, if_pos rfl, zero_smul, zero_add, ← hc]
        exact Finset.sum_congr rfl fun j hj => by
          rw [if_neg (ne_of_mem_of_not_mem hj hi)]) j
          (Finset.mem_insert_of_mem hj)
      rwa [if_neg (ne_of_mem_of_not_mem hj hi)] at h1
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      lengthAt_eq_add θ ((Submodule.span S (v '' s)).submoduleOf _),
      (Submodule.submoduleOfEquivOfLe hle).lengthAt_eq θ]
    refine add_le_add hs (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun h0 => ?_))
    obtain ⟨r, hr, hrv⟩ := (lengthAt_eq_zero_iff θ).1 h0 (Submodule.Quotient.mk ⟨v i,
      Submodule.subset_span ⟨i, Finset.mem_insert_self i s, rfl⟩⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrv
    replace hrv : r • v i ∈ Submodule.span S (v '' s) := hrv
    rw [Submodule.mem_span_image_finset_iff_exists_fun] at hrv
    obtain ⟨c, hc⟩ := hrv
    refine hr ?_
    have h1 := h (fun j => if hj : j ∈ s then - c ⟨j, hj⟩ else r) (by
      rw [Finset.sum_insert hi, dif_neg hi, ← hc, ← Finset.sum_coe_sort s, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by rw [dif_pos j.2, neg_smul, add_neg_cancel]) i
        (Finset.mem_insert_self i s)
    rwa [dif_neg hi] at h1

end Module

namespace DifferentialFrame.Filtration

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M : Type*} [AddCommGroup M] [Module D M] (θ : Ideal (MvPolynomial (Fin n) R)) [θ.IsPrime]

/-- **Two filtrations**, the first one contained in the second: the symbols for the second one of
elements whose degrees differ by at most `r`, and the symbols for the first one of elements whose
degrees differ by more. -/
private theorem lengthAt_add_eq {F G : Φ.Filtration M}
    (h : ∀ j, ∀ m ∈ F.level j, LinearMap.id (R := D) m ∈ G.level j) (r : ℕ) :
    lengthAt θ (LinearMap.range (F.lowerTarget G r LinearMap.id)) +
      lengthAt θ (LinearMap.range (F.lowerSource G (r + 1) LinearMap.id)) = lengthAt θ F.Gr := by
  induction r with
  | zero =>
    rw [← range_grMap_eq h, ← ker_grMap_eq h, add_comm, ← lengthAt_eq_ker_add_range]
  | succ r ih =>
    set L := LinearMap.range (F.lowerTarget G (r + 1) LinearMap.id)
    have hL : LinearMap.range (F.lowerTarget G r LinearMap.id) ≤ L :=
      monotone_range_lowerTarget F G LinearMap.id (Nat.le_succ r)
    obtain ⟨δ, h1, h2⟩ := exists_lengthAt_range_eq_add θ (F.lowerSource G (r + 1) LinearMap.id)
      (F.lowerTarget G (r + 1) LinearMap.id) (le_refl L)
    rw [map_ker_lowerTarget] at h1
    rw [map_ker_lowerSource, lengthAt_eq_zero (M := L ⧸ L.submoduleOf L) θ fun x => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact ⟨1, θ.ne_top_iff_one.1 (Ideal.IsPrime.ne_top ‹_›), by
        rw [one_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact x.2⟩, zero_add] at h2
    rw [← ih, h1, lengthAt_eq_add θ
      ((LinearMap.range (F.lowerTarget G r LinearMap.id)).submoduleOf L), h2,
      (Submodule.submoduleOfEquivOfLe hL).lengthAt_eq θ, add_assoc, add_comm δ]

/-- **The length of the symbols** for a good filtration bounds that of every finitely generated
module of symbols for any other filtration. -/
theorem IsGood.lengthAt_le {F G : Φ.Filtration M} (hF : F.IsGood)
    {T : Submodule (MvPolynomial (Fin n) R) G.Gr} (hT : T.FG) :
    lengthAt θ T ≤ lengthAt θ F.Gr := by
  obtain ⟨c, hc⟩ := hF.exists_le_shift G
  obtain ⟨F', hF', hl⟩ : ∃ F' : Φ.Filtration M, (∀ j, F'.level j = F.level (j - c)) ∧
      lengthAt θ F'.Gr = lengthAt θ F.Gr := by
    clear hc
    induction c with
    | zero => exact ⟨F, fun _ => rfl, rfl⟩
    | succ c ih =>
      obtain ⟨F', hF', hl⟩ := ih
      exact ⟨F'.raise, fun j => (hF' (j - 1)).trans (by rw [Nat.sub_sub, add_comm]),
        (F'.grRaise.lengthAt_eq θ).symm.trans hl⟩
  have h : ∀ j, ∀ m ∈ F'.level j, LinearMap.id (R := D) m ∈ G.level j := fun j m hm => by
    rw [hF'] at hm
    rcases le_total c j with hj | hj
    · have := hc _ hm
      rwa [Nat.sub_add_cancel hj] at this
    · rw [Nat.sub_eq_zero_of_le hj, F.level_zero, AddSubgroup.mem_bot] at hm
      rw [hm]
      exact zero_mem _
  have hmono := monotone_range_lowerTarget F' G LinearMap.id
  have key : ∀ y : G.Gr, ∃ r, y ∈ LinearMap.range (F'.lowerTarget G r LinearMap.id) := fun y => by
    induction y using G.gr_induction with
    | zero => exact ⟨0, zero_mem _⟩
    | add y z hy hz =>
      obtain ⟨r, hr⟩ := hy
      obtain ⟨s, hs⟩ := hz
      exact ⟨max r s, add_mem (hmono (le_max_left r s) hr) (hmono (le_max_right r s) hs)⟩
    | cls j x =>
      obtain ⟨r, hr⟩ := F'.exhaustive (x : M)
      have hx : (x : M) ∈ (F'.lowered G r LinearMap.id).level (j + r + 1) :=
        mem_lowered.2 ⟨F'.mono' (by omega) hr, G.mono' (by omega) x.2⟩
      exact ⟨r, (F'.lowered G r LinearMap.id).cls (j + r) ⟨x, hx⟩,
        (lowerTarget_cls _).trans (G.cls_congr (by omega) rfl)⟩
  obtain ⟨r, hr⟩ : ∃ r, T ≤ LinearMap.range (F'.lowerTarget G r LinearMap.id) := by
    obtain ⟨s, rfl⟩ := hT
    choose r hr using key
    exact ⟨s.sup r, Submodule.span_le.2 fun y hy => hmono (Finset.le_sup hy) (hr y)⟩
  rw [← hl, ← lengthAt_add_eq θ h r]
  exact (lengthAt_le_of_injective θ _ (Submodule.inclusion_injective hr)).trans le_self_add

end DifferentialFrame.Filtration

namespace DifferentialFrame

variable {R D M : Type*} [CommRing R] [IsNoetherianRing R] [Ring D] {n : ℕ}
  {Φ : DifferentialFrame R D n} [AddCommGroup M] [Module D M]

/-- **Independent elements** of a finitely generated module over the operators: at a prime that is
no proper specialisation in the characteristic variety their number is bounded. -/
theorem exists_forall_card_le [Module.Finite D M] {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hθ : ∀ θ' ∈ Φ.characteristicPrimes M, θ' ≤ θ → θ' = θ) :
    ∃ N : ℕ, ∀ (m : ℕ) (x : Fin m → M),
      (∀ (j : ℕ) (c : Fin m → D), (∀ a, c a ∈ Φ.orderLT (j + 1)) → ∑ a, c a • x a = 0 →
        ∀ a, Φ.symbol j (c a) ∈ θ.asIdeal) → m ≤ N := by
  obtain ⟨F, hF⟩ := exists_isGood Φ M
  have hfin : Module.Finite (MvPolynomial (Fin n) R) F.Gr := hF
  have hN : lengthAt θ.asIdeal F.Gr ≠ ⊤ := by
    refine lengthAt_ne_top_of_support (T := MvPolynomial (Fin n) R) θ.asIdeal fun q hq => ?_
    by_cases hqθ : q ≤ θ
    · rw [hθ q (by
        rw [hF.characteristicPrimes_eq]
        exact annihilator_le_of_mem_support hq) hqθ]
      exact lengthAt_quotient_self_ne_top _
    · obtain ⟨r, hr, hr'⟩ := SetLike.not_le_iff_exists.1 (show ¬ q.asIdeal ≤ θ.asIdeal from hqθ)
      rw [lengthAt_eq_zero θ.asIdeal fun m => ⟨r, hr', ?_⟩]
      · exact ENat.zero_ne_top
      · obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
        exact Ideal.Quotient.eq_zero_iff_mem.2 (q.asIdeal.mul_mem_right _ hr)
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hN
  refine ⟨N, fun m x hx => ?_⟩
  set X := Submodule.span D (Set.range x) with hX
  let G : Φ.Filtration X :=
    { level j :=
        { carrier := {w | ∃ Q : Fin m → D, (∀ a, Q a ∈ Φ.orderLT j) ∧ ∑ a, Q a • x a = w}
          zero_mem' := ⟨0, fun _ => zero_mem _, by simp⟩
          add_mem' := fun {w w'} ⟨P, hP, h⟩ ⟨P', hP', h'⟩ =>
            ⟨P + P', fun a => add_mem (hP a) (hP' a), by
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h, h']
              rfl⟩
          neg_mem' := fun {w} ⟨P, hP, h⟩ => ⟨- P, fun a => neg_mem (hP a), by
              simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, h]
              rfl⟩ }
      level_zero := by
        refine (AddSubgroup.eq_bot_iff_forall _).2 fun w ⟨P, hP, h⟩ => ?_
        simp only [orderLT_zero, AddSubgroup.mem_bot] at hP
        simp only [hP, zero_smul, Finset.sum_const_zero] at h
        exact Subtype.ext h.symm
      mono' := fun i j hij w ⟨P, hP, h⟩ => ⟨P, fun a => Φ.orderLT_mono hij (hP a), h⟩
      exhaustive := fun w => by
        obtain ⟨Q, hQ⟩ := (Submodule.mem_span_range_iff_exists_fun D).1 w.2
        choose d hd using fun a => Φ.exists_mem_orderLT (Q a)
        exact ⟨Finset.univ.sup d + 1, Q, fun a => Φ.orderLT_mono
          (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ a))) (hd a), hQ⟩
      smul_mem' := fun {a j P w} hP ⟨Q, hQ, h⟩ => ⟨fun b => P * Q b,
        fun b => Φ.mul_mem_orderLT hP (hQ b), by
          simp only [mul_smul, ← Finset.smul_sum, h]
          rfl⟩ }
  have hw (a : Fin m) : x a ∈ X := Submodule.subset_span ⟨a, rfl⟩
  have hw' (a : Fin m) : (⟨x a, hw a⟩ : X) ∈ G.level 1 := by
    classical
    exact ⟨Pi.single a 1, fun b => by
      obtain rfl | hb := eq_or_ne b a
      · rw [Pi.single_eq_same]
        exact Φ.one_mem_orderLT
      · rw [Pi.single_eq_of_ne hb]
        exact zero_mem _, by
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) (by simp),
        Pi.single_eq_same, one_smul]⟩
  have key := card_le_lengthAt_span θ.asIdeal (s := Finset.univ)
    (v := fun a => G.cls 0 ⟨⟨x a, hw a⟩, hw' a⟩) fun c hc a _ => by
      rw [← sum_homogeneousComponent (c a)]
      refine sum_mem fun j _ => ?_
      have h1 := congrArg (G.part j) hc
      simp only [map_zero, map_sum, G.part_smul_cls, Nat.zero_le, if_true, Nat.sub_zero,
        G.smul_cls (homogeneousComponent_isHomogeneous _ _)] at h1
      rw [← map_sum, G.cls_eq_zero_iff] at h1
      obtain ⟨Q, hQ, hQx⟩ := h1
      rw [add_zero] at hQ
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at hQx
      have h2 (a : Fin m) := homogeneousComponent_isHomogeneous j (c a)
      have h3 := hx j (fun a => Φ.nf (homogeneousComponent j (c a)) - Q a)
        (fun a => sub_mem (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT (h2 a)))
          (Φ.orderLT_mono (Nat.le_succ j) (hQ a)))
        (by simp only [sub_smul, Finset.sum_sub_distrib, hQx, sub_self]) a
      rwa [map_sub, Φ.symbol_eq_zero (hQ a), sub_zero, Φ.symbol_nf (h2 a)] at h3
  rw [Finset.card_univ, Fintype.card_fin] at key
  refine ENat.natCast_le_natCast.1 (hN ▸ key.trans ?_)
  exact ((hF.comap X.subtype X.subtype_injective).lengthAt_le _
    (Submodule.fg_span (Set.Finite.image _ (Finset.finite_toSet _)))).trans
      (lengthAt_le_of_injective _ _ (F.grComap_injective _ X.subtype_injective))

end DifferentialFrame
