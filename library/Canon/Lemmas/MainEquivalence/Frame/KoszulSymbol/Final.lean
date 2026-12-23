import Canon.Lemmas.MainEquivalence.Frame.KoszulSymbol.Main
import Mathlib.Data.Int.LeastGreatest

open CochainComplex

universe w

namespace Koszul

variable {n : ℕ} {M : Type w} [AddCommGroup M] {S G : Type*} [CommRing S] [AddCommGroup G]
  [Module S G] {κ : Fin n → ℕ} {η : Fin n → S} {K : ℤ → AddSubgroup M} {𝒢 : ℤ → AddSubgroup G}
  {σ : ℤ → M → G}

/-- A sum of values of the operators is a coboundary of the top degree. -/
theorem exists_deriv_eq_single {P : Type*} [Ring P] [Module P M] (u : Fin n → Module.End P M)
    (c : Fin n → M) : ∃ w : Finset (Fin n) → M, w Finset.univ = 0 ∧
      deriv u w = Pi.single Finset.univ (∑ i, u i (c i)) := by
  have he (i j : Fin n) (h : Finset.univ.erase i = Finset.univ.erase j) : i = j := by
    by_contra hij
    exact Finset.notMem_erase i Finset.univ (h ▸ Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
  refine ⟨fun t => ∑ i, if t = Finset.univ.erase i then koszulSign Finset.univ i • c i else 0,
    Finset.sum_eq_zero fun i _ => if_neg (Finset.erase_ne_self.2 (Finset.mem_univ i)).symm,
    funext fun t => ?_⟩
  rw [deriv_apply]
  obtain rfl | ht := eq_or_ne t Finset.univ
  · rw [Pi.single_eq_same]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (he i j h).symm) (by simp),
      if_pos rfl, map_zsmul, smul_smul, koszulSign_mul_self, one_smul]
  · rw [Pi.single_eq_of_ne ht]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.sum_eq_zero fun j _ => if_neg fun h => ht ?_, map_zero, smul_zero]
    rw [← Finset.card_eq_iff_eq_univ, ← Finset.card_erase_add_one hi, h,
      Finset.card_erase_add_one (Finset.mem_univ j), Finset.card_univ]

namespace IsSymbol

section Comm

variable {P : Type*} [CommRing P] [Module P M] {x : Fin n → P}
  (h : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ)
include h

theorem smul_top_eq_of_comm [IsNoetherianRing S] [Module.Finite S G] {b : ℤ}
    (hb : ∀ m > b, ∀ a ∈ K m, σ m a ∈ Ideal.span (Set.range η) • (⊤ : Submodule S G))
    (hx : ∀ a : M, ∃ c : Fin n → M, ∑ i, x i • c i = a) :
    Ideal.span (Set.range η) • (⊤ : Submodule S G) = ⊤ := by
  set J := Ideal.span (Set.range η)
  by_contra hJ
  obtain ⟨m, ⟨a, ha, haJ⟩, hm⟩ : ∃ m, (∃ a ∈ K m, σ m a ∉ J • (⊤ : Submodule S G)) ∧
      ∀ l, (∃ a ∈ K l, σ l a ∉ J • (⊤ : Submodule S G)) → l ≤ m := by
    refine Int.exists_greatest_of_bdd ⟨b, fun m ⟨a, ha, haJ⟩ => ?_⟩ ?_
    · exact not_lt.1 fun hm => haJ (hb m hm a ha)
    · by_contra! h'
      refine hJ (eq_top_iff.2 fun g _ => ?_)
      obtain ⟨y, rfl⟩ := h.isInternal.2 g
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | of l y =>
        obtain ⟨a, ha, hy⟩ := h.exists_symbol_eq y.2
        rw [DirectSum.coeAddMonoidHom_of, ← hy]
        exact h' l a ha
      | add y z hy hz => rw [map_add]; exact add_mem (hy trivial) (hz trivial)
  obtain ⟨s, hs, hsσ⟩ := h.exists_smul_symbol_eq (b := m) (fun l hl a ha => by
    by_contra h'
    exact absurd (hm l ⟨a, ha, h'⟩) (not_le.2 hl)) fun _ => 1
  obtain ⟨c, rfl⟩ := hx a
  obtain ⟨w, -, hw⟩ := exists_deriv_eq_single (fun i => LinearMap.lsmul P M (x i)) c
  change smulDeriv x w = Pi.single Finset.univ (∑ i, x i • c i) at hw
  have h1 : shift κ m Finset.univ = m := by simp [shift]
  obtain ⟨l, hl, hwl⟩ := h.exists_forall_mem w m
  obtain ⟨c', -, h2⟩ := h.exists_sub_mem_of_le hl (by simpa using hs) hsσ hwl fun t => by
    rw [hw]
    obtain rfl | ht := eq_or_ne t Finset.univ
    · rwa [Pi.single_eq_same, h1]
    · rw [Pi.single_eq_of_ne ht]
      exact zero_mem _
  have h3 := h.symbol_smulDeriv (a := w - smulDeriv x c') h2 Finset.univ
  rw [map_sub, smulDeriv_smulDeriv, sub_zero, hw, Pi.single_eq_same, h1, smulDeriv_apply] at h3
  refine haJ (h3 ▸ sum_mem fun i _ => zsmul_mem (Submodule.smul_mem_smul ?_ Submodule.mem_top) _)
  exact Ideal.subset_span (Set.mem_range_self i)

theorem mem_range_of_smul_top_eq [Module.Finite S G]
    (hG : Ideal.span (Set.range η) • (⊤ : Submodule S G) = ⊤) {q : ℤ}
    (hq : ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ K (shift κ q t)) → smulDeriv x a = 0 →
      a ∈ LinearMap.range (smulDeriv (G := M) x)) {w : Finset (Fin n) → M}
    (hw : smulDeriv x w = 0) : w ∈ LinearMap.range (smulDeriv (G := M) x) := by
  obtain ⟨s, hs, hsG⟩ := exists_smul_eq (T := (⊤ : Submodule S G)) Module.Finite.fg_top
    (J := Ideal.span (Set.range η)) ⟨(Set.finite_range η).toFinset, by simp⟩ Ideal.le_radical hG.ge
  obtain ⟨m, hm, hwm⟩ := h.exists_forall_mem w q
  obtain ⟨c, -, h1⟩ := h.exists_sub_mem_of_le hm hs (fun _ _ _ _ => hsG _ trivial) hwm fun t => by
    rw [hw]
    exact zero_mem _
  have h2 := hq (w - smulDeriv x c) h1 (by rw [map_sub, hw, smulDeriv_smulDeriv, sub_zero])
  simpa using add_mem h2 (LinearMap.mem_range_self (smulDeriv (G := M) x) c)

end Comm

section Ring

variable {R : Type*} [Ring R] [Module R M] {u : Fin n → Module.End R M}
  (hu : ∀ i j, Commute (u i) (u j)) (h : IsSymbol (fun i => u i) κ η K 𝒢 σ)

include hu in
/-- The operators are elements of a commutative ring. -/
theorem exists_commRing : ∃ (P : Type w) (_ : CommRing P) (_ : Module P M) (x : Fin n → P),
    (∀ i a, x i • a = u i a) ∧ ∀ w : Finset (Fin n) → M, smulDeriv x w = deriv u w := by
  have h1 : IsMulCommutative (Subring.closure (Set.range u)) := by
    refine Subring.isMulCommutative_closure ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hu i j
  open scoped IsMulCommutative in
  exact ⟨Subring.closure (Set.range u), inferInstance, inferInstance,
    fun i => ⟨u i, Subring.subset_closure ⟨i, rfl⟩⟩, fun _ _ => rfl, fun w => funext fun t => by
      rw [smulDeriv_apply, deriv_apply]
      rfl⟩

include hu h

/-- **The complex of the operators is exact** if their symbols generate the graded module. -/
theorem exists_deriv_eq_of_smul_top_eq [Module.Finite S G]
    (hG : Ideal.span (Set.range η) • (⊤ : Submodule S G) = ⊤) {q : ℤ}
    (hq : ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ K (shift κ q t)) → deriv u a = 0 →
      ∃ c, deriv u c = a) {w : Finset (Fin n) → M} (hw : deriv u w = 0) : ∃ c, deriv u c = w := by
  obtain ⟨P, _, _, x, hx, hd⟩ := exists_commRing hu
  have h' : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ := by simpa only [hx] using h
  obtain ⟨c, hc⟩ := h'.mem_range_of_smul_top_eq hG (q := q) (fun a ha h0 => by
    obtain ⟨c, hc⟩ := hq a ha (hd a ▸ h0)
    exact ⟨c, (hd c).trans hc⟩) ((hd w).trans hw)
  exact ⟨c, (hd c).symm.trans hc⟩

/-- **The complex of the operators is exact below the top** if in high degrees the symbols of the
operators generate the graded module. -/
theorem exists_deriv_eq [IsNoetherianRing S] [Module.Finite S G] [Module ℚ M]
    {v : Fin n → M →+ M} (hv : ∀ i j a, u i (v j a) = v j (u i a) + if i = j then a else 0) {b : ℤ}
    (hb : ∀ m > b, ∀ a ∈ K m, σ m a ∈ Ideal.span (Set.range η) • (⊤ : Submodule S G)) {q : ℤ}
    (hq : ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ K (shift κ q t)) → deriv u a = 0 →
      ∃ c, deriv u c = a) {w : Finset (Fin n) → M} (hw : deriv u w = 0) (h0 : w Finset.univ = 0) :
    ∃ c, deriv u c = w := by
  obtain ⟨P, _, _, x, hx, hd⟩ := exists_commRing hu
  have h' : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ := by simpa only [hx] using h
  obtain ⟨k, hk⟩ := h'.exists_forall_raise_mem_range hb (q := q) fun a ha h0 => by
    obtain ⟨c, hc⟩ := hq a ha (hd a ▸ h0)
    exact ⟨c, (hd c).trans hc⟩
  obtain ⟨c, hc⟩ := mem_range_of_raise_mem_range (x := x) (v := v)
    (fun i j a => by rw [hx, hx, hv]) hk ((hd w).trans hw) h0
  exact ⟨c, (hd c).symm.trans hc⟩

/-- **Operators whose values generate the group** have symbols which generate the graded module, if
they do so in high degrees. -/
theorem smul_top_eq [IsNoetherianRing S] [Module.Finite S G] {b : ℤ}
    (hb : ∀ m > b, ∀ a ∈ K m, σ m a ∈ Ideal.span (Set.range η) • (⊤ : Submodule S G))
    (hM : ∀ a : M, ∃ c : Fin n → M, ∑ i, u i (c i) = a) :
    Ideal.span (Set.range η) • (⊤ : Submodule S G) = ⊤ := by
  obtain ⟨P, _, _, x, hx, hd⟩ := exists_commRing hu
  have h' : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ := by simpa only [hx] using h
  exact h'.smul_top_eq_of_comm hb fun a => by simpa only [hx] using hM a

end Ring

end IsSymbol

end Koszul
