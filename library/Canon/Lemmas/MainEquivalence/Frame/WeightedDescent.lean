import Canon.Lemmas.MainEquivalence.Frame.WeightedBound

/-!
# Cocycles of low degree are coboundaries

By descending induction on the order, the cocycles of low degree of the Koszul complex of the
operators of weighted coordinates are coboundaries.
-/

noncomputable section

open Module MvPolynomial

namespace DifferentialFrame

namespace Filtration

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M : Type*} [AddCommGroup M] [Module D M] (G : Φ.Filtration M)

open Classical in
/-- The class of an element of order less than `j` in degree `j - 1`. -/
def top : ℕ → M → G.Gr
  | 0, _ => 0
  | j + 1, x => if hx : x ∈ G.level (j + 1) then G.cls j ⟨x, hx⟩ else 0

theorem top_succ {j : ℕ} {x : M} (hx : x ∈ G.level (j + 1)) :
    G.top (j + 1) x = G.cls j ⟨x, hx⟩ := dif_pos hx

theorem exists_top (j : ℕ) : ∃ f : G.level j →+ G.Gr, ∀ x, f x = G.top j x := by
  rcases j with _ | j
  · exact ⟨0, fun _ => rfl⟩
  · exact ⟨G.cls j, fun x => (G.top_succ x.2).symm⟩

theorem top_sum {ι : Type*} (s : Finset ι) (z : ι → ℤ) {f : ι → M} {j : ℕ}
    (hf : ∀ i ∈ s, f i ∈ G.level j) :
    G.top j (∑ i ∈ s, z i • f i) = ∑ i ∈ s, z i • G.top j (f i) := by
  obtain ⟨F, hF⟩ := G.exists_top j
  rw [← Finset.sum_attach, ← Finset.sum_attach s]
  have h1 : F (∑ i : s, z i • ⟨f i, hf i i.2⟩) = ∑ i : s, z i • F ⟨f i, hf i i.2⟩ := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_zsmul F _ _
  simpa [hF] using h1

theorem top_sub {j : ℕ} {x y : M} (hx : x ∈ G.level j) (hy : y ∈ G.level j) :
    G.top j (x - y) = G.top j x - G.top j y := by
  obtain ⟨F, hF⟩ := G.exists_top j
  have := map_sub F ⟨x, hx⟩ ⟨y, hy⟩
  rwa [hF, hF, hF] at this

theorem top_eq_zero_iff {j : ℕ} {x : M} (hx : x ∈ G.level j) :
    G.top j x = 0 ↔ x ∈ G.level (j - 1) := by
  rcases j with _ | j
  · exact iff_of_true rfl hx
  · rw [G.top_succ hx, G.cls_eq_zero_iff, Nat.add_sub_cancel]

theorem C_smul_top (f : R) {j : ℕ} {x : M} (hx : x ∈ G.level j) :
    (C f : MvPolynomial (Fin n) R) • G.top j x = G.top j (Φ.coeff f • x) := by
  rcases j with _ | j
  · exact smul_zero _
  · rw [G.top_succ hx, G.top_succ (G.coeff_smul_mem f hx), G.C_smul_cls]

theorem op_smul_mem' (i : Fin n) {j : ℕ} {x : M} (hx : x ∈ G.level (j - 1)) :
    Φ.op i • x ∈ G.level j := by
  rcases j with _ | j
  · rw [Nat.zero_sub, G.level_zero, AddSubgroup.mem_bot] at hx
    rw [hx, smul_zero]
    exact zero_mem _
  · exact G.op_smul_mem i hx

theorem X_smul_top (i : Fin n) {j : ℕ} {x : M} (hx : x ∈ G.level (j - 1)) :
    (X i : MvPolynomial (Fin n) R) • G.top (j - 1) x = G.top j (Φ.op i • x) := by
  rcases j with _ | _ | j
  · exact smul_zero _
  · rw [Nat.sub_self, G.level_zero, AddSubgroup.mem_bot] at hx
    rw [hx, smul_zero, G.top_succ (zero_mem _)]
    exact (smul_zero _).trans (map_zero (G.cls 0)).symm
  · exact (congrArg _ (G.top_succ hx)).trans
      ((G.X_smul_cls i j ⟨x, hx⟩).trans (G.top_succ (G.op_smul_mem i hx)).symm)

/-- The part of degree `j - 1`. -/
def topPart : ℕ → G.Gr →+ G.Gr
  | 0 => 0
  | j + 1 => G.part j

theorem topPart_C_smul (f : R) (j : ℕ) (y : G.Gr) :
    G.topPart j ((C f : MvPolynomial (Fin n) R) • y) =
      (C f : MvPolynomial (Fin n) R) • G.topPart j y := by
  rcases j with _ | j
  · exact (smul_zero _).symm
  · exact G.part_C_smul f j y

theorem topPart_X_smul (i : Fin n) (j : ℕ) (y : G.Gr) :
    G.topPart j ((X i : MvPolynomial (Fin n) R) • y) =
      (X i : MvPolynomial (Fin n) R) • G.topPart (j - 1) y := by
  rcases j with _ | _ | j
  · exact (smul_zero _).symm
  · exact (G.part_X_smul_zero i y).trans (smul_zero _).symm
  · exact G.part_X_smul_succ i j y

theorem topPart_top (j : ℕ) (x : M) : G.topPart j (G.top j x) = G.top j x := by
  rcases j with _ | j
  · rfl
  · by_cases hx : x ∈ G.level (j + 1)
    · rw [G.top_succ hx]
      exact (G.part_cls j j _).trans (if_pos rfl)
    · rw [top, dif_neg hx, map_zero]

end Filtration

namespace WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A}
  {M : Type*} [AddCommGroup M] [Module D M] {G : Φ.Filtration M} {π : Set ℤ → M →+ M}

variable (W) in
/-- The number of operators of order one outside a set. -/
def ord (t : Finset (Fin n)) : ℕ := (tᶜ.filter fun i => 0 < W.weight i).card

theorem ord_erase_of_pos {t : Finset (Fin n)} {i : Fin n} (hi : i ∈ t) (hw : 0 < W.weight i) :
    W.ord (t.erase i) = W.ord t + 1 := by
  rw [ord, ord, Finset.compl_erase, Finset.filter_insert, if_pos hw, Finset.card_insert_of_notMem]
  simp [hi]

theorem ord_erase_of_nonpos {t : Finset (Fin n)} {i : Fin n} (hw : ¬0 < W.weight i) :
    W.ord (t.erase i) = W.ord t := by
  rw [ord, ord, Finset.compl_erase, Finset.filter_insert, if_neg hw]

theorem operator_smul_mem_level {P : ℕ} {t : Finset (Fin n)} {i : Fin n} (hi : i ∈ t) {x : M}
    (hx : x ∈ G.level (P - W.ord (t.erase i))) : W.operator i • x ∈ G.level (P - W.ord t) := by
  by_cases hw : 0 < W.weight i
  · rw [ord_erase_of_pos hi hw, ← Nat.sub_sub] at hx
    rw [W.operator_of_pos hw, sub_smul, ← W.coeff_algebraMap]
    exact sub_mem (G.op_smul_mem' i hx) (G.mono' (Nat.sub_le _ _) (G.coeff_smul_mem _ hx))
  · rw [ord_erase_of_nonpos hw] at hx
    rw [W.operator_of_nonpos hw]
    exact G.coeff_smul_mem _ hx

theorem lead_smul_top {P : ℕ} {t : Finset (Fin n)} {i : Fin n} (hi : i ∈ t) {x : M}
    (hx : x ∈ G.level (P - W.ord (t.erase i))) :
    W.lead i • G.top (P - W.ord (t.erase i)) x = G.top (P - W.ord t) (W.operator i • x) := by
  by_cases hw : 0 < W.weight i
  · rw [ord_erase_of_pos hi hw, ← Nat.sub_sub] at hx ⊢
    obtain ⟨f, hf⟩ := G.exists_top (P - W.ord t)
    have h1 := G.mono' (Nat.sub_le _ 1) (G.coeff_smul_mem (algebraMap A R (W.value i)) hx)
    have h2 := hf (⟨_, G.op_smul_mem' i hx⟩ - ⟨_, h1⟩)
    rw [map_sub, hf, hf, (G.top_eq_zero_iff h1).2 (G.coeff_smul_mem _ hx), sub_zero] at h2
    rw [lead, if_pos hw, G.X_smul_top i hx, W.operator_of_pos hw, sub_smul, ← W.coeff_algebraMap]
    exact h2
  · rw [ord_erase_of_nonpos hw] at hx ⊢
    rw [lead, if_neg hw, G.C_smul_top _ hx, W.operator_of_nonpos hw]

theorem topPart_lead_smul {P : ℕ} {t : Finset (Fin n)} {i : Fin n} (hi : i ∈ t) (y : G.Gr) :
    G.topPart (P - W.ord t) (W.lead i • y) =
      W.lead i • G.topPart (P - W.ord (t.erase i)) y := by
  by_cases hw : 0 < W.weight i
  · rw [ord_erase_of_pos hi hw, ← Nat.sub_sub, lead, if_pos hw, G.topPart_X_smul]
  · rw [ord_erase_of_nonpos hw, lead, if_neg hw, G.topPart_C_smul]

namespace IsWeightProjection

variable (h : W.IsWeightProjection G π)
include h

/-- The classes of elements of bounded degree have bounded degree. -/
theorem gr_top {m : ℤ} {x : M} (hx : x ∈ degreeLE G π m) (j : ℕ) :
    h.gr (Set.Iic m) (G.top j x) = G.top j x := by
  rcases j with _ | j
  · exact map_zero _
  by_cases hj : x ∈ G.level (j + 1)
  · rw [G.top_succ hj, gr_cls, G.cls_eq_cls_iff]
    have h1 : {i | (j : ℤ) + i ∈ Set.Iic m} = Set.Iic (m - j : ℤ) := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      omega
    have h2 := h.union (Set.Iic (m - j : ℤ)) (Set.Ioi (m - j : ℤ)) x (by
      rw [← Set.compl_Iic]
      exact disjoint_compl_right)
    rw [Set.Iic_union_Ioi] at h2
    obtain ⟨b, hb⟩ := h.exists_eq x
    rw [hb _ (Set.subset_univ _)] at h2
    change π _ x - x ∈ _
    rw [h1]
    nth_rewrite 2 [h2]
    rw [sub_add_cancel_left]
    exact neg_mem (mem_degreeLE.1 hx j)
  · rw [Filtration.top, dif_neg hj, map_zero]

/-- Classes of bounded degree come from elements of bounded degree. -/
theorem exists_top_eq {m : ℤ} {y : G.Gr} (hy : h.gr (Set.Iic m) y = y) (j : ℕ) :
    ∃ x ∈ degreeLE G π m, x ∈ G.level j ∧ G.top j x = G.topPart j y := by
  rcases j with _ | j
  · exact ⟨0, zero_mem _, zero_mem _, rfl⟩
  obtain ⟨x, hx⟩ := G.exists_eq_cls_part j y
  have h1 : {i | (j : ℤ) + i ∈ Set.Iic m} = Set.Iic (m - j : ℤ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    omega
  have h2 : π (Set.Iic (m - j : ℤ)) (x : M) ∈ G.level (j + 1) := h.mem x.2
  refine ⟨_, mem_degreeLE.2 fun p => ?_, h2, ?_⟩
  · rw [h.inter]
    obtain hp | hp := Nat.lt_or_ge j p
    · exact h.mem (G.mono' hp x.2)
    · rw [show Set.Ioi (m - p : ℤ) ∩ Set.Iic (m - j : ℤ) = ∅ from ?_, h.empty]
      · exact zero_mem _
      · ext i
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        omega
  · rw [G.top_succ h2]
    change _ = G.part j y
    rw [← hy, part_gr, ← hx, gr_cls]
    exact G.cls_congr rfl (by rw [h1])

variable [Module A M] [IsScalarTower A D M]

omit h in
variable (W M) in
/-- The operators of a module. -/
abbrev _root_.DifferentialFrame.WeightedCoordinates.toEnd (i : Fin n) : Module.End A M :=
  Algebra.lsmul A A M (W.operator i)

omit h in
variable (W M) in
theorem _root_.DifferentialFrame.WeightedCoordinates.commute_toEnd (i j : Fin n) :
    Commute (W.toEnd M i) (W.toEnd M j) := (W.commute_operator i j).map (Algebra.lsmul A A M)

/-- **In low degrees cocycles are coboundaries** of cochains of the same degree. -/
theorem exists_deriv_eq_of_mem {q : ℤ} (hq : ∀ z : Finset (Fin n) → G.Gr,
      Koszul.smulDeriv W.lead z = 0 →
        h.lower q z ∈ LinearMap.range (Koszul.smulDeriv (G := G.Gr) W.lead)) (P : ℕ) :
    ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ degreeLE G π (Koszul.shift W.drop q t)) →
      (∀ t, a t ∈ G.level (P - W.ord t)) → Koszul.deriv (W.toEnd M) a = 0 →
        ∃ c, (∀ t, c t ∈ degreeLE G π (Koszul.shift W.drop q t)) ∧
          Koszul.deriv (W.toEnd M) c = a := by
  induction P with
  | zero =>
    intro a _ ha _
    refine ⟨0, fun t => zero_mem _, (map_zero _).trans (funext fun t => ?_)⟩
    have h1 := ha t
    rw [Nat.zero_sub, G.level_zero, AddSubgroup.mem_bot] at h1
    exact h1.symm
  | succ P ih =>
    intro a ha ha' h0
    let z (t : Finset (Fin n)) : G.Gr := G.top (P + 1 - W.ord t) (a t)
    have hd (b : Finset (Fin n) → M) (hb : ∀ t, b t ∈ G.level (P + 1 - W.ord t))
        (t : Finset (Fin n)) : Koszul.deriv (W.toEnd M) b t ∈ G.level (P + 1 - W.ord t) ∧
          G.top (P + 1 - W.ord t) (Koszul.deriv (W.toEnd M) b t) =
            Koszul.smulDeriv W.lead (fun t => G.top (P + 1 - W.ord t) (b t)) t := by
      have h1 (i : Fin n) (hi : i ∈ t) := operator_smul_mem_level hi (hb (t.erase i))
      rw [Koszul.deriv_apply, Koszul.smulDeriv_apply]
      refine ⟨sum_mem fun i hi => zsmul_mem (h1 i hi) _, (G.top_sum _ _ h1).trans ?_⟩
      exact Finset.sum_congr rfl fun i hi => by rw [lead_smul_top hi (hb _)]
    have h1 : Koszul.smulDeriv W.lead z = 0 := funext fun t => by
      rw [← (hd a ha' t).2, h0]
      exact (G.top_eq_zero_iff (zero_mem _)).2 (zero_mem _)
    have h2 : h.lower q z = z := funext fun t => h.gr_top (ha t) _
    obtain ⟨y, hy⟩ := hq z h1
    have hy' : Koszul.smulDeriv W.lead (h.lower q y) = z := by
      rw [← h.lower_smulDeriv, hy, h2, h2]
    choose b hb hb' hby using fun t => h.exists_top_eq (m := Koszul.shift W.drop q t)
      (y := h.lower q y t) (by rw [lower, gr_inter, Set.inter_self]) (P + 1 - W.ord t)
    have hsq : Koszul.deriv (W.toEnd M) (Koszul.deriv (W.toEnd M) b) = 0 :=
      Koszul.deriv_deriv (W.commute_toEnd M) b
    have h3 (t : Finset (Fin n)) : (a - Koszul.deriv (W.toEnd M) b) t ∈
        degreeLE G π (Koszul.shift W.drop q t) := by
      refine sub_mem (ha t) ?_
      rw [Koszul.deriv_apply]
      exact sum_mem fun i hi => zsmul_mem
        (h.operator_smul_mem (Koszul.shift_erase W.drop q hi ▸ hb _)) _
    have h4 (t : Finset (Fin n)) : (a - Koszul.deriv (W.toEnd M) b) t ∈ G.level (P - W.ord t) := by
      rw [show P - W.ord t = P + 1 - W.ord t - 1 by omega, Pi.sub_apply,
        ← G.top_eq_zero_iff (sub_mem (ha' t) (hd b hb' t).1),
        G.top_sub (ha' t) (hd b hb' t).1, (hd b hb' t).2, sub_eq_zero]
      refine (G.topPart_top _ (a t)).symm.trans ?_
      change G.topPart _ (z t) = _
      rw [← hy', Koszul.smulDeriv_apply, Koszul.smulDeriv_apply, map_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [map_zsmul, topPart_lead_smul hi, hby]
    obtain ⟨c, hc', hc⟩ := ih _ h3 h4 (by rw [map_sub, h0, hsq, sub_zero])
    exact ⟨c + b, fun t => add_mem (hc' t) (hb t), by rw [map_add, hc, sub_add_cancel]⟩

/-- In low degrees cocycles are coboundaries of cochains of the same degree. -/
theorem exists_deriv_eq_of_shift {q : ℤ}
    (hq : ∀ z : Finset (Fin n) → G.Gr, Koszul.smulDeriv W.lead z = 0 →
      h.lower q z ∈ LinearMap.range (Koszul.smulDeriv (G := G.Gr) W.lead))
    (a : Finset (Fin n) → M) (ha : ∀ t, a t ∈ degreeLE G π (Koszul.shift W.drop q t))
    (h0 : Koszul.deriv (W.toEnd M) a = 0) :
    ∃ c, (∀ t, c t ∈ degreeLE G π (Koszul.shift W.drop q t)) ∧ Koszul.deriv (W.toEnd M) c = a := by
  choose p hp using fun t => G.exhaustive (a t)
  refine h.exists_deriv_eq_of_mem hq (∑ t, p t + n) a ha (fun t => G.mono' ?_ (hp t)) h0
  have h1 : p t ≤ ∑ t, p t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have h2 : W.ord t ≤ n := (Finset.card_le_univ _).trans (Fintype.card_fin n).le
  omega

end IsWeightProjection

end WeightedCoordinates

end DifferentialFrame

end
