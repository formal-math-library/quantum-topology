/-
The mark of one half of an edge moved to the other half.
-/
import Canon.Lemmas.Jacobi.VogelLadder
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Value

/-!
# The mark of one half of an edge moved to the other half

Legs attached from the half-edge `h₁` are legs attached from the other half `h₀` with the cyclic
order reversed at each of their vertices, so a mark `f (x)` on `h₁` is the mark `f (-x)` on `h₀`.

## Main definitions

* `SkeinStructure.LoopExpansion.mergeCount`: all numbers of one edge moved to one half.

## Main results

* `SkeinStructure.LoopExpansion.closedValue_flip`: moving a mark does not change the value.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

open Beads

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
  {G : Diagram V L} (n : HalfEdge V L → ℕ) (h₀ : HalfEdge V L)

/-- The numbers `n` with those of the other half of the edge of `h₀` moved to `h₀`. -/
def mergeCount (G : Diagram V L) (n : HalfEdge V L → ℕ) (h₀ : HalfEdge V L) :
    HalfEdge V L → ℕ :=
  Function.update (Function.update n h₀ (n h₀ + n (G.pair h₀))) (G.pair h₀) 0

omit [Fintype V] [Fintype L] in
/-- The numbers after moving. -/
theorem mergeCount_values (G : Diagram V L) :
    mergeCount G n h₀ h₀ = n h₀ + n (G.pair h₀) ∧ mergeCount G n h₀ (G.pair h₀) = 0 ∧
      ∀ x, x ≠ h₀ → x ≠ G.pair h₀ → mergeCount G n h₀ x = n x := by
  refine ⟨?_, Function.update_self _ _ _, fun x hx hx' => ?_⟩
  · rw [mergeCount, Function.update_of_ne (G.pair_ne h₀).symm, Function.update_self]
  · rw [mergeCount, Function.update_of_ne hx', Function.update_of_ne hx]

omit [Fintype V] [Fintype L] in
/-- Only the emptied half loses legs. -/
theorem le_mergeCount {x : HalfEdge V L} (hx : x ≠ G.pair h₀) : n x ≤ mergeCount G n h₀ x := by
  by_cases h0 : x = h₀
  · subst h0
    exact (Nat.le_add_right _ _).trans_eq (mergeCount_values n x G).1.symm
  · rw [(mergeCount_values n h₀ G).2.2 x h0 hx]

/-- The vertices of the legs, numbered from `h₀`. -/
def mergeBead (β : Bead n) : Bead (mergeCount G n h₀) :=
  if h1 : β.1 = G.pair h₀ then
    ⟨h₀, ⟨n h₀ + n (G.pair h₀) - 1 - β.2.1, by
      have := lt_of_lt_of_eq β.2.2 (congrArg n h1)
      rw [(mergeCount_values n h₀ G).1]
      omega⟩⟩
  else ⟨β.1, ⟨β.2.1, β.2.2.trans_le (le_mergeCount n h₀ h1)⟩⟩

omit [Fintype V] [Fintype L] in
/-- The vertices correspond one to one. -/
theorem bijective_mergeBead : Function.Bijective (mergeBead (G := G) n h₀) := by
  obtain ⟨hv0, hv1, hv2⟩ := mergeCount_values n h₀ G
  constructor
  · rintro ⟨x, i⟩ ⟨y, j⟩ e
    have hi := i.2
    have hj := j.2
    unfold mergeBead at e
    split_ifs at e with h1 h2 h2
    · have e2 := congrArg (fun β : Bead (mergeCount G n h₀) => (β.2 : ℕ)) e
      simp only at e2 h1 h2
      subst h1 h2
      exact congrArg (Sigma.mk _) (Fin.ext (by omega))
    · have e1 := congrArg Sigma.fst e
      have e2 := congrArg (fun β : Bead (mergeCount G n h₀) => (β.2 : ℕ)) e
      simp only at e1 e2 h1 h2
      subst h1
      subst e1
      omega
    · have e1 := congrArg Sigma.fst e
      have e2 := congrArg (fun β : Bead (mergeCount G n h₀) => (β.2 : ℕ)) e
      simp only at e1 e2 h1 h2
      subst h2
      subst e1
      omega
    · exact bead_ext (congrArg Sigma.fst e :)
        (congrArg (fun β : Bead (mergeCount G n h₀) => (β.2 : ℕ)) e :)
  · rintro ⟨x, i⟩
    have hi := i.2
    by_cases h1 : x = G.pair h₀
    · subst h1
      omega
    by_cases h0 : x = h₀
    · subst h0
      by_cases hlt : i.1 < n x
      · refine ⟨⟨x, ⟨i.1, hlt⟩⟩, ?_⟩
        rw [mergeBead, dif_neg h1]
      · refine ⟨⟨G.pair x, ⟨n x + n (G.pair x) - 1 - i.1, by omega⟩⟩, ?_⟩
        rw [mergeBead, dif_pos rfl]
        exact bead_ext rfl (by simp only; omega)
    · exact ⟨⟨x, ⟨i.1, by rwa [← hv2 x h0 h1]⟩⟩, by rw [mergeBead, dif_neg h1]⟩

/-- The orders reversed at the vertices of the legs of the moved half. -/
def mergeTurn : V ⊕ Bead n → Equiv.Perm (Fin 3) :=
  Sum.elim (fun _ => 1) fun β => if β.1 = G.pair h₀ then Equiv.swap 1 2 else 1

/-- The identification of the half-edges. -/
def mergeHalf : BeadedHalfEdge n ≃ BeadedHalfEdge (mergeCount G n h₀) :=
  (slotsPerm (L ⊕ Bead n) (mergeTurn (G := G) n h₀)).trans (isoEquiv
    ((Equiv.refl V).sumCongr (Equiv.ofBijective _ (bijective_mergeBead n h₀)))
    ((Equiv.refl L).sumCongr (Equiv.ofBijective _ (bijective_mergeBead n h₀))))

omit [Fintype V] [Fintype L] in
/-- The graph with the legs moved to one half. -/
theorem attachGraph_mergeCount :
    attachGraph G (mergeCount G n h₀) = (attachGraph G n).map (mergeHalf n h₀) := by
  obtain ⟨hv0, hv1, hv2⟩ := mergeCount_values n h₀ G
  set m := mergeCount G n h₀ with hm
  set Θ := mergeHalf (G := G) n h₀ with hΘ
  have hp : G.pair (G.pair h₀) = h₀ := G.pair_pair h₀
  have hne : h₀ ≠ G.pair h₀ := (G.pair_ne h₀).symm
  have hΘold : ∀ x, Θ (oldHalf n x) = oldHalf m x := by rintro (⟨v, j⟩ | l) <;> rfl
  have hsame : ∀ (x : HalfEdge V L) (i : Fin (n x)) (hi : i.1 < m x), x ≠ G.pair h₀ →
      ∀ j : Fin 3, Θ (Sum.inl (Sum.inr ⟨x, i⟩, j)) = Sum.inl (Sum.inr ⟨x, ⟨i.1, hi⟩⟩, j) :=
    fun x i hi hx j => by simp [hΘ, mergeHalf, mergeTurn, mergeBead, hx]
  have hturn : ∀ (i : Fin (n (G.pair h₀))) (k : ℕ) (hk : k < m h₀),
      k + i.1 + 1 = n h₀ + n (G.pair h₀) → ∀ j : Fin 3,
      Θ (Sum.inl (Sum.inr ⟨G.pair h₀, i⟩, j)) =
        Sum.inl (Sum.inr ⟨h₀, ⟨k, hk⟩⟩, Equiv.swap 1 2 j) := fun i k hk e j => by
    have : (mergeBead n h₀ ⟨G.pair h₀, i⟩ : Bead m) = ⟨h₀, ⟨k, hk⟩⟩ := by
      rw [mergeBead, dif_pos rfl]
      exact bead_ext rfl (by simp only; omega)
    simp [hΘ, mergeHalf, mergeTurn, this]
  have hnleg : ∀ β : Bead n, Θ (Sum.inr (Sum.inr β)) = Sum.inr (Sum.inr (mergeBead n h₀ β)) :=
    fun β => rfl
  suffices h : (attachGraph G m).map Θ.symm = attachGraph G n by
    rw [← h, Diagram.map_map, Equiv.symm_trans_self]
    exact Diagram.ext fun _ => rfl
  have key : ∀ x y, attachFun G m (Θ x) = Θ y → ((attachGraph G m).map Θ.symm).pair x = y :=
    fun x y h => by
    rw [map_pair, Equiv.symm_symm, attachGraph_pair, h, Equiv.symm_apply_apply]
  refine eq_attachGraph G n _ (fun β => key _ _ ?_) (fun x i hi => key _ _ ?_)
    (fun x => key _ _ ?_) (fun x hx => key _ _ ?_)
  · rw [hnleg]
    have e : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    by_cases h : β.1 = G.pair h₀ <;> simp [hΘ, mergeHalf, mergeTurn, attachFun, h, e]
  · by_cases h1 : x = G.pair h₀
    · subst h1
      rw [hturn ⟨i, _⟩ (n h₀ + n (G.pair h₀) - 1 - i) (by omega) (by simp only; omega),
        hturn ⟨i + 1, hi⟩ (n h₀ + n (G.pair h₀) - 1 - (i + 1)) (by omega) (by simp only; omega)]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, attachFun, Fin.reduceEq, if_false]
      rw [dif_pos (by omega)]
      exact congrArg (fun β : Bead m => (Sum.inl (Sum.inr β, (1 : Fin 3)) : BeadedHalfEdge m))
        (bead_ext rfl (by simp only; omega))
    · have hmx : n x ≤ m x := le_mergeCount n h₀ h1
      rw [hsame x ⟨i, _⟩ (by simp only; omega) h1, hsame x ⟨i + 1, hi⟩ (by simp only; omega) h1]
      simp only [attachFun, Fin.reduceEq, if_false, if_true]
      rw [dif_pos (by omega)]
  · rw [hΘold, attachFun_oldHalf]
    by_cases h1 : x = G.pair h₀
    · subst h1
      rw [enter, dif_neg (by omega)]
      by_cases hn : 0 < n (G.pair h₀)
      · rw [dif_pos (by rw [hp, hv0]; omega), enter, dif_pos hn,
          hturn ⟨0, hn⟩ (m h₀ - 1) (by omega) (by simp only; omega), Equiv.swap_apply_right]
        exact congrArg (fun β : Bead m => (Sum.inl (Sum.inr β, (1 : Fin 3)) : BeadedHalfEdge m))
          (bead_ext hp (by simp only; rw [hp]))
      · by_cases hn0 : 0 < n h₀
        · rw [dif_pos (by rw [hp, hv0]; omega), enter, dif_neg hn, dif_pos (by rwa [hp]),
            hsame _ _ (by simp only; rw [hp, hv0]; omega) (fun e => hne (hp.symm.trans e))]
          exact congrArg (fun β : Bead m => (Sum.inl (Sum.inr β, (1 : Fin 3)) : BeadedHalfEdge m))
            (bead_ext rfl (by simp only; rw [hp, hv0]; omega))
        · rw [dif_neg (by rw [hp, hv0]; omega), enter, dif_neg hn, dif_neg (by rwa [hp]), hΘold]
    · by_cases h0 : x = h₀
      · subst h0
        by_cases hn0 : 0 < n x
        · rw [enter, dif_pos (by omega), enter, dif_pos hn0, hsame x _ (by simp only; omega) h1]
        · by_cases hn : 0 < n (G.pair x)
          · rw [enter, dif_pos (by omega), enter, dif_neg hn0, dif_pos hn,
              hturn _ 0 (by omega) (by simp only; omega), Equiv.swap_apply_left]
          · rw [enter, dif_neg (by omega), dif_neg (by omega), enter, dif_neg hn0, dif_neg hn,
              hΘold]
      · have hx0 : G.pair x ≠ h₀ := fun e => h1 (by rw [← e, G.pair_pair])
        have hx1 : G.pair x ≠ G.pair h₀ := fun e => h0 (G.pair_injective e)
        have hmx := hv2 x h0 h1
        have hmp := hv2 _ hx0 hx1
        rw [enter, enter]
        by_cases hn : 0 < n x
        · rw [dif_pos hn, dif_pos (by omega), hsame x _ (by simp only; omega) h1]
        · rw [dif_neg hn, dif_neg (c := 0 < m x) (by omega)]
          by_cases hn' : 0 < n (G.pair x)
          · rw [dif_pos hn', dif_pos (by omega), hsame _ _ (by simp only; omega) hx1]
            exact congrArg (fun β : Bead m => (Sum.inl (Sum.inr β, (1 : Fin 3)) : BeadedHalfEdge m))
              (bead_ext rfl (by simp only; omega))
          · rw [dif_neg hn', dif_neg (by omega), hΘold]
  · by_cases h1 : x = G.pair h₀
    · subst h1
      rw [hturn _ (n h₀) (by omega) (by simp only; omega), Equiv.swap_apply_left]
      simp only [attachFun, Fin.reduceEq, if_false]
      by_cases hn0 : 0 < n h₀
      · rw [dif_pos hn0, beyond, dif_pos (by rwa [hp]),
          hsame _ _ (by simp only; rw [hp, hv0]; omega) (fun e => hne (hp.symm.trans e))]
        exact congrArg (fun β : Bead m => (Sum.inl (Sum.inr β, (1 : Fin 3)) : BeadedHalfEdge m))
          (bead_ext hp.symm (by simp only; rw [hp]))
      · rw [dif_neg hn0, beyond, dif_neg (by rwa [hp]), hΘold, hp]
    · have hmx : n x ≤ m x := le_mergeCount n h₀ h1
      rw [hsame x _ (by simp only; omega) h1, attachFun]
      simp only [Fin.reduceEq, if_false, if_true]
      by_cases h0 : x = h₀
      · subst h0
        by_cases hn : 0 < n (G.pair x)
        · rw [dif_pos (by omega), beyond, dif_pos hn,
            hturn _ (n x) (by omega) (by simp only; omega), Equiv.swap_apply_left]
          exact congrArg (fun β : Bead m => (Sum.inl (Sum.inr β, (2 : Fin 3)) : BeadedHalfEdge m))
            (bead_ext rfl (by simp only; omega))
        · rw [dif_neg (by omega), beyond, dif_neg (by omega), beyond, dif_neg hn, hΘold]
      · have hx0 : G.pair x ≠ h₀ := fun e => h1 (by rw [← e, G.pair_pair])
        have hx1 : G.pair x ≠ G.pair h₀ := fun e => h0 (G.pair_injective e)
        have hmx := hv2 x h0 h1
        have hmp := hv2 _ hx0 hx1
        rw [dif_neg (by omega), beyond, beyond]
        by_cases hn' : 0 < n (G.pair x)
        · rw [dif_pos hn', dif_pos (by omega), hsame _ _ (by simp only; omega) hx1]
          exact congrArg (fun β : Bead m => (Sum.inl (Sum.inr β, (1 : Fin 3)) : BeadedHalfEdge m))
            (bead_ext rfl (by simp only; omega))
        · rw [dif_neg hn', dif_neg (by omega), hΘold]

variable {k : Type*} [CommRing k] {ℓ : ℕ}

/-- Moving the numbers of legs of one half to the other: one sign for each leg. -/
theorem closedTerm_mergeCount (p : LegPairs L) :
    closedTerm k ℓ G p (mergeCount G n h₀) =
      (-1 : k) ^ n (G.pair h₀) • closedTerm k ℓ G p n := by
  let : DecidableEq (L ⊕ Bead n) := inferInstance
  let : DecidableEq (L ⊕ Bead (mergeCount G n h₀)) := inferInstance
  let φ := Equiv.ofBijective _ (bijective_mergeBead (G := G) n h₀)
  let ψ := (Equiv.refl L).sumCongr φ
  have hsign : ((∏ v, Equiv.Perm.sign (mergeTurn (G := G) n h₀ v) : ℤˣ) : ℤ) =
      (-1) ^ n (G.pair h₀) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sigma]
    have : ∀ x, ∏ i : Fin (n x), Equiv.Perm.sign (mergeTurn (G := G) n h₀ (Sum.inr ⟨x, i⟩)) =
        if x = G.pair h₀ then (-1 : ℤˣ) ^ n x else 1 := fun x => by
      by_cases hx : x = G.pair h₀ <;> simp [mergeTurn, hx]
    rw [Finset.prod_congr rfl fun x _ => this x, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
    simp [mergeTurn]
  have hcls : (attachGraph G (mergeCount G n h₀)).cls k =
      (-1 : k) ^ n (G.pair h₀) • Space.relabelLegs k ψ ((attachGraph G n).cls k) := by
    rw [attachGraph_mergeCount, mergeHalf]
    refine Eq.trans (b := Space.relabelLegs k ψ
      (((attachGraph G n).conj (slotsPerm (L ⊕ Bead n) (mergeTurn (G := G) n h₀))).cls k)) ?_ ?_
    · rw [Space.relabelLegs_cls, ← Diagram.cls_relabel
        (Diagram.relabelLegs ψ ((attachGraph G n).conj (slotsPerm (L ⊕ Bead n)
          (mergeTurn (G := G) n h₀))))
        ((Equiv.refl V).sumCongr φ), Diagram.relabel, Diagram.relabelLegs,
        Diagram.map_map, Diagram.map_map]
      congr 2
      ext x
      rcases x with ⟨v, i⟩ | l <;> rfl
    · rw [cls_conj_slotsPerm, map_zsmul, hsign, ← Int.cast_smul_eq_zsmul k, Int.cast_pow,
        Int.cast_neg, Int.cast_one]
  have hcomm : ∀ x : L ⊕ Bead n, Sum.map p.1 id (ψ x) = ψ (Sum.map p.1 id x) := by
    rintro (l | β) <;> rfl
  unfold closedTerm
  rw [hcls, map_smul, Space.contract_relabelLegs k 0 ψ _ _ hcomm]
  simp only [map_smul]
  refine congrArg (fun y => (-1 : k) ^ n (G.pair h₀) •
    loopComponent k ℓ (colouredOpenAlgebra.toOpenLinear k y)) ?_
  exact openClass_relabelLegs _ _ _ (fun _ => rfl) _

/-- The marks with that of the other half of the edge of `h₀` moved to `h₀`. -/
def mergeMark (G : Diagram V L) (f : HalfEdge V L → PowerSeries k) (h₀ : HalfEdge V L) :
    HalfEdge V L → PowerSeries k :=
  Function.update (Function.update f h₀ (f h₀ * PowerSeries.rescale (-1) (f (G.pair h₀))))
    (G.pair h₀) 1

omit [Fintype V] [Fintype L] in
/-- The marks after moving. -/
theorem mergeMark_values (G : Diagram V L) (f : HalfEdge V L → PowerSeries k) :
    mergeMark G f h₀ h₀ = f h₀ * PowerSeries.rescale (-1) (f (G.pair h₀)) ∧
      mergeMark G f h₀ (G.pair h₀) = 1 ∧
      ∀ x, x ≠ h₀ → x ≠ G.pair h₀ → mergeMark G f h₀ x = f x := by
  refine ⟨?_, Function.update_self _ _ _, fun x hx hx' => ?_⟩
  · rw [mergeMark, Function.update_of_ne (G.pair_ne h₀).symm, Function.update_self]
  · rw [mergeMark, Function.update_of_ne hx', Function.update_of_ne hx]

/-- A product over the half-edges, the two halves of the edge of `h₀` taken apart. -/
theorem prod_halves {M : Type*} [CommMonoid M] (G : Diagram V L) (h₀ : HalfEdge V L)
    (F : HalfEdge V L → M) :
    ∏ x, F x = F h₀ * F (G.pair h₀) * ∏ x ∈ (Finset.univ.erase h₀).erase (G.pair h₀), F x := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ h₀), mul_assoc,
    ← Finset.mul_prod_erase (Finset.univ.erase h₀) _
      (Finset.mem_erase.2 ⟨G.pair_ne h₀, Finset.mem_univ _⟩)]

/-- A sum over the numbers of legs on the half-edges, of a function with one sign for each leg
moved to the other half of an edge: the mark of one half of an edge may be moved to the other. -/
theorem sum_mergeMark {M : Type*} [AddCommGroup M] [Module k M] (T : (HalfEdge V L → ℕ) → M)
    (h₀ : HalfEdge V L) (hT : ∀ n, T (mergeCount G n h₀) = (-1 : k) ^ n (G.pair h₀) • T n)
    (f : HalfEdge V L → PowerSeries k) (d : ℕ) :
    ∑ n ∈ (Fintype.piFinset fun _ : HalfEdge V L => Finset.range (d + 1)) with ∑ h, n h = d,
        (∏ h, PowerSeries.coeff (n h) (mergeMark G f h₀ h)) • T n =
      ∑ n ∈ (Fintype.piFinset fun _ : HalfEdge V L => Finset.range (d + 1)) with ∑ h, n h = d,
        (∏ h, PowerSeries.coeff (n h) (f h)) • T n := by
  set h₁ := G.pair h₀ with hh₁
  obtain ⟨hg0, hg1, hg2⟩ := mergeMark_values h₀ G f
  rw [← hh₁] at hg0 hg1 hg2
  have hne : h₁ ≠ h₀ := G.pair_ne h₀
  let rest := (Finset.univ.erase h₀).erase h₁
  let build : (HalfEdge V L → ℕ) → ℕ × ℕ → HalfEdge V L → ℕ := fun m x =>
    Function.update (Function.update m h₀ x.1) h₁ x.2
  have hsum : ∀ (m : HalfEdge V L → ℕ), ∑ x, m x = m h₀ + m h₁ + ∑ x ∈ rest, m x := fun m => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h₀), add_assoc,
      ← Finset.add_sum_erase (Finset.univ.erase h₀) _
        (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)]
  have hrest : ∀ x ∈ rest, x ≠ h₀ ∧ x ≠ h₁ := fun x hx =>
    ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩
  have hmsum : ∀ n : HalfEdge V L → ℕ, ∑ x, mergeCount G n h₀ x = ∑ x, n x := fun n => by
    obtain ⟨hv0, hv1, hv2⟩ := mergeCount_values n h₀ G
    rw [hsum, hsum n, hv0, hv1, add_zero,
      Finset.sum_congr rfl fun x hx => hv2 x (hrest x hx).1 (hrest x hx).2]
  have hbuild : ∀ m x, build m x h₀ = x.1 ∧ build m x h₁ = x.2 ∧
      ∀ y, y ≠ h₀ → y ≠ h₁ → build m x y = m y := fun m x =>
    ⟨by simp [build, hne.symm], by simp [build], fun y hy hy' => by simp [build, hy, hy']⟩
  have hmerge : ∀ m x, m h₁ = 0 → x.1 + x.2 = m h₀ → mergeCount G (build m x) h₀ = m :=
    fun m x hm1 hx => by
    obtain ⟨hv0, hv1, hv2⟩ := mergeCount_values (build m x) h₀ G
    obtain ⟨hb0, hb1, hb2⟩ := hbuild m x
    funext y
    by_cases h0 : y = h₀
    · rw [h0, hv0, ← hh₁, hb0, hb1, hx]
    by_cases h1 : y = h₁
    · rw [h1, hv1, hm1]
    · rw [hv2 y h0 h1, hb2 y h0 h1]
  have hterm : ∀ n : HalfEdge V L → ℕ, (∏ x, PowerSeries.coeff (n x) (f x)) •
      T n = ((∏ x ∈ rest, PowerSeries.coeff (n x) (f x)) *
        (PowerSeries.coeff (n h₀) (f h₀) *
          PowerSeries.coeff (n h₁) (PowerSeries.rescale (-1) (f h₁)))) •
        T (mergeCount G n h₀) := fun n => by
    rw [hT, smul_smul, prod_halves G h₀, PowerSeries.coeff_rescale, ← hh₁]
    refine congrArg (· • _) ?_
    have e : ((-1 : k) ^ n h₁) * (-1) ^ n h₁ = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (-(PowerSeries.coeff (n h₀) (f h₀) * PowerSeries.coeff (n h₁) (f h₁) *
      ∏ x ∈ rest, PowerSeries.coeff (n x) (f x))) * e
  have hR : ∀ m : HalfEdge V L → ℕ,
      (∏ x, PowerSeries.coeff (m x) (mergeMark G f h₀ x)) • T m =
        if m h₁ = 0 then ∑ x ∈ Finset.antidiagonal (m h₀),
          ((∏ y ∈ rest, PowerSeries.coeff (m y) (f y)) * (PowerSeries.coeff x.1 (f h₀) *
            PowerSeries.coeff x.2 (PowerSeries.rescale (-1) (f h₁)))) • T m
        else 0 := fun m => by
    rw [prod_halves G h₀, ← hh₁, hg0, hg1, PowerSeries.coeff_one,
      Finset.prod_congr rfl fun x hx => by rw [hg2 x (hrest x hx).1 (hrest x hx).2]]
    split_ifs
    · rw [← Finset.sum_smul, ← Finset.mul_sum, PowerSeries.coeff_mul, mul_one, mul_comm]
    · rw [mul_zero, zero_mul, zero_smul]
  rw [Finset.sum_congr rfl fun m _ => hR m,
    Finset.sum_congr rfl fun n _ => hterm n, ← Finset.sum_filter, Finset.sum_sigma']
  refine Finset.sum_bij' (fun mx _ => build mx.1 mx.2)
    (fun n _ => ⟨mergeCount G n h₀, (n h₀, n h₁)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, x⟩ hmx
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_antidiagonal] at hmx
    have hs : ∑ y, build m x y = d := by
      rw [← hmsum, hmerge m x hmx.1.2 hmx.2, hmx.1.1.2]
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun y => ?_, hs⟩
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (build m x i)) (Finset.mem_univ y)
    omega
  · intro n hn
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hn
    obtain ⟨hv0, hv1, -⟩ := mergeCount_values n h₀ G
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_antidiagonal]
    refine ⟨⟨⟨fun y => ?_, (hmsum n).trans hn.2⟩, hv1⟩, hv0.symm⟩
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (mergeCount G n h₀ i))
      (Finset.mem_univ y)
    have := hmsum n
    omega
  · rintro ⟨m, x⟩ hmx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at hmx
    obtain ⟨hb0, hb1, -⟩ := hbuild m x
    exact Sigma.ext (hmerge m x hmx.1.2 hmx.2) (heq_of_eq (Prod.ext hb0 hb1))
  · intro n _
    funext y
    obtain ⟨hb0, hb1, hb2⟩ := hbuild (mergeCount G n h₀) (n h₀, n h₁)
    by_cases h0 : y = h₀
    · rw [h0, hb0]
    by_cases h1 : y = h₁
    · rw [h1, hb1]
    · rw [hb2 y h0 h1, (mergeCount_values n h₀ G).2.2 y h0 h1]
  · rintro ⟨m, x⟩ hmx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at hmx
    obtain ⟨hb0, hb1, hb2⟩ := hbuild m x
    rw [hmerge m x hmx.1.2 hmx.2, hb0, hb1]
    refine congrArg (fun c => (c * _) • T m) ?_
    exact Finset.prod_congr (M := k) rfl fun y hy => by rw [hb2 y (hrest y hy).1 (hrest y hy).2]

/-- **Moving the mark of one half of an edge to the other half.** -/
theorem closedValue_flip (p : LegPairs L) (f : HalfEdge V L → PowerSeries k) (h₀ : HalfEdge V L)
    (d : ℕ) :
    closedValue k ℓ G p (mergeMark G f h₀) d = closedValue k ℓ G p f d :=
  sum_mergeMark (fun n => closedTerm k ℓ G p n) h₀ (fun n => closedTerm_mergeCount n h₀ p) f d

end SkeinStructure.LoopExpansion

end
