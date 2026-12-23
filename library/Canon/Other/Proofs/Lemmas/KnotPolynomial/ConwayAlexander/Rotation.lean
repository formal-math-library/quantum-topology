import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Function
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Matrix
import Mathlib.Tactic.Linarith

/-!
# Smoothing two interlaced crossings keeps the writhe of the ascending pattern

By Whitney's formula the writhe of the ascending pattern of a knot state is its rotation number
up to a constant, so smoothings that keep one component keep it. It is enough to show this for
two interlaced crossings, where it says that two loops in a flat diagram have intersection number
zero: the winding number of the first loop returns to its value along the second.
-/

noncomputable section

namespace Canon

namespace SkeinState

variable {X : Type*} [DecidableEq X]

/-- The writhe of the pattern that is ascending along a list. -/
def ascendingWrithe (S : Finset X) (l : List (X × Bool)) : ℤ :=
  stateWrithe S (ascendingPattern l)

variable {σ : Equiv.Perm (X × Bool)} {S : Finset X}

omit [DecidableEq X] in
/-- A function changes along a path by the sum of its changes at the visits. -/
lemma IsPath.sub_eq_sum {A : Type*} [AddCommGroup A] (L : X × Bool → A) {v w : X × Bool}
    {m : List (X × Bool)} (h : IsPath σ v m w) :
    L w - L v = (m.map fun a => L (σ a) - L a).sum := by
  induction m generalizing v with
  | nil => obtain rfl : v = w := h; simp
  | cons a m ih =>
    obtain ⟨rfl, h⟩ := h
    rw [List.map_cons, List.sum_cons, ← ih h]
    abel

variable [Fintype X]

/-- Two interlaced crossings of a flat knot state may be smoothed: one component is left and the
writhe of the ascending pattern is unchanged. -/
theorem ascendingWrithe_smooth_pair (hflat : IsFlat σ S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) {b c : Bool} {P Q R M N : List (X × Bool)}
    (hts : IsTraversal σ
      [P ++ (x, b) :: (Q ++ (y, c) :: (R ++ (x, !b) :: (M ++ (y, !c) :: N)))]) :
    IsTraversal (smoothPerm (smoothPerm σ x) y)
        [P ++ (x, b) :: (M ++ (y, !c) :: (R ++ (x, !b) :: (Q ++ (y, c) :: N)))] ∧
      ascendingWrithe ((S.erase x).erase y)
          (P ++ (x, b) :: (M ++ (y, !c) :: (R ++ (x, !b) :: (Q ++ (y, c) :: N)))) =
        ascendingWrithe S
          (P ++ (x, b) :: (Q ++ (y, c) :: (R ++ (x, !b) :: (M ++ (y, !c) :: N)))) := by
  set l₁ := P ++ (x, b) :: (Q ++ (y, c) :: (R ++ (x, !b) :: (M ++ (y, !c) :: N))) with hl₁
  set l₂ := P ++ (x, b) :: (M ++ (y, !c) :: (R ++ (x, !b) :: (Q ++ (y, c) :: N))) with hl₂
  set τ := smoothPerm (smoothPerm σ x) y
  have hnd : l₁.Nodup := by simpa using hts.nodup
  have hall : ∀ v, v ∈ l₁ := by simpa using hts.complete
  have hperm : l₂.Perm l₁ := List.perm_iff_count.2 fun a => by
    simp only [hl₁, hl₂, List.count_append, List.count_cons]
    omega
  have hnd₂ : l₂.Nodup := hperm.nodup_iff.2 hnd
  -- where the visits at `x` and at `y` lie
  have hatx : ∀ v : X × Bool, v.1 = x → v = (x, b) ∨ v = (x, !b) := by
    rintro ⟨z, d⟩ (rfl : z = x); cases b <;> cases d <;> simp
  have haty : ∀ v : X × Bool, v.1 = y → v = (y, c) ∨ v = (y, !c) := by
    rintro ⟨z, d⟩ (rfl : z = y); cases c <;> cases d <;> simp
  have hne : ∀ v ∈ P ++ Q ++ R ++ M ++ N, v.1 ≠ x ∧ v.1 ≠ y := by
    intro v hv
    have hp : l₁.Perm ([(x, b), (x, !b), (y, c), (y, !c)] ++ (P ++ Q ++ R ++ M ++ N)) :=
      List.perm_iff_count.2 fun a => by
        simp only [hl₁, List.count_append, List.count_cons, List.count_nil]
        omega
    have hdis : ∀ a ∈ [(x, b), (x, !b), (y, c), (y, !c)], a ∉ P ++ Q ++ R ++ M ++ N :=
      fun a ha hmem => (List.nodup_append.1 (hp.nodup_iff.1 hnd)).2.2 a ha a hmem rfl
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rcases hatx v e with rfl | rfl <;> exact hdis _ (by simp) hv
    · rcases haty v e with rfl | rfl <;> exact hdis _ (by simp) hv
  simp only [List.mem_append] at hne
  have hτ : ∀ v : X × Bool, v.1 ≠ x → v.1 ≠ y → τ v = σ v := fun v h h' => by
    rw [smoothPerm_apply_of_ne h', smoothPerm_apply_of_ne h]
  have hτx : ∀ d, τ (x, d) = σ (x, !d) := fun d => by
    rw [smoothPerm_apply_of_ne (by simpa using hxy), smoothPerm_apply_visit]
  have hτy : ∀ d, τ (y, d) = σ (y, !d) := fun d => by
    rw [smoothPerm_apply_visit, smoothPerm_apply_of_ne (by simpa using hxy.symm)]
  -- the five arcs
  obtain ⟨-, v₀, hpath⟩ := hts.isBlock l₁ (by simp)
  obtain ⟨a₁, hP, rfl, h₁⟩ := (isPath_append (l := P)).1 hpath
  obtain ⟨a₂, hQ, rfl, h₂⟩ := (isPath_append (l := Q)).1 h₁
  obtain ⟨a₃, hR, rfl, h₃⟩ := (isPath_append (l := R)).1 h₂
  obtain ⟨a₄, hM, rfl, hN⟩ := (isPath_append (l := M)).1 h₃
  have hP' : IsPath τ v₀ P (x, b) := hP.congr fun a ha => hτ a
    (hne a (by simp [ha])).1 (hne a (by simp [ha])).2
  have hQ' : IsPath τ (τ (x, !b)) Q (y, c) := by
    rw [hτx, Bool.not_not]
    exact hQ.congr fun a ha => hτ a (hne a (by simp [ha])).1 (hne a (by simp [ha])).2
  have hR' : IsPath τ (τ (y, !c)) R (x, !b) := by
    rw [hτy, Bool.not_not]
    exact hR.congr fun a ha => hτ a (hne a (by simp [ha])).1 (hne a (by simp [ha])).2
  have hM' : IsPath τ (τ (x, b)) M (y, !c) := by
    rw [hτx]
    exact hM.congr fun a ha => hτ a (hne a (by simp [ha])).1 (hne a (by simp [ha])).2
  have hN' : IsPath τ (τ (y, c)) N v₀ := by
    rw [hτy]
    exact hN.congr fun a ha => hτ a (hne a (by simp [ha])).1 (hne a (by simp [ha])).2
  refine ⟨⟨fun l hl => ?_, by simpa using hnd₂,
    fun v => by simpa using hperm.mem_iff.2 (hall v)⟩, ?_⟩
  · rw [List.mem_singleton] at hl
    subst hl
    exact ⟨by simp [hl₂], v₀, hP'.append ⟨rfl, hM'.append ⟨rfl, hR'.append ⟨rfl,
      hQ'.append ⟨rfl, hN'⟩⟩⟩⟩⟩
  -- the loop through `Q` and `R` is a flow
  set A := Q ++ (y, c) :: (R ++ [(x, !b)]) with hA
  have hApath : IsPath σ (σ (x, b)) A (σ (x, !b)) :=
    hQ.append ⟨rfl, hR.append ⟨rfl, rfl⟩⟩
  have hxA : (x, b) ∉ A := fun h => by
    simp only [hA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · exact (hne (x, b) (by simp [h])).1 rfl
    · simp [hxy] at h
    · exact (hne (x, b) (by simp [h])).1 rfl
    · simp at h
  have hclosed : ∀ v : X × Bool, v.1 ≠ x → (σ v ∈ A ↔ v ∈ A) := by
    intro v hv
    have hm := hApath.map_eq
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : σ v ∈ A ++ [σ (x, !b)] := List.mem_append_left _ h
      rw [← hm, List.mem_cons, List.mem_map] at this
      rcases this with e | ⟨w, hw, e⟩
      · exact absurd (congrArg Prod.fst (σ.injective e)) hv
      · exact σ.injective e ▸ hw
    · have : σ v ∈ σ (x, b) :: A.map σ := List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [hm, List.mem_append, List.mem_singleton] at this
      exact this.resolve_right fun e => hv (congrArg Prod.fst (σ.injective e))
  have hhead : σ (x, b) ∈ A := by
    have h := hApath.map_eq
    cases hAc : A with
    | nil => simp [hA] at hAc
    | cons a l => rw [hAc] at h; simp only [List.cons_append, List.cons.injEq] at h; simp [h.1]
  have hlast : σ (x, !b) ∉ A := by
    intro h
    have : σ (x, !b) ∈ A ++ [σ (x, !b)] := List.mem_append_left _ h
    have hnd' : (σ (x, b) :: A.map σ).Nodup := by
      refine List.nodup_cons.2 ⟨fun h' => ?_, List.Nodup.map σ.injective ?_⟩
      · obtain ⟨w, hw, e⟩ := List.mem_map.1 h'
        exact hxA (σ.injective e ▸ hw)
      · refine (List.Sublist.nodup ?_ hnd)
        simp only [hA, hl₁]
        exact ((List.Sublist.refl Q).append ((List.Sublist.refl R).append
          ((List.sublist_append_left [(x, !b)] _)) |>.cons_cons _) |>.cons _).trans
            (List.sublist_append_right P _)
    rw [hApath.map_eq] at hnd'
    exact (List.nodup_append.1 hnd').2.2 _ h _ (by simp) rfl
  let Z : X × Bool → ℚ := fun v => if v ∈ A then 1 else 0
  have hdead : ∀ v : X × Bool, v.1 ≠ x → Z (σ v) = Z v := fun v hv => by
    simp only [Z, hclosed v hv]
  have hxA' : (x, !b) ∈ A := by simp [hA]
  have hflow : IsFlow σ S Z := by
    refine ⟨fun v hv => hdead v fun e => hv (e ▸ hx), fun z _ => ?_⟩
    rcases eq_or_ne z x with rfl | hz
    · cases b <;> simp_all [Z]
    · rw [hdead (z, false) hz, hdead (z, true) hz]
  obtain ⟨L, hL₀, hL⟩ := hflat Z hflow
  -- the change of the potential along the loop through `R` and `M`
  set B := R ++ M with hB
  let g : X × Bool → ℚ := fun v => if v.2 then Z (v.1, false) else -Z (v.1, true)
  have hinc : ∀ v ∈ B, L (σ v) - L v = if v.1 ∈ S then g v else 0 := by
    rintro ⟨z, d⟩ hv
    have hzx : z ≠ x := (hne (z, d) (by simp [hB] at hv; tauto)).1
    by_cases hz : z ∈ S
    · obtain ⟨e₁, e₂, e₃⟩ := hL z hz
      cases d <;> simp only [g, hz, if_true, Bool.false_eq_true, if_false]
      · rw [e₃, hdead (z, true) hzx]; ring
      · rw [e₁, e₂]; ring
    · simp [hz, hL₀ (z, d) hz]
  have hsum : ∑ v, (if v ∈ B ∧ v.1 ∈ S then g v else 0) =
      (if b then 1 else 0) - if c then 0 else 1 := by
    have eR := hR.sub_eq_sum L
    have eM := hM.sub_eq_sum L
    have hBnd : B.Nodup := List.Sublist.nodup (by
      simp only [hB, hl₁]
      exact ((((List.Sublist.refl R).append ((List.sublist_append_left M _).cons _)).cons
        _).trans (List.sublist_append_right Q _)).cons _ |>.trans
          (List.sublist_append_right P _)) hnd
    have e : ∑ v, (if v ∈ B ∧ v.1 ∈ S then g v else 0) =
        (B.map fun v => L (σ v) - L v).sum := by
      rw [← List.sum_toFinset _ hBnd, ← Finset.sum_subset (Finset.subset_univ B.toFinset)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp [hinc v (List.mem_toFinset.1 hv), List.mem_toFinset.1 hv]
      · intro v _ hv
        simp [show v ∉ B from fun h => hv (List.mem_toFinset.2 h)]
    rw [e, hB, List.map_append, List.sum_append, ← eR, ← eM]
    obtain ⟨f₁, f₂, f₃⟩ := hL x hx
    obtain ⟨g₁, g₂, g₃⟩ := hL y hy
    have hyA : (y, c) ∈ A := by simp [hA]
    have hy₂ : (y, !c) ∉ A := fun h => by
      simp only [hA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      · exact (hne (y, !c) (by simp [h])).2 rfl
      · simp at h
      · exact (hne (y, !c) (by simp [h])).2 rfl
      · simp [hxy.symm] at h
    have hy₃ : σ (y, !c) ∉ A := fun h => hy₂ ((hclosed (y, !c) hxy.symm).1 h)
    cases b <;> cases c <;> simp only [Bool.not_false, Bool.not_true] at * <;>
      simp [Z, hxA, hxA', hhead, hlast, hyA, hy₂, hy₃] at f₁ f₂ f₃ g₁ g₂ g₃ ⊢ <;> linarith
  -- compare the two orders crossing by crossing
  have hpos : ∀ v : X × Bool, v.1 ≠ x → v.1 ≠ y →
      (v ∉ B ∧ v ∉ A ∧ (l₁.idxOf v < P.length ∧ l₂.idxOf v = l₁.idxOf v)) ∨
      (v ∉ B ∧ v ∈ A ∧ (P.length < l₁.idxOf v ∧ l₁.idxOf v ≤ P.length + Q.length ∧
        l₂.idxOf v = l₁.idxOf v + M.length + R.length + 2)) ∨
      (v ∈ B ∧ v ∈ A ∧ (P.length + Q.length + 1 < l₁.idxOf v ∧
        l₁.idxOf v ≤ P.length + Q.length + R.length + 1 ∧
        l₂.idxOf v + Q.length = l₁.idxOf v + M.length)) ∨
      (v ∈ B ∧ v ∉ A ∧ (P.length + Q.length + R.length + 2 < l₁.idxOf v ∧
        l₁.idxOf v ≤ P.length + Q.length + R.length + M.length + 2 ∧
        l₂.idxOf v + Q.length + R.length + 2 = l₁.idxOf v)) ∨
      (v ∉ B ∧ v ∉ A ∧ (P.length + Q.length + R.length + M.length + 3 < l₁.idxOf v ∧
        l₂.idxOf v = l₁.idxOf v)) := by
    intro v hvx hvy
    have n₁ : (x, b) ≠ v := fun e => hvx (e ▸ rfl)
    have n₂ : (x, !b) ≠ v := fun e => hvx (e ▸ rfl)
    have n₃ : (y, c) ≠ v := fun e => hvy (e ▸ rfl)
    have n₄ : (y, !c) ≠ v := fun e => hvy (e ▸ rfl)
    have hone := List.nodup_iff_count_le_one.1 hnd v
    simp only [hl₁, List.count_append, List.count_cons_of_ne n₁, List.count_cons_of_ne n₂,
      List.count_cons_of_ne n₃, List.count_cons_of_ne n₄] at hone
    have hex : v ∈ P ∨ v ∈ Q ∨ v ∈ R ∨ v ∈ M ∨ v ∈ N := by
      simpa [hl₁, n₁.symm, n₂.symm, n₃.symm, n₄.symm] using hall v
    have hmem : ∀ L' : List (X × Bool), v ∈ L' ↔ 0 < L'.count v :=
      fun _ => List.count_pos_iff.symm
    have hidx : ∀ L' : List (X × Bool), L'.count v = 1 → L'.idxOf v < L'.length :=
      fun _ h => List.idxOf_lt_length_of_mem (List.count_pos_iff.1 (by omega))
    simp only [hmem] at hex
    have hcases :
        (P.count v = 1 ∧ Q.count v = 0 ∧ R.count v = 0 ∧ M.count v = 0 ∧ N.count v = 0) ∨
        (P.count v = 0 ∧ Q.count v = 1 ∧ R.count v = 0 ∧ M.count v = 0 ∧ N.count v = 0) ∨
        (P.count v = 0 ∧ Q.count v = 0 ∧ R.count v = 1 ∧ M.count v = 0 ∧ N.count v = 0) ∨
        (P.count v = 0 ∧ Q.count v = 0 ∧ R.count v = 0 ∧ M.count v = 1 ∧ N.count v = 0) ∨
        (P.count v = 0 ∧ Q.count v = 0 ∧ R.count v = 0 ∧ M.count v = 0 ∧ N.count v = 1) := by
      omega
    rw [show v ∈ A ↔ v ∈ Q ∨ v ∈ R by simp [hA, n₂.symm, n₃.symm],
      show v ∈ B ↔ v ∈ R ∨ v ∈ M by simp [hB]]
    simp only [hl₁, hl₂, List.idxOf_append, List.idxOf_cons_ne _ n₁, List.idxOf_cons_ne _ n₂,
      List.idxOf_cons_ne _ n₃, List.idxOf_cons_ne _ n₄, hmem]
    rcases hcases with ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ |
        ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ <;>
      [have := hidx P h₁; have := hidx Q h₂; have := hidx R h₃; have := hidx M h₄;
        have := hidx N h₅] <;>
      simp [h₁, h₂, h₃, h₄] <;> omega
  have hkey : ∀ z ∈ (S.erase x).erase y,
      ((crossingSign (ascendingPattern l₂) z : ℤ) : ℚ) =
        crossingSign (ascendingPattern l₁) z + 2 * ((if (z, false) ∈ B then g (z, false) else 0) +
          if (z, true) ∈ B then g (z, true) else 0) := by
    intro z hz
    simp only [Finset.mem_erase] at hz
    have hne' : l₁.idxOf (z, false) ≠ l₁.idxOf (z, true) := fun e => by
      simpa using (List.idxOf_inj (hall _)).1 e
    rcases hpos (z, false) hz.2.1 hz.1 with p | p | p | p | p <;>
      rcases hpos (z, true) hz.2.1 hz.1 with q | q | q | q | q <;>
      (obtain ⟨pB, pA, p⟩ := p; obtain ⟨qB, qA, q⟩ := q
       simp only [crossingSign, ascendingPattern, decide_eq_true_eq, g, Z, pA, pB, qA, qB, if_true,
         if_false, Bool.false_eq_true]
       split_ifs <;> first | omega | norm_num)
  have hsplit : ∀ o : X → Bool, stateWrithe S o =
      crossingSign o x + crossingSign o y + stateWrithe ((S.erase x).erase y) o := fun o => by
    rw [stateWrithe, ← Finset.add_sum_erase S _ hx,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hxy.symm, hy⟩), stateWrithe, add_assoc]
  have hg : ∑ z ∈ (S.erase x).erase y, ((if (z, false) ∈ B then g (z, false) else 0) +
      if (z, true) ∈ B then g (z, true) else 0) = (if b then 1 else 0) - if c then 0 else 1 := by
    rw [← hsum, Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_]
    · refine Finset.sum_congr rfl fun z hz => ?_
      simp [(Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).2, add_comm]
    · refine Finset.sum_eq_zero fun d _ => if_neg fun h => hz ?_
      have := hne (z, d) (by simp [hB] at h; tauto)
      exact Finset.mem_erase.2 ⟨this.2, Finset.mem_erase.2 ⟨this.1, h.2⟩⟩
  have hsx : (crossingSign (ascendingPattern l₁) x : ℚ) = if b then 1 else -1 := by
    have nP : ∀ d, (x, d) ∉ P := fun d h => (hne (x, d) (by simp [h])).1 rfl
    cases b <;> simp [crossingSign, ascendingPattern, hl₁, List.idxOf_append, nP]
  have hsy : (crossingSign (ascendingPattern l₁) y : ℚ) = if c then 1 else -1 := by
    have nP : ∀ d, (y, d) ∉ P := fun d h => (hne (y, d) (by simp [h])).2 rfl
    have nQ : ∀ d, (y, d) ∉ Q := fun d h => (hne (y, d) (by simp [h])).2 rfl
    cases c <;> simp [crossingSign, ascendingPattern, hl₁, List.idxOf_append, nP, nQ,
      List.idxOf_cons_ne _ (show (x, b) ≠ (y, false) by simp [hxy]),
      List.idxOf_cons_ne _ (show (x, b) ≠ (y, true) by simp [hxy])]
  have hZ : ((ascendingWrithe ((S.erase x).erase y) l₂ : ℤ) : ℚ) = ascendingWrithe S l₁ := by
    simp only [ascendingWrithe, hsplit (ascendingPattern l₁)]
    push_cast [stateWrithe]
    rw [Finset.sum_congr rfl hkey, Finset.sum_add_distrib, ← Finset.mul_sum, hg, hsx, hsy]
    cases b <;> cases c <;> simp <;> ring
  exact_mod_cast hZ

end SkeinState

end Canon
