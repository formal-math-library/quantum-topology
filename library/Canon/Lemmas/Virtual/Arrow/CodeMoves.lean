/-
The state sum of the arrow bracket under the moves on signed Gauss codes.
-/
import Canon.Lemmas.Virtual.Arrow.CodeSum
import Canon.Lemmas.Virtual.Arrow.LocalTables
import Canon.Lemmas.Virtual.Arrow.VirtualKill

/-!
# The arrow bracket under the moves on signed Gauss codes

With `f 0 = -u ^ 2 - u ^ (-2)` regular, the state sum is multiplied by `-u ^ (±3)` when a kink of
that sign is added and is kept when a bigon is added or the passages along the sides of a triangle
are exchanged, whatever the values of `f` at the other loops.

## Main results

* `Virtual.Arrow.codeSum_kink`, `Virtual.Arrow.codeSum_bigon`, `Virtual.Arrow.codeSum_triangle`:
  the three moves.
-/

open Equiv Finset Reidemeister

namespace Virtual.Arrow

variable {C C₀ : Type*} [Fintype C] [DecidableEq C] [Fintype C₀] [DecidableEq C₀]
  {R : Type*} [CommRing R] (u : Rˣ) {f : ℕ → R}

omit [DecidableEq C] [Fintype C] [Fintype C₀] [DecidableEq C₀] in
/-- A code read on an injection has the signs of the code. -/
theorem codeSign_of_embeds [DecidableEq C] {G₀ : GaussCode C₀} {G : GaussCode C} {cs : List C}
    {φ : C₀ → C} (h : G₀.Embeds (G.killList cs) φ) (c : C₀) :
    codeSign G (φ c) = codeSign G₀ c := by
  rw [codeSign, codeSign, ← GaussCode.killList_sgn G cs, h.2.2.1]

/-- Crossings removed from a code: if their states sum to `a` times the value with the strands
straight, the state sum is `a` times that of the code without them. -/
theorem codeSum_eq_of_deletion {G₀ : GaussCode C₀} {G : GaussCode C} {cs : List C} {φ : C₀ → C}
    (h : G₀.Embeds (G.killList cs) φ) (hcs : cs.Nodup) {k : ℕ} (E : Fin k ⊕ C₀ ≃ C)
    (hE : ∀ b, E (Sum.inr b) = φ b) (hEcs : ∀ c, c ∈ cs ↔ ∃ a, E (Sum.inl a) = c)
    (hf : f 0 = loopValue u) (hreg : IsLeftRegular (f 0))
    (ps : List (Side k × Side k))
    (hps : ∀ p ∈ ps, passageArcs G.nxt (codeSides (partEmbedding E) p.1) =
      codeSides (partEmbedding E) p.2)
    (hflat : ∀ t, ClosedFlat (localData (fun a => codeSign G (E (Sum.inl a))) t) ps)
    (hclosed : closedCount (straightData k) ps = 0) (hflat0 : ClosedFlat (straightData k) ps)
    (a : R)
    (htable : ∀ F : (Side k → Side k) × (Side k → ℤ) → R,
      ∑ t, ((u ^ localExponent (fun i => codeSign G (E (Sum.inl i))) t : Rˣ) : R) *
          loopValue u ^ closedCount (localData (fun i => codeSign G (E (Sum.inl i))) t) ps *
          F (contractAll (localData (fun i => codeSign G (E (Sum.inl i))) t) ps) =
        a * F (contractAll (straightData k) ps)) :
    codeSum u f G = a * codeSum u f G₀ := by
  classical
  rw [codeSum_eq_sum_glue G E u f, codeSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hw : (∑ b, (r b : ℤ) * (codeSign G (E (Sum.inr b)) : ℤ)) = codeExponent G₀ r :=
    Finset.sum_congr rfl fun b _ => by rw [hE, codeSign_of_embeds h]
  set j := partEmbedding E
  set s₁ := glueState E (1 : Fin k → ℤˣ) r with hs₁
  have hjE : ∀ b, φ b ∉ Set.range j := fun b ⟨i, hi⟩ =>
    Sum.inl_ne_inr (E.injective (hi.trans (hE b).symm))
  have hr : ∀ b, s₁ (φ b) = r b := fun b => by rw [hs₁, ← hE, glueState_inr]
  -- the splices in which the removed crossings are straight
  let δ : Perm ((C × Bool) × Bool) :=
    Function.Involutive.toPerm
      (fun z => if z.1.1 ∈ Set.range j then (z.1, !z.2) else codeSplice s₁ z) fun z => by
        by_cases hz : z.1.1 ∈ Set.range j
        · simp [hz]
        · have h' : (codeSplice s₁ z).1.1 = z.1.1 := rfl
          simp only [if_neg hz, h']
          exact codeSplice_involutive s₁ z
  let w : (C × Bool) × Bool → ℤ := fun z =>
    if z.1.1 ∈ Set.range j then 0 else codeWeight G s₁ z
  have hδ : ∀ z, δ z = if z.1.1 ∈ Set.range j then (z.1, !z.2) else codeSplice s₁ z :=
    fun z => rfl
  have hδinv : Function.Involutive δ := δ.left_inv
  have hδne : ∀ z, δ z ≠ z := fun z hz => by
    rw [hδ] at hz
    split_ifs at hz with h1
    · simpa using congrArg Prod.snd hz
    · exact codeSplice_ne s₁ z hz
  have hwneg : ∀ z, w (δ z) = -w z := fun z => by
    simp only [w, hδ]
    by_cases hz : z.1.1 ∈ Set.range j
    · simp [hz]
    · have h' : (codeSplice s₁ z).1.1 = z.1.1 := rfl
      simp only [if_neg hz, h']
      exact codeWeight_codeSplice G s₁ z
  have hlift : Lifts (codeSides j) (codeSplice s₁) (codeWeight G s₁)
      (straightData k).1 (straightData k).2 δ w :=
    { apply_local := fun l => by simp [hδ, codeSides_apply, straightData]
      weight_local := fun l => by simp [w, codeSides_apply, straightData]
      apply_outside := fun z hz => by rw [hδ, if_neg (notMem_range_codeSides hz)]
      weight_outside := fun z hz => if_neg (notMem_range_codeSides hz) }
  have hmemR : ∀ q : C × Bool, q ∈ GaussCode.passagesOf cs ↔ q.1 ∈ Set.range j := fun q => by
    rw [GaussCode.mem_passagesOf, hEcs]
    rfl
  have hstraight : f 0 ^ G.loops * loopProduct f (loopSums (passageArcs G.nxt) δ w) =
      codeValue f G₀ r := by
    have hsum := loopSums_of_straight (σ := G.nxt) (R := GaussCode.passagesOf cs)
      (σ₀ := G₀.nxt) (ι := fun q : C₀ × Bool => (φ q.1, q.2)) (GaussCode.nodup_passagesOf hcs)
      (fun q q' hq => by
        simp only [Prod.mk.injEq] at hq
        exact Prod.ext (h.1 hq.1) hq.2)
      (fun q => by
        rw [hmemR]
        refine ⟨fun hq x hx => hjE x.1 ?_, fun hq => ?_⟩
        · have h1 : φ x.1 = q.1 := congrArg Prod.fst hx
          rwa [h1]
        obtain ⟨x, hx⟩ := E.surjective q.1
        cases x with
        | inl i => exact ⟨i, hx⟩
        | inr b => exact (hq (b, q.2) (Prod.ext ((hE b).symm.trans hx) rfl)).elim)
      (fun x => by rw [← GaussCode.killList_nxt]; exact h.2.1 x)
      (w := w) (δ₀ := codeSplice r) (w₀ := codeWeight G₀ r) hδinv
      (fun q hq => by rw [hδ, if_pos ((hmemR q).1 hq)]; rfl)
      (fun q hq b => if_pos ((hmemR q).1 hq))
      (fun z => by
        rw [hδ, if_neg (by exact hjE z.1.1)]
        simp [codeSplice_apply, hr])
      (fun z => by
        simp only [w, Prod.map, id_eq]
        rw [if_neg (hjE z.1.1)]
        simp [codeWeight, hr, codeSign_of_embeds h])
    rw [hsum, loopProduct_add_replicate, codeValue, h.2.2.2, GaussCode.killList_loops, pow_add,
      mul_assoc]
  have hαinv : Function.Involutive (passageArcs G.nxt) := passageArcs_involutive _
  have hloc : f 0 ^ ps.length * (∑ t, ((u ^ localExponent (fun i => codeSign G (E (Sum.inl i))) t :
      Rˣ) : R) * loopProduct f (loopSums (passageArcs G.nxt) (codeSplice (glueState E t r))
        (codeWeight G (glueState E t r)))) =
      f 0 ^ ps.length * (a * loopProduct f (loopSums (passageArcs G.nxt) δ w)) := by
    rw [localSum_contract u f hf hαinv (passageArcs_ne _) _ _ _ _
      (fun t => lifts_glueState G E t 1 r) (fun t => codeSplice_involutive _)
      (fun t => codeSplice_ne _) (fun t => codeWeight_codeSplice _ _) ps hps hflat,
      htable, mul_left_comm, loopProduct_contractAll f hαinv (passageArcs_ne _) hlift hδinv hδne
        hwneg ps hps hflat0,
      hclosed, pow_zero, one_mul]
  simp only [← localExponent_eq]
  rw [hw, (hreg.pow ps.length) hloc, ← hstraight]
  ring

omit [Fintype C] [Fintype C₀] [DecidableEq C] [DecidableEq C₀] in
/-- The crossings that an embedding misses split off. -/
theorem exists_equiv_of_missed {φ : C₀ → C} (hφ : Function.Injective φ) {k : ℕ} (a : Fin k → C)
    (ha : Function.Injective a) (h : ∀ x, (∃ y, φ y = x) ↔ ∀ i, x ≠ a i) :
    ∃ E : Fin k ⊕ C₀ ≃ C, (∀ i, E (Sum.inl i) = a i) ∧ ∀ b, E (Sum.inr b) = φ b := by
  refine ⟨Equiv.ofBijective (Sum.elim a φ) ⟨?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · exact Function.Injective.sumElim ha hφ fun i b hab => (h _).1 ⟨b, rfl⟩ i hab.symm
  · intro x
    by_cases hx : ∀ i, x ≠ a i
    · obtain ⟨y, hy⟩ := (h x).2 hx
      exact ⟨Sum.inr y, hy⟩
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      exact ⟨Sum.inl i, hi.symm⟩

/-- Without the crossing of a kink no circle with a cusp closes. -/
theorem closedFlat_straight_omega1 (o : ℤˣ) : ClosedFlat (straightData 1) (omega1Arcs o) := by
  revert o; decide +kernel

/-- Without the crossings of a bigon no circle with a cusp closes. -/
theorem closedFlat_straight_omega2 (a b : ℤˣ) :
    ClosedFlat (straightData 2) (omega2Arcs a b) := by
  revert a b; decide +kernel

/-- Removing a kink divides the state sum by `-u ^ (3 * sign)` and changes the writhe by the
sign. -/
theorem codeSum_kink (hf : f 0 = loopValue u) (hreg : IsLeftRegular (f 0)) {G₀ : GaussCode C₀}
    {G : GaussCode C} {x : C} {φ : C₀ → C} (h : G₀.Embeds (G.killList [x]) φ)
    (hx : ∀ c, (∃ b, φ b = c) ↔ c ≠ x) (hk : G.IsKink x) :
    codeWrithe G = codeWrithe G₀ + codeSign G x ∧
      codeSum u f G = -((u ^ (3 * (codeSign G x : ℤ)) : Rˣ) : R) * codeSum u f G₀ := by
  obtain ⟨E, hEa, hEb⟩ := exists_equiv_of_missed h.1 (fun _ : Fin 1 => x)
    (fun _ _ _ => Subsingleton.elim _ _)
    fun c => (hx c).trans ⟨fun hc _ => hc, fun hc => hc 0⟩
  refine ⟨?_, ?_⟩
  · rw [codeWrithe, codeWrithe, ← E.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one, hEa,
      add_comm]
    simp [hEb, codeSign_of_embeds h]
  · obtain ⟨o, ho⟩ : ∃ o : ℤˣ, if o = 1 then G.nxt (x, true) = (x, false) else
        G.nxt (x, false) = (x, true) := by
      rcases hk with hk | hk
      · exact ⟨1, by rwa [if_pos rfl]⟩
      · exact ⟨-1, by rwa [if_neg (by decide)]⟩
    refine codeSum_eq_of_deletion u h (List.nodup_singleton x) E hEb
      (fun c => by simp [hEa, eq_comm]) hf hreg (omega1Arcs o) ?_
      (fun t => closedFlat_omega1 _ o t) (closedCount_straight_omega1 o)
      (closedFlat_straight_omega1 o) _ fun F => ?_
    · intro p hp
      rw [omega1Arcs, List.mem_singleton] at hp
      subst hp
      refine passageArcs_codeSides _ ?_
      simpa [partEmbedding, hEa] using ho
    · have := sum_omega1 (fun i => codeSign G (E (Sum.inl i))) o u F
      rwa [hEa] at this

/-- Removing a bigon keeps the state sum and the writhe. -/
theorem codeSum_bigon (hf : f 0 = loopValue u) (hreg : IsLeftRegular (f 0)) {G₀ : GaussCode C₀}
    {G : GaussCode C} {x y : C} {φ : C₀ → C} (h : G₀.Embeds (G.killList [x, y]) φ)
    (hxy : ∀ c, (∃ b, φ b = c) ↔ c ≠ x ∧ c ≠ y) (hb : G.IsBigon x y) :
    codeWrithe G = codeWrithe G₀ ∧ codeSum u f G = codeSum u f G₀ := by
  obtain ⟨hne, hsgn, htop, hbot⟩ := hb
  obtain ⟨E, hEa, hEb⟩ := exists_equiv_of_missed h.1 ![x, y]
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    fun c => (hxy c).trans (by simp [Fin.forall_fin_two])
  have h0 : E (Sum.inl 0) = x := hEa 0
  have h1 : E (Sum.inl 1) = y := hEa 1
  have hs : (fun i => codeSign G (E (Sum.inl i))) = ![codeSign G x, -codeSign G x] := by
    funext i
    fin_cases i
    · simp [h0]
    · revert hsgn
      simp only [h1, codeSign, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      cases G.sgn x <;> cases G.sgn y <;> simp
  refine ⟨?_, ?_⟩
  · rw [codeWrithe, codeWrithe, ← E.sum_comp, Fintype.sum_sum_type]
    have := congrFun hs
    simp only [Fin.sum_univ_two, this, hEb, codeSign_of_embeds h]
    simp
  · obtain ⟨o, ho⟩ : ∃ o : ℤˣ, if o = 1 then G.nxt (x, false) = (y, false) else
        G.nxt (y, false) = (x, false) := by
      rcases hbot with hk | hk
      · exact ⟨1, by rwa [if_pos rfl]⟩
      · exact ⟨-1, by rwa [if_neg (by decide)]⟩
    rw [← one_mul (codeSum u f G₀)]
    refine codeSum_eq_of_deletion u h (by simp [hne]) E hEb
      (fun c => by simp [Fin.exists_fin_two, h0, h1, eq_comm]) hf hreg (omega2Arcs 1 o) ?_
      (fun t => hs ▸ closedFlat_omega2 _ 1 o t) (closedCount_straight_omega2 1 o)
      (closedFlat_straight_omega2 1 o) _ fun F => ?_
    · intro p hp
      simp only [omega2Arcs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine passageArcs_codeSides _ ?_
        simpa [partEmbedding, h0, h1] using htop
      · refine passageArcs_codeSides _ ?_
        simpa [partEmbedding, h0, h1] using ho
    · rw [one_mul]
      exact sum_omega2 _ (by
        have := congrFun hs
        rw [this, this]
        simp) 1 o u F

/-- Lifted data read in other positions lifts the local data read in other positions. -/
theorem Lifts.permute {L H : Type*} {e : L ↪ H} {δ₀ : H → H} {w₀ : H → ℤ} {δL : L → L}
    {wL : L → ℤ} {δ : Perm H} {w : H → ℤ} (h : Lifts e δ₀ w₀ δL wL δ w) (hδ : Function.Involutive δ)
    (P : Perm H) (PL : Perm L) (hP : ∀ l, P (e l) = e (PL l))
    (hfix : ∀ z, z ∉ Set.range e → P z = z) :
    Lifts e δ₀ w₀ (fun l => PL.symm (δL (PL l))) (fun l => wL (PL l))
      (P.trans (δ.trans P.symm)) (fun z => w (P z)) where
  apply_local l := by
    rw [Equiv.trans_apply, Equiv.trans_apply, hP, h.apply_local, Equiv.symm_apply_eq, hP,
      apply_symm_apply]
  weight_local l := by rw [hP, h.weight_local]
  apply_outside z hz := by
    have h' : δ z ∉ Set.range e := fun ⟨l, hl⟩ => hz ⟨δL l, by rw [← h.apply_local, hl, hδ z]⟩
    rw [Equiv.trans_apply, Equiv.trans_apply, hfix z hz, Equiv.symm_apply_eq,
      ← h.apply_outside z hz, hfix _ h']
  weight_outside z hz := by rw [hfix z hz, h.weight_outside z hz]

/-- The orders of the passages on the three strands of a triangle, from the signs and the order
on the bottom strand. -/
theorem triangle_orders : ∀ a b c dT dM dB : Bool, (a != b) = (dM != dB) → (a != c) = (dT != dB) →
    ((if dB then -1 else 1 : ℤˣ) * (if a then 1 else -1) * (if c then 1 else -1) =
        if dT then -1 else 1) ∧
      ((if dB then -1 else 1 : ℤˣ) * (if a then 1 else -1) * (if b then 1 else -1) =
        if dM then -1 else 1) := by
  decide

/-- Exchanging the passages along the sides of a triangle keeps the state sum and the writhe. -/
theorem codeSum_triangle (hf : f 0 = loopValue u) (hreg : IsLeftRegular (f 0))
    {G G' : GaussCode C} {x y z : C} {dT dM dB : Bool} (ht : G.IsTriangle x y z dT dM dB)
    (hnxt : ∀ q, G'.nxt (GaussCode.triangleSwap x y z q) =
      GaussCode.triangleSwap x y z (G.nxt q))
    (hsgn : G'.sgn = G.sgn) (hloops : G'.loops = G.loops) :
    codeWrithe G' = codeWrithe G ∧ codeSum u f G' = codeSum u f G := by
  classical
  obtain ⟨hxy, hxz, hyz, hT, hM, hB, hsy, hsz⟩ := ht
  have hsign : ∀ c, codeSign G' c = codeSign G c := fun c => by rw [codeSign, codeSign, hsgn]
  refine ⟨Finset.sum_congr rfl fun c _ => by rw [hsign], ?_⟩
  obtain ⟨j, rfl, rfl, rfl⟩ : ∃ j : Fin 3 ↪ C, j 0 = x ∧ j 1 = y ∧ j 2 = z :=
    ⟨⟨![x, y, z], by intro i k hik; fin_cases i <;> fin_cases k <;> simp_all [eq_comm]⟩,
      rfl, rfl, rfl⟩
  obtain ⟨E, hEl⟩ : ∃ E : Fin 3 ⊕ {c // c ∉ Set.range j} ≃ C, ∀ i, E (Sum.inl i) = j i :=
    ⟨(Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl fun c => c ∈ Set.range j), fun _ => rfl⟩
  have hj : partEmbedding E = j := Function.Embedding.ext hEl
  set π := GaussCode.triangleSwap (j 0) (j 1) (j 2) with hπ
  have hπj : ∀ e : Fin 3 × Bool, π (j e.1, !e.2) =
      (j (GaussDiagramB.triangleSwap 0 1 2 e).1, !(GaussDiagramB.triangleSwap 0 1 2 e).2) := by
    intro e
    let F : Fin 3 × Bool ↪ C × Bool := j.prodMap ⟨Bool.not, fun a b h => by simpa using h⟩
    simp only [hπ, GaussCode.triangleSwap, GaussDiagramB.triangleSwap, Perm.mul_apply]
    show _ = F _
    rw [F.injective.map_swap, F.injective.map_swap, F.injective.map_swap]
    rfl
  have hπfix : ∀ q : C × Bool, q.1 ∉ Set.range j → π q = q := fun q hq => by
    have hne : ∀ (i : Fin 3) β, q ≠ (j i, β) := fun i β h => hq ⟨i, (congrArg Prod.fst h).symm⟩
    simp only [hπ, GaussCode.triangleSwap, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (hne 1 false) (hne 2 false),
      swap_apply_of_ne_of_ne (hne 0 false) (hne 2 true),
      swap_apply_of_ne_of_ne (hne 0 true) (hne 1 true)]
  -- the sides of `G'` in the positions of `G`
  let πs : Perm ((C × Bool) × Bool) := Equiv.prodCongr π (Equiv.refl Bool)
  let δ' : (C → ℤˣ) → Perm ((C × Bool) × Bool) := fun s =>
    πs.trans ((codeSplice s).trans πs.symm)
  let w' : (C → ℤˣ) → (C × Bool) × Bool → ℤ := fun s q => codeWeight G s (πs q)
  have hδ'inv : ∀ s, Function.Involutive (δ' s) := fun s q => by
    simp [δ', codeSplice_involutive s _]
  have hδ'ne : ∀ s q, δ' s q ≠ q := fun s q h => by
    apply codeSplice_ne s (πs q)
    simpa [δ', Equiv.symm_apply_eq] using h
  have hw' : ∀ s q, w' s (δ' s q) = -w' s q := fun s q => by
    simp [w', δ', codeWeight_codeSplice]
  have hG' : codeSum u f G' = ∑ s : C → ℤˣ, ((u ^ codeExponent G s : Rˣ) : R) *
      (f 0 ^ G.loops * loopProduct f (loopSums (passageArcs G.nxt) (δ' s) (w' s))) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hexp : codeExponent G' s = codeExponent G s :=
      Finset.sum_congr rfl fun c _ => by rw [hsign]
    rw [hexp, codeValue, hloops,
      loopSums_of_equiv πs (α' := passageArcs G.nxt) (δ' := δ' s) ?_ ?_]
    · congr 4
      funext q
      simp [w', πs, codeWeight, hsign]
    · rintro ⟨q, β⟩
      cases β
      · refine Prod.ext ?_ rfl
        show G'.nxt.symm (π q) = π (G.nxt.symm q)
        rw [Equiv.symm_apply_eq, hnxt, apply_symm_apply]
      · exact Prod.ext (hnxt q) rfl
    · intro q
      simp only [δ', Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hG', codeSum_eq_sum_glue G E u f, sum_glueState E]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [codeExponent_glueState, zpow_add, Units.val_mul, ← localExponent_eq]
  set e : Fin 3 → ℤˣ := fun i => codeSign G (E (Sum.inl i)) with he
  set o : ℤˣ := if dB then -1 else 1 with ho
  obtain ⟨hoT, hoM⟩ := triangle_orders _ _ _ dT dM dB hsy hsz
  have hps : ∀ p ∈ omega3Arcs e o, passageArcs G.nxt (codeSides j p.1) = codeSides j p.2 := by
    intro p hp
    simp only [omega3Arcs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases hp with rfl | rfl | rfl <;> refine passageArcs_codeSides j ?_
    · simp only [he, hEl, codeSign, ho, hoT]
      cases dT <;> simpa [GaussDiagramB.tail, hne] using hT
    · simp only [he, hEl, codeSign, ho, hoM]
      cases dM <;> simpa [GaussDiagramB.tail, GaussDiagramB.head, hne] using hM
    · simp only [ho]
      cases dB <;> simpa [GaussDiagramB.head, hne] using hB
  have hlift : ∀ t, Lifts (codeSides j) (codeSplice (glueState E 1 r))
      (codeWeight G (glueState E 1 r)) (omega3Data e t).1 (omega3Data e t).2
      (δ' (glueState E t r)) (w' (glueState E t r)) := fun t => by
    have hl := lifts_glueState G E t 1 r
    rw [hj] at hl
    exact hl.permute (codeSplice_involutive _) πs
      (Equiv.prodCongr (GaussDiagramB.triangleSwap 0 1 2) (Equiv.refl Bool))
      (fun l => Prod.ext (hπj l.1) rfl)
      fun q hq => Prod.ext (hπfix q.1 (notMem_range_codeSides hq)) rfl
  have hlocal : ∑ t, ((u ^ localExponent e t : Rˣ) : R) *
        loopProduct f (loopSums (passageArcs G.nxt) (δ' (glueState E t r)) (w' (glueState E t r))) =
      ∑ t, ((u ^ localExponent e t : Rˣ) : R) *
        loopProduct f (loopSums (passageArcs G.nxt) (codeSplice (glueState E t r))
          (codeWeight G (glueState E t r))) := by
    refine (hreg.pow (omega3Arcs e o).length) ?_
    change f 0 ^ _ * _ = f 0 ^ _ * _
    rw [localSum_contract u f hf (passageArcs_involutive _) (passageArcs_ne _) _ _ _ _ hlift
        (fun t => hδ'inv _) (fun t => hδ'ne _) (fun t => hw' _) _ hps
        fun t => (closedFlat_omega3 e o t).2,
      localSum_contract u f hf (passageArcs_involutive _) (passageArcs_ne _) _ _ _ _
        (fun t => hj ▸ lifts_glueState G E t 1 r) (fun t => codeSplice_involutive _)
        (fun t => codeSplice_ne _) (fun t => codeWeight_codeSplice _ _) _ hps
        fun t => (closedFlat_omega3 e o t).1]
    exact (sum_omega3 e o u _).symm
  have := congrArg (fun a => ((u ^ ∑ i, (r i : ℤ) * (codeSign G (E (Sum.inr i)) : ℤ) : Rˣ) : R) *
    (f 0 ^ G.loops * a)) hlocal
  simp only [Finset.mul_sum] at this
  refine Eq.trans ?_ (this.trans ?_) <;> refine Finset.sum_congr rfl fun t _ => ?_ <;> ring

end Virtual.Arrow
