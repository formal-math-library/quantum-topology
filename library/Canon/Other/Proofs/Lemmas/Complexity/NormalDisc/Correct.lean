import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Admissible
import Canon.Other.Proofs.Lemmas.LinearAlgebra.RayMultipliers

/-!
# The certificates of a vertex disc

A certificate that passes the test gives coordinates of a vertex disc. Conversely such coordinates
have a certificate whose length is polynomial in that of the list of tetrahedra: one coordinate is
one, so the combinations that isolate the others also bound them.

## Main results

* `Canon.Complexity.NormalDisc.Lists.exists_isVertexDisc_of_check`.
* `Canon.Complexity.NormalDisc.exists_certificate`.
-/

-- the instances on nested products of the vertices need a longer search
set_option synthInstance.maxSize 500

namespace Canon.Complexity.NormalDisc

open TetraComplex

variable {V : Type} [LinearOrder V] {K : TetraComplex V} {l : List (Tet V)}
  {Ms : Finset (Finset (Finset V))} {m : List (List (List V))}

/-- A listed equation at a vector of values: the difference of the arcs on its two sides. -/
theorem Lists.sum_rowEntry_mul (h : Lists K l) {r : Equation V} (hr : r ∈ equations l)
    {E : List (DiscType V × ℤ)} (hE : E.map Prod.fst = discTypes l) :
    ∑ t ∈ (discTypes l).toFinset, rowEntry r t * coordsOf E (typeSet t).1 (typeSet t).2 =
      arcTotal (coordsOf E) (tetSet r.1.1) r.2.1.toFinset r.2.2 -
        arcTotal (coordsOf E) (tetSet r.1.2) r.2.1.toFinset r.2.2 := by
  obtain ⟨hq, hu, -, -, ha⟩ := mem_equations.1 hr
  rw [← h.arcsIn_eq hE hq ha, ← h.arcsIn_eq hE hu ha]
  conv_rhs => rw [h.eq_map_coordsOf hE]
  simp only [arcsIn, sumWhere, List.map_map]
  rw [← List.sum_toFinset _ h.nodup_discTypes, ← List.sum_toFinset _ h.nodup_discTypes,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [rowEntry, Function.comp_apply]
  cases decide (t.1 = r.1.1) && leavesArc t.2 r.2.1 r.2.2 <;>
    cases decide (t.1 = r.1.2) && leavesArc t.2 r.2.1 r.2.2 <;> simp

/-- A coefficient is at most one. -/
theorem abs_rowEntry_le (r : Equation V) (t : DiscType V) : |rowEntry r t| ≤ 1 := by
  unfold rowEntry
  cases decide (t.1 = r.1.1) && leavesArc t.2 r.2.1 r.2.2 <;>
    cases decide (t.1 = r.1.2) && leavesArc t.2 r.2.1 r.2.2 <;> simp

/-- A combination of listed equations vanishes on solutions. -/
theorem sum_combination_mul {L : List (Equation V × ℤ)} {T : Finset (DiscType V)}
    {x : DiscType V → ℤ} (h : ∀ p ∈ L, ∑ t ∈ T, rowEntry p.1 t * x t = 0) :
    ∑ t ∈ T, combination L t * x t = 0 := by
  induction L with
  | nil => simp [combination]
  | cons p L ih =>
    simp only [combination, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, h p List.mem_cons_self, mul_zero, zero_add]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A certificate that passes gives coordinates of a vertex disc. -/
theorem Lists.exists_isVertexDisc_of_check (h : Lists K l) (hK : K.IsPseudoManifold)
    (hm : ListsLoops Ms m) {c : Certificate V} (hc : check l m c = true) :
    ∃ v, IsVertexDisc K Ms v := by
  obtain ⟨E, i, C⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at hc
  obtain ⟨⟨⟨⟨⟨⟨hE, hpos⟩, hquad⟩, hmatch⟩, hloops⟩, heuler⟩, hmult⟩ := hc
  let v : Finset V → Finset V → ℕ := fun s U => (coordsOf E s U).toNat
  have hv : ∀ s ∈ K.tets, ∀ U ∈ discParts s, coordsOf E s U = v s U := fun s hs U hU => by
    obtain ⟨t, ht, e⟩ := h.exists_typeSet hs hU
    have hmem : (t, coordsOf E s U) ∈ E := by
      conv => congr; rw [h.eq_map_coordsOf hE]
      exact List.mem_map.2 ⟨t, ht, by rw [e]⟩
    exact (Int.toNat_of_nonneg (hpos _ hmem)).symm
  have ha := (h.isAdmissible_iff hE hv).1 ⟨hquad, hmatch⟩
  refine ⟨v, ha, (h.hasUnitLoops_iff hK hE hv ha hm).1 hloops, (h.euler_iff hK hE hv ha).1 heuler,
    fun x hx0 hx s hs U hU t ht W hW => ?_⟩
  obtain ⟨p, hp, ep⟩ := h.exists_typeSet hs hU
  obtain ⟨p', hp', ep'⟩ := h.exists_typeSet ht hW
  set T := (discTypes l).toFinset with hT
  have hTmem : ∀ d : T, (d : DiscType V) ∈ discTypes l := fun d => List.mem_toFinset.1 d.2
  let Ex : List (DiscType V × ℤ) :=
    (discTypes l).map fun t => (t, x (typeSet t).1 (typeSet t).2)
  have hEx : Ex.map Prod.fst = discTypes l := by simp [Ex, List.map_map, Function.comp_def]
  have hxE : ∀ s ∈ K.tets, ∀ U ∈ discParts s, coordsOf Ex s U = x s U := fun s hs U hU => by
    obtain ⟨t, ht, e⟩ := h.exists_typeSet hs hU
    have hmem : (t, x s U) ∈ Ex := List.mem_map.2 ⟨t, ht, by rw [e]⟩
    rw [h.eq_map_coordsOf hEx] at hmem
    obtain ⟨t', _, e'⟩ := List.mem_map.1 hmem
    simp only [Prod.mk.injEq] at e'
    rw [← e'.2, e'.1, e]
  -- solutions of the equations, on the listed types
  have hsol : ∀ (F : List (DiscType V × ℤ)) (y : Finset V → Finset V → ℤ),
      F.map Prod.fst = discTypes l → (∀ s ∈ K.tets, ∀ U ∈ discParts s, coordsOf F s U = y s U) →
      (∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ G : Finset V, G.card = 3 → G ⊆ s → G ⊆ t → ∀ a ∈ G,
        arcTotal y s G a = arcTotal y t G a) →
      ∀ r ∈ equations l, ∑ t ∈ T, rowEntry r t * y (typeSet t).1 (typeSet t).2 = 0 := by
    intro F y hF hy hm r hr
    obtain ⟨hq, hu, hG, hsub, ha⟩ := mem_equations.1 hr
    have hG' : r.2.1.toFinset ∈ (tetSet r.1.1).powersetCard 3 :=
      h.faces_spec hq ▸ List.mem_toFinset.2 (List.mem_map_of_mem hG)
    obtain ⟨hGq, hG3⟩ := Finset.mem_powersetCard.1 hG'
    have hcongr : ∀ s ∈ K.tets, ∀ G a, arcTotal (coordsOf F) s G a = arcTotal y s G a :=
      fun s hs G a => Finset.sum_congr rfl fun U hU => hy s hs U (Finset.mem_filter.1 hU).1
    have hs₁ := (h.mem_tets _).2 ⟨_, hq, rfl⟩
    have hs₂ := (h.mem_tets _).2 ⟨_, hu, rfl⟩
    rw [Finset.sum_congr rfl fun t ht => by
        rw [← hy _ (h.typeSet_mem (List.mem_toFinset.1 ht)).1 _
          (h.typeSet_mem (List.mem_toFinset.1 ht)).2],
      h.sum_rowEntry_mul hr hF, hcongr _ hs₁, hcongr _ hs₂,
      hm _ hs₁ _ hs₂ _ hG3 hGq hsub _ (List.mem_toFinset.2 ha), sub_self]
  have hvm : ∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ G : Finset V, G.card = 3 → G ⊆ s → G ⊆ t → ∀ a ∈ G,
      arcTotal (fun s U => (v s U : ℤ)) s G a = arcTotal (fun s U => (v s U : ℤ)) t G a :=
    fun s hs t ht G hG hGs hGt a haG => by
      rw [arcTotal_eq_arcCount (fun _ _ => rfl), arcTotal_eq_arcCount (fun _ _ => rfl),
        ha.matching s hs t ht G hG hGs hGt a haG]
  let S : Finset T := Finset.univ.filter fun d => v (typeSet d.1).1 (typeSet d.1).2 ≠ 0
  let A : {r // r ∈ equations l} → T → ℤ := fun r d => rowEntry r.1 d.1
  have hsum : ∀ g : DiscType V → ℤ, ∑ d : T, g d.1 = ∑ t ∈ T, g t :=
    fun g => Finset.sum_coe_sort T g
  have hS : ∀ y : Finset V → Finset V → ℤ,
      (∀ s ∈ K.tets, ∀ U ∈ discParts s, v s U = 0 → y s U = 0) →
      ∀ d ∉ S, y (typeSet d.1).1 (typeSet d.1).2 = 0 := fun y hy d hd => by
    obtain ⟨hs, hU⟩ := h.typeSet_mem (hTmem d)
    exact hy _ hs _ hU (by simpa [S] using hd)
  simp only [hasMultipliers, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true] at hmult
  obtain ⟨⟨x₀, hx₀, hxi⟩, hmult⟩ := hmult
  have hi : i ∈ T := List.mem_toFinset.2 (hE ▸ hxi ▸ List.mem_map_of_mem hx₀)
  have key := mul_eq_mul_of_combinations A (S := S) ⟨i, hi⟩ (fun j hj hji => ?_)
    (x := fun d => x (typeSet d.1).1 (typeSet d.1).2)
    (y := fun d => (v (typeSet d.1).1 (typeSet d.1).2 : ℤ))
    (hS x hx0) (hS (fun s U => (v s U : ℤ)) fun s _ U _ e => by simp [e])
    (fun r => (hsum fun t => rowEntry r.1 t * x (typeSet t).1 (typeSet t).2).trans
      (hsol Ex x hEx hxE hx r.1 r.2))
    (fun r => (hsum fun t => rowEntry r.1 t * (v (typeSet t).1 (typeSet t).2 : ℤ)).trans
      (hsol E _ hE hv hvm r.1 r.2))
    ⟨p, List.mem_toFinset.2 hp⟩ ⟨p', List.mem_toFinset.2 hp'⟩
  · simpa [ep, ep'] using key
  · have hjE : (j.1, coordsOf E (typeSet j.1).1 (typeSet j.1).2) ∈ E := by
      conv => congr; rw [h.eq_map_coordsOf hE]
      exact List.mem_map.2 ⟨j.1, hTmem j, rfl⟩
    have hj0 : coordsOf E (typeSet j.1).1 (typeSet j.1).2 ≠ 0 := by
      obtain ⟨hs, hU⟩ := h.typeSet_mem (hTmem j)
      rw [hv _ hs _ hU]
      simpa [S] using hj
    obtain ⟨L, -, hL⟩ := (hmult _ hjE).resolve_left
      fun e => e.elim hj0 fun e => hji (Subtype.ext e)
    simp only [usesEquations, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
      isolates, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true] at hL
    obtain ⟨hLmem, hLj, hL0⟩ := hL
    refine ⟨fun d => combination L d.1, hLj, fun d hd hdi hdj => ?_, fun y hy => ?_⟩
    · have hdE : (d.1, coordsOf E (typeSet d.1).1 (typeSet d.1).2) ∈ E := by
        conv => congr; rw [h.eq_map_coordsOf hE]
        exact List.mem_map.2 ⟨d.1, hTmem d, rfl⟩
      have hd0 : coordsOf E (typeSet d.1).1 (typeSet d.1).2 ≠ 0 := by
        obtain ⟨hs, hU⟩ := h.typeSet_mem (hTmem d)
        rw [hv _ hs _ hU]
        simpa [S] using hd
      rcases hL0 _ hdE with ((e | e) | e) | e
      exacts [absurd e hd0, absurd (Subtype.ext e) hdi, absurd (Subtype.ext e) hdj, e]
    · let y' : DiscType V → ℤ := fun t => if ht : t ∈ T then y ⟨t, ht⟩ else 0
      have e : ∀ d : T, y d = y' d.1 := fun d => by simp only [y', d.2, dite_true]
      simp only [e]
      rw [hsum fun t => combination L t * y' t]
      refine sum_combination_mul fun q hq => ?_
      obtain ⟨r, hr, e'⟩ := hLmem q hq
      have h0 := hy ⟨r, hr⟩
      simp only [A, e, e'] at h0
      rwa [hsum fun t => rowEntry q.1 t * y' t] at h0

/-- One coordinate of a vertex disc is one, when there is a loop. -/
theorem IsVertexDisc.exists_eq_one {v : Finset V → Finset V → ℕ} (hv : IsVertexDisc K Ms v)
    (hne : Ms.Nonempty) : ∃ s ∈ K.tets, ∃ U ∈ discParts s, v s U = 1 := by
  obtain ⟨μ, hμ⟩ := hne
  have h1 := hv.unit μ hμ
  obtain ⟨e, he, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have hle : K.edgeWeight v e ≤ 1 :=
    (Finset.single_le_sum (fun e _ => Nat.zero_le _) he).trans h1.le
  rcases (K.tetsAt e).eq_empty_or_nonempty with hemp | hne'
  · simp [edgeWeight, hemp] at hw
  obtain ⟨s, hs, es⟩ := Finset.exists_mem_eq_sup (K.tetsAt e) hne' fun s => crossing v s e
  change K.edgeWeight v e = crossing v s e at es
  obtain ⟨U, hU, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (es ▸ hw : crossing v s e ≠ 0)
  refine ⟨s, (Finset.mem_filter.1 hs).1, U, (Finset.mem_filter.1 hU).1, ?_⟩
  have h₂ := Finset.single_le_sum (f := v s) (fun U _ => Nat.zero_le _) hU
  change v s U ≤ crossing v s e at h₂
  omega

/-- Coordinates of a vertex disc have a certificate of polynomial length. -/
theorem exists_certificate [BitCoded V] : ∃ B : Polynomial ℕ, ∀ (K : TetraComplex V)
    (l : List (Tet V)) (Ms : Finset (Finset (Finset V))) (m : List (List (List V))),
    Lists K l → K.IsPseudoManifold → ListsLoops Ms m → Ms.Nonempty →
    ∀ v, IsVertexDisc K Ms v →
      ∃ c : Certificate V, check l m c = true ∧ (code c).length ≤ B.eval (code l).length := by
  obtain ⟨pT, hpT⟩ := (isPolyTimeFun_discTypes (V := V) IsPolyTimeFun.id).exists_length_le
  obtain ⟨pR, hpR⟩ := (isPolyTimeFun_equations (V := V) IsPolyTimeFun.id).exists_length_le
  -- the bits of a value, a combination, the three components
  let S : Polynomial ℕ := (pT + 1) * (pT + 1) + 1
  let P : Polynomial ℕ := pT * (2 * (2 * pR + 1 + S) + 1)
  refine ⟨2 * (pT * (2 * (2 * pT + 1 + S) + 1)) + 1 + (2 * pT + 1 + pT * (2 * P + 1)),
    fun K l Ms m h hK hm hne v hv => ?_⟩
  set T := (discTypes l).toFinset with hT
  have hTmem : ∀ d : T, (d : DiscType V) ∈ discTypes l := fun d => List.mem_toFinset.1 d.2
  let val : DiscType V → ℕ := fun t => v (typeSet t).1 (typeSet t).2
  let E : List (DiscType V × ℤ) := (discTypes l).map fun t => (t, (val t : ℤ))
  have hE : E.map Prod.fst = discTypes l := by simp [E, List.map_map, Function.comp_def]
  have hvE : ∀ s ∈ K.tets, ∀ U ∈ discParts s, coordsOf E s U = v s U := fun s hs U hU => by
    obtain ⟨t, ht, e⟩ := h.exists_typeSet hs hU
    have hmem : (t, (v s U : ℤ)) ∈ E := List.mem_map.2 ⟨t, ht, by simp only [val, e]⟩
    rw [h.eq_map_coordsOf hE] at hmem
    obtain ⟨t', _, e'⟩ := List.mem_map.1 hmem
    simp only [Prod.mk.injEq] at e'
    rw [← e'.2, e'.1, e]
  obtain ⟨s₀, hs₀, U₀, hU₀, hone⟩ := hv.exists_eq_one hne
  obtain ⟨t₀, ht₀, et₀⟩ := h.exists_typeSet hs₀ hU₀
  let i : T := ⟨t₀, List.mem_toFinset.2 ht₀⟩
  have hvi : val i.1 = 1 := by simp only [val, i, et₀, hone]
  let A : {r // r ∈ equations l} → T → ℤ := fun r d => rowEntry r.1 d.1
  set n := (code l).length
  have hT₁ : (code (discTypes l)).length ≤ pT.eval n := hpT l
  have hR₁ : (code (equations l)).length ≤ pR.eval n := hpR l
  have hcardT : Fintype.card T ≤ pT.eval n := by
    rw [Fintype.card_coe]
    exact ((List.toFinset_card_le _).trans (length_le_code_list _)).trans hT₁
  set N := pT.eval n
  have hrows : ∀ r, ∑ d, A r d ^ 2 ≤ ((Fintype.card T + 1 : ℕ) : ℤ) ^ 2 := fun r => by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun d _ => ?_).trans ?_
    · exact (sq_le_one_iff_abs_le_one _).2 (abs_rowEntry_le _ _)
    · rw [Finset.card_univ, nsmul_one]
      push_cast
      nlinarith
  have huniq : ∀ X : T → ℤ, (∀ d, val d.1 = 0 → X d = 0) → (∀ r, ∑ d, A r d * X d = 0) →
      ∀ d e, X d * val e.1 = X e * val d.1 := by
    intro X hX0 hX
    let X' : DiscType V → ℤ := fun t => if ht : t ∈ T then X ⟨t, ht⟩ else 0
    have e : ∀ d : T, X d = X' d.1 := fun d => by simp only [X', d.2, dite_true]
    let F : List (DiscType V × ℤ) := (discTypes l).map fun t => (t, X' t)
    have hF : F.map Prod.fst = discTypes l := by simp [F, List.map_map, Function.comp_def]
    have hFv : ∀ d : T, coordsOf F (typeSet d.1).1 (typeSet d.1).2 = X d := fun d => by
      have hmem : (d.1, X d) ∈ F := List.mem_map.2 ⟨d.1, hTmem d, by rw [e]⟩
      rw [h.eq_map_coordsOf hF] at hmem
      obtain ⟨t', _, e'⟩ := List.mem_map.1 hmem
      simp only [Prod.mk.injEq] at e'
      rw [← e'.2, e'.1]
    intro d d'
    obtain ⟨hs, hU⟩ := h.typeSet_mem (hTmem d)
    obtain ⟨hs', hU'⟩ := h.typeSet_mem (hTmem d')
    have hz : ∀ s ∈ K.tets, ∀ U ∈ discParts s, v s U = 0 → coordsOf F s U = 0 := by
      intro s hs U hU h0
      obtain ⟨t, ht, et⟩ := h.exists_typeSet hs hU
      have h₁ := hFv ⟨t, List.mem_toFinset.2 ht⟩
      simp only [et] at h₁
      rw [h₁]
      exact hX0 _ (by simp only [val, et, h0])
    have hmatch : isMatching l F = true := by
      simp only [isMatching, List.all_eq_true, decide_eq_true_eq]
      intro r hr
      obtain ⟨hq, hu, -, -, ha⟩ := mem_equations.1 hr
      rw [h.arcsIn_eq hF hq ha, h.arcsIn_eq hF hu ha]
      refine sub_eq_zero.1 ((h.sum_rowEntry_mul hr hF).symm.trans ?_)
      rw [← hX ⟨r, hr⟩,
        ← Finset.sum_coe_sort T fun t => rowEntry r t * coordsOf F (typeSet t).1 (typeSet t).2]
      exact Finset.sum_congr rfl fun d _ => by rw [hFv]
    have := hv.vertex _ hz ((h.isMatching_iff hF).1 hmatch) _ hs _ hU _ hs' _ hU'
    rwa [hFv, hFv] at this
  have hB1 : 1 ≤ Fintype.card T + 1 := by omega
  choose L hLlen hLabs hLne hL0 using fun j : {j : T // val j.1 ≠ 0 ∧ j ≠ i} =>
    exists_combinations A (v := fun d => val d.1) (i := i) (hvi.trans_ne one_ne_zero) huniq hB1
      hrows j.2.1 j.2.2
  let word : List ({r // r ∈ equations l} × ℤ) → List (Equation V × ℤ) :=
    List.map fun p => (p.1.1, p.2)
  have hcomb : ∀ (M : List ({r // r ∈ equations l} × ℤ)) (d : T),
      combination (word M) d.1 = (M.map fun p => p.2 * A p.1 d).sum := fun M d => by
    simp [combination, word, List.map_map, Function.comp_def, A]
  let C : List (List (Equation V × ℤ)) :=
    (Finset.univ : Finset {j : T // val j.1 ≠ 0 ∧ j ≠ i}).toList.map fun j => word (L j)
  have hexp : (Fintype.card T + 1) ^ (Fintype.card T) * (Fintype.card T) <
      2 ^ ((N + 1) * (N + 1)) := by
    calc (Fintype.card T + 1) ^ (Fintype.card T) * (Fintype.card T)
        < (Fintype.card T + 1) ^ (Fintype.card T) * (Fintype.card T + 1) := by
          gcongr; omega
      _ = (Fintype.card T + 1) ^ (Fintype.card T + 1) := (pow_succ _ _).symm
      _ ≤ (2 ^ (N + 1)) ^ (N + 1) := by
          refine (Nat.pow_le_pow_left ?_ _).trans
            (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
          exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))
      _ = 2 ^ ((N + 1) * (N + 1)) := (pow_mul _ _ _).symm
  have hS : S.eval n = (N + 1) * (N + 1) + 1 := by simp [S, N]
  have hbits : ∀ z : ℤ, z.natAbs < 2 ^ ((N + 1) * (N + 1)) → (code z).length ≤ S.eval n :=
    fun z hz => by
      rw [length_code_int, hS]
      exact Nat.add_le_add_right (Nat.size_le.2 hz) 1
  have hterm : ∀ j, ∀ p ∈ L j, p.2.natAbs ≤ (Fintype.card T + 1) ^ Fintype.card T :=
    fun j p hp => by
    have := hLabs j p hp
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  -- a coordinate is at most the coefficient of the pivot
  have hval : ∀ t ∈ discTypes l, (val t : ℤ).natAbs < 2 ^ ((N + 1) * (N + 1)) := by
    intro t ht
    rw [Int.natAbs_natCast]
    by_cases h0 : val t = 0
    · rw [h0]; exact Nat.two_pow_pos _
    by_cases hti : t = i.1
    · rw [hti, hvi]; exact Nat.one_lt_two_pow (by positivity)
    let j : {j : T // val j.1 ≠ 0 ∧ j ≠ i} :=
      ⟨⟨t, List.mem_toFinset.2 ht⟩, h0, fun e => hti (congrArg Subtype.val e)⟩
    set c : T → ℤ := fun d => ((L j).map fun p => p.2 * A p.1 d).sum
    have hzero : ∑ d, c d * (val d.1 : ℤ) = 0 := by
      simp only [c, ← hcomb]
      rw [Finset.sum_coe_sort T fun t => combination (word (L j)) t * (val t : ℤ)]
      refine sum_combination_mul fun q hq => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
      obtain ⟨hq, hu, hG, hsub, ha⟩ := mem_equations.1 p.1.2
      have hG' : p.1.1.2.1.toFinset ∈ (tetSet p.1.1.1.1).powersetCard 3 :=
        h.faces_spec hq ▸ List.mem_toFinset.2 (List.mem_map_of_mem hG)
      obtain ⟨hGq, hG3⟩ := Finset.mem_powersetCard.1 hG'
      rw [Finset.sum_congr rfl fun t ht => by
          rw [show (val t : ℤ) = coordsOf E (typeSet t).1 (typeSet t).2 from
            (hvE _ (h.typeSet_mem (List.mem_toFinset.1 ht)).1 _
              (h.typeSet_mem (List.mem_toFinset.1 ht)).2).symm],
        h.sum_rowEntry_mul p.1.2 hE,
        arcTotal_eq_arcCount (hvE _ ((h.mem_tets _).2 ⟨_, hq, rfl⟩)),
        arcTotal_eq_arcCount (hvE _ ((h.mem_tets _).2 ⟨_, hu, rfl⟩)),
        hv.admissible.matching _ ((h.mem_tets _).2 ⟨_, hq, rfl⟩) _
          ((h.mem_tets _).2 ⟨_, hu, rfl⟩) _ hG3 hGq hsub _ (List.mem_toFinset.2 ha), sub_self]
    rw [Finset.sum_eq_add j.1 i j.2.2
      (fun d _ hd => by
        by_cases h0 : val d.1 = 0
        · simp [h0]
        · simp [c, hL0 j d h0 hd.2 hd.1])
      (fun hn => absurd (Finset.mem_univ _) hn) (fun hn => absurd (Finset.mem_univ _) hn),
      hvi, Nat.cast_one, mul_one] at hzero
    have hci : (c i).natAbs ≤ (Fintype.card T + 1) ^ (Fintype.card T) * Fintype.card T := by
      have key : ∀ M : List ({r // r ∈ equations l} × ℤ),
          (∀ p ∈ M, p.2.natAbs ≤ (Fintype.card T + 1) ^ Fintype.card T) →
          ((M.map fun p => p.2 * A p.1 i).sum).natAbs ≤
            (Fintype.card T + 1) ^ Fintype.card T * M.length := fun M => by
        induction M with
        | nil => simp
        | cons p M ih =>
          intro hp
          have h₁ := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
          have h₂ := hp p List.mem_cons_self
          have h₃ : (A p.1 i).natAbs ≤ 1 := by
            have := abs_rowEntry_le p.1.1 i.1
            rw [Int.abs_eq_natAbs] at this
            exact_mod_cast this
          have h₄ := (Int.natAbs_mul p.2 (A p.1 i)).trans_le (Nat.mul_le_mul h₂ h₃)
          have h₅ := Int.natAbs_add_le (p.2 * A p.1 i) ((M.map fun p => p.2 * A p.1 i).sum)
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          omega
      exact (key _ (hterm j)).trans (Nat.mul_le_mul_left _ (hLlen j))
    have hne : (c j.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (hLne j)
    have hle : val t ≤ (c i).natAbs := by
      have := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left hzero)
      rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at this
      rw [← this]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    exact lt_of_le_of_lt (hle.trans hci) hexp
  refine ⟨(E, i.1, C), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    obtain ⟨hq, hmt⟩ := (h.isAdmissible_iff hE hvE).2 hv.admissible
    refine ⟨⟨⟨⟨⟨⟨hE, fun x hx => ?_⟩, hq⟩, hmt⟩,
      (h.hasUnitLoops_iff hK hE hvE hv.admissible hm).2 hv.unit⟩,
      (h.euler_iff hK hE hvE hv.admissible).2 hv.euler⟩, ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      exact Int.natCast_nonneg _
    · simp only [hasMultipliers, usesEquations, isolates, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      refine ⟨⟨_, List.mem_map.2 ⟨t₀, ht₀, rfl⟩, rfl⟩, fun x hx => ?_⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      by_cases h0 : val t = 0
      · exact .inl (.inl (by simp [h0]))
      by_cases hti : t = i.1
      · exact .inl (.inr hti)
      let j : {j : T // val j.1 ≠ 0 ∧ j ≠ i} :=
        ⟨⟨t, List.mem_toFinset.2 ht⟩, h0, fun e => hti (congrArg Subtype.val e)⟩
      refine .inr ⟨word (L j), List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ j)),
        fun p hp => ?_, by rw [hcomb _ j.1]; exact hLne j, fun y hy => ?_⟩
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        exact ⟨q.1.1, q.1.2, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
        by_cases hu0 : val u = 0
        · exact .inl (.inl (.inl (by simp [hu0])))
        by_cases hui : u = i.1
        · exact .inl (.inl (.inr hui))
        by_cases huj : u = t
        · exact .inl (.inr huj)
        refine .inr ((hcomb _ ⟨u, List.mem_toFinset.2 hu⟩).trans
          (hL0 j ⟨u, List.mem_toFinset.2 hu⟩ hu0 (fun e => hui (congrArg Subtype.val e))
            fun e => huj (congrArg (fun d : T => d.1) e)))
  · have h₁ : (code E).length ≤ (pT * (2 * (2 * pT + 1 + S) + 1)).eval n := by
      refine (length_code_list_le (C := (2 * pT + 1 + S).eval n) fun x hx => ?_).trans ?_
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        have := (length_code_le_of_mem ht).trans hT₁
        have := hbits _ (hval t ht)
        simp only [length_code_prod, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_one]
        omega
      · simp only [E, List.length_map, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_one]
        exact Nat.mul_le_mul_right _ ((length_le_code_list _).trans hT₁)
    have hword : ∀ j, (code (word (L j))).length ≤ P.eval n := fun j => by
      refine (length_code_list_le (C := (2 * pR + 1 + S).eval n) fun x hx => ?_).trans ?_
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        have := (length_code_le_of_mem p.1.2).trans hR₁
        rcases Nat.eq_zero_or_pos (Fintype.card T) with h0 | h0
        · simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 (h0 ▸ hLlen j))] at hp
        have := hbits p.2 (lt_of_le_of_lt ((hterm j p hp).trans (Nat.le_mul_of_pos_right _ h0))
          hexp)
        simp only [length_code_prod, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_one]
        omega
      · simp only [P, word, List.length_map, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_one]
        exact Nat.mul_le_mul_right _ ((hLlen j).trans hcardT)
    have h₂ : (code C).length ≤ (pT * (2 * P + 1)).eval n := by
      refine (length_code_list_le (C := P.eval n) fun x hx => ?_).trans ?_
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact hword j
      · simp only [C, List.length_map, Finset.length_toList, Finset.card_univ,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
        exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans hcardT)
    have h₃ := (length_code_le_of_mem (hTmem i)).trans hT₁
    simp only [length_code_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one] at h₁ h₂ h₃ ⊢
    omega

end Canon.Complexity.NormalDisc
