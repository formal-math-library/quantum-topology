/-
Termination of orbit counting within its fuel.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Progress
import Canon.Lemmas.NormalSurfaces.OrbitCount.Sound
import Mathlib.Data.List.GetD

/-!
# The fuel of orbit counting suffices

A step from a valid state makes neither the bound nor the number of pairings larger.  While that
number stays the same and the bound is the top of the pairings, the steps are cycles in the sense
of `IsCycle` up to the order of the list, so `IsPhase.length_le` bounds them; hence `fuel` steps
leave no pairing and the bound zero.
-/

namespace NormalSurfaces.OrbitCount

variable {M : Type*} [AddCommGroup M]

namespace State

/-- A positive greatest top is attained. -/
theorem exists_top_eq_maxTop {ps : List Pairing} (h : 0 < maxTop ps) :
    ∃ p ∈ ps, p.top = maxTop ps := by
  by_contra! hne
  have : maxTop ps ≤ maxTop ps - 1 := maxTop_le_iff.2 fun p hp => by
    have := maxTop_le_iff.1 le_rfl p hp
    have := hne p hp
    omega
  omega

variable {s : State M}

omit [AddCommGroup M] in
/-- Some pairing leads when one ends at the bound. -/
theorem exists_leader {p : Pairing} (hp : p ∈ s.pairings) (ht : p.top = s.bound) :
    ∃ g, s.leader = some g := by
  have hmem : p ∈ s.pairings.filter fun q => q.top == s.bound :=
    List.mem_filter.2 ⟨hp, by simp [ht]⟩
  have H : ∀ (L : List Pairing) (o : Option Pairing), o.isSome ∨ L ≠ [] →
      (L.foldl (fun r p => match r with
        | none => some p
        | some g => if g.width < p.width then some p else some g) o).isSome := by
    intro L
    induction L with
    | nil => simp
    | cons q L ih =>
      intro o _
      rw [List.foldl_cons]
      refine ih _ (.inl ?_)
      rcases o with _ | a
      · rfl
      · dsimp only
        split_ifs <;> rfl
  exact Option.isSome_iff_exists.1 (H _ none (.inr (List.ne_nil_of_mem hmem)))

/-- What a step does: it merges a pair, or lowers the bound to the greatest top, or transmits by a
leader. -/
theorem IsValid.exists_step (h : s.IsValid) :
    (∃ p q, p ∈ s.pairings ∧ q ∈ s.pairings.erase p ∧ p.canMerge q = true ∧
        s.step = s.mergeStep p q) ∨
      (∀ p ∈ s.pairings, ∀ q ∈ s.pairings.erase p, p.canMerge q = false) ∧
        (maxTop s.pairings < s.bound ∧ s.step = s.staticStep (maxTop s.pairings) ∨
          s.bound ≤ maxTop s.pairings ∧ (s.pairings = [] ∧ s.step = s ∨
            ∃ g, s.leader = some g ∧ s.step = s.leadStep g)) := by
  rcases hm : s.mergeable.head? with _ | r
  · refine .inr ⟨fun p hp q hq => ?_, ?_⟩
    · by_contra hc
      have : (p, q) ∈ s.mergeable := List.mem_flatMap.2 ⟨p, hp, List.mem_map.2
        ⟨q, List.mem_filter.2 ⟨hq, by simpa using hc⟩, rfl⟩⟩
      rw [List.head?_eq_none_iff] at hm
      simp [hm] at this
    · by_cases hlt : maxTop s.pairings < s.bound
      · exact .inl ⟨hlt, by simp [step, hm, hlt]⟩
      refine .inr ⟨not_lt.1 hlt, ?_⟩
      by_cases hnil : s.pairings = []
      · exact .inl ⟨hnil, by rw [step, hm]; simp only [if_neg hlt]; simp [leader, hnil]⟩
      obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil _ hnil
      have hpos : 0 < maxTop s.pairings := by
        have := maxTop_le_iff.1 le_rfl p₀ hp₀
        have := (h.1 p₀ hp₀).1.1
        unfold Pairing.top at *
        omega
      obtain ⟨p, hp, ht⟩ := exists_top_eq_maxTop hpos
      have := (h.1 p hp).2
      obtain ⟨g, hg⟩ := exists_leader hp (by omega)
      exact .inr ⟨g, hg, by simp [step, hm, hlt, hg]⟩
  · have hr := List.mem_of_head? hm
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hr
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨hq, hc⟩ := List.mem_filter.1 hq'
    exact .inl ⟨p, q, hp, hq, hc, by simp [step, hm]⟩

/-- Without a pairing a step leaves none and the bound zero. -/
theorem IsValid.step_nil (h : s.IsValid) (hnil : s.pairings = []) :
    s.step.pairings = [] ∧ s.step.bound = 0 := by
  rcases h.exists_step with ⟨p, -, hp, -⟩ | ⟨-, ⟨-, he⟩ | ⟨hle, ⟨-, he⟩ | ⟨g, hg, -⟩⟩⟩
  · simp [hnil] at hp
  · rw [he]
    simp [staticStep, hnil, maxTop]
  · rw [he]
    simp [hnil, maxTop] at hle ⊢
    exact hle
  · simpa [hnil] using (leader_eq_some hg).1

/-- A step makes neither the bound nor the number of pairings larger. -/
theorem IsValid.step_le (h : s.IsValid) :
    s.step.bound ≤ s.bound ∧ s.step.pairings.length ≤ s.pairings.length := by
  rcases h.exists_step with
    ⟨p, q, hp, hq, -, he⟩ | ⟨-, ⟨hlt, he⟩ | ⟨-, ⟨-, he⟩ | ⟨g, hg, he⟩⟩⟩ <;> rw [he]
  · refine ⟨le_rfl, ?_⟩
    simp only [mergeStep, List.length_cons, List.length_erase_of_mem hp,
      List.length_erase_of_mem hq]
    have := List.length_pos_of_mem hq
    rw [List.length_erase_of_mem hp] at this
    omega
  · exact ⟨hlt.le, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨hgm, hgt, -⟩ := leader_eq_some hg
    refine ⟨max_le (hgt ▸ Nat.le_add_right g.high g.width) (maxTop_le_iff.2 fun r hr => ?_), ?_⟩
    · obtain ⟨a, ha, hr⟩ := List.mem_filterMap.1 hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      exact hgt ▸ ((Pairing.transmit_spec (h.1 g hgm).1 (h.1 p (List.mem_of_mem_erase hp)).1
        (hgt ▸ (h.1 p (List.mem_of_mem_erase hp)).2)).1 r hr).2
    · simp only [leadStep, List.length_append, Option.length_toList]
      have := List.length_filterMap_le Prod.fst ((s.pairings.erase g).map (Pairing.transmit g))
      rw [List.length_map, List.length_erase_of_mem hgm] at this
      have := List.length_pos_of_mem hgm
      split_ifs <;> omega

/-- A step that loses no pairing, from a bound that is the greatest top, is a cycle up to order and
leaves the bound the greatest top. -/
theorem IsValid.exists_isCycle {N : ℕ} (h : s.IsValid) (hN : s.bound ≤ N)
    (htop : s.bound ≤ maxTop s.pairings) (hne : s.pairings ≠ [])
    (hlen : s.step.pairings.length = s.pairings.length) :
    s.step.bound ≤ maxTop s.step.pairings ∧
      ∀ {k : ℕ} (P : Fin k → Pairing), (List.ofFn P).Perm s.pairings →
        ∃ (Q : Fin k → Pairing) (j : Fin k),
          (List.ofFn Q).Perm s.step.pairings ∧ IsCycle N P Q j := by
  classical
  rcases h.exists_step with ⟨p, q, hp, hq, -, he⟩ |
    ⟨hno, ⟨hlt, -⟩ | ⟨-, ⟨hnil, -⟩ | ⟨g, hg, he⟩⟩⟩
  · rw [he] at hlen
    simp only [mergeStep, List.length_cons, List.length_erase_of_mem hq,
      List.length_erase_of_mem hp] at hlen
    have := List.length_pos_of_mem hq
    rw [List.length_erase_of_mem hp] at this
    omega
  · omega
  · exact absurd hnil hne
  obtain ⟨hgm, hgt, hgmax⟩ := leader_eq_some hg
  have hgn := (h.1 g hgm).1
  set ps := ((s.pairings.erase g).map (Pairing.transmit g)).filterMap Prod.fst with hps
  set e := max g.high (maxTop ps) with he'
  have hpair : s.step.pairings = (g.cut e).toList ++ ps := by rw [he]; rfl
  rw [hpair, List.length_append, Option.length_toList] at hlen
  have hle := List.length_filterMap_le Prod.fst ((s.pairings.erase g).map (Pairing.transmit g))
  rw [← hps, List.length_map, List.length_erase_of_mem hgm] at hle
  have hpos := List.length_pos_of_mem hgm
  obtain ⟨g', hcut⟩ : ∃ g', g.cut e = some g' := by
    rcases hc : g.cut e with _ | g'
    · simp [hc] at hlen
      omega
    · exact ⟨g', rfl⟩
  have hsome : ∀ p ∈ s.pairings.erase g, ∃ r, (g.transmit p).1 = some r := fun p hp => by
    rcases hr : (g.transmit p).1 with _ | r
    · exfalso
      have : ps.length < (s.pairings.erase g).length := by
        rw [hps, List.filterMap_map]
        exact List.length_filterMap_lt_length_iff_exists.2 ⟨p, hp, by simp [hr]⟩
      rw [List.length_erase_of_mem hgm] at this
      simp [hcut] at hlen
      omega
    · exact ⟨r, rfl⟩
  have hgne : g ∉ s.pairings.erase g := fun hmem => by
    obtain ⟨r, hr⟩ := hsome g hmem
    rw [Pairing.transmit_self hgn] at hr
    simp at hr
  let F : Pairing → Pairing := fun p => if p = g then g' else ((g.transmit p).1).getD g'
  have hF : ∀ p ∈ s.pairings.erase g, (g.transmit p).1 = some (F p) := fun p hp => by
    obtain ⟨r, hr⟩ := hsome p hp
    simp [F, show p ≠ g from fun e => hgne (e ▸ hp), hr]
  have hmap : ps = (s.pairings.erase g).map F := by
    rw [hps, List.filterMap_map, ← List.filterMap_eq_map]
    exact List.filterMap_congr fun p hp => hF p hp
  have hbe : e ≤ s.bound :=
    max_le (hgt ▸ Nat.le_add_right g.high g.width) (maxTop_le_iff.2 fun r hr => by
      rw [hmap] at hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      exact hgt ▸ ((Pairing.transmit_spec hgn (h.1 p (List.mem_of_mem_erase hp)).1
        (hgt ▸ (h.1 p (List.mem_of_mem_erase hp)).2)).1 _ (hF p hp)).2)
  obtain ⟨hg'n, hg'top, -⟩ := Pairing.cut_bounds hgn (hgt.symm ▸ hbe) hcut
  have hhigh : g.high < e := by
    unfold Pairing.cut at hcut
    split_ifs at hcut with hc
    all_goals omega
  refine ⟨?_, fun {k} P hP => ?_⟩
  · rw [he]
    change e ≤ maxTop ((g.cut e).toList ++ ps)
    have hmem : g' ∈ (g.cut e).toList ++ ps := by simp [hcut]
    exact hg'top.ge.trans (maxTop_le_iff.1 le_rfl g' hmem)
  have hmemP : ∀ i, P i ∈ s.pairings := fun i => hP.subset (List.mem_ofFn.2 ⟨i, rfl⟩)
  obtain ⟨j, hj⟩ := List.mem_ofFn.1 (hP.symm.subset hgm)
  have huniq : ∀ i, P i = g → i = j := fun i hi => by
    by_contra hij
    have hjlt : (j : ℕ) < (List.ofFn P).length := by simp
    have hperm := List.getElem_cons_eraseIdx_perm hjlt
    rw [List.getElem_ofFn, Fin.eta, hj] at hperm
    have hperm' := (List.perm_cons g).1 (hperm.trans (hP.trans (List.perm_cons_erase hgm)))
    refine hgne (hperm'.subset (List.mem_eraseIdx_iff_getElem.2 ⟨i, by simp, ?_, ?_⟩))
    · exact fun e => hij (Fin.ext e)
    · simp [hi]
  have hmem' : ∀ i, i ≠ j → P i ∈ s.pairings.erase g := fun i hij =>
    (List.mem_erase_of_ne fun e => hij (huniq i e)).2 (hmemP i)
  refine ⟨F ∘ P, j, ?_, ⟨fun i => ⟨(h.1 _ (hmemP i)).1, (h.1 _ (hmemP i)).2.trans hN⟩,
    fun i => ?_, fun i hi => ?_, fun i hij => ?_, fun i hij => ?_, ⟨e, ?_, ?_, fun i hij => ?_,
      ?_⟩⟩⟩
  · rw [hpair, hcut, hmap, show List.ofFn (F ∘ P) = (List.ofFn P).map F from
      List.map_ofFn.symm]
    refine ((hP.trans (List.perm_cons_erase hgm)).map F).trans ?_
    simp [F]
  · rw [hj, hgt]
    exact (h.1 _ (hmemP i)).2
  · rw [hj] at hi ⊢
    exact hgmax _ (hmemP i) (hi.trans hgt)
  · rw [hj]
    exact hno g hgm _ (hmem' i hij)
  · rw [hj]
    exact hF _ (hmem' i hij)
  · rw [hj, hgt]
    exact hbe
  · simp [hj, hcut, F]
  · refine le_max_of_le_right (maxTop_le_iff.1 le_rfl _ ?_)
    rw [hmap]
    exact List.mem_map.2 ⟨_, hmem' i hij, rfl⟩
  · have hpse : maxTop ps = e := by omega
    obtain ⟨r, hr, hrt⟩ := exists_top_eq_maxTop (ps := ps) (by omega)
    rw [hmap] at hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (hP.symm.subset (List.mem_of_mem_erase hp))
    refine ⟨i, fun e => hgne ?_, ?_⟩
    · rw [e, hj] at hi
      exact hi ▸ hp
    · rw [Function.comp_apply, hi, hrt, hpse]

/-- All later states are valid, and their bounds are no larger. -/
theorem IsValid.iterate (h : s.IsValid) (m : ℕ) :
    (step^[m] s).IsValid ∧ (step^[m] s).bound ≤ s.bound := by
  induction m with
  | zero => exact ⟨h, le_rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(step_spec ih.1).1, ih.1.step_le.1.trans ih.2⟩

/-- The number of pairings does not grow along the steps. -/
theorem IsValid.length_iterate_le (h : s.IsValid) {a b : ℕ} (hab : a ≤ b) :
    (step^[b] s).pairings.length ≤ (step^[a] s).pairings.length := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b _ ih =>
    rw [Function.iterate_succ_apply']
    exact (h.iterate b).1.step_le.2.trans ih

/-- Within `32 (k + 1) ^ 4 (log N + 3) ^ 2 + 2` steps a pairing is lost. -/
theorem IsValid.exists_length_lt (h : s.IsValid) (hne : s.pairings ≠ []) :
    ∃ m ≤ 32 * (s.pairings.length + 1) ^ 4 * (s.bound.size + 3) ^ 2 + 2,
      (step^[m] s).pairings.length < s.pairings.length := by
  set k := s.pairings.length with hk
  set L := s.bound.size with hL
  by_contra! hge
  set T := 32 * (k + 1) ^ 4 * (L + 3) ^ 2 + 1 with hT
  have hlen : ∀ m ≤ T + 1, (step^[m] s).pairings.length = k := fun m hm =>
    le_antisymm (h.length_iterate_le (Nat.zero_le m)) (hge m (by omega))
  have hne' : ∀ m ≤ T + 1, (step^[m] s).pairings ≠ [] := fun m hm hnil => by
    have := hlen m hm
    rw [hnil, List.length_nil] at this
    exact hne (List.length_eq_zero_iff.1 this.symm)
  have hfirst : (step^[1] s).bound ≤ maxTop (step^[1] s).pairings := by
    rw [Function.iterate_one]
    by_cases hlt : s.bound ≤ maxTop s.pairings
    · exact (h.exists_isCycle le_rfl hlt hne (hlen 1 (by omega))).1
    rcases h.exists_step with ⟨p, q, hp, hq, -, he⟩ | ⟨-, ⟨-, he⟩ | ⟨hle, -⟩⟩
    · have := hlen 1 (by omega)
      rw [Function.iterate_one, he] at this
      simp only [mergeStep, List.length_cons, List.length_erase_of_mem hq,
        List.length_erase_of_mem hp] at this
      have := List.length_pos_of_mem hq
      rw [List.length_erase_of_mem hp] at this
      omega
    · rw [he]
      exact le_rfl
    · exact absurd hle hlt
  have hstep : ∀ m, 1 ≤ m → m ≤ T →
      (step^[m] s).bound ≤ maxTop (step^[m] s).pairings := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => hfirst
    | succ m hm ih =>
      intro hmT
      rw [Function.iterate_succ_apply']
      refine ((h.iterate m).1.exists_isCycle le_rfl (ih (by omega)) (hne' m (by omega)) ?_).1
      rw [← Function.iterate_succ_apply' step m s, hlen _ (by omega), hlen _ (by omega)]
  have hseq : ∀ m, m ≤ T → ∃ P : ℕ → Fin k → Pairing, ∃ J : ℕ → Fin k,
      (List.ofFn (P m)).Perm (step^[m + 1] s).pairings ∧ IsPhase s.bound P J m := by
    intro m
    induction m with
    | zero =>
      intro _
      have hl := hlen 1 (by omega)
      exact ⟨fun _ i => (step^[1] s).pairings[i.1]'(hl.symm ▸ i.2),
        fun _ => ⟨0, List.length_pos_iff.2 hne⟩,
        List.Perm.of_eq (List.ext_getElem (by rw [List.length_ofFn, hl]) (by simp)),
        fun r hr => absurd hr (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨P, J, hP, hphase⟩ := ih (by omega)
      obtain ⟨Q, j, hQ, hcyc⟩ := ((h.iterate (m + 1)).1.exists_isCycle (h.iterate (m + 1)).2
        (hstep _ (by omega) (by omega)) (hne' _ (by omega)) (by
          rw [← Function.iterate_succ_apply' step (m + 1) s, hlen _ (by omega),
            hlen _ (by omega)])).2 (P m) hP
      refine ⟨fun r => if r ≤ m then P r else Q, fun r => if r < m then J r else j, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), Function.iterate_succ_apply']
        exact hQ
      · intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
        · simpa [hr, hr.le, Nat.succ_le_of_lt hr] using hphase r hr
        · simpa using hcyc
  obtain ⟨P, J, -, hphase⟩ := hseq T le_rfl
  have := hphase.length_le
  rw [Fintype.card_fin] at this
  have h1 : k * L + 1 ≤ (k + 1) * (L + 3) := by nlinarith
  have h2 : (4 * k + 2) * (L + 2) ≤ 4 * (k + 1) * (L + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (k * L + 1) * (8 * k) * (k * ((4 * k + 2) * (L + 2))) ≤
      ((k + 1) * (L + 3)) * (8 * (k + 1)) * ((k + 1) * (4 * (k + 1) * (L + 3))) :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (Nat.mul_le_mul (by omega) h2)
  have h4 : ((k + 1) * (L + 3)) * (8 * (k + 1)) * ((k + 1) * (4 * (k + 1) * (L + 3))) =
      32 * (k + 1) ^ 4 * (L + 3) ^ 2 := by ring
  rw [← hL] at this
  omega

/-- A valid state is used up by `fuel` steps: no pairing and no point is left. -/
theorem IsValid.iterate_fuel (h : s.IsValid) :
    (step^[fuel s.pairings.length s.bound] s).pairings = [] ∧
      (step^[fuel s.pairings.length s.bound] s).bound = 0 := by
  set B := 32 * (s.pairings.length + 1) ^ 4 * (s.bound.size + 3) ^ 2 + 2 with hB
  have hdown : ∀ d ≤ s.pairings.length,
      (step^[d * B] s).pairings.length ≤ s.pairings.length - d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      have hle := ih (by omega)
      by_cases h0 : (step^[d * B] s).pairings = []
      · have := h.length_iterate_le (show d * B ≤ (d + 1) * B by rw [Nat.succ_mul]; omega)
        rw [h0, List.length_nil] at this
        omega
      obtain ⟨m, hm, hlt⟩ := (h.iterate (d * B)).1.exists_length_lt h0
      have hmB : m ≤ B := hm.trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.succ_le_succ (h.length_iterate_le (Nat.zero_le _))) 4))
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size (h.iterate _).2) 3) 2)) 2)
      rw [← Function.iterate_add_apply] at hlt
      have := h.length_iterate_le (show m + d * B ≤ (d + 1) * B by rw [Nat.succ_mul]; omega)
      omega
  have hfuel : s.pairings.length * B + 1 ≤ fuel s.pairings.length s.bound := by
    simp only [fuel, hB]
    generalize s.pairings.length = k
    have hL : 0 < s.bound.size + 3 := by omega
    generalize s.bound.size + 3 = L' at *
    have h1 : 1 ≤ (k + 1) ^ 4 * L' ^ 2 :=
      Nat.mul_pos (pow_pos (by omega) 4) (pow_pos (by omega) 2)
    have h2 : k * 1 ≤ (k + 1) * ((k + 1) ^ 4 * L' ^ 2) := Nat.mul_le_mul (by omega) h1
    have h3 : k * ((k + 1) ^ 4 * L' ^ 2) ≤ (k + 1) * ((k + 1) ^ 4 * L' ^ 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have h6 : 1 * 1 ≤ (k + 1) * ((k + 1) ^ 4 * L' ^ 2) := Nat.mul_le_mul (by omega) h1
    have h4 : 64 * (k + 1) ^ 5 * L' ^ 2 = 64 * ((k + 1) * ((k + 1) ^ 4 * L' ^ 2)) := by ring
    have h5 : k * (32 * (k + 1) ^ 4 * L' ^ 2 + 2) =
        32 * (k * ((k + 1) ^ 4 * L' ^ 2)) + 2 * (k * 1) := by
      ring
    omega
  obtain ⟨m, hm⟩ : ∃ m, fuel s.pairings.length s.bound = m + 1 :=
    ⟨fuel s.pairings.length s.bound - 1, by omega⟩
  have hnil : (step^[m] s).pairings = [] := List.length_eq_zero_iff.1 (by
    have := h.length_iterate_le (show s.pairings.length * B ≤ m by omega)
    have := hdown _ le_rfl
    omega)
  rw [hm, Function.iterate_succ_apply']
  exact (h.iterate m).1.step_nil hnil

end State

end NormalSurfaces.OrbitCount
