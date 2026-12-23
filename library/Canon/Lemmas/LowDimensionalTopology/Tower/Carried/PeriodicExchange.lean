/-
An exchange along periodic lines.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ReturnPath
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SameSides

/-!
# Exchanging a return

A sheet with a returning colour has an even patch and an odd patch between the same two crossings,
on opposite sides of them.  The translates of the two patches make an exchange set below, with at
most one chosen side at every trace and one at the crossings of the return.  So the exchange lowers
the defect.  It leaves both names among the points, as a name can be lost only where every chosen
region has one parity.

## Main results

* `LowDimensionalTopology.Tower.Carried.point_exchange_not_const`: an exchange with regions of both parities
  keeps both names.
* `LowDimensionalTopology.Tower.Carried.exists_exchange_of_returning`: **a returning colour gives a smaller
  defect with both names**.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.Carried

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}

omit [Group G] in
/-- Where no trace has two chosen sides and both parities are chosen, both names stay. -/
theorem point_exchange_not_const {f : CellFlag x × ℕ → Bool} (hf : N.IsExchangeSet f)
    (hle : ∀ φ v, N.IsTrace φ v → chosenSides f (φ, v) ≤ 1) {a b : CellFlag x × ℕ}
    (ha : N.IsRegion a.1 a.2) (he : ¬ Odd a.2) (hfa : f a = true)
    (hb : N.IsRegion b.1 b.2) (ho : Odd b.2) (hfb : f b = true) :
    (∃ φ, (N.exchange f hf).point φ = true) ∧ ∃ φ, (N.exchange f hf).point φ = false := by
  suffices H : ∀ e, ¬ ∀ φ, (N.exchange f hf).point φ = e from
    ⟨by simpa using H false, by simpa using H true⟩
  intro e hconst
  -- all names are constant
  have hall : ∀ (C : Column τ) (s : Fin 3) (j : ℕ), j < edgeCount x C.edge →
      (N.exchange f hf).columnNames C s j = e := fun C s j hj => by
    have h2 : ∀ i < edgeCount x C.edge, (N.exchange f hf).columnNames C 2 i = e := fun i hi => by
      unfold Naming.columnNames edgeStack
      rw [dif_pos hi]
      exact hconst _
    have h := ((N.exchange f hf).count_columnNames C s).trans
      ((N.exchange f hf).count_columnNames C 2).symm
    cases e
    · exact Bool.eq_false_iff.2 (Nat.count_iff_forall_not.1
        (h.trans (Nat.count_iff_forall_not.2 fun i hi => by simp [h2 i hi])) j hj)
    · exact Nat.count_iff_forall.1 (h.trans (Nat.count_iff_forall.2 h2)) j hj
  -- so every trace has one chosen side
  have heven : ∀ φ c, N.IsTrace φ (2 * c) → chosenSides f (φ, 2 * c) = 1 := by
    intro φ c hv
    have hh : ∀ s, flagHeight (N.names s) φ =
        stackHeight (N.columnNames (flagColumn φ) s) φ.index := fun _ => rfl
    have hcol : ∀ w, N.columnChoice f (flagColumn φ) φ.index w = f (φ, w) := fun w => by
      rw [Naming.columnChoice, dif_pos (show φ.index < edgeCount x (flagColumn φ).edge from
        φ.index_lt_edgeCount), N.columnRegion_flagColumn]
    have hjump : ∀ d, jump (N.columnChoice f (flagColumn φ)) (φ.index + 1) d =
        1 - (chosenSides f (φ, 2 * d) : ℤ) := fun d => by
      rw [jump, Nat.add_sub_cancel, hcol, hcol]
      simp [chosenSides]
    let count : Fin 3 → ℕ := fun s =>
      Nat.count (fun j => N.columnNames (flagColumn φ) s j = true) (φ.index + 1)
    obtain ⟨s, t, hs, ht⟩ : ∃ s t, count s ≤ c ∧ c < count t := by
      obtain ⟨s, t, hst⟩ := (N.isTrace_iff φ _).1 hv
      rw [hh, hh] at hst
      have hc : ¬ (c < count s ↔ c < count t) := crosses_iff_two_mul_lt.2 hst
      by_cases h : c < count s
      exacts [⟨t, s, by omega, h⟩, ⟨s, t, by omega, by omega⟩]
    have hi : φ.index + 1 ≤ edgeCount x (flagColumn φ).edge := φ.index_lt_edgeCount
    have hnn : ∀ d ∈ Finset.Ico (count s) (count t),
        0 ≤ jump (N.columnChoice f (flagColumn φ)) (φ.index + 1) d := fun d hd => by
      rw [Finset.mem_Ico] at hd
      have hv' : N.IsTrace φ (2 * d) := (N.isTrace_iff φ _).2 ⟨s, t, by
        rw [hh, hh]
        exact crosses_iff_two_mul_lt.1 (show ¬ (d < count s ↔ d < count t) by omega)⟩
      have := hle φ _ hv'
      rw [hjump]
      omega
    have hnew := count_congr (n := φ.index + 1) fun j hj =>
      (hall (flagColumn φ) s j (lt_of_lt_of_le hj hi)).trans
        (hall (flagColumn φ) t j (lt_of_lt_of_le hj hi)).symm
    simp only [Naming.columnNames_exchange hf] at hnew
    have hsum : ∑ d ∈ Finset.Ico (count s) (count t),
        jump (N.columnChoice f (flagColumn φ)) (φ.index + 1) d = 0 := by
      rw [Finset.sum_Ico_eq_sub _ (by omega : count s ≤ count t)]
      have h := hf.count_eq (flagColumn φ) s t hi
      rw [hnew] at h
      simp only [jumpSum] at h
      linarith
    have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum c (Finset.mem_Ico.2 ⟨hs, ht⟩)
    rw [hjump] at h
    omega
  have hone : ∀ φ v, N.IsTrace φ v → chosenSides f (φ, v) = 1 := fun φ v hv => by
    obtain ⟨c, rfl | rfl⟩ := v.even_or_odd'
    · exact heven φ c hv
    · rw [hf.twin _ _ hv, N.twin_odd]
      exact heven _ c (N.isTrace_lowerFlag hv)
  -- so the chosen regions are those of one parity
  have hpar : ∀ φ h, N.IsRegion φ h → f (φ, h) = (e ^^ decide (h % 2 = 1)) := by
    intro φ
    let P : ℕ → Prop := fun h => f (φ, h) = (e ^^ decide (h % 2 = 1))
    have hmove : ∀ m n, m ≤ n → N.IsRegion φ m → N.IsRegion φ n → (P m ↔ P n) := by
      intro m n hmn hm
      induction n, hmn using Nat.le_induction with
      | base => exact fun _ => Iff.rfl
      | succ n hmn ih =>
        intro hn
        have hv : N.IsTrace φ n :=
          ⟨hm.1.imp fun _ h => h.trans hmn, hn.2.imp fun _ h => Nat.lt_of_succ_le h⟩
        refine (ih hv.isRegion.1).trans ?_
        have hs := hone φ n hv
        unfold chosenSides at hs
        dsimp only at hs
        have hn2 : decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
          rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]
        simp only [P, hn2]
        revert hs
        cases f (φ, n) <;> cases f (φ, n + 1) <;> cases e <;> cases decide (n % 2 = 1) <;> simp
    have hp : P (flagHeight N.point φ) := by
      have h : (N.point φ ^^ f (φ, flagHeight N.point φ)) = e := hconst φ
      rw [N.point_eq_odd φ] at h
      show f (φ, flagHeight N.point φ) = (e ^^ decide (flagHeight N.point φ % 2 = 1))
      revert h
      cases f (φ, flagHeight N.point φ) <;> cases e <;>
        cases decide (flagHeight N.point φ % 2 = 1) <;> simp
    have hreg : N.IsRegion φ (flagHeight N.point φ) := N.isRegion_flagHeight 2 φ
    intro h hh
    rcases le_total (flagHeight N.point φ) h with hle' | hle'
    exacts [(hmove _ _ hle' hreg hh).1 hp, (hmove _ _ hle' hh hreg).2 hp]
  have h₁ := hpar _ _ ha
  have h₂ := hpar _ _ hb
  rw [show (a.1, a.2) = a from rfl, hfa] at h₁
  rw [show (b.1, b.2) = b from rfl, hfb, decide_eq_true (Nat.odd_iff.1 ho)] at h₂
  rw [decide_eq_false fun h => he (Nat.odd_iff.2 h)] at h₁
  revert h₁ h₂
  cases e <;> simp

variable {col : Quotient (N.lift hκ).cellSetoid → ZMod 2} {h : ZMod 2} {a b p q u v z : Site G x}

/-- A translate of an inside trace is never on the curve of the twin of one. -/
theorem IsReturning.not_traceSetoid_translate_twin (hR : IsReturning N hκ z col h) (hz : Odd z.2)
    {t : G} (hu : IsInside N hκ col h u) (hv : IsInside N hκ col h v) :
    ¬ (N.lift hκ).traceSetoid (translateRegion t u) ((N.lift hκ).twin v) := fun e => by
  have htu := (N.isTrace_translate hκ t u).2 hu.1
  have hu' := hR.mem_sheet_of_isInside hu hz
  have hS : sheetSetoid N hκ z (translateRegion t (traceSide u true)) :=
    Setoid.trans' _ (Setoid.trans' _ (hR.mem_sheet_of_isInside hv hz) (sheet_twin hv.1))
      (Setoid.symm' _ (sheet_of_patch ((N.lift hκ).patchSetoid_traceSide e true)))
  have hkeep := hR.keep t (Setoid.trans' _ hS
    (Setoid.symm' _ (sheetSetoid_translate t hu'))) _
    ((N.lift hκ).isRegion_traceSide hu.1 false) true
  exact hR.not_traceSetoid_twin hz ⟨htu, hkeep.trans hu.2⟩ hv e

variable [Finite τ] (hP : IsPeriodicWalls N hκ)
include hP

/-- Two lines of a patch are all its lines. -/
theorem traceSetoid_or_of_patch {j : Bool} (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hq : (N.lift hκ).IsTrace q.1 q.2)
    (hpq : (N.lift hκ).patchSetoid (traceSide p j) (traceSide q j))
    (hne : ¬ (N.lift hκ).traceSetoid p q) (r : Site G x) (hr : (N.lift hκ).IsTrace r.1 r.2)
    (hpr : (N.lift hκ).patchSetoid (traceSide p j) (traceSide r j)) :
    (N.lift hκ).traceSetoid p r ∨ (N.lift hκ).traceSetoid q r :=
  or_iff_not_imp_left.2 fun h => by
    by_contra h'
    exact not_three_ends hP hp hq hr hpq hpr hne h h'

/-- Two lines with a common even patch have no common odd patch on the same side. -/
theorem not_patch_true (hu : (N.lift hκ).IsTrace u.1 u.2) (hv : (N.lift hκ).IsTrace v.1 v.2)
    (hne : ¬ (N.lift hκ).traceSetoid u v)
    (hfalse : (N.lift hκ).patchSetoid (traceSide u false) (traceSide v false)) :
    ¬ (N.lift hκ).patchSetoid (traceSide u true) (traceSide v true) := fun htrue => by
  have hW := fun j => traceSide_mem_wallRegions hu (Setoid.refl' (wallSetoid hx hκ) u.1) j
  have hpatch : ∀ j, (N.lift hκ).patchSetoid (traceSide u j) (traceSide v j) := fun j => by
    cases j
    exacts [hfalse, htrue]
  have hends := fun j => traceSetoid_or_of_patch hP hu hv (hpatch j) hne
  set K := patchSet N hκ (traceSide u false) ∪ patchSet N hκ (traceSide u true)
  have hK : IsWallSet N hκ u.1 K :=
    (isWallSet_patchSet (hW false)).union (isWallSet_patchSet (hW true))
  have hnone : ∀ r, r ∉ endSet N hκ K := fun r hr => by
    have hin : ∀ j, (N.lift hκ).patchSetoid (traceSide u j) (traceSide r j) →
        ∀ i, traceSide r i ∈ K := fun j hj i => by
      have hi : traceSide r i ∈ patchSet N hκ (traceSide u i) := by
        rcases hends j r hr.1 hj with e | e
        · exact (N.lift hκ).patchSetoid_traceSide e i
        · exact Setoid.trans' _ (hpatch i) ((N.lift hκ).patchSetoid_traceSide e i)
      cases i
      exacts [Or.inl hi, Or.inr hi]
    have hside : ∀ i, traceSide r i ∈ K →
        (N.lift hκ).patchSetoid (traceSide u i) (traceSide r i) := fun i h => by
      rcases h with h | h <;> obtain rfl := eq_of_patchSetoid_traceSide h <;> exact h
    exact (mem_endSet_iff hr.1 true).1 hr
      ⟨fun h => hin true (hside _ h) _, fun h => hin false (hside _ h) _⟩
  rcases hK.eq_empty_or_wall hnone with h | h
  · exact Set.eq_empty_iff_forall_notMem.1 h (traceSide u false)
      (Or.inl (Setoid.refl' (N.lift hκ).patchSetoid _))
  · exact not_wall_subset_of_pair hP (i := false) (j := true) Bool.false_ne_true hu (hends false)
      (hends true) h.ge

variable (hexact : ∀ c : τ × G → Fin 4 → Fin 4 → ZMod 2,
    IsEdgeCocycle (liftGluing g κ hκ) c → IsExactCocycle (liftGluing g κ hκ) c)
include hexact

/-- A returning colour has an even and an odd patch across one pair of crossings. -/
theorem exists_cross_return (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hR : IsReturning N hκ (traceSide p true) col h) :
    ∃ u v, IsPaired N hκ col h u v ∧
      (N.lift hκ).patchSetoid (traceSide ((N.lift hκ).twin u) true)
        (traceSide ((N.lift hκ).twin v) true) := by
  obtain ⟨u, v, r, huv, hur, hvr⟩ := exists_return hP hexact hp hR
  obtain ⟨hu, hv, hne, hfalse⟩ := huv
  refine ⟨u, v, ⟨hu, hv, hne, hfalse⟩, ?_⟩
  have hW : wallSetoid hx hκ u.1 v.1 :=
    Naming.flagSetoid_of_patchSetoid (a := traceSide u false) (b := traceSide v false) hfalse
  have hmix : ∀ {s t : Site G x}, (N.lift hκ).patchSetoid (traceSide s true) (traceSide t true) →
      wallSetoid hx hκ s.1 t.1 := fun {s t} h' =>
    Naming.flagSetoid_of_patchSetoid (a := traceSide s true) (b := traceSide t true) h'
  rcases hur with hur | hur <;> rcases hvr with hvr | hvr <;>
    have e := Setoid.trans' _ (Setoid.symm' _ hur) hvr
  · exact absurd e (not_patch_true hP hu.1 hv.1 hne hfalse)
  · exact absurd (Setoid.trans' _ (Setoid.symm' _ (hmix e)) hW) (hP.twins v hv.1)
  · exact absurd (Setoid.trans' _ (hmix e) (Setoid.symm' _ hW)) (hP.twins u hu.1)
  · exact e

/-- **A returning colour gives a smaller defect with both names.** -/
theorem exists_exchange_of_returning (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hR : IsReturning N hκ (traceSide p true) col h) :
    ∃ M : Naming g hx, M.defect < N.defect ∧ (∃ φ, M.point φ = true) ∧
      ∃ φ, M.point φ = false := by
  classical
  have hz : Odd (traceSide p true).2 := (odd_traceSide p true).2 rfl
  obtain ⟨u, v, ⟨hu, hv, hne, hfalse⟩, htrue⟩ := exists_cross_return hP hexact hp hR
  have htu := (N.lift hκ).isTrace_twin hu.1
  have htv := (N.lift hκ).isTrace_twin hv.1
  have hne' : ¬ (N.lift hκ).traceSetoid ((N.lift hκ).twin u) ((N.lift hκ).twin v) := fun e => by
    have e' := (N.lift hκ).twin_traceSetoid e
    rw [(N.lift hκ).twin_twin hu.1, (N.lift hκ).twin_twin hv.1] at e'
    exact hne e'
  let f : Site G x → Bool := fun a => decide (a ∈ patchSet N hκ (traceSide u false) ∪
    patchSet N hκ (traceSide ((N.lift hκ).twin u) true))
  have hf : ∀ a b, (N.lift hκ).patchSetoid a b → f a = f b := fun a b h' => decide_eq_decide.2
    (or_congr ⟨fun e => Setoid.trans' _ e h', fun e => Setoid.trans' _ e (Setoid.symm' _ h')⟩
      ⟨fun e => Setoid.trans' _ e h', fun e => Setoid.trans' _ e (Setoid.symm' _ h')⟩)
  let F := Naming.shadow f
  -- the chosen sides of a trace
  let A : Site G x → Prop := fun q => ∃ k : G, (N.lift hκ).traceSetoid u (translateRegion k q) ∨
    (N.lift hκ).traceSetoid v (translateRegion k q)
  let B : Site G x → Prop := fun q => A ((N.lift hκ).twin q)
  have hA : ∀ q : Site G x, (N.lift hκ).IsTrace q.1 q.2 →
      (F (traceSide (flagBelow q.1, q.2) false) = true ↔ A q) := fun q hq => by
    refine (Naming.shadow_below f (traceSide q false)).trans (exists_congr fun k => ?_)
    have hk := (N.isTrace_translate hκ k q).2 hq
    show f (traceSide (translateRegion k q) false) = true ↔ _
    simp only [f, decide_eq_true_eq, Set.mem_union, patchSet, Set.mem_ofPred_eq]
    refine ⟨fun h' => ?_, fun h' => Or.inl ?_⟩
    · rcases h' with h' | h'
      · exact traceSetoid_or_of_patch hP hu.1 hv.1 hfalse hne _ hk h'
      · exact absurd (eq_of_patchSetoid_traceSide h') (by decide)
    · rcases h' with e | e
      · exact (N.lift hκ).patchSetoid_traceSide e false
      · exact Setoid.trans' _ hfalse ((N.lift hκ).patchSetoid_traceSide e false)
  have hB : ∀ q : Site G x, (N.lift hκ).IsTrace q.1 q.2 →
      (F (traceSide (flagBelow q.1, q.2) true) = true ↔ B q) := fun q hq => by
    refine (Naming.shadow_below f (traceSide q true)).trans (exists_congr fun k => ?_)
    have hk := (N.isTrace_translate hκ k q).2 hq
    have htwin : ∀ {s : Site G x}, (N.lift hκ).IsTrace s.1 s.2 →
        ((N.lift hκ).traceSetoid s (translateRegion k ((N.lift hκ).twin q)) ↔
          (N.lift hκ).traceSetoid ((N.lift hκ).twin s) (translateRegion k q)) := fun {s} hs => by
      rw [← N.twin_translate hκ]
      refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> have h'' := (N.lift hκ).twin_traceSetoid h'
      · rwa [(N.lift hκ).twin_twin hk] at h''
      · rwa [(N.lift hκ).twin_twin hs] at h''
    show f (traceSide (translateRegion k q) true) = true ↔ _
    simp only [f, decide_eq_true_eq, Set.mem_union, patchSet, Set.mem_ofPred_eq, htwin hu.1,
      htwin hv.1]
    refine ⟨fun h' => ?_, fun h' => Or.inr ?_⟩
    · rcases h' with h' | h'
      · exact absurd (eq_of_patchSetoid_traceSide h') (by decide)
      · exact traceSetoid_or_of_patch hP htu htv htrue hne' _ hk h'
    · rcases h' with e | e
      · exact (N.lift hκ).patchSetoid_traceSide e true
      · exact Setoid.trans' _ htrue ((N.lift hκ).patchSetoid_traceSide e true)
  have hcount : ∀ q : Site G x, (N.lift hκ).IsTrace q.1 q.2 →
      chosenSides F (flagBelow q.1, q.2) =
        (if A q then 1 else 0) + (if B q then 1 else 0) := fun q hq => by
    rw [Naming.chosenSides_eq]
    refine congr_arg₂ (· + ·) ?_ ?_
    · rw [← if_congr (hA q hq) rfl rfl]
      cases F (traceSide (flagBelow q.1, q.2) false) <;> rfl
    · rw [← if_congr (hB q hq) rfl rfl]
      cases F (traceSide (flagBelow q.1, q.2) true) <;> rfl
  -- no trace has two
  have hnot : ∀ q : Site G x, (N.lift hκ).IsTrace q.1 q.2 → A q → ¬ B q := by
    rintro q hq ⟨k, hk⟩ ⟨k', hk'⟩
    obtain ⟨w, hw, e⟩ : ∃ w, IsInside N hκ col h w ∧
        (N.lift hκ).traceSetoid w (translateRegion k q) := by
      rcases hk with e | e
      exacts [⟨u, hu, e⟩, ⟨v, hv, e⟩]
    obtain ⟨w', hw', e'⟩ : ∃ w, IsInside N hκ col h w ∧
        (N.lift hκ).traceSetoid w (translateRegion k' ((N.lift hκ).twin q)) := by
      rcases hk' with e | e
      exacts [⟨u, hu, e⟩, ⟨v, hv, e⟩]
    rw [← N.twin_translate hκ] at e'
    have e'' := (N.lift hκ).twin_traceSetoid e'
    rw [(N.lift hκ).twin_twin ((N.isTrace_translate hκ k' q).2 hq)] at e''
    have e₁ := N.traceSetoid_translate hκ (k' * k⁻¹) e
    rw [translateRegion_mul, inv_mul_cancel_right] at e₁
    exact hR.not_traceSetoid_translate_twin hz hw hw' (Setoid.trans' _ e₁ (Setoid.symm' _ e''))
  have hle : ∀ q : Site G x, (N.lift hκ).IsTrace q.1 q.2 →
      chosenSides F (flagBelow q.1, q.2) ≤ 1 := fun q hq => by
    rw [hcount q hq]
    by_cases h' : A q
    · simp [h', hnot q hq h']
    · by_cases h'' : B q <;> simp [h', h'']
  have hlift : ∀ φ w, N.IsTrace φ w → ∃ q : Site G x, (N.lift hκ).IsTrace q.1 q.2 ∧
      (flagBelow q.1, q.2) = (φ, w) := fun φ w hw =>
    ⟨(liftFlag φ (1 : G), w), (N.isTrace_lift hκ _ _).2 hw, rfl⟩
  have hF : N.IsExchangeSet F := by
    refine ⟨fun a b h' => Naming.shadow_patch hκ hf h', fun φ w hw => ?_⟩
    obtain ⟨q, hq, e⟩ := hlift φ w hw
    have htq := (N.lift hκ).isTrace_twin hq
    have h₂ := hcount _ htq
    rw [N.twin_below hκ q] at h₂
    rw [← e, hcount q hq]
    refine Eq.trans ?_ h₂.symm
    simp only [B, (N.lift hκ).twin_twin hq]
    exact add_comm _ _
  refine ⟨N.exchange F hF, ?_, ?_⟩
  · refine Naming.defect_exchange_lt hF ((N.isTrace_lift hκ _ _).1 hu.1) ?_
    have hAu : A u := ⟨1, Or.inl (by rw [translateRegion_one])⟩
    rw [hcount u hu.1, if_pos hAu, if_neg (hnot u hu.1 hAu)]
  · have hin : ∀ a : Site G x, a ∈ patchSet N hκ (traceSide u false) ∪
        patchSet N hκ (traceSide ((N.lift hκ).twin u) true) →
        F (flagBelow a.1, a.2) = true := fun a ha =>
      (Naming.shadow_below f a).2 ⟨1, by rw [translateRegion_one]; exact decide_eq_true ha⟩
    refine point_exchange_not_const hF (fun φ w hw => ?_)
      (a := (flagBelow (traceSide u false).1, (traceSide u false).2))
      (b := (flagBelow (traceSide ((N.lift hκ).twin u) true).1,
        (traceSide ((N.lift hκ).twin u) true).2))
      ((N.isRegion_lift hκ _ _).1 ((N.lift hκ).isRegion_traceSide hu.1 false))
      (fun h' => Bool.false_ne_true ((odd_traceSide u false).1 h'))
      (hin _ (Or.inl (Setoid.refl' (N.lift hκ).patchSetoid _)))
      ((N.isRegion_lift hκ _ _).1 ((N.lift hκ).isRegion_traceSide htu true))
      ((odd_traceSide _ true).2 rfl) (hin _ (Or.inr (Setoid.refl' (N.lift hκ).patchSetoid _)))
    obtain ⟨q, hq, e⟩ := hlift φ w hw
    exact e ▸ hle q hq

end LowDimensionalTopology.Tower.Carried
