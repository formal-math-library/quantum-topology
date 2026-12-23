import Canon.Lemmas.WFoam.SKTG.Isotopy.Create
import Canon.Lemmas.WFoam.SKTG.Isotopy.Lay

/-!
# A piece moved across a crossing

A piece that passes over or under everything is moved across a crossing of a plane diagram: two new
crossings with one of the two strands are made, and then comes a third move.

## Main results

* `WFoamB.SKTG.leads_triangle`: the third move for a piece over or under both others.
* `WFoamB.SKTG.leads_lay_crossing`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {s : ℕ → Bool} {κ : ℕ} {D : Diagram Bool} {up b : Bool} {nm : Port → ℕ}
  {u t : List Port} {p q : Port}

theorem swapFun_symm (x y : Mark) : swapFun x y = swapFun y x := by
  funext z
  unfold swapFun
  split_ifs with h1 h2 <;> simp_all

theorem swapFun_comm {x y x' y' : Mark} (h1 : x ≠ x') (h2 : x ≠ y') (h3 : y ≠ x') (h4 : y ≠ y') :
    swapFun x y ∘ swapFun x' y' = swapFun x' y' ∘ swapFun x y := by
  funext z
  simp only [Function.comp_apply, swapFun]
  split_ifs <;> simp_all

theorem comp_comp_of_commute {f g h : Mark → Mark} (h₁ : f ∘ g = g ∘ f) (h₂ : f ∘ h = h ∘ f)
    (h₃ : g ∘ h = h ∘ g) : h ∘ g ∘ f = f ∘ g ∘ h ∧ h ∘ f ∘ g = f ∘ g ∘ h ∧
      g ∘ f ∘ h = f ∘ g ∘ h := by
  have e : h ∘ f ∘ g = f ∘ g ∘ h := by rw [h₃, ← Function.comp_assoc, ← h₂, Function.comp_assoc]
  refine ⟨by rw [← h₁, e], e, ?_⟩
  rw [← Function.comp_assoc, ← h₁, Function.comp_assoc]

/-- The change of the marks in a third move: a piece with the crossings `a` and `c` is moved across
the crossing `x`, `c` on the strand that is over at `x` exactly when `o` holds. -/
def triangleMap (up o : Bool) (a c x : ℕ) : Mark → Mark :=
  swapFun (pieceMark (!o) x) (legMark up a) ∘ swapFun (pieceMark o x) (legMark up c) ∘
    swapFun (pieceMark up a) (pieceMark up c)

theorem pieceMark_ne_legMark_of_ne {up o : Bool} {a x : ℕ} (h : x ≠ a) :
    pieceMark o x ≠ legMark up a ∧ pieceMark o x ≠ pieceMark up a ∧ legMark o x ≠ legMark up a := by
  have h1 : ∀ {y z : Mark} {i j : ℕ}, y.chord = some i → z.chord = some j → i ≠ j → y ≠ z :=
    fun hy hz hij e => hij (Option.some.inj (hy.symm.trans (e ▸ hz)))
  exact ⟨h1 (chord_pieceMark _ _) (chord_legMark _ _) h,
    h1 (chord_pieceMark _ _) (chord_pieceMark _ _) h, h1 (chord_legMark _ _) (chord_legMark _ _) h⟩

/-- **The third move**, for a piece that passes over or under both others. -/
theorem leads_triangle {up o i j k : Bool} {a c x : ℕ} {d : Diagram Bool} (hac : a ≠ c)
    (hax : a ≠ x)
    (hcx : c ≠ x) (h₁ : Joins i (pieceMark o x) (legMark up c) d)
    (h₂ : Joins j (pieceMark (!o) x) (legMark up a) d)
    (h₃ : Joins k (pieceMark up a) (pieceMark up c) d) (hs₁ : (s a == s c) = (i == j))
    (hs₂ : (s c == s x) = ((k == j) == (up == o))) :
    Leads s d (d.mapMarks (triangleMap up o a c x)) := by
  have hxx : pieceMark (!o) x ≠ pieceMark o x := by
    cases o
    exacts [over_ne _ _, (over_ne _ _).symm]
  have e1 : swapFun (pieceMark (!o) x) (legMark up a) ∘ swapFun (pieceMark o x) (legMark up c) =
      swapFun (pieceMark o x) (legMark up c) ∘ swapFun (pieceMark (!o) x) (legMark up a) :=
    swapFun_comm hxx (pieceMark_ne_legMark_of_ne hcx.symm).1
      (pieceMark_ne_legMark_of_ne hax.symm).1.symm
      (mt legMark_inj.1 hac)
  have e2 : swapFun (pieceMark (!o) x) (legMark up a) ∘ swapFun (pieceMark up a) (pieceMark up c) =
      swapFun (pieceMark up a) (pieceMark up c) ∘ swapFun (pieceMark (!o) x) (legMark up a) :=
    swapFun_comm (pieceMark_ne_legMark_of_ne hax.symm).2.1 (pieceMark_ne_legMark_of_ne hcx.symm).2.1
      (legMark_ne_pieceMark _ _ _) (legMark_ne_pieceMark _ _ _)
  have e3 : swapFun (pieceMark o x) (legMark up c) ∘ swapFun (pieceMark up a) (pieceMark up c) =
      swapFun (pieceMark up a) (pieceMark up c) ∘ swapFun (pieceMark o x) (legMark up c) :=
    swapFun_comm (pieceMark_ne_legMark_of_ne hax.symm).2.1 (pieceMark_ne_legMark_of_ne hcx.symm).2.1
      (legMark_ne_pieceMark _ _ _) (legMark_ne_pieceMark _ _ _)
  obtain ⟨k1, k2, k3⟩ := comp_comp_of_commute e1 e2 e3
  cases up <;> cases o
  · refine Eq.mp (congrArg _ ?_)
      (leads_moveR3 (a := x) (b := a) (c := c) (t₁ := j) (t₂ := i) (t₃ := k)
      hcx.symm hax.symm hac h₂ h₁ h₃ ?_ ?_)
    · simp only [swapMarks_eq, mapMarks_mapMarks]
      exact congrArg (fun g => d.mapMarks g) k1
    · revert hs₁ hs₂; cases s a <;> cases s c <;> cases s x <;> cases i <;>
        cases j <;> cases k <;> decide
    · revert hs₁ hs₂; cases s a <;> cases s c <;> cases s x <;> cases i <;>
        cases j <;> cases k <;> decide
  · refine Eq.mp (congrArg _ ?_)
      (leads_moveR3 (a := x) (b := c) (c := a) (t₁ := i) (t₂ := j) (t₃ := !k)
      hax.symm hcx.symm hac.symm h₁ h₂ h₃.symm ?_ ?_)
    · simp only [swapMarks_eq, mapMarks_mapMarks]
      rw [swapFun_symm (Mark.under c) (Mark.under a)]
      exact congrArg (fun g => d.mapMarks g) k2
    · revert hs₁ hs₂; cases s a <;> cases s c <;> cases s x <;> cases i <;>
        cases j <;> cases k <;> decide
    · revert hs₁ hs₂; cases s a <;> cases s c <;> cases s x <;> cases i <;>
        cases j <;> cases k <;> decide
  · refine Eq.mp (congrArg _ ?_)
      (leads_moveR3 (a := a) (b := c) (c := x) (t₁ := k) (t₂ := !j) (t₃ := !i)
      hax hac hcx h₃ h₂.symm h₁.symm ?_ ?_)
    · simp only [swapMarks_eq, mapMarks_mapMarks]
      rw [swapFun_symm (Mark.under c), swapFun_symm (Mark.under a)]
      exact congrArg (fun g => d.mapMarks g) k3
    · revert hs₁ hs₂; cases s a <;> cases s c <;> cases s x <;> cases i <;>
        cases j <;> cases k <;> decide
    · revert hs₁ hs₂; cases s a <;> cases s c <;> cases s x <;> cases i <;>
        cases j <;> cases k <;> decide
  · refine Eq.mp (congrArg _ ?_)
      (leads_moveR3 (a := c) (b := a) (c := x) (t₁ := !k) (t₂ := !i) (t₃ := !j)
      hcx hac.symm hax h₃.symm h₁.symm h₂.symm ?_ ?_)
    · simp only [swapMarks_eq, mapMarks_mapMarks]
      unfold triangleMap
      rw [swapFun_symm (pieceMark (!true) x), swapFun_symm (pieceMark true x),
        swapFun_symm (pieceMark true a)]
      rfl
    · revert hs₁ hs₂; cases s a <;> cases s c <;> cases s x <;> cases i <;>
        cases j <;> cases k <;> decide
    · revert hs₁ hs₂; cases s a <;> cases s c <;> cases s x <;> cases i <;>
        cases j <;> cases k <;> decide

theorem mapMarks_weave {I : Port → List Mark} {w : List Mark} {ρ : Mark → Mark}
    (hD : ∀ z ∈ D.marks, z ≠ Mark.wen → z.chord ≠ some κ → ρ z = z) :
    (weave κ I w D).mapMarks ρ = weave κ (fun q => (I q).map ρ) (w.map ρ) D := by
  unfold weave
  rw [mapMarks_dress]
  refine dress_congr _ (fun z hz => ?_) fun ε => rfl
  rw [List.map_append, List.map_append, List.map_reverse]
  unfold core
  split_ifs with hw hκ
  · rfl
  · rfl
  · rw [List.map_singleton, hD z hz hw hκ]

/-- The crossing at the place `p` is put next to `p` and gets the name of another place. -/
theorem leads_lay_rename (h : IsNaming s up b nm D) (hW : (u ++ p :: t).Nodup)
    (h₀ : across D p ∉ u ++ p :: t) (hq : q ∉ u ++ p :: t) (hs : s (nm q) = s (nm p)) :
    Leads s (lay κ up b nm (u ++ p :: t) D)
      (weave κ (fun r => if r = p then [legMark up (nm q)] else
      near up nm (u ++ t) D r) (track up b nm (u ++ q :: t)) D) := by
  have hO := h.toIsOpen
  have hpW : p ∈ u ++ p :: t := by simp
  have hp' : p ∉ u ++ t := by
    have := List.nodup_append.1 hW
    simp only [List.nodup_cons, List.mem_cons] at this
    rw [List.mem_append, not_or]
    exact ⟨fun hu => this.2.2 _ hu _ (Or.inl rfl) rfl, this.2.1.1⟩
  set g : ℕ → ℕ := fun k => if k = nm p then nm q else k with hg
  have hgp : g (nm p) = nm q := if_pos rfl
  have hgr : ∀ {r}, r ≠ p → g (nm r) = nm r := fun hr => if_neg fun e => hr (h.injective e)
  have hG := gather_near (up := up) (nm := nm) hO hpW h₀
  refine (leads_gather hO p).1.trans ?_
  have hn : nm q ∉ names (weave κ (gather D p (near up nm (u ++ p :: t) D))
      (track up b nm (u ++ p :: t)) D) := by
    refine h.notMem_names (fun r x hx => ?_) (fun x => mem_track) hq
    rw [hG] at hx
    dsimp only at hx
    split_ifs at hx with k1 k2
    · exact ⟨p, hpW, List.mem_singleton.1 hx⟩
    · exact ⟨_, k2.1, List.mem_singleton.1 hx⟩
    · exact absurd hx List.not_mem_nil
  refine (leads_rename (g := g) (fun k hk k' hk' e => ?_) fun k hk => ?_).trans ?_
  · simp only [hg] at e
    split_ifs at e with h1 h2 h2
    · rw [h1, h2]
    · exact absurd (e ▸ hk') hn
    · exact absurd (e ▸ hk) hn
    · exact e
  · simp only [hg]
    split_ifs with h1
    · rw [h1, hs]
    · rfl
  · rw [mapMarks_weave fun z hz hzw _ => ?_]
    · have e1 : ∀ L : List Port, p ∉ L → (L.map fun r => pieceMark up (nm r)).map (Mark.map g) =
          L.map fun r => pieceMark up (nm r) := fun L hL => by
        rw [List.map_map]
        refine List.map_congr_left fun r hr => ?_
        rw [Function.comp_apply, map_pieceMark, hgr fun e => hL (e ▸ hr)]
      have hl : ∀ r, r ≠ p → (legMark up (nm r)).map g = legMark up (nm r) := fun r hr => by
        rw [map_legMark, hgr hr]
      have e2 : (fun r => (gather D p (near up nm (u ++ p :: t) D) r).map (Mark.map g)) = fun r =>
          if r = p then [legMark up (nm q)] else near up nm (u ++ t) D r := by
        funext r
        rw [hG]
        dsimp only
        by_cases k : r = p
        · rw [if_pos k, if_pos k, List.map_singleton, map_legMark, hgp]
        · rw [if_neg k, if_neg k, near]
          by_cases k1 : across D r ∈ u ++ t
          · have k2 : across D r ≠ p := fun e => hp' (e ▸ k1)
            rw [if_pos k1, if_pos ⟨by simp at k1 ⊢; tauto, k2⟩, List.map_singleton, hl _ k2]
          · rw [if_neg k1, if_neg fun k2 => k1 (by simp at k2 ⊢; tauto)]
            rfl
      have e3 : (track up b nm (u ++ p :: t)).map (Mark.map g) = track up b nm (u ++ q :: t) := by
        rw [List.mem_append, not_or] at hp'
        have i1 := e1 u hp'.1
        have i2 := e1 t hp'.2
        have i3 := e1 u.reverse (mt List.mem_reverse.1 hp'.1)
        have i4 := e1 t.reverse (mt List.mem_reverse.1 hp'.2)
        unfold track
        cases b
        · simp only [Bool.false_eq_true, if_false, List.reverse_append,
            List.reverse_cons, List.map_append, i3, i4, List.map_singleton, map_pieceMark, hgp]
        · simp only [if_true, List.map_append, List.map_cons, i1, i2, map_pieceMark, hgp]
      rw [e2, e3]
      exact Leads.refl _ _
    · rcases mark_cases hz with ⟨k, hk, rfl | rfl⟩ | rfl
      · exact congrArg Mark.over (if_neg fun e : k = nm p => h.notMem p (e ▸ hk))
      · exact congrArg Mark.under (if_neg fun e : k = nm p => h.notMem p (e ▸ hk))
      · rfl

/-- Marks that are added next to the marks of `D` are added to the marks next to the places. -/
theorem bindMarks_weave_add {I J : Port → List Mark} {w : List Mark} {φ : Mark → List Mark}
    (hI : ∀ q, ∀ z ∈ I q, (φ z).length ≤ 1) (hJ : ∀ ε, J (Sum.inr ε) = [])
    (hw : ∀ z : Mark, z = Mark.wen ∨ z.chord = some κ → ∀ i, J (Sum.inl (z, i)) = [])
    (hD : ∀ z ∈ D.marks, z ≠ Mark.wen → z.chord ≠ some κ →
      φ z = (J (Sum.inl (z, false))).reverse ++ [z] ++ J (Sum.inl (z, true))) :
    (weave κ I w D).bindMarks φ = weave κ (fun q => J q ++ (I q).flatMap φ) (w.flatMap φ) D := by
  unfold weave
  rw [bindMarks_dress _ fun ε => hI _]
  refine dress_congr _ (fun z hz => ?_) fun ε => by simp [hJ]
  rw [List.flatMap_append, List.flatMap_append, reverse_flatMap_of_length_le (hI _)]
  unfold core
  split_ifs with hzw hzκ
  · simp [hw z (Or.inl hzw)]
  · simp [hw z (Or.inr hzκ)]
  · rw [List.flatMap_singleton, hD z hz hzw hzκ]
    simp

/-- The values of `WFoamB.SKTG.triangleMap`. -/
theorem triangleMap_apply (up o : Bool) {a c x : ℕ} (hac : a ≠ c) (hax : a ≠ x) (hcx : c ≠ x) :
    triangleMap up o a c x (pieceMark o x) = legMark up c ∧
    triangleMap up o a c x (pieceMark (!o) x) = legMark up a ∧
    triangleMap up o a c x (legMark up c) = pieceMark o x ∧
    triangleMap up o a c x (legMark up a) = pieceMark (!o) x ∧
    triangleMap up o a c x (pieceMark up c) = pieceMark up a ∧
    triangleMap up o a c x (pieceMark up a) = pieceMark up c ∧
    ∀ z : Mark, z.chord ≠ some a → z.chord ≠ some c → z.chord ≠ some x →
      triangleMap up o a c x z = z := by
  have hxx : pieceMark (!o) x ≠ pieceMark o x := by
    cases o
    exacts [over_ne _ _, (over_ne _ _).symm]
  have k1 := fun o => pieceMark_ne_legMark_of_ne (up := up) (o := o) hax.symm
  have k2 := fun o => pieceMark_ne_legMark_of_ne (up := up) (o := o) hcx.symm
  have k3 := fun i j => legMark_ne_pieceMark up i j
  have k4 : legMark up a ≠ legMark up c := mt legMark_inj.1 hac
  have k5 : pieceMark up a ≠ pieceMark up c := mt pieceMark_inj.1 hac
  unfold triangleMap swapFun
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun z h1 h2 h3 => ?_⟩
  · simp [(k1 o).2.1, (k2 o).2.1, (k2 _).1.symm, k4.symm]
  · simp [(k1 (!o)).2.1, (k2 (!o)).2.1, (k2 _).1, hxx]
  · simp only [Function.comp_apply, if_neg (k3 _ _), if_neg (k2 o).1.symm, if_true]
    rw [if_neg hxx.symm, if_neg (k1 o).1]
  · simp [k3, (k1 _).1.symm, k4]
  · simp [(k1 _).2.1.symm, k5.symm, (k3 _ _).symm]
  · simp [(k2 _).2.1.symm, (k3 _ _).symm]
  · have e : ∀ {y : Mark} {i}, y.chord = some i → z.chord ≠ some i → z ≠ y := fun hy hz e =>
      hz (e ▸ hy)
    simp [e (chord_pieceMark up a) h1, e (chord_pieceMark up c) h2, e (chord_legMark up a) h1,
      e (chord_legMark up c) h2, e (chord_pieceMark o x) h3, e (chord_pieceMark (!o) x) h3]

/-- **The piece is moved across a crossing.** -/
theorem leads_lay_crossing (h : IsNaming s up b nm D) {x : ℕ} (hxκ : x ≠ κ) {o i j : Bool}
    (hx : pieceMark o x ∈ D.marks) (hy : pieceMark (!o) x ∈ D.marks)
    (hp : p = Sum.inl (pieceMark o x, i)) (hj : j = ((i == s x) == o)) (hW : (u ++ p :: t).Nodup)
    (h₀ : across D p ∉ u ++ p :: t)
    (h₁ : across D (Sum.inl (pieceMark (!o) x, j)) ∉ u ++ p :: t)
    (h₂ : across D (Sum.inl (pieceMark o x, !i)) ∉ u ++ p :: t)
    (h₃ : across D (Sum.inl (pieceMark (!o) x, !j)) ∉ u ++ p :: t) :
    Leads s (lay κ up b nm (u ++ p :: t) D) (lay κ up b nm (u ++
      across D (Sum.inl (pieceMark (!o) x, j)) :: across D (Sum.inl (pieceMark o x, !i)) ::
        across D (Sum.inl (pieceMark (!o) x, !j)) :: t) D) := by
  have hO := h.toIsOpen
  have hxn : x ∈ names D := mem_names hx (chord_pieceMark o x)
  have hxq : ∀ q, x ≠ nm q := fun q e => h.notMem q (e ▸ hxn)
  have hXY : pieceMark (!o) x ≠ pieceMark o x := by
    cases o
    exacts [over_ne _ _, (over_ne _ _).symm]
  have hκ : ∀ o, (pieceMark o x).chord ≠ some κ := fun o e =>
    hxκ (Option.some.inj ((chord_pieceMark _ _).symm.trans e))
  have hcore : ∀ o w, core κ w (pieceMark o x) = [pieceMark o x] := fun o w =>
    core_of_ne (by cases o <;> exact nofun) (hκ o)
  have hpl : ∀ i, IsPlace D (Sum.inl (pieceMark o x, i)) ∧
      IsPlace D (Sum.inl (pieceMark (!o) x, i)) := fun i =>
    ⟨isPlace_iff.2 (Or.inr ⟨_, hx, i, rfl⟩), isPlace_iff.2 (Or.inr ⟨_, hy, i, rfl⟩)⟩
  have hlv : ∀ {r}, IsPlace D r → s (nm (across D r)) = (((!leaves D r) == up) == b) := fun hr => by
    rw [h.sign, hO.leaves_across hr]
  have s₁ := hlv (hpl j).2
  have s₂ := hlv (hpl (!i)).1
  have s₃ := hlv (hpl (!j)).2
  have sp := h.sign p
  rw [hp] at sp
  simp only [leaves] at s₁ s₂ s₃ sp
  set q₁ := across D (Sum.inl (pieceMark (!o) x, j)) with hq₁
  set q₂ := across D (Sum.inl (pieceMark o x, !i)) with hq₂
  set q₃ := across D (Sum.inl (pieceMark (!o) x, !j)) with hq₃
  have n12 : q₁ ≠ q₂ := fun e => hXY (Prod.mk.inj (Sum.inl.inj (hO.across_injective e))).1
  have n23 : q₂ ≠ q₃ := fun e => hXY (Prod.mk.inj (Sum.inl.inj (hO.across_injective e))).1.symm
  have n13 : q₁ ≠ q₃ := fun e => by
    have := (Prod.mk.inj (Sum.inl.inj (hO.across_injective e))).2
    cases j <;> simp at this
  refine (leads_lay_rename h hW h₀ h₂ (by rw [s₂, hp, sp, Bool.not_not])).trans ?_
  have hp' : p ∉ u ∧ p ∉ t := by
    have := List.nodup_append.1 hW
    simp only [List.nodup_cons, List.mem_cons] at this
    exact ⟨fun hu => this.2.2 _ hu _ (Or.inl rfl) rfl, this.2.1.1⟩
  simp only [List.mem_append, List.mem_cons, not_or] at h₀ h₁ h₂ h₃
  set I₀ : Port → List Mark := fun r => if r = p then [legMark up (nm q₂)] else
    near up nm (u ++ t) D r with hI₀
  set J : Port → List Mark := fun r => if r = Sum.inl (pieceMark (!o) x, j) then
    [legMark up (nm q₃), legMark up (nm q₁)] else [] with hJ
  have hIm : ∀ r, ∀ z ∈ I₀ r, ∃ q ∈ u ++ q₂ :: t, z = legMark up (nm q) := by
    intro r z hz
    simp only [hI₀] at hz
    split_ifs at hz with k1
    · exact ⟨q₂, by simp, List.mem_singleton.1 hz⟩
    · obtain ⟨q, hq, rfl⟩ := mem_near hz
      exact ⟨q, by simp at hq ⊢; tauto, rfl⟩
  have hnew : ∀ q, q ∉ u ++ q₂ :: t → nm q ∉ names (weave κ I₀ (track up b nm (u ++ q₂ :: t)) D) :=
    fun q hq => h.notMem_names hIm (fun x => mem_track) hq
  have key := leads_addPair (s := s) (d := weave κ I₀ (track up b nm (u ++ q₂ :: t)) D) (q := x)
    (z := nm q₂) (a := nm q₃) (b := nm q₁) (o := o) (o' := !up) (i := i)
      (up := !up) (j := j) (k := !b)
    (hxq q₂) ?_ (hnew _ (by simp [h₃, n23.symm])) (hnew _ (by simp [h₁, n12]))
    (fun e => n13 (h.injective e).symm) hj ?_ ?_ ?_
  · have hup : ∀ k, pieceMark (!up) k = legMark up k ∧
        pieceMark (!!up) k = pieceMark up k := fun k => by
      cases up <;> exact ⟨rfl, rfl⟩
    have φY : pairMark (pieceMark (!o) x) (pieceMark (!!up) (nm q₂)) j (!b) (!up) (nm q₃) (nm q₁)
        (pieceMark (!o) x) = beside j (pieceMark (!o) x) (legMark up (nm q₃))
          (legMark up (nm q₁)) := by
      rw [← (hup _).1, ← (hup _).1]
      exact if_pos rfl
    have φc : pairMark (pieceMark (!o) x) (pieceMark (!!up) (nm q₂)) j (!b) (!up) (nm q₃) (nm q₁)
        (pieceMark up (nm q₂)) = beside (!b) (pieceMark up (nm q₂)) (pieceMark up (nm q₃))
          (pieceMark up (nm q₁)) := by
      rw [← (hup _).2, ← (hup _).2, ← (hup _).2]
      exact (if_neg fun e => hxq q₂ (pieceMark_eq_iff.1 e).2.symm).trans
        (if_pos rfl)
    have φz : ∀ z : Mark, z ≠ pieceMark (!o) x → z ≠ pieceMark up (nm q₂) →
        pairMark (pieceMark (!o) x) (pieceMark (!!up) (nm q₂)) j (!b) (!up)
          (nm q₃) (nm q₁) z = [z] :=
      fun z h1 h2 => (if_neg h1).trans (if_neg (by rwa [(hup _).2]))
    have hlY : ∀ q, legMark up (nm q) ≠ pieceMark (!o) x ∧ pieceMark up (nm q) ≠ pieceMark (!o) x :=
      fun q => ⟨(pieceMark_ne_legMark_of_ne (hxq q)).1.symm,
        (pieceMark_ne_legMark_of_ne (hxq q)).2.1.symm⟩
    rw [bindMarks_weave_add (J := J) (fun r z hz => ?_) (fun ε => if_neg Sum.inr_ne_inl)
      (fun z hz i => if_neg fun e => ?_) fun z hz hzw _ => ?_] at key
    · generalize pairMark (pieceMark (!o) x) (pieceMark (!!up) (nm q₂)) j (!b) (!up)
        (nm q₃) (nm q₁) = φ at *
      have e1 : (fun r => J r ++ (I₀ r).flatMap φ) = fun r => J r ++ I₀ r := by
        funext r
        rw [List.flatMap_congr (g := fun z => [z]) fun z hz => ?_, List.flatMap_singleton']
        obtain ⟨q, -, rfl⟩ := hIm r z hz
        exact φz _ (hlY q).1 (legMark_ne_pieceMark _ _ _)
      have e2 : (track up b nm (u ++ q₂ :: t)).flatMap φ =
          track up b nm (u ++ q₁ :: q₃ :: q₂ :: t) := by
        have k : ∀ L : List Port, q₂ ∉ L → (L.map fun r => pieceMark up (nm r)).flatMap φ =
            L.map fun r => pieceMark up (nm r) := fun L hL => by
          rw [List.flatMap_map, List.map_eq_flatMap]
          exact List.flatMap_congr fun r hr => φz _ (hlY r).2 fun e =>
            hL (h.injective (pieceMark_inj.1 e) ▸ hr)
        have i1 := k u h₂.1
        have i2 := k t h₂.2.2
        have i3 := k u.reverse (mt List.mem_reverse.1 h₂.1)
        have i4 := k t.reverse (mt List.mem_reverse.1 h₂.2.2)
        unfold track
        cases b
        · simp [List.flatMap_append, i3, i4, φc, beside, -List.map_reverse]
        · simp [List.flatMap_append, i1, i2, φc, beside]
      rw [e1, e2] at key
      refine key.trans ?_
      have hN : ∀ r, r = Sum.inl (pieceMark (!o) x, j) ∨ r = Sum.inl (pieceMark o x, !i) ∨
          r = Sum.inl (pieceMark (!o) x, !j) ∨ r = p → near up nm (u ++ t) D r = [] := by
        intro r hr
        refine if_neg fun hm => ?_
        rcases hr with rfl | rfl | rfl | rfl
        exacts [(List.mem_append.1 hm).elim h₁.1 h₁.2.2, (List.mem_append.1 hm).elim h₂.1 h₂.2.2,
          (List.mem_append.1 hm).elim h₃.1 h₃.2.2, (List.mem_append.1 hm).elim h₀.1 h₀.2.2]
      have hW' : ∀ r, near up nm (u ++ q₁ :: q₂ :: q₃ :: t) D r =
          if r = Sum.inl (pieceMark (!o) x, j) then [legMark up (nm q₁)]
          else if r = Sum.inl (pieceMark o x, !i) then [legMark up (nm q₂)]
          else if r = Sum.inl (pieceMark (!o) x, !j) then [legMark up (nm q₃)]
          else near up nm (u ++ t) D r := by
        intro r
        have i1 : across D r = q₁ ↔ r = Sum.inl (pieceMark (!o) x, j) := hO.across_injective.eq_iff
        have i2 : across D r = q₂ ↔ r = Sum.inl (pieceMark o x, !i) := hO.across_injective.eq_iff
        have i3 : across D r = q₃ ↔ r = Sum.inl (pieceMark (!o) x, !j) := hO.across_injective.eq_iff
        by_cases k1 : r = Sum.inl (pieceMark (!o) x, j)
        · rw [if_pos k1, near, i1.2 k1, if_pos (by simp)]
        by_cases k2 : r = Sum.inl (pieceMark o x, !i)
        · rw [if_neg k1, if_pos k2, near, i2.2 k2, if_pos (by simp)]
        by_cases k3 : r = Sum.inl (pieceMark (!o) x, !j)
        · rw [if_neg k1, if_neg k2, if_pos k3, near, i3.2 k3, if_pos (by simp)]
        rw [if_neg k1, if_neg k2, if_neg k3]
        simp only [near, List.mem_append, List.mem_cons, i1, i2, i3, k1, k2, k3, false_or]
      have hac : nm q₃ ≠ nm q₂ := fun e => n23 (h.injective e).symm
      have htri := leads_triangle (s := s) (up := up) (o := o) (i := i) (j := j)
        (k := b) (a := nm q₃)
        (c := nm q₂) (x := x) (d := weave κ (fun r => J r ++ I₀ r) (track up b nm
          (u ++ q₁ :: q₃ :: q₂ :: t)) D) hac (hxq _).symm (hxq _).symm ?_ ?_ ?_ ?_ ?_
      · refine Eq.mp (congrArg _ ?_) htri
        obtain ⟨tX, tY, tc, ta, tpc, tpa, tz⟩ :=
          triangleMap_apply up o hac (hxq q₃).symm (hxq q₂).symm
        generalize triangleMap up o (nm q₃) (nm q₂) x = τ at *
        have hut : ∀ q ∈ u ++ t, nm q ≠ nm q₃ ∧ nm q ≠ nm q₂ ∧ nm q ≠ x := fun q hq =>
          ⟨fun e => (List.mem_append.1 (h.injective e ▸ hq)).elim h₃.1 h₃.2.2,
            fun e => (List.mem_append.1 (h.injective e ▸ hq)).elim h₂.1 h₂.2.2, (hxq q).symm⟩
        have hNτ : ∀ r, (near up nm (u ++ t) D r).map τ = near up nm (u ++ t) D r := fun r => by
          refine (List.map_congr_left fun z hz => ?_).trans (List.map_id _)
          obtain ⟨q, hq, rfl⟩ := mem_near hz
          obtain ⟨k1, k2, k3⟩ := hut q hq
          exact tz _ (by simpa [chord_legMark] using k1) (by simpa [chord_legMark] using k2)
            (by simpa [chord_legMark] using k3)
        unfold lay weave
        rw [mapMarks_dress]
        refine dress_congr _ (fun z hz => ?_) fun ε => ?_
        · have kJ : ∀ y, y ≠ pieceMark (!o) x → ∀ k, J (Sum.inl (y, k)) = [] := fun y hy k =>
            if_neg fun e => hy (Prod.mk.inj (Sum.inl.inj e)).1
          have kI : ∀ y k, (y, k) ≠ (pieceMark o x, i) →
              I₀ (Sum.inl (y, k)) = near up nm (u ++ t) D (Sum.inl (y, k)) := fun y k hy =>
            if_neg fun e => hy (Sum.inl.inj (e.trans hp))
          by_cases hzX : z = pieceMark o x
          · subst hzX
            have i1 : I₀ (Sum.inl (pieceMark o x, i)) = [legMark up (nm q₂)] := if_pos hp.symm
            have i2 : I₀ (Sum.inl (pieceMark o x, !i)) = [] :=
              (kI _ _ (by cases i <;> simp)).trans (hN _ (Or.inr (Or.inl rfl)))
            have hX : ∀ k k', (Sum.inl (pieceMark o x, k) : Port) ≠
                Sum.inl (pieceMark (!o) x, k') :=
              fun k k' e => hXY (Prod.mk.inj (Sum.inl.inj e)).1.symm
            have i3 := hW' (Sum.inl (pieceMark o x, i))
            have i4 := hW' (Sum.inl (pieceMark o x, !i))
            rw [if_neg (hX _ _), if_neg (by cases i <;> simp), if_neg (hX _ _),
              hN _ (Or.inr (Or.inr (Or.inr hp.symm)))] at i3
            rw [if_neg (hX _ _), if_pos rfl] at i4
            cases i <;> simp only [Bool.not_true, Bool.not_false] at i1 i2 i3 i4 <;>
              simp [i1, i2, i3, i4, kJ _ hXY.symm, hcore, tX, tc]
          by_cases hzY : z = pieceMark (!o) x
          · subst hzY
            have i1 : J (Sum.inl (pieceMark (!o) x, j)) =
                [legMark up (nm q₃), legMark up (nm q₁)] :=
              if_pos rfl
            have i2 : J (Sum.inl (pieceMark (!o) x, !j)) = [] :=
              if_neg (by cases j <;> simp)
            have i3 : ∀ k, I₀ (Sum.inl (pieceMark (!o) x, k)) = [] := fun k => by
              rw [kI _ _ fun e => hXY (Prod.mk.inj e).1]
              refine hN _ ?_
              by_cases hk : k = j
              · exact Or.inl (by rw [hk])
              · exact Or.inr (Or.inr (Or.inl (by rw [Bool.eq_not.2 hk])))
            have i4 := hW' (Sum.inl (pieceMark (!o) x, j))
            have i5 := hW' (Sum.inl (pieceMark (!o) x, !j))
            rw [if_pos rfl] at i4
            rw [if_neg (by cases j <;> simp), if_neg fun e => hXY (Prod.mk.inj (Sum.inl.inj e)).1,
              if_pos rfl] at i5
            have t₁ : τ (legMark up (nm q₁)) = legMark up (nm q₁) :=
              tz _ (by simpa [chord_legMark, h.injective.eq_iff] using n13)
                (by simpa [chord_legMark, h.injective.eq_iff] using n12)
                (by simpa [chord_legMark] using (hxq q₁).symm)
            cases j <;> simp only [Bool.not_true, Bool.not_false] at i1 i2 i4 i5 <;>
              simp [i1, i2, i3, i4, i5, hcore, tY, ta, t₁]
          have i1 : ∀ k, near up nm (u ++ q₁ :: q₂ :: q₃ :: t) D (Sum.inl (z, k)) =
              near up nm (u ++ t) D (Sum.inl (z, k)) := fun k => by
            rw [hW', if_neg fun e => hzY (Prod.mk.inj (Sum.inl.inj e)).1,
              if_neg fun e => hzX (Prod.mk.inj (Sum.inl.inj e)).1,
              if_neg fun e => hzY (Prod.mk.inj (Sum.inl.inj e)).1]
          simp only [kJ z hzY, kI z _ fun e => hzX (Prod.mk.inj e).1, List.nil_append, i1,
            List.map_append, List.map_reverse, hNτ]
          congr 2
          unfold core
          split_ifs with hzw hzκ
          · have k : ∀ L : List Port, (∀ q ∈ L, nm q ≠ nm q₃ ∧ nm q ≠ nm q₂ ∧ nm q ≠ x) →
                (L.map fun r => pieceMark up (nm r)).map τ = L.map fun r => pieceMark up (nm r) :=
              fun L hL => by
                rw [List.map_map]
                refine List.map_congr_left fun q hq => ?_
                obtain ⟨k1, k2, k3⟩ := hL q hq
                exact tz _ (by simpa [chord_pieceMark] using k1)
                  (by simpa [chord_pieceMark] using k2)
                  (by simpa [chord_pieceMark] using k3)
            have j1 := k u fun q hq => hut q (List.mem_append_left _ hq)
            have j2 := k t fun q hq => hut q (List.mem_append_right _ hq)
            have j3 := k u.reverse fun q hq =>
              hut q (List.mem_append_left _ (List.mem_reverse.1 hq))
            have j4 := k t.reverse fun q hq =>
              hut q (List.mem_append_right _ (List.mem_reverse.1 hq))
            have j5 := k [q₁] fun q hq => by
              rw [List.mem_singleton.1 hq]
              exact ⟨fun e => n13 (h.injective e), fun e => n12 (h.injective e), (hxq q₁).symm⟩
            have j6 : τ (pieceMark up (nm q₁)) = pieceMark up (nm q₁) := by simpa using j5
            unfold track
            cases b
            · simp only [Bool.false_eq_true, if_false, List.reverse_append, List.reverse_cons,
                List.append_assoc, List.map_append, List.map_cons, List.map_nil,
                  j3, j4, j6, tpa, tpc]
            · simp only [if_true, List.map_append, List.map_cons, j1, j2, j6, tpa, tpc]
          · rfl
          · have k1 : ∀ q, z.chord ≠ some (nm q) := fun q e =>
              h.notMem q (mem_names hz e)
            have k2 : z.chord ≠ some x := fun e => by
              rcases z with (k | k) | ⟨⟩ <;> cases e <;> cases o
              exacts [hzY rfl, hzX rfl, hzX rfl, hzY rfl]
            rw [List.map_singleton, tz z (k1 _) (k1 _) k2]
        · have k : ∀ y : Mark × Bool, (Sum.inr ε : Port) ≠ Sum.inl y := fun y => Sum.inr_ne_inl
          rw [hW', if_neg (k _), if_neg (k _), if_neg (k _), ← hNτ]
          simp only [hJ, hI₀]
          rw [if_neg (k _), if_neg (hp ▸ k _)]
          rfl
      · refine joins_weave_mark (t := []) hx (by cases o <;> exact nofun) (hκ _) ?_
        simp only [hJ, hI₀]
        rw [if_neg fun e => hXY (Prod.mk.inj (Sum.inl.inj e)).1.symm, if_pos hp.symm]
        rfl
      · exact joins_weave_mark hy (by cases o <;> exact nofun) (hκ _)
          (congrArg (· ++ I₀ (Sum.inl (pieceMark (!o) x, j))) (if_pos rfl))
      · have := h.joins_track (κ := κ) (I := fun r => J r ++ I₀ r) q₃ q₂
          (u ++ [q₁]) t
        rwa [List.append_assoc, List.singleton_append] at this
      · rw [s₂, s₃]
        cases i <;> cases j <;> cases up <;> cases b <;> rfl
      · rw [s₂, hj]
        cases i <;> cases s x <;> cases o <;> cases up <;> cases b <;> rfl
    · obtain ⟨q, -, rfl⟩ := hIm r z hz
      rw [φz _ (hlY q).1 (legMark_ne_pieceMark _ _ _)]
      rfl
    · obtain rfl := (Prod.mk.inj (Sum.inl.inj e)).1
      rcases hz with hz | hz
      · cases o <;> cases hz
      · exact hxκ (Option.some.inj ((chord_pieceMark _ _).symm.trans hz))
    · by_cases hzY : z = pieceMark (!o) x
      · subst hzY
        rw [φY]
        cases j <;> simp [hJ, beside]
      · have e1 : ∀ i, J (Sum.inl (z, i)) = [] := fun i => if_neg fun e =>
          hzY (Prod.mk.inj (Sum.inl.inj e)).1
        rw [φz z hzY fun e => h.notMem q₂ (mem_names hz (e ▸ chord_pieceMark _ _)), e1,
          e1]
        rfl
  · have h1 := joins_weave_mark (I := I₀) (w := track up b nm (u ++ q₂ :: t)) hx
      (by cases o <;> exact nofun) (hκ _) (i := i) (t := []) (by rw [hI₀, hp]; exact if_pos rfl)
    cases up <;> exact h1
  · rw [s₂]
    cases i <;> cases up <;> cases b <;> rfl
  · rw [s₃]
    cases j <;> cases up <;> cases b <;> rfl
  · rw [s₁, s₃]
    cases j <;> cases up <;> cases b <;> rfl

end WFoamB.SKTG
