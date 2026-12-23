/-
A shortest walk along a sheet back to a patch beside it.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.Returning

/-!
# The shortest return is one patch

Walk along a sheet between inside traces, from one end of an inside patch to the other.  In a
shortest walk the patches are distinct, so with the inside patch they are even round every curve
and have a colour.  On the side away from `h` this colour is one along the sheet.  So an inside
patch at an inner trace of the walk returns to an inner trace, and the walk between is shorter.

## Main results

* `LowDimensionalTopology.Tower.Carried.exists_return`: **a return with one patch beside it**.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.Carried

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}
  {col : Quotient (N.lift hκ).cellSetoid → ZMod 2} {h : ZMod 2} {a b z p q r u v : Site G x}

variable (N hκ) in
/-- Two inside traces beside one odd patch. -/
def IsStep (col : Quotient (N.lift hκ).cellSetoid → ZMod 2) (h : ZMod 2) (u v : Site G x) : Prop :=
  IsInside N hκ col h u ∧ IsInside N hκ col h v ∧
    ∃ r, Touches N hκ u r ∧ Touches N hκ v r

variable (N hκ) in
/-- The two ends of an inside patch. -/
def IsPaired (col : Quotient (N.lift hκ).cellSetoid → ZMod 2) (h : ZMod 2) (u v : Site G x) :
    Prop :=
  IsInside N hκ col h u ∧ IsInside N hκ col h v ∧ ¬ (N.lift hκ).traceSetoid u v ∧
    (N.lift hκ).patchSetoid (traceSide u false) (traceSide v false)

/-- A patch touched stays touched along the curve. -/
theorem Touches.congr (huv : (N.lift hκ).traceSetoid u v) (hu : Touches N hκ u r) :
    Touches N hκ v r :=
  hu.imp (fun h' => Setoid.trans' _ h' ((N.lift hκ).patchSetoid_traceSide huv true))
    fun h' => Setoid.trans' _ h'
      ((N.lift hκ).patchSetoid_traceSide ((N.lift hκ).twin_traceSetoid huv) true)

namespace IsReturning

variable (hR : IsReturning N hκ z col h) (hz : Odd z.2)
include hR hz

/-- At a trace on the sheet an inside trace touches its odd sides. -/
theorem exists_inside (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hS : sheetSetoid N hκ z (traceSide p true)) :
    ∃ e, IsInside N hκ col h e ∧ (e = p ∨ e = (N.lift hκ).twin p) ∧
      Touches N hκ e (traceSide p true) := by
  by_cases hin : IsInside N hκ col h p
  · exact ⟨p, hin, Or.inl rfl, Or.inl (Setoid.refl' _ _)⟩
  · refine ⟨_, (hR.isInside_twin_iff hz hp hS).2 hin, Or.inr rfl, Or.inr ?_⟩
    rw [(N.lift hκ).twin_twin hp]

/-- A patch touched by an inside trace is in the sheet. -/
theorem sheet_of_touches (hu : IsInside N hκ col h u) (t : Touches N hκ u r) :
    sheetSetoid N hκ z r := by
  have h1 := hR.mem_sheet_of_isInside hu hz
  rcases t with t | t
  · exact Setoid.trans' _ h1 (Setoid.symm' _ (sheet_of_patch t))
  · exact Setoid.trans' _ h1 (Setoid.trans' _ (sheet_twin hu.1) (Setoid.symm' _ (sheet_of_patch t)))

/-- Steps go along curves. -/
theorem isStep_congr {u' v' : Site G x} (hu : (N.lift hκ).traceSetoid u u')
    (hv : (N.lift hκ).traceSetoid v v') (hs : IsStep N hκ col h u v) :
    IsStep N hκ col h u' v' := by
  obtain ⟨h₁, h₂, r, t₁, t₂⟩ := hs
  exact ⟨hR.isInside_congr hz hu h₁, hR.isInside_congr hz hv h₂, r, t₁.congr hu, t₂.congr hv⟩

/-- Pairs go along curves. -/
theorem isPaired_congr {v' : Site G x} (hv : (N.lift hκ).traceSetoid v v')
    (hp : IsPaired N hκ col h u v) : IsPaired N hκ col h u v' :=
  ⟨hp.1, hR.isInside_congr hz hv hp.2.1,
    fun e => hp.2.2.1 (Setoid.trans' _ e (Setoid.symm' _ hv)),
    Setoid.trans' _ hp.2.2.2 ((N.lift hκ).patchSetoid_traceSide hv false)⟩

omit hR hz in
/-- The colour away from `h` of a second colour is one along straight ahead. -/
theorem sideValue_twin {c : Quotient (N.lift hκ).cellSetoid → ZMod 2} {U : Site G x → ZMod 2}
    (hU : ∀ a : Site G x, (N.lift hκ).IsRegion a.1 a.2 →
      sideValue N hκ c a true + sideValue N hκ c a false = U a)
    (hout : ∀ q : Site G x, IsInside N hκ col h q → U (traceSide ((N.lift hκ).twin q) false) = 0)
    (hp : IsInside N hκ col h p) :
    sideValue N hκ c (traceSide p true) (decide (p.2 % 2 = 0)) =
      sideValue N hκ c (traceSide ((N.lift hκ).twin p) true)
        (!decide (((N.lift hκ).twin p).2 % 2 = 0)) := by
  have hq := (N.lift hκ).isTrace_twin hp.1
  rw [sideValue_middle hp.1, Bool.not_true, ← sideValue_outer false,
    sideValue_not hU ((N.lift hκ).isRegion_traceSide hq false), hout p hp, add_zero]

/-- At an inside trace the side away from `h` is the middle one, and the outer one at its twin. -/
theorem decide_ne_of_isInside (hp : IsInside N hκ col h p) :
    (!decide (sideValue N hκ col (traceSide p true) true = h)) = decide (p.2 % 2 = 0) ∧
      (!decide (sideValue N hκ col (traceSide ((N.lift hκ).twin p) true) true = h)) =
        !decide (((N.lift hκ).twin p).2 % 2 = 0) := by
  classical
  have hq := (N.lift hκ).isTrace_twin hp.1
  have hS := hR.mem_sheet_of_isInside hp hz
  have hodd : ∀ r : Site G x, ¬ Odd (traceSide r false).2 := fun r h' =>
    Bool.false_ne_true ((odd_traceSide r false).1 h')
  have key : ∀ {a : Site G x} {up : Bool}, (N.lift hκ).IsRegion a.1 a.2 → sheetSetoid N hκ z a →
      sideValue N hκ col a up = h → (!decide (sideValue N hκ col a true = h)) = !up := by
    intro a up ha hSa e
    cases up
    · have := sideValue_not hR.change ha false
      rw [Bool.not_false, e, if_pos hSa] at this
      rw [this]
      exact (by decide : ∀ h : ZMod 2, (!decide (h + 1 = h)) = !false) h
    · simp [e]
  refine ⟨?_, ?_⟩
  · refine (key ((N.lift hκ).isRegion_traceSide hp.1 true) hS
      (up := !decide (p.2 % 2 = 0)) ?_).trans (Bool.not_not _)
    rw [← sideValue_outer false, hR.sideValue_even hz ((N.lift hκ).isRegion_traceSide hp.1 false)
      (hodd p)]
    exact hp.2
  · refine key ((N.lift hκ).isRegion_traceSide hq true) (Setoid.trans' _ hS (sheet_twin hp.1)) ?_
    have e := sideValue_middle (col := col) hp.1 false
    rw [Bool.not_false] at e
    rw [← e, hR.sideValue_even hz ((N.lift hκ).isRegion_traceSide hp.1 false) (hodd p)]
    exact hp.2

omit hz in
/-- **A colour away from `h` is one along the sheet.** -/
theorem sideValue_sheet {c : Quotient (N.lift hκ).cellSetoid → ZMod 2} {U : Site G x → ZMod 2}
    (hz : Odd z.2) (hU : ∀ a : Site G x, (N.lift hκ).IsRegion a.1 a.2 →
      sideValue N hκ c a true + sideValue N hκ c a false = U a)
    (hout : ∀ q : Site G x, IsInside N hκ col h q → U (traceSide ((N.lift hκ).twin q) false) = 0)
    (hab : sheetSetoid N hκ a b) (ha : sheetSetoid N hκ z a)
    (har : (N.lift hκ).IsRegion a.1 a.2) :
    sideValue N hκ c a (!decide (sideValue N hκ col a true = h)) =
        sideValue N hκ c b (!decide (sideValue N hκ col b true = h)) ∧
      (N.lift hκ).IsRegion b.1 b.2 := by
  classical
  suffices H : ((N.lift hκ).IsRegion a.1 a.2 ↔ (N.lift hκ).IsRegion b.1 b.2) ∧
      ((N.lift hκ).IsRegion a.1 a.2 → sheetSetoid N hκ z a →
        sideValue N hκ c a (!decide (sideValue N hκ col a true = h)) =
          sideValue N hκ c b (!decide (sideValue N hκ col b true = h))) from
    ⟨H.2 har ha, H.1.1 har⟩
  clear har ha
  induction hab with
  | rel a b hab =>
    rcases hab with hab | ⟨p, hp, rfl, rfl⟩
    · refine ⟨(N.lift hκ).isRegion_iff_of_patch hab, fun har ha => ?_⟩
      obtain ⟨σ, hσ⟩ := exists_sideValue_patch hab
      have hb := ((N.lift hκ).isRegion_iff_of_patch hab).1 har
      have hbS : sheetSetoid N hκ z b := Setoid.trans' _ ha (sheet_of_patch hab)
      rw [hσ c]
      congr 1
      rw [hσ col true]
      cases σ
      · simp
      · have e := sideValue_not hR.change hb true
        rw [Bool.not_true, if_pos hbS] at e
        simp only [Bool.xor_true, Bool.not_true, Bool.not_not, e]
        exact (by decide : ∀ w h : ZMod 2, decide (w + 1 = h) = !decide (w = h)) _ _
    · refine ⟨iff_of_true ((N.lift hκ).isRegion_traceSide hp true)
        ((N.lift hκ).isRegion_traceSide ((N.lift hκ).isTrace_twin hp) true), fun _ ha => ?_⟩
      by_cases hin : IsInside N hκ col h p
      · obtain ⟨e₁, e₂⟩ := hR.decide_ne_of_isInside hz hin
        rw [e₁, e₂]
        exact sideValue_twin hU hout hin
      · have hin' := (hR.isInside_twin_iff hz hp ha).2 hin
        obtain ⟨e₁, e₂⟩ := hR.decide_ne_of_isInside hz hin'
        have e := sideValue_twin hU hout hin'
        rw [← e₁, ← e₂, (N.lift hκ).twin_twin hp] at e
        exact e.symm
  | refl a => exact ⟨Iff.rfl, fun _ _ => rfl⟩
  | symm a b hab ih =>
    exact ⟨ih.1.symm, fun hb hbS =>
      (ih.2 (ih.1.2 hb) (Setoid.trans' _ hbS (Setoid.symm' _ hab))).symm⟩
  | trans a b d hab _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun ha haS =>
      (ih.2 ha haS).trans (ih'.2 (ih.1.1 ha) (Setoid.trans' _ haS hab))⟩

end IsReturning

/-- A walk from steps. -/
theorem exists_walk (hw : Relation.ReflTransGen (IsStep N hκ col h) u v) :
    ∃ (m : ℕ) (f : ℕ → Site G x), f 0 = u ∧ f m = v ∧
      ∀ k < m, IsStep N hκ col h (f k) (f (k + 1)) := by
  induction hw with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, f, h0, hm, hf⟩ := ih
    refine ⟨m + 1, fun k => if k ≤ m then f k else c, by simp [h0], by simp, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · simpa [hk'.le, Nat.succ_le_of_lt hk'] using hf k hk'
    · simpa [hm] using hbc

variable [Finite τ]

open scoped Classical in
/-- The patches of a walk with the patch between its ends. -/
noncomputable def walkParity (N : Naming g hx) (hκ : ∀ f, κ f * κ (g.partner f) = 1) (m : ℕ)
    (f r : ℕ → Site G x) (a : Site G x) : ZMod 2 :=
  if (N.lift hκ).patchSetoid (traceSide (f 0) false) a ∨
    ∃ k < m, (N.lift hκ).patchSetoid (r k) a then 1 else 0

omit [Finite τ] in
/-- A parity even at every pair of twins, side by side, is even. -/
theorem isEvenParity_of_sides {U : Site G x → ZMod 2}
    (hpatch : ∀ a b, (N.lift hκ).patchSetoid a b → U a = U b)
    (hsides : ∀ p : Site G x, (N.lift hκ).IsTrace p.1 p.2 →
      U (traceSide p false) + U (traceSide p true) + (U (traceSide ((N.lift hκ).twin p) false) +
        U (traceSide ((N.lift hκ).twin p) true)) = 0) :
    (N.lift hκ).IsEvenParity U := by
  have hsum : ∀ p : Site G x, U p + U (p.1, p.2 + 1) =
      U (traceSide p false) + U (traceSide p true) := by
    rintro ⟨φ, v⟩
    have e₁ := Naming.traceSide_lower φ v
    have e₂ := Naming.traceSide_upper φ v
    cases hd : decide (v % 2 = 1) <;> rw [hd] at e₁ e₂ <;>
      simp only [Bool.not_false, Bool.not_true] at e₂ <;> rw [e₁, e₂]
    exact add_comm _ _
  refine ⟨hpatch, fun φ v hv => ?_⟩
  rw [add_assoc, hsum (φ, v), hsum ((N.lift hκ).twin (φ, v))]
  exact hsides _ hv

variable (hP : IsPeriodicWalls N hκ)
  (hexact : ∀ c : τ × G → Fin 4 → Fin 4 → ZMod 2,
    IsEdgeCocycle (liftGluing g κ hκ) c → IsExactCocycle (liftGluing g κ hκ) c)
include hP hexact

open scoped Classical in
/-- **An inside patch returns along one odd patch.** -/
theorem exists_return (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hR : IsReturning N hκ (traceSide p true) col h) :
    ∃ u v r, IsPaired N hκ col h u v ∧ Touches N hκ u r ∧ Touches N hκ v r := by
  have hz : Odd (traceSide p true).2 := (odd_traceSide p true).2 rfl
  set z := traceSide p true
  obtain ⟨u₀, hu₀, -, tu₀⟩ := hR.exists_inside hz hp (Setoid.refl' _ _)
  -- inside traces reached along the sheet
  let Q : Site G x → Prop := fun a => ∃ v, Relation.ReflTransGen (IsStep N hκ col h) u₀ v ∧
    IsInside N hκ col h v ∧ Touches N hκ v a
  have hQ : ∀ {a b}, sheetSetoid N hκ a b → sheetSetoid N hκ z a → (Q a ↔ Q b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      intro hS
      rcases hab with hab | ⟨q, hq, rfl, rfl⟩
      · exact ⟨fun ⟨v, h₁, h₂, t⟩ => ⟨v, h₁, h₂, t.imp (Setoid.trans' _ (Setoid.symm' _ hab))
            (Setoid.trans' _ (Setoid.symm' _ hab))⟩,
          fun ⟨v, h₁, h₂, t⟩ => ⟨v, h₁, h₂, t.imp (Setoid.trans' _ hab) (Setoid.trans' _ hab)⟩⟩
      · obtain ⟨e, he, hcases, te⟩ := hR.exists_inside hz hq hS
        have te' : Touches N hκ e (traceSide ((N.lift hκ).twin q) true) := by
          rcases hcases with rfl | rfl
          exacts [Or.inr (Setoid.refl' _ _), Or.inl (Setoid.refl' _ _)]
        exact ⟨fun ⟨v, h₁, h₂, t⟩ => ⟨e, h₁.tail ⟨h₂, he, _, t, te⟩, he, te'⟩,
          fun ⟨v, h₁, h₂, t⟩ => ⟨e, h₁.tail ⟨h₂, he, _, t, te'⟩, he, te⟩⟩
    | refl a => exact fun _ => Iff.rfl
    | symm a b hab ih =>
      exact fun hS => (ih (Setoid.trans' _ hS (Setoid.symm' _ hab))).symm
    | trans a b d hab _ ih ih' =>
      exact fun hS => (ih hS).trans (ih' (Setoid.trans' _ hS hab))
  obtain ⟨v₀, hv₀, hpv, hne, -⟩ := exists_two_ends hP hu₀.1 false
  have hv₀in : IsInside N hκ col h v₀ :=
    ⟨hv₀, (hR.sideValue_patch hz hv₀ hpv).symm.trans hu₀.2⟩
  have hvS := hR.mem_sheet_of_isInside hv₀in hz
  obtain ⟨w, hw, hwin, tw⟩ := (hQ hvS (Setoid.refl' _ _)).1
    ⟨u₀, Relation.ReflTransGen.refl, hu₀, tu₀⟩
  obtain ⟨m₀, f₀, hf0, hfm, hf⟩ :=
    exists_walk (hw.tail ⟨hwin, hv₀in, _, tw, Or.inl (Setoid.refl' _ _)⟩)
  -- a shortest walk between paired traces
  let P : ℕ → Prop := fun m => ∃ f : ℕ → Site G x, IsPaired N hκ col h (f 0) (f m) ∧
    ∀ k < m, IsStep N hκ col h (f k) (f (k + 1))
  have hex : ∃ m, P m := ⟨m₀, f₀, by rw [hf0, hfm]; exact ⟨hu₀, hv₀in, hne, hpv⟩, hf⟩
  obtain ⟨f, hpair, hstep⟩ := Nat.find_spec hex
  set m := Nat.find hex with hm
  have hmin : ∀ k < m, ¬ P k := fun k hk => Nat.find_min hex hk
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e =>
    hpair.2.2.1 (by rw [e])
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain ⟨-, -, r, t₁, t₂⟩ := hstep 0 hm0
    have e : m = 1 := by omega
    exact ⟨f 0, f 1, r, e ▸ hpair, t₁, t₂⟩
  exfalso
  have hins : ∀ k ≤ m, IsInside N hκ col h (f k) := fun k hk => by
    rcases hk.lt_or_eq with hk | rfl
    exacts [(hstep k hk).1, hpair.2.1]
  have hinj : ∀ {i j}, i ≤ m → j ≤ m → (N.lift hκ).traceSetoid (f i) (f j) → i = j := by
    suffices H : ∀ i j, i < j → j ≤ m → ¬ (N.lift hκ).traceSetoid (f i) (f j) by
      intro i j hi hj e
      rcases lt_trichotomy i j with hij | hij | hij
      exacts [absurd e (H i j hij hj), hij, absurd (Setoid.symm' _ e) (H j i hij hi)]
    intro i j hij hj e
    refine hmin (m - (j - i)) (by omega) ⟨fun k => if k ≤ i then f k else f (k + (j - i)), ?_, ?_⟩
    · simp only [Nat.zero_le, if_true]
      by_cases hle : m - (j - i) ≤ i
      · rw [if_pos hle, show m - (j - i) = i by omega]
        exact hR.isPaired_congr hz (Setoid.symm' _ e) (by rwa [show j = m by omega])
      · rw [if_neg hle, show m - (j - i) + (j - i) = m by omega]
        exact hpair
    · intro k hk
      dsimp only
      rcases lt_trichotomy k i with hki | rfl | hki
      · rw [if_pos hki.le, if_pos (by omega)]
        exact hstep k (by omega)
      · rw [if_pos le_rfl, if_neg (by omega), show k + 1 + (j - k) = j + 1 by omega]
        exact hR.isStep_congr hz (Setoid.symm' _ e) (Setoid.refl' _ _) (hstep j (by omega))
      · rw [if_neg (by omega), if_neg (by omega),
          show k + 1 + (j - i) = k + (j - i) + 1 by omega]
        exact hstep _ (by omega)
  have hr : ∀ k, ∃ r, k < m → Touches N hκ (f k) r ∧ Touches N hκ (f (k + 1)) r := fun k =>
    if hk : k < m then ⟨_, fun _ => (hstep k hk).2.2.choose_spec⟩
    else ⟨f 0, fun h' => absurd h' hk⟩
  choose r hr using hr
  have honly : ∀ k < m, ∀ w, IsInside N hκ col h w → Touches N hκ w (r k) →
      (N.lift hκ).traceSetoid (f k) w ∨ (N.lift hκ).traceSetoid (f (k + 1)) w :=
    fun k hk w hw t => by
    rcases hR.eq_of_touches hz hP (hins k hk.le) (hins (k + 1) hk) hw (hr k hk).1 (hr k hk).2 t with
      e | e | e
    · exact absurd (hinj hk.le hk e) (by omega)
    · exact Or.inl e
    · exact Or.inr e
  set U := walkParity N hκ m f r with hUdef
  have hUpatch : ∀ a b, (N.lift hκ).patchSetoid a b → U a = U b := fun a b hab => by
    refine if_congr (or_congr ?_ (exists_congr fun k => and_congr_right fun _ => ?_)) rfl rfl <;>
      exact ⟨fun h' => Setoid.trans' _ h' hab, fun h' => Setoid.trans' _ h' (Setoid.symm' _ hab)⟩
  obtain ⟨q₀, -, -, -, hall⟩ := exists_two_ends hP hpair.1.1 false
  have hqm : (N.lift hκ).traceSetoid q₀ (f m) :=
    (hall _ hpair.2.1.1 hpair.2.2.2).resolve_left hpair.2.2.1
  -- where the parity is
  have hfalse : ∀ q : Site G x, (N.lift hκ).IsTrace q.1 q.2 → U (traceSide q false) = 1 →
      (N.lift hκ).traceSetoid (f 0) q ∨ (N.lift hκ).traceSetoid (f m) q := fun q hq hU => by
    have h' : (N.lift hκ).patchSetoid (traceSide (f 0) false) (traceSide q false) ∨
        ∃ k < m, (N.lift hκ).patchSetoid (r k) (traceSide q false) := by
      by_contra hno
      rw [hUdef, walkParity, if_neg hno] at hU
      exact zero_ne_one hU
    rcases h' with h' | ⟨k, hk, h'⟩
    · exact (hall q hq h').imp id fun e => Setoid.trans' _ (Setoid.symm' _ hqm) e
    · rcases (hr k hk).1 with t | t <;>
        exact absurd (eq_of_patchSetoid_traceSide (Setoid.trans' _ (Setoid.symm' _ t) h'))
          (by decide)
  have htrue : ∀ q : Site G x, (N.lift hκ).IsTrace q.1 q.2 → U (traceSide q true) = 1 →
      ∃ k < m, (N.lift hκ).patchSetoid (r k) (traceSide q true) := fun q hq hU => by
    by_contra hno
    rw [hUdef, walkParity, if_neg (not_or.2 ⟨fun e => Bool.false_ne_true
      (eq_of_patchSetoid_traceSide e), hno⟩)] at hU
    exact zero_ne_one hU
  have h01 : ∀ c : ZMod 2, c ≠ 1 → c = 0 := by decide
  have honf : ∀ q : Site G x, (N.lift hκ).IsTrace q.1 q.2 → U (traceSide q true) = 1 →
      ∃ i ≤ m, (N.lift hκ).traceSetoid (f i) q ∨
        (N.lift hκ).traceSetoid (f i) ((N.lift hκ).twin q) := fun q hq hU => by
    obtain ⟨k, hk, h'⟩ := htrue q hq hU
    have hS : sheetSetoid N hκ z (traceSide q true) :=
      Setoid.trans' _ (hR.sheet_of_touches hz (hins k hk.le) (hr k hk).1) (sheet_of_patch h')
    obtain ⟨e, he, hcases, te⟩ := hR.exists_inside hz hq hS
    rcases honly k hk e he (te.imp (Setoid.trans' _ h') (Setoid.trans' _ h')) with h'' | h'' <;>
      rcases hcases with rfl | rfl
    exacts [⟨k, hk.le, Or.inl h''⟩, ⟨k, hk.le, Or.inr h''⟩, ⟨k + 1, hk, Or.inl h''⟩,
      ⟨k + 1, hk, Or.inr h''⟩]
  -- the parity at the traces of the walk
  have hout : ∀ q, IsInside N hκ col h q → U (traceSide ((N.lift hκ).twin q) false) = 0 :=
    fun q hq => h01 _ fun hU => (hfalse _ ((N.lift hκ).isTrace_twin hq.1) hU).elim
      (hR.not_traceSetoid_twin hz hpair.1 hq) (hR.not_traceSetoid_twin hz hpair.2.1 hq)
  have hB : ∀ {k : ℕ} {a : Site G x}, k < m → (N.lift hκ).patchSetoid (r k) a → U a = 1 :=
    fun hk h' => if_pos (Or.inr ⟨_, hk, h'⟩)
  have hone : ∀ {i k : ℕ}, i ≤ m → k < m → Touches N hκ (f i) (r k) → i = k ∨ i = k + 1 :=
    fun hi hk t => (honly _ hk _ (hins _ hi) t).imp (fun e => (hinj hk.le hi e).symm)
      fun e => (hinj hk hi e).symm
  have hat : ∀ i ≤ m, U (traceSide (f i) false) + U (traceSide (f i) true) +
      (U (traceSide ((N.lift hκ).twin (f i)) false) +
        U (traceSide ((N.lift hκ).twin (f i)) true)) = 0 := by
    intro i hi
    have htw := (N.lift hκ).isTrace_twin (hins i hi).1
    rw [hout _ (hins i hi), zero_add]
    by_cases hinner : i = 0 ∨ i = m
    · have e₁ : U (traceSide (f i) false) = 1 := if_pos (Or.inl (by
        rcases hinner with rfl | rfl
        exacts [Setoid.refl' _ _, hpair.2.2.2]))
      obtain ⟨k, hk, t, huniq⟩ : ∃ k < m, Touches N hκ (f i) (r k) ∧
          ∀ k' < m, Touches N hκ (f i) (r k') → k' = k := by
        rcases hinner with rfl | rfl
        · exact ⟨0, hm0, (hr 0 hm0).1, fun k' hk' t => by
            rcases hone hi hk' t with e | e <;> omega⟩
        · refine ⟨m - 1, by omega, ?_, fun k' hk' t => by rcases hone hi hk' t with e | e <;> omega⟩
          have := (hr (m - 1) (by omega)).2
          rwa [show m - 1 + 1 = m by omega] at this
      have hex : ∀ (c d : Site G x), (N.lift hκ).patchSetoid (r k) c →
          ¬ (N.lift hκ).patchSetoid c d →
          (∀ k' < m, (N.lift hκ).patchSetoid (r k') d → k' = k) →
          (∀ k' < m, (N.lift hκ).patchSetoid (r k') d → False) := fun c d hc hcd hu k' hk' hd =>
        hcd (Setoid.trans' _ (Setoid.symm' _ hc) (hu k' hk' hd ▸ hd))
      have hnt := IsReturning.not_patch_twin hP (hins i hi).1
      rcases t with t | t
      · have e₂ : U (traceSide ((N.lift hκ).twin (f i)) true) = 0 := h01 _ fun hU => by
          obtain ⟨k', hk', h'⟩ := htrue _ htw hU
          exact hex _ _ t hnt (fun k' hk' h' => huniq k' hk' (Or.inr h')) k' hk' h'
        rw [e₁, hB hk t, e₂]
        decide
      · have e₂ : U (traceSide (f i) true) = 0 := h01 _ fun hU => by
          obtain ⟨k', hk', h'⟩ := htrue _ (hins i hi).1 hU
          exact hex _ _ t (fun h' => hnt (Setoid.symm' _ h'))
            (fun k' hk' h' => huniq k' hk' (Or.inl h')) k' hk' h'
        rw [e₁, hB hk t, e₂]
        decide
    · obtain ⟨hi0, him⟩ := not_or.1 hinner
      have e₁ : U (traceSide (f i) false) = 0 := h01 _ fun hU =>
        (hfalse _ (hins i hi).1 hU).elim (fun e => hi0 (hinj (Nat.zero_le _) hi e).symm)
          fun e => him (hinj le_rfl hi e).symm
      have t₁ := (hr (i - 1) (by omega)).2
      rw [show i - 1 + 1 = i by omega] at t₁
      have t₂ := (hr i (by omega)).1
      have hdiff : ¬ (N.lift hκ).patchSetoid (r (i - 1)) (r i) := fun e => by
        have t₀ := (hr i (by omega)).2.imp (Setoid.trans' _ e) (Setoid.trans' _ e)
        rcases hone (i := i + 1) (by omega) (by omega : i - 1 < m) t₀ with e' | e' <;> omega
      rcases t₁ with t₁ | t₁ <;> rcases t₂ with t₂ | t₂
      · exact absurd (Setoid.trans' _ t₁ (Setoid.symm' _ t₂)) hdiff
      · rw [e₁, hB (by omega) t₁, hB (by omega) t₂]
        decide
      · rw [e₁, hB (by omega) t₂, hB (by omega) t₁]
        decide
      · exact absurd (Setoid.trans' _ t₁ (Setoid.symm' _ t₂)) hdiff
  have heven : (N.lift hκ).IsEvenParity U := by
    refine isEvenParity_of_sides hUpatch fun q hq => ?_
    by_cases hline : ∃ i ≤ m, (N.lift hκ).traceSetoid (f i) q ∨
        (N.lift hκ).traceSetoid (f i) ((N.lift hκ).twin q)
    · obtain ⟨i, hi, e⟩ := hline
      have side : ∀ {c d : Site G x}, (N.lift hκ).traceSetoid c d → ∀ j,
          U (traceSide c j) = U (traceSide d j) := fun h' j =>
        hUpatch _ _ ((N.lift hκ).patchSetoid_traceSide h' j)
      rcases e with e | e
      · have e' := (N.lift hκ).twin_traceSetoid e
        rw [← side e, ← side e, ← side e', ← side e']
        exact hat i hi
      · have e' := (N.lift hκ).twin_traceSetoid e
        rw [(N.lift hκ).twin_twin hq] at e'
        rw [← side e, ← side e, ← side e', ← side e', add_comm]
        exact hat i hi
    · have hz4 : ∀ d : Site G x, (d = q ∨ d = (N.lift hκ).twin q) →
          U (traceSide d false) + U (traceSide d true) = 0 := by
        intro d hd
        have hdt : (N.lift hκ).IsTrace d.1 d.2 := by
          rcases hd with rfl | rfl
          exacts [hq, (N.lift hκ).isTrace_twin hq]
        have move : ∀ i ≤ m, (N.lift hκ).traceSetoid (f i) d ∨
            (N.lift hκ).traceSetoid (f i) ((N.lift hκ).twin d) → False := fun i hi e => by
          refine hline ⟨i, hi, ?_⟩
          rcases hd with rfl | rfl
          · exact e
          · rw [(N.lift hκ).twin_twin hq] at e
            exact e.symm
        rw [h01 (U (traceSide d false)) fun hU => (hfalse d hdt hU).elim
            (fun e => move 0 (Nat.zero_le _) (Or.inl e)) (fun e => move m le_rfl (Or.inl e)),
          h01 (U (traceSide d true)) fun hU =>
            let ⟨i, hi, e⟩ := honf d hdt hU; move i hi e, add_zero]
      rw [hz4 q (Or.inl rfl), hz4 _ (Or.inr rfl), add_zero]
  obtain ⟨c, hc⟩ := (N.lift hκ).exists_cellColour hexact heven
  have hc' : ∀ a : Site G x, (N.lift hκ).IsRegion a.1 a.2 →
      sideValue N hκ c a true + sideValue N hκ c a false = U a := fun a ha => hc a.1 a.2 ha
  -- the return from the second trace
  have h1m : 1 ≤ m := hm0
  obtain ⟨w, hw, hpw, hne', -⟩ := exists_two_ends hP (hins 1 h1m).1 false
  have hwin : IsInside N hκ col h w :=
    ⟨hw, (hR.sideValue_patch hz hw hpw).symm.trans (hins 1 h1m).2⟩
  have hinner : ∀ d, IsInside N hκ col h d →
      (N.lift hκ).patchSetoid (traceSide (f 1) false) (traceSide d false) →
      U (traceSide d false) = 0 := fun d _ hd => by
    rw [← hUpatch _ _ hd]
    exact h01 _ fun hU => (hfalse _ (hins 1 h1m).1 hU).elim
      (fun e => absurd (hinj (Nat.zero_le _) h1m e) (by omega))
      fun e => absurd (hinj le_rfl h1m e) (by omega)
  have hval : ∀ d, IsInside N hκ col h d →
      (N.lift hκ).patchSetoid (traceSide (f 1) false) (traceSide d false) →
      sideValue N hκ c (traceSide d true) (decide (d.2 % 2 = 0)) =
        sideValue N hκ c (traceSide (f 1) false) true + U (traceSide d true) := by
    intro d hd hfd
    have hreg := (N.lift hκ).isRegion_traceSide hd.1
    have e := sideValue_not hc' (hreg true) (!decide (d.2 % 2 = 0))
    rw [Bool.not_not, ← sideValue_outer false] at e
    rw [e]
    refine congrArg (· + _) ?_
    have hflat : ∀ up, sideValue N hκ c (traceSide d false) up =
        sideValue N hκ c (traceSide d false) true := fun up => by
      cases up
      · exact (sideValue_not hc' (hreg false) true).trans (by rw [hinner d hd hfd, add_zero])
      · rfl
    obtain ⟨σ, hσ⟩ := exists_sideValue_patch hfd
    rw [hσ c true, hflat, hflat (true ^^ σ)]
  have hS1 := hR.mem_sheet_of_isInside (hins 1 h1m) hz
  have hK := (hR.sideValue_sheet hz hc' hout
    (Setoid.trans' _ (Setoid.symm' _ hS1) (hR.mem_sheet_of_isInside hwin hz)) hS1
    ((N.lift hκ).isRegion_traceSide (hins 1 h1m).1 true)).1
  rw [(hR.decide_ne_of_isInside hz (hins 1 h1m)).1, (hR.decide_ne_of_isInside hz hwin).1,
    hval _ (hins 1 h1m) (Setoid.refl' _ _), hval _ hwin hpw, add_left_cancel_iff] at hK
  have hU1 : U (traceSide (f 1) true) = 1 := by
    have t₁ := (hr 0 hm0).2
    have t₂ := (hr 1 hm2).1
    rcases t₁ with t₁ | t₁
    · exact hB hm0 t₁
    rcases t₂ with t₂ | t₂
    · exact hB hm2 t₂
    exfalso
    have t₀ := (hr 1 hm2).2.imp (Setoid.trans' _ (Setoid.trans' _ t₁ (Setoid.symm' _ t₂)))
      (Setoid.trans' _ (Setoid.trans' _ t₁ (Setoid.symm' _ t₂)))
    rcases hone (i := 2) hm2 hm0 t₀ with e | e <;> omega
  obtain ⟨j, hj, e⟩ := honf w hw (hK ▸ hU1)
  have e : (N.lift hκ).traceSetoid (f j) w := e.resolve_right fun e' =>
    hR.not_traceSetoid_twin hz (hins j hj) hwin e'
  have hj1 : j ≠ 1 := fun h' => hne' (h' ▸ e)
  have hends : j ≠ 0 ∧ j ≠ m := by
    have key : U (traceSide (f j) false) = 0 := by
      rw [hUpatch _ _ ((N.lift hκ).patchSetoid_traceSide e false)]
      exact hinner w hwin hpw
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> refine one_ne_zero (α := ZMod 2) (key ▸ (Eq.symm ?_))
    exacts [if_pos (Or.inl (Setoid.refl' _ _)), if_pos (Or.inl hpair.2.2.2)]
  refine hmin (j - 1) (by omega) ⟨fun k => f (1 + k), ?_, fun k hk => ?_⟩
  · simp only [add_zero, show 1 + (j - 1) = j by omega]
    exact hR.isPaired_congr hz (Setoid.symm' _ e) ⟨hins 1 h1m, hwin, hne', hpw⟩
  · dsimp only
    rw [← add_assoc]
    exact hstep _ (by omega)

end LowDimensionalTopology.Tower.Carried
