/-
Least sides on the same sides as their twins give a smaller defect.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Translate
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.LeastSide
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SideHeights

/-!
# Same sides

In the lift of a naming let every least side without inner trace and the side of the twin class be
on the same geometric sides with as many points.  If some trace closes up, two twin classes have
sides without inner trace, one in each summand.  The translates of the two sides make an exchange
set below: the exchange removes the crossings of these curves and keeps the number of named
points.  So in a naming of least defect among those with as many named points no trace of the lift
closes up.

## Main results

* `NormalSurfaces.Haken.Naming.eq_of_hasNoInner`: sides without inner traces that meet are one.
* `NormalSurfaces.Haken.Naming.exists_exchange_of_same`: a smaller defect with as many points.
* `NormalSurfaces.Haken.Naming.infinite_traceSetoid_of_same`: least defect leaves no closed trace.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- The name of a point is the summand of its height. -/
theorem point_eq_odd (N : Naming g hx) (φ : CellFlag x) :
    N.point φ = decide (flagHeight N.point φ % 2 = 1) := by
  have h := odd_stackHeight_iff
    (edgeStack N.point φ.edge φ.face φ.face_ne_corner φ.face_ne_far) φ.index
  have e : edgeStack N.point φ.edge φ.face φ.face_ne_corner φ.face_ne_far φ.index = N.point φ := by
    unfold edgeStack
    rw [dif_pos φ.index_lt_edgeCount, φ.flagAt_edge]
  rw [e, Nat.odd_iff] at h
  unfold flagHeight
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact h.symm

/-- The chosen sides of a trace, side by side. -/
theorem chosenSides_eq (F : CellFlag x × ℕ → Bool) (p : CellFlag x × ℕ) :
    chosenSides F p = (F (traceSide p false)).toNat + (F (traceSide p true)).toNat := by
  obtain ⟨φ, v⟩ := p
  unfold chosenSides traceSide
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h, add_comm]

variable {N : Naming g hx} {C : Set (CellFlag x × ℕ)} {f f' : CellFlag x × ℕ → Bool}
  {p q r : CellFlag x × ℕ}

/-- One side of a trace of the boundary is chosen. -/
theorem IsFiniteSide.exists_chosen (hf : N.IsFiniteSide C f) (hp : N.IsTrace p.1 p.2)
    (hC : p ∈ C) : ∃ j, f (traceSide p j) = true ∧ f (traceSide p (!j)) = false := by
  obtain ⟨φ, v⟩ := p
  have h := (hf.jump φ v hp).2 hC
  have e₁ := traceSide_upper φ v
  have e₂ := traceSide_lower φ v
  cases h₁ : f (φ, v)
  · refine ⟨!decide (v % 2 = 1), ?_, by rw [Bool.not_not, e₂, h₁]⟩
    rw [e₁]
    cases h₂ : f (φ, v + 1)
    · exact absurd (h₁.trans h₂.symm) h
    · rfl
  · refine ⟨decide (v % 2 = 1), by rw [e₂, h₁], ?_⟩
    rw [e₁]
    exact Bool.eq_false_iff.2 fun h₂ => h (h₁.trans h₂.symm)

/-- Without inner trace a trace with a chosen side is of the boundary, the other side free. -/
theorem IsFiniteSide.mem_of_chosen (hf : N.IsFiniteSide C f) (hin : N.HasNoInner f)
    (hp : N.IsTrace p.1 p.2) {j : Bool} (h : f (traceSide p j) = true) :
    f (traceSide p (!j)) = false ∧ p ∈ C := by
  obtain ⟨φ, v⟩ := p
  have hboth : f (φ, v) = true → f (φ, v + 1) = true → False := hin φ v hp
  unfold traceSide at h ⊢
  have hmem : f (φ, v) ≠ f (φ, v + 1) → (φ, v) ∈ C := (hf.jump φ v hp).1
  dsimp only at h ⊢
  revert h
  cases j <;> cases decide (v % 2 = 1) <;> simp only [Bool.not_false, Bool.not_true, if_true,
    if_false, reduceCtorEq] <;> revert hboth hmem <;> cases f (φ, v) <;> cases f (φ, v + 1) <;>
    simp

/-- **Sides without inner traces that meet are one**, when all components are infinite. -/
theorem eq_of_hasNoInner
    (hinf : ∀ φ : CellFlag x,
      {ψ | flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ}.Infinite)
    (hf : N.IsFiniteSide (N.traceClass p) f)
    (hf' : N.IsFiniteSide (N.traceClass q) f') (hin : N.HasNoInner f) (hin' : N.HasNoInner f')
    (h₁ : f r = true) (h₂ : f' r = true) : f = f' ∧ N.traceSetoid p q := by
  by_cases hne : N.traceSetoid p q
  · rw [traceClass_eq hne] at hf
    exact ⟨hf.unique hinf hf', hne⟩
  exfalso
  have key := ((hf.combine hf' and rfl).congr (D := ∅) fun φ v hv => ?_).eq_false hinf
    (fun _ _ _ h => h) r
  · rw [h₁, h₂] at key
    exact Bool.noConfusion key
  refine iff_of_false (fun h => h ?_) (fun h => h)
  have ho : ∀ {s t : CellFlag x × ℕ} {e : CellFlag x × ℕ → Bool},
      N.IsFiniteSide (N.traceClass s) e → N.HasNoInner e →
      ¬ N.traceSetoid t s → N.traceSetoid t (φ, v) → e (φ, v) = false ∧ e (φ, v + 1) = false := by
    intro s t e he hn hst hm
    have hnot : ¬ N.traceSetoid s (φ, v) := fun h =>
      hst (Setoid.trans' _ hm (Setoid.symm' _ h))
    have heq : e (φ, v) = e (φ, v + 1) := not_not.1 fun h => hnot ((he.jump φ v hv).1 h)
    have : e (φ, v) = false := Bool.eq_false_iff.2 fun h => hn φ v hv h (heq ▸ h)
    exact ⟨this, heq ▸ this⟩
  by_cases hm : N.traceSetoid p (φ, v)
  · obtain ⟨a, b⟩ := ho hf' hin' hne hm
    show (f (φ, v) && f' (φ, v)) = (f (φ, v + 1) && f' (φ, v + 1))
    rw [a, b, Bool.and_false, Bool.and_false]
  by_cases hm' : N.traceSetoid q (φ, v)
  · obtain ⟨a, b⟩ := ho hf hin (fun h => hne (Setoid.symm' _ h)) hm'
    show (f (φ, v) && f' (φ, v)) = (f (φ, v + 1) && f' (φ, v + 1))
    rw [a, b, Bool.false_and, Bool.false_and]
  · show (f (φ, v) && f' (φ, v)) = (f (φ, v + 1) && f' (φ, v + 1))
    rw [not_not.1 fun h => hm ((hf.jump φ v hv).1 h),
      not_not.1 fun h => hm' ((hf'.jump φ v hv).1 h)]

/-- **A side without inner trace lies in one summand.** -/
theorem odd_of_hasNoInner
    (hinf : ∀ φ : CellFlag x,
      {ψ | flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) φ ψ}.Infinite)
    (hf : N.IsFiniteSide (N.traceClass p) f) (hin : N.HasNoInner f) {j : Bool}
    (hj : f (traceSide p j) = true) (hr : f r = true) : decide (r.2 % 2 = 1) = j := by
  let u : CellFlag x × ℕ → Bool := fun r => f r && decide (decide (r.2 % 2 = 1) = j)
  have hu : N.IsFiniteSide (N.traceClass p) u := by
    refine ⟨fun a b h => ?_, fun a h => hf.region a (Bool.and_eq_true_iff.1 h).1,
      hf.finite.subset fun a h => (Bool.and_eq_true_iff.1 h).1, fun φ v hv => ?_⟩
    · have h' := N.odd_iff_of_patch h
      simp only [Nat.odd_iff] at h'
      simp only [u, hf.patch a b h, decide_eq_decide.2 h']
    · refine ⟨fun h => (hf.jump φ v hv).1 fun e => h ?_, fun h => ?_⟩
      · cases h' : f (φ, v)
        · simp only [u, h', ← e, Bool.false_and]
        · exact (hin φ v hv h' (e ▸ h')).elim
      · have e : f (traceSide (φ, v) j) = true :=
          (hf.patch _ _ (N.patchSetoid_traceSide h j)).symm.trans hj
        have e' : f (traceSide (φ, v) (!j)) = false :=
          (hf.mem_of_chosen hin (p := (φ, v)) hv e).1
        have hodd : decide ((v + 1) % 2 = 1) = !decide (v % 2 = 1) := by
          simp only [← decide_not, decide_eq_decide]
          omega
        unfold traceSide at e e'
        dsimp only at e e'
        simp only [u, hodd]
        revert e e'
        cases j <;> cases decide (v % 2 = 1) <;>
          simp only [Bool.not_false, Bool.not_true, if_true, if_false, reduceCtorEq] <;>
          intro e e' <;> simp [e, e']
  have h := congrFun (hu.unique hinf hf) r
  simp only [u, hr, Bool.true_and, decide_eq_true_eq] at h
  exact h

section Lift

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- A moved side has no inner trace either. -/
theorem HasNoInner.translate {f : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hin : (N.lift hκ).HasNoInner f) (k : G) :
    (N.lift hκ).HasNoInner fun r => f (translateRegion k r) :=
  fun φ v hv => hin (Haken.translate k φ) v ((N.isTrace_translate hκ k (φ, v)).2 hv)

open Classical in
/-- The regions below the translates of a set. -/
noncomputable def shadow (f : CellFlag (liftCoordinates G x) × ℕ → Bool)
    (p : CellFlag x × ℕ) : Bool :=
  decide (∃ a : G, f (liftFlag p.1 a, p.2) = true)

/-- A region lies below a chosen one exactly when a translate is chosen. -/
theorem shadow_below (f : CellFlag (liftCoordinates G x) × ℕ → Bool)
    (r : CellFlag (liftCoordinates G x) × ℕ) :
    shadow f (flagBelow r.1, r.2) = true ↔ ∃ k, f (translateRegion k r) = true := by
  simp only [shadow, decide_eq_true_eq]
  refine ⟨fun ⟨a, ha⟩ => ⟨a * r.1.tetrahedron.2⁻¹, ?_⟩, fun ⟨k, hk⟩ => ⟨_, hk⟩⟩
  rwa [show translateRegion (a * r.1.tetrahedron.2⁻¹) r = (liftFlag (flagBelow r.1) a, r.2) from
    congrArg (fun b => (liftFlag (flagBelow r.1) b, r.2)) (inv_mul_cancel_right _ _)]

/-- The shadow of a union of patches is one. -/
theorem shadow_patch {f : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hf : ∀ p q, (N.lift hκ).patchSetoid p q → f p = f q) {p q : CellFlag x × ℕ}
    (h : N.patchSetoid p q) : shadow f p = shadow f q := by
  induction h with
  | refl p => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel p q h =>
    obtain ⟨φ, v⟩ := p
    obtain ⟨ψ, hψ, hstep⟩ : ∃ ψ : CellFlag (liftCoordinates G x),
        flagBelow ψ = q.1 ∧ (N.lift hκ).patchSetoid (liftFlag φ 1, v) (ψ, q.2) := by
      rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
      · exact ⟨(liftFlag φ 1).endFlip, rfl, .rel _ _
          (Or.inl ⟨(N.surrounds_lift hκ 0 1 (liftFlag φ 1) v).2 hs, rfl⟩)⟩
      · refine ⟨(liftFlag φ 1).sideFlip, flagBelow_sideFlip _, .rel _ _
          (Or.inr (Or.inl ⟨(N.surrounds_lift hκ 0 2 (liftFlag φ 1) v).2 hs, ?_⟩))⟩
        refine Prod.ext rfl ?_
        dsimp only
        rw [N.total_lift hκ, (sideHeight_flagBelow _ _ v).1]
        rfl
      · exact ⟨(liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) (liftFlag φ 1), rfl, .rel _ _
          (Or.inr (Or.inr ⟨(N.surrounds_lift hκ 1 2 (liftFlag φ 1) v).2 hs, rfl⟩))⟩
    have e : q = (flagBelow ψ, q.2) := Prod.ext hψ.symm rfl
    have h₁ := shadow_below f (liftFlag φ (1 : G), v)
    have h₂ := shadow_below f (ψ, q.2)
    rw [e, Bool.eq_iff_iff]
    refine h₁.trans ((exists_congr fun k => ?_).trans h₂.symm)
    rw [hf _ _ (N.patchSetoid_translate hκ k hstep)]

/-- A set that every translation keeps or moves off itself covers its image evenly. -/
theorem card_eq_mul_card_image (S : Set (CellFlag (liftCoordinates G x)))
    (H : Set G) (hS : ∀ ψ ∈ S, ∀ k, translate k ψ ∈ S ↔ k ∈ H) :
    Nat.card S = Nat.card H * Nat.card (flagBelow '' S) := by
  rw [← Nat.card_prod]
  have hc : ∀ b : flagBelow '' S, ∃ ψ ∈ S, flagBelow ψ = b.1 := fun b => b.2
  choose c hcS hcb using hc
  refine (Nat.card_eq_of_bijective
    (fun z : H × (flagBelow '' S) => (⟨translate z.1.1 (c z.2), (hS _ (hcS z.2) _).2 z.1.2⟩ : S))
    ⟨fun z z' h => ?_, fun s => ?_⟩).symm
  · have h := congrArg Subtype.val h
    dsimp only at h
    have e : z.2 = z'.2 := Subtype.ext (by
      rw [← hcb z.2, ← hcb z'.2, ← flagBelow_translate z.1.1 (c z.2), h, flagBelow_translate])
    rw [e] at h
    refine Prod.ext (Subtype.ext ?_) e
    have h' := eq_one_of_translate_eq (k := z'.1.1⁻¹ * z.1.1) (ψ := c z'.2)
      (by rw [translate_mul, h, translate_inv_translate])
    exact (inv_mul_eq_one.1 h').symm
  · let b : flagBelow '' S := ⟨flagBelow s.1, s.1, s.2, rfl⟩
    obtain ⟨k, hk⟩ := exists_eq_translate (hcb b)
    exact ⟨(⟨k, (hS _ (hcS b) k).1 (hk ▸ s.2)⟩, b), Subtype.ext hk.symm⟩

section Pair

variable
  (hinf : ∀ ψ : CellFlag (liftCoordinates G x),
    {ψ' | flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) ψ ψ'}.Infinite)
  {pt : Bool → CellFlag (liftCoordinates G x) × ℕ}
  {sd : Bool → CellFlag (liftCoordinates G x) × ℕ → Bool}
  (htr : ∀ i, (N.lift hκ).IsTrace (pt i).1 (pt i).2)
  (hside : ∀ i, (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass (pt i)) (sd i))
  (hno : ∀ i, (N.lift hκ).HasNoInner (sd i))
include hinf htr hside hno

omit hinf htr hside hno in
/-- The shadow of two sets. -/
theorem shadow_pair (r : CellFlag (liftCoordinates G x) × ℕ) :
    shadow (fun r => sd false r || sd true r) (flagBelow r.1, r.2) = true ↔
      ∃ i k, sd i (translateRegion k r) = true := by
  refine (shadow_below _ r).trans ⟨fun ⟨k, hk⟩ => ?_, fun ⟨i, k, hk⟩ => ⟨k, ?_⟩⟩
  · rcases Bool.or_eq_true_iff.1 hk with h | h
    exacts [⟨false, k, h⟩, ⟨true, k, h⟩]
  · cases i
    exacts [Bool.or_eq_true_iff.2 (Or.inl hk), Bool.or_eq_true_iff.2 (Or.inr hk)]

open Classical in
omit htr in
/-- A trace has one side in the shadow or none. -/
theorem chosenSides_shadow {r : CellFlag (liftCoordinates G x) × ℕ}
    (hr : (N.lift hκ).IsTrace r.1 r.2) :
    chosenSides (shadow fun r => sd false r || sd true r) (flagBelow r.1, r.2) =
      if ∃ i k, (N.lift hκ).traceSetoid (pt i) (translateRegion k r) then 1 else 0 := by
  have hsh : ∀ j, shadow (fun r => sd false r || sd true r)
      (traceSide (flagBelow r.1, r.2) j) = true ↔
      ∃ i k, sd i (traceSide (translateRegion k r) j) = true :=
    fun j => shadow_pair (sd := sd) (traceSide r j)
  have hmem : ∀ i k j, sd i (traceSide (translateRegion k r) j) = true →
      (N.lift hκ).traceSetoid (pt i) (translateRegion k r) := fun i k j h =>
    ((hside i).mem_of_chosen (hno i) ((N.isTrace_translate hκ k r).2 hr) h).2
  have hmove : ∀ i k, (N.lift hκ).IsFiniteSide
      ((N.lift hκ).traceClass (translateRegion k⁻¹ (pt i))) fun r => sd i (translateRegion k r) :=
    fun i k => by simpa only [inv_inv] using (hside i).translate hκ k⁻¹
  rw [chosenSides_eq]
  by_cases hJ : ∃ i k, (N.lift hκ).traceSetoid (pt i) (translateRegion k r)
  · rw [if_pos hJ]
    obtain ⟨i, k, hm⟩ := hJ
    obtain ⟨j, hj₁, hj₂⟩ := (hside i).exists_chosen ((N.isTrace_translate hκ k r).2 hr) hm
    have e₁ := (hsh j).2 ⟨i, k, hj₁⟩
    have e₂ : shadow (fun r => sd false r || sd true r)
        (traceSide (flagBelow r.1, r.2) (!j)) = false := by
      refine Bool.eq_false_iff.2 fun h => ?_
      obtain ⟨i', k', hk'⟩ := (hsh (!j)).1 h
      have hm' := hmem i' k' _ hk'
      have hs := hmove i k
      have hs' := hmove i' k'
      have a := N.traceSetoid_translate hκ k⁻¹ hm
      have b := N.traceSetoid_translate hκ k'⁻¹ hm'
      rw [translateRegion_inv_translateRegion] at a b
      rw [traceClass_eq (Setoid.trans' _ a (Setoid.symm' _ b))] at hs
      have e := congrFun (hs.unique hinf hs') (traceSide r (!j))
      exact Bool.noConfusion ((hk'.symm.trans e.symm).trans hj₂)
    cases j <;> simp only [Bool.not_false, Bool.not_true] at e₂ <;> rw [e₁, e₂] <;> rfl
  · rw [if_neg hJ]
    have e : ∀ j, shadow (fun r => sd false r || sd true r)
        (traceSide (flagBelow r.1, r.2) j) = false := fun j =>
      Bool.eq_false_iff.2 fun h => by
        obtain ⟨i, k, hk⟩ := (hsh j).1 h
        exact hJ ⟨i, k, hmem i k j hk⟩
    rw [e, e]
    rfl

/-- **The shadow of two twin sides without inner traces is an exchange set.** -/
theorem isExchangeSet_shadow (htwin : pt true = (N.lift hκ).twin (pt false)) :
    N.IsExchangeSet (shadow fun r => sd false r || sd true r) := by
  classical
  have hflip : ∀ i, (N.lift hκ).twin (pt i) = pt (!i) := fun i => by
    cases i
    · exact htwin.symm
    · rw [htwin, (N.lift hκ).twin_twin (htr false)]
      rfl
  have key : ∀ r, (∃ i k, (N.lift hκ).traceSetoid (pt i) (translateRegion k r)) →
      ∃ i k, (N.lift hκ).traceSetoid (pt i) (translateRegion k ((N.lift hκ).twin r)) := by
    rintro r ⟨i, k, h⟩
    refine ⟨!i, k, ?_⟩
    rw [← hflip i, ← N.twin_translate hκ]
    exact (N.lift hκ).twin_traceSetoid h
  refine ⟨fun a b h => shadow_patch hκ (fun a b h => ?_) h, fun φ v hv => ?_⟩
  · rw [(hside false).patch a b h, (hside true).patch a b h]
  · obtain ⟨r, hr₁, hr₂⟩ :
        ∃ r : CellFlag (liftCoordinates G x) × ℕ, flagBelow r.1 = φ ∧ r.2 = v :=
      ⟨(liftFlag φ (1 : G), v), rfl, rfl⟩
    subst hr₁ hr₂
    have hv' : (N.lift hκ).IsTrace r.1 r.2 := (N.isTrace_lift hκ r.1 r.2).2 hv
    have e := N.twin_below hκ r
    have h₁ := chosenSides_shadow hκ hinf hside hno hv'
    have h₂ := chosenSides_shadow hκ hinf hside hno ((N.lift hκ).isTrace_twin hv')
    rw [e] at h₂
    refine h₁.trans ((if_congr ⟨key r, fun h => ?_⟩ rfl rfl).trans h₂.symm)
    simpa only [(N.lift hκ).twin_twin hv'] using key _ h

omit pt sd htr hside hno in
/-- **The points of a side without inner trace cover their images as often as the class is
moved onto itself.** -/
theorem card_chosenAt_eq_mul {p : CellFlag (liftCoordinates G x) × ℕ}
    {f : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f)
    (hin : (N.lift hκ).HasNoInner f) :
    Nat.card {ψ // (N.lift hκ).chosenAt f 2 ψ = true} =
      Nat.card {k : G // (N.lift hκ).traceSetoid p (translateRegion k p)} *
        Nat.card (flagBelow '' {ψ | (N.lift hκ).chosenAt f 2 ψ = true}) := by
  refine card_eq_mul_card_image {ψ | (N.lift hκ).chosenAt f 2 ψ = true}
    {k | (N.lift hκ).traceSetoid p (translateRegion k p)} fun ψ hψ k => ?_
  obtain ⟨s, hs⟩ : ∃ s, s = (ψ, flagHeight ((N.lift hκ).names 2) ψ) := ⟨_, rfl⟩
  have hψ' : f s = true := by rw [hs]; exact hψ
  have hiff : translate k ψ ∈ {ψ | (N.lift hκ).chosenAt f 2 ψ = true} ↔
      f (translateRegion k s) = true := by
    rw [Set.mem_ofPred_eq, hs]
    unfold chosenAt translateRegion
    rw [N.flagHeight_translate hκ]
  have hmove : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass (translateRegion k⁻¹ p))
      fun r => f (translateRegion k r) := by simpa only [inv_inv] using hf.translate hκ k⁻¹
  rw [hiff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := eq_of_hasNoInner (N := N.lift hκ) hinf hmove hf
      (hin.translate hκ k) hin (r := s) h hψ'
    have h' := N.traceSetoid_translate hκ k e.2
    rw [translateRegion_mul, mul_inv_cancel, translateRegion_one] at h'
    exact h'
  · have h' := N.traceSetoid_translate hκ k⁻¹ h
    rw [translateRegion_inv_translateRegion] at h'
    rw [traceClass_eq h'] at hmove
    exact (congrFun (hmove.unique hinf hf) s).trans hψ'

/-- **The exchange keeps the number of points**, when the two sides lie in different summands
with as many points. -/
theorem card_point_exchange [Finite τ] (htwin : pt true = (N.lift hκ).twin (pt false))
    {j : Bool} (hpar : ∀ i r, sd i r = true → decide (r.2 % 2 = 1) = (j ^^ i))
    (hpts : Nat.card {ψ // (N.lift hκ).chosenAt (sd false) 2 ψ = true} =
      Nat.card {ψ // (N.lift hκ).chosenAt (sd true) 2 ψ = true})
    (hF : N.IsExchangeSet (shadow fun r => sd false r || sd true r)) :
    Nat.card {φ // (N.exchange _ hF).point φ = true} = Nat.card {φ // N.point φ = true} := by
  classical
  set F := shadow fun r => sd false r || sd true r
  let Q : Bool → Set (CellFlag x) := fun i =>
    flagBelow '' {ψ | (N.lift hκ).chosenAt (sd i) 2 ψ = true}
  have hH : Nat.card {k : G // (N.lift hκ).traceSetoid (pt true) (translateRegion k (pt true))} =
      Nat.card {k : G // (N.lift hκ).traceSetoid (pt false) (translateRegion k (pt false))} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)
    rw [htwin, ← N.twin_translate hκ]
    refine ⟨fun h => ?_, (N.lift hκ).twin_traceSetoid⟩
    have h' := (N.lift hκ).twin_traceSetoid h
    rwa [(N.lift hκ).twin_twin (htr false),
      (N.lift hκ).twin_twin ((N.isTrace_translate hκ k (pt false)).2 (htr false))] at h'
  have hpos : 0 < Nat.card
      {k : G // (N.lift hκ).traceSetoid (pt false) (translateRegion k (pt false))} := by
    have hC : ((N.lift hκ).traceClass (pt false)).Finite :=
      ((hside false).finite.union ((hside false).finite.image fun r => (r.1, r.2 - 1))).subset
        fun r hr => by
      obtain ⟨φ, v⟩ := r
      have ht := ((N.lift hκ).isTrace_iff_of_traceSetoid hr).1 (htr false)
      have hne := ((hside false).jump φ v ht).2 hr
      cases h : sd false (φ, v)
      · exact Or.inr ⟨(φ, v + 1), (eq_true_of_ne_false fun e => hne (h.trans e.symm)), rfl⟩
      · exact Or.inl h
    have hfin : {k : G | (N.lift hκ).traceSetoid (pt false)
        (translateRegion k (pt false))}.Finite := by
      refine Set.Finite.of_finite_image (hC.subset ?_)
        (f := fun k => translateRegion k (pt false)) ?_
      · rintro _ ⟨k, hk, rfl⟩
        exact hk
      · intro a _ b _ h
        have h' := eq_one_of_translate_eq (k := b⁻¹ * a) (ψ := (pt false).1)
          (by rw [translate_mul, show translate a (pt false).1 = translate b (pt false).1 from
            congrArg Prod.fst h, translate_inv_translate])
        exact (inv_mul_eq_one.1 h').symm
    have : Finite {k : G // (N.lift hκ).traceSetoid (pt false) (translateRegion k (pt false))} :=
      hfin.to_subtype
    have : Nonempty
        {k : G // (N.lift hκ).traceSetoid (pt false) (translateRegion k (pt false))} :=
      ⟨⟨1, by rw [translateRegion_one]⟩⟩
    exact Nat.card_pos
  have hcard : Nat.card (Q false) = Nat.card (Q true) := by
    have a := card_chosenAt_eq_mul hκ hinf (hside false) (hno false)
    have b := card_chosenAt_eq_mul hκ hinf (hside true) (hno true)
    rw [hH, ← hpts, a] at b
    exact Nat.eq_of_mul_eq_mul_left hpos b
  have hQ : ∀ i φ, φ ∈ Q i ↔ F (φ, flagHeight N.point φ) = true ∧ N.point φ = (j ^^ i) := by
    intro i φ
    obtain ⟨ψ₀, rfl⟩ : ∃ ψ : CellFlag (liftCoordinates G x), flagBelow ψ = φ :=
      ⟨liftFlag φ 1, rfl⟩
    have hh : ∀ ψ : CellFlag (liftCoordinates G x), (N.lift hκ).chosenAt (sd i) 2 ψ =
        sd i (ψ, flagHeight N.point (flagBelow ψ)) := fun ψ => by
      unfold chosenAt
      rw [N.flagHeight_names_lift hκ]
      rfl
    constructor
    · rintro ⟨ψ, hψ, e⟩
      rw [Set.mem_ofPred_eq, hh, e] at hψ
      refine ⟨?_, (N.point_eq_odd _).trans (hpar i _ hψ)⟩
      rw [← e] at hψ ⊢
      exact (shadow_pair (sd := sd) (ψ, flagHeight N.point (flagBelow ψ))).2
        ⟨i, 1, by rwa [translateRegion_one]⟩
    · rintro ⟨hFφ, hname⟩
      obtain ⟨i', k, hk⟩ :=
        (shadow_pair (sd := sd) (ψ₀, flagHeight N.point (flagBelow ψ₀))).1 hFφ
      have e : N.point (flagBelow ψ₀) = (j ^^ i') := (N.point_eq_odd _).trans (hpar i' _ hk)
      obtain rfl : i = i' := Bool.xor_right_inj.1 (hname.symm.trans e)
      refine ⟨translate k ψ₀, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, hh]
      exact hk
  let A := {φ : CellFlag x | N.point φ = true ∧ F (φ, flagHeight N.point φ) = false}
  have hnew : {φ | (N.exchange F hF).point φ = true} = A ∪ Q j := by
    ext φ
    show (N.point φ ^^ F (φ, flagHeight N.point φ)) = true ↔ _
    rw [Set.mem_union, hQ]
    simp only [A, Set.mem_ofPred_eq]
    cases N.point φ <;> cases F (φ, flagHeight N.point φ) <;> simp
  have hold : {φ | N.point φ = true} = A ∪ Q (!j) := by
    ext φ
    show N.point φ = true ↔ _
    rw [Set.mem_union, hQ]
    simp only [A, Set.mem_ofPred_eq]
    cases N.point φ <;> cases F (φ, flagHeight N.point φ) <;> simp
  have hdisj : ∀ i, Disjoint A (Q i) := fun i => Set.disjoint_left.2 fun φ h h' => by
    rw [hQ] at h'
    exact Bool.noConfusion (h.2.symm.trans h'.1)
  show Nat.card {φ | (N.exchange F hF).point φ = true} = Nat.card {φ | N.point φ = true}
  rw [hnew, hold, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_union_eq (hdisj _),
    Set.ncard_union_eq (hdisj _)]
  simp only [Nat.card_coe_set_eq] at hcard
  cases j <;> simp only [Bool.not_false, Bool.not_true, hcard]

end Pair

variable [Finite τ]
  (hsurf : IsExactSurface (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)))
  (hsc : IsFlipSimplyConnected ![endPerm (liftCoordinates G x), sidePerm (liftCoordinates G x),
    (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)])
  (hinf : ∀ ψ : CellFlag (liftCoordinates G x),
    {ψ' | flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) ψ ψ'}.Infinite)
  (hexact : ∀ c : τ × G → Fin 4 → Fin 4 → ZMod 2,
    IsEdgeCocycle (liftGluing g κ hκ) c → IsExactCocycle (liftGluing g κ hκ) c)
  (hsame : ∀ p f f₂, (N.lift hκ).IsLeastSide p f → (N.lift hκ).HasNoInner f →
    (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass ((N.lift hκ).twin p)) f₂ →
      Nat.card {ψ // (N.lift hκ).chosenAt f 2 ψ = true} =
          Nat.card {ψ // (N.lift hκ).chosenAt f₂ 2 ψ = true} ∧
        ∀ j, f (traceSide p j) = f₂ (traceSide ((N.lift hκ).twin p) (!j)))
include hsurf hsc hinf hexact hsame

/-- **Same sides and a closed trace give a smaller defect** with as many named points. -/
theorem exists_exchange_of_same {p₀ : CellFlag (liftCoordinates G x) × ℕ}
    (hp₀ : (N.lift hκ).IsTrace p₀.1 p₀.2) (hfin : {q | (N.lift hκ).traceSetoid p₀ q}.Finite) :
    ∃ M : Naming g hx, M.defect < N.defect ∧
      Nat.card {φ // M.point φ = true} = Nat.card {φ // N.point φ = true} := by
  obtain ⟨p, f, f₂, hls, hin, hf₂, hin₂⟩ :=
    exists_leastPair (N := N.lift hκ) hsurf hsc hinf hexact hsame hp₀ hfin
  obtain ⟨hpts, hj⟩ := hsame p f f₂ hls hin hf₂
  obtain ⟨j, hj₀, -⟩ := hls.side.exists_chosen hls.isTrace (Setoid.refl' (N.lift hκ).traceSetoid p)
  let pt : Bool → CellFlag (liftCoordinates G x) × ℕ := fun i =>
    if i then (N.lift hκ).twin p else p
  let sd : Bool → CellFlag (liftCoordinates G x) × ℕ → Bool := fun i => if i then f₂ else f
  have htr : ∀ i, (N.lift hκ).IsTrace (pt i).1 (pt i).2 := fun i => by
    cases i
    exacts [hls.isTrace, (N.lift hκ).isTrace_twin hls.isTrace]
  have hside : ∀ i, (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass (pt i)) (sd i) := fun i => by
    cases i
    exacts [hls.side, hf₂]
  have hno : ∀ i, (N.lift hκ).HasNoInner (sd i) := fun i => by
    cases i
    exacts [hin, hin₂]
  have hpar : ∀ i r, sd i r = true → decide (r.2 % 2 = 1) = (j ^^ i) := fun i r hr => by
    cases i
    · rw [Bool.xor_false]
      exact odd_of_hasNoInner hinf hls.side hin hj₀ hr
    · rw [Bool.xor_true]
      exact odd_of_hasNoInner hinf hf₂ hin₂ ((hj j).symm.trans hj₀) hr
  have hF := isExchangeSet_shadow hκ hinf htr hside hno rfl
  refine ⟨N.exchange _ hF, ?_, card_point_exchange hκ hinf htr hside hno rfl hpar hpts hF⟩
  refine defect_exchange_lt hF ((N.isTrace_lift hκ p.1 p.2).1 hls.isTrace) ?_
  classical
  rw [chosenSides_shadow hκ hinf hside hno hls.isTrace, if_pos]
  exact ⟨false, 1, by rw [translateRegion_one]; exact Setoid.refl' _ _⟩

/-- **With least defect no trace of the lift closes up**, if least sides are on the sides of
their twins with as many points. -/
theorem infinite_traceSetoid_of_same (hc : IsCompatible x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1) {z : τ × Fin 10 → ℕ} (hz : N.IsSummand z)
    (hleast : ∀ (M : Naming g hx) (w : τ × Fin 10 → ℕ), M.IsSummand w →
      Nat.card (CellFlag w) = Nat.card (CellFlag z) → N.defect ≤ M.defect)
    {p : CellFlag (liftCoordinates G x) × ℕ} (hp : (N.lift hκ).IsTrace p.1 p.2) :
    {q | (N.lift hκ).traceSetoid p q}.Infinite := fun hfin => by
  obtain ⟨M, hlt, hcard⟩ := exists_exchange_of_same hκ hsurf hsc hinf hexact hsame hp hfin
  obtain ⟨w, -, hw, -⟩ := M.exists_isSummand hc hoct
  rw [show Nat.card {φ // M.point φ = true} = _ from hw.card_names 2,
    show Nat.card {φ // N.point φ = true} = _ from hz.card_names 2] at hcard
  exact absurd (hleast M w hw hcard) (not_le.2 hlt)

end Lift

end NormalSurfaces.Haken.Naming
