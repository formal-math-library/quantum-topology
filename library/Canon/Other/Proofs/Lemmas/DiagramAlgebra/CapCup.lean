import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PlanarMatching

/-!
# Caps, cups and the shape of planar matchings

A planar matching of `n` to `n` points other than the identity has a cap joining neighbouring
bottom points, and such a cap can be cut off. This gives the factorisation of planar matchings
into cap-cup diagrams and the relations among these diagrams.
-/

namespace Canon.PlanarMatching

open Function Sum Relation

variable {n m k : ℕ}

/-- A stack has exactly one loop if a nonempty connected set `S` of middle points is closed
under the two families of arcs and all other middle points reach the outer boundary. -/
theorem loopCount_eq_one {D₁ : PlanarMatching n m} {D₂ : PlanarMatching m k} (S : Set (Fin m))
    {a : Fin m} (ha : a ∈ S)
    (hconn : ∀ b ∈ S, (stackSetoid D₁ D₂).r (inr (inl a)) (inr (inl b)))
    (hlow : ∀ b ∈ S, ∃ c ∈ S, D₁.partner (inr b) = inr c)
    (hupp : ∀ b ∈ S, ∃ c ∈ S, D₂.partner (inl b) = inl c)
    (hrest : ∀ b ∉ S, ∃ x, (stackSetoid D₁ D₂).r (inr (inl b)) (outer x)) :
    loopCount D₁ D₂ = 1 := by
  let P : Fin n ⊕ (Fin m ⊕ Fin k) → Prop := fun v => ∃ b ∈ S, v = inr (inl b)
  have hstep : ∀ v, P v → P (D₁.lowerStep v) ∧ P (D₂.upperStep v) := by
    rintro v ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hc'⟩ := hlow b hb
    obtain ⟨d, hd, hd'⟩ := hupp b hb
    exact ⟨⟨c, hc, by simp [lowerStep, hc']⟩, ⟨d, hd, by simp [upperStep, hd']⟩⟩
  have hP : ∀ u v, (stackSetoid D₁ D₂).r u v → (P u ↔ P v) := fun u v h => by
    refine (Setoid.eqvGen_le (s := Setoid.ker P) ?_ h : P u = P v) ▸ Iff.rfl
    rintro x y (rfl | rfl) <;> refine propext ⟨fun hx => ?_, fun hy => ?_⟩
    · exact (hstep x hx).1
    · simpa [D₁.lowerStep_involutive x] using (hstep _ hy).1
    · exact (hstep x hx).2
    · simpa [D₂.upperStep_involutive x] using (hstep _ hy).2
  rw [loopCount, Nat.card_eq_one_iff_exists]
  refine ⟨⟨Quotient.mk _ (inr (inl a)), fun x hx => ?_⟩, fun ⟨c, hc⟩ => Subtype.ext ?_⟩
  · obtain ⟨b, -, hb⟩ := (hP _ _ (Quotient.exact hx)).2 ⟨a, ha, rfl⟩
    rcases x with x | x <;> simp [outer] at hb
  · obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    rcases v with i | j | t
    · exact absurd rfl (hc (inl i))
    · by_cases hj : j ∈ S
      · exact Quotient.sound (Setoid.symm' _ (hconn j hj))
      · obtain ⟨x, hx⟩ := hrest j hj
        exact absurd (Quotient.sound (Setoid.symm' _ hx)) (hc x)
    · exact absurd rfl (hc (inr t))

/-- The chord through a boundary point between two ends of a chord ends between them. -/
theorem boundaryPosition_partner_mem (D : PlanarMatching n m) {x y : Fin n ⊕ Fin m}
    (h₁ : boundaryPosition x < boundaryPosition y)
    (h₂ : boundaryPosition y < boundaryPosition (D.partner x)) :
    boundaryPosition x < boundaryPosition (D.partner y) ∧
      boundaryPosition (D.partner y) < boundaryPosition (D.partner x) := by
  have hn := D.noncrossing x y
  have hn' := D.noncrossing (D.partner y) x
  have e₁ : boundaryPosition (D.partner y) ≠ boundaryPosition (D.partner x) := fun e => by
    rw [D.partner_involutive.injective (boundaryPosition_injective e)] at h₁
    omega
  have e₂ : boundaryPosition (D.partner y) ≠ boundaryPosition x := fun e => by
    have := congrArg D.partner (boundaryPosition_injective e)
    rw [partner_partner] at this
    rw [this] at h₂
    omega
  simp only [partner_partner] at hn'
  omega

/-- If some arc has both ends at the bottom, then some arc joins neighbouring bottom points. -/
theorem exists_adjacent_of_partner_eq_inl (D : PlanarMatching n m) {a b : Fin n}
    (h : D.partner (inl a) = inl b) :
    ∃ i i' : Fin n, (i' : ℕ) = i + 1 ∧ D.partner (inl i) = inl i' := by
  suffices H : ∀ d, ∀ a b : Fin n, D.partner (inl a) = inl b → (a : ℕ) < b → (b : ℕ) - a = d →
      ∃ i i' : Fin n, (i' : ℕ) = i + 1 ∧ D.partner (inl i) = inl i' by
    rcases lt_trichotomy (a : ℕ) b with hlt | heq | hgt
    · exact H _ a b h hlt rfl
    · exact absurd h (by rw [Fin.ext heq]; exact D.partner_ne _)
    · exact H _ b a (by rw [← h, partner_partner]) hgt rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h hlt hd
    by_cases hb : (b : ℕ) = a + 1
    · exact ⟨a, b, hb, h⟩
    have hab := boundaryPosition_partner_mem D (x := inl a) (y := inl ⟨a + 1, by omega⟩)
      (by simp) (by simp [h]; omega)
    rcases hc : D.partner (inl ⟨a + 1, by omega⟩) with c | c
    · rw [hc, h] at hab
      simp only [boundaryPosition_inl] at hab
      have hne : (c : ℕ) ≠ a + 1 := fun e => D.partner_ne (inl ⟨a + 1, by omega⟩) <| by
        rw [hc]
        exact congrArg inl (Fin.ext e)
      exact ih (c - (a + 1)) (by omega) ⟨a + 1, by omega⟩ c hc
        (by simp only; omega) rfl
    · rw [hc, h] at hab
      simp at hab
      omega

/-- A matching without an arc between neighbouring bottom points sends the bottom points to the
top in increasing order. -/
theorem exists_strictMono_of_no_adjacent (D : PlanarMatching n m)
    (h : ¬∃ i i' : Fin n, (i' : ℕ) = i + 1 ∧ D.partner (inl i) = inl i') :
    ∃ f : Fin n → Fin m, StrictMono f ∧ ∀ i, D.partner (inl i) = inr (f i) := by
  have hf : ∀ i, ∃ j, D.partner (inl i) = inr j := fun i => by
    rcases hi : D.partner (inl i) with j | j
    · exact absurd (exists_adjacent_of_partner_eq_inl D hi) h
    · exact ⟨j, rfl⟩
  choose f hf using hf
  refine ⟨f, fun i i' hii => ?_, hf⟩
  have hij : (i : ℕ) < i' := hii
  have := boundaryPosition_partner_mem D (x := inl i) (y := inl i') hij (by simp [hf]; omega)
  simp [hf] at this
  have h₁ := (f i).isLt
  have h₂ := (f i').isLt
  exact Fin.lt_def.2 (by omega)

theorem exists_adjacent_of_lt (D : PlanarMatching n m) (h : m < n) :
    ∃ i i' : Fin n, (i' : ℕ) = i + 1 ∧ D.partner (inl i) = inl i' := by
  by_contra hc
  obtain ⟨f, hf, -⟩ := exists_strictMono_of_no_adjacent D hc
  exact absurd (Fintype.card_le_of_injective f hf.injective) (by simpa using h)

/-- A matching of `n` to `n` points other than the identity has an arc between neighbouring
bottom points. -/
theorem exists_adjacent_of_ne_id (D : PlanarMatching n n) (h : D ≠ PlanarMatching.id n) :
    ∃ i i' : Fin n, (i' : ℕ) = i + 1 ∧ D.partner (inl i) = inl i' := by
  by_contra hc
  obtain ⟨f, hf, hfD⟩ := exists_strictMono_of_no_adjacent D hc
  obtain rfl : f = _root_.id := hf.range_inj strictMono_id |>.1 <| by
    rw [Set.range_id]
    exact (Finite.injective_iff_surjective.1 hf.injective).range_eq
  refine h (PlanarMatching.ext (funext fun x => ?_))
  rcases x with i | j
  · exact hfD i
  · exact (congrArg D.partner (hfD j).symm).trans (D.partner_partner _)

/-- The same, with the arc at the top. -/
theorem exists_adjacent_top_of_ne_id (D : PlanarMatching n n) (h : D ≠ PlanarMatching.id n) :
    ∃ i i' : Fin n, (i' : ℕ) = i + 1 ∧ D.partner (inr i) = inr i' := by
  obtain ⟨i, i', hi, hD⟩ := exists_adjacent_of_ne_id D.reflect fun e => h <| by
    rw [← reflect_reflect D, e, reflect_id]
  refine ⟨i, i', hi, ?_⟩
  have := congrArg Sum.swap hD
  simpa using this

section InsertCap

/-- The points `i`, `i + 1` and, in order, the other points of a line of `n + 2` points. -/
def skipEquiv (i : Fin (n + 1)) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) where
  toFun := Sum.elim (fun s => ⟨i + s, by omega⟩)
    fun j => if (j : ℕ) < i then ⟨j, by omega⟩ else ⟨j + 2, by omega⟩
  invFun b :=
    if h : (b : ℕ) < i then inr ⟨b, by omega⟩
    else if h' : (b : ℕ) < i + 2 then inl ⟨b - i, by omega⟩ else inr ⟨b - 2, by omega⟩
  left_inv := by
    rintro (s | j) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;>
      (try split_ifs) <;> first
        | (exfalso; (try dsimp only at *); omega)
        | (simp only [inl.injEq, inr.injEq, Fin.ext_iff]; omega)
        | rfl
  right_inv b := by
    dsimp only
    split_ifs with h h' <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      (try split_ifs) <;> first
        | (exfalso; omega)
        | (simp only [Fin.ext_iff]; omega)
        | rfl

@[simp] theorem skipEquiv_inl (i : Fin (n + 1)) (s : Fin 2) :
    (skipEquiv i (inl s) : ℕ) = i + s := rfl

@[simp] theorem skipEquiv_inr (i : Fin (n + 1)) (j : Fin n) :
    (skipEquiv i (inr j) : ℕ) = if (j : ℕ) < i then (j : ℕ) else j + 2 := by
  simp only [skipEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
  split_ifs <;> rfl

/-- The boundary points after a new cap has been put at the bottom positions `i`, `i + 1`. -/
def insertCapEquiv (i : Fin (n + 1)) : Fin 2 ⊕ (Fin n ⊕ Fin m) ≃ Fin (n + 2) ⊕ Fin m :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (skipEquiv i) (Equiv.refl _))

/-- The matching obtained from `D` by inserting a cap at the bottom positions `i`, `i + 1`. -/
def insertCap (i : Fin (n + 1)) (D : PlanarMatching n m) : PlanarMatching (n + 2) m where
  partner := insertCapEquiv i ∘ Sum.map Fin.rev D.partner ∘ (insertCapEquiv i).symm
  partner_involutive x := by
    simp [Sum.map_map, D.partner_involutive.comp_self, Fin.rev_involutive.comp_self]
  partner_ne x h := by
    obtain ⟨z, rfl⟩ := (insertCapEquiv (m := m) i).surjective x
    simp only [comp_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] at h
    rcases z with z | z
    · revert h
      fin_cases z <;> simp
    · exact D.partner_ne z (inr_injective h)
  noncrossing x y := by
    obtain ⟨z, rfl⟩ := (insertCapEquiv (m := m) i).surjective x
    obtain ⟨w, rfl⟩ := (insertCapEquiv (m := m) i).surjective y
    have hl : ∀ s, boundaryPosition (insertCapEquiv (m := m) i (inl s)) = i + s := fun _ => rfl
    have hr : ∀ v : Fin n ⊕ Fin m, boundaryPosition (insertCapEquiv i (inr v)) =
        if boundaryPosition v < i then boundaryPosition v else boundaryPosition v + 2 := by
      rintro (j | j)
      · exact skipEquiv_inr i j
      · change n + 2 + (m - 1 - (j : ℕ)) =
          if n + (m - 1 - (j : ℕ)) < i then _ else n + (m - 1 - (j : ℕ)) + 2
        rw [if_neg (by omega)]
        omega
    simp only [comp_apply, Equiv.symm_apply_apply]
    rcases z with a | a <;> rcases w with b | b <;>
      simp only [Sum.map_inl, Sum.map_inr, hl, hr, Fin.val_rev]
    · omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · have := D.noncrossing a b
      split_ifs <;> omega

/-- The cap at the positions `i`, `i + 1` with `n` further vertical strands. -/
def capAt (i : Fin (n + 1)) : PlanarMatching (n + 2) n := insertCap i (PlanarMatching.id n)

/-- The cup at the positions `i`, `i + 1` with `n` further vertical strands. -/
def cupAt (i : Fin (n + 1)) : PlanarMatching n (n + 2) := (capAt i).reflect

@[simp] theorem insertCap_partner (i : Fin (n + 1)) (D : PlanarMatching n m)
    (z : Fin 2 ⊕ (Fin n ⊕ Fin m)) : (insertCap i D).partner (insertCapEquiv i z) =
      insertCapEquiv i (z.map Fin.rev D.partner) := by
  simp [insertCap]

theorem insertCap_partner_inl (i : Fin (n + 1)) (D : PlanarMatching n m) (s : Fin 2) :
    (insertCap i D).partner (inl (skipEquiv i (inl s))) = inl (skipEquiv i (inl s.rev)) :=
  insertCap_partner i D (inl s)

theorem capAt_partner_inr (i : Fin (n + 1)) (j : Fin n) :
    (capAt i).partner (inr j) = inl (skipEquiv i (inr j)) :=
  insertCap_partner i (PlanarMatching.id n) (inr (inr j))

theorem capAt_partner_skip (i : Fin (n + 1)) (j : Fin n) :
    (capAt i).partner (inl (skipEquiv i (inr j))) = inr j :=
  insertCap_partner i (PlanarMatching.id n) (inr (inl j))

theorem cupAt_partner_inl (i : Fin (n + 1)) (j : Fin n) :
    (cupAt i).partner (inl j) = inr (skipEquiv i (inr j)) := by
  simp [cupAt, capAt_partner_inr]

theorem cupAt_partner_inr (i : Fin (n + 1)) (s : Fin 2) :
    (cupAt i).partner (inr (skipEquiv i (inl s))) = inr (skipEquiv i (inl s.rev)) := by
  simp [cupAt, capAt, insertCap_partner_inl]

/-- A matching with an arc between the neighbouring bottom points `i`, `i + 1` is obtained by
inserting a cap. -/
theorem exists_eq_insertCap (D : PlanarMatching (n + 2) m) (i : Fin (n + 1))
    (h : D.partner (inl i.castSucc) = inl i.succ) : ∃ D', D = insertCap i D' := by
  have h0 : skipEquiv i (inl 0) = i.castSucc := Fin.ext (by simp)
  have h1 : skipEquiv i (inl 1) = i.succ := Fin.ext (by simp)
  let q : Fin 2 ⊕ (Fin n ⊕ Fin m) → Fin 2 ⊕ (Fin n ⊕ Fin m) :=
    (insertCapEquiv i).symm ∘ D.partner ∘ insertCapEquiv i
  have hqi : Involutive q := fun z => by simp [q]
  have hq : ∀ s, q (inl s) = inl s.rev := by
    intro s
    change (insertCapEquiv i).symm (D.partner (inl (skipEquiv i (inl s)))) = _
    rw [Equiv.symm_apply_eq]
    fin_cases s <;> change D.partner (inl (skipEquiv i (inl _))) = inl (skipEquiv i (inl _))
    · simp only [h0, Fin.zero_eta]
      rw [h, ← h1]
      rfl
    · simp only [h1, Fin.mk_one]
      rw [← h, partner_partner, ← h0]
      rfl
  have hr : ∀ v, ∃ w, q (inr v) = inr w := by
    intro v
    rcases hv : q (inr v) with s | w
    · have := congrArg q hv
      rw [hqi, hq] at this
      exact absurd this inr_ne_inl
    · exact ⟨w, rfl⟩
  choose p hp using hr
  have hpos : ∀ v : Fin n ⊕ Fin m, boundaryPosition (insertCapEquiv i (inr v)) =
      if boundaryPosition v < i then boundaryPosition v else boundaryPosition v + 2 := by
    rintro (j | j)
    · exact skipEquiv_inr i j
    · change n + 2 + (m - 1 - (j : ℕ)) =
        if n + (m - 1 - (j : ℕ)) < i then _ else n + (m - 1 - (j : ℕ)) + 2
      rw [if_neg (by omega)]
      omega
  have hD : ∀ v, D.partner (insertCapEquiv i (inr v)) = insertCapEquiv i (inr (p v)) := fun v =>
    (Equiv.symm_apply_eq _).1 (hp v)
  refine ⟨⟨p, fun v => inr_injective (α := Fin 2) ?_, fun v e => ?_, fun v w => ?_⟩,
    PlanarMatching.ext (funext fun x => ?_)⟩
  · rw [← hp, ← hp, hqi]
  · exact D.partner_ne (insertCapEquiv i (inr v)) (by rw [hD, e])
  · have := D.noncrossing (insertCapEquiv i (inr v)) (insertCapEquiv i (inr w))
    simp only [hD, hpos] at this
    split_ifs at this <;> omega
  · obtain ⟨z, rfl⟩ := (insertCapEquiv i).surjective x
    rw [insertCap_partner, ← Equiv.symm_apply_eq]
    rcases z with s | v
    exacts [hq s, hp v]

/-- Inserting a cap is stacking on a cap, and no loop arises. -/
theorem capAt_comp (i : Fin (n + 1)) (D : PlanarMatching n m) :
    (capAt i).comp D = insertCap i D ∧ loopCount (capAt i) D = 0 := by
  have hmid : ∀ j : Fin n, (stackSetoid (capAt i) D).r (inr (inl j))
      (outer (inl (skipEquiv i (inr j)))) := fun j => by
    have := stackSetoid_rel_lower (capAt i) D (inr j)
    rwa [capAt_partner_inr] at this
  refine ⟨comp_eq_of_forall fun x => ?_, loopCount_eq_zero fun j => ⟨_, hmid j⟩⟩
  obtain ⟨z, rfl⟩ := (insertCapEquiv i).surjective x
  rw [insertCap_partner]
  have hout : ∀ v : Fin n ⊕ Fin m,
      (stackSetoid (capAt i) D).r (inr v) (outer (insertCapEquiv i (inr v))) := by
    rintro (j | j)
    exacts [hmid j, .refl _]
  rcases z with s | v
  · have := stackSetoid_rel_lower (capAt i) D (inl (skipEquiv i (inl s)))
    rwa [capAt, insertCap_partner_inl] at this
  · exact .trans _ _ _ (.symm _ _ (hout v)) (.trans _ _ _ (stackSetoid_rel_upper _ _ v) (hout _))

/-- A cup under a cap at the same place closes one loop. -/
theorem cupAt_comp_capAt_self (i : Fin (n + 1)) :
    (cupAt i).comp (capAt i) = PlanarMatching.id n ∧ loopCount (cupAt i) (capAt i) = 1 := by
  set r := (stackSetoid (cupAt i) (capAt i)).r
  have h₁ : ∀ j : Fin n, r (inl j) (inr (inl (skipEquiv i (inr j)))) := fun j => by
    have := stackSetoid_rel_lower (cupAt i) (capAt i) (inl j)
    rwa [cupAt_partner_inl] at this
  have h₂ : ∀ j : Fin n, r (inr (inl (skipEquiv i (inr j)))) (inr (inr j)) := fun j => by
    have := stackSetoid_rel_upper (cupAt i) (capAt i) (inl (skipEquiv i (inr j)))
    rwa [capAt_partner_skip] at this
  refine ⟨comp_eq_of_forall fun x => ?_,
    loopCount_eq_one (Set.range (skipEquiv i ∘ inl)) ⟨0, rfl⟩ ?_ ?_ ?_ ?_⟩
  · rcases x with j | j
    · exact .trans _ _ _ (h₁ j) (h₂ j)
    · exact .symm _ _ (.trans _ _ _ (h₁ j) (h₂ j))
  · rintro _ ⟨s, rfl⟩
    fin_cases s
    · exact .refl _
    · have := stackSetoid_rel_lower (cupAt i) (capAt i) (inr (skipEquiv i (inl 0)))
      rwa [cupAt_partner_inr] at this
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨s.rev, rfl⟩, cupAt_partner_inr i s⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨s.rev, rfl⟩, insertCap_partner_inl i _ s⟩
  · intro b hb
    obtain ⟨s | j, rfl⟩ := (skipEquiv i).surjective b
    · exact absurd ⟨s, rfl⟩ hb
    · exact ⟨inr j, h₂ j⟩

/-- A cup under a cap one place to the right straightens without a loop. -/
theorem cupAt_comp_capAt_succ {i j : Fin (n + 1)} (h : (j : ℕ) = i + 1) :
    (cupAt i).comp (capAt j) = PlanarMatching.id n ∧ loopCount (cupAt i) (capAt j) = 0 := by
  set r := (stackSetoid (cupAt i) (capAt j)).r
  have h₁ : ∀ t : Fin n, r (inl t) (inr (inl (skipEquiv i (inr t)))) := fun t => by
    have := stackSetoid_rel_lower (cupAt i) (capAt j) (inl t)
    rwa [cupAt_partner_inl] at this
  have h₂ : ∀ t : Fin n, r (inr (inl (skipEquiv j (inr t)))) (inr (inr t)) := fun t => by
    have := stackSetoid_rel_upper (cupAt i) (capAt j) (inl (skipEquiv j (inr t)))
    rwa [capAt_partner_skip] at this
  have hl : r (inr (inl (skipEquiv i (inl 0)))) (inr (inl (skipEquiv i (inl 1)))) := by
    have := stackSetoid_rel_lower (cupAt i) (capAt j) (inr (skipEquiv i (inl 0)))
    rwa [cupAt_partner_inr] at this
  have hu : r (inr (inl (skipEquiv j (inl 0)))) (inr (inl (skipEquiv j (inl 1)))) := by
    have := stackSetoid_rel_upper (cupAt i) (capAt j) (inl (skipEquiv j (inl 0)))
    rwa [capAt, insertCap_partner_inl] at this
  have hzig : r (inr (inl (skipEquiv i (inl 0)))) (inr (inl (skipEquiv j (inl 1)))) := by
    have e : skipEquiv i (inl 1) = skipEquiv j (inl 0) := Fin.ext (by simp; omega)
    exact .trans _ _ _ hl (e ▸ hu)
  have hmid : ∀ t : Fin n,
      r (inr (inl (skipEquiv i (inr t)))) (inr (inl (skipEquiv j (inr t)))) := by
    intro t
    by_cases ht : (t : ℕ) = i
    · have e₁ : skipEquiv i (inr t) = skipEquiv j (inl 1) :=
        Fin.ext (by simp; split_ifs <;> omega)
      have e₂ : skipEquiv j (inr t) = skipEquiv i (inl 0) :=
        Fin.ext (by simp; split_ifs <;> omega)
      rw [e₁, e₂]
      exact .symm _ _ hzig
    · have e : skipEquiv i (inr t) = skipEquiv j (inr t) :=
        Fin.ext (by simp only [skipEquiv_inr]; split_ifs <;> omega)
      rw [e]
  refine ⟨comp_eq_of_forall fun x => ?_, loopCount_eq_zero fun b => ?_⟩
  · rcases x with t | t
    · exact .trans _ _ _ (h₁ t) (.trans _ _ _ (hmid t) (h₂ t))
    · exact .symm _ _ (.trans _ _ _ (h₁ t) (.trans _ _ _ (hmid t) (h₂ t)))
  · obtain ⟨s | t, rfl⟩ := (skipEquiv j).surjective b
    · have hi : (i : ℕ) < n := by omega
      refine ⟨inr ⟨i, hi⟩, .trans _ _ _ ?_ (h₂ ⟨i, hi⟩)⟩
      have e₂ : skipEquiv j (inr ⟨i, hi⟩) = skipEquiv i (inl 0) := Fin.ext (by simp; omega)
      rw [e₂]
      fin_cases s
      · exact .trans _ _ _ hu (.symm _ _ hzig)
      · exact .symm _ _ hzig
    · exact ⟨inr t, h₂ t⟩

/-- A cup under a cap one place to the left straightens without a loop. -/
theorem cupAt_comp_capAt_pred {i j : Fin (n + 1)} (h : (i : ℕ) = j + 1) :
    (cupAt i).comp (capAt j) = PlanarMatching.id n ∧ loopCount (cupAt i) (capAt j) = 0 := by
  have h' := cupAt_comp_capAt_succ h
  constructor
  · have := congrArg reflect h'.1
    rwa [reflect_comp, cupAt, reflect_reflect, reflect_id] at this
  · rw [← h'.2, ← loopCount_reflect (cupAt j)]
    simp [cupAt]

end InsertCap

@[simp] theorem capCup_reflect (i : Fin (n - 1)) : (capCup i).reflect = capCup i := by
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with j | j <;> simp only [reflect_partner, Sum.swap_inl, Sum.swap_inr,
    capCup, capCupPartner, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> rfl

theorem capCup_partner_of_ne (i : Fin (n - 1)) (a : Fin n) (h₁ : (a : ℕ) ≠ i)
    (h₂ : (a : ℕ) ≠ i + 1) :
    (capCup i).partner (inl a) = inr a ∧ (capCup i).partner (inr a) = inl a := by
  simp [capCup, capCupPartner, Fin.ext_iff, h₁, h₂]

theorem capCup_partner_fst (i : Fin (n - 1)) (a : Fin n) (h : (a : ℕ) = i) :
    (capCup i).partner (inl a) = inl ⟨i + 1, by omega⟩ ∧
      (capCup i).partner (inr a) = inr ⟨i + 1, by omega⟩ := by
  simp [capCup, capCupPartner, Fin.ext_iff, h, Equiv.swap_apply_def]

theorem capCup_partner_snd (i : Fin (n - 1)) (a : Fin n) (h : (a : ℕ) = i + 1) :
    (capCup i).partner (inl a) = inl ⟨i, by omega⟩ ∧
      (capCup i).partner (inr a) = inr ⟨i, by omega⟩ := by
  simp [capCup, capCupPartner, Fin.ext_iff, h, Equiv.swap_apply_def]

/-- The cap-cup diagram is a cap followed by a cup, without loop. -/
theorem capAt_comp_cupAt (i : Fin (n + 1)) :
    (capAt i).comp (cupAt i) = capCup (n := n + 2) i ∧ loopCount (capAt i) (cupAt i) = 0 := by
  refine ⟨(capAt_comp i _).1.trans (PlanarMatching.ext (funext fun x => ?_)), (capAt_comp i _).2⟩
  obtain ⟨z, rfl⟩ := (insertCapEquiv i).surjective x
  rw [insertCap_partner]
  have hlt : ∀ j : Fin n,
      (skipEquiv i (inr j) : ℕ) ≠ i ∧ (skipEquiv i (inr j) : ℕ) ≠ i + 1 := fun j => by
    simp only [skipEquiv_inr]
    split_ifs <;> omega
  rcases z with s | j | b
  · fin_cases s
    · refine Eq.trans ?_ (capCup_partner_fst (n := n + 2) i _ (by simp)).1.symm
      exact congrArg inl (Fin.ext (by simp))
    · refine Eq.trans ?_ (capCup_partner_snd (n := n + 2) i _ (by simp)).1.symm
      exact congrArg inl (Fin.ext (by simp))
  · refine Eq.trans ?_ (capCup_partner_of_ne (n := n + 2) i _ (hlt j).1 (hlt j).2).1.symm
    rw [Sum.map_inr, cupAt_partner_inl]
    rfl
  · obtain ⟨s | j, rfl⟩ := (skipEquiv i).surjective b
    · rw [Sum.map_inr, cupAt_partner_inr]
      fin_cases s
      · refine Eq.trans ?_ (capCup_partner_fst (n := n + 2) i _ (by simp)).2.symm
        exact congrArg inr (Fin.ext (by simp))
      · refine Eq.trans ?_ (capCup_partner_snd (n := n + 2) i _ (by simp)).2.symm
        exact congrArg inr (Fin.ext (by simp))
    · refine Eq.trans ?_ (capCup_partner_of_ne (n := n + 2) i _ (hlt j).1 (hlt j).2).2.symm
      rw [Sum.map_inr, ← cupAt_partner_inl, partner_partner]
      rfl

/-- Matchings of `0` extra points: juxtaposition with the empty diagram changes nothing. -/
theorem tensor_id_zero (D : PlanarMatching n m) : D.tensor (PlanarMatching.id 0) = D := by
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (tensorEquiv n m 0 0).surjective x
  rw [tensor_partner]
  rcases z with v | (v | v)
  · have : ∀ u, tensorEquiv n m 0 0 (inl u) = u := by rintro (u | u) <;> rfl
    rw [Sum.map_inl, this, this]
  · exact v.elim0
  · exact v.elim0

/-- The rightmost cup is juxtaposition with a cup. -/
theorem id_tensor_cup : (PlanarMatching.id n).tensor cup = cupAt (Fin.last n) := by
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (tensorEquiv n n 0 2).surjective x
  rw [tensor_partner]
  have hl : ∀ s : Fin 2, (Fin.natAdd n s : Fin (n + 2)) = skipEquiv (Fin.last n) (inl s) :=
    fun s => Fin.ext (by simp)
  have hr : ∀ j : Fin n, Fin.castAdd 2 j = skipEquiv (Fin.last n) (inr j) :=
    fun j => Fin.ext (by simp)
  rcases z with (j | j) | (v | s)
  · refine Eq.trans ?_ (cupAt_partner_inl (Fin.last n) j).symm
    exact congrArg inr (hr j)
  · change inl j = (cupAt (Fin.last n)).partner (inr (Fin.castAdd 2 j))
    rw [hr, ← cupAt_partner_inl, partner_partner]
  · exact v.elim0
  · change inr (Fin.natAdd n s.rev) = (cupAt (Fin.last n)).partner (inr (Fin.natAdd n s))
    rw [hl, hl, cupAt_partner_inr]

/-- A cup on new rightmost points may be moved below any diagram. -/
theorem comp_cupAt_last (D : PlanarMatching n n) :
    D.comp (cupAt (Fin.last n)) = (cupAt (Fin.last n)).comp (D.tensor (PlanarMatching.id 2)) ∧
      loopCount D (cupAt (Fin.last n)) = 0 ∧
        loopCount (cupAt (Fin.last n)) (D.tensor (PlanarMatching.id 2)) = 0 := by
  rw [← id_tensor_cup]
  have h₁ := tensor_comp D (PlanarMatching.id n) (PlanarMatching.id 0) cup
  have h₂ := tensor_comp (PlanarMatching.id n) D cup (PlanarMatching.id 2)
  have l₁ := loopCount_tensor D (PlanarMatching.id n) (PlanarMatching.id 0) cup
  have l₂ := loopCount_tensor (PlanarMatching.id n) D cup (PlanarMatching.id 2)
  simp only [tensor_id_zero, comp_id, id_comp, loopCount_id_left, loopCount_id_right,
    add_zero] at h₁ h₂ l₁ l₂
  exact ⟨h₁.trans h₂.symm, l₁, l₂⟩

/-- A cap-cup diagram of the left factor, next to vertical strands. -/
theorem capCup_tensor_id {m : ℕ} (i : Fin (n - 1)) :
    (capCup i).tensor (PlanarMatching.id m) = capCup (n := n + m) ⟨i, by omega⟩ := by
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (tensorEquiv n n m m).surjective x
  rw [tensor_partner]
  have hi := i.isLt
  rcases z with (j | j) | (j | j) <;>
    simp only [capCup, capCupPartner, tensorEquiv, Equiv.trans_apply, Equiv.sumSumSumComm_apply,
      Sum.map_inl, Sum.map_inr, id_partner, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl,
      Sum.elim_inr] <;>
    (try split_ifs) <;>
    simp [finSumFinEquiv, Fin.ext_iff, Equiv.swap_apply_def] at * <;>
    (try split_ifs) <;>
    simp_all <;> omega

/-- A cap-cup diagram of the right factor, next to vertical strands. -/
theorem id_tensor_capCup {m : ℕ} (i : Fin (m - 1)) :
    (PlanarMatching.id n).tensor (capCup i) = capCup (n := n + m) ⟨n + i, by omega⟩ := by
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (tensorEquiv n n m m).surjective x
  rw [tensor_partner]
  have hi := i.isLt
  rcases z with (j | j) | (j | j) <;>
    simp only [capCup, capCupPartner, tensorEquiv, Equiv.trans_apply, Equiv.sumSumSumComm_apply,
      Sum.map_inl, Sum.map_inr, id_partner, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl,
      Sum.elim_inr] <;>
    (try split_ifs) <;>
    simp [finSumFinEquiv, Fin.ext_iff, Equiv.swap_apply_def] at * <;>
    (try split_ifs) <;>
    simp_all <;> omega

section Commute

variable {i j : Fin (n - 1)}

theorem capCup_rel (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (a : Fin n) :
    (stackSetoid (capCup i) (capCup j)).r (inl a)
      (outer (if (a : ℕ) = i then inl ⟨i + 1, by omega⟩ else if (a : ℕ) = i + 1 then
        inl ⟨i, by omega⟩ else if (a : ℕ) = j then inl ⟨j + 1, by omega⟩ else if
        (a : ℕ) = j + 1 then
        inl ⟨j, by omega⟩ else inr a)) := by
  have hi := i.isLt
  have hj := j.isLt
  have low : ∀ b : Fin n, (stackSetoid (capCup i) (capCup j)).r (inl b)
      (Sum.map id inl ((capCup i).partner (inl b))) :=
    fun b => stackSetoid_rel_lower (capCup i) (capCup j) (inl b)
  have upp : ∀ b : Fin n, (stackSetoid (capCup i) (capCup j)).r (inr (inl b))
      (inr ((capCup j).partner (inl b))) :=
    fun b => stackSetoid_rel_upper (capCup i) (capCup j) (inl b)
  have straight : ∀ b : Fin n, (b : ℕ) ≠ i → (b : ℕ) ≠ i + 1 →
      (stackSetoid (capCup i) (capCup j)).r (inl b) (inr (inl b)) := by
    intro b h₁ h₂
    have := low b
    rwa [(capCup_partner_of_ne i b h₁ h₂).1] at this
  split_ifs with h₁ h₂ h₃ h₄
  · have := low a
    rwa [(capCup_partner_fst i a h₁).1] at this
  · have := low a
    rwa [(capCup_partner_snd i a h₂).1] at this
  · refine .trans _ _ _ (straight a h₁ h₂) (.trans _ _ _ ?_
      (.symm _ _ (straight ⟨j + 1, by omega⟩ (by simp; omega) (by simp; omega))))
    have := upp a
    rwa [(capCup_partner_fst j a h₃).1] at this
  · refine .trans _ _ _ (straight a h₁ h₂) (.trans _ _ _ ?_
      (.symm _ _ (straight ⟨j, by omega⟩ (by simp; omega) (by simp; omega))))
    have := upp a
    rwa [(capCup_partner_snd j a h₄).1] at this
  · refine .trans _ _ _ (straight a h₁ h₂) ?_
    have := upp a
    rwa [(capCup_partner_of_ne j a h₃ h₄).1] at this

theorem capCup_comp_partner_inl (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (a : Fin n) :
    ((capCup i).comp (capCup j)).partner (inl a) =
      if (a : ℕ) = i then inl ⟨i + 1, by omega⟩ else if (a : ℕ) = i + 1 then
        inl ⟨i, by omega⟩ else if (a : ℕ) = j then inl ⟨j + 1, by omega⟩ else if
        (a : ℕ) = j + 1 then
        inl ⟨j, by omega⟩ else inr a := by
  refine (stackPartner_eq_iff _ _).2 ⟨?_, capCup_rel h a⟩
  split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- Distant cap-cup diagrams commute. -/
theorem capCup_comm (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (capCup i).comp (capCup j) = (capCup j).comp (capCup i) := by
  have key : ∀ a, ((capCup i).comp (capCup j)).partner (inl a) =
      ((capCup j).comp (capCup i)).partner (inl a) := fun a => by
    rw [capCup_comp_partner_inl h, capCup_comp_partner_inl h.symm]
    split_ifs <;> first | rfl | omega
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with a | a
  · exact key a
  · have e : ∀ p q : Fin (n - 1), ((capCup p).comp (capCup q)).partner (inr a) =
        (((capCup q).comp (capCup p)).partner (inl a)).swap := fun p q => by
      have : ((capCup p).comp (capCup q)).reflect.partner (inl a) =
          ((capCup q).comp (capCup p)).partner (inl a) := by rw [reflect_comp]; simp
      rw [← this]
      simp
    rw [e i j, e j i, key]

theorem loopCount_capCup_comm (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    loopCount (capCup i) (capCup j) = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  refine loopCount_eq_zero fun b => ?_
  by_cases hb : (b : ℕ) = i ∨ (b : ℕ) = i + 1
  · refine ⟨inr b, ?_⟩
    have := stackSetoid_rel_upper (capCup i) (capCup j) (inl b)
    rwa [(capCup_partner_of_ne j b (by omega) (by omega)).1] at this
  · refine ⟨inl b, .symm _ _ ?_⟩
    have := stackSetoid_rel_lower (capCup i) (capCup j) (inl b)
    rwa [(capCup_partner_of_ne i b (by omega) (by omega)).1] at this

end Commute

end Canon.PlanarMatching
