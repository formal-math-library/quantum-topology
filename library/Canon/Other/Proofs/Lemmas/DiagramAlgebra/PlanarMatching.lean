import Canon.Other.Proofs.DiagramAlgebra.PlanarMatching

/-!
# Laws of stacking planar matchings

Stacking is unital and associative, the total number of loops of a triple stack does not depend
on the bracketing, reflection reverses stacks, and juxtaposition commutes with stacking.
-/

namespace Canon.PlanarMatching

open Function Sum Relation

variable {n m k l n' m' k' : ℕ}

/-- Two outer points of a stack lie in one connected piece exactly when they are equal or paired by
the composite matching. -/
theorem stackSetoid_outer_iff (D₁ : PlanarMatching n m) (D₂ : PlanarMatching m k)
    (x y : Fin n ⊕ Fin k) :
    (stackSetoid D₁ D₂).r (outer x) (outer y) ↔ y = x ∨ y = (D₁.comp D₂).partner x := by
  refine ⟨fun h => (em (y = x)).imp_right fun hy =>
    ((stackPartner_eq_iff D₁ D₂).2 ⟨hy, h⟩).symm, ?_⟩
  rintro (rfl | rfl)
  exacts [.refl _, (stackPartner_spec D₁ D₂ x).2]

/-- A stack is the matching `E` if each arc of `E` joins two points of one connected piece of the
stacked picture. -/
theorem comp_eq_of_forall {D₁ : PlanarMatching n m} {D₂ : PlanarMatching m k}
    {E : PlanarMatching n k}
    (h : ∀ x, (stackSetoid D₁ D₂).r (outer x) (outer (E.partner x))) : D₁.comp D₂ = E :=
  PlanarMatching.ext (funext fun x => (stackPartner_eq_iff D₁ D₂).2 ⟨E.partner_ne x, h x⟩)

/-- A stack in which each middle point is connected to some outer point encloses no loop. -/
theorem loopCount_eq_zero {D₁ : PlanarMatching n m} {D₂ : PlanarMatching m k}
    (h : ∀ j : Fin m, ∃ x, (stackSetoid D₁ D₂).r (inr (inl j)) (outer x)) :
    loopCount D₁ D₂ = 0 := by
  rw [loopCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨c, hc⟩ => ?_⟩
  induction c using Quotient.inductionOn with
  | h v =>
    rcases v with i | j | t
    · exact hc (inl i) rfl
    · obtain ⟨x, hx⟩ := h j
      exact hc x (Quotient.sound (Setoid.symm' _ hx))
    · exact hc (inr t) rfl

/-- In a stack, a point of the lower diagram is connected to its partner there. -/
theorem stackSetoid_rel_lower (D₁ : PlanarMatching n m) (D₂ : PlanarMatching m k)
    (v : Fin n ⊕ Fin m) :
    (stackSetoid D₁ D₂).r (v.map id inl) ((D₁.partner v).map id inl) := by
  rcases v with i | j <;> exact .rel _ _ (.inl rfl)

/-- In a stack, a point of the upper diagram is connected to its partner there. -/
theorem stackSetoid_rel_upper (D₁ : PlanarMatching n m) (D₂ : PlanarMatching m k)
    (v : Fin m ⊕ Fin k) :
    (stackSetoid D₁ D₂).r (inr v) (inr (D₂.partner v)) :=
  .rel _ _ (.inr rfl)

/-- The identity matching pairs each bottom point with the top point above it. -/
@[simp] theorem id_partner (n : ℕ) (x : Fin n ⊕ Fin n) :
    (PlanarMatching.id n).partner x = x.swap := rfl

/-- Reflection exchanges bottom and top in the pairing. -/
@[simp] theorem reflect_partner (D : PlanarMatching n m) (x : Fin m ⊕ Fin n) :
    D.reflect.partner x = (D.partner x.swap).swap := rfl

/-- With the identity below, each bottom point is connected to the middle point above it. -/
theorem stackSetoid_id_left (D : PlanarMatching n m) (i : Fin n) :
    (stackSetoid (PlanarMatching.id n) D).r (inl i) (inr (inl i)) :=
  stackSetoid_rel_lower (PlanarMatching.id n) D (inl i)

/-- With the identity on top, each middle point is connected to the top point above it. -/
theorem stackSetoid_id_right (D : PlanarMatching n m) (j : Fin m) :
    (stackSetoid D (PlanarMatching.id m)).r (inr (inl j)) (inr (inr j)) :=
  stackSetoid_rel_upper D (PlanarMatching.id m) (inl j)

/-- The identity matching is a left unit for stacking. -/
@[simp] theorem id_comp (D : PlanarMatching n m) : (PlanarMatching.id n).comp D = D := by
  have h : ∀ v : Fin n ⊕ Fin m,
      (stackSetoid (PlanarMatching.id n) D).r (inr v) (outer v) := by
    rintro (i | j)
    exacts [.symm _ _ (stackSetoid_id_left D i), .refl _]
  exact comp_eq_of_forall fun x =>
    .trans _ _ _ (.symm _ _ (h x)) (.trans _ _ _ (stackSetoid_rel_upper _ _ x) (h _))

/-- The identity matching is a right unit for stacking. -/
@[simp] theorem comp_id (D : PlanarMatching n m) : D.comp (PlanarMatching.id m) = D := by
  have h : ∀ v : Fin n ⊕ Fin m,
      (stackSetoid D (PlanarMatching.id m)).r (v.map id inl) (outer v) := by
    rintro (i | j)
    exacts [.refl _, stackSetoid_id_right D j]
  exact comp_eq_of_forall fun x =>
    .trans _ _ _ (.symm _ _ (h x)) (.trans _ _ _ (stackSetoid_rel_lower _ _ x) (h _))

/-- Stacking on the identity matching closes no loop. -/
@[simp] theorem loopCount_id_left (D : PlanarMatching n m) :
    loopCount (PlanarMatching.id n) D = 0 :=
  loopCount_eq_zero fun i => ⟨inl i, .symm _ _ (stackSetoid_id_left D i)⟩

/-- Stacking the identity matching on top closes no loop. -/
@[simp] theorem loopCount_id_right (D : PlanarMatching n m) :
    loopCount D (PlanarMatching.id m) = 0 :=
  loopCount_eq_zero fun j => ⟨inr j, stackSetoid_id_right D j⟩

section Assoc

variable (D₁ : PlanarMatching n m) (D₂ : PlanarMatching m k) (D₃ : PlanarMatching k l)

/-- Stacking is associative, and both bracketings of a triple stack close equally many loops. -/
theorem comp_assoc_and_loopCount :
    (D₁.comp D₂).comp D₃ = D₁.comp (D₂.comp D₃) ∧
      loopCount D₁ D₂ + loopCount (D₁.comp D₂) D₃ =
        loopCount D₂ D₃ + loopCount D₁ (D₂.comp D₃) := by
  let A : Fin n ⊕ (Fin m ⊕ Fin k) → Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) :=
    Sum.map id (Sum.map id inl)
  let s₁ : Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) → Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) :=
    Sum.elim (fun i => (D₁.partner (inl i)).map id inl)
      (Sum.elim (fun j => (D₁.partner (inr j)).map id inl) (fun z => inr (inr z)))
  let s₂ : Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) → Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) :=
    Sum.map id D₂.lowerStep
  let s₃ : Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) → Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) :=
    Sum.map id (Sum.map id D₃.partner)
  let J : Setoid (Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l))) :=
    EqvGen.setoid fun a b => s₁ a = b ∨ s₂ a = b ∨ s₃ a = b
  have hs₁i : Involutive s₁ := by
    have h : ∀ v, s₁ (v.map id inl) = (D₁.partner v).map id inl := by rintro (i | j) <;> rfl
    rintro (i | j | z)
    · exact (h _).trans (congrArg _ (D₁.partner_partner (inl i)))
    · exact (h _).trans (congrArg _ (D₁.partner_partner (inr j)))
    · rfl
  have hs₃i : Involutive s₃ := by rintro (i | j | z) <;> simp [s₃]
  -- bracketing to the left
  let gL : Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) → Quotient (stackSetoid D₁ D₂) ⊕ Fin l :=
    Sum.elim (fun i => inl (Quotient.mk _ (inl i)))
      (Sum.elim (fun j => inl (Quotient.mk _ (inr (inl j))))
        (Sum.elim (fun t => inl (Quotient.mk _ (inr (inr t)))) inr))
  let ιL : Fin n ⊕ (Fin k ⊕ Fin l) → Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) := Sum.map id inr
  have hgA : ∀ u, gL (A u) = inl (Quotient.mk _ u) := by rintro (i | j | t) <;> rfl
  have hJA : ∀ u u', (stackSetoid D₁ D₂).r u u' → J.r (A u) (A u') := by
    intro u u' h
    refine (Setoid.eqvGen_le (s := J.comap A) ?_) h
    rintro a b (rfl | rfl)
    · rcases a with i | j | t
      · refine .rel _ _ (.inl ?_)
        change s₁ (inl i) = A ((D₁.partner (inl i)).map id inl)
        change (D₁.partner (inl i)).map id inl = A ((D₁.partner (inl i)).map id inl)
        cases D₁.partner (inl i) <;> rfl
      · refine .rel _ _ (.inl ?_)
        change (D₁.partner (inr j)).map id inl = A ((D₁.partner (inr j)).map id inl)
        cases D₁.partner (inr j) <;> rfl
      · exact .refl _
    · rcases a with i | v
      · exact .refl _
      · refine .rel _ _ (.inr (.inl ?_))
        rcases v with j | t <;>
          simp only [A, s₂, upperStep, lowerStep, Sum.map_inr, Sum.map_inl, Sum.elim_inr,
            Sum.elim_inl, id_eq]
  have hL : Setoid.ker gL ⊔ EqvGen.setoid (fun a b => s₃ a = b) = J := by
    refine le_antisymm (sup_le ?_ (Setoid.eqvGen_le fun a b h => .rel _ _ (.inr (.inr h))))
      (Setoid.eqvGen_le ?_)
    · intro a b h
      have hsec : ∀ v, (∃ u, v = A u) ∨ ∃ x, v = inr (inr (inr x)) := by
        rintro (i | j | t | x)
        exacts [.inl ⟨inl i, rfl⟩, .inl ⟨inr (inl j), rfl⟩, .inl ⟨inr (inr t), rfl⟩, .inr ⟨x, rfl⟩]
      rcases hsec a with ⟨u, rfl⟩ | ⟨x, rfl⟩ <;> rcases hsec b with ⟨u', rfl⟩ | ⟨x', rfl⟩
      · change gL (A u) = gL (A u') at h
        rw [hgA, hgA] at h
        exact hJA _ _ (Quotient.exact (inl_injective h))
      · change gL (A u) = inr x' at h
        simp [hgA] at h
      · change inr x = gL (A u') at h
        simp [hgA] at h
      · change (inr x : _ ⊕ Fin l) = inr x' at h
        rw [inr_injective h]
    · rintro a b (rfl | rfl | rfl)
      · refine (le_sup_left : Setoid.ker gL ≤ _) ?_
        change gL a = gL (s₁ a)
        rcases a with i | j | z
        · refine congrArg inl (Quotient.sound (stackSetoid_rel_lower D₁ D₂ (inl i))) |>.trans ?_
          change _ = gL ((D₁.partner (inl i)).map id inl)
          cases D₁.partner (inl i) <;> rfl
        · refine congrArg inl (Quotient.sound (stackSetoid_rel_lower D₁ D₂ (inr j))) |>.trans ?_
          change _ = gL ((D₁.partner (inr j)).map id inl)
          cases D₁.partner (inr j) <;> rfl
        · rfl
      · refine (le_sup_left : Setoid.ker gL ≤ _) ?_
        change gL a = gL (s₂ a)
        rcases a with i | j | t | x
        · rfl
        · refine congrArg inl (Quotient.sound (stackSetoid_rel_upper D₁ D₂ (inl j))) |>.trans ?_
          change _ = gL (inr ((D₂.partner (inl j)).map id inl))
          cases D₂.partner (inl j) <;> rfl
        · refine congrArg inl (Quotient.sound (stackSetoid_rel_upper D₁ D₂ (inr t))) |>.trans ?_
          change _ = gL (inr ((D₂.partner (inr t)).map id inl))
          cases D₂.partner (inr t) <;> rfl
        · rfl
      · exact (le_sup_right : EqvGen.setoid _ ≤ _) (.rel _ _ rfl)
  have hbL : ∀ x y, (EqvGen.setoid fun a b => s₃ a = b).r x y → x ≠ y →
      x ∈ Set.range ιL ∧ y ∈ Set.range ιL := by
    intro x y h hxy
    rcases (Gluing.eqvGen_involutive_iff hs₃i x y).1 h with rfl | rfl
    · exact absurd rfl hxy
    rcases x with i | j | z
    · exact absurd rfl hxy
    · exact absurd rfl hxy
    · exact ⟨⟨inr z, rfl⟩, ⟨inr (D₃.partner z), rfl⟩⟩
  have hcL : (Setoid.ker gL).comap ιL ⊔ (EqvGen.setoid fun a b => s₃ a = b).comap ιL =
      stackSetoid (D₁.comp D₂) D₃ := by
    refine le_antisymm (sup_le ?_ ?_) (Setoid.eqvGen_le ?_)
    · intro w w' h
      change gL (ιL w) = gL (ιL w') at h
      have hsec : ∀ v : Fin n ⊕ (Fin k ⊕ Fin l),
          (∃ u : Fin n ⊕ Fin k, v = u.map id inl ∧ gL (ιL v) = inl (Quotient.mk _ (outer u))) ∨
            ∃ x, v = inr (inr x) := by
        rintro (i | t | x)
        exacts [.inl ⟨inl i, rfl, rfl⟩, .inl ⟨inr t, rfl, rfl⟩, .inr ⟨x, rfl⟩]
      rcases hsec w with ⟨u, rfl, hu⟩ | ⟨x, rfl⟩ <;> rcases hsec w' with ⟨u', rfl, hu'⟩ | ⟨x', rfl⟩
      · rw [hu, hu'] at h
        rcases (stackSetoid_outer_iff D₁ D₂ u u').1 (Quotient.exact (inl_injective h)) with
          rfl | rfl
        exacts [.refl _, stackSetoid_rel_lower _ _ u]
      · rw [hu] at h
        exact absurd h inl_ne_inr
      · rw [hu'] at h
        exact absurd h inr_ne_inl
      · rw [show x = x' from inr_injective h]
    · intro w w' h
      rcases (Gluing.eqvGen_involutive_iff hs₃i _ _).1 h with h | h
      · rw [show w' = w from (injective_id.sumMap inr_injective) h]
      · rcases w with i | v
        · rw [show w' = inl i from (injective_id.sumMap inr_injective) h]
        · rw [show w' = inr (D₃.partner v) from (injective_id.sumMap inr_injective) h]
          exact stackSetoid_rel_upper _ _ v
    · rintro a b (rfl | rfl)
      · refine (le_sup_left : (Setoid.ker gL).comap ιL ≤ _) ?_
        change gL (ιL a) = gL (ιL ((D₁.comp D₂).lowerStep a))
        rcases a with i | t | x
        · refine congrArg inl (Quotient.sound
            ((stackSetoid_outer_iff D₁ D₂ (inl i) _).2 (.inr rfl))) |>.trans ?_
          change _ = gL (ιL (((D₁.comp D₂).partner (inl i)).map id inl))
          cases (D₁.comp D₂).partner (inl i) <;> rfl
        · refine congrArg inl (Quotient.sound
            ((stackSetoid_outer_iff D₁ D₂ (inr t) _).2 (.inr rfl))) |>.trans ?_
          change _ = gL (ιL (((D₁.comp D₂).partner (inr t)).map id inl))
          cases (D₁.comp D₂).partner (inr t) <;> rfl
        · rfl
      · refine (le_sup_right : (EqvGen.setoid _).comap ιL ≤ _) (.rel _ _ ?_)
        rcases a with i | v <;> rfl
  -- bracketing to the right
  let gR : Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) → Fin n ⊕ Quotient (stackSetoid D₂ D₃) :=
    Sum.map id (Quotient.mk _)
  let ιR : Fin n ⊕ (Fin m ⊕ Fin l) → Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l)) :=
    Sum.map id (Sum.map id inr)
  have hR : Setoid.ker gR ⊔ EqvGen.setoid (fun a b => s₁ a = b) = J := by
    refine le_antisymm (sup_le ?_ (Setoid.eqvGen_le fun a b h => .rel _ _ (.inl h)))
      (Setoid.eqvGen_le ?_)
    · rintro (i | u) (i' | u') h
      · change (inl i : _ ⊕ Quotient (stackSetoid D₂ D₃)) = inl i' at h
        rw [inl_injective h]
      · exact absurd (h : gR (inl i) = gR (inr u')) inl_ne_inr
      · exact absurd (h : gR (inr u) = gR (inl i')) inr_ne_inl
      · refine (Setoid.eqvGen_le (s := J.comap inr) ?_) (Quotient.exact (inr_injective h))
        rintro a b (rfl | rfl)
        · exact .rel _ _ (.inr (.inl rfl))
        · exact .rel _ _ (.inr (.inr rfl))
    · rintro a b (rfl | rfl | rfl)
      · exact (le_sup_right : EqvGen.setoid _ ≤ _) (.rel _ _ rfl)
      · refine (le_sup_left : Setoid.ker gR ≤ _) ?_
        rcases a with i | u
        exacts [rfl, congrArg inr (Quotient.sound (.rel _ _ (.inl rfl)))]
      · refine (le_sup_left : Setoid.ker gR ≤ _) ?_
        rcases a with i | u
        exacts [rfl, congrArg inr (Quotient.sound (.rel _ _ (.inr rfl)))]
  have hbR : ∀ x y, (EqvGen.setoid fun a b => s₁ a = b).r x y → x ≠ y →
      x ∈ Set.range ιR ∧ y ∈ Set.range ιR := by
    intro x y h hxy
    rcases (Gluing.eqvGen_involutive_iff hs₁i x y).1 h with rfl | rfl
    · exact absurd rfl hxy
    have hv : ∀ v : Fin n ⊕ Fin m, (v.map id inl : Fin n ⊕ (Fin m ⊕ (Fin k ⊕ Fin l))) ∈
        Set.range ιR := by
      rintro (i | j)
      exacts [⟨inl i, rfl⟩, ⟨inr (inl j), rfl⟩]
    rcases x with i | j | z
    · exact ⟨⟨inl i, rfl⟩, hv _⟩
    · exact ⟨⟨inr (inl j), rfl⟩, hv _⟩
    · exact absurd rfl hxy
  have hcR : (Setoid.ker gR).comap ιR ⊔ (EqvGen.setoid fun a b => s₁ a = b).comap ιR =
      stackSetoid D₁ (D₂.comp D₃) := by
    have hinj : Injective ιR := injective_id.sumMap (injective_id.sumMap inr_injective)
    refine le_antisymm (sup_le ?_ ?_) (Setoid.eqvGen_le ?_)
    · rintro (i | v) (i' | v') h
      · change (inl i : _ ⊕ Quotient (stackSetoid D₂ D₃)) = inl i' at h
        rw [inl_injective h]
      · exact absurd (h : gR (inl i) = gR (inr (v'.map id inr))) inl_ne_inr
      · exact absurd (h : gR (inr (v.map id inr)) = gR (inl i')) inr_ne_inl
      · rcases (stackSetoid_outer_iff D₂ D₃ v v').1 (Quotient.exact (inr_injective h)) with
          rfl | rfl
        exacts [.refl _, stackSetoid_rel_upper _ _ v]
    · intro w w' h
      rcases (Gluing.eqvGen_involutive_iff hs₁i _ _).1 h with h | h
      · rw [hinj h]
      · rw [show w' = D₁.lowerStep w from hinj (by
          rw [h]
          rcases w with i | j | t
          · change (D₁.partner (inl i)).map id inl = ιR ((D₁.partner (inl i)).map id inl)
            cases D₁.partner (inl i) <;> rfl
          · change (D₁.partner (inr j)).map id inl = ιR ((D₁.partner (inr j)).map id inl)
            cases D₁.partner (inr j) <;> rfl
          · rfl)]
        exact .rel _ _ (.inl rfl)
    · rintro a b (rfl | rfl)
      · refine (le_sup_right : (EqvGen.setoid _).comap ιR ≤ _) (.rel _ _ ?_)
        rcases a with i | j | t
        · change (D₁.partner (inl i)).map id inl = ιR ((D₁.partner (inl i)).map id inl)
          cases D₁.partner (inl i) <;> rfl
        · change (D₁.partner (inr j)).map id inl = ιR ((D₁.partner (inr j)).map id inl)
          cases D₁.partner (inr j) <;> rfl
        · rfl
      · refine (le_sup_left : (Setoid.ker gR).comap ιR ≤ _) ?_
        rcases a with i | v
        exacts [rfl, congrArg inr (Quotient.sound ((stackSetoid_outer_iff D₂ D₃ v _).2 (.inr rfl)))]
  obtain ⟨eL, heL⟩ := Gluing.nonempty_equiv_contract ιL (Setoid.ker gL) _ hbL
  obtain ⟨eR, heR⟩ := Gluing.nonempty_equiv_contract ιR (Setoid.ker gR) _ hbR
  have hlL : Nat.card {c : Quotient (Setoid.ker gL) // ∀ w, Quotient.mk _ (ιL w) ≠ c} =
      loopCount D₁ D₂ := by
    have hsurj : Surjective gL := by
      rintro (c | x)
      · obtain ⟨u, rfl⟩ := Quotient.exists_rep c
        exact ⟨A u, hgA u⟩
      · exact ⟨inr (inr (inr x)), rfl⟩
    have : IsEmpty {x : Fin l // ∀ w, gL (ιL w) ≠ inr x} :=
      ⟨fun ⟨x, hx⟩ => hx (inr (inr x)) rfl⟩
    refine Nat.card_congr (((Setoid.quotientKerEquivOfSurjective gL hsurj).subtypeEquiv
      (q := fun d => ∀ w, gL (ιL w) ≠ d) fun c => ?_).trans (Equiv.subtypeSum.trans
        ((Equiv.sumEmpty _ {x : Fin l // ∀ w, gL (ιL w) ≠ inr x}).trans
          (Equiv.subtypeEquivRight fun c => ?_))))
    · refine forall_congr' fun w => ?_
      rw [← (Setoid.quotientKerEquivOfSurjective gL hsurj).injective.ne_iff]
      rfl
    · refine ⟨fun h u e => h (u.map id inl) ?_, fun h w e => ?_⟩
      · rw [← e]
        cases u <;> rfl
      · rcases w with i | t | x
        exacts [h (inl i) (inl_injective e), h (inr t) (inl_injective e), inr_ne_inl e]
  have hlR : Nat.card {c : Quotient (Setoid.ker gR) // ∀ w, Quotient.mk _ (ιR w) ≠ c} =
      loopCount D₂ D₃ := by
    have hsurj : Surjective gR := surjective_id.sumMap Quotient.mk_surjective
    have : IsEmpty {i : Fin n // ∀ w, gR (ιR w) ≠ inl i} := ⟨fun ⟨i, hi⟩ => hi (inl i) rfl⟩
    refine Nat.card_congr (((Setoid.quotientKerEquivOfSurjective gR hsurj).subtypeEquiv
      (q := fun d => ∀ w, gR (ιR w) ≠ d) fun c => ?_).trans (Equiv.subtypeSum.trans
        ((Equiv.emptySum {i : Fin n // ∀ w, gR (ιR w) ≠ inl i} _).trans
          (Equiv.subtypeEquivRight fun c => ?_))))
    · refine forall_congr' fun w => ?_
      rw [← (Setoid.quotientKerEquivOfSurjective gR hsurj).injective.ne_iff]
      rfl
    · refine ⟨fun h u e => h (inr u) (congrArg inr e), fun h w e => ?_⟩
      rcases w with i | u
      exacts [inl_ne_inr e, h u (inr_injective e)]
  have h₁ := Gluing.card_contract ιL outer (Setoid.ker gL) _ hbL
  have h₂ := Gluing.card_contract ιR outer (Setoid.ker gR) _ hbR
  rw [hcL, hL, hlL] at h₁
  rw [hcR, hR, hlR] at h₂
  refine ⟨comp_eq_of_forall fun x => ?_, ?_⟩
  · have hJ : ∀ x y : Fin n ⊕ Fin l, J.r (ιL (outer x)) (ιL (outer y)) ↔
        (stackSetoid (D₁.comp D₂) D₃).r (outer x) (outer y) := by
      intro x y
      rw [← hcL, ← hL]
      refine (Quotient.eq (r := _)).symm.trans ?_
      rw [← eL.injective.eq_iff, heL, heL, inl_injective.eq_iff]
      exact Quotient.eq
    have hJ' : ∀ x y : Fin n ⊕ Fin l, J.r (ιR (outer x)) (ιR (outer y)) ↔
        (stackSetoid D₁ (D₂.comp D₃)).r (outer x) (outer y) := by
      intro x y
      rw [← hcR, ← hR]
      refine (Quotient.eq (r := _)).symm.trans ?_
      rw [← eR.injective.eq_iff, heR, heR, inl_injective.eq_iff]
      exact Quotient.eq
    have hι : ∀ x : Fin n ⊕ Fin l, ιL (outer x) = ιR (outer x) := by rintro (i | t) <;> rfl
    rw [← hJ, hι, hι, hJ']
    exact (stackSetoid_outer_iff _ _ _ _).2 (.inr rfl)
  · have hι : ∀ x : Fin n ⊕ Fin l, ιL (outer x) = ιR (outer x) := by rintro (i | t) <;> rfl
    simp only [hι] at h₁
    rw [h₁] at h₂
    change _ = loopCount D₁ (D₂.comp D₃) + _ at h₂
    rw [add_comm (loopCount D₁ D₂), add_comm (loopCount D₂ D₃)]
    exact h₂

/-- Stacking of planar matchings is associative. -/
theorem comp_assoc : (D₁.comp D₂).comp D₃ = D₁.comp (D₂.comp D₃) :=
  (comp_assoc_and_loopCount D₁ D₂ D₃).1

/-- Both bracketings of a triple stack close the same total number of loops. -/
theorem loopCount_assoc :
    loopCount D₁ D₂ + loopCount (D₁.comp D₂) D₃ = loopCount D₂ D₃ + loopCount D₁ (D₂.comp D₃) :=
  (comp_assoc_and_loopCount D₁ D₂ D₃).2

end Assoc

section Reflect

variable (D₁ : PlanarMatching n m) (D₂ : PlanarMatching m k)

/-- Reflecting twice gives the matching back. -/
@[simp] theorem reflect_reflect : D₁.reflect.reflect = D₁ :=
  PlanarMatching.ext (funext fun x => by simp)

/-- The identity matching is its own reflection. -/
@[simp] theorem reflect_id : (PlanarMatching.id n).reflect = PlanarMatching.id n :=
  PlanarMatching.ext (funext fun x => by simp)

/-- The three lines of a stack in the opposite order. -/
def reverseLines (n m k : ℕ) : Fin n ⊕ (Fin m ⊕ Fin k) ≃ Fin k ⊕ (Fin m ⊕ Fin n) where
  toFun := Sum.elim (fun i => inr (inr i)) (Sum.elim (fun j => inr (inl j)) inl)
  invFun := Sum.elim (fun i => inr (inr i)) (Sum.elim (fun j => inr (inl j)) inl)
  left_inv := by rintro (i | j | t) <;> rfl
  right_inv := by rintro (i | j | t) <;> rfl

/-- Reversing the three lines of a stack exchanges bottom and top outer points. -/
theorem reverseLines_outer (x : Fin n ⊕ Fin k) :
    reverseLines n m k (outer x) = outer x.swap := by
  rcases x with i | t <;> rfl

/-- Connected points of a stack stay connected in the reflected stack. -/
theorem stackSetoid_le_reflect :
    stackSetoid D₁ D₂ ≤ (stackSetoid D₂.reflect D₁.reflect).comap (reverseLines n m k) := by
  refine Setoid.eqvGen_le ?_
  rintro a b (rfl | rfl)
  · refine .rel _ _ (.inr ?_)
    rcases a with i | j | t
    · change inr ((D₁.partner (inl i)).swap) =
        reverseLines n m k ((D₁.partner (inl i)).map id inl)
      cases D₁.partner (inl i) <;> rfl
    · change inr ((D₁.partner (inr j)).swap) =
        reverseLines n m k ((D₁.partner (inr j)).map id inl)
      cases D₁.partner (inr j) <;> rfl
    · rfl
  · refine .rel _ _ (.inl ?_)
    rcases a with i | j | t
    · rfl
    · change Sum.map id inl ((D₂.partner (inl j)).swap) =
        reverseLines n m k (inr (D₂.partner (inl j)))
      cases D₂.partner (inl j) <;> rfl
    · change Sum.map id inl ((D₂.partner (inr t)).swap) =
        reverseLines n m k (inr (D₂.partner (inr t)))
      cases D₂.partner (inr t) <;> rfl

/-- Connectedness in a stack and in the reflected stack correspond. -/
theorem stackSetoid_reflect_iff (a b : Fin n ⊕ (Fin m ⊕ Fin k)) :
    (stackSetoid D₁ D₂).r a b ↔
      (stackSetoid D₂.reflect D₁.reflect).r (reverseLines n m k a) (reverseLines n m k b) := by
  refine ⟨fun h => stackSetoid_le_reflect D₁ D₂ h, fun h => ?_⟩
  have h' := stackSetoid_le_reflect D₂.reflect D₁.reflect h
  rw [reflect_reflect, reflect_reflect] at h'
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> exact h'

/-- Reflection in a horizontal line reverses stacks. -/
theorem reflect_comp : (D₁.comp D₂).reflect = D₂.reflect.comp D₁.reflect := by
  refine (comp_eq_of_forall fun x => ?_).symm
  have h := (stackSetoid_reflect_iff D₁ D₂ _ _).1
    ((stackSetoid_outer_iff D₁ D₂ x.swap _).2 (.inr rfl))
  rw [reverseLines_outer, reverseLines_outer, Sum.swap_swap] at h
  exact h

/-- A reflected stack encloses as many loops as the stack itself. -/
theorem loopCount_reflect : loopCount D₂.reflect D₁.reflect = loopCount D₁ D₂ :=
  (Gluing.card_congr (reverseLines n m k) (Equiv.sumComm (Fin n) (Fin k))
    (stackSetoid_reflect_iff D₁ D₂) reverseLines_outer).symm

end Reflect

section Tensor

/-- Juxtaposition pairs the points within each factor as that factor does. -/
@[simp] theorem tensor_partner (D : PlanarMatching n m) (E : PlanarMatching n' m')
    (z : (Fin n ⊕ Fin m) ⊕ (Fin n' ⊕ Fin m')) :
    (D.tensor E).partner (tensorEquiv n m n' m' z) =
      tensorEquiv n m n' m' (z.map D.partner E.partner) := by
  simp [tensor]

/-- The boundary and middle points of two stacks side by side. -/
def stackTensorEquiv (n m k n' m' k' : ℕ) :
    (Fin n ⊕ (Fin m ⊕ Fin k)) ⊕ (Fin n' ⊕ (Fin m' ⊕ Fin k')) ≃
      Fin (n + n') ⊕ (Fin (m + m') ⊕ Fin (k + k')) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv
    ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)))

variable (D₁ : PlanarMatching n m) (D₂ : PlanarMatching m k)
  (E₁ : PlanarMatching n' m') (E₂ : PlanarMatching m' k')

/-- The identification of the points of two stacks with those of their juxtaposition respects the
lower step. -/
theorem stackTensorEquiv_lowerStep (a : (Fin n ⊕ (Fin m ⊕ Fin k)) ⊕ (Fin n' ⊕ (Fin m' ⊕ Fin k'))) :
    stackTensorEquiv n m k n' m' k' (a.map D₁.lowerStep E₁.lowerStep) =
      (D₁.tensor E₁).lowerStep (stackTensorEquiv n m k n' m' k' a) := by
  have key : ∀ z, stackTensorEquiv n m k n' m' k' (z.map (Sum.map id inl) (Sum.map id inl)) =
      (tensorEquiv n m n' m' z).map id inl := by rintro ((i | j) | (i | j)) <;> rfl
  have key' : ∀ z, stackTensorEquiv n m k n' m' k'
        ((z.map D₁.partner E₁.partner).map (Sum.map id inl) (Sum.map id inl)) =
      ((D₁.tensor E₁).partner (tensorEquiv n m n' m' z)).map id inl := fun z => by
    rw [tensor_partner, key]
  rcases a with (i | j | t) | (i | j | t)
  exacts [key' (inl (inl i)), key' (inl (inr j)), rfl, key' (inr (inl i)), key' (inr (inr j)), rfl]

/-- The identification of the points of two stacks with those of their juxtaposition respects the
upper step. -/
theorem stackTensorEquiv_upperStep (a : (Fin n ⊕ (Fin m ⊕ Fin k)) ⊕ (Fin n' ⊕ (Fin m' ⊕ Fin k'))) :
    stackTensorEquiv n m k n' m' k' (a.map D₂.upperStep E₂.upperStep) =
      (D₂.tensor E₂).upperStep (stackTensorEquiv n m k n' m' k' a) := by
  have key : ∀ z, stackTensorEquiv n m k n' m' k' (z.map inr inr) =
      inr (tensorEquiv m k m' k' z) := by rintro ((i | j) | (i | j)) <;> rfl
  have key' : ∀ z, stackTensorEquiv n m k n' m' k' ((z.map D₂.partner E₂.partner).map inr inr) =
      inr ((D₂.tensor E₂).partner (tensorEquiv m k m' k' z)) := fun z => by
    rw [tensor_partner, key]
  rcases a with (i | u) | (i | u)
  · rfl
  · refine (key' (inl u)).trans ?_
    rcases u with j | t <;> rfl
  · rfl
  · refine (key' (inr u)).trans ?_
    rcases u with j | t <;> rfl

/-- The connected pieces of a juxtaposition of two stacks are those of either stack. -/
theorem stackSetoid_tensor_eq_ker :
    (stackSetoid (D₁.tensor E₁) (D₂.tensor E₂)).comap (stackTensorEquiv n m k n' m' k') =
      Setoid.ker (Sum.map (Quotient.mk (stackSetoid D₁ D₂)) (Quotient.mk (stackSetoid E₁ E₂))) := by
  refine le_antisymm (fun a b h => ?_) ?_
  · have : stackSetoid (D₁.tensor E₁) (D₂.tensor E₂) ≤
        (Setoid.ker (Sum.map (Quotient.mk (stackSetoid D₁ D₂))
          (Quotient.mk (stackSetoid E₁ E₂)))).comap (stackTensorEquiv n m k n' m' k').symm := by
      refine Setoid.eqvGen_le ?_
      rintro x y hxy
      obtain ⟨x, rfl⟩ := (stackTensorEquiv n m k n' m' k').surjective x
      rw [← stackTensorEquiv_lowerStep, ← stackTensorEquiv_upperStep] at hxy
      change Sum.map _ _ ((stackTensorEquiv n m k n' m' k').symm
          (stackTensorEquiv n m k n' m' k' x)) =
        Sum.map _ _ ((stackTensorEquiv n m k n' m' k').symm y)
      rcases hxy with rfl | rfl <;> simp only [Equiv.symm_apply_apply] <;> rcases x with x | x
      · exact congrArg inl (Quotient.sound (.rel _ _ (.inl rfl)))
      · exact congrArg inr (Quotient.sound (.rel _ _ (.inl rfl)))
      · exact congrArg inl (Quotient.sound (.rel _ _ (.inr rfl)))
      · exact congrArg inr (Quotient.sound (.rel _ _ (.inr rfl)))
    simpa [Setoid.comap_rel] using this h
  · intro a b h
    rcases a with a | a <;> rcases b with b | b
    · refine (Setoid.eqvGen_le
        (s := (stackSetoid (D₁.tensor E₁) (D₂.tensor E₂)).comap
          (stackTensorEquiv n m k n' m' k' ∘ inl)) ?_) (Quotient.exact (inl_injective h))
      rintro x y (rfl | rfl)
      · exact .rel _ _ (.inl (stackTensorEquiv_lowerStep D₁ E₁ (inl x)).symm)
      · exact .rel _ _ (.inr (stackTensorEquiv_upperStep D₂ E₂ (inl x)).symm)
    · exact absurd h inl_ne_inr
    · exact absurd h inr_ne_inl
    · refine (Setoid.eqvGen_le
        (s := (stackSetoid (D₁.tensor E₁) (D₂.tensor E₂)).comap
          (stackTensorEquiv n m k n' m' k' ∘ inr)) ?_) (Quotient.exact (inr_injective h))
      rintro x y (rfl | rfl)
      · exact .rel _ _ (.inl (stackTensorEquiv_lowerStep D₁ E₁ (inr x)).symm)
      · exact .rel _ _ (.inr (stackTensorEquiv_upperStep D₂ E₂ (inr x)).symm)

/-- The identification of juxtaposed stacks carries outer points to outer points. -/
theorem stackTensorEquiv_outer (z : (Fin n ⊕ Fin k) ⊕ (Fin n' ⊕ Fin k')) :
    stackTensorEquiv n m k n' m' k' (z.map outer outer) = outer (tensorEquiv n k n' k' z) := by
  rcases z with (i | t) | (i | t) <;> rfl

/-- Juxtaposition commutes with stacking. -/
theorem tensor_comp :
    (D₁.tensor E₁).comp (D₂.tensor E₂) = (D₁.comp D₂).tensor (E₁.comp E₂) := by
  refine comp_eq_of_forall fun x => ?_
  obtain ⟨z, rfl⟩ := (tensorEquiv n k n' k').surjective x
  rw [tensor_partner, ← stackTensorEquiv_outer (m := m) (m' := m'),
    ← stackTensorEquiv_outer (m := m) (m' := m')]
  refine (Setoid.ext_iff.1 (stackSetoid_tensor_eq_ker D₁ D₂ E₁ E₂) _ _).2 ?_
  rcases z with z | z
  · exact congrArg inl (Quotient.sound ((stackSetoid_outer_iff D₁ D₂ z _).2 (.inr rfl)))
  · exact congrArg inr (Quotient.sound ((stackSetoid_outer_iff E₁ E₂ z _).2 (.inr rfl)))

/-- The loops of juxtaposed stacks are counted by the sum over the two stacks. -/
theorem loopCount_tensor :
    loopCount (D₁.tensor E₁) (D₂.tensor E₂) = loopCount D₁ D₂ + loopCount E₁ E₂ := by
  let g : (Fin n ⊕ (Fin m ⊕ Fin k)) ⊕ (Fin n' ⊕ (Fin m' ⊕ Fin k')) →
      Quotient (stackSetoid D₁ D₂) ⊕ Quotient (stackSetoid E₁ E₂) :=
    Sum.map (Quotient.mk _) (Quotient.mk _)
  have hg : Surjective g := Quotient.mk_surjective.sumMap Quotient.mk_surjective
  have h₁ := Gluing.card_congr (stackTensorEquiv n m k n' m' k') (tensorEquiv n k n' k')
    (s := Setoid.ker g) (s' := stackSetoid (D₁.tensor E₁) (D₂.tensor E₂))
    (fun a b => (Setoid.ext_iff.1 (stackSetoid_tensor_eq_ker D₁ D₂ E₁ E₂) a b).symm)
    stackTensorEquiv_outer
  rw [loopCount, ← h₁, loopCount, loopCount, ← Nat.card_sum]
  refine Nat.card_congr (((Setoid.quotientKerEquivOfSurjective g hg).subtypeEquiv
    (q := fun d => ∀ z, g (Sum.map outer outer z) ≠ d) fun c => ?_).trans
      (Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.subtypeEquivRight fun c => ?_)
        (Equiv.subtypeEquivRight fun c => ?_))))
  · refine forall_congr' fun w => ?_
    rw [← (Setoid.quotientKerEquivOfSurjective g hg).injective.ne_iff]
    rfl
  · refine ⟨fun h u e => h (inl u) (congrArg inl e), fun h z e => ?_⟩
    rcases z with u | u
    exacts [h u (inl_injective e), inr_ne_inl e]
  · refine ⟨fun h u e => h (inr u) (congrArg inr e), fun h z e => ?_⟩
    rcases z with u | u
    exacts [inl_ne_inr e, h u (inr_injective e)]

/-- The juxtaposition of two identity matchings is an identity matching. -/
theorem tensor_id (n m : ℕ) :
    (PlanarMatching.id n).tensor (PlanarMatching.id m) = PlanarMatching.id (n + m) := by
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (tensorEquiv n n m m).surjective x
  rw [tensor_partner]
  rcases z with (i | i) | (i | i) <;> rfl

end Tensor

end Canon.PlanarMatching
