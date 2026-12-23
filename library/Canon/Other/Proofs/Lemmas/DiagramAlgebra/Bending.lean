import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Assoc
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Trace

/-!
# Bending the strands of a planar matching

Nested cups and caps bend the strands of a diagram round. Bending all top strands down to the
right reads the boundary in its circular order; doing it on the other side instead gives the
diagram turned by a half turn. Closing a bent diagram by nested cups closes up its strands.
-/

namespace Canon.PlanarMatching

open Function Sum

variable {n m k : ℕ}

/-- `n` nested cups: the point `j` on top is joined to the point `2n - 1 - j`. -/
def nestedCup (n : ℕ) : PlanarMatching 0 (n + n) where
  partner := Sum.elim Fin.elim0 fun j => inr j.rev
  partner_involutive := by
    rintro (i | j)
    · exact i.elim0
    · simp
  partner_ne := by
    rintro (i | j)
    · exact i.elim0
    · simp only [Sum.elim_inr, ne_eq, inr.injEq, Fin.ext_iff, Fin.val_rev]
      omega
  noncrossing := by
    rintro (i | j) (i' | j') <;> try exact i.elim0
    · exact i'.elim0
    · simp only [Sum.elim_inr, boundaryPosition_inr, Fin.val_rev]
      omega

/-- `n` nested caps. -/
def nestedCap (n : ℕ) : PlanarMatching (n + n) 0 :=
  (nestedCup n).reflect

@[simp] theorem nestedCup_partner (j : Fin (n + n)) :
    (nestedCup n).partner (inr j) = inr j.rev := rfl

@[simp] theorem nestedCap_partner (j : Fin (n + n)) :
    (nestedCap n).partner (inl j) = inl j.rev := rfl

theorem noncrossing_rotate (D : PlanarMatching n m) :
    Noncrossing fun x => ((D.partner (x.swap.map Fin.rev Fin.rev)).map Fin.rev Fin.rev).swap := by
  intro x y
  have hpos : ∀ w : Fin n ⊕ Fin m,
      boundaryPosition (w.map Fin.rev Fin.rev).swap =
        (if boundaryPosition w < n then m + boundaryPosition w else boundaryPosition w - n) ∧
      boundaryPosition w < n + m := by
    rintro (i | i) <;> simp <;> omega
  have hx' : ∀ x : Fin m ⊕ Fin n,
      ((x.swap.map Fin.rev Fin.rev).map Fin.rev Fin.rev).swap = x := by
    rintro (i | i) <;> simp
  have h₁ := hpos (x.swap.map Fin.rev Fin.rev)
  have h₂ := hpos (y.swap.map Fin.rev Fin.rev)
  have h₃ := hpos (D.partner (x.swap.map Fin.rev Fin.rev))
  have h₄ := hpos (D.partner (y.swap.map Fin.rev Fin.rev))
  simp only [hx'] at h₁ h₂
  dsimp only
  generalize x.swap.map Fin.rev Fin.rev = a at *
  generalize y.swap.map Fin.rev Fin.rev = b at *
  have := D.noncrossing a b; have := D.noncrossing b a
  have := D.noncrossing (D.partner a) b; have := D.noncrossing b (D.partner a)
  have := D.noncrossing a (D.partner b); have := D.noncrossing (D.partner b) a
  have := D.noncrossing (D.partner a) (D.partner b)
  have := D.noncrossing (D.partner b) (D.partner a)
  simp only [partner_partner] at *
  split_ifs at h₁ h₂ h₃ h₄ <;> omega

/-- A diagram turned by a half turn. -/
def rotate (D : PlanarMatching n m) : PlanarMatching m n where
  partner x := ((D.partner (x.swap.map Fin.rev Fin.rev)).map Fin.rev Fin.rev).swap
  partner_involutive x := by simp [Sum.map_map, Fin.rev_involutive.comp_self]
  partner_ne x h := D.partner_ne (x.swap.map Fin.rev Fin.rev) (by
    have := congrArg (fun z => (Sum.swap z).map Fin.rev Fin.rev) h
    simpa [Sum.map_map, Fin.rev_involutive.comp_self] using this)
  noncrossing := noncrossing_rotate D

theorem rotate_partner (D : PlanarMatching n m) (x : Fin n ⊕ Fin m) :
    D.rotate.partner (x.map Fin.rev Fin.rev).swap =
      ((D.partner x).map Fin.rev Fin.rev).swap := by
  simp [rotate, Sum.map_map, Fin.rev_involutive.comp_self]

@[simp] theorem rotate_rotate (D : PlanarMatching n m) : D.rotate.rotate = D := by
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with i | j <;> simp [rotate] <;> cases D.partner _ <;> simp

/-- The place on a line of a boundary point of a diagram whose top strands are bent down to the
right. -/
def bentPoint (x : Fin n ⊕ Fin m) : Fin (n + m) :=
  ⟨boundaryPosition x, by rcases x with i | j <;> simp <;> omega⟩

theorem bentPoint_surjective : Surjective (bentPoint : Fin n ⊕ Fin m → Fin (n + m)) := fun i => by
  by_cases h : (i : ℕ) < n
  · exact ⟨inl ⟨i, h⟩, rfl⟩
  · refine ⟨inr ⟨n + m - 1 - i, by omega⟩, Fin.ext ?_⟩
    simp [bentPoint]
    omega

/-- A diagram with all its top strands bent down to the right. -/
def bend (D : PlanarMatching n m) : PlanarMatching (n + m) 0 :=
  (D.tensor (PlanarMatching.id m)).comp (nestedCap m)

private theorem rel_of_eq {L : PlanarMatching n m} {U : PlanarMatching m k}
    {a b a' b' : Fin n ⊕ (Fin m ⊕ Fin k)} (h : (stackSetoid L U).r a b) (ha : a = a')
    (hb : b = b') : (stackSetoid L U).r a' b' :=
  ha ▸ hb ▸ h

theorem rev_castAdd_self (j : Fin m) : (Fin.castAdd m j).rev = Fin.natAdd m j.rev :=
  Fin.ext (by simp; omega)

theorem rev_natAdd_self (j : Fin m) : (Fin.natAdd m j).rev = Fin.castAdd m j.rev :=
  Fin.ext (by simp; omega)

theorem bend_rel_middle (D : PlanarMatching n m) (j : Fin m) :
    (stackSetoid (D.tensor (PlanarMatching.id m)) (nestedCap m)).r (inr (inl (Fin.castAdd m j)))
      (outer (inl (bentPoint (inr j : Fin n ⊕ Fin m)))) := by
  refine .trans _ _ _ (stackSetoid_rel_upper _ (nestedCap m) (inl (Fin.castAdd m j))) ?_
  have h := stackSetoid_rel_lower (D.tensor (PlanarMatching.id m)) (nestedCap m)
    (tensorEquiv n m m m (inr (inr j.rev)))
  rw [tensor_partner] at h
  rw [nestedCap_partner, rev_castAdd_self]
  exact rel_of_eq h rfl (congrArg inl (Fin.ext (by simp [bentPoint]; omega)))

theorem bend_partner (D : PlanarMatching n m) (x : Fin n ⊕ Fin m) :
    D.bend.partner (inl (bentPoint x)) = inl (bentPoint (D.partner x)) := by
  let g : Fin n ⊕ Fin m → Fin (n + m) ⊕ (Fin (m + m) ⊕ Fin 0) :=
    fun z => (tensorEquiv n m m m (inl z)).map id inl
  have hg : ∀ z, (stackSetoid (D.tensor (PlanarMatching.id m)) (nestedCap m)).r (g z)
      (outer (inl (bentPoint z))) := by
    rintro (i | j)
    · exact .refl _
    · exact bend_rel_middle D j
  refine (stackPartner_eq_iff _ _).2 ⟨fun h => D.partner_ne x ?_, ?_⟩
  · exact boundaryPosition_injective (congrArg Fin.val (inl_injective h))
  · refine .trans _ _ _ (.symm _ _ (hg x)) (.trans _ _ _ ?_ (hg _))
    have h := stackSetoid_rel_lower (D.tensor (PlanarMatching.id m)) (nestedCap m)
      (tensorEquiv n m m m (inl x))
    rwa [tensor_partner] at h

theorem loopCount_tensor_id_nestedCap (D : PlanarMatching n m) :
    loopCount (D.tensor (PlanarMatching.id m)) (nestedCap m) = 0 := by
  refine loopCount_eq_zero fun j => ?_
  induction j using Fin.addCases with
  | left j => exact ⟨_, bend_rel_middle D j⟩
  | right j =>
    have h := stackSetoid_rel_lower (D.tensor (PlanarMatching.id m)) (nestedCap m)
      (tensorEquiv n m m m (inr (inr j)))
    rw [tensor_partner] at h
    exact ⟨inl (Fin.natAdd n j), h⟩

theorem id_tensor_rel_middle (D : PlanarMatching n m) (j : Fin m) :
    (stackSetoid ((PlanarMatching.id m).tensor D) (nestedCap m)).r (inr (inl (Fin.natAdd m j)))
      (outer (inl (Fin.castAdd n j.rev))) := by
  refine .trans _ _ _ (stackSetoid_rel_upper _ (nestedCap m) (inl (Fin.natAdd m j))) ?_
  have h := stackSetoid_rel_lower ((PlanarMatching.id m).tensor D) (nestedCap m)
    (tensorEquiv m m n m (inl (inr j.rev)))
  rw [tensor_partner] at h
  rw [nestedCap_partner, rev_natAdd_self]
  exact h

theorem loopCount_id_tensor_nestedCap (D : PlanarMatching n m) :
    loopCount ((PlanarMatching.id m).tensor D) (nestedCap m) = 0 := by
  refine loopCount_eq_zero fun j => ?_
  induction j using Fin.addCases with
  | left j =>
    have h := stackSetoid_rel_lower ((PlanarMatching.id m).tensor D) (nestedCap m)
      (tensorEquiv m m n m (inl (inr j)))
    rw [tensor_partner] at h
    exact ⟨inl (Fin.castAdd n j), h⟩
  | right j => exact ⟨_, id_tensor_rel_middle D j⟩

/-- Bending on the other side gives the diagram turned by a half turn. -/
theorem id_tensor_comp_nestedCap (D : PlanarMatching n m) :
    ((PlanarMatching.id m).tensor D).comp (nestedCap m) = D.rotate.bend := by
  refine comp_eq_of_forall fun x => ?_
  rcases x with i | i
  swap
  · exact i.elim0
  obtain ⟨y, rfl⟩ := bentPoint_surjective i
  obtain ⟨z, rfl⟩ : ∃ z : Fin n ⊕ Fin m, (z.map Fin.rev Fin.rev).swap = y :=
    ⟨y.swap.map Fin.rev Fin.rev, by rcases y with j | j <;> simp⟩
  rw [bend_partner, rotate_partner]
  let g : Fin n ⊕ Fin m → Fin (m + n) ⊕ (Fin (m + m) ⊕ Fin 0) :=
    fun z => (tensorEquiv m m n m (inr z)).map id inl
  have hg : ∀ z, (stackSetoid ((PlanarMatching.id m).tensor D) (nestedCap m)).r (g z)
      (outer (inl (bentPoint (z.map Fin.rev Fin.rev).swap))) := by
    rintro (i | j)
    · rw [show outer (inl (bentPoint ((inl i : Fin n ⊕ Fin m).map Fin.rev Fin.rev).swap)) =
          g (inl i) from congrArg inl (Fin.ext (by simp [bentPoint]; omega))]
    · rw [show bentPoint ((inr j : Fin n ⊕ Fin m).map Fin.rev Fin.rev).swap = Fin.castAdd n j.rev
        from Fin.ext (by simp [bentPoint])]
      exact id_tensor_rel_middle D j
  refine .trans _ _ _ (.symm _ _ (hg z)) (.trans _ _ _ ?_ (hg _))
  have h := stackSetoid_rel_lower ((PlanarMatching.id m).tensor D) (nestedCap m)
    (tensorEquiv m m n m (inr z))
  rwa [tensor_partner] at h

/-- Closing a bent diagram with nested cups closes up its strands. -/
theorem loopCount_nestedCup_bend (D : PlanarMatching n n) :
    loopCount (nestedCup n) D.bend = D.closureCount := by
  have hrev : ∀ x : Fin n ⊕ Fin n, (bentPoint x).rev = bentPoint x.swap := by
    rintro (i | i) <;> simp [bentPoint, Fin.ext_iff] <;> omega
  let g : Fin n ⊕ Fin n → Fin 0 ⊕ (Fin (n + n) ⊕ Fin 0) := fun x => inr (inl (bentPoint x))
  have hg : Bijective g := by
    refine ⟨fun x y h => boundaryPosition_injective ?_, ?_⟩
    · exact congrArg Fin.val (inl_injective (inr_injective h))
    · rintro (i | j | l)
      · exact i.elim0
      · obtain ⟨x, rfl⟩ := bentPoint_surjective j
        exact ⟨x, rfl⟩
      · exact l.elim0
  have hlow : ∀ x, (nestedCup n).lowerStep (k := 0) (g x) = g x.swap := fun x => by
    simp [g, lowerStep, hrev]
  have hupp : ∀ x, D.bend.upperStep (g x) = g (D.partner x) := fun x => by
    simp [g, upperStep, bend_partner]
  have key : ∀ x y, (stackSetoid (nestedCup n) D.bend).r (g x) (g y) ↔
      (closureSetoid D).r x y := by
    refine fun x y => ⟨fun h => ?_, fun h => ?_⟩
    · let e := Equiv.ofBijective g hg
      have := Setoid.eqvGen_le (s := Setoid.comap e.symm (closureSetoid D)) (r := fun a b =>
        (nestedCup n).lowerStep a = b ∨ D.bend.upperStep a = b) ?_ h
      · have hx : ∀ x, e.symm (g x) = x := e.symm_apply_apply
        change (closureSetoid D).r (e.symm (g x)) (e.symm (g y)) at this
        rwa [hx, hx] at this
      intro a b hab
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      change (closureSetoid D).r (e.symm (e a)) (e.symm (e b))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      refine .rel _ _ (hab.symm.imp (fun h => hg.1 ?_) (fun h => hg.1 ?_))
      exacts [(hupp a).symm.trans h, (hlow a).symm.trans h]
    · refine Setoid.eqvGen_le (s := Setoid.comap g (stackSetoid (nestedCup n) D.bend)) ?_ h
      rintro a b (rfl | rfl)
      exacts [.rel _ _ (.inr (hupp a)), .rel _ _ (.inl (hlow a))]
  rw [loopCount, closureCount, Nat.card_congr (Equiv.subtypeUnivEquiv
    fun _ x => x.elim (fun i => i.elim0) (fun i => i.elim0))]
  exact (Nat.card_congr (Quotient.congr (Equiv.ofBijective g hg) fun x y => (key x y).symm)).symm

theorem nestedCup_comp_bend (D : PlanarMatching n n) :
    (nestedCup n).comp D.bend = PlanarMatching.id 0 :=
  PlanarMatching.ext (funext fun x => x.elim Fin.elim0 Fin.elim0)

/-- A strand bent round a nested cap and a nested cup is straight. -/
theorem id_tensor_nestedCup_comp (n : ℕ) :
    ((PlanarMatching.id n).tensor (nestedCup n)).comp
        (((nestedCap n).tensor (PlanarMatching.id n)).cast (add_assoc n n n) rfl) =
      (PlanarMatching.id n).cast (add_zero n).symm (zero_add n).symm ∧
    loopCount ((PlanarMatching.id n).tensor (nestedCup n))
        (((nestedCap n).tensor (PlanarMatching.id n)).cast (add_assoc n n n) rfl) = 0 := by
  set L := (PlanarMatching.id n).tensor (nestedCup n)
  set U := ((nestedCap n).tensor (PlanarMatching.id n)).cast (add_assoc n n n) rfl
  have upp : ∀ z, (stackSetoid L U).r
      (inr ((tensorEquiv (n + n) 0 n n z).map (Fin.cast (add_assoc n n n)) id))
      (inr ((tensorEquiv (n + n) 0 n n (z.map (nestedCap n).partner Sum.swap)).map
        (Fin.cast (add_assoc n n n)) id)) := fun z => by
    have h := stackSetoid_rel_upper L U
      ((tensorEquiv (n + n) 0 n n z).map (Fin.cast (add_assoc n n n)) (Fin.cast rfl))
    rwa [cast_partner, tensor_partner] at h
  have low : ∀ z, (stackSetoid L U).r ((tensorEquiv n n 0 (n + n) z).map id inl)
      ((tensorEquiv n n 0 (n + n) (z.map Sum.swap (nestedCup n).partner)).map id inl) := fun z => by
    have h := stackSetoid_rel_lower L U (tensorEquiv n n 0 (n + n) z)
    rwa [tensor_partner] at h
  have top : ∀ j : Fin n, (stackSetoid L U).r (inr (inl (Fin.natAdd n (Fin.natAdd n j))))
      (outer (inr (Fin.natAdd 0 j))) := fun j => by
    convert upp (inr (inl j)) using 1
    · simp [tensorEquiv, Fin.ext_iff]; omega
    · simp [tensorEquiv, outer]
  have right : ∀ j : Fin n, (stackSetoid L U).r
      (inr (inl (Fin.natAdd n (Fin.castAdd n j.rev))))
      (inr (inl (Fin.natAdd n (Fin.natAdd n j)))) := fun j => by
    convert low (inr (inr (Fin.castAdd n j.rev))) using 1
    · simp [tensorEquiv]
    · simp [tensorEquiv, Fin.ext_iff]
      omega
  have left : ∀ j : Fin n, (stackSetoid L U).r (inr (inl (Fin.castAdd (n + n) j)))
      (inr (inl (Fin.natAdd n (Fin.castAdd n j.rev)))) := fun j => by
    convert upp (inl (inl (Fin.castAdd n j))) using 1
    · simp [tensorEquiv, Fin.ext_iff]
    · simp [tensorEquiv, Fin.ext_iff]
      omega
  have bottom : ∀ j : Fin n, (stackSetoid L U).r (outer (inl (Fin.castAdd 0 j)))
      (inr (inl (Fin.castAdd (n + n) j))) := fun j => low (inl (inl j))
  have path : ∀ j : Fin n, (stackSetoid L U).r (outer (inl (Fin.castAdd 0 j)))
      (outer (inr (Fin.natAdd 0 j))) := fun j =>
    .trans _ _ _ (bottom j) (.trans _ _ _ (left j) (.trans _ _ _ (right j) (top j)))
  refine ⟨comp_eq_of_forall fun x => ?_, loopCount_eq_zero fun a => ?_⟩
  · have hx : ∃ z : Fin n ⊕ Fin n,
        z.map (Fin.cast (add_zero n).symm) (Fin.cast (zero_add n).symm) = x :=
      ⟨x.map (Fin.cast (add_zero n)) (Fin.cast (zero_add n)), by rcases x <;> rfl⟩
    obtain ⟨z, rfl⟩ := hx
    rw [cast_partner, id_partner]
    rcases z with j | j
    · exact rel_of_eq (path j) rfl (congrArg _ (congrArg inr (Fin.ext (by simp))))
    · exact .symm _ _ (rel_of_eq (path j) (congrArg _ (congrArg inl (Fin.ext (by simp))))
        (congrArg _ (congrArg inr (Fin.ext (by simp)))))
  · induction a using Fin.addCases with
    | left j => exact ⟨_, .symm _ _ (bottom j)⟩
    | right a =>
      induction a using Fin.addCases with
      | left j =>
        refine ⟨_, .trans _ _ _ ?_ (top j.rev)⟩
        exact rel_of_eq (right j.rev) (by simp) rfl
      | right j => exact ⟨_, top j⟩

theorem reflect_tensor {n' m' : ℕ} (D : PlanarMatching n m) (E : PlanarMatching n' m') :
    (D.tensor E).reflect = D.reflect.tensor E.reflect := by
  refine PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨z, rfl⟩ := (tensorEquiv m n m' n').surjective x
  have h : ∀ w : (Fin m ⊕ Fin n) ⊕ (Fin m' ⊕ Fin n'),
      (tensorEquiv m n m' n' w).swap = tensorEquiv n m n' m' (w.map Sum.swap Sum.swap) := by
    rintro ((i | i) | (i | i)) <;> rfl
  rw [reflect_partner, h, tensor_partner, tensor_partner,
    ← Sum.swap_swap (tensorEquiv m n m' n' _), h]
  rcases z with z | z <;> simp

theorem reflect_cast {n' m' : ℕ} (hn : n = n') (hm : m = m') (D : PlanarMatching n m) :
    (D.cast hn hm).reflect = D.reflect.cast hm hn := by
  subst hn hm
  rfl

theorem comp_cast_eq {n' m' k' : ℕ} (D : PlanarMatching n m) (E : PlanarMatching m' k)
    (hn : n = n') (hm : m = m') (hk : k = k') :
    (D.cast hn hm).comp (E.cast rfl hk) = (D.comp (E.cast hm.symm rfl)).cast hn hk ∧
      loopCount (D.cast hn hm) (E.cast rfl hk) = loopCount D (E.cast hm.symm rfl) := by
  subst hn hm hk
  exact ⟨rfl, rfl⟩

/-- The mirror image of `id_tensor_nestedCup_comp`. -/
theorem nestedCup_tensor_id_comp (n : ℕ) :
    ((nestedCup n).tensor (PlanarMatching.id n)).comp
        (((PlanarMatching.id n).tensor (nestedCap n)).cast (add_assoc n n n).symm rfl) =
      (PlanarMatching.id n).cast (zero_add n).symm (add_zero n).symm ∧
    loopCount ((nestedCup n).tensor (PlanarMatching.id n))
        (((PlanarMatching.id n).tensor (nestedCap n)).cast (add_assoc n n n).symm rfl) = 0 := by
  obtain ⟨h₁, h₂⟩ := id_tensor_nestedCup_comp n
  rw [← loopCount_reflect] at h₂
  replace h₁ := congrArg reflect h₁
  rw [reflect_comp] at h₁
  simp only [reflect_cast, reflect_tensor, reflect_id, nestedCap, reflect_reflect] at h₁ h₂ ⊢
  obtain ⟨h₃, h₄⟩ := comp_cast_eq ((nestedCup n).tensor (PlanarMatching.id n))
    ((PlanarMatching.id n).tensor (nestedCup n).reflect) rfl (add_assoc n n n) rfl
  exact ⟨(h₃.symm.trans h₁), h₄.symm.trans h₂⟩

end Canon.PlanarMatching
