/-
Flips of gluings of triangles.
-/
import Canon.Lemmas.Topology.TriangleGluing.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Flips

Two triangles `(a, b, c)` and `(a, b, d)`, glued along the side `a b` that is opposite their
corner `2`, are replaced by the triangles `(d, b, c)` and `(a, d, c)`.  The vertices and the
sphere property are kept, and the degree of a vertex changes by the number of its occurrences
among `c, d` less that among `a, b`.
-/

open Equiv Finset

namespace ClosedTriangleGluing

variable {τ : Type}

/-- The two triangles `inr 0` and `inr 1` share their sides `2` by the identity of the corners. -/
structure CanFlip (L : ClosedTriangleGluing (τ ⊕ Fin 2)) : Prop where
  /-- The shared sides are glued to each other. -/
  shared : L.partner (.inr 0, 2) = (.inr 1, 2)
  /-- They are glued by the identity. -/
  shared_map : L.map (.inr 0, 2) = 1

/-- A side of the two triangles that is not shared. -/
def IsOuter (s : (τ ⊕ Fin 2) × Fin 3) : Prop :=
  s.1.isRight → s.2 ≠ 2

/-- A side of the new triangles that is not the new diagonal. -/
def IsNewOuter : (τ ⊕ Fin 2) × Fin 3 → Prop
  | (.inl _, _) => True
  | (.inr i, a) => a ≠ ![1, 0] i

/-- The side after the flip that an outer side becomes, with the relabelling of its corners. -/
def flipTo : (τ ⊕ Fin 2) × Fin 3 → ((τ ⊕ Fin 2) × Fin 3) × Perm (Fin 3)
  | (.inl t, a) => ((.inl t, a), 1)
  | (.inr i, k) =>
    ((.inr (![0, 1, 0] k), ![k, 2] i), ![1, swap k 2] i)

/-- The side before the flip that an outer side after it comes from, with the relabelling of its
corners. -/
def flipBack : (τ ⊕ Fin 2) × Fin 3 → ((τ ⊕ Fin 2) × Fin 3) × Perm (Fin 3)
  | (.inl t, a) => ((.inl t, a), 1)
  | (.inr i, a) =>
    if a = 2 then ((.inr 1, i.castSucc), swap i.castSucc 2) else ((.inr 0, a), 1)

/-- An outer side becomes an outer side and comes back from it. -/
theorem flipBack_flipTo {s : (τ ⊕ Fin 2) × Fin 3} (h : IsOuter s) :
    IsNewOuter (flipTo s).1 ∧ flipBack (flipTo s).1 = (s, (flipTo s).2⁻¹) ∧
      (flipTo s).2 s.2 = (flipTo s).1.2 := by
  obtain ⟨t | i, a⟩ := s
  · simp [flipTo, flipBack, IsNewOuter]
  · have ha : a ≠ 2 := h rfl
    fin_cases i <;> fin_cases a <;> simp [flipTo, flipBack, IsNewOuter] at ha ⊢

/-- An outer side after the flip comes from an outer side and becomes it. -/
theorem flipTo_flipBack {s : (τ ⊕ Fin 2) × Fin 3} (h : IsNewOuter s) :
    IsOuter (flipBack s).1 ∧ flipTo (flipBack s).1 = (s, (flipBack s).2⁻¹) ∧
      (flipBack s).2 s.2 = (flipBack s).1.2 := by
  obtain ⟨t | i, a⟩ := s
  · simp [flipTo, flipBack, IsOuter]
  · fin_cases i <;> fin_cases a <;> simp [flipTo, flipBack, IsOuter, IsNewOuter] at h ⊢

variable {L : ClosedTriangleGluing (τ ⊕ Fin 2)}

/-- The other shared side is glued back. -/
theorem CanFlip.shared' (h : L.CanFlip) :
    L.partner (.inr 1, 2) = (.inr 0, 2) ∧ L.map (.inr 1, 2) = 1 := by
  rw [← h.shared, L.partner_partner, L.map_partner, h.shared_map, inv_one]
  exact ⟨rfl, rfl⟩

/-- The partner of an outer side is outer. -/
theorem CanFlip.isOuter_partner (h : L.CanFlip) {s : (τ ⊕ Fin 2) × Fin 3} (hs : IsOuter s) :
    IsOuter (L.partner s) := by
  intro hr ha
  obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
  have hp : L.partner s = (.inr i, 2) := Prod.ext hi ha
  have := L.partner_partner s
  rw [hp] at this
  fin_cases i
  · exact hs (by rw [← this]; exact congrArg (fun x => x.1.isRight) h.shared)
      (by rw [← this]; exact congrArg Prod.snd h.shared)
  · exact hs (by rw [← this]; exact congrArg (fun x => x.1.isRight) h.shared'.1)
      (by rw [← this]; exact congrArg Prod.snd h.shared'.1)

open Classical in
/-- The gluing after the flip. -/
noncomputable def CanFlip.flip (h : L.CanFlip) : ClosedTriangleGluing (τ ⊕ Fin 2) where
  partner s :=
    if IsNewOuter s then (flipTo (L.partner (flipBack s).1)).1
    else if s.1 = .inr 0 then (.inr 1, 0) else (.inr 0, 1)
  map s :=
    if IsNewOuter s then
      (flipTo (L.partner (flipBack s).1)).2 * L.map (flipBack s).1 * (flipBack s).2
    else swap 0 1
  partner_partner s := by
    by_cases hs : IsNewOuter s
    · obtain ⟨h1, h2, h3⟩ := flipTo_flipBack hs
      obtain ⟨k1, k2, -⟩ := flipBack_flipTo (h.isOuter_partner h1)
      simp [hs, k1, k2, L.partner_partner, h2]
    · obtain ⟨t | i, a⟩ := s
      · simp [IsNewOuter] at hs
      · fin_cases i <;> fin_cases a <;> simp [IsNewOuter] at hs ⊢
  partner_ne s := by
    by_cases hs : IsNewOuter s
    · obtain ⟨h1, h2, h3⟩ := flipTo_flipBack hs
      obtain ⟨k1, k2, -⟩ := flipBack_flipTo (h.isOuter_partner h1)
      intro he
      simp only [hs, if_true] at he
      have := congrArg (fun x => (flipBack x).1) he
      simp only [k2] at this
      exact L.partner_ne _ this
    · obtain ⟨t | i, a⟩ := s
      · simp [IsNewOuter] at hs
      · fin_cases i <;> fin_cases a <;> simp [IsNewOuter] at hs ⊢
  map_self s := by
    by_cases hs : IsNewOuter s
    · obtain ⟨h1, h2, h3⟩ := flipTo_flipBack hs
      obtain ⟨-, -, k3⟩ := flipBack_flipTo (h.isOuter_partner h1)
      simp [hs, h3, L.map_self, k3]
    · obtain ⟨t | i, a⟩ := s
      · simp [IsNewOuter] at hs
      · fin_cases i <;> fin_cases a <;> simp [IsNewOuter] at hs ⊢
  map_partner s := by
    by_cases hs : IsNewOuter s
    · obtain ⟨h1, h2, h3⟩ := flipTo_flipBack hs
      obtain ⟨k1, k2, -⟩ := flipBack_flipTo (h.isOuter_partner h1)
      simp [hs, k1, k2, L.partner_partner, h2, L.map_partner, mul_assoc]
    · obtain ⟨t | i, a⟩ := s
      · simp [IsNewOuter] at hs
      · fin_cases i <;> fin_cases a <;> simp [IsNewOuter] at hs ⊢

/-- The gluing after the flip at an outer side. -/
theorem CanFlip.flip_flipTo (h : L.CanFlip) {s : (τ ⊕ Fin 2) × Fin 3} (hs : IsOuter s) :
    h.flip.partner (flipTo s).1 = (flipTo (L.partner s)).1 ∧
      h.flip.map (flipTo s).1 = (flipTo (L.partner s)).2 * L.map s * (flipTo s).2⁻¹ := by
  obtain ⟨h1, h2, -⟩ := flipBack_flipTo hs
  simp [CanFlip.flip, h1, h2]

/-- The new diagonal. -/
theorem CanFlip.flip_diagonal (h : L.CanFlip) :
    h.flip.partner (.inr 0, 1) = (.inr 1, 0) ∧ h.flip.map (.inr 0, 1) = swap 0 1 ∧
      h.flip.partner (.inr 1, 0) = (.inr 0, 1) ∧ h.flip.map (.inr 1, 0) = swap 0 1 := by
  simp [CanFlip.flip, IsNewOuter]

/-- The corner after the flip at the same vertex. -/
def cornerTo : (τ ⊕ Fin 2) × Fin 3 → (τ ⊕ Fin 2) × Fin 3
  | (.inl t, b) => (.inl t, b)
  | (.inr i, b) =>
    ![![(.inr 1, 0), (.inr 0, 1), (.inr 0, 2)], ![(.inr 1, 0), (.inr 0, 1), (.inr 0, 0)]] i b

/-- The corner before the flip at the same vertex. -/
def cornerBack : (τ ⊕ Fin 2) × Fin 3 → (τ ⊕ Fin 2) × Fin 3
  | (.inl t, b) => (.inl t, b)
  | (.inr i, b) =>
    ![![(.inr 1, 2), (.inr 0, 1), (.inr 0, 2)], ![(.inr 0, 0), (.inr 1, 2), (.inr 0, 2)]] i b

/-- The two old triangles agree on the shared side. -/
theorem CanFlip.vertexAt_shared (h : L.CanFlip) {b : Fin 3} (hb : b ≠ 2) :
    L.vertexAt (.inr 1, b) = L.vertexAt (.inr 0, b) := by
  simpa [h.shared, h.shared_map] using L.vertexAt_map (t := .inr 0) hb.symm

/-- The two new triangles agree on the new diagonal. -/
theorem CanFlip.vertexAt_diagonal (h : L.CanFlip) :
    h.flip.vertexAt (.inr 1, 1) = h.flip.vertexAt (.inr 0, 0) ∧
      h.flip.vertexAt (.inr 1, 2) = h.flip.vertexAt (.inr 0, 2) := by
  refine ⟨?_, ?_⟩
  · simpa [h.flip_diagonal.1, h.flip_diagonal.2.1] using
      h.flip.vertexAt_map (t := .inr 0) (a := 1) (b := 0) (by decide)
  · simpa [h.flip_diagonal.1, h.flip_diagonal.2.1, Equiv.swap_apply_def] using
      h.flip.vertexAt_map (t := .inr 0) (a := 1) (b := 2) (by decide)

/-- An end of an outer side keeps its vertex. -/
theorem CanFlip.vertexAt_cornerTo (h : L.CanFlip) {s : (τ ⊕ Fin 2) × Fin 3} (hs : IsOuter s)
    {b : Fin 3} (hb : s.2 ≠ b) :
    h.flip.vertexAt ((flipTo s).1.1, (flipTo s).2 b) = h.flip.vertexAt (cornerTo (s.1, b)) := by
  obtain ⟨t | i, a⟩ := s
  · rfl
  · have ha : a ≠ 2 := hs rfl
    obtain ⟨d1, d2⟩ := h.vertexAt_diagonal
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [flipTo, cornerTo, d1, d2] at ha hb ⊢ <;> simp [Equiv.swap_apply_def, *]

/-- An end of an outer side after the flip keeps its vertex. -/
theorem CanFlip.vertexAt_cornerBack (h : L.CanFlip) {s : (τ ⊕ Fin 2) × Fin 3}
    (hs : IsNewOuter s) {b : Fin 3} (hb : s.2 ≠ b) :
    L.vertexAt ((flipBack s).1.1, (flipBack s).2 b) = L.vertexAt (cornerBack (s.1, b)) := by
  obtain ⟨t | i, a⟩ := s
  · rfl
  · have d1 := h.vertexAt_shared (b := 0) (by decide)
    have d2 := h.vertexAt_shared (b := 1) (by decide)
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [flipBack, cornerBack, IsNewOuter, d1, d2] at hs hb ⊢ <;>
      simp [Equiv.swap_apply_def, *]

/-- The vertices after a flip are the vertices before it. -/
noncomputable def CanFlip.vertexEquiv (h : L.CanFlip) : L.Vertex ≃ h.flip.Vertex where
  toFun := Quot.lift (fun c => h.flip.vertexAt (cornerTo c)) fun c d hcd => by
    obtain ⟨a, ha, rfl⟩ := hcd
    by_cases hs : IsOuter (c.1, a)
    · change h.flip.vertexAt (cornerTo c) = _
      rw [← h.vertexAt_cornerTo (h.isOuter_partner hs) (L.map_ne ha),
        ← Prod.mk.eta (p := c), ← h.vertexAt_cornerTo hs ha]
      obtain ⟨h1, h2⟩ := h.flip_flipTo hs
      have hne : (flipTo (c.1, a)).1.2 ≠ (flipTo (c.1, a)).2 c.2 := by
        rw [← (flipBack_flipTo hs).2.2]
        exact fun he => ha ((flipTo (c.1, a)).2.injective he)
      have := h.flip.vertexAt_map (t := (flipTo (c.1, a)).1.1) hne
      rw [Prod.mk.eta, h1, h2] at this
      simpa using this.symm
    · simp only [IsOuter, Classical.not_imp, not_not] at hs
      obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hs.1
      obtain ⟨c1, c2⟩ := c
      simp only at hi hs ha
      obtain rfl := hi
      obtain rfl := hs.2
      fin_cases i <;> fin_cases c2 <;>
        simp [cornerTo, h.shared, h.shared_map, h.shared'] at ha ⊢
  invFun := Quot.lift (fun c => L.vertexAt (cornerBack c)) fun c d hcd => by
    obtain ⟨a, ha, rfl⟩ := hcd
    by_cases hs : IsNewOuter (c.1, a)
    · obtain ⟨h1, h2, h3⟩ := flipTo_flipBack hs
      obtain ⟨k1, k2, k3⟩ := flipBack_flipTo (h.isOuter_partner h1)
      rw [← Prod.mk.eta (p := c), ← h.vertexAt_cornerBack hs ha,
        ← h.vertexAt_cornerBack (s := h.flip.partner (c.1, a))
          (by simpa [CanFlip.flip, hs] using k1) (h.flip.map_ne ha)]
      have hne : (flipBack (c.1, a)).1.2 ≠ (flipBack (c.1, a)).2 c.2 := by
        rw [← h3]
        exact fun he => ha ((flipBack (c.1, a)).2.injective he)
      have := L.vertexAt_map (t := (flipBack (c.1, a)).1.1) hne
      rw [Prod.mk.eta] at this
      simpa [CanFlip.flip, hs, k2, mul_assoc] using this.symm
    · obtain ⟨t | i, b⟩ := c
      · simp [IsNewOuter] at hs
      · obtain ⟨d0, d1, d2, d3⟩ := h.flip_diagonal
        fin_cases i <;> fin_cases a <;> fin_cases b <;>
          simp [cornerBack, IsNewOuter, d0, d1, d2, d3, Equiv.swap_apply_def] at hs ha ⊢
  left_inv v := by
    obtain ⟨⟨t | i, b⟩, rfl⟩ := L.exists_vertexAt v
    · rfl
    · change L.vertexAt (cornerBack (cornerTo _)) = _
      fin_cases i <;> fin_cases b <;>
        simp [cornerTo, cornerBack, h.vertexAt_shared]
  right_inv v := by
    obtain ⟨⟨t | i, b⟩, rfl⟩ := h.flip.exists_vertexAt v
    · rfl
    · change h.flip.vertexAt (cornerTo (cornerBack _)) = _
      fin_cases i <;> fin_cases b <;>
        simp [cornerTo, cornerBack, h.vertexAt_diagonal]

/-- The vertex at a corner, followed through the flip. -/
theorem CanFlip.vertexEquiv_vertexAt (h : L.CanFlip) (c : (τ ⊕ Fin 2) × Fin 3) :
    h.vertexEquiv (L.vertexAt c) = h.flip.vertexAt (cornerTo c) :=
  rfl

/-- The vertex at a corner after the flip, followed back. -/
theorem CanFlip.vertexEquiv_symm_vertexAt (h : L.CanFlip) (c : (τ ⊕ Fin 2) × Fin 3) :
    h.vertexEquiv.symm (h.flip.vertexAt c) = L.vertexAt (cornerBack c) :=
  rfl

/-- A flip keeps a sphere. -/
theorem CanFlip.isSphere_flip (h : L.CanFlip) (hL : L.IsSphere) : h.flip.IsSphere where
  euler := by rw [← Nat.card_congr h.vertexEquiv, hL.euler]
  connected := by
    let g : τ ⊕ Fin 2 → τ ⊕ Fin 2 := Sum.elim Sum.inl fun _ => .inr 0
    have hd : h.flip.Adjacent (.inr 0) (.inr 1) := ⟨1, by rw [h.flip_diagonal.1]⟩
    have hg : ∀ x, Relation.ReflTransGen h.flip.Adjacent (g x) x ∧
        Relation.ReflTransGen h.flip.Adjacent x (g x) := by
      rintro (t | i)
      · exact ⟨.refl, .refl⟩
      · fin_cases i
        · exact ⟨.refl, .refl⟩
        · exact ⟨.single hd, .single hd.symm⟩
    have hto : ∀ s : (τ ⊕ Fin 2) × Fin 3, g (flipTo s).1.1 = g s.1 := by
      rintro ⟨t | i, a⟩ <;> rfl
    intro x y
    have key : Relation.ReflTransGen h.flip.Adjacent (g x) (g y) := by
      induction hL.connected x y with
      | refl => exact .refl
      | @tail u v _ huv ih =>
        refine ih.trans ?_
        obtain ⟨a, rfl⟩ := huv
        by_cases hs : IsOuter (u, a)
        · have hadj : h.flip.Adjacent (flipTo (u, a)).1.1 (flipTo (L.partner (u, a))).1.1 :=
            ⟨(flipTo (u, a)).1.2, by rw [Prod.mk.eta, (h.flip_flipTo hs).1]⟩
          rw [← hto (L.partner (u, a)), ← hto (u, a)]
          exact ((hg _).1.tail hadj).trans (hg _).2
        · simp only [IsOuter, Classical.not_imp, not_not] at hs
          obtain ⟨i, rfl⟩ := Sum.isRight_iff.1 hs.1
          obtain rfl := hs.2
          fin_cases i <;> simp [h.shared, h.shared'.1, g] <;> exact .refl
    exact ((hg x).2.trans key).trans (hg y).1

open Classical in
/-- One if the corner is at the vertex, zero otherwise. -/
noncomputable def occurs {α : Type} (M : ClosedTriangleGluing α) (v : M.Vertex)
    (c : α × Fin 3) : ℕ :=
  if M.vertexAt c = v then 1 else 0

/-- A corner at the vertex occurs once. -/
theorem occurs_eq_one {α : Type} {M : ClosedTriangleGluing α} {v : M.Vertex} {c : α × Fin 3}
    (h : M.vertexAt c = v) : M.occurs v c = 1 :=
  if_pos h

/-- A corner elsewhere does not occur. -/
theorem occurs_eq_zero {α : Type} {M : ClosedTriangleGluing α} {v : M.Vertex} {c : α × Fin 3}
    (h : M.vertexAt c ≠ v) : M.occurs v c = 0 :=
  if_neg h

/-- The degree as a sum over the corners of the triangles. -/
theorem degree_eq_sum {α : Type} [Fintype α] (M : ClosedTriangleGluing α) (v : M.Vertex) :
    M.degree v = ∑ t, ∑ b, M.occurs v (t, b) := by
  classical
  rw [degree, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Fintype.sum_prod_type',
    Finset.card_filter]
  exact Finset.sum_congr rfl fun c _ => by simp [occurs]

/-- A corner after the flip is at a vertex as the corner that it comes from is. -/
theorem CanFlip.occurs_flip (h : L.CanFlip) (v : L.Vertex) (c : (τ ⊕ Fin 2) × Fin 3) :
    h.flip.occurs (h.vertexEquiv v) c = L.occurs v (cornerBack c) := by
  unfold occurs
  congr 1
  rw [← h.vertexEquiv_symm_vertexAt, Equiv.symm_apply_eq]

/-- The change of the degree of a vertex under a flip. -/
theorem CanFlip.degree_flip [Finite τ] (h : L.CanFlip) (v : L.Vertex) :
    h.flip.degree (h.vertexEquiv v) + L.occurs v (.inr 0, 0) + L.occurs v (.inr 0, 1) =
      L.degree v + L.occurs v (.inr 0, 2) + L.occurs v (.inr 1, 2) := by
  have := Fintype.ofFinite τ
  have s : ∀ b : Fin 3, b ≠ 2 → L.occurs v (.inr 1, b) = L.occurs v (.inr 0, b) := fun b hb => by
    unfold occurs
    rw [h.vertexAt_shared hb]
  simp only [degree_eq_sum, h.occurs_flip, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fin.sum_univ_three, cornerBack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, s 0 (by decide), s 1 (by decide)]
  omega

/-- A loop-free vertex stays loop-free under a flip, unless it is at both new ends. -/
theorem CanFlip.isLoopFree_flip (h : L.CanFlip) {v : L.Vertex} (hv : L.IsLoopFree v)
    (hcd : L.vertexAt (.inr 0, 2) = v → L.vertexAt (.inr 1, 2) ≠ v) :
    h.flip.IsLoopFree (h.vertexEquiv v) := by
  intro t b b' hb hb'
  rw [← Equiv.symm_apply_eq, h.vertexEquiv_symm_vertexAt] at hb hb'
  obtain t | i := t
  · exact hv _ _ _ hb hb'
  · have s0 := h.vertexAt_shared (b := 0) (by decide)
    have s1 := h.vertexAt_shared (b := 1) (by decide)
    have n01 : L.vertexAt (.inr 0, 0) = v → L.vertexAt (.inr 0, 2) ≠ v :=
      fun e e' => absurd (hv _ _ _ e e') (by decide)
    have n12 : L.vertexAt (.inr 0, 1) = v → L.vertexAt (.inr 0, 2) ≠ v :=
      fun e e' => absurd (hv _ _ _ e e') (by decide)
    have m02 : L.vertexAt (.inr 0, 0) = v → L.vertexAt (.inr 1, 2) ≠ v :=
      fun e e' => absurd (hv _ _ _ (s0.trans e) e') (by decide)
    have m12 : L.vertexAt (.inr 0, 1) = v → L.vertexAt (.inr 1, 2) ≠ v :=
      fun e e' => absurd (hv _ _ _ (s1.trans e) e') (by decide)
    fin_cases i <;> fin_cases b <;> fin_cases b' <;> simp [cornerBack] at hb hb' ⊢ <;>
      first
        | exact absurd hb' (hcd hb) | exact absurd hb (hcd hb')
        | exact absurd hb' (n01 hb) | exact absurd hb (n01 hb')
        | exact absurd hb' (n12 hb) | exact absurd hb (n12 hb')
        | exact absurd hb' (m02 hb) | exact absurd hb (m02 hb')
        | exact absurd hb' (m12 hb) | exact absurd hb (m12 hb')

/-- The mark after the flip that a mark on an outer side becomes. -/
def moveMark (m : Mark (τ ⊕ Fin 2)) : Mark (τ ⊕ Fin 2) :=
  ((flipTo m.1).1, (flipTo m.1).2 m.2)

end ClosedTriangleGluing
