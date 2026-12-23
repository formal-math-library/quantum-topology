/-
Relations between marks that descend along flips and removals.
-/
import Canon.Lemmas.Topology.TriangleGluing.Star

/-!
# Reduction at a vertex

A mark relation is an equivalence between marked edge ends of gluings of triangles that is
carried back along renamings, flips and removals of vertices of degree three, and holds among
all marks of spheres of two triangles.  Two marks with a loop-free vertex away from their edges
are related when the smaller spheres have all their marks related and the vertex can be brought
to degree three.
-/

open Equiv

namespace ClosedTriangleGluing

/-- A relation between the marks of gluings of triangles that descends along renamings, flips and
removals, and holds on spheres of two triangles. -/
structure IsMarkRelation (R : ∀ ⦃α : Type⦄, ClosedTriangleGluing α → Mark α → Mark α → Prop) :
    Prop where
  /-- Every mark is related to itself. -/
  refl : ∀ ⦃α : Type⦄ [Finite α] (L : ClosedTriangleGluing α) (m : Mark α), m.Valid → R L m m
  /-- The relation is symmetric. -/
  symm : ∀ ⦃α : Type⦄ ⦃L : ClosedTriangleGluing α⦄ ⦃m m' : Mark α⦄, R L m m' → R L m' m
  /-- The relation is transitive. -/
  trans : ∀ ⦃α : Type⦄ ⦃L : ClosedTriangleGluing α⦄ ⦃m m' m'' : Mark α⦄,
    R L m m' → R L m' m'' → R L m m''
  /-- A mark is related to itself seen from the other side of its edge. -/
  glue : ∀ ⦃α : Type⦄ [Finite α] (L : ClosedTriangleGluing α) (m : Mark α),
    m.Valid → R L m (L.flipSide m)
  /-- The relation descends from a renamed gluing. -/
  relabel : ∀ ⦃α β : Type⦄ [Finite α] (L : ClosedTriangleGluing α) (e : β ≃ α)
    (π : β → Perm (Fin 3))
    (m m' : Mark α), m.Valid → m'.Valid →
    R (L.relabel e π) (newMark e π m) (newMark e π m') → R L m m'
  /-- The relation descends from a flipped gluing, off the flipped edge. -/
  flip : ∀ ⦃τ : Type⦄ [Finite τ] ⦃L : ClosedTriangleGluing (τ ⊕ Fin 2)⦄ (h : L.CanFlip)
    (m m' : Mark (τ ⊕ Fin 2)), IsOuter m.1 → IsOuter m'.1 → m.Valid → m'.Valid →
    R h.flip (moveMark m) (moveMark m') → R L m m'
  /-- The relation descends from a merged gluing, off the spokes. -/
  merge : ∀ ⦃τ : Type⦄ [Finite τ] ⦃L : ClosedTriangleGluing (τ ⊕ Fin 3)⦄ (h : L.CanMerge)
    (m m' : Mark (τ ⊕ Fin 3)), IsRim m.1 → IsRim m'.1 → m.Valid → m'.Valid →
    R h.merge (sideDown m.1, m.2) (sideDown m'.1, m'.2) → R L m m'
  /-- The relation holds on spheres of two triangles. -/
  base : ∀ ⦃α : Type⦄ [Finite α] (L : ClosedTriangleGluing α), L.IsSphere → Nat.card α = 2 →
    ∀ m m' : Mark α, m.Valid → m'.Valid → R L m m'

variable {α β : Type} {L : ClosedTriangleGluing α}

/-- The side of a renamed gluing that a side becomes. -/
def newSide (e : β ≃ α) (π : β → Perm (Fin 3)) (s : α × Fin 3) : β × Fin 3 :=
  (e.symm s.1, (π (e.symm s.1))⁻¹ s.2)

/-- Renaming sides is injective. -/
theorem newSide_injective (e : β ≃ α) (π : β → Perm (Fin 3)) :
    Function.Injective (newSide e π) := by
  intro s t h
  simp only [newSide, Prod.mk.injEq, e.symm.apply_eq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact Prod.ext h1 ((π _)⁻¹.injective h2)

/-- A renamed mark is valid. -/
theorem Mark.Valid.newMark {m : Mark α} (h : m.Valid) (e : β ≃ α) (π : β → Perm (Fin 3)) :
    (ClosedTriangleGluing.newMark e π m).Valid :=
  fun he => h ((π _)⁻¹.injective he)

/-- Renaming carries glued sides to glued sides. -/
theorem relabel_partner_newSide (e : β ≃ α) (π : β → Perm (Fin 3)) (s : α × Fin 3) :
    (L.relabel e π).partner (newSide e π s) = newSide e π (L.partner s) := by
  simp [relabel, newSide]

/-- Renaming keeps sides on one edge. -/
theorem onEdge_newSide (e : β ≃ α) (π : β → Perm (Fin 3)) {s f : α × Fin 3} :
    (L.relabel e π).OnEdge (newSide e π s) (newSide e π f) ↔ L.OnEdge s f := by
  simp only [OnEdge, relabel_partner_newSide, (newSide_injective e π).eq_iff]

/-- Renaming keeps the ends of sides. -/
theorem isEnd_newSide (e : β ≃ α) (π : β → Perm (Fin 3)) {v : L.Vertex} {s : α × Fin 3} :
    (L.relabel e π).IsEnd ((L.vertexEquiv e π).symm v) (newSide e π s) ↔ L.IsEnd v s := by
  constructor
  · rintro ⟨b, hb, hv⟩
    rw [Equiv.eq_symm_apply, vertexEquiv_vertexAt] at hv
    refine ⟨π (e.symm s.1) b, fun he => hb ?_, by simpa [newSide] using hv⟩
    simp only [newSide, he]
    simp
  · rintro ⟨b, hb, hv⟩
    refine ⟨(π (e.symm s.1))⁻¹ b, fun he => hb ((π _)⁻¹.injective he), ?_⟩
    rw [Equiv.eq_symm_apply, vertexEquiv_vertexAt]
    simpa [newSide] using hv

variable {τ : Type} {K : ClosedTriangleGluing (τ ⊕ Fin 2)}

/-- Outer sides become different sides. -/
theorem flipTo_injective {s f : (τ ⊕ Fin 2) × Fin 3} (hs : IsOuter s) (hf : IsOuter f)
    (h : (flipTo s).1 = (flipTo f).1) : s = f := by
  have := congrArg (fun x => (flipBack x).1) h
  simpa [(flipBack_flipTo hs).2.1, (flipBack_flipTo hf).2.1] using this

/-- A moved mark is valid. -/
theorem Mark.Valid.moveMark {m : Mark (τ ⊕ Fin 2)} (h : m.Valid) (hm : IsOuter m.1) :
    (ClosedTriangleGluing.moveMark m).Valid := by
  intro he
  simp only [ClosedTriangleGluing.moveMark] at he
  rw [← (flipBack_flipTo hm).2.2] at he
  exact h ((flipTo m.1).2.injective he)

/-- A flip keeps sides on one edge. -/
theorem CanFlip.onEdge_flipTo (h : K.CanFlip) {s f : (τ ⊕ Fin 2) × Fin 3} (hs : IsOuter s)
    (hf : IsOuter f) : h.flip.OnEdge (flipTo s).1 (flipTo f).1 ↔ K.OnEdge s f := by
  rw [OnEdge, (h.flip_flipTo hs).1]
  constructor
  · exact Or.imp (flipTo_injective hf hs) (flipTo_injective hf (h.isOuter_partner hs))
  · rintro (rfl | rfl)
    exacts [Or.inl rfl, Or.inr rfl]

/-- A flip keeps the ends of outer sides. -/
theorem CanFlip.isEnd_flipTo (h : K.CanFlip) {v : K.Vertex} {s : (τ ⊕ Fin 2) × Fin 3}
    (hs : IsOuter s) : h.flip.IsEnd (h.vertexEquiv v) (flipTo s).1 ↔ K.IsEnd v s := by
  obtain ⟨-, -, h3⟩ := flipBack_flipTo hs
  constructor
  · rintro ⟨b, hb, hv⟩
    obtain ⟨c, rfl⟩ := (flipTo s).2.surjective b
    have hc : s.2 ≠ c := fun he => hb (by rw [← h3, he])
    refine ⟨c, hc, h.vertexEquiv.injective ?_⟩
    rw [h.vertexEquiv_vertexAt, ← h.vertexAt_cornerTo hs hc, hv]
  · rintro ⟨b, hb, hv⟩
    refine ⟨(flipTo s).2 b, fun he => hb ((flipTo s).2.injective (h3.trans he)), ?_⟩
    rw [h.vertexAt_cornerTo hs hb, ← h.vertexEquiv_vertexAt, hv]

/-- All marks of the gluing are related. -/
def AllRelated (R : ∀ ⦃α : Type⦄, ClosedTriangleGluing α → Mark α → Mark α → Prop)
    (L : ClosedTriangleGluing α) : Prop :=
  ∀ m m' : Mark α, m.Valid → m'.Valid → R L m m'

/-- All marks of the smaller spheres are related. -/
def SmallerRelated (R : ∀ ⦃α : Type⦄, ClosedTriangleGluing α → Mark α → Mark α → Prop)
    (n : ℕ) : Prop :=
  ∀ ⦃β : Type⦄ [Finite β] (M : ClosedTriangleGluing β), M.IsSphere → Nat.card β < n → M.AllRelated R

/-- The triangles around a vertex of degree three can be renamed so that they can be merged. -/
theorem exists_canMerge [Finite α] (hL : L.IsSphere) {v : L.Vertex} (hv : L.IsLoopFree v)
    (hd : L.degree v = 3) (h4 : 3 ≤ Nat.card α) :
    ∃ (τ : Type) (_ : Finite τ) (e : τ ⊕ Fin 3 ≃ α) (π : τ ⊕ Fin 3 → Perm (Fin 3)),
      (L.relabel e π).CanMerge ∧ ∀ k, L.vertexAt (e (.inr k), π (.inr k) k) = v := by
  classical
  obtain ⟨⟨t, b⟩, hb⟩ := L.exists_vertexAt v
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 3), σ 0 = b := ⟨swap 0 b, swap_apply_left _ _⟩
  have hside : ∀ l : Fin 3, l ≠ 0 → σ l ≠ b := fun l hl he => hl (σ.injective (he.trans hσ.symm))
  let t' : Fin 3 → α := fun k => if k = 0 then t else (L.partner (t, σ k)).1
  let π' : Fin 3 → Perm (Fin 3) := fun k =>
    if k = 0 then σ else L.map (t, σ k) * σ * swap 0 k
  have hcor : ∀ k, L.vertexAt (t' k, π' k k) = v := by
    intro k
    by_cases hk : k = 0
    · subst hk; simpa [t', π', hσ] using hb
    · simp [t', π', hk, hσ, L.vertexAt_map (hside k hk), hb]
  have ht0 : ∀ k, k ≠ 0 → t' k ≠ t := fun k hk => by
    simpa [t', hk] using hv.partner_ne_self (hside k hk) hb (by omega)
  have h12 : t' 1 ≠ t' 2 := by
    intro he
    have hsame : L.map (t, σ 1) b = L.map (t, σ 2) b :=
      hv (t' 1) _ _ (by simpa [t'] using (L.vertexAt_map (hside 1 (by decide))).trans hb)
        (by simpa [he, t'] using (L.vertexAt_map (hside 2 (by decide))).trans hb)
    have key : ∀ c, L.vertexAt c = v → c = (t, b) ∨ c = (t' 1, L.map (t, σ 1) b) := by
      intro c hc
      refine (mem_of_vertexAt_eq (P := fun d => d = (t, b) ∨ d = (t' 1, L.map (t, σ 1) b)) ?_
        (hb.trans hc.symm)).1 (Or.inl rfl)
      have fwd : ∀ d : α × Fin 3, (d = (t, b) ∨ d = (t' 1, L.map (t, σ 1) b)) → ∀ a, a ≠ d.2 →
          ((L.partner (d.1, a)).1, L.map (d.1, a) d.2) = (t, b) ∨
            ((L.partner (d.1, a)).1, L.map (d.1, a) d.2) = (t' 1, L.map (t, σ 1) b) := by
        rintro d (rfl | rfl) a ha
        · right
          have ha' : ∃ k : Fin 3, k ≠ 0 ∧ σ k = a :=
            ⟨σ.symm a, fun h => ha (by rw [← hσ, ← h, σ.apply_symm_apply]), σ.apply_symm_apply a⟩
          obtain ⟨k, hk, rfl⟩ := ha'
          have k12 : ∀ k : Fin 3, k ≠ 0 → k = 1 ∨ k = 2 := by decide
          obtain rfl | rfl : k = 1 ∨ k = 2 := k12 k hk
          · simp [t']
          · simp [t', he, hsame]
        · left
          have ha' : a = (L.partner (t, σ 1)).2 ∨ a = (L.partner (t, σ 2)).2 := by
            have k1 := L.map_ne (t := t) (hside 1 (by decide))
            have k2 := L.map_ne (t := t) (hside 2 (by decide))
            rw [← hsame] at k2
            have k3 : (L.partner (t, σ 1)).2 ≠ (L.partner (t, σ 2)).2 := fun h => by
              have hp : L.partner (t, σ 1) = L.partner (t, σ 2) :=
                Prod.ext (by simpa [t'] using he) h
              have := congrArg Prod.snd (by
                simpa [L.partner_partner] using congrArg L.partner hp : (t, σ 1) = (t, σ 2))
              exact absurd (σ.injective this) (by decide)
            have k : ∀ a x y z : Fin 3, a ≠ z → x ≠ z → y ≠ z → x ≠ y → a = x ∨ a = y := by decide
            exact k _ _ _ _ ha k1 k2 k3
          rcases ha' with rfl | rfl
          · simp [t', L.partner_partner, L.map_partner]
          · simp only [he] at *
            simp [t', L.partner_partner, L.map_partner, hsame]
      intro d a ha
      refine ⟨fun h => fwd d h a ha, fun h => ?_⟩
      have := fwd _ h (L.partner (d.1, a)).2 (L.map_ne ha)
      simpa [L.partner_partner, L.map_partner] using this
    have hcard : L.degree v ≤ 2 := by
      have hsub : ({c | L.vertexAt c = v} : Set (α × Fin 3)) ⊆
          {(t, b), (t' 1, L.map (t, σ 1) b)} := fun c hc => key c hc
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      refine le_trans ?_ (this.trans (Set.ncard_insert_le _ _ |>.trans (by simp)))
      rw [degree, ← Nat.card_coe_set_eq]
      exact le_rfl
    omega
  have hinj : Function.Injective t' := by
    intro k l hkl
    have h21 := Ne.symm h12
    have a1 := ht0 1 (by decide)
    have a2 := ht0 2 (by decide)
    have e0 : t' 0 = t := rfl
    fin_cases k <;> fin_cases l
    exacts [rfl, absurd hkl a1.symm, absurd hkl a2.symm, absurd hkl a1, rfl, absurd hkl h12,
      absurd hkl a2, absurd hkl h21, rfl]
  let e : {x // ∀ k, x ≠ t' k} ⊕ Fin 3 ≃ α :=
    Equiv.ofBijective (Sum.elim Subtype.val t') ⟨fun p q h => by
        rcases p with p | k <;> rcases q with q | l
        · exact congrArg Sum.inl (Subtype.ext h)
        · exact absurd h (p.2 l)
        · exact absurd h.symm (q.2 k)
        · exact congrArg Sum.inr (hinj h),
      fun x => by
        by_cases hx : ∀ k, x ≠ t' k
        · exact ⟨.inl ⟨x, hx⟩, rfl⟩
        · push Not at hx
          obtain ⟨k, rfl⟩ := hx
          exact ⟨.inr k, rfl⟩⟩
  refine ⟨_, Subtype.finite, e, Sum.elim (fun _ => 1) π', ?_, hcor⟩
  have hsymm : ∀ k, e.symm (t' k) = .inr k := fun k => e.symm_apply_eq.2 rfl
  have het : ∀ k, e (.inr k) = t' k := fun k => rfl
  set M := L.relabel e (Sum.elim (fun _ => 1) π') with hM
  have h0 : ∀ l : Fin 3, l ≠ 0 →
      M.partner (.inr 0, l) = (.inr l, 0) ∧ M.map (.inr 0, l) = swap 0 l := by
    intro l hl
    have hpart : L.partner (t, σ l) = (t' l, (L.partner (t, σ l)).2) := by simp [t', hl]
    simp only [hM, relabel, het, Sum.elim_inr, show t' 0 = t from rfl, show π' 0 = σ from rfl]
    rw [hpart, hsymm]
    simp only [π', if_neg hl, Sum.elim_inr]
    refine ⟨Prod.ext rfl ?_, ?_⟩
    · rw [Perm.inv_eq_iff_eq]
      simp [← L.map_self]
    · simp [mul_assoc, mul_inv_rev]
  have h0' : ∀ l : Fin 3, l ≠ 0 →
      M.partner (.inr l, 0) = (.inr 0, l) ∧ M.map (.inr l, 0) = swap 0 l := by
    intro l hl
    rw [← (h0 l hl).1, M.partner_partner, M.map_partner, (h0 l hl).2, swap_inv]
    exact ⟨rfl, rfl⟩
  have hvM : ∀ k, M.vertexAt (.inr k, k) = (L.vertexEquiv e _).symm v := fun k => by
    rw [Equiv.eq_symm_apply, vertexEquiv_vertexAt]
    exact hcor k
  have hvf := hv.relabel e (Sum.elim (fun _ => 1) π')
  have h1 : M.partner (.inr 1, 2) = (.inr 2, 1) ∧ M.map (.inr 1, 2) = swap 1 2 := by
    have hdeg : M.degree ((L.vertexEquiv e _).symm v) = 3 := by
      refine (L.degree_relabel e _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      exact hd
    have hall : ∀ c, M.vertexAt c = (L.vertexEquiv e _).symm v → ∃ k : Fin 3, c = (.inr k, k) := by
      intro c hc
      by_contra hno
      push Not at hno
      have : 4 ≤ M.degree ((L.vertexEquiv e _).symm v) := by
        let f : Option (Fin 3) → {c // M.vertexAt c = (L.vertexEquiv e _).symm v} :=
          fun o => o.elim ⟨c, hc⟩ fun k => ⟨(.inr k, k), hvM k⟩
        have hf : Function.Injective f := by
          rintro (_ | k) (_ | l) h <;> simp only [f, Option.elim_none, Option.elim_some,
            Subtype.mk.injEq] at h
          · rfl
          · exact absurd h (hno l)
          · exact absurd h.symm (hno k)
          · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
            rw [h.1]
        simpa [degree] using Nat.card_le_card_of_injective f hf
      omega
    have hne := hvf.partner_ne_self (t := .inr 1) (a := 2) (b := 1) (by decide) (hvM 1)
      (fun h => absurd (hdeg.symm.trans h) (by decide))
    obtain ⟨k, hk⟩ := hall _ ((M.vertexAt_map (t := .inr 1) (a := 2) (b := 1) (by decide)).trans
      (hvM 1))
    obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 hk
    simp only at hk1 hk2
    have hp := M.map_ne (t := .inr 1) (a := 2) (b := 1) (by decide)
    rw [hk2] at hp
    rcases hpair : M.partner (.inr 1, 2) with ⟨x, y⟩
    rw [hpair] at hk1 hp
    simp only at hk1 hp
    subst hk1
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h' := congrArg M.partner hpair
      rw [M.partner_partner, (h0 y hp).1] at h'
      exact absurd (congrArg Prod.snd h') (by simp)
    have hk1' : k ≠ 1 := fun h => hne (by rw [hpair, h])
    have k2 : ∀ k : Fin 3, k ≠ 0 → k ≠ 1 → k = 2 := by decide
    obtain rfl : k = 2 := k2 k hk0 hk1'
    have hy : y = 1 := by
      have hy0 : y ≠ 0 := by
        rintro rfl
        have h' := congrArg M.partner hpair
        rw [M.partner_partner, (h0' 2 (by decide)).1] at h'
        exact absurd (congrArg Prod.fst h') (by simp)
      have k1 : ∀ y : Fin 3, y ≠ 0 → y ≠ 2 → y = 1 := by decide
      exact k1 y hy0 hp
    subst hy
    refine ⟨rfl, ?_⟩
    have key : ∀ σ : Perm (Fin 3), σ 1 = 2 → σ 2 = 1 → σ = swap 1 2 := by decide
    exact key _ hk2 ((M.map_self (.inr 1, 2)).trans (congrArg Prod.snd hpair))
  intro k l hkl
  have h1' : M.partner (.inr 2, 1) = (.inr 1, 2) ∧ M.map (.inr 2, 1) = swap 1 2 := by
    rw [← h1.1, M.partner_partner, M.map_partner, h1.2, swap_inv]
    exact ⟨rfl, rfl⟩
  fin_cases k <;> fin_cases l
  exacts [absurd rfl hkl, h0 1 (by decide), h0 2 (by decide),
    (swap_comm (0 : Fin 3) 1 ▸ h0' 1 (by decide)), absurd rfl hkl, h1,
    (swap_comm (0 : Fin 3) 2 ▸ h0' 2 (by decide)), (swap_comm (1 : Fin 3) 2 ▸ h1'),
    absurd rfl hkl]

variable {R : ∀ ⦃α : Type⦄, ClosedTriangleGluing α → Mark α → Mark α → Prop} {n : ℕ}

/-- Marks off a loop-free vertex of degree at least three are related. -/
theorem IsMarkRelation.of_three_le_degree (hR : IsMarkRelation R) (IH : SmallerRelated R n)
    (d : ℕ) : ∀ {α : Type} [Finite α] {L : ClosedTriangleGluing α}, L.IsSphere → Nat.card α = n →
    ∀ {v : L.Vertex} {m m' : Mark α}, L.IsLoopFree v → L.degree v = d → 3 ≤ d →
    m.Valid → m'.Valid → ¬L.IsEnd v m.1 → ¬L.IsEnd v m'.1 → R L m m' := by
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro α _ L hL hn v m m' hv hd h3 hm hm' he he'
    by_cases hd3 : d + 1 = 3
    · obtain ⟨τ, _, e, π, hc, hcor⟩ := exists_canMerge hL hv (hd.trans hd3) (by
        have := Nat.card_le_card_of_injective (α := {c // L.vertexAt c = v}) (fun c => c.1.1)
          (fun c c' h => Subtype.ext (Prod.ext h (hv c'.1.1 _ _ (by simp only at h; rw [← h]; exact c.2)
            c'.2)))
        rw [show Nat.card {c // L.vertexAt c = v} = 3 from hd.trans hd3] at this
        exact this)
      have hrim : ∀ s, ¬L.IsEnd v s → IsRim (newSide e π s) := by
        intro s hs k hk
        by_contra hne
        refine hs ((isEnd_newSide e π).1 ⟨k, hne, ?_⟩)
        rw [hk, Equiv.eq_symm_apply, vertexEquiv_vertexAt]
        exact hcor k
      have r1 := hrim _ he
      have r2 := hrim _ he'
      refine hR.relabel L e π m m' hm hm' (hR.merge hc _ _ r1 r2 (hm.newMark e π) (hm'.newMark e π)
        (IH hc.merge (hc.isSphere_merge (hL.relabel e π)) ?_ _ _ ?_ ?_))
      · rw [← hn, ← Nat.card_congr e]
        simp [Nat.card_sum]
      · intro h
        exact hm.newMark e π (h.trans (sideUp_sideDown r1).2)
      · intro h
        exact hm'.newMark e π (h.trans (sideUp_sideDown r2).2)
    · obtain ⟨⟨t, b⟩, hb⟩ := L.exists_vertexAt v
      obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 3), σ 0 = b := ⟨swap 0 b, swap_apply_left _ _⟩
      have hσ2 : σ 2 ≠ b := fun h => absurd (σ.injective (h.trans hσ.symm)) (by decide)
      obtain ⟨τ, _, e, π, hc, he0, hπ0, -, -⟩ :=
        exists_canFlip (hv.partner_ne_self hσ2 hb (by omega))
      set w := (L.vertexEquiv e π).symm v
      have hw0 : (L.relabel e π).vertexAt (.inr 0, 0) = w := by
        rw [Equiv.eq_symm_apply, vertexEquiv_vertexAt, he0, hπ0, hσ, hb]
      have hw : (L.relabel e π).IsLoopFree w := hv.relabel e π
      have hw1 : (L.relabel e π).vertexAt (.inr 1, 0) = w :=
        (hc.vertexAt_shared (by decide)).trans hw0
      have n02 : (L.relabel e π).vertexAt (.inr 0, 2) ≠ w :=
        fun h => absurd (hw _ _ _ hw0 h) (by decide)
      have n01 : (L.relabel e π).vertexAt (.inr 0, 1) ≠ w :=
        fun h => absurd (hw _ _ _ hw0 h) (by decide)
      have n12 : (L.relabel e π).vertexAt (.inr 1, 2) ≠ w :=
        fun h => absurd (hw _ _ _ hw1 h) (by decide)
      have hout : ∀ s, ¬L.IsEnd v s → IsOuter (newSide e π s) := by
        intro s hs hr ha
        obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
        refine hs ((isEnd_newSide e π).1 ⟨0, by rw [ha]; decide, ?_⟩)
        rw [hi]
        fin_cases i
        exacts [hw0, hw1]
      have hdeg := hc.degree_flip w
      rw [occurs_eq_one hw0, occurs_eq_zero n01, occurs_eq_zero n02, occurs_eq_zero n12,
        degree_relabel, Equiv.apply_symm_apply, hd] at hdeg
      refine hR.relabel L e π m m' hm hm' (hR.flip hc _ _ (hout _ he) (hout _ he')
        (hm.newMark e π) (hm'.newMark e π) (ih (hc.isSphere_flip (hL.relabel e π)) ?_
          (hc.isLoopFree_flip hw fun h => absurd h n02) ?_ (by omega)
          ((hm.newMark e π).moveMark (hout _ he)) ((hm'.newMark e π).moveMark (hout _ he')) ?_ ?_))
      · rw [Nat.card_congr e, hn]
      · omega
      · exact fun h => he ((isEnd_newSide e π).1 ((hc.isEnd_flipTo (hout _ he)).1 h))
      · exact fun h => he' ((isEnd_newSide e π).1 ((hc.isEnd_flipTo (hout _ he')).1 h))

end ClosedTriangleGluing
