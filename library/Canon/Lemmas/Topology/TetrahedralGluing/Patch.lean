/-
Local rewriting of gluings of tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences

/-!
# Patches of gluings

A patch is a gluing of tetrahedra in which some faces are left to the surroundings: they are
glued to abstract ports, each of which carries the labels of a standard triangle, opposite the
label `3`.  A context glues ports and the faces of further tetrahedra among themselves, ports
possibly to one another, and a patch and a context assemble to a gluing.  A 2–3 move inside a
patch is a 2–3 move of every gluing assembled from it, whatever the context.
-/

universe u v w

open Equiv

namespace TetrahedralGluing

/-- A fixed point free pairing of labelled faces, with bijections of the vertex labels. -/
structure Pairing (X : Type u) (lab : X → Fin 4) where
  /-- The face paired with a face. -/
  partner : X → X
  /-- The bijection of the vertex labels by which a face is paired with its partner. -/
  map : X → Perm (Fin 4)
  /-- Pairing is an involution. -/
  partner_partner : ∀ x, partner (partner x) = x
  /-- No face is paired with itself. -/
  partner_ne : ∀ x, partner x ≠ x
  /-- The bijection carries the label of a face to that of its partner. -/
  map_self : ∀ x, map x (lab x) = lab (partner x)
  /-- The partner is paired back by the inverse bijection. -/
  map_partner : ∀ x, map (partner x) = (map x)⁻¹

/-- The label of a face or of a port. -/
def portLabel {τ : Type u} {B : Type v} : τ × Fin 4 ⊕ B → Fin 4 :=
  Sum.elim Prod.snd fun _ => 3

/-- The surroundings of a patch: a pairing of ports and of the faces of further tetrahedra. -/
abbrev Context (τ : Type u) (B : Type v) : Type (max u v) :=
  Pairing (τ × Fin 4 ⊕ B) portLabel

/-- A patch: a pairing of the faces of its tetrahedra and its ports in which no two ports are
paired with each other. -/
structure Patch (α : Type u) (B : Type v) extends Pairing (α × Fin 4 ⊕ B) portLabel where
  /-- A port is paired with a face of the patch. -/
  isLeft_port : ∀ b, (partner (.inr b)).isLeft = true

namespace Patch

variable {α : Type u} {B : Type v} {τ : Type w}

/-- The face of the patch at a port. -/
def portFace (P : Patch α B) (b : B) : α × Fin 4 :=
  (P.partner (.inr b)).getLeft (P.isLeft_port b)

/-- The face at a port is the partner of the port. -/
theorem inl_portFace (P : Patch α B) (b : B) : Sum.inl (P.portFace b) = P.partner (.inr b) :=
  Sum.inl_getLeft _ _

/-- The face of the assembled gluing that a face of the surroundings or a port stands for, with
the relabelling of its vertices. -/
def embed (P : Patch α B) : τ × Fin 4 ⊕ B → ((τ ⊕ α) × Fin 4) × Perm (Fin 4)
  | .inl f => ((.inl f.1, f.2), 1)
  | .inr b => ((.inr (P.portFace b).1, (P.portFace b).2), P.map (.inr b))

/-- What a face of the assembled gluing is seen as: a face paired inside the patch, or a face or
port of the surroundings. -/
def classify (P : Patch α B) :
    (τ ⊕ α) × Fin 4 →
      (τ × Fin 4 ⊕ B) × Perm (Fin 4) ⊕ ((τ ⊕ α) × Fin 4) × Perm (Fin 4)
  | (.inl t, a) => .inl (.inl (t, a), 1)
  | (.inr i, a) =>
    match P.partner (.inl (i, a)) with
    | .inl g => .inr ((.inr g.1, g.2), P.map (.inl (i, a)))
    | .inr b => .inl (.inr b, P.map (.inl (i, a)))

/-- An embedded face is seen as what it was. -/
theorem classify_embed (P : Patch α B) (x : τ × Fin 4 ⊕ B) :
    P.classify (P.embed x).1 = .inl (x, (P.embed x).2⁻¹) := by
  rcases x with f | b
  · simp [embed, classify]
  · have h : P.partner (.inl (P.portFace b)) = .inr b := by
      rw [P.inl_portFace, P.partner_partner]
    simp only [embed, classify, h, Sum.inl.injEq, Prod.mk.injEq, true_and]
    rw [← P.map_partner, P.inl_portFace]

/-- A face seen as one of the surroundings is the embedded one. -/
theorem embed_of_classify (P : Patch α B) {f : (τ ⊕ α) × Fin 4} {x : τ × Fin 4 ⊕ B}
    {p : Perm (Fin 4)} (h : P.classify f = .inl (x, p)) : P.embed x = (f, p⁻¹) := by
  obtain ⟨t | i, a⟩ := f
  · simp only [classify, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [embed]
  · simp only [classify] at h
    cases hp : P.partner (.inl (i, a)) with
    | inl g => simp [hp] at h
    | inr b =>
      simp only [hp, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb : P.partner (.inr b) = .inl (i, a) := by rw [← hp, P.partner_partner]
      have hf : P.portFace b = (i, a) := Sum.inl_injective ((P.inl_portFace b).trans hb)
      simp only [embed, hf]
      rw [← hp, P.map_partner]

/-- A face paired inside the patch: its partner is paired with it inside the patch. -/
theorem classify_inr (P : Patch α B) {f g : (τ ⊕ α) × Fin 4} {p : Perm (Fin 4)}
    (h : P.classify f = .inr (g, p)) :
    P.classify g = .inr (f, p⁻¹) ∧ g ≠ f ∧ p f.2 = g.2 := by
  obtain ⟨t | i, a⟩ := f
  · simp [classify] at h
  simp only [classify] at h
  cases hp : P.partner (.inl (i, a)) with
  | inr b => simp [hp] at h
  | inl k =>
    simp only [hp, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hk : P.partner (.inl k) = .inl (i, a) := by rw [← hp, P.partner_partner]
    refine ⟨?_, fun he => ?_, ?_⟩
    · simp only [classify, hk, Sum.inr.injEq, Prod.mk.injEq, true_and]
      rw [← P.map_partner, hp]
    · simp only [Prod.mk.injEq, Sum.inr.injEq] at he
      exact P.partner_ne _ (hp.trans (congrArg Sum.inl (Prod.ext he.1 he.2)))
    · simpa [portLabel, hp] using P.map_self (.inl (i, a))

/-- The relabelling of an embedded face carries the label to the label. -/
theorem embed_label (P : Patch α B) (x : τ × Fin 4 ⊕ B) :
    (P.embed x).2 (portLabel x) = (P.embed x).1.2 := by
  rcases x with f | b
  · simp [embed, portLabel]
  · have h := P.map_self (.inr b)
    rw [← P.inl_portFace] at h
    simpa [embed, portLabel] using h

/-- The gluing assembled from a patch and its surroundings. -/
def assemble (P : Patch α B) (C : Context τ B) : TetrahedralGluing (τ ⊕ α) where
  partner f := Sum.elim (fun x => (P.embed (C.partner x.1)).1) (fun g => g.1) (P.classify f)
  vertexMap f := Sum.elim (fun x => (P.embed (C.partner x.1)).2 * C.map x.1 * x.2)
    (fun g => g.2) (P.classify f)
  partner_partner f := by
    rcases hf : P.classify f with ⟨x, p⟩ | ⟨g, p⟩
    · simp [P.classify_embed, C.partner_partner, P.embed_of_classify hf]
    · simp [(P.classify_inr hf).1]
  partner_ne f := by
    rcases hf : P.classify f with ⟨x, p⟩ | ⟨g, p⟩
    · intro he
      simp only [Sum.elim_inl] at he
      have h := P.classify_embed (C.partner x)
      rw [he, hf] at h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact C.partner_ne x h.1.symm
    · simpa using (P.classify_inr hf).2.1
  vertexMap_self f := by
    rcases hf : P.classify f with ⟨x, p⟩ | ⟨g, p⟩
    · have hx : p⁻¹ (portLabel x) = f.2 := by
        simpa [P.embed_of_classify hf] using P.embed_label x
      rw [← hx]
      simp [C.map_self, P.embed_label]
    · simpa using (P.classify_inr hf).2.2
  vertexMap_partner f := by
    rcases hf : P.classify f with ⟨x, p⟩ | ⟨g, p⟩
    · simp [P.classify_embed, C.partner_partner, C.map_partner, P.embed_of_classify hf, mul_assoc]
    · simp [(P.classify_inr hf).1]

/-- The partner of an embedded face in the assembled gluing. -/
theorem assemble_embed (P : Patch α B) (C : Context τ B) (x : τ × Fin 4 ⊕ B) :
    (P.assemble C).partner (P.embed x).1 = (P.embed (C.partner x)).1 ∧
      (P.assemble C).vertexMap (P.embed x).1 =
        (P.embed (C.partner x)).2 * C.map x * (P.embed x).2⁻¹ := by
  simp [assemble, P.classify_embed]

/-- The partner of a face paired inside the patch in the assembled gluing. -/
theorem assemble_inner (P : Patch α B) (C : Context τ B) {i g : α × Fin 4}
    (h : P.partner (.inl i) = .inl g) :
    (P.assemble C).partner (.inr i.1, i.2) = (.inr g.1, g.2) ∧
      (P.assemble C).vertexMap (.inr i.1, i.2) = P.map (.inl i) := by
  simp [assemble, classify, h]

/-- Two patches are isomorphic when a bijection of the tetrahedra and relabellings of their
vertices carry the one to the other, fixing every port. -/
def IsIso {α' : Type w} (P : Patch α B) (Q : Patch α' B) : Prop :=
  ∃ (e : α ≃ α') (π : α → Perm (Fin 4)),
    let r : α × Fin 4 ⊕ B → (α' × Fin 4 ⊕ B) × Perm (Fin 4) :=
      Sum.elim (fun f => (.inl (e f.1, π f.1 f.2), π f.1)) fun b => (.inr b, 1)
    ∀ f : α × Fin 4, Q.partner (r (.inl f)).1 = (r (P.partner (.inl f))).1 ∧
      Q.map (r (.inl f)).1 = (r (P.partner (.inl f))).2 * P.map (.inl f) * (π f.1)⁻¹

/-- A bijection of the tetrahedra and relabellings that carry one patch to another, fixing every
port, do so for the gluings assembled with any surroundings. -/
theorem iso_assemble {α' : Type u} {P : Patch α B} {Q : Patch α' B} {e : α ≃ α'}
    {π : α → Perm (Fin 4)}
    (hr : let r : α × Fin 4 ⊕ B → (α' × Fin 4 ⊕ B) × Perm (Fin 4) :=
        Sum.elim (fun f => (.inl (e f.1, π f.1 f.2), π f.1)) fun b => (.inr b, 1)
      ∀ f : α × Fin 4, Q.partner (r (.inl f)).1 = (r (P.partner (.inl f))).1 ∧
        Q.map (r (.inl f)).1 = (r (P.partner (.inl f))).2 * P.map (.inl f) * (π f.1)⁻¹)
    (C : Context τ B) :
    let e' := (Equiv.refl τ).sumCongr e
    let π' : τ ⊕ α → Perm (Fin 4) := Sum.elim (fun _ => 1) π
    ∀ f : (τ ⊕ α) × Fin 4,
      (Q.assemble C).partner (e' f.1, π' f.1 f.2) = (e' ((P.assemble C).partner f).1,
        π' ((P.assemble C).partner f).1 ((P.assemble C).partner f).2) ∧
      (Q.assemble C).vertexMap (e' f.1, π' f.1 f.2) =
        π' ((P.assemble C).partner f).1 * (P.assemble C).vertexMap f * (π' f.1)⁻¹ := by
  let r : (τ ⊕ α) × Fin 4 → ((τ ⊕ α') × Fin 4) × Perm (Fin 4) :=
    fun f => ((Sum.map id e f.1, Sum.elim (fun _ => 1) π f.1 f.2), Sum.elim (fun _ => 1) π f.1)
  have hemb : ∀ x : τ × Fin 4 ⊕ B,
      Q.embed x = ((r (P.embed x).1).1, (r (P.embed x).1).2 * (P.embed x).2) := by
    rintro (f | b)
    · simp [embed, r]
    · have hp : P.partner (.inl (P.portFace b)) = .inr b := by
        rw [P.inl_portFace, P.partner_partner]
      obtain ⟨h1, h2⟩ := hr (P.portFace b)
      simp only [hp, Sum.elim_inl, Sum.elim_inr, one_mul] at h1 h2
      have hq : Q.partner (.inr b) = .inl (e (P.portFace b).1, π (P.portFace b).1 (P.portFace b).2) := by
        rw [← h1, Q.partner_partner]
      have hm : P.map (.inr b) = (P.map (.inl (P.portFace b)))⁻¹ := by
        rw [← P.map_partner, hp]
      have hf : Q.portFace b = _ := Sum.inl_injective ((Q.inl_portFace b).trans hq)
      simp only [embed, hf, r, Sum.map_inr, Sum.elim_inr, Prod.mk.injEq, true_and]
      rw [← h1, Q.map_partner, h2, hm, mul_inv_rev, inv_inv]
  intro e' π'
  rintro ⟨t | i, a⟩
  · have h1 := P.assemble_embed C (.inl (t, a))
    have h2 := Q.assemble_embed C (.inl (t, a))
    simp only [hemb, r] at h2
    simp only [embed, inv_one, mul_one, Sum.map_inl, id, Sum.elim_inl, Perm.one_apply] at h1 h2
    rw [h1.1, h1.2]
    exact ⟨h2.1, h2.2.trans (by simp [π', mul_assoc])⟩
  cases hp : P.partner (.inl (i, a)) with
  | inl g =>
    obtain ⟨h1, h2⟩ := hr (i, a)
    simp only [hp, Sum.elim_inl] at h1 h2
    have hP := P.assemble_inner C hp
    have hQ := Q.assemble_inner C h1
    rw [hP.1, hP.2]
    exact ⟨hQ.1, hQ.2.trans h2⟩
  | inr b =>
    have hb : P.partner (.inr b) = .inl (i, a) := by rw [← hp, P.partner_partner]
    have hf : P.portFace b = (i, a) := Sum.inl_injective ((P.inl_portFace b).trans hb)
    have h1 := P.assemble_embed C (.inr b)
    have h2 := Q.assemble_embed C (.inr b)
    simp only [hemb, r] at h2
    simp only [embed, hf, Sum.map_inr, Sum.elim_inr] at h1 h2
    rw [h1.1, h1.2]
    exact ⟨h2.1, h2.2.trans (by simp [π', mul_assoc, mul_inv_rev])⟩

/-- Isomorphic patches give isomorphic gluings in every surrounding. -/
theorem IsIso.assemble {α' : Type u} {P : Patch α B} {Q : Patch α' B} (h : P.IsIso Q)
    (C : Context τ B) : (P.assemble C).IsIso (Q.assemble C) :=
  let ⟨_, _, hr⟩ := h
  ⟨_, _, iso_assemble hr C⟩

section Decomposition

variable {α : Type u} {B : Type v} {τ : Type w}

/-- Two gluings with the same pairing and the same vertex maps are one gluing. -/
theorem gluing_ext {σ : Type u} {K L : TetrahedralGluing σ} (h : ∀ f, K.partner f = L.partner f)
    (h' : ∀ f, K.vertexMap f = L.vertexMap f) : K = L := by
  cases K; cases L
  obtain rfl := funext h
  obtain rfl := funext h'
  rfl

/-- A gluing that pairs the inner faces of a patch as the patch does is assembled from the patch
and some surroundings. -/
theorem exists_eq_assemble (P : Patch α B) (K : TetrahedralGluing (τ ⊕ α))
    (h : ∀ i g : α × Fin 4, P.partner (.inl i) = .inl g →
      K.partner (.inr i.1, i.2) = (.inr g.1, g.2) ∧ K.vertexMap (.inr i.1, i.2) = P.map (.inl i)) :
    ∃ C : Context τ B, K = P.assemble C := by
  have key : ∀ x : τ × Fin 4 ⊕ B, ∃ y, K.partner (P.embed x).1 = (P.embed y).1 := by
    intro x
    rcases hc : P.classify (K.partner (P.embed x).1) with ⟨y, p⟩ | ⟨g, p⟩
    · exact ⟨y, (congrArg Prod.fst (P.embed_of_classify hc)).symm⟩
    exfalso
    rcases hf : K.partner (P.embed x).1 with ⟨t | i, a⟩
    · simp [hf, classify] at hc
    cases hp : P.partner (.inl (i, a)) with
    | inr b => simp [hf, classify, hp] at hc
    | inl k =>
      have he : (P.embed x).1 = (.inr k.1, k.2) := by
        rw [← K.partner_partner (P.embed x).1, hf, (h (i, a) k hp).1]
      have hk : P.classify (τ := τ) (.inr k.1, k.2) =
          .inr ((.inr i, a), P.map (.inl k)) := by
        have hki : P.partner (.inl k) = .inl (i, a) := by rw [← hp, P.partner_partner]
        simp [classify, hki]
      have := P.classify_embed x
      rw [he, hk] at this
      simp at this
  choose next hnext using key
  have inj : ∀ {x y : τ × Fin 4 ⊕ B}, (P.embed x).1 = (P.embed y).1 → x = y := by
    intro x y hxy
    have := P.classify_embed x
    rw [hxy, P.classify_embed y] at this
    simp only [Sum.inl.injEq, Prod.mk.injEq] at this
    exact this.1.symm
  let m : τ × Fin 4 ⊕ B → Perm (Fin 4) :=
    fun x => (P.embed (next x)).2⁻¹ * K.vertexMap (P.embed x).1 * (P.embed x).2
  have next_next : ∀ x, next (next x) = x := fun x =>
    inj ((hnext (next x)).symm.trans (by rw [← hnext x, K.partner_partner]))
  let C : Context τ B :=
    { partner := next
      map := m
      partner_partner := next_next
      partner_ne := fun x hx => K.partner_ne _ (by rw [hnext x, hx])
      map_self := fun x => by
        simp only [m, Perm.coe_mul, Function.comp_apply, P.embed_label, K.vertexMap_self, hnext x]
        rw [Perm.inv_eq_iff_eq, P.embed_label]
      map_partner := fun x => by
        simp only [m, next_next x, mul_inv_rev, inv_inv, ← hnext x, K.vertexMap_partner, mul_assoc] }
  refine ⟨C, ?_⟩
  refine gluing_ext (fun f => ?_) (fun f => ?_)
  all_goals
    rcases hc : P.classify f with ⟨x, p⟩ | ⟨g, p⟩
  · obtain rfl : (P.embed x).1 = f := congrArg Prod.fst (P.embed_of_classify hc)
    exact (hnext x).trans (P.assemble_embed C x).1.symm
  · obtain ⟨t | i, a⟩ := f
    · simp [classify] at hc
    cases hp : P.partner (.inl (i, a)) with
    | inr b => simp [classify, hp] at hc
    | inl k => exact (h (i, a) k hp).1.trans (P.assemble_inner _ hp).1.symm
  · obtain rfl : (P.embed x).1 = f := congrArg Prod.fst (P.embed_of_classify hc)
    refine Eq.trans ?_ (P.assemble_embed C x).2.symm
    simp [C, m, mul_assoc]
  · obtain ⟨t | i, a⟩ := f
    · simp [classify] at hc
    cases hp : P.partner (.inl (i, a)) with
    | inr b => simp [classify, hp] at hc
    | inl k => exact (h (i, a) k hp).2.trans (P.assemble_inner _ hp).2.symm

end Decomposition

section Move

variable {γ : Type u}

/-- The bookkeeping of the 2–3 move inside a patch. -/
def moveFace : (γ ⊕ Fin 2) × Fin 4 ⊕ B → ((γ ⊕ Fin 3) × Fin 4 ⊕ B) × Perm (Fin 4)
  | .inl f => (.inl (move23Face f).1, (move23Face f).2)
  | .inr b => (.inr b, 1)

/-- The patch `Q` arises from the patch `P` by a 2–3 move inside it. -/
def IsMove23 (P : Patch (γ ⊕ Fin 2) B) (Q : Patch (γ ⊕ Fin 3) B) : Prop :=
  P.partner (.inl (.inr 0, 3)) = .inl (.inr 1, 3) ∧ P.map (.inl (.inr 0, 3)) = 1 ∧
    (∀ k l : Fin 3, k ≠ l →
      Q.partner (.inl (.inr k, l.castSucc)) = .inl (.inr l, k.castSucc) ∧
        Q.map (.inl (.inr k, l.castSucc)) = swap k.castSucc l.castSucc) ∧
    ∀ f : (γ ⊕ Fin 2) × Fin 4, (f.1.isRight → f.2 ≠ 3) →
      Q.partner (moveFace (.inl f)).1 = (moveFace (P.partner (.inl f))).1 ∧
        Q.map (moveFace (.inl f)).1 =
          (moveFace (P.partner (.inl f))).2 * P.map (.inl f) * (moveFace (B := B) (.inl f)).2⁻¹

/-- A 2–3 move inside a patch is a 2–3 move of the gluing in every surrounding. -/
theorem IsMove23.assemble {P : Patch (γ ⊕ Fin 2) B} {Q : Patch (γ ⊕ Fin 3) B}
    (h : P.IsMove23 Q) (C : Context τ B) :
    TetrahedralGluing.IsMove23 ((P.assemble C).reindex (sumAssoc τ γ (Fin 2)).symm)
      ((Q.assemble C).reindex (sumAssoc τ γ (Fin 3)).symm) := by
  obtain ⟨h03, h03m, hkl, hout⟩ := h
  let up2 : (τ ⊕ (γ ⊕ Fin 2)) × Fin 4 → ((τ ⊕ γ) ⊕ Fin 2) × Fin 4 :=
    fun f => ((sumAssoc τ γ (Fin 2)).symm f.1, f.2)
  let up3 : (τ ⊕ (γ ⊕ Fin 3)) × Fin 4 → ((τ ⊕ γ) ⊕ Fin 3) × Fin 4 :=
    fun f => ((sumAssoc τ γ (Fin 3)).symm f.1, f.2)
  have hmove : ∀ g : (γ ⊕ Fin 2) × Fin 4, move23Face (up2 (.inr g.1, g.2)) =
      (up3 (.inr (move23Face g).1.1, (move23Face g).1.2), (move23Face g).2) := by
    rintro ⟨c | i, a⟩
    · rfl
    · simp only [move23Face, up2, up3, sumAssoc_symm_apply_inr_inr]
      split_ifs <;> rfl
  have hnot : ∀ b, (P.portFace b).1.isRight → (P.portFace b).2 ≠ 3 := by
    intro b hr ha
    obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
    have hp : P.partner (.inl (P.portFace b)) = .inr b := by
      rw [P.inl_portFace, P.partner_partner]
    rw [show P.portFace b = (.inr i, 3) from Prod.ext hi ha] at hp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact absurd (h03.symm.trans hp) (by simp)
    · rw [show P.partner (.inl (.inr 1, 3)) = .inl (.inr 0, 3) by
        rw [← h03, P.partner_partner]] at hp
      simp at hp
  have hemb : ∀ x : τ × Fin 4 ⊕ B,
      up3 (Q.embed x).1 = (move23Face (up2 (P.embed x).1)).1 ∧
        (Q.embed x).2 = (move23Face (up2 (P.embed x).1)).2 * (P.embed x).2 := by
    rintro (f | b)
    · exact ⟨rfl, (one_mul _).symm⟩
    · have hp : P.partner (.inl (P.portFace b)) = .inr b := by
        rw [P.inl_portFace, P.partner_partner]
      obtain ⟨h1, h2⟩ := hout (P.portFace b) (hnot b)
      simp only [moveFace, hp, one_mul] at h1 h2
      have hq : Q.partner (.inr b) = .inl (move23Face (P.portFace b)).1 := by
        rw [← h1, Q.partner_partner]
      have hm : P.map (.inr b) = (P.map (.inl (P.portFace b)))⁻¹ := by
        rw [← P.map_partner, hp]
      have hf : Q.portFace b = _ := Sum.inl_injective ((Q.inl_portFace b).trans hq)
      simp only [embed, hf, hmove]
      refine ⟨trivial, ?_⟩
      rw [← h1, Q.map_partner, h2, hm, mul_inv_rev, inv_inv]
  have hP : ∀ f, ((P.assemble C).reindex (sumAssoc τ γ (Fin 2)).symm).partner (up2 f) =
      up2 ((P.assemble C).partner f) ∧
      ((P.assemble C).reindex (sumAssoc τ γ (Fin 2)).symm).vertexMap (up2 f) =
        (P.assemble C).vertexMap f := fun f => by simp [reindex, up2]
  have hQ : ∀ f, ((Q.assemble C).reindex (sumAssoc τ γ (Fin 3)).symm).partner (up3 f) =
      up3 ((Q.assemble C).partner f) ∧
      ((Q.assemble C).reindex (sumAssoc τ γ (Fin 3)).symm).vertexMap (up3 f) =
        (Q.assemble C).vertexMap f := fun f => by simp [reindex, up3]
  refine ⟨?_, ?_, fun k l hne => ?_, ?_⟩
  · exact ((hP (.inr (.inr 0), 3)).1).trans (congrArg up2 (P.assemble_inner C h03).1)
  · exact ((hP (.inr (.inr 0), 3)).2).trans ((P.assemble_inner C h03).2.trans h03m)
  · exact ⟨(hQ (.inr (.inr k), l.castSucc)).1.trans
        (congrArg up3 (Q.assemble_inner C (hkl k l hne).1).1),
      (hQ (.inr (.inr k), l.castSucc)).2.trans
        ((Q.assemble_inner C (hkl k l hne).1).2.trans (hkl k l hne).2)⟩
  intro f hf
  obtain ⟨f, rfl⟩ : ∃ g, up2 g = f :=
    ⟨(sumAssoc τ γ (Fin 2) f.1, f.2), Prod.ext ((sumAssoc τ γ (Fin 2)).symm_apply_apply _) rfl⟩
  rw [(hP f).1, (hP f).2]
  rcases hc : P.classify f with ⟨x, p⟩ | ⟨g, p⟩
  · obtain rfl : (P.embed x).1 = f := congrArg Prod.fst (P.embed_of_classify hc)
    obtain ⟨h1, h2⟩ := P.assemble_embed C x
    obtain ⟨k1, k2⟩ := Q.assemble_embed C x
    obtain ⟨e1, e2⟩ := hemb x
    obtain ⟨d1, d2⟩ := hemb (C.partner x)
    rw [← e1, (hQ _).1, (hQ _).2, k1, k2, h1, h2, d1, d2, e2]
    exact ⟨rfl, by simp [mul_assoc, mul_inv_rev]⟩
  · obtain ⟨t | i, a⟩ := f
    · simp [classify] at hc
    cases hp : P.partner (.inl (i, a)) with
    | inr b => simp [classify, hp] at hc
    | inl g =>
      have hi : i.isRight → a ≠ 3 := by
        intro hr
        obtain ⟨j, rfl⟩ := Sum.isRight_iff.1 hr
        exact hf rfl
      obtain ⟨h1, h2⟩ := hout (i, a) hi
      simp only [moveFace, hp] at h1 h2
      have hpa := P.assemble_inner C hp
      have hqa := Q.assemble_inner C h1
      rw [hpa.1, hpa.2, hmove (i, a), hmove g, (hQ _).1, (hQ _).2]
      exact ⟨congrArg up3 hqa.1, hqa.2.trans h2⟩

/-- The patch `Q` arises from the patch `P` by a 2–3 move, up to isomorphisms of patches. -/
def IsTwoThreeMove {α α' : Type} {B : Type v} (P : Patch α B) (Q : Patch α' B) : Prop :=
  ∃ (γ : Type) (P₀ : Patch (γ ⊕ Fin 2) B) (Q₀ : Patch (γ ⊕ Fin 3) B),
    P₀.IsMove23 Q₀ ∧ P.IsIso P₀ ∧ Q.IsIso Q₀

/-- A 2–3 move up to isomorphism inside a patch is one of the gluing in every surrounding. -/
theorem IsTwoThreeMove.assemble {α α' τ : Type} {B : Type v} {P : Patch α B} {Q : Patch α' B}
    (h : P.IsTwoThreeMove Q) (C : Context τ B) :
    (P.assemble C).IsTwoThreeMove (Q.assemble C) := by
  obtain ⟨γ, P₀, Q₀, hm, hP, hQ⟩ := h
  exact ⟨_, _, _, hm.assemble C, (hP.assemble C).trans (isIso_reindex _ _),
    (hQ.assemble C).trans (isIso_reindex _ _)⟩

end Move

end Patch

end TetrahedralGluing
