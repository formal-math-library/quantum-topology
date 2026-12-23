/-
Families of disjoint patches.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MarkedMoves
import Canon.Lemmas.Topology.TetrahedralGluing.PatchUnion
import Mathlib.Data.Fintype.Option

/-!
# Replacing all patches of a family

The ports of a patch may be renamed, and a finite family of disjoint patches is again a patch.
When each member of a family may be exchanged for another with the same ports by moves that keep
the marks, in every marked surrounding, so may the whole family.
-/

universe u v w

open Equiv

namespace TetrahedralGluing

variable {α : Type u} {B : Type v} {τ : Type w}

/-- The same surroundings with the ports renamed. -/
def Pairing.mapPorts {B' : Type v} (C : Context τ B) (e : B ≃ B') : Context τ B' where
  partner x := (C.partner (x.map id e.symm)).map id e
  map x := C.map (x.map id e.symm)
  partner_partner x := by
    simp [Sum.map_map, C.partner_partner]
  partner_ne x h := by
    refine C.partner_ne (x.map id e.symm) ?_
    conv_rhs => rw [← h]
    simp [Sum.map_map]
  map_self x := by
    have h := C.map_self (x.map id e.symm)
    rcases x with f | b <;> simp only [Sum.map_inl, Sum.map_inr, id] at h ⊢ <;>
      refine h.trans ?_
    · cases C.partner (.inl f) <;> rfl
    · cases C.partner (.inr (e.symm b)) <;> rfl
  map_partner x := by
    simp [Sum.map_map, C.map_partner]

namespace Patch

/-- The same patch with the ports renamed. -/
def mapPorts {B' : Type v} (P : Patch α B) (e : B ≃ B') : Patch α B' where
  toPairing := P.toPairing.mapPorts e
  isLeft_port b := by
    have h : (P.toPairing.mapPorts e).partner (.inr b) = .inl (P.portFace (e.symm b)) := by
      simp [Pairing.mapPorts, ← P.inl_portFace]
    rw [h]
    rfl

/-- Renaming the ports on both sides does not change the gluing. -/
theorem assemble_mapPorts {B' : Type v} (P : Patch α B) (e : B ≃ B') (C : Context τ B) :
    (P.mapPorts e).assemble (C.mapPorts e) = P.assemble C := by
  symm
  refine (P.mapPorts e).eq_assemble _ _ (fun i g h => ?_) (fun x => ?_)
  · have h' : P.partner (.inl i) = .inl g := by
      simp only [mapPorts, Pairing.mapPorts, Sum.map_inl, id] at h
      cases hp : P.partner (.inl i) <;> simp [hp] at h ⊢
      exact h
    exact ⟨(P.assemble_inner C h').1, (P.assemble_inner C h').2⟩
  · have hemb : ∀ y : τ × Fin 4 ⊕ B', (P.mapPorts e).embed y = P.embed (y.map id e.symm) := by
      rintro (f | b)
      · rfl
      · have hf : (P.mapPorts e).portFace b = P.portFace (e.symm b) :=
          Sum.inl_injective (((P.mapPorts e).inl_portFace b).trans
            (by simp [mapPorts, Pairing.mapPorts, ← P.inl_portFace]))
        simp only [embed, hf, Sum.map_inr]
        rfl
    obtain ⟨h1, h2⟩ := P.assemble_embed C (x.map id e.symm)
    simp only [hemb]
    rw [h1, h2]
    simp [Pairing.mapPorts, Sum.map_map]

/-- Patches exchanged by moves keeping marks, after the ports of the one are renamed, assemble
to equivalent marked gluings. -/
theorem MarkedEquivalent.assemble_of_ports {α α' B B' τ : Type} {P : Patch α B}
    {Q : Patch α' B'} {e : B ≃ B'} {μ : α × Fin 4 → Prop} {ν : α' × Fin 4 → Prop}
    (h : (P.mapPorts e).MarkedEquivalent μ Q ν) (C : Context τ B) (m : τ × Fin 4 → Prop) :
    TetrahedralGluing.MarkedEquivalent (P.withMarks C m μ) (Q.withMarks (C.mapPorts e) m ν) := by
  have := h τ (C.mapPorts e) m
  simp only [withMarks, P.assemble_mapPorts e C] at this ⊢
  exact this

/-- A renaming of the two members of a union: the first may be exchanged alone. -/
theorem union_withMarks {α α' B B' τ : Type} (P : Patch α B) (R : Patch α' B')
    (C : Context τ (B ⊕ B')) (m : τ × Fin 4 → Prop) (μ : α × Fin 4 → Prop)
    (ν : α' × Fin 4 → Prop) :
    TetrahedralGluing.MarkedEquivalent
      ((P.union R).withMarks C m fun c =>
        Sum.elim (fun i => μ (i, c.2)) (fun i => ν (i, c.2)) c.1)
      (P.withMarks (R.absorb C)
        (fun c => Sum.elim (fun t => m (t, c.2)) (fun i => ν (i, c.2)) c.1) μ) := by
  have h := TetrahedralGluing.MarkedEquivalent.reindex ((P.union R).assemble C)
    (fun c => Sum.elim (fun t => m (t, c.2))
      (Sum.elim (fun i => μ (i, c.2)) (fun i => ν (i, c.2))) c.1) (absorbEquiv τ α α')
  rw [reindex_assemble_union] at h
  refine h.trans (TetrahedralGluing.MarkedEquivalent.of_iso (Equiv.refl _) (fun _ => 1)
    (fun f => by simp) ?_)
  rintro ⟨(t | i) | i, a⟩ <;> simp [absorbEquiv]

section Sigma

variable {J : Type} {α : J → Type} {B : J → Type}

/-- The patch made of a family of disjoint patches. -/
def sigma (P : ∀ j, Patch (α j) (B j)) : Patch (Σ j, α j) (Σ j, B j) where
  partner
    | .inl (⟨j, i⟩, a) =>
      ((P j).partner (.inl (i, a))).map (fun f => (⟨j, f.1⟩, f.2)) fun b => ⟨j, b⟩
    | .inr ⟨j, b⟩ => .inl (⟨j, ((P j).portFace b).1⟩, ((P j).portFace b).2)
  map
    | .inl (⟨j, i⟩, a) => (P j).map (.inl (i, a))
    | .inr ⟨j, b⟩ => (P j).map (.inr b)
  partner_partner x := by
    rcases x with ⟨⟨j, i⟩, a⟩ | ⟨j, b⟩
    · cases h : (P j).partner (.inl (i, a)) with
      | inl g =>
        have h' : (P j).partner (.inl g) = .inl (i, a) := by rw [← h, (P j).partner_partner]
        simp [h, h']
      | inr c =>
        have hf : (P j).portFace c = (i, a) := Sum.inl_injective
          (((P j).inl_portFace c).trans (by rw [← h, (P j).partner_partner]))
        simp [h, hf]
    · have h : (P j).partner (.inl ((P j).portFace b)) = .inr b := by
        rw [(P j).inl_portFace, (P j).partner_partner]
      simp [h]
  partner_ne x := by
    rcases x with ⟨⟨j, i⟩, a⟩ | ⟨j, b⟩
    · intro he
      cases h : (P j).partner (.inl (i, a)) with
      | inl g =>
        simp only [h, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq,
          true_and] at he
        exact (P j).partner_ne _ (h.trans (congrArg Sum.inl (Prod.ext he.1 he.2)))
      | inr c => simp [h] at he
    · simp
  map_self x := by
    rcases x with ⟨⟨j, i⟩, a⟩ | ⟨j, b⟩
    · refine ((P j).map_self (.inl (i, a))).trans ?_
      simp only
      cases (P j).partner (.inl (i, a)) <;> rfl
    · exact ((P j).map_self (.inr b)).trans (by rw [← (P j).inl_portFace]; rfl)
  map_partner x := by
    rcases x with ⟨⟨j, i⟩, a⟩ | ⟨j, b⟩
    · cases h : (P j).partner (.inl (i, a)) with
      | inl g => simp only [h, Sum.map_inl]; rw [← (P j).map_partner, h]
      | inr c => simp only [h, Sum.map_inr]; rw [← (P j).map_partner, h]
    · change (P j).map (.inl ((P j).portFace b)) = _
      rw [(P j).inl_portFace, (P j).map_partner]
  isLeft_port b := by
    obtain ⟨j, b⟩ := b
    rfl

/-- The marks of a family. -/
def sigmaMarks (μ : ∀ j, α j × Fin 4 → Prop) (c : (Σ j, α j) × Fin 4) : Prop :=
  μ c.1.1 (c.1.2, c.2)

/-- A family over no index is exchanged for any other. -/
theorem sigma_of_isEmpty [IsEmpty J] {β : J → Type} (P : ∀ j, Patch (α j) (B j))
    (Q : ∀ j, Patch (β j) (B j)) (μ : ∀ j, α j × Fin 4 → Prop) (ν : ∀ j, β j × Fin 4 → Prop) :
    (sigma P).MarkedEquivalent (sigmaMarks μ) (sigma Q) (sigmaMarks ν) := by
  have : IsEmpty (Σ j, α j) := inferInstance
  have : IsEmpty (Σ j, β j) := inferInstance
  exact .of_iso (Equiv.equivOfIsEmpty _ _) (fun _ => 1) (fun f => isEmptyElim f.1)
    fun c => isEmptyElim c.1

/-- Renaming the indices of a family. -/
theorem sigma_comp_equiv {J' : Type} (P : ∀ j, Patch (α j) (B j)) (e : J' ≃ J)
    (μ : ∀ j, α j × Fin 4 → Prop) :
    ((sigma fun j => P (e j)).mapPorts (Equiv.sigmaCongrLeft (β := B) e)).MarkedEquivalent
      (sigmaMarks fun j => μ (e j)) (sigma P) (sigmaMarks μ) := by
  refine .of_iso (Equiv.sigmaCongrLeft (β := α) e) (fun _ => 1) ?_ fun c => Iff.rfl
  intro r f
  obtain ⟨⟨j, i⟩, a⟩ := f
  simp only [r, mapPorts, Pairing.mapPorts, sigma, Sum.map_inl, id, Sum.elim_inl, Perm.one_apply,
    Equiv.sigmaCongrLeft_apply]
  cases (P (e j)).partner (.inl (i, a)) <;> simp

variable {α' : Option J → Type} {B' : Option J → Type}

/-- The indices of a family over one more index. -/
def optionSplit (γ : Option J → Type) : (Σ j, γ j) ≃ γ none ⊕ Σ j, γ (some j) where
  toFun
    | ⟨none, x⟩ => .inl x
    | ⟨some j, x⟩ => .inr ⟨j, x⟩
  invFun := Sum.elim (fun x => ⟨none, x⟩) fun y => ⟨some y.1, y.2⟩
  left_inv := by rintro ⟨_ | j, x⟩ <;> rfl
  right_inv := by rintro (x | ⟨j, x⟩) <;> rfl

/-- A family over one more index is the union of the new member and the rest. -/
theorem sigma_option (P : ∀ j, Patch (α' j) (B' j)) (μ : ∀ j, α' j × Fin 4 → Prop) :
    ((sigma P).mapPorts (optionSplit B')).MarkedEquivalent (sigmaMarks μ)
      ((P none).union (sigma fun j => P (some j))) fun c =>
        Sum.elim (fun i => μ none (i, c.2)) (fun i => sigmaMarks (fun j => μ (some j)) (i, c.2))
          c.1 := by
  refine .of_iso (optionSplit α') (fun _ => 1) ?_ (by rintro ⟨⟨_ | j, i⟩, a⟩ <;> rfl)
  intro r f
  obtain ⟨⟨_ | j, i⟩, a⟩ := f
  · simp only [r, mapPorts, Pairing.mapPorts, sigma, union, optionSplit, Sum.map_inl, id,
      Sum.elim_inl, Perm.one_apply, coe_fn_mk]
    cases (P none).partner (.inl (i, a)) <;> simp
  · simp only [r, mapPorts, Pairing.mapPorts, sigma, union, optionSplit, Sum.map_inl, id,
      Sum.elim_inl, Perm.one_apply, coe_fn_mk]
    cases (P (some j)).partner (.inl (i, a)) <;> simp

/-- The two members of a union may change places. -/
theorem union_comm {α β B₁ B₂ : Type} (P : Patch α B₁) (R : Patch β B₂)
    (μ : α × Fin 4 → Prop) (ν : β × Fin 4 → Prop) :
    ((P.union R).mapPorts (sumComm B₁ B₂)).MarkedEquivalent
      (fun c => Sum.elim (fun i => μ (i, c.2)) (fun i => ν (i, c.2)) c.1) (R.union P)
      fun c => Sum.elim (fun i => ν (i, c.2)) (fun i => μ (i, c.2)) c.1 := by
  refine .of_iso (sumComm α β) (fun _ => 1) ?_ (by rintro ⟨i | i, a⟩ <;> rfl)
  intro r f
  obtain ⟨i | i, a⟩ := f
  · simp only [r, mapPorts, Pairing.mapPorts, union, Sum.map_inl, id, Sum.elim_inl, Perm.one_apply,
      sumComm_apply, Sum.swap_inl]
    cases P.partner (.inl (i, a)) <;> simp
  · simp only [r, mapPorts, Pairing.mapPorts, union, Sum.map_inl, id, Sum.elim_inl, Perm.one_apply,
      sumComm_apply, Sum.swap_inr]
    cases R.partner (.inl (i, a)) <;> simp

end Sigma

/-- When every member of a finite family of disjoint patches may be exchanged by moves keeping
marks for another with the same ports, wherever `p` holds or some tetrahedron is outside, so may
the whole family, if `p` holds or some tetrahedron is outside each member. -/
theorem MarkedEquivalent.sigma_of {p : Prop} {J : Type} [Finite J] : ∀ {α β B : J → Type}
    {P : ∀ j, Patch (α j) (B j)} {Q : ∀ j, Patch (β j) (B j)} {μ : ∀ j, α j × Fin 4 → Prop}
    {ν : ∀ j, β j × Fin 4 → Prop}, (∀ j (τ : Type) (C : Context τ (B j)) (m : τ × Fin 4 → Prop),
      (p ∨ Nonempty τ) → TetrahedralGluing.MarkedEquivalent ((P j).withMarks C m (μ j))
        ((Q j).withMarks C m (ν j))) →
    ∀ (τ : Type) (C : Context τ (Σ j, B j)) (m : τ × Fin 4 → Prop),
      (p ∨ Nonempty τ ∨ Nontrivial J ∧ ∀ j, Nonempty (α j) ∧ Nonempty (β j)) →
      TetrahedralGluing.MarkedEquivalent ((Patch.sigma P).withMarks C m (sigmaMarks μ))
        ((Patch.sigma Q).withMarks C m (sigmaMarks ν)) := by
  induction J using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro α β B P Q μ ν h τ C m hτ
    let C' := C.mapPorts (Equiv.sigmaCongrLeft (β := B) e).symm
    have hback : C'.mapPorts (Equiv.sigmaCongrLeft (β := B) e) = C := by
      obtain ⟨p, m, _, _, _, _⟩ := C
      simp only [C', Pairing.mapPorts, Sum.map_map, Equiv.self_comp_symm,
        Function.comp_id, Equiv.symm_symm, Sum.map_id_id, id]
    have hP := (Patch.sigma_comp_equiv P e μ).assemble_of_ports C' m
    have hQ := (Patch.sigma_comp_equiv Q e ν).assemble_of_ports C' m
    rw [hback] at hP hQ
    exact hP.symm.trans ((ih (fun j => h (e j)) τ C' m
      (hτ.imp id (Or.imp id fun ⟨_, h⟩ => ⟨e.nontrivial, fun j => h (e j)⟩))).trans hQ)
  | h_empty =>
    intro α β B P Q μ ν _ τ C m _
    exact sigma_of_isEmpty P Q μ ν τ C m
  | @h_option J _ ih =>
    intro α β B P Q μ ν h τ C m hτ
    have hout : (p ∨ Nonempty (τ ⊕ Σ j, α (some j))) ∧ (p ∨ Nonempty (τ ⊕ β none)) := by
      rcases hτ with h | ⟨⟨t⟩⟩ | ⟨_, hne⟩
      · exact ⟨.inl h, .inl h⟩
      · exact ⟨.inr ⟨.inl t⟩, .inr ⟨.inl t⟩⟩
      · obtain ⟨j, hj⟩ := exists_ne (none : Option J)
        obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 hj
        obtain ⟨i⟩ := (hne (some j)).1
        obtain ⟨i'⟩ := (hne none).2
        exact ⟨.inr ⟨.inr ⟨j, i⟩⟩, .inr ⟨.inr i'⟩⟩
    -- the new member first, the others absorbed by the surroundings
    let C₁ := C.mapPorts (optionSplit B)
    let R := Patch.sigma fun j => P (some j)
    let R' := Patch.sigma fun j => Q (some j)
    let C₂ := C₁.mapPorts (sumComm (B none) (Σ j, B (some j)))
    refine ((sigma_option P μ).assemble_of_ports C m).trans (.trans ?_
      ((sigma_option Q ν).assemble_of_ports C m).symm)
    refine (union_withMarks (P none) R C₁ m (μ none) _).trans ((h none _ _ _ hout.1).trans ?_)
    refine (union_withMarks (Q none) R C₁ m (ν none) _).symm.trans ?_
    exact ((union_comm (Q none) R _ _).assemble_of_ports C₁ m).trans
      ((union_withMarks R (Q none) C₂ m _ _).trans ((ih (fun j => h (some j)) _ _ _ (hout.2.imp id Or.inl)).trans
        ((union_withMarks R' (Q none) C₂ m _ _).symm.trans
          ((union_comm (Q none) R' _ _).assemble_of_ports C₁ m).symm)))

/-- When every member of a finite family of disjoint patches may be exchanged by moves keeping
marks for another with the same ports, so may the whole family. -/
theorem MarkedEquivalent.sigma {J : Type} [Finite J] {α β B : J → Type}
    {P : ∀ j, Patch (α j) (B j)} {Q : ∀ j, Patch (β j) (B j)} {μ : ∀ j, α j × Fin 4 → Prop}
    {ν : ∀ j, β j × Fin 4 → Prop} (h : ∀ j, (P j).MarkedEquivalent (μ j) (Q j) (ν j)) :
    (Patch.sigma P).MarkedEquivalent (sigmaMarks μ) (Patch.sigma Q) (sigmaMarks ν) :=
  fun τ C m => Patch.MarkedEquivalent.sigma_of (p := True) (fun j τ C m _ => h j τ C m) τ C m (.inl trivial)

end Patch

end TetrahedralGluing
