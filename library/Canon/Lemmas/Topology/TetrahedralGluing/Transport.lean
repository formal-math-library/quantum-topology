/-
Surroundings carried along bijections, and surroundings with one more pair of ports.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Join

/-!
# Carrying surroundings along

A pairing is carried along a bijection of the faces with relabellings of their vertices.  When
such a renaming of tetrahedra and ports carries one patch to another, it carries every gluing
assembled from the first to the gluing assembled from the second and the carried surroundings.
Surroundings also determine the gluing that a patch assembles with them, and conversely.
-/

open Equiv

namespace TetrahedralGluing

variable {τ τ' α α' B B' : Type}

/-- A pairing carried along a bijection, with relabellings that respect the labels. -/
def Pairing.transport {X X' : Type} {lab : X → Fin 4} {lab' : X' → Fin 4} (C : Pairing X lab)
    (e : X ≃ X') (r : X → Perm (Fin 4)) (hr : ∀ x, r x (lab x) = lab' (e x)) :
    Pairing X' lab' where
  partner y := e (C.partner (e.symm y))
  map y := r (C.partner (e.symm y)) * C.map (e.symm y) * (r (e.symm y))⁻¹
  partner_partner y := by simp [C.partner_partner]
  partner_ne y h := C.partner_ne (e.symm y) (e.injective (h.trans (e.apply_symm_apply y).symm))
  map_self y := by
    have : (r (e.symm y))⁻¹ (lab' y) = lab (e.symm y) := by
      rw [Perm.inv_eq_iff_eq, hr, e.apply_symm_apply]
    rw [Perm.mul_apply, Perm.mul_apply, this, C.map_self, hr]
  map_partner y := by simp [C.partner_partner, C.map_partner, mul_assoc]

/-- The bijection of faces and ports along bijections of tetrahedra and ports. -/
def faceEquiv (g : τ ≃ τ') (π : τ → Perm (Fin 4)) (p : B ≃ B') :
    τ × Fin 4 ⊕ B ≃ τ' × Fin 4 ⊕ B' where
  toFun := Sum.map (fun f => (g f.1, π f.1 f.2)) p
  invFun := Sum.map (fun f => (g.symm f.1, (π (g.symm f.1))⁻¹ f.2)) p.symm
  left_inv := by rintro (f | b) <;> simp
  right_inv := by rintro (f | b) <;> simp

/-- The relabelling at a face or port. -/
def faceFrame (π : τ → Perm (Fin 4)) (r : B → Perm (Fin 4)) : τ × Fin 4 ⊕ B → Perm (Fin 4) :=
  Sum.elim (fun f => π f.1) r

/-- The relabellings respect the labels when the ports keep theirs. -/
theorem faceFrame_label (g : τ ≃ τ') (π : τ → Perm (Fin 4)) (p : B ≃ B')
    {r : B → Perm (Fin 4)} (hr : ∀ b, r b 3 = 3) (x : τ × Fin 4 ⊕ B) :
    faceFrame π r x (portLabel x) = portLabel (faceEquiv g π p x) := by
  rcases x with f | b <;> simp [faceFrame, faceEquiv, portLabel, hr]

/-- Surroundings carried along bijections of their tetrahedra and ports. -/
def Pairing.carryContext (C : Context τ B) (g : τ ≃ τ') (π : τ → Perm (Fin 4)) (p : B ≃ B')
    (r : B → Perm (Fin 4)) (hr : ∀ b, r b 3 = 3) : Context τ' B' :=
  C.transport (faceEquiv g π p) (faceFrame π r) (faceFrame_label g π p hr)

namespace Patch

/-- A renaming of tetrahedra and ports that carries the patch `P` to `P'`. -/
def IsCarriedTo (P : Patch α B) (P' : Patch α' B') (ea : α ≃ α') (πa : α → Perm (Fin 4))
    (p : B ≃ B') (r : B → Perm (Fin 4)) : Prop :=
  ∀ x, P'.partner (faceEquiv ea πa p x) = faceEquiv ea πa p (P.partner x) ∧
    P'.map (faceEquiv ea πa p x) =
      faceFrame πa r (P.partner x) * P.map x * (faceFrame πa r x)⁻¹

instance [Fintype α] [DecidableEq α'] [Fintype B] [DecidableEq B'] (P : Patch α B)
    (P' : Patch α' B') (ea : α ≃ α') (πa : α → Perm (Fin 4)) (p : B ≃ B')
    (r : B → Perm (Fin 4)) : Decidable (P.IsCarriedTo P' ea πa p r) :=
  inferInstanceAs (Decidable (∀ _, _ ∧ _))

variable {P : Patch α B} {P' : Patch α' B'} {ea : α ≃ α'} {πa : α → Perm (Fin 4)} {p : B ≃ B'}
  {r : B → Perm (Fin 4)}

/-- Carried patches assemble with carried surroundings to the relabelled gluing. -/
theorem IsCarriedTo.relabel_assemble (h : P.IsCarriedTo P' ea πa p r) (hr : ∀ b, r b 3 = 3)
    (C : Context τ B) (g : τ ≃ τ') (π : τ → Perm (Fin 4)) :
    (P.assemble C).relabel (g.sumCongr ea) (Sum.elim π πa) =
      P'.assemble (C.carryContext g π p r hr) := by
  refine P'.eq_assemble _ _ (fun i k hik => ?_) (fun y => ?_)
  · obtain ⟨a, ha⟩ := ea.surjective i.1
    obtain ⟨c, hc⟩ := (πa a).surjective i.2
    obtain ⟨h1, h2⟩ := h (.inl (a, c))
    have hi : faceEquiv ea πa p (.inl (a, c)) = .inl i := by simp [faceEquiv, *]
    rw [hi, hik] at h1
    rw [hi] at h2
    rcases hp : P.partner (.inl (a, c)) with ⟨s, d⟩ | b
    · obtain ⟨k1, k2⟩ := P.assemble_inner C hp
      rw [hp] at h1 h2
      simp only [faceEquiv, coe_fn_mk, Sum.map_inl, Sum.inl.injEq] at h1
      subst h1
      have hback : (πa a).symm i.2 = c := by rw [← hc]; simp
      have hsymm : ea.symm i.1 = a := by rw [← ha]; simp
      simp only [relabel, sumCongr_symm, sumCongr_apply, Sum.map_inr, Sum.elim_inr,
        Perm.inv_def, hsymm, hback, k1, k2]
      exact ⟨by simp, by simp [h2, faceFrame, Perm.inv_def]⟩
    · rw [hp] at h1
      simp [faceEquiv] at h1
  obtain ⟨x, rfl⟩ := (faceEquiv g π p).surjective y
  have hemb : ∀ x : τ × Fin 4 ⊕ B,
      P'.embed (faceEquiv g π p x) =
        ((g.sumCongr ea (P.embed x).1.1, Sum.elim π πa (P.embed x).1.1 (P.embed x).1.2),
          Sum.elim π πa (P.embed x).1.1 * (P.embed x).2 * (faceFrame π r x)⁻¹) := by
    rintro (f | b)
    · simp [embed, faceEquiv, faceFrame]
    · obtain ⟨h1, h2⟩ := h (.inr b)
      have e1 : faceEquiv ea πa p (.inr b) = .inr (p b) := rfl
      rw [e1, ← P.inl_portFace] at h1 h2
      have hf : P'.portFace (p b) = _ := Sum.inl_injective ((P'.inl_portFace _).trans h1)
      change P'.embed (.inr (p b)) = _
      simp only [embed, hf, h2]
      simp [faceFrame]
  obtain ⟨k1, k2⟩ := P.assemble_embed C x
  simp only [Pairing.carryContext, Pairing.transport, symm_apply_apply, hemb]
  simp only [relabel, symm_apply_apply, Perm.inv_eq_iff_eq.2 rfl, k1, k2]
  exact ⟨trivial, by simp [mul_assoc]⟩

/-- Carried patches assemble with carried surroundings to isomorphic gluings. -/
theorem IsCarriedTo.isIso_assemble (h : P.IsCarriedTo P' ea πa p r) (hr : ∀ b, r b 3 = 3)
    (C : Context τ B) (g : τ ≃ τ') (π : τ → Perm (Fin 4)) :
    (P.assemble C).IsIso (P'.assemble (C.carryContext g π p r hr)) :=
  h.relabel_assemble hr C g π ▸ isIso_relabel _ _ _

/-- A patch assembles different surroundings to different gluings. -/
theorem assemble_injective (P : Patch α B) :
    Function.Injective (P.assemble : Context τ B → TetrahedralGluing (τ ⊕ α)) := by
  intro C D h
  have inj : ∀ x y : τ × Fin 4 ⊕ B, (P.embed x).1 = (P.embed y).1 → x = y := by
    intro x y hxy
    have := P.classify_embed x
    rw [hxy, P.classify_embed y] at this
    simp only [Sum.inl.injEq, Prod.mk.injEq] at this
    exact this.1.symm
  have key : ∀ x, C.partner x = D.partner x ∧ C.map x = D.map x := fun x => by
    obtain ⟨c1, c2⟩ := P.assemble_embed C x
    obtain ⟨d1, d2⟩ := P.assemble_embed D x
    rw [h] at c1 c2
    have e := inj _ _ (c1.symm.trans d1)
    refine ⟨e, ?_⟩
    have h' := c2.symm.trans d2
    rw [e] at h'
    simpa using h'
  exact Pairing.ext (fun x => (key x).1) fun x => (key x).2

end Patch

/-- Surroundings with two further ports glued to each other. -/
def Pairing.connect (C : Context τ B) (ν : Perm (Fin 4)) (hν : ν 3 = 3) :
    Context τ (B ⊕ Fin 2) where
  partner
    | .inl f => oldPort (C.partner (.inl f))
    | .inr (.inl b) => oldPort (C.partner (.inr b))
    | .inr (.inr q) => .inr (.inr (swap 0 1 q))
  map
    | .inl f => C.map (.inl f)
    | .inr (.inl b) => C.map (.inr b)
    | .inr (.inr q) => if q = 0 then ν else ν⁻¹
  partner_partner x := by
    obtain ⟨x, rfl⟩ | rfl | rfl := oldPort_cases x
    · rcases x with f | b <;> simp only [Sum.map_inl, Sum.map_inr, id] <;>
        rcases hy : C.partner _ with g | c <;> simp only [Sum.map_inl, Sum.map_inr, id] <;>
        rw [← hy, C.partner_partner] <;> rfl
    all_goals simp
  partner_ne x := by
    obtain ⟨x, rfl⟩ | rfl | rfl := oldPort_cases x
    · rcases x with f | b <;> simp only [Sum.map_inl, Sum.map_inr, id] <;>
        exact fun h => C.partner_ne _ (oldPort_injective h)
    all_goals simp
  map_self x := by
    obtain ⟨x, rfl⟩ | rfl | rfl := oldPort_cases x
    · rcases x with f | b <;> simp only [Sum.map_inl, Sum.map_inr, id] <;>
        rw [portLabel_oldPort, ← C.map_self] <;> rfl
    · simpa [portLabel] using hν
    · simpa [portLabel] using ν.symm_apply_eq.2 hν.symm
  map_partner x := by
    obtain ⟨x, rfl⟩ | rfl | rfl := oldPort_cases x
    · rcases x with f | b <;> simp only [Sum.map_inl, Sum.map_inr, id] <;>
        rcases hy : C.partner _ with g | c <;> simp only [Sum.map_inl, Sum.map_inr, id] <;>
        rw [← hy, C.map_partner]
    all_goals simp

/-- Two further ports glued to each other are two faces joined in the patch. -/
theorem Patch.assemble_connect (P : Patch α (B ⊕ Fin 2)) (C : Context τ B) {ν : Perm (Fin 4)}
    (hν : ν 3 = 3) : P.assemble (C.connect ν hν) = (P.join ν hν).assemble C := by
  obtain ⟨D, hD⟩ := P.exists_assemble_eq_join (C.connect ν hν) hν rfl rfl
  suffices D = C by rw [hD, this]
  have hface : ∀ b, (P.join ν hν).portFace b = P.portFace (.inl b) := fun b =>
    Sum.inl_injective ((P.join ν hν).inl_portFace b)
  have hemb : ∀ x : τ × Fin 4 ⊕ B, (P.join ν hν).embed x = P.embed (oldPort x) := by
    rintro (f | b)
    · rfl
    · simp only [embed, hface]
      rfl
  have inj : ∀ x y : τ × Fin 4 ⊕ B, (P.embed (oldPort x)).1 = (P.embed (oldPort y)).1 → x = y := by
    intro x y hxy
    have := P.classify_embed (oldPort x)
    rw [hxy, P.classify_embed] at this
    simp only [Sum.inl.injEq, Prod.mk.injEq] at this
    exact (oldPort_injective this.1).symm
  have key : ∀ x, D.partner x = C.partner x ∧ D.map x = C.map x := fun x => by
    obtain ⟨d1, d2⟩ := (P.join ν hν).assemble_embed D x
    obtain ⟨c1, c2⟩ := P.assemble_embed (C.connect ν hν) (oldPort x)
    have hx : (C.connect ν hν).partner (oldPort x) = oldPort (C.partner x) ∧
        (C.connect ν hν).map (oldPort x) = C.map x := by
      rcases x with f | b <;> exact ⟨rfl, rfl⟩
    rw [hx.1] at c1 c2
    rw [hx.2, hD] at c2
    rw [hD] at c1
    simp only [hemb] at d1 d2
    have e := inj _ _ (d1.symm.trans c1)
    refine ⟨e, ?_⟩
    have h' := d2.symm.trans c2
    rw [e] at h'
    simpa using h'
  exact Pairing.ext (fun x => (key x).1) fun x => (key x).2

end TetrahedralGluing
