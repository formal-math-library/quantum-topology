/-
Disjoint unions of patches.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Patch

/-!
# Disjoint patches

A patch can be absorbed by its surroundings, leaving the ports of another patch.  So the gluing
assembled from two disjoint patches is assembled from the first and surroundings that contain
the second, and the first may be replaced alone.
-/

universe u v w

open Equiv

namespace TetrahedralGluing

namespace Patch

variable {α : Type u} {B : Type v} {α' : Type u} {B' : Type v} {τ : Type w}

/-- A gluing is assembled from a patch and surroundings when it agrees with the patch inside
and with the surroundings on every face or port of theirs. -/
theorem eq_assemble (P : Patch α B) (C : Context τ B) (K : TetrahedralGluing (τ ⊕ α))
    (inner : ∀ i g : α × Fin 4, P.partner (.inl i) = .inl g →
      K.partner (.inr i.1, i.2) = (.inr g.1, g.2) ∧ K.vertexMap (.inr i.1, i.2) = P.map (.inl i))
    (outer : ∀ x, K.partner (P.embed x).1 = (P.embed (C.partner x)).1 ∧
      K.vertexMap (P.embed x).1 = (P.embed (C.partner x)).2 * C.map x * (P.embed x).2⁻¹) :
    K = P.assemble C := by
  have key : ∀ f, K.partner f = (P.assemble C).partner f ∧
      K.vertexMap f = (P.assemble C).vertexMap f := by
    intro f
    rcases hc : P.classify f with ⟨x, p⟩ | ⟨g, p⟩
    · obtain rfl : (P.embed x).1 = f := congrArg Prod.fst (P.embed_of_classify hc)
      rw [(P.assemble_embed C x).1, (P.assemble_embed C x).2]
      exact outer x
    · obtain ⟨t | i, a⟩ := f
      · simp [classify] at hc
      cases hp : P.partner (.inl (i, a)) with
      | inr b => simp [classify, hp] at hc
      | inl k =>
        rw [(P.assemble_inner C hp).1, (P.assemble_inner C hp).2]
        exact inner (i, a) k hp
  exact gluing_ext (fun f => (key f).1) fun f => (key f).2

/-- The disjoint union of two patches. -/
def union (P : Patch α B) (R : Patch α' B') : Patch (α ⊕ α') (B ⊕ B') where
  partner
    | .inl (.inl i, a) => (P.partner (.inl (i, a))).map (fun f => (.inl f.1, f.2)) .inl
    | .inl (.inr i, a) => (R.partner (.inl (i, a))).map (fun f => (.inr f.1, f.2)) .inr
    | .inr (.inl b) => .inl (.inl (P.portFace b).1, (P.portFace b).2)
    | .inr (.inr b) => .inl (.inr (R.portFace b).1, (R.portFace b).2)
  map
    | .inl (.inl i, a) => P.map (.inl (i, a))
    | .inl (.inr i, a) => R.map (.inl (i, a))
    | .inr (.inl b) => P.map (.inr b)
    | .inr (.inr b) => R.map (.inr b)
  partner_partner x := by
    have hP : ∀ b, P.partner (.inl (P.portFace b)) = .inr b := fun b => by
      rw [P.inl_portFace, P.partner_partner]
    have hR : ∀ b, R.partner (.inl (R.portFace b)) = .inr b := fun b => by
      rw [R.inl_portFace, R.partner_partner]
    rcases x with ⟨i | i, a⟩ | b | b
    · cases h : P.partner (.inl (i, a)) with
      | inl g =>
        have h' : P.partner (.inl g) = .inl (i, a) := by rw [← h, P.partner_partner]
        simp [h, h']
      | inr c =>
        have hf : P.portFace c = (i, a) := Sum.inl_injective
          ((P.inl_portFace c).trans (by rw [← h, P.partner_partner]))
        simp [h, hf]
    · cases h : R.partner (.inl (i, a)) with
      | inl g =>
        have h' : R.partner (.inl g) = .inl (i, a) := by rw [← h, R.partner_partner]
        simp [h, h']
      | inr c =>
        have hf : R.portFace c = (i, a) := Sum.inl_injective
          ((R.inl_portFace c).trans (by rw [← h, R.partner_partner]))
        simp [h, hf]
    · simp [hP]
    · simp [hR]
  partner_ne x := by
    rcases x with ⟨i | i, a⟩ | b | b
    · intro he
      cases h : P.partner (.inl (i, a)) with
      | inl g =>
        simp only [h, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq] at he
        exact P.partner_ne _ (h.trans (congrArg Sum.inl (Prod.ext he.1 he.2)))
      | inr c => simp [h] at he
    · intro he
      cases h : R.partner (.inl (i, a)) with
      | inl g =>
        simp only [h, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at he
        exact R.partner_ne _ (h.trans (congrArg Sum.inl (Prod.ext he.1 he.2)))
      | inr c => simp [h] at he
    all_goals simp
  map_self x := by
    rcases x with ⟨i | i, a⟩ | b | b
    · refine (P.map_self (.inl (i, a))).trans ?_
      simp only
      cases P.partner (.inl (i, a)) <;> rfl
    · refine (R.map_self (.inl (i, a))).trans ?_
      simp only
      cases R.partner (.inl (i, a)) <;> rfl
    · exact (P.map_self (.inr b)).trans (by rw [← P.inl_portFace]; rfl)
    · exact (R.map_self (.inr b)).trans (by rw [← R.inl_portFace]; rfl)
  map_partner x := by
    rcases x with ⟨i | i, a⟩ | b | b
    · cases h : P.partner (.inl (i, a)) with
      | inl g => simp only [h, Sum.map_inl]; rw [← P.map_partner, h]
      | inr c => simp only [h, Sum.map_inr]; rw [← P.map_partner, h]
    · cases h : R.partner (.inl (i, a)) with
      | inl g => simp only [h, Sum.map_inl]; rw [← R.map_partner, h]
      | inr c => simp only [h, Sum.map_inr]; rw [← R.map_partner, h]
    · change P.map (.inl (P.portFace b)) = _
      rw [P.inl_portFace, P.map_partner]
    · change R.map (.inl (R.portFace b)) = _
      rw [R.inl_portFace, R.map_partner]
  isLeft_port b := by cases b <;> rfl

/-- What a face or port of the surroundings stands for when a patch is absorbed by them. -/
def absorbEmbed (R : Patch α' B') :
    τ × Fin 4 ⊕ (B ⊕ B') → ((τ ⊕ α') × Fin 4 ⊕ B) × Perm (Fin 4)
  | .inl f => (.inl (.inl f.1, f.2), 1)
  | .inr (.inl b) => (.inr b, 1)
  | .inr (.inr b) => (.inl (.inr (R.portFace b).1, (R.portFace b).2), R.map (.inr b))

/-- What a face or port is seen as when a patch has been absorbed by the surroundings. -/
def absorbClassify (R : Patch α' B') :
    (τ ⊕ α') × Fin 4 ⊕ B →
      (τ × Fin 4 ⊕ (B ⊕ B')) × Perm (Fin 4) ⊕ ((τ ⊕ α') × Fin 4 ⊕ B) × Perm (Fin 4)
  | .inr b => .inl (.inr (.inl b), 1)
  | .inl f =>
    (R.classify f).map (fun x => (x.1.map id .inr, x.2)) fun g => (.inl g.1, g.2)

/-- The surroundings of a patch after another, disjoint from it, has been absorbed by them. -/
def absorb (R : Patch α' B') (C : Context τ (B ⊕ B')) : Context (τ ⊕ α') B where
  partner y := Sum.elim (fun x => (R.absorbEmbed (C.partner x.1)).1) (fun g => g.1)
    (R.absorbClassify y)
  map y := Sum.elim (fun x => (R.absorbEmbed (C.partner x.1)).2 * C.map x.1 * x.2)
    (fun g => g.2) (R.absorbClassify y)
  partner_partner y := by
    rcases hy : R.absorbClassify y with ⟨x, p⟩ | ⟨g, p⟩
    · simp [classify_absorbEmbed R, C.partner_partner, embed_of_absorbClassify R hy]
    · simp [(absorbClassify_inr R hy).1]
  partner_ne y := by
    rcases hy : R.absorbClassify y with ⟨x, p⟩ | ⟨g, p⟩
    · intro he
      simp only [Sum.elim_inl] at he
      have h := classify_absorbEmbed R (C.partner x)
      rw [he, hy] at h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact C.partner_ne x h.1.symm
    · simpa using (absorbClassify_inr R hy).2.1
  map_self y := by
    rcases hy : R.absorbClassify y with ⟨x, p⟩ | ⟨g, p⟩
    · have hx : p⁻¹ (portLabel x) = portLabel y := by
        simpa [embed_of_absorbClassify R hy] using absorbEmbed_label R x
      rw [← hx]
      simp [C.map_self, absorbEmbed_label R]
    · simpa using (absorbClassify_inr R hy).2.2
  map_partner y := by
    rcases hy : R.absorbClassify y with ⟨x, p⟩ | ⟨g, p⟩
    · simp [classify_absorbEmbed R, C.partner_partner, C.map_partner,
        embed_of_absorbClassify R hy, mul_assoc]
    · simp [(absorbClassify_inr R hy).1]
where
  classify_absorbEmbed (R : Patch α' B') (x : τ × Fin 4 ⊕ (B ⊕ B')) :
      R.absorbClassify (R.absorbEmbed x).1 = .inl (x, (R.absorbEmbed x).2⁻¹) := by
    rcases x with f | b | b
    · have := R.classify_embed (τ := τ) (.inl f)
      simp only [embed] at this
      simp [absorbEmbed, absorbClassify, this]
    · simp [absorbEmbed, absorbClassify]
    · have := R.classify_embed (τ := τ) (.inr b)
      simp only [embed] at this
      simp [absorbEmbed, absorbClassify, this]
  embed_of_absorbClassify (R : Patch α' B') {y : (τ ⊕ α') × Fin 4 ⊕ B}
      {x : τ × Fin 4 ⊕ (B ⊕ B')} {p : Perm (Fin 4)} (h : R.absorbClassify y = .inl (x, p)) :
      R.absorbEmbed x = (y, p⁻¹) := by
    rcases y with f | b
    · simp only [absorbClassify] at h
      rcases hf : R.classify f with ⟨z, q⟩ | ⟨z, q⟩
      · simp only [hf, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := R.embed_of_classify hf
        rcases z with z | z <;>
          simp_all [absorbEmbed, embed, Prod.ext_iff]
      · simp [hf] at h
    · simp only [absorbClassify, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [absorbEmbed]
  absorbClassify_inr (R : Patch α' B') {y g : (τ ⊕ α') × Fin 4 ⊕ B} {p : Perm (Fin 4)}
      (h : R.absorbClassify y = .inr (g, p)) :
      R.absorbClassify g = .inr (y, p⁻¹) ∧ g ≠ y ∧ p (portLabel y) = portLabel g := by
    rcases y with f | b
    · simp only [absorbClassify] at h
      rcases hf : R.classify f with ⟨z, q⟩ | ⟨z, q⟩
      · simp [hf] at h
      · simp only [hf, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := R.classify_inr hf
        exact ⟨by simp [absorbClassify, h1], fun he => h2 (Sum.inl_injective he), h3⟩
    · simp [absorbClassify] at h
  absorbEmbed_label (R : Patch α' B') (x : τ × Fin 4 ⊕ (B ⊕ B')) :
      (R.absorbEmbed (B := B) x).2 (portLabel x) = portLabel (R.absorbEmbed (B := B) x).1 := by
    rcases x with f | b | b
    · rfl
    · rfl
    · have := R.embed_label (τ := τ) (.inr b)
      simpa [embed, absorbEmbed, portLabel] using this

/-- The bijection of the tetrahedra when the second of two patches joins the surroundings. -/
def absorbEquiv (τ : Type w) (α α' : Type u) : τ ⊕ (α ⊕ α') ≃ (τ ⊕ α') ⊕ α :=
  ((Equiv.refl τ).sumCongr (sumComm α α')).trans (sumAssoc τ α' α).symm

/-- The gluing assembled from two disjoint patches, renumbered, is that assembled from the first
and the surroundings that have absorbed the second. -/
theorem reindex_assemble_union (P : Patch α B) (R : Patch α' B') (C : Context τ (B ⊕ B')) :
    ((P.union R).assemble C).reindex (absorbEquiv τ α α') = P.assemble (R.absorb C) := by
  obtain ⟨e, he⟩ : ∃ e, e = absorbEquiv τ α α' := ⟨_, rfl⟩
  rw [← he]
  refine P.eq_assemble _ _ (fun i g h => ?_) (fun y => ?_)
  · have hu : (P.union R).partner (.inl (.inl i.1, i.2)) = .inl (.inl g.1, g.2) := by
      simp [union, h]
    obtain ⟨h1, h2⟩ := (P.union R).assemble_inner C hu
    simp only [reindex]
    rw [show e.symm (.inr i.1) = .inr (.inl i.1) by simp [he, absorbEquiv], h1, h2]
    exact ⟨by simp [he, absorbEquiv], rfl⟩
  have hemb : ∀ x : τ × Fin 4 ⊕ (B ⊕ B'),
      (P.embed (R.absorbEmbed x).1).1 =
          (e ((P.union R).embed x).1.1, ((P.union R).embed x).1.2) ∧
        ((P.union R).embed x).2 = (P.embed (R.absorbEmbed x).1).2 * (R.absorbEmbed x).2 := by
    rintro (f | b | b)
    · simp [absorbEmbed, embed, he, absorbEquiv]
    · have : (P.union R).portFace (.inl b) = (.inl (P.portFace b).1, (P.portFace b).2) :=
        Sum.inl_injective ((P.union R).inl_portFace _)
      simp only [absorbEmbed, embed, this, mul_one]
      exact ⟨by simp [he, absorbEquiv], rfl⟩
    · have : (P.union R).portFace (.inr b) = (.inr (R.portFace b).1, (R.portFace b).2) :=
        Sum.inl_injective ((P.union R).inl_portFace _)
      simp only [absorbEmbed, embed, this, one_mul]
      exact ⟨by simp [he, absorbEquiv], rfl⟩
  rcases hy : R.absorbClassify y with ⟨x, p⟩ | ⟨g, p⟩
  · have hy' := absorb.embed_of_absorbClassify R hy
    obtain ⟨e1, e2⟩ := hemb x
    obtain ⟨d1, d2⟩ := hemb (C.partner x)
    rw [hy'] at e1 e2
    obtain ⟨k1, k2⟩ := (P.union R).assemble_embed C x
    simp only [absorb, hy, Sum.elim_inl, e1, reindex, e.symm_apply_apply, k1, k2, d1, d2, e2,
      mul_inv_rev, inv_inv]
    exact ⟨trivial, by simp [mul_assoc]⟩
  · rcases y with f | b
    · obtain ⟨t | i, a⟩ := f
      · simp [absorbClassify, classify] at hy
      cases hp : R.partner (.inl (i, a)) with
      | inr b => simp [absorbClassify, classify, hp] at hy
      | inl k =>
        simp only [absorbClassify, classify, hp, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        have hu : (P.union R).partner (.inl (.inr i, a)) = .inl (.inr k.1, k.2) := by
          simp [union, hp]
        obtain ⟨h1, h2⟩ := (P.union R).assemble_inner C hu
        simp only [absorb, absorbClassify, classify, hp, Sum.map_inr, Sum.elim_inr, embed,
          inv_one, mul_one, one_mul, reindex]
        rw [show e.symm (.inl (.inr i)) = .inr (.inr i) by simp [he, absorbEquiv], h1, h2]
        exact ⟨by simp [he, absorbEquiv], rfl⟩
    · simp [absorbClassify] at hy

/-- The gluing assembled from two disjoint patches is that assembled from the first and the
surroundings that have absorbed the second. -/
theorem assemble_union (P : Patch α B) (R : Patch α' B') (C : Context τ (B ⊕ B')) :
    ((P.union R).assemble C).IsIso (P.assemble (R.absorb C)) :=
  reindex_assemble_union P R C ▸ isIso_reindex _ _

end Patch

end TetrahedralGluing
