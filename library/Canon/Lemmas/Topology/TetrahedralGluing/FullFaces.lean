/-
Removing the faces with all three corners at a material vertex.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MaterialVertex

/-!
# Faces inside a vertex

A face is full at a vertex when its three corners are there.  If some position starts at the
vertex and some face is full, some tetrahedron has exactly three corners there, and the 2–3 move
at its full face leaves fewer full faces.  So it is enough to relate the positions at material
vertices without full faces.
-/

open Equiv

namespace TetrahedralGluing

variable {σ τ : Type}

/-- The three corners of the face are at the vertex. -/
def IsFullFace (K : TetrahedralGluing σ) (w : K.EndPair) (f : σ × Fin 4) : Prop :=
  ∀ i, i ≠ f.2 → K.cornerClass (f.1, i) = w

/-- The number of full faces at a vertex. -/
noncomputable def fullCount (K : TetrahedralGluing σ) (w : K.EndPair) : ℕ :=
  Nat.card {f // K.IsFullFace w f}

/-- The corners of glued faces are at the same vertices. -/
theorem cornerClass_map (K : TetrahedralGluing σ) {t : σ} {a i : Fin 4} (h : a ≠ i) :
    K.cornerClass ((K.partner (t, a)).1, K.vertexMap (t, a) i) = K.cornerClass (t, i) :=
  K.endPair_map h h

/-- The partner of a full face is full. -/
theorem IsFullFace.partner {K : TetrahedralGluing σ} {w : K.EndPair} {f : σ × Fin 4}
    (h : K.IsFullFace w f) : K.IsFullFace w (K.partner f) := by
  intro j hj
  obtain ⟨i, rfl⟩ := (K.vertexMap f).surjective j
  have hi : f.2 ≠ i := fun e => hj (by rw [← e, K.vertexMap_self])
  exact (K.cornerClass_map hi).trans (h i hi.symm)

/-- If a position starts at a vertex with a full face, some full face belongs to a tetrahedron
with a corner off the vertex. -/
theorem exists_fullFace_not_full {K : TetrahedralGluing σ} {w : K.EndPair}
    {x : σ × Fin 4 × Fin 4} (hx : K.StartsAt w x) {f : σ × Fin 4} (hf : K.IsFullFace w f) :
    ∃ g, K.IsFullFace w g ∧ K.cornerClass g ≠ w := by
  by_contra hno
  push Not at hno
  let P : σ × Fin 4 × Fin 4 → Prop := fun c => ∀ i, K.cornerClass (c.1, i) = w
  have full : ∀ g : σ × Fin 4, K.IsFullFace w g → ∀ i, K.cornerClass (g.1, i) = w := fun g hg i =>
    if hi : i = g.2 then by rw [hi]; exact hno g hg else hg i hi
  have key : ∀ {u v}, Relation.EqvGen K.PairGlued u v → (P u ↔ P v) := by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨a, -, -, rfl⟩ := h
      constructor
      · exact fun hu => full _ (IsFullFace.partner (f := (u.1, a)) fun i _ => hu i)
      · intro hv
        have h2 : K.IsFullFace w (K.partner (u.1, a)) := fun i _ => hv i
        have h3 := h2.partner
        rw [K.partner_partner] at h3
        exact full _ h3
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v z _ _ ih ih' => exact ih.trans ih'
  obtain ⟨i, hi⟩ : ∃ i, i ≠ f.2 := ⟨f.2 + 1, by generalize f.2 = a; revert a; decide⟩
  have h := (key (u := (f.1, i, i)) (v := (x.1, x.2.1, x.2.1))
    (Quot.eqvGen_exact ((hf i hi).trans hx.1.symm))).1 (full f hf)
  exact hx.2 (h x.2.2)

section Move

open Patch

variable (C : Context τ (Fin 2 × Fin 3))

/-- A 2–3 move at a full face whose tetrahedron has a corner off the vertex leaves fewer full
faces. -/
theorem fullCount_move_lt [Finite τ] {w : (twoBipyramid.assemble C).EndPair}
    (hf : (twoBipyramid.assemble C).IsFullFace w (.inr 0, 3))
    (hp : (twoBipyramid.assemble C).cornerClass (.inr 0, 3) ≠ w) :
    (threeBipyramid.assemble C).fullCount (bipyramidReplacement.oldClass C w) <
      (twoBipyramid.assemble C).fullCount w := by
  classical
  have := Fintype.ofFinite τ
  have hinj := bipyramidReplacement.oldClass_injective C rfl
  have hiff : ∀ z : τ × Fin 4 ⊕ Fin 2 × Fin 3,
      (threeBipyramid.assemble C).IsFullFace (bipyramidReplacement.oldClass C w)
          (threeBipyramid.embed z).1 ↔
        (twoBipyramid.assemble C).IsFullFace w (twoBipyramid.embed z).1 := by
    intro z
    have hcl : ∀ i, portLabel z ≠ i →
        (threeBipyramid.assemble C).cornerClass ((threeBipyramid.embed z).1.1,
            (threeBipyramid.embed z).2 i) =
          bipyramidReplacement.oldClass C ((twoBipyramid.assemble C).cornerClass
            ((twoBipyramid.embed z).1.1, (twoBipyramid.embed z).2 i)) := fun i hi =>
      (bipyramidReplacement.fwdClass_embed C z hi hi).symm
    constructor
    · intro h j hj
      obtain ⟨i, rfl⟩ := (twoBipyramid.embed z).2.surjective j
      have hi : portLabel z ≠ i := fun e => hj (by rw [← e, embed_label])
      refine hinj ((hcl i hi).symm.trans (h _ ?_))
      rw [← threeBipyramid.embed_label z]
      exact (threeBipyramid.embed z).2.injective.ne hi.symm
    · intro h j hj
      obtain ⟨i, rfl⟩ := (threeBipyramid.embed z).2.surjective j
      have hi : portLabel z ≠ i := fun e => hj (by rw [← e, embed_label])
      rw [hcl i hi, h _ (by
        rw [← twoBipyramid.embed_label z]
        exact (twoBipyramid.embed z).2.injective.ne hi.symm)]
  have h3 : ∀ k : Fin 3, (threeBipyramid.assemble C).cornerClass (.inr k, 3) ≠
      bipyramidReplacement.oldClass C w := by
    intro k he
    have e1 : (threeBipyramid.assemble C).cornerClass (.inr k, 3) =
        (threeBipyramid.assemble C).cornerClass (.inr 0, 3) := by
      have hn : ∀ k : Fin 3,
          threeBipyramid.InnerNear 3 (k, (3 : Fin 4), (3 : Fin 4)) (0, 3, 3) := by decide +kernel
      exact (hn k).innerPair_eq C
    refine hp (hinj ?_)
    rw [← he, e1]
    exact (cornerClass_carry (Rep := bipyramidReplacement) C (.inr 0, 3, 3)).1.symm
  have hout : ∀ f, (threeBipyramid.assemble C).IsFullFace (bipyramidReplacement.oldClass C w) f →
      ∃ z, (threeBipyramid.embed z).1 = f := by
    rintro ⟨t | k, a⟩ hfull
    · exact ⟨.inl (t, a), rfl⟩
    · have ha : a = 3 ∨ a = k.castSucc := by
        by_contra h
        push Not at h
        exact h3 k (hfull 3 (Ne.symm h.1))
      have key : ∀ (k : Fin 3) (a : Fin 4), a = 3 ∨ a = k.castSucc →
          ∃ b, threeBipyramid.portFace b = (k, a) := by decide +kernel
      obtain ⟨b, hb⟩ := key k a ha
      exact ⟨.inr b, by simp [embed, hb]⟩
  choose z hz using hout
  let φ : {f // (threeBipyramid.assemble C).IsFullFace (bipyramidReplacement.oldClass C w) f} →
      {f // (twoBipyramid.assemble C).IsFullFace w f} := fun f =>
    ⟨(twoBipyramid.embed (z f.1 f.2)).1, (hiff _).1 (by rw [hz]; exact f.2)⟩
  have hφ : Function.Injective φ := by
    intro f g h
    have h' := congrArg (fun x => twoBipyramid.classify x.1) h
    simp only [φ, classify_embed, Sum.inl.injEq, Prod.mk.injEq] at h'
    ext1
    rw [← hz f.1 f.2, ← hz g.1 g.2, h'.1]
  simp only [fullCount, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem φ hφ (b := ⟨(.inr 0, 3), hf⟩) ?_
  rintro ⟨f, hf'⟩
  have h' := congrArg (fun x => twoBipyramid.classify x.1) hf'
  simp only [φ, classify_embed] at h'
  simp [classify, twoBipyramid] at h'

end Move

variable {R : ∀ ⦃σ : Type⦄, TetrahedralGluing σ → σ × Fin 4 × Fin 4 → σ × Fin 4 × Fin 4 → Prop}

/-- It is enough to relate the positions at material vertices without full faces. -/
theorem IsPositionRelation.of_noFullFace (hR : IsPositionRelation R)
    (base : ∀ ⦃σ : Type⦄ [Finite σ] [Nontrivial σ] (K : TetrahedralGluing σ) (w : K.EndPair),
      K.IsMaterial w → (∀ f, ¬K.IsFullFace w f) → AllPositionsRelated R K w)
    [Finite σ] [Nontrivial σ] (K : TetrahedralGluing σ) (w : K.EndPair) (hw : K.IsMaterial w) :
    AllPositionsRelated R K w := by
  induction hn : K.fullCount w using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    by_cases hf : ∀ f, ¬K.IsFullFace w f
    · exact base K w hw hf
    push Not at hf
    obtain ⟨f, hf⟩ := hf
    intro x y hx hy
    obtain ⟨⟨t, a⟩, hg, hga⟩ := exists_fullFace_not_full hx hf
    have only : ∀ b, K.IsFullFace w (t, b) → b = a := fun b hb => by
      by_contra h
      exact hga (hb a (Ne.symm h))
    have ht : (K.partner (t, a)).1 ≠ t := fun e => by
      have h2 := hg.partner
      rw [show K.partner (t, a) = (t, (K.partner (t, a)).2) from Prod.ext e rfl] at h2
      exact K.partner_ne (t, a) (Prod.ext e (only _ h2))
    obtain ⟨τ, e, π, C, hC, e0, p0, -, -⟩ :=
      K.exists_relabel_eq_twoBipyramid a ht (swap a 3) (swap_apply_left a 3)
    have hσ : Finite (τ ⊕ Fin 2) := Finite.of_equiv _ e
    have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
    refine hR.allPositionsRelated_relabel (e := e) (π := π) (w := w) ?_ x y hx hy
    have hm := hw.relabel e π
    have hcl : ∀ i, (K.relabel e π).cornerClass (.inr 0, swap a 3 i) =
        K.relabelEndPair e π (K.cornerClass (t, i)) := fun i => by
      rw [← cornerClass_relabel, e0, p0]
    have hfull : (K.relabel e π).IsFullFace (K.relabelEndPair e π w) (.inr 0, 3) := by
      intro i hi
      obtain ⟨j, rfl⟩ := (swap a 3).surjective i
      have hja : j ≠ a := fun h => hi (by simp [h])
      rw [hcl, hg j hja]
    have hp : (K.relabel e π).cornerClass (.inr 0, 3) ≠ K.relabelEndPair e π w := by
      rw [← swap_apply_left a 3, hcl]
      exact (K.relabelEndPair e π).injective.ne hga
    have hc : (K.relabel e π).fullCount (K.relabelEndPair e π w) = n := by
      rw [← hn]
      refine (Nat.card_congr (Equiv.subtypeEquiv
        ((e.prodCongr (Equiv.refl _)).symm.trans
          ⟨fun c => (c.1, (π c.1)⁻¹ c.2), fun c => (c.1, π c.1 c.2), fun c => by simp,
            fun c => by simp⟩) fun f => ?_))
      obtain ⟨f1, f2⟩ := f
      obtain ⟨s, rfl⟩ := e.surjective f1
      obtain ⟨b, rfl⟩ := (π s).surjective f2
      simp only [IsFullFace, Equiv.trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.coe_refl, id_eq,
        Equiv.coe_fn_mk, Perm.coe_inv]
      refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
      · have := h (π s i) ((π s).injective.ne hi)
        rw [cornerClass_relabel (c := (s, i))] at this
        exact (K.relabelEndPair e π).injective this
      · obtain ⟨j, rfl⟩ := (π s).surjective i
        rw [cornerClass_relabel (c := (s, j)), h j fun e => hi (congrArg _ e)]
    revert hm hfull hp hc
    generalize K.relabelEndPair e π w = w'
    revert w'
    rw [hC]
    intro w' hm hfull hp hc
    refine hR.allPositionsRelated_move C ?_
    have : Nontrivial (τ ⊕ Fin 3) := Sum.inr_injective.nontrivial
    exact ih _ (hc ▸ fullCount_move_lt C hfull hp) _ _
      (hm.replace C rfl Patch.bipyramidTally Patch.bipyramidTally_surplus) rfl

end TetrahedralGluing
