/-
The spine of two parts joined along an edge, read in common coordinates.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.MergedSpine

/-!
# Joined spines

A surface contains the two parts of a band and one edge between their marks, all read in one set
of points.  Its spine is made up of the spines of the parts off their two circles and this edge.
Such a spine is symmetric in the parts, and says which edges of a tube between the parts it holds.

## Main definitions

* `IsJoinedSpine`: the condition.

## Main results

* `IsJoinedSpine.isHangingCircle`: the other circles of a part.
* `IsJoinedSpine.tube_mem`: **the spine on a tube between the parts.**
* `TuraevViro.Excision.IsBandClosure.exists_joinedSpine`: **two parts joined by a band have one.**
-/

noncomputable section

open PreAbstractSimplicialComplex Function CombinatorialMapB Set
open ShortProofs.TuraevViro (IsDisjointUnion IsPart)
open TuraevViro TuraevViro.Excision StringNet

namespace ShortProofs.TuraevViroExtended

variable {n n₁ n₂ : ℕ} {ι ι₁ ι₂ X : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}

/-- The spine `Γ` of `T` is that of a sphere and is made up of the spines `Γ₁` and `Γ₂` of two
parts off the circles of `a₁` and `b₂` and the edge between the marks of these circles; the
vertices of all three surfaces are points of `X`. -/
structure IsJoinedSpine (T : DiscClosure K P v) (Γ : Set K.OrdEdge) (f : Fin n → X)
    (U₁ : DiscClosure K₁ P₁ v₁) (Γ₁ : Set K₁.OrdEdge) (a₁ : ι₁) (e₁ : Fin n₁ → X)
    (U₂ : DiscClosure K₂ P₂ v₂) (Γ₂ : Set K₂.OrdEdge) (b₂ : ι₂) (e₂ : Fin n₂ → X) : Prop where
  isFullSpine : IsFullSpine T.toMap (range Sum.inl) Γ
  isSphereSpine : IsSphereSpine T.toMap (range Sum.inl) Γ
  injective : Injective f
  injective_left : Injective e₁
  injective_right : Injective e₂
  disjoint : ∀ x y, e₁ x ≠ e₂ y
  exists_left : ∀ z : K₁.Dart, ∃ x : K.Dart, Prod.map f f x.1 = Prod.map e₁ e₁ z.1
  exists_right : ∀ z : K₂.Dart, ∃ x : K.Dart, Prod.map f f x.1 = Prod.map e₂ e₂ z.1
  exists_cut : ∃ x : K.Dart, Prod.map f f x.1 = (e₁ (v₁ a₁), e₂ (v₂ b₂))
  mem_iff : ∀ x : K.Dart, T.toMap.edge x ∈ Γ ↔
    (∃ z, U₁.toMap.edge z ∈ offCircle U₁.toMap Γ₁ (Sum.inr a₁) ∧
        Prod.map f f x.1 = Prod.map e₁ e₁ z.1) ∨
      (∃ z, U₂.toMap.edge z ∈ offCircle U₂.toMap Γ₂ (Sum.inr b₂) ∧
        Prod.map f f x.1 = Prod.map e₂ e₂ z.1) ∨
      Prod.map f f x.1 = (e₁ (v₁ a₁), e₂ (v₂ b₂)) ∨
      Prod.map f f x.1 = (e₂ (v₂ b₂), e₁ (v₁ a₁))

namespace IsJoinedSpine

variable {T : DiscClosure K P v} {Γ : Set K.OrdEdge} {f : Fin n → X}
  {U₁ : DiscClosure K₁ P₁ v₁} {Γ₁ : Set K₁.OrdEdge} {a₁ : ι₁} {e₁ : Fin n₁ → X}
  {U₂ : DiscClosure K₂ P₂ v₂} {Γ₂ : Set K₂.OrdEdge} {b₂ : ι₂} {e₂ : Fin n₂ → X}
  (h : IsJoinedSpine T Γ f U₁ Γ₁ a₁ e₁ U₂ Γ₂ b₂ e₂)

include h

/-- The parts change places. -/
theorem symm : IsJoinedSpine T Γ f U₂ Γ₂ b₂ e₂ U₁ Γ₁ a₁ e₁ where
  isFullSpine := h.isFullSpine
  isSphereSpine := h.isSphereSpine
  injective := h.injective
  injective_left := h.injective_right
  injective_right := h.injective_left
  disjoint x y := (h.disjoint y x).symm
  exists_left := h.exists_right
  exists_right := h.exists_left
  exists_cut := h.exists_cut.elim fun x hx => ⟨x.swap, congrArg Prod.swap hx⟩
  mem_iff x := (h.mem_iff x).trans ((or_congr_right' fun _ => or_congr_right' fun _ =>
    or_comm).trans or_left_comm)

/-- An edge of the first part is on the spine when it is off the circle. -/
theorem mem_left {z : K₁.Dart} {x : K.Dart} (hx : Prod.map f f x.1 = Prod.map e₁ e₁ z.1) :
    T.toMap.edge x ∈ Γ ↔ U₁.toMap.edge z ∈ offCircle U₁.toMap Γ₁ (Sum.inr a₁) := by
  rw [h.mem_iff]
  refine ⟨?_, fun hz => Or.inl ⟨z, hz, hx⟩⟩
  rintro (⟨z', hz', e⟩ | ⟨z', -, e⟩ | e | e)
  · rwa [show z = z' from Subtype.ext
      (h.injective_left.prodMap h.injective_left (hx.symm.trans e))]
  · exact absurd (congrArg Prod.fst (hx.symm.trans e)) (h.disjoint _ _)
  · exact absurd (congrArg Prod.snd (hx.symm.trans e)) (h.disjoint _ _)
  · exact absurd (congrArg Prod.fst (hx.symm.trans e)) (h.disjoint _ _)

/-- The edge between the marks is on the spine. -/
theorem mem_cut {x : K.Dart} (hx : Prod.map f f x.1 = (e₁ (v₁ a₁), e₂ (v₂ b₂)) ∨
    Prod.map f f x.1 = (e₂ (v₂ b₂), e₁ (v₁ a₁))) : T.toMap.edge x ∈ Γ :=
  (h.mem_iff x).2 (Or.inr (Or.inr hx))

/-- A spine edge is an edge of a part or the one between the marks. -/
theorem mem_cases {x : K.Dart} (hx : T.toMap.edge x ∈ Γ) :
    (∃ z : K₁.Dart, U₁.toMap.edge z ∈ Γ₁ ∧ Prod.map f f x.1 = Prod.map e₁ e₁ z.1) ∨
      (∃ z : K₂.Dart, U₂.toMap.edge z ∈ Γ₂ ∧ Prod.map f f x.1 = Prod.map e₂ e₂ z.1) ∨
      Prod.map f f x.1 = (e₁ (v₁ a₁), e₂ (v₂ b₂)) ∨
      Prod.map f f x.1 = (e₂ (v₂ b₂), e₁ (v₁ a₁)) := by
  rcases (h.mem_iff x).1 hx with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | e
  exacts [Or.inl ⟨z, hz.1, e⟩, Or.inr (Or.inl ⟨z, hz.1, e⟩), Or.inr (Or.inr e)]

/-- **The spine on a tube between the parts**: it has the edges of the two spines off the two
circles and the edge of the tube. -/
theorem tube_mem {q : X × X} (hq : q = (e₁ (v₁ a₁), e₂ (v₂ b₂)))
    {Γ' : Set ((K₁.OrdEdge ⊕ K₂.OrdEdge) ⊕ PUnit.{1})}
    (hΓ' : ∀ (z : (K₁.Dart ⊕ K₂.Dart) ⊕ Bool) (x : K.Dart),
      Prod.map f f x.1 = Sum.elim (Sum.elim (fun y => (e₁ y.1.1, e₁ y.1.2))
        fun y => (e₂ y.1.1, e₂ y.1.2)) (fun e => bif e then q.swap else q) z →
      (Sum.map (Sum.map U₁.toMap.edge U₂.toMap.edge) (fun _ => PUnit.unit) z ∈ Γ' ↔
        T.toMap.edge x ∈ Γ)) :
    (∀ z, Sum.inl (Sum.inl (U₁.toMap.edge z)) ∈ Γ' ↔ U₁.toMap.edge z ∈ Γ₁ ∧
        ¬(U₁.toMap.face z = Sum.inr a₁ ∨ U₁.toMap.face (U₁.toMap.flip z) = Sum.inr a₁)) ∧
      (∀ z, Sum.inl (Sum.inr (U₂.toMap.edge z)) ∈ Γ' ↔ U₂.toMap.edge z ∈ Γ₂ ∧
        ¬(U₂.toMap.face z = Sum.inr b₂ ∨ U₂.toMap.face (U₂.toMap.flip z) = Sum.inr b₂)) ∧
      Sum.inr PUnit.unit ∈ Γ' := by
  subst hq
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.exists_left z
    rw [not_or, ← edge_mem_offCircle, ← h.mem_left hx]
    exact hΓ' (Sum.inl (Sum.inl z)) x hx
  · obtain ⟨x, hx⟩ := h.exists_right z
    rw [not_or, ← edge_mem_offCircle, ← h.symm.mem_left hx]
    exact hΓ' (Sum.inl (Sum.inr z)) x hx
  · obtain ⟨x, hx⟩ := h.exists_cut
    exact (hΓ' (Sum.inr false) x hx).2 (h.mem_cut (Or.inl hx))

/-- **The other circles of a part are met as before.** -/
theorem isHangingCircle {e : ι₁} {e' : ι} (hne : e ≠ a₁)
    (H₁ : IsHangingCircle U₁.toMap Γ₁ (Sum.inr a₁) (v₁ a₁))
    (H : IsHangingCircle U₁.toMap Γ₁ (Sum.inr e) (v₁ e)) (hm : f (v e') = e₁ (v₁ e))
    (hside : ∀ x, T.toMap.face x = Sum.inr e' →
      ∃ z, U₁.toMap.face z = Sum.inr e ∧ Prod.map f f x.1 = Prod.map e₁ e₁ z.1)
    (hface : ∀ x z, U₁.toMap.face z = Sum.inr e → Prod.map f f x.1 = Prod.map e₁ e₁ z.1 →
      T.toMap.face x = Sum.inr e') :
    IsHangingCircle T.toMap Γ (Sum.inr e') (v e') := by
  have hapart : ∀ x y, U₁.toMap.face x = Sum.inr a₁ → U₁.toMap.face y = Sum.inr e →
      x.1.1 ≠ y.1.1 := fun x y hx hy hxy => hne (Sum.inr_injective
        (hy.symm.trans ((congrArg U₁.toMap.face (U₁.disc_vertex_inj x y _ _ hx hy hxy)).symm.trans
          hx)))
  have hinj := h.injective.prodMap h.injective
  refine ⟨fun x hx => ?_, fun x hx hx' => ?_, fun x y hx hy hxy => ?_,
    ⟨T.discBase e', T.face_discBase e', T.vert_discBase e'⟩, fun x y hx hne' hxy hy => ?_, ?_⟩
  · obtain ⟨z, hz, e⟩ := hside x hx
    refine (h.mem_left e).2 (edge_mem_offCircle.2 ⟨H.mem z hz, not_or.1 fun hc => ?_⟩)
    obtain ⟨w, hw, hwv⟩ := exists_vert_of_circle (M := U₁.toMap) hc
    exact hapart w z hw hz hwv
  · obtain ⟨t, ht⟩ := T.disc_opposite x e' hx
    exact Sum.inl_ne_inr (ht.symm.trans hx')
  · exact T.disc_vertex_inj x y _ _ hx hy hxy
  · obtain ⟨z, hz, ex⟩ := hside x hx
    have hmark : z.1.1 ≠ v₁ e := fun e₀ => hne' (h.injective
      ((congrArg Prod.fst ex).trans ((congrArg e₁ e₀).trans hm.symm)))
    rcases (h.mem_iff y).1 hy with ⟨z', hz', ey⟩ | ⟨z', -, ey⟩ | ey | ey
    · have hv : z'.1.1 = z.1.1 := h.injective_left
        ((congrArg Prod.fst ey).symm.trans ((congrArg f hxy).trans (congrArg Prod.fst ex)))
      rcases H.only z z' hz hmark hv hz'.1 with hf | hf
      · exact Or.inl (hface _ _ hf ey)
      · exact Or.inr (hface _ _ hf (congrArg Prod.swap ey))
    · exact absurd ((congrArg Prod.fst ex).symm.trans
        ((congrArg f hxy.symm).trans (congrArg Prod.fst ey))) (h.disjoint _ _)
    · obtain ⟨w, hw, hwv⟩ := H₁.exists_mark
      exact absurd (hwv.trans (h.injective_left
        ((congrArg Prod.fst ey).symm.trans ((congrArg f hxy).trans (congrArg Prod.fst ex)))))
        (hapart w z hw hz)
    · exact absurd ((congrArg Prod.fst ex).symm.trans
        ((congrArg f hxy.symm).trans (congrArg Prod.fst ey))) (h.disjoint _ _)
  · obtain ⟨z, hv, hz, hz₁, hz₂⟩ := H.exists_off
    obtain ⟨x, hx⟩ := h.exists_left z
    have hxv : x.1.1 = v e' := h.injective ((congrArg Prod.fst hx).trans
      ((congrArg e₁ hv).trans hm.symm))
    refine ⟨x, hxv, (h.mem_left hx).2 (edge_mem_offCircle.2 ⟨hz, not_or.1 fun hc => ?_⟩),
      fun hf => ?_, fun hf => ?_⟩
    · obtain ⟨w, hw, hwv⟩ := exists_vert_of_circle (M := U₁.toMap) hc
      exact hapart w _ hw (U₁.face_discBase e) (hwv.trans (hv.trans (U₁.vert_discBase e).symm))
    · obtain ⟨z', hz', e₀⟩ := hside _ hf
      refine hz₁ ?_
      rwa [show z = z' from Subtype.ext
        (h.injective_left.prodMap h.injective_left (hx.symm.trans e₀))]
    · obtain ⟨z', hz', e₀⟩ := hside _ hf
      refine hz₂ ?_
      rwa [show U₁.toMap.flip z = z' from Subtype.ext (h.injective_left.prodMap h.injective_left
        ((congrArg Prod.swap hx).symm.trans e₀))]

end IsJoinedSpine

end ShortProofs.TuraevViroExtended

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended

variable {n n₁ n₂ : ℕ} {ι₀ ι ι₁ ι₂ α J X : Type} {word : J → List α} {L : List α}
  {Pl : MergePlan word L} {K₀ K : PreAbstractSimplicialComplex (Fin n)}
  {P₀ P : Set (Fin 3 → Fin n)} {v₀ : ι₀ → Fin n} {v : ι → Fin n} {U : DiscClosure K₀ P₀ v₀}
  {T : DiscClosure K P v} {jD : ι → ι₀} {emb : α → K.Dart} {tri : J → K.OrdTriangle} {c : K.Dart}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {U₁ : DiscClosure K₁ P₁ v₁} {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι₀} {j₂ : ι₂ → ι₀} {a₁ : ι₁} {b₂ : ι₂}
  {Γ₁ : Set K₁.OrdEdge} {Γ₂ : Set K₂.OrdEdge} {f : Fin n → X} {e₁ : Fin n₁ → X}
  {e₂ : Fin n₂ → X}

/-- A marked vertex of a part is that of the union. -/
theorem marked_of_part (hU : IsPart U U₁ i₁ j₁) (e : ι₁) : v₀ (j₁ e) = i₁ (v₁ e) :=
  (U.vert_discBase _).symm.trans
    ((congrArg Prod.fst (hU.discBase e)).trans (congrArg i₁ (U₁.vert_discBase e)))

/-- The sides of a disc of a part are those of its disc in the union. -/
theorem face_part_disc_iff (hU : IsPart U U₁ i₁ j₁) {e : ι₁} (x : K₀.Dart) :
    U.toMap.face x = Sum.inr (j₁ e) ↔ ∃ z, U₁.toMap.face z = Sum.inr e ∧ hU.mapDart z = x := by
  rw [← mem_walk_base_iff U.toMap U.base.2,
    show (Sum.inr (j₁ e) : K₀.OrdTriangle ⊕ ι₀) = hU.embedding.face (Sum.inr e) from rfl,
    ← hU.embedding.walk_map, List.mem_map]
  exact exists_congr fun z => and_congr_left' (mem_walk_base_iff U₁.toMap U₁.base.2 _ _)

/-- The sides of another disc of a banded surface are old. -/
theorem IsBandClosure.face_disc_iff {a b : ι₀} {i : Fin n → Fin n}
    (h : IsBandClosure Pl U T a b i jD emb tri c) {e : ι} (x : K.Dart) :
    T.toMap.face x = Sum.inr e ↔
      ∃ y, U.toMap.face y = Sum.inr (jD e) ∧ h.oldDart y = x := by
  rw [← mem_walk_base_iff T.toMap T.base.2, ← h.walk_disc e, List.mem_map]
  exact exists_congr fun y => and_congr_left' (mem_walk_base_iff U.toMap U.base.2 _ _)

/-- **Two parts joined by a band have a joined spine**, when the band has its vertices on the two
circles and its cut runs between the marks. -/
theorem IsBandClosure.exists_joinedSpine [Finite ι₁] [Finite ι₂] [Finite ι]
    (h : IsBandClosure Pl U T (j₁ a₁) (j₂ b₂) id jD emb tri c)
    (hU : IsDisjointUnion U U₁ U₂ i₁ i₂ j₁ j₂) (hc : c.1 = (i₁ (v₁ a₁), i₂ (v₂ b₂)))
    (hv : ∀ x, ∃ y ∈ L, (emb y).1.1 = (emb x).1.1) (hf : Injective f)
    (he₁ : ∀ y, f (i₁ y) = e₁ y) (he₂ : ∀ y, f (i₂ y) = e₂ y)
    (H₁ : IsHangingCircle U₁.toMap Γ₁ (Sum.inr a₁) (v₁ a₁))
    (H₂ : IsHangingCircle U₂.toMap Γ₂ (Sum.inr b₂) (v₂ b₂))
    (hf₁ : IsFullSpine U₁.toMap (range Sum.inl) Γ₁)
    (hf₂ : IsFullSpine U₂.toMap (range Sum.inl) Γ₂)
    (hs₁ : IsSphereSpine U₁.toMap (range Sum.inl) Γ₁)
    (hs₂ : IsSphereSpine U₂.toMap (range Sum.inl) Γ₂) :
    ∃ Γ, IsJoinedSpine T Γ f U₁ Γ₁ a₁ e₁ U₂ Γ₂ b₂ e₂ := by
  obtain ⟨Γ, hΓ⟩ := IsBandClosure.exists_union_spine (U₁ := U₁) (U₂ := U₂) (i₁ := i₁) (i₂ := i₂)
    (a₁ := a₁) (b₂ := b₂) Γ₁ Γ₂ T c
  obtain rfl : e₁ = f ∘ i₁ := funext fun y => (he₁ y).symm
  obtain rfl : e₂ = f ∘ i₂ := funext fun y => (he₂ y).symm
  have hband : ∀ x, (∃ z, U₁.toMap.face z = Sum.inr a₁ ∧ i₁ z.1.1 = (emb x).1.1) ∨
      ∃ z, U₂.toMap.face z = Sum.inr b₂ ∧ i₂ z.1.1 = (emb x).1.1 := by
    intro x
    obtain ⟨y, hy, hyx⟩ := hv x
    rw [← hyx]
    have hm : (emb y).1 ∈ (L.map emb).map (·.1) :=
      List.mem_map_of_mem (List.mem_map_of_mem hy)
    rw [h.merged_sides] at hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨w, hw, e⟩ | e | ⟨w, hw, e⟩ | e
    · obtain ⟨z, hz, rfl⟩ := (face_part_disc_iff hU.left w).1
        ((mem_walk_base_iff U.toMap U.base.2 _ _).1 hw)
      exact Or.inl ⟨z, hz, congrArg Prod.fst e⟩
    · exact Or.inl ⟨U₁.discBase a₁, U₁.face_discBase a₁, by rw [U₁.vert_discBase, e, hc]⟩
    · obtain ⟨z, hz, rfl⟩ := (face_part_disc_iff hU.right w).1
        ((mem_walk_base_iff U.toMap U.base.2 _ _).1 hw)
      exact Or.inr ⟨z, hz, congrArg Prod.fst e⟩
    · exact Or.inr ⟨U₂.discBase b₂, U₂.face_discBase b₂, by
        rw [U₂.vert_discBase, e]
        exact (congrArg Prod.snd hc).symm⟩
  have hd := hc
  refine ⟨Γ, h.isFullSpine_union hU hd hΓ H₁ H₂ hband hf₁ hf₂,
    h.isSphereSpine_union hU hd hΓ H₁ H₂ hs₁ hs₂, hf, hf.comp hU.left.strictMono.injective,
    hf.comp hU.right.strictMono.injective, fun x y e => hU.disjoint x y (hf e),
    fun z => ⟨h.oldDart (hU.left.mapDart z), rfl⟩,
    fun z => ⟨h.oldDart (hU.right.mapDart z), rfl⟩, ⟨c, congrArg (Prod.map f f) hc⟩,
    fun x => (hΓ x).trans ?_⟩
  have hff := hf.prodMap hf
  refine or_congr (exists_congr fun z => and_congr_right' ⟨fun e => congrArg (Prod.map f f) e,
      fun e => hff e⟩) (or_congr (exists_congr fun z => and_congr_right'
      ⟨fun e => congrArg (Prod.map f f) e, fun e => hff e⟩) (or_congr
      ⟨fun e => congrArg (Prod.map f f) (e.trans hc), fun e => (hff e).trans hc.symm⟩
      ⟨fun e => congrArg (Prod.map f f) (e.trans (congrArg Prod.swap hc)),
        fun e => (hff e).trans (congrArg Prod.swap hc).symm⟩))

end TuraevViro.Excision

end
