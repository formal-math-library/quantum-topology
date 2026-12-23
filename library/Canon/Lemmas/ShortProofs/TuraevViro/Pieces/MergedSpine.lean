/-
The spine of two surfaces joined by a band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutClosure
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.HangingCircle
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandSphere

/-!
# Spines joined by a band

Two spheres with spines that meet one circle each at its mark are joined by a band between these
circles.  The two spines off the circles, with the edge between the two marks, are then a full
spine and the spine of a sphere.

## Main results

* `TuraevViro.Excision.IsBandClosure.exists_union_spine`: the edges of the new spine.
* `TuraevViro.Excision.IsBandClosure.isFullSpine_union`: **the new spine is full.**
* `TuraevViro.Excision.IsBandClosure.isSphereSpine_union`: **it is the spine of a sphere.**
-/

noncomputable section

open PreAbstractSimplicialComplex Function CombinatorialMapB Set

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended StringNet
open ShortProofs.TuraevViro (IsDisjointUnion IsPart isTriangleSide_of_face)

variable {n n₁ n₂ : ℕ} {ι₀ ι ι₁ ι₂ α J : Type} {word : J → List α} {L : List α}
  {Pl : MergePlan word L} {K₀ K : PreAbstractSimplicialComplex (Fin n)}
  {P₀ P : Set (Fin 3 → Fin n)} {v₀ : ι₀ → Fin n} {v : ι → Fin n} {U : DiscClosure K₀ P₀ v₀}
  {T : DiscClosure K P v} {jD : ι → ι₀} {emb : α → K.Dart} {tri : J → K.OrdTriangle} {c : K.Dart}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {U₁ : DiscClosure K₁ P₁ v₁} {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι₀} {j₂ : ι₂ → ι₀} {a₁ : ι₁} {b₂ : ι₂}
  {Γ₁ : Set K₁.OrdEdge} {Γ₂ : Set K₂.OrdEdge} {Γ : Set K.OrdEdge} {d : K.Dart}

/-- A dart of a closure with the vertices of a triangle on one of its two sides. -/
private theorem exists_triangle_of_dart {m : ℕ} {κ : Type} {L : PreAbstractSimplicialComplex (Fin m)}
    {Q : Set (Fin 3 → Fin m)} {w : κ → Fin m} (S : DiscClosure L Q w) (x : L.Dart) :
    ∃ t : L.OrdTriangle, x.1.1 ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin m)) ∧
      x.1.2 ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin m)) := by
  have hmem : ∀ y : L.Dart, S.toMap.vert y ∈ corners S.toMap y ∧
      S.toMap.vert (S.toMap.flip y) ∈ corners S.toMap y := fun y => by
    constructor <;> simp [corners]
  rcases hf : S.toMap.face x with t | j
  · obtain ⟨hc, -⟩ := corners_eq_of_face S hf
    exact ⟨t, hc ▸ (hmem x).1, hc ▸ (hmem x).2⟩
  · obtain ⟨t, ht⟩ := S.disc_opposite x j hf
    obtain ⟨hc, -⟩ := corners_eq_of_face S (d := S.toMap.flip x) ht
    have h := hmem (S.toMap.flip x)
    rw [S.toMap.flip_flip, hc] at h
    exact ⟨t, h.2, h.1⟩

section

variable (h : IsBandClosure Pl U T (j₁ a₁) (j₂ b₂) id jD emb tri c)
  (hU : IsDisjointUnion U U₁ U₂ i₁ i₂ j₁ j₂)
  (hd : d.1 = (i₁ (v₁ a₁), i₂ (v₂ b₂)))
  (hΓ : ∀ x : K.Dart, T.toMap.edge x ∈ Γ ↔
    (∃ z, U₁.toMap.edge z ∈ offCircle U₁.toMap Γ₁ (Sum.inr a₁) ∧
        x.1 = (i₁ z.1.1, i₁ z.1.2)) ∨
      (∃ z, U₂.toMap.edge z ∈ offCircle U₂.toMap Γ₂ (Sum.inr b₂) ∧
        x.1 = (i₂ z.1.1, i₂ z.1.2)) ∨
      x.1 = d.1 ∨ x.1 = d.1.swap)
  (H₁ : IsHangingCircle U₁.toMap Γ₁ (Sum.inr a₁) (v₁ a₁))
  (H₂ : IsHangingCircle U₂.toMap Γ₂ (Sum.inr b₂) (v₂ b₂))

variable (Γ₁ Γ₂) in
/-- There is a set of edges made up of the two spines off the circles and one edge more. -/
theorem IsBandClosure.exists_union_spine (T : DiscClosure K P v) (d : K.Dart) :
    ∃ Γ : Set K.OrdEdge, ∀ x : K.Dart, T.toMap.edge x ∈ Γ ↔
      (∃ z, U₁.toMap.edge z ∈ offCircle U₁.toMap Γ₁ (Sum.inr a₁) ∧
          x.1 = (i₁ z.1.1, i₁ z.1.2)) ∨
        (∃ z, U₂.toMap.edge z ∈ offCircle U₂.toMap Γ₂ (Sum.inr b₂) ∧
          x.1 = (i₂ z.1.1, i₂ z.1.2)) ∨
        x.1 = d.1 ∨ x.1 = d.1.swap := by
  let Q : K.Dart → Prop := fun x =>
    (∃ z, U₁.toMap.edge z ∈ offCircle U₁.toMap Γ₁ (Sum.inr a₁) ∧ x.1 = (i₁ z.1.1, i₁ z.1.2)) ∨
      (∃ z, U₂.toMap.edge z ∈ offCircle U₂.toMap Γ₂ (Sum.inr b₂) ∧
        x.1 = (i₂ z.1.1, i₂ z.1.2)) ∨ x.1 = d.1 ∨ x.1 = d.1.swap
  have hQ : ∀ x, Q x → Q (T.toMap.flip x) := by
    intro x hx
    have hswap : (T.toMap.flip x).1 = x.1.swap := rfl
    rcases hx with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | e | e
    · exact Or.inl ⟨U₁.toMap.flip z, by rwa [U₁.toMap.edge_flip_eq], by rw [hswap, e]; rfl⟩
    · exact Or.inr (Or.inl ⟨U₂.toMap.flip z, by rwa [U₂.toMap.edge_flip_eq],
        by rw [hswap, e]; rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (by rw [hswap, e])))
    · exact Or.inr (Or.inr (Or.inl (by rw [hswap, e, Prod.swap_swap])))
  refine ⟨T.toMap.edge '' {x | Q x}, fun x => ⟨fun ⟨y, hy, e⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩⟩
  rcases (T.toMap.edge_eq_iff _ _).1 e.symm with e | e
  · subst e
    exact hy
  · rw [e] at hy
    have := hQ _ hy
    rwa [T.toMap.flip_flip] at this

include h hU hd hΓ H₁ H₂

/-- The vertices of the new spine are those of the two spines off the circles. -/
theorem IsBandClosure.onSpine_union_iff (w : Fin n) : OnSpine T.toMap Γ w ↔
    (∃ y, i₁ y = w ∧ OnSpine U₁.toMap (offCircle U₁.toMap Γ₁ (Sum.inr a₁)) y) ∨
      ∃ y, i₂ y = w ∧ OnSpine U₂.toMap (offCircle U₂.toMap Γ₂ (Sum.inr b₂)) y := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    rcases (hΓ x).1 hx with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | e | e
    · exact Or.inl ⟨_, (congrArg Prod.fst e).symm, z, rfl, hz⟩
    · exact Or.inr ⟨_, (congrArg Prod.fst e).symm, z, rfl, hz⟩
    · exact Or.inl ⟨_, (congrArg Prod.fst (e.trans hd)).symm, H₁.onSpine_mark⟩
    · exact Or.inr ⟨_, (congrArg Prod.fst (e.trans (congrArg Prod.swap hd))).symm,
        H₂.onSpine_mark⟩
  · rintro (⟨_, rfl, z, rfl, hz⟩ | ⟨_, rfl, z, rfl, hz⟩)
    · exact ⟨h.oldDart (hU.left.mapDart z), rfl, (hΓ _).2 (Or.inl ⟨z, hz, rfl⟩)⟩
    · exact ⟨h.oldDart (hU.right.mapDart z), rfl, (hΓ _).2 (Or.inr (Or.inl ⟨z, hz, rfl⟩))⟩

/-- A vertex of the first part on the new spine. -/
theorem IsBandClosure.onSpine_left {y : Fin n₁} (hy : OnSpine T.toMap Γ (i₁ y)) :
    OnSpine U₁.toMap (offCircle U₁.toMap Γ₁ (Sum.inr a₁)) y := by
  rcases (h.onSpine_union_iff hU hd hΓ H₁ H₂ _).1 hy with ⟨y', e, hy'⟩ | ⟨y', e, -⟩
  · rwa [← hU.left.strictMono.injective e]
  · exact absurd e.symm (hU.disjoint y y')

/-- A vertex of the second part on the new spine. -/
theorem IsBandClosure.onSpine_right {y : Fin n₂} (hy : OnSpine T.toMap Γ (i₂ y)) :
    OnSpine U₂.toMap (offCircle U₂.toMap Γ₂ (Sum.inr b₂)) y := by
  rcases (h.onSpine_union_iff hU hd hΓ H₁ H₂ _).1 hy with ⟨y', e, -⟩ | ⟨y', e, hy'⟩
  · exact absurd e (hU.disjoint y' y)
  · rwa [← hU.right.strictMono.injective e]

variable (hband : ∀ x, (∃ z, U₁.toMap.face z = Sum.inr a₁ ∧ i₁ z.1.1 = (emb x).1.1) ∨
  ∃ z, U₂.toMap.face z = Sum.inr b₂ ∧ i₂ z.1.1 = (emb x).1.1)

include hband

/-- On the new spine a corner of the band is a mark. -/
theorem IsBandClosure.eq_mark_of_band {i : J} {w : Fin n}
    (hw : w ∈ ({(tri i).1.1, (tri i).1.2.1, (tri i).1.2.2} : Finset (Fin n)))
    (hs : OnSpine T.toMap Γ w) : w = i₁ (v₁ a₁) ∨ w = i₂ (v₂ b₂) := by
  classical
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ word i, (emb x).1.1 = w := by
    have hwalk : (word i).map emb = walk T.toMap (T.base.1 (Sum.inl (tri i))) := h.band.walk_eq i
    suffices ∃ y ∈ walk T.toMap (T.base.1 (Sum.inl (tri i))), y.1.1 = w by
      obtain ⟨y, hy, e⟩ := this
      rw [← hwalk] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨x, hx, e⟩
    rw [T.walk_triangle]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    cases decide (![(tri i).1.1, (tri i).1.2.1, (tri i).1.2.2] ∈ P) <;>
      rcases hw with rfl | rfl | rfl <;> simp [OrdTriangle.side, Dart.swap]
  rcases hband x with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ <;> rw [← e] at hs ⊢
  · exact Or.inl (congrArg i₁ ((((H₁.onSpine_iff _).1 (h.onSpine_left hU hd hΓ H₁ H₂ hs)).2
      z hz rfl)))
  · exact Or.inr (congrArg i₂ ((((H₂.onSpine_iff _).1 (h.onSpine_right hU hd hΓ H₁ H₂ hs)).2
      z hz rfl)))

/-- **The new spine is full.** -/
theorem IsBandClosure.isFullSpine_union
    (hf₁ : IsFullSpine U₁.toMap (range Sum.inl) Γ₁)
    (hf₂ : IsFullSpine U₂.toMap (range Sum.inl) Γ₂) :
    IsFullSpine T.toMap (range Sum.inl) Γ := by
  classical
  refine isFullSpine_discClosure T (fun x hx hx' => ?_) (fun t ht => ?_) fun x hx => ?_
  · -- an edge between two of its vertices
    obtain ⟨t, hx₁, hx₂⟩ := exists_triangle_of_dart T x
    rcases h.triangle_cases t with ⟨t₀, rfl⟩ | ⟨i, -, rfl⟩
    · obtain ⟨t₁ | t₁, rfl⟩ := hU.bijective_triangle.2 t₀
      · obtain ⟨y, hy, hym⟩ :
            ∃ y, i₁ y = x.1.1 ∧ y ∈ ({t₁.1.1, t₁.1.2.1, t₁.1.2.2} : Finset _) := by
          simp only [RelativeComplex.mapTriangle, id, Sum.elim_inl] at hx₁
          rcases (by simpa using hx₁) with e | e | e
          exacts [⟨_, e.symm, by simp⟩, ⟨_, e.symm, by simp⟩, ⟨_, e.symm, by simp⟩]
        obtain ⟨y', hy', hym'⟩ :
            ∃ y, i₁ y = x.1.2 ∧ y ∈ ({t₁.1.1, t₁.1.2.1, t₁.1.2.2} : Finset _) := by
          simp only [RelativeComplex.mapTriangle, id, Sum.elim_inl] at hx₂
          rcases (by simpa using hx₂) with e | e | e
          exacts [⟨_, e.symm, by simp⟩, ⟨_, e.symm, by simp⟩, ⟨_, e.symm, by simp⟩]
        have hne : y ≠ y' := fun e => x.2.1 (hy.symm.trans ((congrArg i₁ e).trans hy'))
        let z : K₁.Dart := ⟨(y, y'), hne, mem_faces_of_subset t₁.2.2.2 (Finset.insert_subset hym
          (Finset.singleton_subset_iff.2 hym')) (Finset.insert_nonempty _ _)⟩
        have h₁ := h.onSpine_left hU hd hΓ H₁ H₂ (y := y) (hy.symm ▸ hx)
        have h₂ := h.onSpine_left hU hd hΓ H₁ H₂ (y := y') (hy'.symm ▸ hx')
        refine (hΓ x).2 (Or.inl ⟨z, edge_mem_offCircle.2 ⟨hf₁.mem_of_onSpine z
          ((H₁.onSpine_iff _).1 h₁).1 ((H₁.onSpine_iff _).1 h₂).1, not_or.1 fun hc => ?_⟩,
          Prod.ext hy.symm hy'.symm⟩)
        obtain ⟨w, hw, e⟩ := exists_vert_of_circle (M := U₁.toMap) hc
        obtain ⟨w', hw', e'⟩ := exists_vert_of_circle (M := U₁.toMap) (d := U₁.toMap.flip z)
          (f := Sum.inr a₁) (by rw [U₁.toMap.flip_flip]; exact hc.symm)
        exact hne ((((H₁.onSpine_iff _).1 h₁).2 w hw e).trans
          (((H₁.onSpine_iff _).1 h₂).2 w' hw' e').symm)
      · obtain ⟨y, hy, hym⟩ :
            ∃ y, i₂ y = x.1.1 ∧ y ∈ ({t₁.1.1, t₁.1.2.1, t₁.1.2.2} : Finset _) := by
          simp only [RelativeComplex.mapTriangle, id, Sum.elim_inr] at hx₁
          rcases (by simpa using hx₁) with e | e | e
          exacts [⟨_, e.symm, by simp⟩, ⟨_, e.symm, by simp⟩, ⟨_, e.symm, by simp⟩]
        obtain ⟨y', hy', hym'⟩ :
            ∃ y, i₂ y = x.1.2 ∧ y ∈ ({t₁.1.1, t₁.1.2.1, t₁.1.2.2} : Finset _) := by
          simp only [RelativeComplex.mapTriangle, id, Sum.elim_inr] at hx₂
          rcases (by simpa using hx₂) with e | e | e
          exacts [⟨_, e.symm, by simp⟩, ⟨_, e.symm, by simp⟩, ⟨_, e.symm, by simp⟩]
        have hne : y ≠ y' := fun e => x.2.1 (hy.symm.trans ((congrArg i₂ e).trans hy'))
        let z : K₂.Dart := ⟨(y, y'), hne, mem_faces_of_subset t₁.2.2.2 (Finset.insert_subset hym
          (Finset.singleton_subset_iff.2 hym')) (Finset.insert_nonempty _ _)⟩
        have h₁ := h.onSpine_right hU hd hΓ H₁ H₂ (y := y) (hy.symm ▸ hx)
        have h₂ := h.onSpine_right hU hd hΓ H₁ H₂ (y := y') (hy'.symm ▸ hx')
        refine (hΓ x).2 (Or.inr (Or.inl ⟨z, edge_mem_offCircle.2 ⟨hf₂.mem_of_onSpine z
          ((H₂.onSpine_iff _).1 h₁).1 ((H₂.onSpine_iff _).1 h₂).1, not_or.1 fun hc => ?_⟩,
          Prod.ext hy.symm hy'.symm⟩))
        obtain ⟨w, hw, e⟩ := exists_vert_of_circle (M := U₂.toMap) hc
        obtain ⟨w', hw', e'⟩ := exists_vert_of_circle (M := U₂.toMap) (d := U₂.toMap.flip z)
          (f := Sum.inr b₂) (by rw [U₂.toMap.flip_flip]; exact hc.symm)
        exact hne ((((H₂.onSpine_iff _).1 h₁).2 w hw e).trans
          (((H₂.onSpine_iff _).1 h₂).2 w' hw' e').symm)
    · have e₁ := h.eq_mark_of_band hU hd hΓ H₁ H₂ hband hx₁ hx
      have e₂ := h.eq_mark_of_band hU hd hΓ H₁ H₂ hband hx₂ hx'
      refine (hΓ x).2 (Or.inr (Or.inr ?_))
      rw [hd]
      rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
      · exact absurd (e₁.trans e₂.symm) x.2.1
      · exact Or.inl (Prod.ext e₁ e₂)
      · exact Or.inr (Prod.ext e₁ e₂)
      · exact absurd (e₁.trans e₂.symm) x.2.1
  · -- no triangle has all corners on it
    rcases h.triangle_cases t with ⟨t₀, rfl⟩ | ⟨i, -, rfl⟩
    · obtain ⟨t₁ | t₁, rfl⟩ := hU.bijective_triangle.2 t₀
      · simp only [RelativeComplex.mapTriangle, id, Sum.elim_inl] at ht
        obtain ⟨w, hw, hoff⟩ := hf₁.exists_off (U₁.base.1 (Sum.inl t₁))
          ⟨t₁, (U₁.base.2 _).symm⟩
        rw [(corners_eq_of_face U₁ (U₁.base.2 _)).1] at hw
        refine hoff ((H₁.onSpine_iff w).1 ?_).1
        rcases (by simpa using hw) with rfl | rfl | rfl
        exacts [h.onSpine_left hU hd hΓ H₁ H₂ ht.1, h.onSpine_left hU hd hΓ H₁ H₂ ht.2.1,
          h.onSpine_left hU hd hΓ H₁ H₂ ht.2.2]
      · simp only [RelativeComplex.mapTriangle, id, Sum.elim_inr] at ht
        obtain ⟨w, hw, hoff⟩ := hf₂.exists_off (U₂.base.1 (Sum.inl t₁))
          ⟨t₁, (U₂.base.2 _).symm⟩
        rw [(corners_eq_of_face U₂ (U₂.base.2 _)).1] at hw
        refine hoff ((H₂.onSpine_iff w).1 ?_).1
        rcases (by simpa using hw) with rfl | rfl | rfl
        exacts [h.onSpine_right hU hd hΓ H₁ H₂ ht.1, h.onSpine_right hU hd hΓ H₁ H₂ ht.2.1,
          h.onSpine_right hU hd hΓ H₁ H₂ ht.2.2]
    · have e₁ := h.eq_mark_of_band hU hd hΓ H₁ H₂ hband (i := i) (by simp) ht.1
      have e₂ := h.eq_mark_of_band hU hd hΓ H₁ H₂ hband (i := i) (by simp) ht.2.1
      have e₃ := h.eq_mark_of_band hU hd hΓ H₁ H₂ hband (i := i) (by simp) ht.2.2
      have := (tri i).2.1
      have := (tri i).2.2.1
      omega
  · -- no free end
    rcases (hΓ x).1 hx with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | e | e
    · by_cases hm : z.1.1 = v₁ a₁
      · refine ⟨d, fun he => ?_, ?_, (hΓ d).2 (Or.inr (Or.inr (Or.inl rfl)))⟩
        · exact hU.disjoint z.1.2 (v₂ b₂) ((congrArg Prod.snd e).symm.trans
            ((congrArg (fun y : K.Dart => y.1.2) he).symm.trans (congrArg Prod.snd hd)))
        · rw [e, hd, hm]
      · obtain ⟨z', hne, hv, hz'⟩ := H₁.exists_ne (d := z) hz hm hf₁.exists_ne
        refine ⟨h.oldDart (hU.left.mapDart z'), fun he => hne ?_, ?_,
          (hΓ _).2 (Or.inl ⟨z', hz', rfl⟩)⟩
        · exact Subtype.ext (hU.left.strictMono.injective.prodMap hU.left.strictMono.injective
            ((congrArg Subtype.val he).trans e))
        · exact (congrArg i₁ hv).trans (congrArg Prod.fst e).symm
    · by_cases hm : z.1.1 = v₂ b₂
      · refine ⟨T.toMap.flip d, fun he => ?_, ?_,
          (hΓ _).2 (Or.inr (Or.inr (Or.inr rfl)))⟩
        · exact hU.disjoint (v₁ a₁) z.1.2 ((congrArg Prod.fst hd).symm.trans
            ((congrArg (fun y : K.Dart => y.1.2) he).trans (congrArg Prod.snd e)))
        · rw [e, hm]
          exact congrArg Prod.snd hd
      · obtain ⟨z', hne, hv, hz'⟩ := H₂.exists_ne (d := z) hz hm hf₂.exists_ne
        refine ⟨h.oldDart (hU.right.mapDart z'), fun he => hne ?_, ?_,
          (hΓ _).2 (Or.inr (Or.inl ⟨z', hz', rfl⟩))⟩
        · exact Subtype.ext (hU.right.strictMono.injective.prodMap hU.right.strictMono.injective
            ((congrArg Subtype.val he).trans e))
        · exact (congrArg i₂ hv).trans (congrArg Prod.fst e).symm
    · obtain ⟨z, hv, hz⟩ := H₁.onSpine_mark
      refine ⟨h.oldDart (hU.left.mapDart z), fun he => ?_, ?_, (hΓ _).2 (Or.inl ⟨z, hz, rfl⟩)⟩
      · exact hU.disjoint z.1.2 (v₂ b₂) ((congrArg (fun y : K.Dart => y.1.2) he).trans
          (congrArg Prod.snd (e.trans hd)))
      · exact (congrArg i₁ hv).trans (congrArg Prod.fst (e.trans hd)).symm
    · obtain ⟨z, hv, hz⟩ := H₂.onSpine_mark
      refine ⟨h.oldDart (hU.right.mapDart z), fun he => ?_, ?_,
        (hΓ _).2 (Or.inr (Or.inl ⟨z, hz, rfl⟩))⟩
      · exact hU.disjoint (v₁ a₁) z.1.2 ((congrArg Prod.snd
          (e.trans (congrArg Prod.swap hd))).symm.trans
          (congrArg (fun y : K.Dart => y.1.2) he).symm)
      · exact (congrArg i₂ hv).trans (congrArg Prod.fst (e.trans (congrArg Prod.swap hd))).symm

omit hband in
/-- **The new spine is the spine of a sphere.** -/
theorem IsBandClosure.isSphereSpine_union [Finite ι₁] [Finite ι₂] [Finite ι]
    (hs₁ : IsSphereSpine U₁.toMap (range Sum.inl) Γ₁)
    (hs₂ : IsSphereSpine U₂.toMap (range Sum.inl) Γ₂) :
    IsSphereSpine T.toMap (range Sum.inl) Γ := by
  classical
  obtain ⟨hconn, hχ⟩ := h.isSphere_of_union hU hs₁.component_eq hs₁.eulerChar hs₂.component_eq
    hs₂.eulerChar d ⟨_, (congrArg Prod.fst hd).symm⟩ ⟨_, (congrArg Prod.snd hd).symm⟩
  have hmark₁ := H₁.onSpine_mark
  have hmark₂ := H₂.onSpine_mark
  refine ⟨hconn, hχ, fun x hx => ?_, ⟨_, (hΓ d).2 (Or.inr (Or.inr (Or.inl rfl)))⟩, ?_, ?_⟩
  · -- sides of the discs are on it
    rcases hf : T.toMap.face x with t | e
    · exact mem_range_self t
    refine absurd ?_ hx
    have hm : x ∈ walk T.toMap (T.base.1 (Sum.inr e)) :=
      (mem_walk_base_iff T.toMap T.base.2 _ _).2 hf
    rw [← h.walk_disc e] at hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    have hfy : U.toMap.face y = Sum.inr (jD e) := (mem_walk_base_iff U.toMap U.base.2 _ _).1 hy
    obtain ⟨e₁ | e₂, hje⟩ := hU.discs.2 (jD e) <;> simp only [Sum.elim_inl, Sum.elim_inr] at hje
    · rw [← hje, show (Sum.inr (j₁ e₁) : K₀.OrdTriangle ⊕ ι₀) =
        hU.left.embedding.face (Sum.inr e₁) from rfl, ← hU.left.embedding.walk_map] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have hzf : U₁.toMap.face z = Sum.inr e₁ :=
        (mem_walk_base_iff U₁.toMap U₁.base.2 _ _).1 hz
      refine (hΓ _).2 (Or.inl ⟨z, edge_mem_offCircle.2 ⟨?_, ?_, ?_⟩, rfl⟩)
      · by_contra hn
        obtain ⟨t, ht⟩ := hs₁.face_mem z hn
        exact Sum.inl_ne_inr (ht.trans hzf)
      · rw [hzf]
        exact fun he => (h.disc_ne e).1 (hje.symm.trans (congrArg j₁ (Sum.inr_injective he)))
      · obtain ⟨t, ht⟩ := U₁.disc_opposite z e₁ hzf
        exact fun he => Sum.inl_ne_inr (ht.symm.trans he)
    · rw [← hje, show (Sum.inr (j₂ e₂) : K₀.OrdTriangle ⊕ ι₀) =
        hU.right.embedding.face (Sum.inr e₂) from rfl, ← hU.right.embedding.walk_map] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have hzf : U₂.toMap.face z = Sum.inr e₂ :=
        (mem_walk_base_iff U₂.toMap U₂.base.2 _ _).1 hz
      refine (hΓ _).2 (Or.inr (Or.inl ⟨z, edge_mem_offCircle.2 ⟨?_, ?_, ?_⟩, rfl⟩))
      · by_contra hn
        obtain ⟨t, ht⟩ := hs₂.face_mem z hn
        exact Sum.inl_ne_inr (ht.trans hzf)
      · rw [hzf]
        exact fun he => (h.disc_ne e).2 (hje.symm.trans (congrArg j₂ (Sum.inr_injective he)))
      · obtain ⟨t, ht⟩ := U₂.disc_opposite z e₂ hzf
        exact fun he => Sum.inl_ne_inr (ht.symm.trans he)
  · -- joined through the edge between the marks
    set R := fun a b => ∃ x, T.toMap.edge x ∈ Γ ∧ T.toMap.vert x = a ∧
      T.toMap.vert (T.toMap.flip x) = b
    have hl : ∀ {y y'}, OnSpine U₁.toMap (offCircle U₁.toMap Γ₁ (Sum.inr a₁)) y →
        OnSpine U₁.toMap (offCircle U₁.toMap Γ₁ (Sum.inr a₁)) y' →
          Relation.ReflTransGen R (i₁ y) (i₁ y') := fun hy hy' =>
      (H₁.reflTransGen hs₁.joined hy hy').lift i₁ fun _ _ ⟨z, hz, e, e'⟩ =>
        ⟨h.oldDart (hU.left.mapDart z), (hΓ _).2 (Or.inl ⟨z, hz, rfl⟩), congrArg i₁ e,
          congrArg i₁ e'⟩
    have hr : ∀ {y y'}, OnSpine U₂.toMap (offCircle U₂.toMap Γ₂ (Sum.inr b₂)) y →
        OnSpine U₂.toMap (offCircle U₂.toMap Γ₂ (Sum.inr b₂)) y' →
          Relation.ReflTransGen R (i₂ y) (i₂ y') := fun hy hy' =>
      (H₂.reflTransGen hs₂.joined hy hy').lift i₂ fun _ _ ⟨z, hz, e, e'⟩ =>
        ⟨h.oldDart (hU.right.mapDart z), (hΓ _).2 (Or.inr (Or.inl ⟨z, hz, rfl⟩)), congrArg i₂ e,
          congrArg i₂ e'⟩
    have hto : R (i₁ (v₁ a₁)) (i₂ (v₂ b₂)) :=
      ⟨d, (hΓ d).2 (Or.inr (Or.inr (Or.inl rfl))), congrArg Prod.fst hd, congrArg Prod.snd hd⟩
    have hback : R (i₂ (v₂ b₂)) (i₁ (v₁ a₁)) :=
      ⟨T.toMap.flip d, (hΓ _).2 (Or.inr (Or.inr (Or.inr rfl))), congrArg Prod.snd hd,
        congrArg Prod.fst hd⟩
    intro x y hx hy
    rcases (h.onSpine_union_iff hU hd hΓ H₁ H₂ x).1 hx with ⟨x', rfl, hx'⟩ | ⟨x', rfl, hx'⟩ <;>
      rcases (h.onSpine_union_iff hU hd hΓ H₁ H₂ y).1 hy with
        ⟨y', rfl, hy'⟩ | ⟨y', rfl, hy'⟩
    exacts [hl hx' hy', ((hl hx' hmark₁).tail hto).trans (hr hmark₂ hy'),
      ((hr hx' hmark₂).tail hback).trans (hl hmark₁ hy'), hr hx' hy']
  · -- the count
    have : Finite K₁.Dart := Subtype.finite
    have : Finite K₂.Dart := Subtype.finite
    have : Finite K.OrdEdge := Subtype.finite
    have : Finite K₁.OrdEdge := Subtype.finite
    have : Finite K₂.OrdEdge := Subtype.finite
    have : Finite ι₀ := Finite.of_surjective _ hU.discs.2
    have hfc : ∀ (X κ : Type), Nat.card {f : X ⊕ κ // f ∉ range Sum.inl} = Nat.card κ := by
      intro X κ
      exact Nat.card_congr (Equiv.ofBijective
        (fun e => (⟨Sum.inr e, fun ⟨t, ht⟩ => Sum.inl_ne_inr ht⟩ :
          {f : X ⊕ κ // f ∉ range Sum.inl})) ⟨fun e e' he =>
            Sum.inr_injective (congrArg Subtype.val he), fun ⟨f, hf⟩ => by
            rcases f with t | e
            exacts [absurd ⟨t, rfl⟩ hf, ⟨e, rfl⟩]⟩).symm
    have hdiscs : Nat.card ι + 2 = Nat.card ι₁ + Nat.card ι₂ := by
      have he : Nat.card (ι ⊕ Bool) = Nat.card ι₀ := Nat.card_congr (Equiv.ofBijective
        (Sum.elim jD fun e => bif e then j₁ a₁ else j₂ b₂) ⟨Injective.sumElim h.disc_injective
          (fun e e' he => by cases e <;> cases e' <;> first | rfl | exact absurd he h.ne |
            exact absurd he.symm h.ne)
          (fun x e => by cases e; exacts [(h.disc_ne x).2, (h.disc_ne x).1]), fun x => by
            by_cases ha : x = j₁ a₁
            · exact ⟨Sum.inr true, ha.symm⟩
            by_cases hb : x = j₂ b₂
            · exact ⟨Sum.inr false, hb.symm⟩
            exact (h.exists_disc x ha hb).elim fun e he => ⟨Sum.inl e, he⟩⟩)
      rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
        ← Nat.card_congr (Equiv.ofBijective _ hU.discs), Nat.card_sum] at he
      exact he
    have hon : Nat.card {w // OnSpine T.toMap Γ w} =
        Nat.card {y // OnSpine U₁.toMap (offCircle U₁.toMap Γ₁ (Sum.inr a₁)) y} +
          Nat.card {y // OnSpine U₂.toMap (offCircle U₂.toMap Γ₂ (Sum.inr b₂)) y} := by
      rw [← Nat.card_sum]
      refine (Nat.card_congr (Equiv.ofBijective (Sum.elim
        (fun y : {y // OnSpine U₁.toMap (offCircle U₁.toMap Γ₁ (Sum.inr a₁)) y} =>
          (⟨i₁ y.1, (h.onSpine_union_iff hU hd hΓ H₁ H₂ _).2 (Or.inl ⟨y.1, rfl, y.2⟩)⟩ :
            {w // OnSpine T.toMap Γ w}))
        fun y : {y // OnSpine U₂.toMap (offCircle U₂.toMap Γ₂ (Sum.inr b₂)) y} =>
          ⟨i₂ y.1, (h.onSpine_union_iff hU hd hΓ H₁ H₂ _).2 (Or.inr ⟨y.1, rfl, y.2⟩)⟩)
        ⟨Injective.sumElim
          (fun y y' e => Subtype.ext (hU.left.strictMono.injective (congrArg Subtype.val e)))
          (fun y y' e => Subtype.ext (hU.right.strictMono.injective (congrArg Subtype.val e)))
          fun y y' e => hU.disjoint _ _ (congrArg Subtype.val e), fun ⟨w, hw⟩ => ?_⟩)).symm
      rcases (h.onSpine_union_iff hU hd hΓ H₁ H₂ w).1 hw with ⟨y, rfl, hy⟩ | ⟨y, rfl, hy⟩
      exacts [⟨Sum.inl ⟨y, hy⟩, rfl⟩, ⟨Sum.inr ⟨y, hy⟩, rfl⟩]
    have hedge : Γ.ncard = (offCircle U₁.toMap Γ₁ (Sum.inr a₁)).ncard +
        (offCircle U₂.toMap Γ₂ (Sum.inr b₂)).ncard + 1 := by
      let e₁ := RelativeComplex.mapEdge (A := K₁) (L := K) i₁ hU.left.strictMono
        fun s hs => by simpa using h.image_mem _ (hU.left.image_mem s hs)
      let e₂ := RelativeComplex.mapEdge (A := K₂) (L := K) i₂ hU.right.strictMono
        fun s hs => by simpa using h.image_mem _ (hU.right.image_mem s hs)
      have he₁ : ∀ z, e₁ (U₁.toMap.edge z) = T.toMap.edge (h.oldDart (hU.left.mapDart z)) :=
        fun z => by
          show e₁ z.edge = (h.oldDart (hU.left.mapDart z)).edge
          by_cases hz : z.1.1 < z.1.2
          · simp [e₁, Dart.edge, IsBandClosure.oldDart, IsPart.mapDart, hz,
              hU.left.strictMono.lt_iff_lt]; rfl
          · simp [e₁, Dart.edge, Dart.swap, IsBandClosure.oldDart, IsPart.mapDart, hz,
              hU.left.strictMono.lt_iff_lt]; rfl
      have he₂ : ∀ z, e₂ (U₂.toMap.edge z) = T.toMap.edge (h.oldDart (hU.right.mapDart z)) :=
        fun z => by
          show e₂ z.edge = (h.oldDart (hU.right.mapDart z)).edge
          by_cases hz : z.1.1 < z.1.2
          · simp [e₂, Dart.edge, IsBandClosure.oldDart, IsPart.mapDart, hz,
              hU.right.strictMono.lt_iff_lt]; rfl
          · simp [e₂, Dart.edge, Dart.swap, IsBandClosure.oldDart, IsPart.mapDart, hz,
              hU.right.strictMono.lt_iff_lt]; rfl
      have hset : Γ = e₁ '' offCircle U₁.toMap Γ₁ (Sum.inr a₁) ∪
          e₂ '' offCircle U₂.toMap Γ₂ (Sum.inr b₂) ∪ {T.toMap.edge d} := by
        ext e
        obtain ⟨x, rfl⟩ := T.toMap.edge_surjective e
        constructor
        · intro hx
          rcases (hΓ x).1 hx with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | e | e
          · exact Or.inl (Or.inl ⟨_, hz, (he₁ z).trans
              (congrArg T.toMap.edge (Subtype.ext e.symm))⟩)
          · exact Or.inl (Or.inr ⟨_, hz, (he₂ z).trans
              (congrArg T.toMap.edge (Subtype.ext e.symm))⟩)
          · exact Or.inr (congrArg T.toMap.edge (Subtype.ext e))
          · exact Or.inr ((congrArg T.toMap.edge (Subtype.ext e : x = T.toMap.flip d)).trans
              (T.toMap.edge_flip_eq d))
        · rintro ((⟨y, hy, e⟩ | ⟨y, hy, e⟩) | e)
          · obtain ⟨z, rfl⟩ := U₁.toMap.edge_surjective y
            rw [← e, he₁]
            exact (hΓ _).2 (Or.inl ⟨z, hy, rfl⟩)
          · obtain ⟨z, rfl⟩ := U₂.toMap.edge_surjective y
            rw [← e, he₂]
            exact (hΓ _).2 (Or.inr (Or.inl ⟨z, hy, rfl⟩))
          · rw [show T.toMap.edge x = _ from e]
            exact (hΓ _).2 (Or.inr (Or.inr (Or.inl rfl)))
      have hi₁ : Injective e₁ := RelativeComplex.mapEdge_injective _ _ _
      have hi₂ : Injective e₂ := RelativeComplex.mapEdge_injective _ _ _
      have hdis : ∀ y y', e₁ y ≠ e₂ y' := fun y y' e =>
        hU.disjoint _ _ (congrArg (fun q : K.OrdEdge => q.1.1) e)
      have hd₁ : ∀ y, T.toMap.edge d ≠ e₁ y := fun y e => by
        obtain ⟨z, rfl⟩ := U₁.toMap.edge_surjective y
        rw [he₁] at e
        rcases (T.toMap.edge_eq_iff _ _).1 e.symm with e | e
        · exact hU.disjoint z.1.2 (v₂ b₂)
            ((congrArg (fun q : K.Dart => q.1.2) e).symm.trans (congrArg Prod.snd hd))
        · exact hU.disjoint z.1.1 (v₂ b₂)
            ((congrArg (fun q : K.Dart => q.1.2) e).symm.trans (congrArg Prod.snd hd))
      have hd₂ : ∀ y, T.toMap.edge d ≠ e₂ y := fun y e => by
        obtain ⟨z, rfl⟩ := U₂.toMap.edge_surjective y
        rw [he₂] at e
        rcases (T.toMap.edge_eq_iff _ _).1 e.symm with e | e
        · exact hU.disjoint (v₁ a₁) z.1.1
            ((congrArg Prod.fst hd).symm.trans (congrArg (fun q : K.Dart => q.1.1) e))
        · exact hU.disjoint (v₁ a₁) z.1.2
            ((congrArg Prod.fst hd).symm.trans (congrArg (fun q : K.Dart => q.1.1) e))
      rw [hset, Set.union_singleton, Set.ncard_insert_of_notMem, Set.ncard_union_eq,
        Set.ncard_image_of_injective _ hi₁, Set.ncard_image_of_injective _ hi₂]
      · exact Set.disjoint_left.2 fun _ ⟨y, _, e⟩ ⟨y', _, e'⟩ => hdis y y' (e.trans e'.symm)
      · rintro (⟨y, -, e⟩ | ⟨y, -, e⟩)
        exacts [hd₁ y e.symm, hd₂ y e.symm]
    have c₁ := H₁.card_eq
    have c₂ := H₂.card_eq
    have k₁ := hs₁.card_eq
    have k₂ := hs₂.card_eq
    rw [hfc] at k₁ k₂
    rw [hfc, hon, Nat.card_coe_set_eq, hedge]
    simp only [Nat.card_coe_set_eq] at c₁ c₂ k₁ k₂
    omega

end

end TuraevViro.Excision

end
