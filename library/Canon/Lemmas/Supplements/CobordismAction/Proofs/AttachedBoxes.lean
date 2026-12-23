import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedCells

/-!
# Attached boxes

A box is attached along its faces that have only one vertex in one of the directions of a set `A`.
It is the composite of the boxes over the intervals of a direction of `A`, so it is attached exactly
when these are; and the faces over the vertices of another direction are attached exactly when each
of them is.

## Main definitions

* `CobordismSingularities.loopedFaces A c`: the faces without label or with only one vertex in a
  direction of `A`.

## Main results

* `CobordismSingularities.areAttached_iff_intervals`: the boxes over the intervals of a direction.
* `CobordismSingularities.areAttached_iff_vertices`: the faces over the vertices of a direction.
-/

open CategoryTheory Limits HigherCat
open CobordismLow.Local

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} {A : Set (Fin N)} {c c' : Fin N → SimplexCategory} {d : Fin N}

/-- **Parts attached along a family of faces**: each further face lies over exactly one of them. -/
theorem exists_isPushout_part {X : Type} {m m' : ℕ} {g : Fin m' ↪ Fin m}
    {v : X → ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1)} {s t : LowerSet (Face m c)}
    (hst : s ≤ t) {s' : LowerSet (Face m' c')} (hs : ∀ x G, embFace (v x) g G ∈ s ↔ G ∈ s')
    (ht : ∀ G ∈ t, G ∉ s → (∀ i, (G.1 i).Nonempty) → ∃! x, G ≤ embFace (v x) g (topFace m' c'))
    {q : X → (corep (Index.mk m' c') ⟶ (part t).toDiagram)}
    (hq : ∀ x, q x ≫ (part t).ι = faceMap (v x) g) :
    ∃ p : X → ((part s').toDiagram ⟶ (part s).toDiagram),
      (∀ x, p x ≫ Sub.homOfLE (part_mono hst) = (part s').ι ≫ q x) ∧
        IsPushout (sigmaDesc p) (sigmaMap fun _ : X => (part s').ι) (Sub.homOfLE (part_mono hst))
          (sigmaDesc q) := by
  have hmem : ∀ x {d : Index N} {l} (z : ((corep (Index.mk m' c')).obj d).obj l),
      (part s).Mem (((faceMap (v x) g).app d).app l z) ↔ (part s').Mem z := fun x {d _} z =>
    (iff_of_eq (congrArg (· ∈ s) (face_faceHom_comp (d := d) (v x) g z))).trans (hs x _)
  let p x := Sub.lift ((part s').ι ≫ faceMap (v x) g) (part s) fun z => (hmem x z.1).2 z.2
  have w : ∀ x, p x ≫ Sub.homOfLE (part_mono hst) = (part s').ι ≫ q x := fun x =>
    (cancel_mono (part t).ι).1 (congrArg ((part s').ι ≫ ·) (hq x).symm)
  have w' : sigmaDesc p ≫ Sub.homOfLE (part_mono hst) =
      (sigmaMap fun _ : X => (part s').ι) ≫ sigmaDesc q := sigma_hom_ext w
  refine ⟨p, w, Sub.isPushout_of_app w' fun d l => ?_⟩
  have hq' : ∀ x (z : ((corep (Index.mk m' c')).obj d).obj l),
      (((q x).app d).app l z).1 = ((faceMap (v x) g).app d).app l z := fun x z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (hq x) d) l) z :)
  have : Mono (((Sub.homOfLE (part_mono hst)).app d).app l) := (mono_iff_injective _).2 fun x y e =>
    Subtype.ext (congrArg Subtype.val e :)
  refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app (NatTrans.congr_app w' d) l, ?_, ?_⟩) ?_ ?_
  · rintro ⟨x, z⟩ ⟨y, z'⟩ ⟨-, e⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 e
    exact congrArg (Sigma.mk x) (Subtype.ext (eq_of_heq h))
  · rintro z ⟨x, y⟩ e
    have e' : z.1 = ((faceMap (v x) g).app d).app l y :=
      (congrArg Subtype.val e :).trans (hq' x y)
    exact ⟨⟨x, y, (hmem x y).1 (e' ▸ z.2)⟩, Subtype.ext e'.symm, rfl⟩
  · refine Set.eq_univ_of_forall fun z => ?_
    by_cases h : (part s).Mem z.1
    · exact Or.inl ⟨⟨z.1, h⟩, rfl⟩
    · obtain ⟨x, hx, -⟩ := ht _ z.2 h (face_nonempty (d := d) z.1)
      obtain ⟨y, hy⟩ := exists_faceHom_comp (d := d) (v x) g hx
      exact Or.inr ⟨⟨x, y⟩, Subtype.ext ((hq' x y).trans hy)⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hy - e
    have e' : ((faceMap (v x) g).app d).app l y = ((faceMap (v x') g).app d).app l y' :=
      (hq' x y).symm.trans ((congrArg Subtype.val e :).trans (hq' x' y'))
    have hle : ∀ x (y : ((corep (Index.mk m' c')).obj d).obj l),
        face (d := d) (((faceMap (v x) g).app d).app l y) ≤ embFace (v x) g (topFace m' c') :=
      fun x y => (face_faceHom_comp (d := d) (v x) g y).trans_le
        (embFace_mono _ _ (le_topFace _))
    obtain rfl : x = x' := (ht _ (hq' x y ▸ (((q x).app d).app l y).2)
      (fun h => hy ⟨⟨x, y, (hmem x y).1 h⟩, rfl⟩) (face_nonempty (d := d) _)).unique
        (hle x y) (e' ▸ hle x' y')
    exact congrArg (Sigma.mk x) (faceHom_comp_injective (d := d) (v x) g e')

/-- The faces over a set of vertices in one direction. -/
theorem le_embFace_iff {v : ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1)}
    (hv : ∀ i, i ≠ d → Function.Surjective (v i)) {G : Face 1 c} :
    G ≤ embFace v (.refl (Fin 1)) (topFace 1 c') ↔ ∀ x ∈ G.1 d, x ∈ Set.range (v d) := by
  refine ⟨fun h x hx => ?_, fun h => ⟨fun i x hx => Finset.mem_map.2 ?_, fun x _ =>
    Finset.mem_map.2 ⟨x, Finset.mem_univ x, rfl⟩⟩⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_map.1 (h.1 d hx)
    exact ⟨y, hy⟩
  · obtain ⟨y, hy⟩ : x ∈ Set.range (v i) := by
      by_cases hi : i = d
      · subst hi
        exact h x hx
      · exact hv i hi x
    exact ⟨y, Finset.mem_univ y, hy⟩

/-! ### Looped faces -/

/-- The faces without label or with only one vertex in a direction of `A`. -/
def loopedFaces (A : Set (Fin N)) (c : Fin N → SimplexCategory) : LowerSet (Face 1 c) where
  carrier := {G | 0 ∈ G.2 → ∃ d ∈ A, (G.1 d).card ≤ 1}
  lower' _ _ hle h hl := by
    obtain ⟨d, hd, hc⟩ := h (hle.2 hl)
    exact ⟨d, hd, (Finset.card_le_card (hle.1 d)).trans hc⟩

/-- More directions give more faces. -/
theorem loopedFaces_mono {A' : Set (Fin N)} (h : A ⊆ A') : loopedFaces A c ≤ loopedFaces A' c :=
  fun _ hG hl => (hG hl).imp fun _ => And.imp_left (@h _)

/-- A face of a smaller index is looped when its image is. -/
theorem embFace_mem_loopedFaces {v : ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1)}
    {G : Face 1 c'} : embFace v (.refl (Fin 1)) G ∈ loopedFaces A c ↔ G ∈ loopedFaces A c' := by
  change (0 ∈ G.2.map _ → ∃ d ∈ A, ((G.1 d).map _).card ≤ 1) ↔ (0 ∈ G.2 → _)
  simp only [Finset.map_refl, Finset.card_map]

/-- The looped faces and those over the intervals of the direction `d`. -/
def intervalFaces (A : Set (Fin N)) (d : Fin N) (c : Fin N → SimplexCategory) :
    LowerSet (Face 1 c) where
  carrier := {G | G ∈ loopedFaces A c ∨ ∀ x ∈ G.1 d, ∀ y ∈ G.1 d, y.val ≤ x.val + 1}
  lower' _ _ hle h := h.imp (fun h => (loopedFaces A c).lower hle h)
    fun h x hx y hy => h x (hle.1 d hx) y (hle.1 d hy)

/-- A box is the composite of the boxes over the intervals of a direction. -/
theorem isLocal_intervalFaces : IsLocal (part (intervalFaces A d c)).ι := by
  refine isLocal_part_of_short (fun G hG a b ha hb => hG.imp (fun h hl => ?_) fun h x hx y hy => ?_)
    fun G hG => Or.inr (hG.2 d)
  · obtain ⟨i, hi, hc⟩ := h hl
    refine ⟨i, hi, ?_⟩
    change (Finset.Icc (a i) (b i)).card ≤ 1
    rw [Finset.card_le_one.1 hc _ (ha i) _ (hb i), Finset.Icc_self, Finset.card_singleton]
  · have := h _ (ha d) _ (hb d)
    have hx' : (a d).val ≤ x.val := (Finset.mem_Icc.1 hx).1
    have hy' : y.val ≤ (b d).val := (Finset.mem_Icc.1 hy).2
    omega

/-! ### Attached boxes -/

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {S S' : Diagram N} {J : Type} {r : S ⟶ S'}

/-- **The boxes over the intervals of a direction.**  A box is attached exactly when the boxes over
the intervals of a direction `d` of `A` are. -/
theorem areAttached_iff_intervals (hC : IsTarget C) [Mono r] (hd : d ∈ A)
    (v : Fin (c d).len → ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1))
    (hv : ∀ e i, i ≠ d → Function.Surjective (v e i))
    (hvd : ∀ e, Set.range (v e d) = {e.castSucc, e.succ})
    {a : J → (corep (Index.mk 1 c) ⟶ S')} {s : J → ((part (loopedFaces A c)).toDiagram ⟶ S)}
    (hs : ∀ j, s j ≫ r = (part (loopedFaces A c)).ι ≫ a j) :
    AreAttached C r (part (loopedFaces A c)).ι a ↔
      AreAttached C r (part (loopedFaces A c')).ι fun p : J × Fin (c d).len =>
        faceMap (v p.2) (.refl (Fin 1)) ≫ a p.1 := by
  have hle : ∀ e G, G ≤ embFace (v e) (.refl (Fin 1)) (topFace 1 c') ↔
      ∀ x ∈ G.1 d, x.val = e.val ∨ x.val = e.val + 1 := fun e G => by
    simp [le_embFace_iff (hv e), hvd, Fin.ext_iff]
  have hst : loopedFaces A c ≤ intervalFaces A d c := fun _ => Or.inl
  let q e := Sub.lift (faceMap (v e) (.refl (Fin 1))) (part (intervalFaces A d c))
    fun {d' _} z => Or.inr fun x hx y hy => by
      have h := (hle e _).1 ((face_faceHom_comp (d := d') (v e) (.refl (Fin 1)) z).trans_le
        (embFace_mono _ _ (le_topFace _)))
      have := h x hx
      have := h y hy
      omega
  obtain ⟨p, w, sq⟩ := exists_isPushout_part hst (fun _ _ => embFace_mem_loopedFaces) (v := v)
    (fun G hG hG' _ => by
      have hc : ¬(G.1 d).card ≤ 1 := fun h => hG' fun _ => ⟨d, hd, h⟩
      obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ G.1 d, ∃ y ∈ G.1 d, x.val < y.val := by
        obtain ⟨x, hx, y, hy, h⟩ := Finset.one_lt_card.1 (not_le.1 hc)
        rcases lt_or_gt_of_ne h with h | h
        exacts [⟨x, hx, y, hy, h⟩, ⟨y, hy, x, hx, h⟩]
      have hG := hG.resolve_left hG'
      have := hG x hx y hy
      refine ⟨⟨x, by omega⟩, (hle _ G).2 fun z hz => ?_, fun e he => Fin.ext ?_⟩
      · have := hG x hx z hz
        have := hG z hz y hy
        dsimp only
        omega
      · have := (hle e G).1 he x hx
        have := (hle e G).1 he y hy
        dsimp only
        omega) (q := q) fun _ => rfl
  have w' : 𝟙 _ ≫ (part (loopedFaces A c)).ι =
      Sub.homOfLE (part_mono hst) ≫ (part (intervalFaces A d c)).ι := rfl
  have h := (isCocartesianFor_of_isPushout hC sq).paste w' ((isCocartesianFor_iff_bottom
    (.of_isLocal (isLocal_of_isIso (𝟙 _)) hC) w').2 (.of_isLocal isLocal_intervalFaces hC))
  rw [Category.comp_id] at h
  exact areAttached_iff_of_family hC (q := fun e => faceMap (v e) (.refl (Fin 1)))
    (fun e => (reassoc_of% w e) (part (intervalFaces A d c)).ι) h hs

/-- **The faces over the vertices of a direction.**  The faces with only one vertex in a direction
`d` are attached exactly when those over each vertex are. -/
theorem areAttached_iff_vertices (hC : IsTarget C) [Mono r]
    (v : Fin ((c d).len + 1) → ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1))
    (hv : ∀ x i, i ≠ d → Function.Surjective (v x i)) (hvd : ∀ x, Set.range (v x d) = {x})
    {q : Fin ((c d).len + 1) →
      (corep (Index.mk 1 c') ⟶ (part (loopedFaces (insert d A) c)).toDiagram)}
    (hq : ∀ x, q x ≫ (part (loopedFaces (insert d A) c)).ι = faceMap (v x) (.refl (Fin 1)))
    {a : J → ((part (loopedFaces (insert d A) c)).toDiagram ⟶ S')}
    {s : J → ((part (loopedFaces A c)).toDiagram ⟶ S)}
    (hs : ∀ j, s j ≫ r =
      Sub.homOfLE (part_mono (loopedFaces_mono (Set.subset_insert d A))) ≫ a j) :
    AreAttached C r (Sub.homOfLE (part_mono (loopedFaces_mono (Set.subset_insert d A)))) a ↔
      AreAttached C r (part (loopedFaces A c')).ι fun p : J × Fin ((c d).len + 1) =>
        q p.2 ≫ a p.1 := by
  obtain ⟨p, w, sq⟩ := exists_isPushout_part (loopedFaces_mono (Set.subset_insert d A))
    (fun _ _ => embFace_mem_loopedFaces) (v := v) (fun G hG hG' hne => by
      obtain ⟨hl, h⟩ := Classical.not_imp.1 hG'
      obtain ⟨i, rfl | hi, hc⟩ := hG hl
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (le_antisymm hc (hne i).card_pos)
        refine ⟨x, ?_, fun y hy => ?_⟩
        · simp [le_embFace_iff (hv x), hvd, hx]
        · simpa [le_embFace_iff (hv y), hvd, hx, eq_comm] using hy
      · exact (h ⟨i, hi, hc⟩).elim) hq
  exact areAttached_iff_of_family hC w (isCocartesianFor_of_isPushout hC sq) hs

end CobordismSingularities

end
