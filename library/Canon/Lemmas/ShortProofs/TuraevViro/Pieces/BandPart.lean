/-
A band of a disjoint union inside the part that holds its two discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Split
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.WalkTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesUnion

/-!
# A band inside a part

When two surfaces closed by discs are disjoint unions with one bystander and the second is the
first with a band between two discs of the other part, that band is a band between the two parts.

## Main results

* `TuraevViro.Excision.IsBandClosure.exists_part`: **the band of the parts.**
* `TuraevViro.Excision.IsBandClosure.exists_split`: the banded surface is such a union when the
  band stays on the vertices of the part.
* `TuraevViro.Excision.StageBand.exists_part`: the same for a band between stages, with its map.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex StringNet
open scoped TensorProduct

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended ShortProofs.TuraevViroExtended.Pieces
open ShortProofs.TuraevViro (IsDisjointUnion CellEmbedding)

variable {n n₁ nS : ℕ} {ι₀ ι ι₁ ι' ιS α J : Type} {word : J → List α} {L : List α}
  {Pl : MergePlan word L}
  {K₀ K : PreAbstractSimplicialComplex (Fin n)} {P₀ P : Set (Fin 3 → Fin n)}
  {v₀ : ι₀ → Fin n} {v : ι → Fin n}
  {K₁ K' : PreAbstractSimplicialComplex (Fin n₁)} {P₁ P' : Set (Fin 3 → Fin n₁)}
  {v₁ : ι₁ → Fin n₁} {v' : ι' → Fin n₁}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)} {vS : ιS → Fin nS}
  {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {U₁ : DiscClosure K₁ P₁ v₁}
  {T₁ : DiscClosure K' P' v'} {S : DiscClosure KS PS vS} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin nS → Fin n} {j₁ : ι₁ → ι₀} {j₂ : ιS → ι₀} {j₁' : ι' → ι} {j₂' : ιS → ι}
  {jD : ι → ι₀} {emb : α → K.Dart} {tri : J → K.OrdTriangle} {c : K.Dart} {a₁ b₁ : ι₁}

/-- **The band of a disjoint union is a band between its parts.** -/
theorem IsBandClosure.exists_part (h : IsBandClosure Pl U T (j₁ a₁) (j₁ b₁) id jD emb tri c)
    (hall : ∀ i, i ∈ Pl.faces) (hcov : ∀ x, ∃ i, x ∈ word i) (hw : ∀ i, word i ≠ [])
    (hU : IsDisjointUnion U U₁ S i₁ i₂ j₁ j₂) (hV : IsDisjointUnion T T₁ S i₁ i₂ j₁' j₂')
    (hdiscs : ∀ e, jD (j₂' e) = j₂ e) :
    ∃ (jD' : ι' → ι₁) (emb' : α → K'.Dart) (tri' : J → K'.OrdTriangle) (c' : K'.Dart),
      IsBandClosure Pl U₁ T₁ a₁ b₁ id jD' emb' tri' c' ∧ (∀ e, jD (j₁' e) = j₁ (jD' e)) ∧
        (∀ x, (emb x).1 = Prod.map i₁ i₁ (emb' x).1) ∧ c.1 = Prod.map i₁ i₁ c'.1 := by
  classical
  have hi : Function.Injective i₁ := hU.left.strictMono.injective
  have hj : Function.Injective j₁ := fun a b e =>
    Sum.inl_injective (hU.discs.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b) e)
  have hdart : ∀ d : K.Dart,
      (∃ y, hV.left.mapDart y = d) ∨ ∃ z, hV.right.mapDart z = d := by
    intro d
    rcases hV.cover _ d.2.2 with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
    · obtain ⟨x, y, hx, hy, hxy⟩ := exists_part_edge hi hs he
      exact Or.inl ⟨⟨(x, y), fun e => d.2.1 (hx.symm.trans ((congrArg i₁ e).trans hy)), hxy⟩,
        Subtype.ext (Prod.ext hx hy)⟩
    · obtain ⟨x, y, hx, hy, hxy⟩ := exists_part_edge hV.right.strictMono.injective hs he
      exact Or.inr ⟨⟨(x, y), fun e => d.2.1 (hx.symm.trans ((congrArg i₂ e).trans hy)), hxy⟩,
        Subtype.ext (Prod.ext hx hy)⟩
  have hface : ∀ x i, x ∈ word i → T.toMap.face (emb x) = Sum.inl (tri i) := fun x i hx =>
    (mem_walk_base_iff T.toMap T.base.2 _ _).1
      (h.band.walk_eq i ▸ List.mem_map_of_mem hx :)
  -- the band misses the bystander
  have hpart : ∀ x, ∃ y, hV.left.mapDart y = emb x := by
    intro x
    obtain ⟨i, hx⟩ := hcov x
    refine (hdart (emb x)).resolve_right fun ⟨z, hz⟩ => ?_
    have he : hV.right.embedding.face (S.toMap.face z) = Sum.inl (tri i) :=
      ((CellRelabel.part_face_dart (base := T.base) (base₁ := S.base) hV.right.embedding
        z).symm.trans
        (congrArg T.toMap.face hz)).trans (hface x i hx)
    rcases hf : S.toMap.face z with t | e <;> rw [hf] at he
    · refine h.triangle_ne (hU.right.mapTriangle t) i (hall i) ?_
      exact Eq.trans (Subtype.ext rfl) (Sum.inl.inj he)
    · exact Sum.inr_ne_inl he
  choose emb' hemb using hpart
  have hcell : ∀ i, ∃ t, hV.left.mapTriangle t = tri i := by
    intro i
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hw i)
    have he : hV.left.embedding.face (T₁.toMap.face (emb' x)) = Sum.inl (tri i) :=
      ((CellRelabel.part_face_dart (base := T.base) (base₁ := T₁.base) hV.left.embedding
        (emb' x)).symm.trans (congrArg T.toMap.face (hemb x))).trans (hface x i hx)
    rcases hf : T₁.toMap.face (emb' x) with t | e <;> rw [hf] at he
    exacts [⟨t, Sum.inl.inj he⟩, (Sum.inr_ne_inl he).elim]
  choose tri' htri using hcell
  have hdisc : ∀ e : ι', ∃ e₁, j₁ e₁ = jD (j₁' e) := by
    intro e
    obtain ⟨e₁ | e₂, he⟩ := hU.discs.2 (jD (j₁' e))
    · exact ⟨e₁, he⟩
    · exact absurd (hV.discs.1 (a₁ := Sum.inl e) (a₂ := Sum.inr e₂)
        (h.disc_injective (he.symm.trans (hdiscs e₂).symm))) Sum.inl_ne_inr
  choose jD' hjD using hdisc
  obtain ⟨y, hy⟩ : ∃ y, (emb y).1 = c.1 := by
    have hm : c.1 ∈ (L.map emb).map (·.1) := by rw [h.merged_sides]; simp
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hm
    exact hm.imp fun y hy => hy.2
  have hc : c.1 = Prod.map i₁ i₁ (emb' y).1 :=
    hy.symm.trans (congrArg Subtype.val (hemb y)).symm
  have hval : ∀ x, (emb x).1 = Prod.map i₁ i₁ (emb' x).1 := fun x =>
    (congrArg Subtype.val (hemb x)).symm
  have hmem : ∀ s ∈ K₁.faces, s.image id ∈ K'.faces := by
    intro s hs
    rw [Finset.image_id]
    have hK : s.image i₁ ∈ K.faces := by simpa using h.image_mem _ (hU.left.image_mem s hs)
    rcases hV.cover _ hK with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · rwa [← Finset.image_injective hi he]
    · obtain ⟨x, hx⟩ := (KS.isRelLowerSet_faces ht).1
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem i₂ hx)
      exact absurd hz (hV.disjoint z x)
  have hwalk := fun f => hV.left.embedding.walk_map f
  refine ⟨jD', emb', tri', emb' y, ?_, fun e => (hjD e).symm, hval, hc⟩
  exact {
    strictMono := strictMono_id
    image_mem := hmem
    orientation := fun t => by
      refine (hV.left.orientation (RelativeComplex.mapTriangle id strictMono_id hmem t)).symm.trans
        ?_
      refine Iff.trans ?_ (hU.left.orientation t)
      exact h.orientation (hU.left.mapTriangle t)
    ne := fun e => h.ne (congrArg j₁ e)
    disc_injective := fun x z e => by
      have := h.disc_injective ((hjD x).symm.trans ((congrArg j₁ e).trans (hjD z)))
      exact Sum.inl_injective (hV.discs.1 (a₁ := Sum.inl x) (a₂ := Sum.inl z) this)
    exists_disc := fun j₀ hja hjb => by
      obtain ⟨e, he⟩ := h.exists_disc (j₁ j₀) (fun e => hja (hj e)) fun e => hjb (hj e)
      obtain ⟨e' | e', rfl⟩ := hV.discs.2 e
      · exact ⟨e', hj ((hjD e').trans he)⟩
      · exact absurd (hU.discs.1 (a₁ := Sum.inl j₀) (a₂ := Sum.inr e')
          (he.symm.trans (hdiscs e'))) Sum.inl_ne_inr
    disc_ne := fun x => ⟨fun e => (h.disc_ne (j₁' x)).1 ((hjD x).symm.trans (congrArg j₁ e)),
      fun e => (h.disc_ne (j₁' x)).2 ((hjD x).symm.trans (congrArg j₁ e))⟩
    disc_sides := fun x => by
      refine (hi.prodMap hi).list_map ?_
      have h₁ := h.disc_sides (j₁' x)
      have hT₁ := hwalk (Sum.inr x)
      have hU₁ := hU.left.embedding.walk_map (Sum.inr (jD' x))
      change (walk T₁.toMap (T₁.base.1 (Sum.inr x))).map _ = _ at hT₁
      rw [show (Sum.inr (jD (j₁' x)) : K₀.OrdTriangle ⊕ ι₀) =
        hU.left.embedding.face (Sum.inr (jD' x)) from congrArg Sum.inr (hjD x).symm, ← hU₁,
        show (Sum.inr (j₁' x) : K.OrdTriangle ⊕ ι) = hV.left.embedding.face (Sum.inr x) from rfl,
        ← hT₁] at h₁
      simp only [List.map_map, Function.comp_def] at h₁ ⊢
      exact h₁
    band := {
      cell_injective := fun x z e => h.band.cell_injective (by
        simp only [Function.comp_apply, Sum.inl.injEq] at e ⊢
        rw [← htri x, ← htri z, e])
      nodup := h.band.nodup
      walk_eq := fun i => by
        refine (hV.left.embedding.dart_injective.list_map) ?_
        rw [List.map_map, hwalk]
        refine Eq.trans (List.map_congr_left fun x _ => hemb x) ((h.band.walk_eq i).trans ?_)
        exact congrArg (fun t => walk T.toMap (T.base.1 (Sum.inl t))) (htri i).symm
      flip_eq := fun p hp => hV.left.embedding.dart_injective (by
        show hV.left.mapDart (Dart.swap (emb' p.1)) = hV.left.mapDart (emb' p.2)
        rw [hemb, ← h.band.flip_eq p hp, ← hemb p.1]
        rfl)
      vert_ne := fun p hp e => h.band.vert_ne p hp (by
        show (emb p.1).1.1 = (emb p.2).1.1
        rw [hval, hval]
        exact congrArg i₁ e) }
    triangle_cases := fun t => by
      rcases h.triangle_cases (hV.left.mapTriangle t) with ⟨t₀, ht₀⟩ | ⟨i, hmi, hti⟩
      · obtain ⟨t₁ | t₂, rfl⟩ := hU.bijective_triangle.2 t₀
        · exact Or.inl ⟨t₁, RelativeComplex.mapTriangle_injective _ _ _
            ((Eq.trans (Subtype.ext rfl) ht₀ :
              hV.left.mapTriangle (RelativeComplex.mapTriangle id strictMono_id hmem t₁) =
                hV.left.mapTriangle t))⟩
        · exact absurd (congrArg (fun x : K.OrdTriangle => x.1.1) ht₀).symm (hV.disjoint _ _)
      · exact Or.inr ⟨i, hmi, RelativeComplex.mapTriangle_injective _ _ _ ((htri i).trans hti)⟩
    triangle_ne := fun t₀ i hmi e => h.triangle_ne (hU.left.mapTriangle t₀) i hmi
      ((Eq.trans (Subtype.ext rfl) (congrArg hV.left.mapTriangle e)).trans (htri i))
    merged_sides := by
      refine (hi.prodMap hi).list_map ?_
      have h₁ := h.merged_sides
      rw [show (Sum.inr (j₁ a₁) : K₀.OrdTriangle ⊕ ι₀) =
          hU.left.embedding.face (Sum.inr a₁) from rfl,
        show (Sum.inr (j₁ b₁) : K₀.OrdTriangle ⊕ ι₀) = hU.left.embedding.face (Sum.inr b₁) from rfl,
        ← hU.left.embedding.walk_map, ← hU.left.embedding.walk_map,
        show c.swap.1 = Prod.map i₁ i₁ (emb' y).swap.1 from congrArg Prod.swap hc, hc] at h₁
      simp only [List.map_map, List.map_append, List.map_cons, List.map_nil,
        Function.comp_def, hval] at h₁ ⊢
      exact h₁
    cut_lt := hU.left.strictMono.lt_iff_lt.1 (by
      have := h.cut_lt
      rw [hc] at this
      exact this) }

open ShortProofs.TuraevViro (vertexComplex IsPart) in
/-- **A band beside a bystander splits the banded surface**: when the band stays on the vertices of
the part with its two discs, the banded surface is the union of a part and the same bystander. -/
theorem IsBandClosure.exists_split (h : IsBandClosure Pl U T (j₁ a₁) (j₁ b₁) id jD emb tri c)
    (hU : IsDisjointUnion U U₁ S i₁ i₂ j₁ j₂)
    (hband : ∀ x, (emb x).1.1 ∈ Set.range i₁ ∧ (emb x).1.2 ∈ Set.range i₁) :
    ∃ (ι' : Type) (j₁' : ι' → ι) (j₂' : ιS → ι) (v' : ι' → Fin n₁)
      (T₁ : DiscClosure (vertexComplex K i₁) {p | i₁ ∘ p ∈ P} v'),
      IsDisjointUnion T T₁ S i₁ i₂ j₁' j₂' ∧ ∀ e, jD (j₂' e) = j₂ e := by
  classical
  have hj₂ : ∀ e, j₂ e ≠ j₁ a₁ ∧ j₂ e ≠ j₁ b₁ := fun e =>
    ⟨fun he => Sum.inr_ne_inl (hU.discs.1 (a₁ := Sum.inr e) (a₂ := Sum.inl a₁) he),
      fun he => Sum.inr_ne_inl (hU.discs.1 (a₁ := Sum.inr e) (a₂ := Sum.inl b₁) he)⟩
  choose j₂' hj₂' using fun e => h.exists_disc (j₂ e) (hj₂ e).1 (hj₂ e).2
  have hnr : ∀ x, x ∈ Set.range i₂ ↔ x ∉ Set.range i₁ := fun x => by
    refine ⟨fun ⟨z, hz⟩ ⟨y, hy⟩ => hU.disjoint y z (hy.trans hz.symm), fun hx => ?_⟩
    obtain ⟨y | z, rfl⟩ := hU.bijective_vert.2 x
    exacts [absurd ⟨y, rfl⟩ hx, ⟨z, rfl⟩]
  have hmark : ∀ x, v x = v₀ (jD x) := fun x => by
    have he := congrArg List.head? (h.disc_sides x)
    rw [List.head?_map, List.head?_map, head?_walk, head?_walk] at he
    have he' := congrArg Prod.fst (Option.some.inj he)
    rw [show T.base.1 (Sum.inr x) = T.discBase x from rfl,
      show U.base.1 (Sum.inr (jD x)) = U.discBase (jD x) from rfl] at he'
    exact (T.vert_discBase x).symm.trans (he'.trans (U.vert_discBase (jD x)))
  have hmark₁ : ∀ e, v₀ (j₁ e) = i₁ (v₁ e) := fun e =>
    (U.vert_discBase _).symm.trans ((congrArg Prod.fst (hU.left.discBase e)).trans
      (congrArg i₁ (U₁.vert_discBase e)))
  have hmark₂ : ∀ e, v₀ (j₂ e) = i₂ (vS e) := fun e =>
    (U.vert_discBase _).symm.trans ((congrArg Prod.fst (hU.right.discBase e)).trans
      (congrArg i₂ (S.vert_discBase e)))
  -- a dart of the banded surface is old or on the vertices of the part
  have hkey : ∀ d : K.Dart,
      (∃ d₀, h.oldDart d₀ = d) ∨ d.1.1 ∈ Set.range i₁ ∧ d.1.2 ∈ Set.range i₁ := by
    intro d
    have hd : d ∈ walk T.toMap (T.base.1 (T.toMap.face d)) :=
      (mem_walk_base_iff T.toMap T.base.2 _ _).2 rfl
    rcases hf : T.toMap.face d with t | x <;> rw [hf] at hd
    · rcases h.triangle_cases t with ⟨t₀, rfl⟩ | ⟨i, -, rfl⟩
      · rw [← h.walk_mapTriangle t₀] at hd
        obtain ⟨d₀, -, hd₀⟩ := List.mem_map.1 hd
        exact Or.inl ⟨d₀, hd₀⟩
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ((h.band.walk_eq i).symm ▸ hd :)
        exact Or.inr (hband x)
    · rw [← h.walk_disc x] at hd
      obtain ⟨d₀, -, hd₀⟩ := List.mem_map.1 hd
      exact Or.inl ⟨d₀, hd₀⟩
  have hend : ∀ d : K.Dart, d.1.1 ∈ Set.range i₁ → d.1.2 ∈ Set.range i₁ := by
    intro d h₁
    rcases hkey d with ⟨d₀, rfl⟩ | h₂
    · rcases hU.cover _ d₀.2.2 with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
      · obtain ⟨-, y, -, hy, -⟩ := exists_part_edge hU.left.strictMono.injective hs he
        exact ⟨y, hy⟩
      · obtain ⟨x, -, hx, -, -⟩ := exists_part_edge hU.right.strictMono.injective hs he
        exact absurd h₁ ((hnr _).1 ⟨x, hx⟩)
    · exact h₂.2
  have hclosed : ∀ s ∈ K.faces, ∀ x ∈ s, x ∈ Set.range i₁ → ∀ y ∈ s, y ∈ Set.range i₁ := by
    intro s hs x hx hxr y hy
    by_cases hxy : x = y
    · exact hxy ▸ hxr
    exact hend ⟨(x, y), hxy, mem_faces_of_subset hs (Finset.insert_subset hx
      (Finset.singleton_subset_iff.2 hy)) (Finset.insert_nonempty _ _)⟩ hxr
  let j₁' : {x : ι // ∃ e, j₁ e = jD x} → ι := Subtype.val
  have hrange : ∀ x, x ∈ Set.range j₁' ↔ v x ∈ Set.range i₁ := by
    intro x
    rw [show Set.range j₁' = {x | ∃ e, j₁ e = jD x} from Subtype.range_coe_subtype, hmark]
    refine ⟨fun ⟨e, he⟩ => ⟨v₁ e, by rw [← he, hmark₁]⟩, fun hx => ?_⟩
    obtain ⟨e | e, he⟩ := hU.discs.2 (jD x)
    · exact ⟨e, he⟩
    · exact absurd hx ((hnr _).1 ⟨vS e, by rw [← he, Sum.elim_inr, hmark₂]⟩)
  choose e₁ he₁ using fun x : {x : ι // ∃ e, j₁ e = jD x} => x.2
  obtain ⟨T₁, hT₁⟩ := ShortProofs.TuraevViro.exists_isPart T hU.left.strictMono hclosed
    Subtype.val_injective hrange (v₁ := fun x => v₁ (e₁ x))
    fun x => by rw [← hmark₁, he₁, hmark]
  have hold : ∀ d : KS.Dart, U.toMap.face (hU.right.mapDart d) ≠ Sum.inr (j₁ a₁) ∧
      U.toMap.face (hU.right.mapDart d) ≠ Sum.inr (j₁ b₁) := by
    intro d
    rw [show U.toMap.face (hU.right.mapDart d) = _ from
      CellRelabel.part_face_dart (base := U.base) (base₁ := S.base) hU.right.embedding d]
    rcases S.toMap.face d with t | e
    · exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
    · exact ⟨fun he => (hj₂ e).1 (Sum.inr_injective he), fun he => (hj₂ e).2 (Sum.inr_injective he)⟩
  have hrot : ∀ d : KS.Dart,
      T.rot (h.oldDart (hU.right.mapDart d)) = h.oldDart (U.rot (hU.right.mapDart d)) := by
    intro d
    set x₀ := hU.right.mapDart d
    obtain ⟨z, hz⟩ := (U.toMap.rot⁻¹ * U.toMap.flip).surjective x₀
    have hzf : U.toMap.face z = U.toMap.face x₀ :=
      (U.toMap.face_eq_iff _ _).2 ⟨1, by rw [zpow_one, hz]⟩
    have hw := h.walk_keep ⟨_, (hold d).2⟩ (hold d).1
    obtain ⟨m, hm⟩ := ((U.toMap.face_eq_iff _ _).1
      ((U.base.2 (U.toMap.face x₀)).trans hzf.symm)).exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hm
    have h₁ := iterate_eq_of_map_walk (M' := U.toMap) (M := T.toMap) (κ := id)
      (hw.trans (List.map_id _).symm) (m + 1)
    have h₀ := iterate_eq_of_map_walk (M' := U.toMap) (M := T.toMap) (κ := id)
      (hw.trans (List.map_id _).symm) m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hm, hz, id_eq] at h₁
    rw [hm, id_eq] at h₀
    rw [← h₀] at h₁
    rw [h₁, ← hz]
    show T.toMap.rot ((T.toMap.rot⁻¹ * T.toMap.flip) (h.oldDart z)) = _
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    exact congrArg h.oldDart (U.toMap.rot.apply_symm_apply (U.toMap.flip z)).symm
  refine ⟨_, j₁', j₂', _, T₁, ⟨hT₁, ?_, hU.disjoint, fun s hs => ?_, ?_⟩, hj₂'⟩
  · exact {
      strictMono := hU.right.strictMono
      image_mem := fun s hs => by simpa using h.image_mem _ (hU.right.image_mem s hs)
      orientation := fun t =>
        (h.orientation (hU.right.mapTriangle t)).trans (hU.right.orientation t)
      rot := fun d d' hd => by
        obtain rfl : d' = h.oldDart (hU.right.mapDart d) := Subtype.ext hd
        rw [hrot d]
        exact hU.right.rot d (hU.right.mapDart d) rfl
      discBase := fun e => by
        have he := congrArg List.head? (h.disc_sides (j₂' e))
        rw [List.head?_map, List.head?_map, head?_walk, head?_walk, hj₂'] at he
        exact (Option.some.inj he).trans (hU.right.discBase e) }
  · obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hs).1
    have himage : ∀ {m : ℕ} (i : Fin m → Fin n), (∀ y ∈ s, y ∈ Set.range i) →
        ((Finset.univ.filter fun a => i a ∈ s).image i = s) := fun i hi => by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha,
        fun hy => (hi y hy).imp fun a e => ⟨(congrArg (· ∈ s) e).mpr hy, e⟩⟩
    by_cases hxr : x ∈ Set.range i₁
    · have he := himage i₁ (hclosed s hs x hx hxr)
      exact Or.inl ⟨_, (congrArg (· ∈ K.faces) he).mpr hs, he⟩
    refine Or.inr ?_
    have hall₂ : ∀ y ∈ s, y ∈ Set.range i₂ := fun y hy =>
      (hnr y).2 fun hyr => hxr (hclosed s hs y hy hyr x hx)
    -- a face off the part is a face of the first surface
    have hold₀ : s ∈ K₀.faces → ∃ b ∈ KS.faces, b.image i₂ = s := fun hs₀ => by
      rcases hU.cover s hs₀ with ⟨b, -, hb⟩ | h₂
      · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (hb.symm ▸ hx : x ∈ b.image i₁)
        exact absurd ⟨y, hy⟩ hxr
      · exact h₂
    apply hold₀
    rcases Nat.lt_or_ge s.card 3 with hc | hc
    · obtain ⟨d, hd⟩ : ∃ d : K₀.Dart, s ⊆ {d.1.1, d.1.2} := by
        by_cases hsx : ∃ y ∈ s, y ≠ x
        · obtain ⟨y, hy, hyx⟩ := hsx
          have he : s = {x, y} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
            (by rw [Finset.card_pair (Ne.symm hyx)]; omega)).symm
          rcases hkey ⟨(x, y), Ne.symm hyx, he ▸ hs⟩ with ⟨d₀, hd₀⟩ | hr
          · refine ⟨d₀, ?_⟩
            have h₁ : d₀.1.1 = x := congrArg (fun d : K.Dart => d.1.1) hd₀
            have h₂ : d₀.1.2 = y := congrArg (fun d : K.Dart => d.1.2) hd₀
            rw [he, h₁, h₂]
          · exact absurd hr.1 hxr
        · obtain ⟨d, hd⟩ := U.vert_surjective x
          refine ⟨d, fun y hy => ?_⟩
          rw [show y = x from not_not.1 fun e => hsx ⟨y, hy, e⟩]
          exact Finset.mem_insert.2 (Or.inl hd.symm)
      exact mem_faces_of_subset d.2.2 hd ⟨x, hx⟩
    · have hc' : s.card = 3 := le_antisymm (T.card_le_three s hs) hc
      let f := s.orderEmbOfFin hc'
      have he : ({f 0, f 1, f 2} : Finset (Fin n)) = s := by
        refine Eq.trans ?_ (Finset.image_orderEmbOfFin_univ s hc')
        rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
        simp only [Finset.image_insert, Finset.image_singleton, f]
      let t : K.OrdTriangle :=
        ⟨(f 0, f 1, f 2), f.strictMono (by decide), f.strictMono (by decide), he.symm ▸ hs⟩
      rcases h.triangle_cases t with ⟨t₀, ht₀⟩ | ⟨i, -, hi⟩
      · rw [← he]
        have h₀ := t₀.2.2.2
        rw [show t₀.1 = (f 0, f 1, f 2) from congrArg Subtype.val ht₀] at h₀
        exact h₀
      · have hd : T.base.1 (Sum.inl t) ∈ walk T.toMap (T.base.1 (Sum.inl t)) :=
          (mem_walk_base_iff T.toMap T.base.2 _ _).2 (T.base.2 _)
        rw [← hi] at hd
        obtain ⟨y, -, hy⟩ := List.mem_map.1 ((h.band.walk_eq i).symm ▸ hd :)
        have hm : (T.base.1 (Sum.inl (tri i))).1.1 ∈ s := by
          rw [hi, ← he]
          show ((t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 0)).1.1 ∈ _
          cases decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) <;>
            simp [OrdTriangle.side, Dart.swap, t]
        exact absurd (hclosed s hs _ hm (hy ▸ (hband y).1) x hx) hxr
  · refine ⟨Function.Injective.sumElim Subtype.val_injective
      (fun a b e => ?_) fun x e he => ?_, fun x => ?_⟩
    · exact Sum.inr_injective (hU.discs.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b)
        ((hj₂' a).symm.trans ((congrArg jD e).trans (hj₂' b))))
    · obtain ⟨e', he'⟩ := x.2
      exact Sum.inl_ne_inr (hU.discs.1 (a₁ := Sum.inl e') (a₂ := Sum.inr e)
        (he'.trans ((congrArg jD he).trans (hj₂' e))))
    · obtain ⟨e | e, he⟩ := hU.discs.2 (jD x)
      · exact ⟨Sum.inl ⟨x, e, he⟩, rfl⟩
      · exact ⟨Sum.inr e, h.disc_injective ((hj₂' e).trans he)⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- **A band between two stages inside the parts**, with its map. -/
theorem StageBand.exists_part {κ₀ : Type} {d : ι₀ → κ₀} {e : ι → κ₀} {left right : κ₀}
    {side : α → Fin n × Fin n} {cut : Fin n × Fin n}
    (A : StageBand Pl U T d e left right side cut) (hsp : Pl.spokes ≠ [])
    (hall : ∀ i, i ∈ Pl.faces) (hcov : ∀ x, ∃ i, x ∈ word i) (hw : ∀ i, word i ≠ [])
    (hd : Function.Injective d) (hU : IsDisjointUnion U U₁ S i₁ i₂ j₁ j₂)
    (hV : IsDisjointUnion T T₁ S i₁ i₂ j₁' j₂') (ha : d (j₁ a₁) = left) (hb : d (j₁ b₁) = right)
    (he₂ : e ∘ j₂' = d ∘ j₂) :
    ∃ (side₁ : α → Fin n₁ × Fin n₁) (cut₁ : Fin n₁ × Fin n₁)
      (A₁ : StageBand Pl U₁ T₁ (d ∘ j₁) (e ∘ j₁') left right side₁ cut₁),
      (∀ x, side x = Prod.map i₁ i₁ (side₁ x)) ∧ cut = Prod.map i₁ i₁ cut₁ ∧
        ∀ (Y : κ₀ → Center C) (π : Y right ⊗ Y left ⟶ 𝟙_ (Center C))
          (x : U₁.space k ((Y ∘ d) ∘ j₁)) (y : S.space k ((Y ∘ d) ∘ j₂)),
          A.map k r hsp Y π (hU.spaceUnion k (Y ∘ d) (x ⊗ₜ y)) =
            hV.spaceUnion k (Y ∘ e)
              (A₁.map k r hsp Y π x ⊗ₜ spaceCast k S (congrArg (Y ∘ ·) he₂).symm y) := by
  obtain ⟨a, b, jD, emb, tri, c, hcl, hfa, hfb, hjd, hside, hc⟩ := A
  obtain rfl : a = j₁ a₁ := hd (hfa.trans ha.symm)
  obtain rfl : b = j₁ b₁ := hd (hfb.trans hb.symm)
  obtain ⟨jD', emb', tri', c', h₁, hjD', hemb, hc'⟩ := hcl.exists_part hall hcov hw hU hV
    fun x => hd ((congrFun hjd (j₂' x)).trans (congrFun he₂ x))
  have hj₁ : (d ∘ j₁) ∘ jD' = e ∘ j₁' := funext fun x =>
    ((congrArg d (hjD' x)).symm.trans (congrFun hjd (j₁' x)))
  refine ⟨fun x => (emb' x).1, c'.1, ⟨a₁, b₁, jD', emb', tri', c', h₁, hfa, hfb, hj₁,
    fun _ => rfl, rfl⟩, fun x => (hside x).symm.trans (hemb x), hc.symm.trans hc',
    fun Y π x y => ?_⟩
  have key := StageBand.map_comp_spaceUnion k r
    (⟨a₁, b₁, jD', emb', tri', c', h₁, hfa, hfb, hj₁, fun _ => rfl, rfl⟩ :
      StageBand Pl U₁ T₁ (d ∘ j₁) (e ∘ j₁') left right (fun x => (emb' x).1) c'.1)
    ⟨j₁ a₁, j₁ b₁, jD, emb, tri, c, hcl, hfa, hfb, hjd, hside, hc⟩ hsp hall hcov hd hU hV (p := id)
    (g := d ∘ j₂) rfl rfl (fun z => (hside z).symm.trans (hemb z)) rfl rfl rfl he₂ Y π x y
  have hπ : castPairing (congrArg Y (rfl : id left = left)) (congrArg Y (rfl : id right = right))
      π = π := by simp [castPairing]
  rw [hπ] at key
  exact key

end TuraevViro.Excision

end
