/-
A band beside a part of the surface that it does not touch.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandWords
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelUnion

/-!
# A band beside a bystander

A band between two discs of one part of a disjoint union gives the disjoint union of the banded
part and the other one.

## Main definitions

* `TuraevViro.Excision.IsBandBeside`: the band of the union is that of the part.

## Main results

* `TuraevViro.Excision.IsBandBeside.side_eq`: the sides of the tube agree.
* `TuraevViro.Excision.IsBandBeside.keep_part`,
  `TuraevViro.Excision.IsBandBeside.keep_bystander`: the 2-cells agree.
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open ShortProofs.TuraevViroExtended
open ShortProofs.TuraevViro (IsDisjointUnion IsPart CellEmbedding)

variable {n₀ n₁ m n n' : ℕ} {ι₀ ι₁ ιS ι ι' α J : Type}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {KS : PreAbstractSimplicialComplex (Fin m)} {PS : Set (Fin 3 → Fin m)} {vS : ιS → Fin m}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {U : DiscClosure K₀ P₀ v₀} {U₁ : DiscClosure K₁ P₁ v₁} {S : DiscClosure KS PS vS}
  {T : DiscClosure K P v} {T₁ : DiscClosure K' P' v'}
  {i₁ : Fin n₁ → Fin n₀} {i₂ : Fin m → Fin n₀} {j₁ : ι₁ → ι₀} {j₂ : ιS → ι₀}
  {i₁' : Fin n' → Fin n} {i₂' : Fin m → Fin n} {j₁' : ι' → ι} {j₂' : ιS → ι}

/-- A band of `T` between discs of the part `U₁` of `U` is the band of `T₁`, and the part `S`
is a bystander: `T` is the union of `T₁` and `S`, and sides and discs correspond. -/
structure IsBandBeside (hU : IsDisjointUnion U U₁ S i₁ i₂ j₁ j₂)
    (hV : IsDisjointUnion T T₁ S i₁' i₂' j₁' j₂') (jb : ι → ι₀) (j : ι' → ι₁)
    (emb' : α → K.Dart) (emb : α → K'.Dart) (ιD' : K₀.Dart ⊕ Bool → K.Dart)
    (ιD : K₁.Dart ⊕ Bool → K'.Dart) : Prop where
  band : ∀ x, emb' x = hV.left.mapDart (emb x)
  old : ∀ z, ιD' (Sum.inl (hU.left.mapDart z)) = hV.left.mapDart (ιD (Sum.inl z))
  bystander : ∀ z, ιD' (Sum.inl (hU.right.mapDart z)) = hV.right.mapDart z
  discs_part : ∀ e, jb (j₁' e) = j₁ (j e)
  discs_bystander : ∀ e, jb (j₂' e) = j₂ e

variable {hU : IsDisjointUnion U U₁ S i₁ i₂ j₁ j₂} {hV : IsDisjointUnion T T₁ S i₁' i₂' j₁' j₂'}
  {jb : ι → ι₀} {j : ι' → ι₁} {emb' : α → K.Dart} {emb : α → K'.Dart}
  {ιD' : K₀.Dart ⊕ Bool → K.Dart} {ιD : K₁.Dart ⊕ Bool → K'.Dart} {word : J → List α}
  {L : List α} {Pl : MergePlan word L} {a b : ι₁} {cell : J → K'.OrdTriangle}
  {cell' : J → K.OrdTriangle}
  {keep : {f : K₁.OrdTriangle ⊕ ι₁ // f ≠ Sum.inr b} → K'.OrdTriangle ⊕ ι'}
  {keep' : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr (j₁ b)} → K.OrdTriangle ⊕ ι}
  {em : K₁.OrdEdge ⊕ PUnit.{1} → K'.OrdEdge} {em' : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}
  (h : IsBandBeside hU hV jb j emb' emb ιD' ιD)
  (hs : IsBandGluing Pl U₁ T₁ a b j emb cell ιD keep em)
  (hb : IsBandGluing Pl U T (j₁ a) (j₁ b) jb emb' cell' ιD' keep' em')

namespace IsBandBeside

include h hs hb in
/-- The sides of the tube agree. -/
theorem side_eq {z : K₁.Dart ⊕ Bool}
    (hz : z ∈ walk (tubeMap U₁.toMap U₁.base hs.ne)
      ((tubeBase U₁.toMap U₁.base hs.ne).1 ⟨Sum.inr a, hs.ne⟩)) :
    ιD' (Sum.map hU.left.mapDart id z) = hV.left.mapDart (ιD z) := by
  have hdisc : ∀ e : ι₁, (walk U₁.toMap (U₁.base.1 (Sum.inr e))).map hU.left.mapDart =
      walk U.toMap (U.base.1 (Sum.inr (j₁ e))) :=
    fun e => hU.left.embedding.walk_map (Sum.inr e)
  have hwalk : (walk (tubeMap U₁.toMap U₁.base hs.ne)
      ((tubeBase U₁.toMap U₁.base hs.ne).1 ⟨Sum.inr a, hs.ne⟩)).map
        (Sum.map hU.left.mapDart id) =
      walk (tubeMap U.toMap U.base hb.ne)
        ((tubeBase U.toMap U.base hb.ne).1 ⟨Sum.inr (j₁ a), hb.ne⟩) := by
    show (walk _ (Sum.inl (U₁.base.1 (Sum.inr a)))).map _ =
      walk _ (Sum.inl (U.base.1 (Sum.inr (j₁ a))))
    rw [walk_tubeMap, walk_tubeMap, ← hdisc, ← hdisc]
    simp [List.map_map, Function.comp_def]
  have h₁ := hb.isMerged.walk_merged
  rw [← hwalk, List.map_map] at h₁
  have h₂ : ((walk (tubeMap U₁.toMap U₁.base hs.ne)
      ((tubeBase U₁.toMap U₁.base hs.ne).1 ⟨Sum.inr a, hs.ne⟩)).map fun z =>
        hV.left.mapDart (ιD z)) = L.map emb' := by
    rw [show L.map emb' = (L.map emb).map hV.left.mapDart from by
      simp [List.map_map, Function.comp_def, h.band], ← hs.isMerged.walk_merged, List.map_map]
    rfl
  exact List.map_inj_left.1 (h₁.trans h₂.symm) z hz

include h hs hb in
/-- The triangles of the band agree. -/
theorem mapTriangle_cell (i : J) : hV.left.mapTriangle (cell i) = cell' i := by
  obtain ⟨x, hx, he⟩ := List.mem_map.1 ((hs.isBand.walk_eq i).symm ▸
    (mem_walk_base_iff T₁.toMap T₁.base.2 _ _).2 (T₁.base.2 (Sum.inl (cell i))) :
    T₁.base.1 (Sum.inl (cell i)) ∈ (word i).map emb)
  have := hb.face_emb hx
  rw [h.band, show T.toMap.face (hV.left.mapDart (emb x)) = _ from
    CellRelabel.part_face_dart (base := T.base) (base₁ := T₁.base) hV.left.embedding (emb x),
    hs.face_emb hx] at this
  exact Sum.inl.inj this

include h hs hb in
/-- The 2-cells of the part off the band agree. -/
theorem keep_part (f : {f : K₁.OrdTriangle ⊕ ι₁ // f ≠ Sum.inr b}) (hf : f.1 ≠ Sum.inr a) :
    ∃ h₁ : hU.left.embedding.face f.1 ≠ Sum.inr (j₁ b),
      hU.left.embedding.face f.1 ≠ Sum.inr (j₁ a) ∧
        keep' ⟨_, h₁⟩ = hV.left.embedding.face (keep f) := by
  have hinj : Function.Injective hU.left.embedding.face := fun x y e =>
    Sum.inl_injective (hU.isUnion_embedding.face.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) e)
  refine ⟨fun e => f.2 (hinj e), fun e => hf (hinj e), ?_⟩
  obtain ⟨f, hfb⟩ := f
  obtain ⟨z, rfl⟩ := U₁.toMap.face_surjective f
  have hface : U.toMap.face (hU.left.mapDart z) = hU.left.embedding.face (U₁.toMap.face z) :=
    CellRelabel.part_face_dart (base := U.base) (base₁ := U₁.base) hU.left.embedding z
  have h₁ := hb.face_inl (d := hU.left.mapDart z) (by rw [hface]; exact fun e => hf (hinj e))
    (by rw [hface]; exact fun e => hfb (hinj e))
  rw [h.old, show T.toMap.face (hV.left.mapDart (ιD (Sum.inl z))) = _ from
    CellRelabel.part_face_dart (base := T.base) (base₁ := T₁.base) hV.left.embedding _,
    hs.face_inl hf hfb] at h₁
  exact ((congrArg keep' (Subtype.ext hface.symm)).trans h₁.symm)

include h hb in
/-- The 2-cells of the bystander agree. -/
theorem keep_bystander (f : KS.OrdTriangle ⊕ ιS) :
    ∃ h₁ : hU.right.embedding.face f ≠ Sum.inr (j₁ b),
      hU.right.embedding.face f ≠ Sum.inr (j₁ a) ∧
        keep' ⟨_, h₁⟩ = hV.right.embedding.face f := by
  have hne : ∀ e : ι₁, hU.right.embedding.face f ≠ Sum.inr (j₁ e) := fun e he =>
    Sum.inl_ne_inr (hU.isUnion_embedding.face.1 (a₁ := Sum.inl (Sum.inr e)) (a₂ := Sum.inr f)
      he.symm)
  refine ⟨hne b, hne a, ?_⟩
  obtain ⟨z, rfl⟩ := S.toMap.face_surjective f
  have hface : U.toMap.face (hU.right.mapDart z) = hU.right.embedding.face (S.toMap.face z) :=
    CellRelabel.part_face_dart (base := U.base) (base₁ := S.base) hU.right.embedding z
  have h₁ := hb.face_inl (d := hU.right.mapDart z) (by rw [hface]; exact hne a)
    (by rw [hface]; exact hne b)
  rw [h.bystander, show T.toMap.face (hV.right.mapDart z) = _ from
    CellRelabel.part_face_dart (base := T.base) (base₁ := S.base) hV.right.embedding z] at h₁
  exact ((congrArg keep' (Subtype.ext hface.symm)).trans h₁.symm)

end IsBandBeside

end TuraevViro.Excision
