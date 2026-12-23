/-
Two bands of a surface attached in either order.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandValue

/-!
# Two bands in either order

Two bands between four discs of a surface are attached one after the other in either order, with
the same surface at the end, when the sides of the two bands and of the surface agree there.

## Main definitions

* `TuraevViro.Excision.IsBandPair`: the agreement of the two orders.

## Main results

* `TuraevViro.Excision.IsBandPair.keep_cell`, `TuraevViro.Excision.IsBandPair.keep_keep`: the
  2-cells agree.
* `TuraevViro.Excision.IsBandPair.side_eq`: the sides of a tube agree.
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open ShortProofs.TuraevViroExtended

variable {n₀ n₁ n₂ n : ℕ} {ι₀ ι₁ ι₂ ι α β J I : Type}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {U : DiscClosure K₀ P₀ v₀} {T₁ : DiscClosure K₁ P₁ v₁} {T₂ : DiscClosure K₂ P₂ v₂}
  {T : DiscClosure K P v}

/-- Joining the discs of `A` and then those of `B` is joining those of `B` and then those of `A`:
the discs correspond, and so do the sides of the bands and of the surface at the end. -/
structure IsBandPair (a b c d : ι₀) (c' d' : ι₁) (a' b' : ι₂) (jA : ι₁ → ι₀) (jB : ι₂ → ι₀)
    (jA' : ι → ι₂) (jB' : ι → ι₁) (embA : α → K₁.Dart) (embB : β → K₂.Dart)
    (embA' : α → K.Dart) (embB' : β → K.Dart) (ιA : K₀.Dart ⊕ Bool → K₁.Dart)
    (ιB : K₀.Dart ⊕ Bool → K₂.Dart) (ιA' : K₂.Dart ⊕ Bool → K.Dart)
    (ιB' : K₁.Dart ⊕ Bool → K.Dart) : Prop where
  left_first : jB a' = a
  right_first : jB b' = b
  left_second : jA c' = c
  right_second : jA d' = d
  discs : jA ∘ jB' = jB ∘ jA'
  band_first : ∀ x, ιB' (Sum.inl (embA x)) = embA' x
  band_second : ∀ x, ιA' (Sum.inl (embB x)) = embB' x
  old : ∀ z, ιB' (Sum.inl (ιA (Sum.inl z))) = ιA' (Sum.inl (ιB (Sum.inl z)))

variable {a b c d : ι₀} {c' d' : ι₁} {a' b' : ι₂} {jA : ι₁ → ι₀} {jB : ι₂ → ι₀} {jA' : ι → ι₂}
  {jB' : ι → ι₁} {embA : α → K₁.Dart} {embB : β → K₂.Dart} {embA' : α → K.Dart}
  {embB' : β → K.Dart} {ιA : K₀.Dart ⊕ Bool → K₁.Dart} {ιB : K₀.Dart ⊕ Bool → K₂.Dart}
  {ιA' : K₂.Dart ⊕ Bool → K.Dart} {ιB' : K₁.Dart ⊕ Bool → K.Dart}

/-- The two orders play the same role. -/
theorem IsBandPair.symm
    (h : IsBandPair a b c d c' d' a' b' jA jB jA' jB' embA embB embA' embB' ιA ιB ιA' ιB') :
    IsBandPair c d a b a' b' c' d' jB jA jB' jA' embB embA embB' embA' ιB ιA ιB' ιA' :=
  ⟨h.left_second, h.right_second, h.left_first, h.right_first, h.discs.symm, h.band_second,
    h.band_first, fun z => (h.old z).symm⟩

variable {wordA : J → List α} {LA : List α} {PA : MergePlan wordA LA} {wordB : I → List β}
  {LB : List β} {PB : MergePlan wordB LB} {cellA : J → K₁.OrdTriangle}
  {cellB : I → K₂.OrdTriangle} {cellA' : J → K.OrdTriangle} {cellB' : I → K.OrdTriangle}
  {keepA : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K₁.OrdTriangle ⊕ ι₁}
  {keepB : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr d} → K₂.OrdTriangle ⊕ ι₂}
  {keepA' : {f : K₂.OrdTriangle ⊕ ι₂ // f ≠ Sum.inr b'} → K.OrdTriangle ⊕ ι}
  {keepB' : {f : K₁.OrdTriangle ⊕ ι₁ // f ≠ Sum.inr d'} → K.OrdTriangle ⊕ ι}
  {emA : K₀.OrdEdge ⊕ PUnit.{1} → K₁.OrdEdge} {emB : K₀.OrdEdge ⊕ PUnit.{1} → K₂.OrdEdge}
  {emA' : K₂.OrdEdge ⊕ PUnit.{1} → K.OrdEdge} {emB' : K₁.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}
  (h : IsBandPair a b c d c' d' a' b' jA jB jA' jB' embA embB embA' embB' ιA ιB ιA' ιB')
  (hA : IsBandGluing PA U T₁ a b jA embA cellA ιA keepA emA)
  (hB : IsBandGluing PB U T₂ c d jB embB cellB ιB keepB emB)
  (hA' : IsBandGluing PA T₂ T a' b' jA' embA' cellA' ιA' keepA' emA')
  (hB' : IsBandGluing PB T₁ T c' d' jB' embB' cellB' ιB' keepB' emB')

include hB in
/-- A disc left by a band keeps its sides. -/
theorem IsBandGluing.walk_keep_disc (e : ι₂) :
    (walk U.toMap (U.base.1 (Sum.inr (jB e)))).map (fun z => ιB (Sum.inl z)) =
      walk T₂.toMap (T₂.base.1 (Sum.inr e)) := by
  rw [hB.walk_keep ⟨Sum.inr (jB e), fun he => (hB.disc_ne e).2 (Sum.inr_injective he)⟩
    fun he => (hB.disc_ne e).1 (Sum.inr_injective he), hB.keep_disc]

include hB in
/-- A disc left by a band keeps its legs. -/
theorem IsBandGluing.map_leg {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (l : K₀.OrdEdge → C) (l₂ : K₂.OrdEdge → C)
    (hl : ∀ z, l₂ (T₂.toMap.edge (ιB (Sum.inl z))) = l (U.toMap.edge z)) (e : ι₂) :
    (walk U.toMap (U.base.1 (Sum.inr (jB e)))).map (leg U.toMap U.orientation l) =
      (walk T₂.toMap (T₂.base.1 (Sum.inr e))).map (leg T₂.toMap T₂.orientation l₂) := by
  rw [← hB.walk_keep_disc, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply, leg, hB.orientation_inl, hl]

namespace IsBandPair

include h hA hB hA' in
/-- The sides of the tube between the discs of the first band agree. -/
theorem side_eq {z : K₀.Dart ⊕ Bool}
    (hz : z ∈ walk (tubeMap U.toMap U.base hA.ne)
      ((tubeBase U.toMap U.base hA.ne).1 ⟨Sum.inr a, hA.ne⟩)) :
    ιA' (Sum.map (fun z => ιB (Sum.inl z)) id z) = ιB' (Sum.inl (ιA z)) := by
  have hwalk : (walk (tubeMap U.toMap U.base hA.ne)
      ((tubeBase U.toMap U.base hA.ne).1 ⟨Sum.inr a, hA.ne⟩)).map
        (Sum.map (fun z => ιB (Sum.inl z)) id) =
      walk (tubeMap T₂.toMap T₂.base hA'.ne)
        ((tubeBase T₂.toMap T₂.base hA'.ne).1 ⟨Sum.inr a', hA'.ne⟩) := by
    show (walk _ (Sum.inl (U.base.1 (Sum.inr a)))).map _ =
      walk _ (Sum.inl (T₂.base.1 (Sum.inr a')))
    rw [walk_tubeMap, walk_tubeMap, ← hB.walk_keep_disc, ← hB.walk_keep_disc, h.left_first,
      h.right_first]
    simp [List.map_map, Function.comp_def]
  have h₁ := hA'.isMerged.walk_merged
  rw [← hwalk, List.map_map] at h₁
  have h₂ : ((walk (tubeMap U.toMap U.base hA.ne)
      ((tubeBase U.toMap U.base hA.ne).1 ⟨Sum.inr a, hA.ne⟩)).map fun z =>
        ιB' (Sum.inl (ιA z))) = LA.map embA' := by
    rw [show LA.map embA' = (LA.map embA).map (fun z => ιB' (Sum.inl z)) from by
      simp [List.map_map, Function.comp_def, h.band_first], ← hA.isMerged.walk_merged,
      List.map_map]
    rfl
  exact List.map_inj_left.1 (h₁.trans h₂.symm) z hz

include h hA hB hA' in
/-- The colours of the sides of the first band agree in the two orders. -/
theorem colours_eq {S : Type*} (l : K₀.OrdEdge → S) (l₂ : K₂.OrdEdge → S)
    (hl : ∀ z, l₂ (T₂.toMap.edge (ιB (Sum.inl z))) = l (U.toMap.edge z)) (κ : S) (μ : α → S)
    (hμ : ∀ z x, x ∈ LA → ιA z = embA x →
      μ x = Sum.elim l (fun _ => κ) ((tubeMap U.toMap U.base hA.ne).edge z))
    (z : K₂.Dart ⊕ Bool) (x : α) (hx : x ∈ LA) (hz : ιA' z = embA' x) :
    μ x = Sum.elim l₂ (fun _ => κ) ((tubeMap T₂.toMap T₂.base hA'.ne).edge z) := by
  obtain ⟨w, hw, hw'⟩ := hA.isMerged.exists_side hx
  obtain rfl : z = Sum.map (fun z => ιB (Sum.inl z)) id w := hA'.isMerged.injective
    (by rw [hz, h.side_eq hA hB hA' hw, hw', h.band_first])
  rw [hμ w x hx hw']
  rcases w with q | q
  · exact (hl q).symm
  · rfl

include h hB' in
/-- The sides of the first band keep their orientations. -/
theorem orientation_band (x : α) :
    T.orientation.1 (embA' x) = T₁.orientation.1 (embA x) := by
  rw [← h.band_first, hB'.orientation_inl]

include h hA hA' hB' in
/-- The triangles of the first band agree. -/
theorem keep_cell (i : J) :
    keepB' ⟨Sum.inl (cellA i), Sum.inl_ne_inr⟩ = Sum.inl (cellA' i) := by
  obtain ⟨x, hx, he⟩ := List.mem_map.1 ((hA.isBand.walk_eq i).symm ▸
    (mem_walk_base_iff T₁.toMap T₁.base.2 _ _).2 (T₁.base.2 (Sum.inl (cellA i))) :
    T₁.base.1 (Sum.inl (cellA i)) ∈ (wordA i).map embA)
  have hf : T₁.toMap.face (embA x) = Sum.inl (cellA i) := hA.face_emb hx
  have := hB'.face_inl (d := embA x) (by rw [hf]; exact Sum.inl_ne_inr)
    (by rw [hf]; exact Sum.inl_ne_inr)
  rw [h.band_first, hA'.face_emb hx] at this
  exact (this.trans (congrArg keepB' (Subtype.ext hf))).symm

include h hA hB hA' hB' in
/-- The 2-cells off both bands agree. -/
theorem keep_keep {g : K₀.OrdTriangle ⊕ ι₀} (ha : g ≠ Sum.inr a) (hb : g ≠ Sum.inr b)
    (hc : g ≠ Sum.inr c) (hd : g ≠ Sum.inr d) :
    ∃ (h₁ : keepA ⟨g, hb⟩ ≠ Sum.inr d') (h₂ : keepB ⟨g, hd⟩ ≠ Sum.inr b'),
      keepA ⟨g, hb⟩ ≠ Sum.inr c' ∧ keepB ⟨g, hd⟩ ≠ Sum.inr a' ∧
        keepB' ⟨_, h₁⟩ = keepA' ⟨_, h₂⟩ := by
  have key₁ : ∀ e : ι₁, g ≠ Sum.inr (jA e) → keepA ⟨g, hb⟩ ≠ Sum.inr e := fun e hne he => by
    have := hA.isMerged.keep_injective (f := ⟨g, hb⟩) (fun he => ha (congrArg Subtype.val he))
      (g := ⟨Sum.inr (jA e), fun he => (hA.disc_ne e).2 (Sum.inr_injective he)⟩)
      (fun he => (hA.disc_ne e).1 (Sum.inr_injective (congrArg Subtype.val he)))
      (he.trans (hA.keep_disc e).symm)
    exact hne (congrArg Subtype.val this)
  have key₂ : ∀ e : ι₂, g ≠ Sum.inr (jB e) → keepB ⟨g, hd⟩ ≠ Sum.inr e := fun e hne he => by
    have := hB.isMerged.keep_injective (f := ⟨g, hd⟩) (fun he => hc (congrArg Subtype.val he))
      (g := ⟨Sum.inr (jB e), fun he => (hB.disc_ne e).2 (Sum.inr_injective he)⟩)
      (fun he => (hB.disc_ne e).1 (Sum.inr_injective (congrArg Subtype.val he)))
      (he.trans (hB.keep_disc e).symm)
    exact hne (congrArg Subtype.val this)
  have hc₁ := key₁ c' (h.left_second.symm ▸ hc)
  have hd₁ := key₁ d' (h.right_second.symm ▸ hd)
  have ha₂ := key₂ a' (h.left_first.symm ▸ ha)
  have hb₂ := key₂ b' (h.right_first.symm ▸ hb)
  refine ⟨hd₁, hb₂, hc₁, ha₂, ?_⟩
  obtain ⟨z, rfl⟩ := U.toMap.face_surjective g
  have f₁ := hA.face_inl ha hb
  have f₂ := hB.face_inl hc hd
  have e₁ := hB'.face_inl (d := ιA (Sum.inl z)) (by rw [f₁]; exact hc₁) (by rw [f₁]; exact hd₁)
  have e₂ := hA'.face_inl (d := ιB (Sum.inl z)) (by rw [f₂]; exact ha₂) (by rw [f₂]; exact hb₂)
  rw [h.old] at e₁
  exact ((congrArg keepB' (Subtype.ext f₁.symm)).trans (e₁.symm.trans e₂)).trans
    (congrArg keepA' (Subtype.ext f₂))

end IsBandPair

end TuraevViro.Excision
