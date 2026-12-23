import Canon.Models.CoherentNerve.Faces
import Canon.Models.CoherentNerve.OpenBoxHorn
import Canon.Models.CoherentNerve.Statement
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

universe v u

namespace Canon.Models.CoherentNerve

open CategoryTheory Simplicial SSet SimplicialCategory EnrichedCategory MonoidalCategory

/-- Pulling back along `δ j` the push-forward along `δ j` of a chain gives the chain back. -/
lemma faceNerve_push {N : ℕ} (j : Fin (N + 2)) {a' b' : Fin (N + 1)} {a b : Fin (N + 2)}
    (ha : j.succAbove a' = a) (hb : j.succAbove b' = b) {m : ℕ}
    (y : sHom (vx.{v} a') (vx b') _⦋m⦌) :
    (faceNerve j ha hb).app _ ((thickCast ha hb).app _ (((thickδ j).map (vx a') (vx b')).app _ y))
      = y := by
  subst ha hb
  refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
    (fun _ _ _ => pathHom_ext _ _)
  exact Set.preimage_image_eq _ (faceEmb j).injective

section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {n : ℕ} {i : Fin (n + 3)}
  (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
  (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj))) (o : Fin (n + 3) → C)
  (ho : ∀ (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)),
    (F j hj).obj (vx k) = o (j.succAbove k))
  (h0 : 0 < i) (hn : i < Fin.last (n + 2))

/-- The map of the filler on `Map(a, b)`, `(a, b) ≠ (0, n + 2)`: `hornMap` for `a ≤ b`, the map
out of the empty `Map(a, b)` for `b < a`. -/
noncomputable def joinMap (a b : Fin (n + 3)) (h : ¬ (a = 0 ∧ b = Fin.last (n + 2))) :
    sHom (thickVertex.{v} a) (thickVertex b) ⟶ sHom (o a) (o b) :=
  if hab : a ≤ b then hornMap F o ho h0 hn a b hab h else emptyMap hab _

/-- For `a ≤ b`, `joinMap` is `hornMap`. -/
lemma joinMap_of_le {a b : Fin (n + 3)} (hab : a ≤ b) (h : ¬ (a = 0 ∧ b = Fin.last (n + 2))) :
    joinMap F o ho h0 hn a b h = hornMap F o ho h0 hn a b hab h :=
  dif_pos hab

include hF in
/-- `joinMap` respects composition for `a ≤ b ≤ c`, `(a, c) ≠ (0, n + 2)`. -/
lemma joinMap_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : ¬ (a = 0 ∧ b = Fin.last (n + 2))) (h₂ : ¬ (b = 0 ∧ c = Fin.last (n + 2)))
    (h₃ : ¬ (a = 0 ∧ c = Fin.last (n + 2))) :
    eComp SSet (thickVertex.{v} a) (thickVertex b) (thickVertex c) ≫ joinMap F o ho h0 hn a c h₃ =
      (joinMap F o ho h0 hn a b h₁ ⊗ₘ joinMap F o ho h0 hn b c h₂) ≫
        eComp SSet (o a) (o b) (o c) := by
  rw [joinMap_of_le F o ho h0 hn (hab.trans hbc), joinMap_of_le F o ho h0 hn hab,
    joinMap_of_le F o ho h0 hn hbc]
  exact hornMap_comp F hF o ho h0 hn a b c hab hbc h₃

include hF in
/-- `joinMap` agrees with every face `j ≠ i` of the horn on the chains that miss `j`, also for
`a < j < b`: such chains lie in the image of `δ j`, where `hornMap_spec` applies. -/
lemma mapsOfFaces_joinMap : MapsOfFaces F o ho (joinMap F o ho h0 hn) := by
  intro j hj a' b' a b ha hb h m x hx
  subst ha hb
  have hab : j.succAbove a' ≤ j.succAbove b' := le_of_simplex x
  rw [joinMap_of_le F o ho h0 hn hab]
  have hs := congrArg (fun φ => φ.app _ ((faceNerve j rfl rfl).app _ x))
    (hornMap_spec F o ho hF h0 hn j hj a' b' hab h)
  have hp := push_faceNerve j (a' := a') (b' := b') rfl rfl x hx
  conv_lhs => rw [← hp]
  exact hs

/-- The data `HornMaps F` (`OpenBoxHorn.lean`) from `hornMap`. -/
noncomputable def joinHornMaps : HornMaps F where
  obj := o
  obj_eq := ho
  map := joinMap F o ho h0 hn
  map_comp := joinMap_comp F hF o ho h0 hn
  map_eq := mapsOfFaces_joinMap F hF o ho h0 hn

/-- The map on the open box glued from `joinHornMaps`. -/
noncomputable abbrev joinBox :
    (thickeningOpenBox.{v} i h0 hn : SSet.{v}) ⟶ sHom (o 0) (o (Fin.last (n + 2))) :=
  (joinHornMaps F hF o ho h0 hn).openBoxMap hF h0 hn

/-- On the face `{b ∈ S}` of the open box, the glued map is composition of `hornMap`s. -/
theorem boxCompSpec_join : BoxCompSpec F o ho h0 hn (joinBox F hF o ho h0 hn) := by
  intro b hb0 hbn ψ hψ
  ext ⟨d⟩ y
  induction d using SimplexCategory.rec with | _ m => ?_
  have hz := mem_pathsThrough_eComp y
  have hy : ψ.app _ y = ⟨_, boxFace_le i h0 hn (.inr ⟨b, hb0, hbn⟩) _ hz⟩ :=
    Subtype.ext (congrArg (fun φ => φ.app _ y) hψ)
  have h := congrArg (fun φ => φ.app (Opposite.op ⦋m⦌) ⟨_, hz⟩)
    (((joinHornMaps F hF o ho h0 hn).boxData hF).homOfLE_openBoxMap h0 hn
      (.inr ⟨b, hb0, hbn⟩))
  change (joinBox F hF o ho h0 hn).app _ (ψ.app _ y) = _
  rw [hy]
  refine h.trans ?_
  rw [← joinMap_of_le F o ho h0 hn (Fin.zero_le b),
    ← joinMap_of_le F o ho h0 hn (Fin.le_last b)]
  exact congrArg (fun w => (eComp SSet _ _ _).app _ ((joinMap F o ho h0 hn 0 b _ ⊗ₘ
    joinMap F o ho h0 hn b (Fin.last (n + 2)) _).app _ w)) (splitAt_app_eComp y)

/-- On the face `{j ∉ S}` of the open box (`j ≠ i`), the glued map is that of `F j`. -/
theorem boxFaceSpec_join : BoxFaceSpec F o ho h0 hn (joinBox F hF o ho h0 hn) := by
  intro j hj h₀ hₗ φ hφ
  have hj0 : 0 < j := by
    refine Fin.pos_iff_ne_zero.2 fun h => ?_
    subst h
    simp at h₀
  have hjn : j < Fin.last (n + 2) := by
    refine Fin.lt_last_iff_ne_last.2 fun h => ?_
    subst h
    simp at hₗ
  ext ⟨d⟩ y
  induction d using SimplexCategory.rec with | _ m => ?_
  have hz : (thickCast h₀ hₗ).app _
      (((thickδ j).map (vx.{v} (0 : Fin (n + 2))) (vx (Fin.last (n + 1)))).app _ y) ∈
        (faceOut j).obj _ := by
    intro hmem
    obtain ⟨t, -, ht⟩ := Eq.mp (congrArg (ULift.up j ∈ ·) (thickCast_app_I h₀ hₗ
      (((thickδ j).map (vx.{v} (0 : Fin (n + 2))) (vx (Fin.last (n + 1)))).app _ y)
        (Fin.last m))) hmem
    exact Fin.succAbove_ne j t.down (congrArg ULift.down ht)
  have hy : φ.app _ y = ⟨_, boxFace_le i h0 hn (.inl ⟨j, hj, hj0, hjn⟩) _ hz⟩ :=
    Subtype.ext (congrArg (fun ψ => ψ.app _ y) hφ)
  have h := congrArg (fun ψ => ψ.app (Opposite.op ⦋m⦌) ⟨_, hz⟩)
    (((joinHornMaps F hF o ho h0 hn).boxData hF).homOfLE_openBoxMap h0 hn
      (.inl ⟨j, hj, hj0, hjn⟩))
  change (joinBox F hF o ho h0 hn).app _ (φ.app _ y) = _
  rw [hy]
  refine h.trans ?_
  change (sHomCast _ _).app _ (((F j hj).map _ _).app _ ((faceNerve j _ _).app _
    ((thickCast h₀ hₗ).app _
      (((thickδ j).map (vx.{v} (0 : Fin (n + 2))) (vx (Fin.last (n + 1)))).app _ y)))) = _
  rw [faceNerve_push]
  rfl

end

/-- HTT 1.1.5.10 for the inner horn `Λ[n + 2, i]`: if the mapping spaces of `C` are Kan
complexes, every compatible family of simplicial functors on the faces `j ≠ i` is the family
of faces of one simplicial functor on the thickening of `[n + 2]`. -/
theorem facesExtend (C : Type u) [Category.{v} C] [SimplicialCategory C]
    (hC : ∀ X Y : C, KanComplex (sHom X Y)) (n : ℕ) (i : Fin (n + 3)) (h0 : 0 < i)
    (hn : i < Fin.last (n + 2)) : FacesExtend C n i :=
  facesExtend_of_box C hC n i h0 hn fun F hF o ho =>
    ⟨joinBox F hF o ho h0 hn, boxCompSpec_join F hF o ho h0 hn,
      boxFaceSpec_join F hF o ho h0 hn⟩

/-- HTT Proposition 1.1.5.10 (Cordier–Porter): the simplicial nerve of a simplicial category
whose mapping spaces are Kan complexes is a quasi-category. -/
theorem cordierPorter : CordierPorter.{v, u} := by
  intro C _ _ hC
  exact quasicategory_of_facesExtend C fun n i h0 hn => facesExtend C hC n i h0 hn

/-- HTT 1.1.5.10 for the simplicial category of Kan complexes (HTT 1.2.16.1's `S`): its
simplicial nerve is a quasi-category. This nerve is the library's `SSet.kanComplexNerve`. -/
theorem quasicategory_kanComplexNerve :
    (SimplicialNerve (ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y)
      ).Quasicategory :=
  cordierPorter.{u, u + 1} _ fun _ Y => by
    have := Y.property
    show KanComplex ((ihom _).obj Y.obj)
    infer_instance

end Canon.Models.CoherentNerve
