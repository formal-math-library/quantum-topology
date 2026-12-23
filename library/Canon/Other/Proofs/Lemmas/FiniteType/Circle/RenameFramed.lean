import Canon.Other.Proofs.FiniteType.LinkDeframing
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.Rename

/-!
# Renaming the circles of framed diagrams

A bijection of the names of the circles acts on framed diagram spaces; it commutes with forgetting
the framing, with the connected sum at a component and with the deframing.

## Main definitions

* `Canon.FiniteType.FramedChordSpace.mapCircles`: the induced isomorphism of framed diagram spaces.
-/

noncomputable section

namespace Canon.FiniteType

open ChordWord

variable {n n' m : ℕ} {R : Type*} [CommRing R]

namespace FramedChordSpace

variable (R) in
/-- Renaming respects the four-term relations. -/
lemma satisfiesFourTerm_mapCircles (e : Fin n ≃ Fin n') :
    SatisfiesFourTerm fun D : ChordDiagram (Skeleton.circles n) m =>
      ofDiagram R (D.mapCircles e) := fun T => by
  have h := satisfiesFourTerm_ofDiagram R (T.mapCircles e)
  rw [(T.mapCircles e).sum_fixedEnds _ (fun v => classOf R m v)
    fun w => classOf_word_fin w] at h
  rw [T.sum_fixedEnds (fun D => ofDiagram R (D.mapCircles e))
    (fun v => classOf R m fun c => v ((circlesCongr e).symm c))
    fun w => (classOf_word_fin (w.mapCircles e)).trans
      (congrArg _ (ChordDiagram.mapCircles_mk e w).symm)]
  refine Eq.trans (Fintype.sum_equiv (circlesCongr e) _ _ fun c => ?_) h
  simp only [FourTermData.mapCircles, Equiv.symm_apply_apply]
  refine congrArg _ (funext fun l => ?_)
  exact congrArg (classOf R m)
    (Function.update_comp_equiv T.word (circlesCongr e).symm c l)

variable (R) in
/-- The linear map renaming the circles. -/
def mapCirclesHom (e : Fin n ≃ Fin n') :
    FramedChordSpace R (Skeleton.circles n) m →ₗ[R] FramedChordSpace R (Skeleton.circles n') m :=
  lift (fun D => ofDiagram R (D.mapCircles e)) (satisfiesFourTerm_mapCircles R e)

/-- Renaming the circles along a bijection, on framed diagrams modulo the four-term relations. -/
def mapCircles (e : Fin n ≃ Fin n') :
    FramedChordSpace R (Skeleton.circles n) m ≃ₗ[R] FramedChordSpace R (Skeleton.circles n') m :=
  LinearEquiv.ofLinearMap (mapCirclesHom R e) (mapCirclesHom R e.symm)
    (linearMap_ext fun D => by
      simpa [mapCirclesHom] using congrArg (ofDiagram R) (D.mapCircles_symm e.symm))
    (linearMap_ext fun D => by simp [mapCirclesHom, D.mapCircles_symm e])

/-- The class of a diagram goes to the class of the renamed diagram. -/
@[simp] lemma mapCircles_ofDiagram (e : Fin n ≃ Fin n')
    (D : ChordDiagram (Skeleton.circles n) m) :
    mapCircles e (ofDiagram R D) = ofDiagram R (D.mapCircles e) := by
  simp [mapCircles, mapCirclesHom]

/-- The class of a word goes to the class of the renamed word. -/
lemma mapCircles_classOf (e : Fin n ≃ Fin n') {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = m) {w : (Skeleton.circles n).Component → List α}
    (hw : ∀ a, ∑ c, (w c).count a = 2) :
    mapCircles e (classOf R m w) = classOf R m fun c => w ((circlesCongr e).symm c) := by
  let u : ChordWord (Skeleton.circles n) α := ⟨w, hw⟩
  rw [show (fun c => w ((circlesCongr e).symm c)) = (u.mapCircles e).word from rfl,
    classOf_word (u.mapCircles e) hα, show w = u.word from rfl, classOf_word u hα,
    mapCircles_ofDiagram]
  rfl

/-- Renaming commutes with the connected sum at a component. -/
theorem mapCircles_connectSumAt (e : Fin n ≃ Fin n') (c : (Skeleton.circles n).Component)
    {i j : ℕ} (h : i + j = m) (a : FramedChordSpace R (Skeleton.circles n) i)
    (b : FramedChordSpace R Skeleton.circle j) :
    mapCircles e (connectSumAt c h a b) =
      connectSumAt (circlesCongr e c) h (mapCircles e a) b := by
  induction a using induction_on with
  | diagram D =>
    induction b using induction_on with
    | diagram E =>
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
      rw [mapCircles_ofDiagram, ChordDiagram.mapCircles_mk, connectSumAt_mk, connectSumAt_mk]
      refine (mapCircles_classOf e (by simpa using h) fun a => ?_).trans
        (congrArg _ (funext fun d => ?_))
      · rcases a with a | a
        · rw [count_spliceWord_inl, w.count_eq_two]
        · rw [count_spliceWord_inr]; simpa using v.count_eq_two a
      obtain ⟨d, rfl⟩ := (circlesCongr e).surjective d
      simp only [spliceWord, mapCircles_word, Equiv.symm_apply_apply,
        EmbeddingLike.apply_eq_iff_eq]
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

end FramedChordSpace

namespace ChordSpace

/-- Renaming commutes with a shrinking term. -/
lemma shrinkTerm_mapCircles (e : Fin n ≃ Fin n') (J : Finset (Fin m))
    (w : ChordWord (Skeleton.circles n) (Fin m)) :
    shrinkTerm R m J (w.mapCircles e).word =
      FramedChordSpace.mapCircles e (shrinkTerm R m J w.word) := by
  have hs : selfChords (w.mapCircles e).word = selfChords w.word :=
    Finset.filter_congr fun a _ =>
      ⟨fun ⟨d, hd⟩ => ⟨_, hd⟩, fun ⟨d, hd⟩ => ⟨circlesCongr e d, by simpa using hd⟩⟩
  unfold shrinkTerm
  rw [hs]
  split_ifs with h
  · rw [map_smul, FramedChordSpace.mapCircles_classOf e (Fintype.card_fin m)
      (fun a => (count_shrink h (fun b _ => w.count_eq_two b) a).trans (w.count_eq_two a))]
    rfl
  · rw [map_zero]

/-- Renaming commutes with the deframing. -/
theorem deframeOnComponents_mapCircles (e : Fin n ≃ Fin n')
    (x : ChordSpace R (Skeleton.circles n) m) :
    deframeOnComponents (mapCircles e x) =
      FramedChordSpace.mapCircles e (deframeOnComponents x) := by
  suffices key : deframeOnComponents ∘ₗ (mapCircles e).toLinearMap =
      (FramedChordSpace.mapCircles (R := R) (m := m) e).toLinearMap ∘ₗ deframeOnComponents from
    LinearMap.congr_fun key x
  refine linearMap_ext fun D => ?_
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    mapCircles_ofDiagram, ChordDiagram.mapCircles_mk, deframeOnComponents_ofDiagram,
    deframeOnComponents_ofDiagram]
  show ChordDiagram.deframeWord R (w.mapCircles e) =
    FramedChordSpace.mapCircles e (ChordDiagram.deframeWord R w)
  simp only [ChordDiagram.deframeWord, map_sum, shrinkTerm_mapCircles]

end ChordSpace

end Canon.FiniteType
