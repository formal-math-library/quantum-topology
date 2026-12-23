import Canon.Other.Proofs.Lemmas.FiniteType.ConnectSum.At

/-!
# Renaming the circles of a skeleton

A bijection of the names of the circles carries chord diagrams to chord diagrams, respects the
four-term and one-term relations and commutes with the connected sum at a component.

## Main definitions

* `Canon.FiniteType.ChordSpace.mapCircles`: the induced isomorphism of diagram spaces.
-/

noncomputable section

namespace Canon.FiniteType

variable {n n' m : ℕ} {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]

/-- The components of a skeleton of circles renamed. -/
def circlesCongr (e : Fin n ≃ Fin n') :
    (Skeleton.circles n).Component ≃ (Skeleton.circles n').Component :=
  e.sumCongr (Equiv.refl _)

/-- Cyclic orders do not depend on the name of the circle. -/
lemma sameOrder_circlesCongr (e : Fin n ≃ Fin n') {c : (Skeleton.circles n).Component}
    {β : Type*} {u v : List β} :
    (Skeleton.circles n').SameOrder (circlesCongr e c) u v ↔
      (Skeleton.circles n).SameOrder c u v := by
  rcases c with c | c
  exacts [Iff.rfl, c.elim0]

namespace ChordWord

/-- A chord word with the circles renamed. -/
def mapCircles (e : Fin n ≃ Fin n') (w : ChordWord (Skeleton.circles n) α) :
    ChordWord (Skeleton.circles n') α where
  word c := w.word ((circlesCongr e).symm c)
  count_eq_two a :=
    ((circlesCongr e).symm.sum_comp fun c => (w.word c).count a).trans (w.count_eq_two a)

/-- The word on a renamed circle. -/
@[simp] lemma mapCircles_word (e : Fin n ≃ Fin n') (w : ChordWord (Skeleton.circles n) α)
    (c : (Skeleton.circles n').Component) :
    (w.mapCircles e).word c = w.word ((circlesCongr e).symm c) := rfl

/-- Renaming respects equivalence. -/
lemma Equivalent.mapCircles (e : Fin n ≃ Fin n') {w w' : ChordWord (Skeleton.circles n) (Fin m)}
    (h : w.Equivalent w') : (w.mapCircles e).Equivalent (w'.mapCircles e) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun c => ?_⟩
  obtain ⟨c, rfl⟩ := (circlesCongr e).surjective c
  simpa [sameOrder_circlesCongr, Equiv.symm_apply_apply] using hf c

end ChordWord

namespace ChordDiagram

/-- A chord diagram with the circles renamed. -/
def mapCircles (e : Fin n ≃ Fin n') (D : ChordDiagram (Skeleton.circles n) m) :
    ChordDiagram (Skeleton.circles n') m :=
  Quotient.liftOn D (fun w => mk (w.mapCircles e)) fun _ _ h => mk_eq_mk.2 (h.mapCircles e)

/-- The renamed diagram of a word. -/
lemma mapCircles_mk (e : Fin n ≃ Fin n') (w : ChordWord (Skeleton.circles n) (Fin m)) :
    (mk w).mapCircles e = mk (w.mapCircles e) := rfl

/-- Renaming back gives the diagram. -/
lemma mapCircles_symm (e : Fin n ≃ Fin n') (D : ChordDiagram (Skeleton.circles n) m) :
    (D.mapCircles e).mapCircles e.symm = D := by
  obtain ⟨w, rfl⟩ := mk_surjective D
  rw [mapCircles_mk, mapCircles_mk]
  exact congrArg mk (ChordWord.ext (funext fun c => by
    rcases c with c | c
    · simp [circlesCongr]
    · exact c.elim0))

/-- An isolated chord stays isolated. -/
lemma HasIsolatedChord.mapCircles (e : Fin n ≃ Fin n') {D : ChordDiagram (Skeleton.circles n) m}
    (h : D.HasIsolatedChord) : (D.mapCircles e).HasIsolatedChord := by
  obtain ⟨w, rfl⟩ := mk_surjective D
  obtain ⟨a, c, u, v, s, hc, hv⟩ := h
  exact ⟨a, circlesCongr e c, u, v, s, by simpa [sameOrder_circlesCongr] using hc, hv⟩

end ChordDiagram

/-- The data of a four-term relation with the circles renamed. -/
def FourTermData.mapCircles (e : Fin n ≃ Fin n') (T : FourTermData (Skeleton.circles n) m) :
    FourTermData (Skeleton.circles n') m where
  word c := T.word ((circlesCongr e).symm c)
  fixedChord := T.fixedChord
  movingChord := T.movingChord
  fixedChord_ne_movingChord := T.fixedChord_ne_movingChord
  count_eq b := ((circlesCongr e).symm.sum_comp fun c => (T.word c).count b).trans (T.count_eq b)

namespace ChordSpace

open ChordWord

variable (R) in
/-- Renaming respects the four-term relations. -/
lemma satisfiesFourTerm_mapCircles (e : Fin n ≃ Fin n') :
    SatisfiesFourTerm fun D : ChordDiagram (Skeleton.circles n) m =>
      ofDiagram R (D.mapCircles e) := fun T => by
  have h := satisfiesFourTerm_ofDiagram R (T.mapCircles e)
  rw [(T.mapCircles e).sum_fixedEnds _ (fun v => ofFramed R (classOf R m v))
    fun w => by rw [classOf_word_fin, ofFramed_ofDiagram]] at h
  rw [T.sum_fixedEnds (fun D => ofDiagram R (D.mapCircles e))
    (fun v => ofFramed R (classOf R m fun c => v ((circlesCongr e).symm c)))
    fun w => by
      rw [show (fun c => w.word ((circlesCongr e).symm c)) = (w.mapCircles e).word from rfl,
        classOf_word_fin, ofFramed_ofDiagram, ChordDiagram.mapCircles_mk]]
  refine Eq.trans (Fintype.sum_equiv (circlesCongr e) _ _ fun c => ?_) h
  simp only [FourTermData.mapCircles, Equiv.symm_apply_apply]
  refine congrArg _ (funext fun l => ?_)
  exact congrArg (fun v => ofFramed R (classOf R m v))
    (Function.update_comp_equiv T.word (circlesCongr e).symm c l)

variable (R) in
/-- The linear map renaming the circles. -/
def mapCirclesHom (e : Fin n ≃ Fin n') :
    ChordSpace R (Skeleton.circles n) m →ₗ[R] ChordSpace R (Skeleton.circles n') m :=
  lift (fun D => ofDiagram R (D.mapCircles e)) (satisfiesFourTerm_mapCircles R e) fun _ hD =>
    satisfiesOneTerm_ofDiagram R _ (hD.mapCircles e)

/-- The linear map on the class of a diagram. -/
lemma mapCirclesHom_ofDiagram (e : Fin n ≃ Fin n') (D : ChordDiagram (Skeleton.circles n) m) :
    mapCirclesHom R e (ofDiagram R D) = ofDiagram R (D.mapCircles e) :=
  lift_ofDiagram _ (satisfiesFourTerm_mapCircles R e)
    (fun _ hD => satisfiesOneTerm_ofDiagram R _ (hD.mapCircles e)) D

/-- Renaming the circles along a bijection, on diagrams modulo the four-term and one-term
relations. -/
def mapCircles (e : Fin n ≃ Fin n') :
    ChordSpace R (Skeleton.circles n) m ≃ₗ[R] ChordSpace R (Skeleton.circles n') m :=
  LinearEquiv.ofLinearMap (mapCirclesHom R e) (mapCirclesHom R e.symm)
    (linearMap_ext fun D => by
      simpa [mapCirclesHom_ofDiagram] using congrArg (ofDiagram R) (D.mapCircles_symm e.symm))
    (linearMap_ext fun D => by simp [mapCirclesHom_ofDiagram, D.mapCircles_symm e])

/-- The class of a diagram goes to the class of the renamed diagram. -/
@[simp] lemma mapCircles_ofDiagram (e : Fin n ≃ Fin n')
    (D : ChordDiagram (Skeleton.circles n) m) :
    mapCircles e (ofDiagram R D) = ofDiagram R (D.mapCircles e) :=
  mapCirclesHom_ofDiagram e D

/-- Renaming commutes with the connected sum at a component. -/
theorem mapCircles_connectSumAt (e : Fin n ≃ Fin n') (c : (Skeleton.circles n).Component)
    {i j : ℕ} (h : i + j = m) (a : ChordSpace R (Skeleton.circles n) i)
    (b : ChordSpace R Skeleton.circle j) :
    mapCircles e (connectSumAt c h a b) =
      connectSumAt (circlesCongr e c) h (mapCircles e a) b := by
  suffices key : (mapCircles e).toLinearMap ∘ₗ (connectSumAt c h).flip b =
      (connectSumAt (circlesCongr e c) h).flip b ∘ₗ (mapCircles e).toLinearMap from
    LinearMap.congr_fun key a
  refine linearMap_ext fun D => ?_
  obtain ⟨b, rfl⟩ := ofFramed_surjective R b
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe,
    mapCircles_ofDiagram]
  rw [← ofFramed_ofDiagram R D, ← ofFramed_ofDiagram R (D.mapCircles e),
    connectSumAt_ofFramed, connectSumAt_ofFramed]
  induction b using FramedChordSpace.induction_on with
  | diagram E =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
    rw [ChordDiagram.mapCircles_mk, FramedChordSpace.connectSumAt_mk,
      FramedChordSpace.connectSumAt_mk]
    let u : ChordWord (Skeleton.circles n) (Fin i ⊕ Fin j) :=
      ⟨spliceWord c w.word (v.word (.inl 0)), by
        rintro (a | a)
        · rw [count_spliceWord_inl, w.count_eq_two]
        · rw [count_spliceWord_inr]; simpa using v.count_eq_two a⟩
    have hu : (u.mapCircles e).word =
        spliceWord (circlesCongr e c) (w.mapCircles e).word (v.word (.inl 0)) := by
      funext d
      obtain ⟨d, rfl⟩ := (circlesCongr e).surjective d
      simp only [u, mapCircles_word, spliceWord, Equiv.symm_apply_apply,
          EmbeddingLike.apply_eq_iff_eq]
    have hcard : Fintype.card (Fin i ⊕ Fin j) = m := by simpa using h
    rw [show spliceWord c w.word (v.word (.inl 0)) = u.word from rfl, ← hu,
      classOf_word u hcard, classOf_word (u.mapCircles e) hcard, ofFramed_ofDiagram,
      ofFramed_ofDiagram, mapCircles_ofDiagram]
    rfl
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

end ChordSpace

end Canon.FiniteType
