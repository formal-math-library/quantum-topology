import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DiagonalChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.EntryValues
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Move
import Canon.Other.Proofs.Lemmas.LinkHomology.SlotMatch

/-!
# The formal maps of relabellings and Morse moves on Khovanov chains

Read on Khovanov chains, the formal map of a relabelling, birth, death or saddle is the chain map
of that step.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}

theorem cast_frobeniusMul (a b c : KhovanovLabel) :
    ((frobeniusMul (0 : ℤ) 0 a b c : ℤ) : R) = frobeniusMul (0 : R) 0 a b c := by
  cases a <;> cases b <;> cases c <;> simp [frobeniusMul]

theorem cast_frobeniusComul (a b c : KhovanovLabel) :
    ((frobeniusComul (0 : ℤ) 0 a b c : ℤ) : R) = frobeniusComul (0 : R) 0 a b c := by
  cases a <;> cases b <;> cases c <;> simp [frobeniusComul]

/-- The circles of a diagram among those of the diagram with one more circle. -/
def keptCircle (B : Finset (Fin D.numCrossings)) : D.Circle B → D.addCircle.Circle B :=
  Sum.map id fun i : Fin D.numFreeCircles => (i.castSucc : Fin (D.numFreeCircles + 1))

theorem keptCircle_injective (B : Finset (Fin D.numCrossings)) :
    Function.Injective (keptCircle B) :=
  Function.injective_id.sumMap (Fin.castSucc_injective _)

theorem keptCircle_markedCircle (B : Finset (Fin D.numCrossings))
    (p : MarkedPoint D.toUnorientedDiagram) :
    keptCircle B (markedCircle p B) = markedCircle (keptPoint D p) B := by
  rcases p with x | i <;> rfl

/-- The circles off the old ones are the new one. -/
theorem forall_ne_keptCircle_iff (B : Finset (Fin D.numCrossings)) (n : D.addCircle.Circle B) :
    (∀ c, keptCircle B c ≠ n) ↔ n = .inr (Fin.last D.numFreeCircles) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases n with K | i
    · exact absurd rfl (h (.inl K))
    · revert i
      show ∀ i : Fin (D.numFreeCircles + 1), _
      intro i
      induction i using Fin.lastCases with
      | last => exact fun _ => rfl
      | cast i => exact fun h => absurd rfl (h (.inr i))
  · rintro rfl (K | i) h
    · exact absurd (h :) inl_ne_inr
    · exact (Fin.castSucc_lt_last i).ne (inr_injective h :)

theorem forall_new_iff (B : Finset (Fin D.numCrossings)) (P : D.addCircle.Circle B → Prop) :
    (∀ n, (∀ c, keptCircle B c ≠ n) → P n) ↔ P (.inr (Fin.last D.numFreeCircles)) :=
  ⟨fun h => h _ ((forall_ne_keptCircle_iff B _).2 rfl),
    fun h n hn => ((forall_ne_keptCircle_iff B n).1 hn).symm ▸ h⟩

theorem agreeOffNewCircle_iff (B : Finset (Fin D.numCrossings)) (x : D.Circle B → KhovanovLabel)
    (y : D.addCircle.Circle B → KhovanovLabel) :
    AgreeOffNewCircle D ⟨B, x⟩ (⟨B, y⟩ : KhovanovGenerator D.addCircle.toUnorientedDiagram) ↔
      ∀ c, y (keptCircle B c) = x c := by
  refine ⟨fun H c => ?_, fun H => ⟨rfl, fun p => keptCircle_markedCircle B p ▸ H _⟩⟩
  obtain ⟨p, rfl⟩ := D.circleOf_surjective B c
  exact (congrArg y (keptCircle_markedCircle B p)).trans (H.2 p)

theorem cast_ite_unit (P : Prop) [Decidable P] (n : ℕ) (hn : n = 0) (l : KhovanovLabel)
    [Decidable (P ∧ n + (if l = .one then 1 else 0) = 1)] :
    (((if P ∧ n + (if l = .one then 1 else 0) = 1 then 2 ^ n else 0 : ℤ)) : R) =
      if P then (frobeniusUnit l : R) else 0 := by
  subst hn
  cases l <;> by_cases hP : P <;> simp [hP, frobeniusUnit]

theorem cast_ite_counit (P : Prop) [Decidable P] (l : KhovanovLabel)
    [Decidable (P ∧ l = .x)] :
    (((if P ∧ l = .x then 1 else 0 : ℤ)) : R) = if P then (frobeniusCounit l : R) else 0 := by
  cases l <;> by_cases hP : P <;> simp [hP, frobeniusCounit]

namespace MovieStep

/-- The formal map of a relabelling is the signed renumbering. -/
theorem formalChains_relabel (M : D.Relabelling D') {φ : _}
    (h : (MovieStep.relabel M).IsFormalStepMap ℤ hD hD' φ) :
    formalChains R φ = relabelChains R M := by
  classical
  refine chains_ext R fun g g' => ?_
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  have hrhs : relabelChains R M (Pi.single ⟨B, x⟩ 1) ⟨B', y⟩ =
      if B' = B.image M.crossing ∧
          ∀ p, y (markedCircle (M.point p) B') = x (markedCircle p B) then
        (-1 : R) ^ inversionsOn M.crossing B else 0 := by
    have hsingle : (LinearMap.pi fun g : KhovanovGenerator D.toUnorientedDiagram =>
        (-1 : R) ^ inversionsOn M.crossing g.state •
          LinearMap.proj (R := R) (φ := fun _ : KhovanovGenerator D.toUnorientedDiagram => R) g)
          (Pi.single (M := fun _ => R) (⟨B, x⟩ : KhovanovGenerator D.toUnorientedDiagram) 1) =
          (-1 : R) ^ inversionsOn M.crossing B •
            Pi.single (M := fun _ => R) (⟨B, x⟩ : KhovanovGenerator D.toUnorientedDiagram) 1 := by
      funext k
      by_cases hk : k = (⟨B, x⟩ : KhovanovGenerator D.toUnorientedDiagram)
      · subst hk; simp
      · simp [hk]
    rw [relabelChains, LinearMap.comp_apply, hsingle, map_smul, Pi.smul_apply, smul_eq_mul,
      transferChains, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.of_apply]
    simp only [Finset.inter_empty, Finset.sdiff_empty, true_and, mul_ite, mul_one, mul_zero]
  rw [hrhs]
  by_cases hB : B' = B.image M.crossing
  swap
  · rw [formalChains_single_eq_zero R h (g := ⟨B, x⟩) (g' := ⟨B', y⟩) (if_neg hB),
      if_neg fun e => hB e.1]
  subst hB
  rw [formalChains_single_eq_value R h (g := ⟨B, x⟩) (g' := ⟨B.image M.crossing, y⟩)
    (Finset.card_image_of_injective B M.crossing.injective) (numNegative_eq_of_relabelling M)
    ((if_pos rfl).trans (congrArg (_ • ·) (pointSurface_relabel ℤ hD hD' M B)))]
  refine Eq.trans (congrArg (fun n : ℤ => (n : R)) ((entryValue_smul _ _ x y).trans
    (congrArg (_ * ·)
        ((entryValue_ofCobordism _ _ x y).trans (cobordismCoeff_relabel _ _ _ _))))) ?_
  have hiff : codeLabels hD' (B.image M.crossing) y =
      codeLabels hD B x ∘ (relabelCircle hD hD' M B).symm ↔
        ∀ p, y (markedCircle (M.point p) (B.image M.crossing)) = x (markedCircle p B) := by
    refine ⟨fun e p => ?_, fun e => funext fun C => ?_⟩
    · exact ((codeLabels_closedCircleOf hD' _ y (M.point p)).symm.trans
        ((congrFun e _).trans (congrArg (fun C => codeLabels hD B x C)
          ((relabelCircle hD hD' M B).symm_apply_eq.2
            (relabelCircle_closedCircleOf hD hD' M B p).symm)))).trans
              (codeLabels_closedCircleOf hD B x p)
    · obtain ⟨C, rfl⟩ := (relabelCircle hD hD' M B).surjective C
      obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
      refine Eq.trans ?_ (congrArg (codeLabels hD B x)
        ((relabelCircle hD hD' M B).symm_apply_apply _)).symm
      exact ((congrArg (codeLabels hD' _ y) (relabelCircle_closedCircleOf hD hD' M B p)).trans
        (codeLabels_closedCircleOf hD' _ y _)).trans
        ((e p).trans (codeLabels_closedCircleOf hD B x p).symm)
  dsimp only
  by_cases hp : ∀ p, y (markedCircle (M.point p) (B.image M.crossing)) = x (markedCircle p B)
  · refine (congrArg (fun n : ℤ => (n : R)) (congrArg (_ * ·) (if_pos (hiff.2 hp)))).trans ?_
    rw [if_pos ⟨rfl, hp⟩]; push_cast; ring
  · refine (congrArg (fun n : ℤ => (n : R)) (congrArg (_ * ·) (if_neg (mt hiff.1 hp)))).trans ?_
    rw [if_neg fun e => hp e.2]; simp

/-- The formal map of a birth is the unit on the new circle. -/
theorem formalChains_birth {hE : (VirtualTangleDiagram.ofLinkDiagram D.addCircle).IsPlanar}
    {φ : _} (h : (MovieStep.birth D).IsFormalStepMap ℤ hD hE φ) :
    formalChains R φ = birthChains R D := by
  classical
  refine chains_ext R fun g g' => ?_
  refine Eq.trans ?_ (congrFun (Matrix.mulVec_single_one _ g) g').symm
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  show _ = if AgreeOffNewCircle D _ _ then (frobeniusUnit _ : R) else 0
  by_cases hB : @Eq (Finset (Fin D.numCrossings)) B' B
  swap
  · rw [formalChains_single_eq_zero R h (g := ⟨B, x⟩) (g' := ⟨B', y⟩) (if_neg hB),
      if_neg fun e => hB e.1]
  subst B'
  rw [formalChains_single_eq_value R h (g := ⟨B, x⟩) (g' := ⟨B, y⟩) rfl rfl (if_pos rfl)]
  refine Eq.trans (congrArg (fun n : ℤ => (n : R))
    (entryValue_pointSurface_of_injective (hD := hD) (hD' := hE) (keptCircle B)
      (keptCircle_injective B) _ _
      (fun p q (e : q = keptPoint D p) => (keptCircle_markedCircle B p).trans
        (congrArg (fun r : MarkedPoint D.addCircle.toUnorientedDiagram => markedCircle r B)
          e.symm))
      (fun c => (D.circleOf_surjective B c).imp fun p hp => ⟨_, rfl, hp⟩)
      (fun q hq => absurd hq (Finset.notMem_empty q)) x y)) ?_
  refine Eq.trans (congrArg (fun n : ℤ => (n : R)) (if_congr
    (and_congr (agreeOffNewCircle_iff B x y).symm (forall_new_iff B fun n =>
      ((∅ : Finset (MarkedPoint D.addCircle.toUnorientedDiagram)).filter
        fun q : MarkedPoint D.addCircle.toUnorientedDiagram => markedCircle q B = n).card +
          (if y n = .one then 1 else 0) = 1)) rfl rfl)) ?_
  exact cast_ite_unit _ 0 rfl _

/-- The formal map of a death is the counit on the last circle. -/
theorem formalChains_death {hE : (VirtualTangleDiagram.ofLinkDiagram D.addCircle).IsPlanar}
    {φ : _} (h : (MovieStep.death D).IsFormalStepMap ℤ hE hD φ) :
    formalChains R φ = deathChains R D := by
  classical
  refine chains_ext R fun g g' => ?_
  refine Eq.trans ?_ (congrFun (Matrix.mulVec_single_one _ g) g').symm
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  show _ = if AgreeOffNewCircle D _ _ then (frobeniusCounit _ : R) else 0
  by_cases hB : @Eq (Finset (Fin D.numCrossings)) B' B
  swap
  · rw [formalChains_single_eq_zero R h (g := ⟨B, x⟩) (g' := ⟨B', y⟩) (if_neg hB),
      if_neg fun e => hB e.1.symm]
  subst hB
  rename' B' => B
  rw [formalChains_single_eq_value R h (g := ⟨B, x⟩) (g' := ⟨B, y⟩) rfl rfl (if_pos rfl)]
  refine Eq.trans (congrArg (fun n : ℤ => (n : R))
    (entryValue_pointSurface_of_injective' (hD := hE) (hD' := hD) (keptCircle B)
      (keptCircle_injective B) _
      (fun p q (e : p = keptPoint D q) => e ▸ (keptCircle_markedCircle B q).symm)
      (fun c => (D.circleOf_surjective B c).elim fun q hq => ⟨_, q, rfl, hq⟩) x y)) ?_
  refine Eq.trans (congrArg (fun n : ℤ => (n : R)) (if_congr
    (and_congr (agreeOffNewCircle_iff B y x).symm (forall_new_iff B fun n => x n = .x)) rfl rfl)) ?_
  exact cast_ite_counit _ _

/-- The formal map of a saddle is the merge-or-split map. -/
theorem formalChains_saddle (band : D.SaddleBand)
    {hE : (VirtualTangleDiagram.ofLinkDiagram (D.saddle band)).IsPlanar} {φ : _}
    (h : (MovieStep.saddle D band).IsFormalStepMap ℤ hD hE φ) :
    formalChains R φ = saddleChains R 0 0 band := by
  classical
  refine chains_ext R fun g g' => ?_
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  by_cases hB : @Eq (Finset (Fin D.numCrossings)) B' B
  swap
  · rw [formalChains_single_eq_zero R h (g := ⟨B, x⟩) (g' := ⟨B', y⟩) (if_neg hB),
      saddleChains_single_of_state_ne (g := ⟨B, x⟩) band 0 0 hB]
  subst B'
  have hs := isSaddle_band band (isPlanar_of_ofLinkDiagram hD) (isPlanar_of_ofLinkDiagram hE) B
  rw [formalChains_single_eq_value R h (g := ⟨B, x⟩) (g' := ⟨B, y⟩) rfl rfl (if_pos rfl),
    saddleChains_single band 0 0 hs]
  set f := closedCircleOf hD B ∘ pointBefore band
  set g := closedCircleOf hE B ∘ pointAfter band
  have hk : Setoid.ker f = circlesBefore band B := by
    rw [circlesBefore, ← ker_closedCircleOf hD B]; rfl
  have hk' : Setoid.ker g = circlesAfter band B := by
    rw [circlesAfter, ← ker_closedCircleOf hE B]; rfl
  have hf : Function.Surjective f :=
    (closedCircleOf_surjective hD).comp (pointBefore_surjective band)
  have hg : Function.Surjective g :=
    (closedCircleOf_surjective hE).comp (pointAfter_surjective band)
  rw [← hk, ← hk'] at hs
  have hconn : entryValue (hD := hD) (hD' := hE) (pointSurface ℤ hD hE B B fun p q =>
      q = band.point p ∨ ((p = band.ends.1 ∨ p = band.ends.2) ∧
        (q = band.newEnds.1 ∨ q = band.newEnds.2))) x y =
      cobordismCoeff ℤ (Cobordism.connecting f g hf hg) (codeLabels hD B x)
        (codeLabels hE B y) := by
    refine (entryValue_ofCobordism _ _ x y).trans ?_
    rw [Cobordism.spanned_eq_connecting hf hg]
    · rintro (v | _ | _)
      exacts [⟨v, _, .inl rfl, rfl, rfl⟩, ⟨_, _, .inr ⟨.inl rfl, .inl rfl⟩, rfl, rfl⟩,
        ⟨_, _, .inr ⟨.inr rfl, .inr rfl⟩, rfl, rfl⟩]
    · rintro e e' ⟨v, w, hvw, hv, hw⟩
      set J := Setoid.ker f ⊔ Setoid.ker g
      have hb : ∀ z, f z = closedCircleOf hD B v → J e z := fun z hz =>
        (le_sup_left : Setoid.ker f ≤ J) (hv.symm.trans hz.symm :)
      have he : ∀ z, g z = closedCircleOf hE B w → J z e' := fun z hz =>
        (le_sup_right : Setoid.ker g ≤ J) (hz.trans hw :)
      rcases hvw with rfl | ⟨hv', hw'⟩
      · exact J.trans (hb (.inl v) rfl) (he (.inl v) rfl)
      · have hside : ∀ a b, J (.inr a) (.inr b) := fun a b => by
          cases a <;> cases b
          exacts [J.refl _, hs.rel_sup, J.symm hs.rel_sup, J.refl _]
        obtain ⟨a, ha⟩ : ∃ a, pointBefore band (.inr a) = v := by
          rcases hv' with rfl | rfl
          exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
        obtain ⟨b, hb'⟩ : ∃ b, pointAfter band (.inr b) = w := by
          rcases hw' with rfl | rfl
          exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
        exact J.trans (hb (.inr a) (congrArg _ ha)) (J.trans (hside a b)
          (he (.inr b) (congrArg _ hb')))
    · intro a
      rcases a with a | a | a <;> rfl
  rw [hconn, saddleMatrix]
  have hx : ∀ z, codeLabels hD B x (f z) = (labelsBefore band B x).1 z :=
    fun z => codeLabels_closedCircleOf hD B x _
  have hy : ∀ z, codeLabels hE B y (g z) = (labelsAfter band B y).1 z :=
    fun z => codeLabels_closedCircleOf hE B y _
  have hall : (∀ z, ¬circlesBefore band B z (.inr false) →
      ¬circlesBefore band B z (.inr true) →
        (labelsBefore band B x).1 z = (labelsAfter band B y).1 z) ↔
      ∀ z, f z ≠ f (.inr false) → f z ≠ f (.inr true) →
        codeLabels hD B x (f z) = codeLabels hE B y (g z) := by
    have hk₀ : ∀ z w, circlesBefore band B z w ↔ f z = f w := fun z w => hk ▸ Iff.rfl
    simp only [hk₀, hx, hy, ne_eq]
  rcases hs with hm | hm
  · have hne : ¬circlesBefore band B (.inr false) (.inr true) := hk ▸ hm.not_rel
    rw [cobordismCoeff_merge ℤ hm, if_neg hne]
    simp only [hall, hx, hy, apply_ite (Int.cast : ℤ → R), cast_frobeniusMul, Int.cast_zero]
  · have hrel : circlesBefore band B (.inr false) (.inr true) := hk ▸ hm.rel
    rw [cobordismCoeff_split ℤ hm, if_pos hrel]
    simp only [hall, hx, hy, apply_ite (Int.cast : ℤ → R), cast_frobeniusComul, Int.cast_zero]

end MovieStep

end Canon.LinkHomology

end
