/-
A presentation of the sphere by the unknot with framing minus one.
-/
import Canon.Lemmas.Braid.ClosedBraid.SigmaUnknot
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.Manifold3.UnknotTwistSurgery
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.ShortProofs.SurgeryHQFT.SurgeryMapSource
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopPresentation

/-!
# The sphere as surgery on a kink

The closure of one negative crossing on two strands, drawn as a surgery presentation draws it, is
an unknot with the blackboard framing `-1`.  Surgery on it gives the sphere back, so it presents
the sphere with the empty graph, with one component of framing `-1`.

## Main results

* `FieldTheoryResults.SurgeryHQFT.KinkPresentation.isotopicB_kinkLink_unknot`: the drawn kink is an unknot.
* `FieldTheoryResults.SurgeryHQFT.KinkPresentation.exists_presentation_kink`: it presents the sphere.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT Braid
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.KinkPresentation

/-- One negative crossing on two strands. -/
abbrev kinkWord : List (Fin (2 - 1) × Bool) := [(0, false)]

/-- The strands of the crossing at the depths at which a drawing runs through them. -/
def drawnPath (a : Fin 2) (t : ℝ) : ℂ :=
  strand kinkWord a (2 * t - 1 / 2)

/-- The strands of a drawing are paths of a closed braid. -/
theorem isBraidPath_drawnPath : IsBraidPath (strandPerm kinkWord) drawnPath 1 where
  nonneg := zero_le_one
  contDiff a := (contDiff_strand kinkWord a).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  of_nonpos a t ht := strand_of_nonpos kinkWord a (by linarith)
  of_le a t ht := strand_of_length_le kinkWord a (by simp; linarith)
  re_lt a t := by
    have := (strand_re_mem kinkWord a (2 * t - 1 / 2)).2
    unfold drawnPath
    linarith

/-- The drawn point follows the strands of one turn. -/
theorem pagePos_drawnPoint (a : Fin 2) (θ : ℝ) :
    ClosedBraid.pagePos 2 (drawnPoint kinkWord a θ) =
      (pathLoopR (strandPerm kinkWord) drawnPath 1 a θ,
        pathLoopZ (strandPerm kinkWord) drawnPath 1 a θ) := by
  have hpi := Real.pi_pos.ne'
  simp only [drawnPoint, pathLoopR, pathLoopZ, monodromyExtend, drawnPath, turns, Int.fract,
    ClosedBraid.pagePos, List.length_singleton, Nat.cast_one, one_mul]
  congr 4 <;> field_simp

/-- The two slots are one component. -/
theorem existsUnique_sameCycle (a : Fin 2) :
    ∃! c : Fin 1, (strandPerm kinkWord).SameCycle ((![0] : Fin 1 → Fin 2) c) a :=
  ClosedBraid.existsUnique_sameCycle_singleton false a

/-- The drawn kink. -/
def kinkLink : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  ClosedBraid.strandLink (strandPerm kinkWord)
    (fun a θ => (pathLoopR (strandPerm kinkWord) drawnPath 1 a θ,
      pathLoopZ (strandPerm kinkWord) drawnPath 1 a θ))
    ![0] existsUnique_sameCycle
    (fun a => (contDiff_pathLoopR isBraidPath_drawnPath a).prodMk
      (contDiff_pathLoopZ isBraidPath_drawnPath a))
    (fun a θ => Prod.ext (pathLoopR_add_two_pi _ _ _ a θ) (pathLoopZ_add_two_pi _ _ _ a θ))
    (fun θ a b h => (isConfLoop_pathLoop isBraidPath_drawnPath
      (fun _ => strand_injective kinkWord _)).inj θ a b (congrArg Prod.fst h) (congrArg Prod.snd h))
    fun a θ => pathLoopR_pos isBraidPath_drawnPath a θ

/-- The drawn kink is drawn as in a surgery presentation. -/
theorem kinkLink_apply (c : Fin 1) (t : ℝ) :
    kinkLink c t = spacePoint 2 (drawnPoint kinkWord ((![0] : Fin 1 → Fin 2) c)
      (Function.minimalPeriod (strandPerm kinkWord) ((![0] : Fin 1 → Fin 2) c) * t))
      (Function.minimalPeriod (strandPerm kinkWord) ((![0] : Fin 1 → Fin 2) c) * t) := by
  rw [spacePoint, pagePos_drawnPoint]
  rfl

/-- The crossing at the two speeds has one order pattern. -/
theorem sameOrderPattern_drawnPath (t : ℝ) :
    SameOrderPattern (fun a => strand kinkWord a t) fun a => drawnPath a t := by
  set l : Fin (2 - 1) × Bool := (0, false)
  have hs : ∀ (a : Fin 2) (s : ℝ), strand kinkWord a s = halfTurn l a (min s 1) := by
    intro a s
    rcases le_or_gt s 1 with h | h
    · rw [min_eq_left h, strand, if_pos h]
    · rw [min_eq_right h.le, strand_of_length_le kinkWord a (by simp; linarith),
        ← strand_of_length_le kinkWord a (t := 1) (by simp), strand, if_pos le_rfl]
  suffices h : 0 < ((strand kinkWord (0 : Fin 2) t).re - (strand kinkWord (1 : Fin 2) t).re) *
      ((drawnPath 0 t).re - (drawnPath 1 t).re) ∨
      0 < ((strand kinkWord (0 : Fin 2) t).im - (strand kinkWord (1 : Fin 2) t).im) *
        ((drawnPath 0 t).im - (drawnPath 1 t).im) by
    intro a b hab
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact h
    · exact h.imp (fun h => by linarith) fun h => by linarith
  have h0 : ((0 : Fin 2) : ℕ) = l.1.val := rfl
  have h1 : ((1 : Fin 2) : ℕ) = l.1.val + 1 := rfl
  simp only [drawnPath, hs]
  rcases le_or_gt t (1 / 4) with ht | ht
  · have hl : ∀ s : ℝ, s ≤ 1 / 4 → Real.smoothTransition s < 1 / 2 := fun s hs' =>
      Real.smoothTransition_lt_half (by linarith)
    left
    exact mul_pos_of_neg_of_neg
      (sub_neg.2 (halfTurn_re_lt_of_smoothTransition_lt l h0 h1 (hl _ ((min_le_left _ _).trans ht))))
      (sub_neg.2 (halfTurn_re_lt_of_smoothTransition_lt l h0 h1
        (hl _ ((min_le_left _ _).trans (by linarith)))))
  rcases le_or_gt (3 / 4) t with ht' | ht'
  · have hr : ∀ s : ℝ, 3 / 4 ≤ s → 1 / 2 < Real.smoothTransition (min s 1) := fun s hs' =>
      Real.half_lt_smoothTransition (lt_min (by linarith) (by norm_num))
    left
    exact mul_pos
      (sub_pos.2 (halfTurn_re_lt_of_lt_smoothTransition l h0 h1 (hr _ ht')))
      (sub_pos.2 (halfTurn_re_lt_of_lt_smoothTransition l h0 h1 (hr _ (by linarith))))
  right
  have hi : ∀ s : ℝ, 0 < s → s < 1 →
      (halfTurn l (0 : Fin 2) (min s 1)).im < (halfTurn l (1 : Fin 2) (min s 1)).im := by
    intro s hs0 hs1
    rw [min_eq_left hs1.le]
    simpa [l] using halfTurn_im_lt l h0 h1 hs0 hs1
  exact mul_pos_of_neg_of_neg (sub_neg.2 (hi t (by linarith) (by linarith)))
    (sub_neg.2 (hi _ (by linarith) (by linarith)))

/-- **The drawn kink is an unknot.** -/
theorem isotopicB_kinkLink_unknot : kinkLink.IsotopicB Knot.unknot := by
  obtain ⟨K, ⟨hf, hK⟩, hiso⟩ :=
    ClosedBraid.exists_isClosedBraidFrom_singleton_isotopicB_unknot false
  have h := ((confHomotopic_strandPos_pathLoop kinkWord (Λ := 1) (by simp) one_pos).trans
    (confHomotopic_pathLoop (isBraidPath_strand kinkWord (by simp)) isBraidPath_drawnPath
      sameOrderPattern_drawnPath))
  exact ((ClosedBraid.isotopic_of_confHomotopic h ![0] existsUnique_sameCycle K kinkLink hK
    fun c t => rfl).symm).trans hiso.symm

/-- Surgery along a tube of the drawn kink with framing `-1` gives the sphere. -/
theorem exists_surgeryMap :
    ∃ (T : Knot.Tube kinkLink.toSphere)
      (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphereBare.W),
      (T.corePair 0).sphereLinkingNumber 0 1 = -1 ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1
        sphereBare.orientation.toOrientation g := by
  open Knot.SphereTube in
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ : ∃ ψ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl _ _ _ ∧
      ∀ i t, ψ 1 (greatCircle i t) = kinkLink.toSphere i t := by
    refine Knot.Link.IsotopicB.exists_diffeomorph_family_sphere ?_
    rw [greatCircle_eq_unknot_toSphere]
    exact isotopicB_kinkLink_unknot.symm.toSphere
  have hpres := Manifold.Orientation.preserves_of_diffeomorph_family
    (Manifold.sphereOrientation 3) ψ hψ hψ0 1
  have hlink : Knot.SphereTube.greatCircle.mapDiffeo (ψ 1) = kinkLink.toSphere :=
    Knot.Link.ext hψ1
  have hg := (Manifold3.UnknotSurgery.isSurgeryMap_unknotTwist.mapDiffeo (ψ 1) hpres).comp_diffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    (oM' := sphereBare.orientation.toOrientation) (by
      change (Manifold.sphereOrientation 3).Preserves
        (SphereCobordism.ofOrientation SphereCobordism.orientation).toOrientation _
      rw [SphereCobordism.toOrientation_ofOrientation]
      exact Manifold.ModelChange.preserves_equiv _ _ _)
  obtain ⟨T, hT⟩ : ∃ T : Knot.Tube kinkLink.toSphere, ∀ {o : Manifold.Orientation (𝓡∂ 3) _}
      {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphereBare.W},
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3)
        ((Knot.SphereTube.tube (-1)).mapDiffeo (ψ 1)) 0 1 o g →
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g ∧
        (T.corePair 0).sphereLinkingNumber 0 1 =
          (((Knot.SphereTube.tube (-1)).mapDiffeo (ψ 1)).corePair 0).sphereLinkingNumber 0 1 := by
    rw [← hlink]
    exact ⟨_, fun h => ⟨h, rfl⟩⟩
  refine ⟨T, _, ?_, (hT hg).1⟩
  rw [(hT hg).2, show ((Knot.SphereTube.tube (-1)).mapDiffeo (ψ 1)).corePair 0 =
      ((Knot.SphereTube.tube (-1)).corePair 0).mapDiffeo (ψ 1) from Knot.Link.ext fun _ _ => rfl,
    Knot.Link.sphereLinkingNumber_mapDiffeo _ _ hpres,
    Knot.SphereTube.sphereLinkingNumber_corePair_tube]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- **The sphere is surgery on the kink.**  The sphere with the empty graph has a presentation on
two slots by one negative crossing, with one component of degree one and framing `-1`. -/
theorem exists_presentation_kink :
    ∃ Q : SurgeryPresentation (emptyFilling S φ),
      Q.slots = 2 ∧ Q.components = 1 ∧ Q.word.map (fun a => ((a.1 : ℕ), a.2)) = [(0, false)] ∧
        (∀ c, Q.linkDegree c = 1) ∧ (∀ c, Q.segments = [.inr (1, .inr c), .inr (1, .inr c)]) ∧
        ∀ c, ReshetikhinTuraev.linkingMatrix Q.word
          (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot c))
          (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot c)) = -1 := by
  obtain ⟨T, g, hfr, hg⟩ := exists_surgeryMap
  let Q : SurgeryPresentation (emptyFilling S φ) :=
  { slots := 2
    components := 1
    word := kinkWord
    segments := [.inr (1, .inr 0), .inr (1, .inr 0)]
    segments_perm := List.Perm.refl _
    shift := fun c => c.elim0
    linkDegree := fun _ => 1
    length_eq := rfl
    row_eq := by simp [wordRow, crossRow, layerBottom, layerTop, strandDegree]
    slot := fun a => a.1.elim0
    slot_eq := fun a => a.1.elim0
    turns := fun a => a.1.elim0
    turns_pos := fun a => a.1.elim0
    turns_end := fun a => a.1.elim0
    turns_between := fun a => a.1.elim0
    componentSlot := ![0]
    componentSlot_label := fun c => ⟨1, by rw [Subsingleton.elim c 0]; rfl⟩
    componentSlot_unique := fun c c' _ => Subsingleton.elim c c'
    cover := fun i => Or.inr ⟨0, by
      obtain ⟨c, hc, -⟩ := existsUnique_sameCycle i
      rwa [Subsingleton.elim c 0] at hc⟩
    link := kinkLink
    link_eq := kinkLink_apply
    tube := T
    framing_eq := fun c => by
      have h : ReshetikhinTuraev.linkingMatrix kinkWord = Matrix.of fun _ _ => -1 := by decide
      rw [Subsingleton.elim c 0, hfr, h]
      rfl
    surgery := g
    isSurgeryMap := hg
    coupon_eq := fun c => c.elim0
    arc_eq := fun a => a.1.elim0
    viewed := ContinuousMap.const _ x
    homotopy := ContinuousMap.Homotopy.refl _
    viewed_high := fun _ _ _ => rfl
    meridian := fun i => ⟨Path.refl x, (1, .inr 0), by fin_cases i <;> rfl,
      fun s => ⟨fun h => h.elim (fun h => (Set.mem_iUnion.1 h).choose.elim0)
        fun h => (Set.mem_iUnion.1 h).choose.1.elim0, rfl⟩,
      by simp [mk_refl_eq_one, strandDegree]⟩
    shift_eq := fun c => c.elim0 }
  have h : ReshetikhinTuraev.linkingMatrix kinkWord = Matrix.of fun _ _ => -1 := by decide
  refine ⟨Q, rfl, rfl, rfl, fun _ => rfl, fun c => ?_, fun c => by simp [Q, h]⟩
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

end FieldTheoryResults.SurgeryHQFT.KinkPresentation

end
