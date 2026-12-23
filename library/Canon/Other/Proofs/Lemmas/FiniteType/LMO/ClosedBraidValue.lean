import Canon.Other.Proofs.Lemmas.Braid.Closure.Linking
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Isotopy
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.ConnectSum
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BraidDeframing
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Rationality
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidSeries
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosureFraming
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaValue
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy

/-!
# The value of a closed braid under `ι_n`

The modified integral of a small model of a closed word is the glued series that the KZ associator
gives to the word, with `ν` once more than the strands of each circle and with the framing factor
of the difference of the framing number and the self-writhe. So a framed link whose link is the
closed link of a word has the class of the series of the word with its framing numbers.

## Main results

* `Canon.FiniteType.LMO.isModifiedKontsevichIntegral_closedBraidSeries`: the integral of a model.
* `Canon.FiniteType.LMO.isIotaValue_closedBraidSeries`: the class of a framed closed link.
* `Canon.BraidGroup.IsLabelledClosure.isIotaValue`: the class of a labelled closure.
-/

noncomputable section

namespace Canon.FiniteType

open Kontsevich Kontsevich.ClosedBraid Filter

namespace LMO

open CupTree

variable {n : ℕ} (w : BraidWord n)

/-- The circle through a position is the one on which it has its turn. -/
theorem circleOf_eq_closedBraidCircle (q : Fin n) : circleOf w q = closedBraidCircle w q := by
  refine (closedBraidCircle_startPos w _).symm.trans
    ((modelSystem w).componentOf_eq_of_sameCycle ?_)
  conv_rhs => rw [← pow_turnOf w q]
  exact Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)

/-- The circles of the closure run down the returning and up the braided strands. -/
theorem runsThrough_closureGluing :
    Gluing.RunsThrough (closureGluing (BraidWord.track w).perm (startPos w))
      (Fin.addCases (closedBraidCircle w) (closedBraidCircle w))
      (Fin.addCases (fun _ => false) fun _ => true) := by
  intro s
  induction s using Fin.addCases with
  | left q =>
    simp only [Fin.addCases_left]
    rw [← circleOf_eq_closedBraidCircle]
    refine List.mem_flatMap.2 ⟨turnOf w q, List.mem_range.2 (turnOf w q).isLt, ?_⟩
    rw [pow_turnOf]
    exact List.mem_cons_self
  | right q =>
    simp only [Fin.addCases_right]
    rw [← circleOf_eq_closedBraidCircle]
    refine List.mem_flatMap.2 ⟨turnOf w q, List.mem_range.2 (turnOf w q).isLt, ?_⟩
    rw [pow_turnOf]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Deframing the glued series of a word gives it the framing factors of minus the self-writhes. -/
theorem deframeOnComponents_glue_closureGluing (m : ℕ) :
    ChordSpace.deframeOnComponents (ChordSpace.ofFramed ℂ
        (FramedChordSpace.glue (isGluing_closureGluing w)
          (ChordSeries.component ℂ (n + n) m (braidValue kzAssociator w)))) =
      (List.finRange (ClosedBraid.numCircles w)).foldr
        (fun c => CircleChordSeries.connectSumAt (.inl c)
          (framingFactor (-closedBraidSelfWrithe w c)))
        (fun l => FramedChordSpace.glue (isGluing_closureGluing w)
          (ChordSeries.component ℂ (n + n) l (braidValue kzAssociator w))) m := by
  refine (deframeOnComponents_glue_braidValue (runsThrough_closureGluing w)
    (isGluing_closureGluing w) (fun q => Fin.addCases_right q) w m).trans ?_
  simp only [rightStrand, Fin.addCases_right, closedBraidSelfWrithe]

/-- The modified integral of a small model with given framing numbers. -/
theorem isModifiedKontsevichIntegral_closedBraidSeries {ε : ℝ} (hs : IsSmall w ε)
    (hm : ∀ m x, HasTerm (modelCurves w ε) m x → x = ChordSpace.ofFramed ℂ
      (FramedChordSpace.glue (isGluing_closureGluing w)
        (ChordSeries.component ℂ (n + n) m (braidValue kzAssociator w))))
    (φ : Fin (ClosedBraid.numCircles w) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ c, IsFraming (modelCurves w ε c) (φ c)) :
    (⟨modelLink w hs.pos.ne', φ, hφ⟩ : SpatialFramedLink).IsModifiedKontsevichIntegral
      (closedBraidSeries w (SpatialFramedLink.framingNumber ⟨modelLink w hs.pos.ne', φ, hφ⟩)) := by
  set M : SpatialFramedLink := ⟨modelLink w hs.pos.ne', φ, hφ⟩
  obtain ⟨J, hJ⟩ := M.exists_isModifiedKontsevichIntegral hs.isMorse
  suffices h : J = closedBraidSeries w M.framingNumber from h ▸ hJ
  obtain ⟨J', H', ν', ⟨Z, H, ν, hZ, hH, hν, rfl⟩, hH', hν', rfl⟩ := hJ
  rw [eq_humpInverse hH hν, eq_humpInverse hH' hν']
  have hZ' : Z = fun m => ChordSpace.ofFramed ℂ (FramedChordSpace.glue (isGluing_closureGluing w)
      (ChordSeries.component ℂ (n + n) m (braidValue kzAssociator w))) :=
    funext fun m => hm m _ (hZ.2 m)
  have hcount : ∀ c, M.toLink.numCriticalPoints c / 2 = turns w c := fun c => by
    rw [show M.toLink.numCriticalPoints c = 2 * turns w c from criticalCount_modelCurves hs c]
    omega
  subst hZ'
  simp only [SpatialFramedLink.actOnComponents, Link.maximaCorrection, hcount]
  show (List.finRange (ClosedBraid.numCircles w)).foldr
      (fun c => CircleChordSeries.connectSumAt (.inl c) humpInverse.deframe)
      ((List.finRange (ClosedBraid.numCircles w)).foldr
        (fun c => CircleChordSeries.connectSumAt (.inl c) (framingFactor (M.framingNumber c)))
        fun m => ChordSpace.deframeOnComponents
          ((List.finRange (ClosedBraid.numCircles w)).foldr
            (fun c => UnframedCircleSeries.connectSumAt
              (Sum.inl c : (Skeleton.circles (ClosedBraid.numCircles w)).Component)
              (humpInverse ^ turns w c))
            (fun l => ChordSpace.ofFramed ℂ (FramedChordSpace.glue (isGluing_closureGluing w)
              (ChordSeries.component ℂ (n + n) l (braidValue kzAssociator w)))) m)) = _
  rw [UnframedCircleSeries.deframeOnComponents_foldr (fun c => Sum.inl c)]
  simp only [deframeOnComponents_glue_closureGluing,
    UnframedCircleSeries.deframe_pow _ (turns_pos w _)]
  have hmul := fun z z' Y => CircleChordSeries.foldr_connectSumAt_mul
    (X := Skeleton.circles (ClosedBraid.numCircles w)) (R := ℂ)
    (ι := Fin (ClosedBraid.numCircles w)) (fun c => Sum.inl c) Sum.inl_injective z z'
    (List.nodup_finRange _) Y
  refine (congrArg (fun Y => List.foldr _ (List.foldr _ Y _) _) (hmul _ _ _)).trans ?_
  refine (congrArg (fun Y => List.foldr _ Y _) (hmul _ _ _)).trans ((hmul _ _ _).trans ?_)
  refine List.foldr_ext _ _ _ fun c _ Y => ?_
  congr 1
  rw [sub_eq_add_neg, framingFactor_add, pow_succ]
  ring

variable {w}

/-- A framed link whose link is the closed link of a word has the class of the series of the word
with its framing numbers. -/
theorem isIotaValue_closedBraidSeries {G : SpatialFramedLink} {g : Fin n → Fin G.numComponents}
    (h : G.toLink.IsIsotopicMatching w.closedLink g w.componentAt) (N : ℕ) :
    IsIotaValue N G
      (iotaSeries N (closedBraidSeries w fun c => G.framingNumber (g (startPos w c)))) := by
  obtain ⟨ε, hm, hs⟩ := ((eventually_hasTerm_eq_glue w).and (eventually_isSmall w)).exists
  obtain ⟨e, ψ, r, hc, he⟩ := h.trans (isIsotopicMatching_modelLink w hs.pos)
  obtain ⟨φ, hφ, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply (modelLink w hs.pos.ne')
    fun c => G.framingNumber (e.symm c)
  refine ⟨⟨modelLink w hs.pos.ne', φ, hφ⟩, _, SpatialFramedLink.IsIsotopic.symm ⟨e,
    SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
      (G := ⟨modelLink w hs.pos.ne', φ, hφ⟩) e ψ r hc fun i => by rw [hn, e.symm_apply_apply]⟩,
    isModifiedKontsevichIntegral_closedBraidSeries w hs hm φ hφ, congrArg _ ?_⟩
  refine congrArg _ (funext fun c => ?_)
  rw [hn]
  exact congrArg _ (e.symm_apply_eq.2 ((he _).trans (closedBraidCircle_startPos w c)).symm)

end LMO

end Canon.FiniteType

namespace Canon.BraidGroup.IsLabelledClosure

open FiniteType.LMO Kontsevich.ClosedBraid

variable {n : ℕ} {w : BraidWord n} {F : SpatialFramedLink} {f : Fin n → Fin F.numComponents}

/-- A labelled closure with any framings has the class of the series of the word with its framing
numbers. -/
theorem isIotaValue_of_framing (h : IsLabelledClosure (ofWord w) F f) (N : ℕ)
    (φ : Fin F.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ i, IsFraming (F.curve i) (φ i)) :
    IsIotaValue N ⟨F.toLink, φ, hφ⟩ (iotaSeries N (closedBraidSeries w fun c =>
      SpatialFramedLink.framingNumber ⟨F.toLink, φ, hφ⟩ (f (startPos w c)))) :=
  isIotaValue_closedBraidSeries (G := ⟨F.toLink, φ, hφ⟩) (h.isIsotopicMatching_closedLink rfl) N

/-- A labelled closure has the class of the series of the word with the self-writhes. -/
theorem isIotaValue (h : IsLabelledClosure (ofWord w) F f) (N : ℕ) :
    IsIotaValue N F (iotaSeries N (closedBraidSeries w (closedBraidSelfWrithe w))) := by
  refine (funext fun c => ?_ : (fun c => F.framingNumber (f (startPos w c))) =
    closedBraidSelfWrithe w) ▸ isIotaValue_closedBraidSeries (G := F)
      (h.isIsotopicMatching_closedLink rfl) N
  rw [h.framingNumber_eq_closedBraidSelfWrithe, closedBraidCircle_startPos]

end Canon.BraidGroup.IsLabelledClosure

end
