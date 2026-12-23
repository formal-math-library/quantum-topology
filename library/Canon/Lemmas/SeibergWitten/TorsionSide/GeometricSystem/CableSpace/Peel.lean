/-
One hole split off the cable of a link.
-/
import Canon.Lemmas.Kirby.CableSpace.Replug
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.PantsClasses
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling

/-!
# Peeling one parallel off a component

Replacing the solid torus of one component by the two of the pattern of the pair of pants gives
the plug family with one more plane; the complement of its link is glued from that of the link
and the two-holed cable space, and the tori of the ends correspond.

## Main definitions

* `Knot.Tube.PlugFamily.peel`: the family of one peeling.
* `SeibergWitten.TorsionSide.Splitting.peel`: the splitting it gives.

## Main results

* `SeibergWitten.TorsionSide.Splitting.inclH₁_of_ne`,
  `SeibergWitten.TorsionSide.Splitting.inclH₂_inner`,
  `SeibergWitten.TorsionSide.Splitting.inclH₁_self`: the turns on the tori of the ends.
-/

open scoped Manifold ContDiff
open Set SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The two planes of the pattern of the pair of pants preserve orientation over the line. -/
theorem preservesAt_pantsPlug (j : Fin 2) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (fun p : ℝ × ℂ => (p.1, pantsPlug j p.2)) p := by
  have hd : HasFDerivAt Clasper.discShrink (ContinuousLinearMap.id ℝ ℂ) 0 :=
    Clasper.fderiv_discShrink_zero ▸
      (Clasper.contDiff_discShrink.differentiable (by simp) 0).hasFDerivAt
  have h : ∃ r : ℝ, 0 < r ∧ HasFDerivAt (pantsPlug j) (r • ContinuousLinearMap.id ℝ ℂ) 0 := by
    revert j
    refine Fin.forall_fin_two.2 ⟨⟨1 / 4, by norm_num, hd.const_smul (1 / 4 : ℝ)⟩,
      ⟨1 / 3 * (1 / 4), by norm_num, ?_⟩⟩
    rw [← smul_smul]
    exact ((hd.const_smul (1 / 4 : ℝ)).const_add (1 : ℂ)).const_smul (1 / 3 : ℝ)
  obtain ⟨r, hr, h⟩ := h
  exact Knot.Tube.preservesAt_plug (PlanePattern.pants.contDiff j)
    (PlanePattern.pants.injective_fderiv j) hr h p

/-- The planes of the pattern of the pair of pants carry the real axis into itself. -/
theorem pantsPlug_ofReal_im (j : Fin 2) (t : ℝ) : (pantsPlug j (t : ℂ)).im = 0 := by
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp [pantsPlug, Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply]

end SeibergWitten.TorsionSide

namespace Knot.Tube.PlugFamily

open SeibergWitten.TorsionSide

variable {n : ℕ}

/-- The family which keeps the planes over the components but `i` and puts the two planes of the
pattern of the pair of pants over `i`. -/
def peel (i : Fin n) : PlugFamily n (n + 1) where
  idx := Fin.snoc id i
  plug := Fin.snoc (fun y => if y = i then pantsPlug 0 else id) (pantsPlug 1)
  contDiff := by
    refine Fin.lastCases ?_ fun y => ?_
    · rw [Fin.snoc_last]
      exact PlanePattern.pants.contDiff 1
    · rw [Fin.snoc_castSucc]
      split_ifs
      exacts [PlanePattern.pants.contDiff 0, contDiff_id]
  injective_fderiv := by
    refine Fin.lastCases (fun w => ?_) fun y w => ?_
    · rw [Fin.snoc_last]
      exact PlanePattern.pants.injective_fderiv 1 w
    · rw [Fin.snoc_castSucc]
      split_ifs
      · exact PlanePattern.pants.injective_fderiv 0 w
      · rw [fderiv_id]
        exact Function.injective_id
  eq_and_eq := by
    intro k l v w
    refine Fin.lastCases ?_ (fun y => ?_) k <;> refine Fin.lastCases ?_ (fun z => ?_) l <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, id_eq]
    · exact fun _ h => ⟨trivial, (PlanePattern.pants.eq_and_eq 1 1 v w h).2⟩
    · rintro rfl h
      rw [if_pos rfl] at h
      exact absurd (PlanePattern.pants.eq_and_eq 1 0 v w h).1 (by decide)
    · rintro rfl h
      rw [if_pos rfl] at h
      exact absurd (PlanePattern.pants.eq_and_eq 0 1 v w h).1 (by decide)
    · rintro rfl h
      refine ⟨rfl, ?_⟩
      split_ifs at h
      exacts [(PlanePattern.pants.eq_and_eq 0 0 v w h).2, h]
  preservesAt := by
    refine Fin.lastCases (fun p => ?_) fun y p => ?_
    · simp only [Fin.snoc_last]
      exact preservesAt_pantsPlug 1 p
    · simp only [Fin.snoc_castSucc]
      split_ifs
      exacts [preservesAt_pantsPlug 0 p, Manifold.Orientation.preservesAt_id _ p]

/-- The old planes of a peeling lie over their components. -/
theorem peel_idx_castSucc (i y : Fin n) : (peel i).idx y.castSucc = y := by
  simp [peel]

/-- The new plane of a peeling lies over the peeled component. -/
theorem peel_idx_last (i : Fin n) : (peel i).idx (Fin.last n) = i := by
  simp [peel]

/-- The planes of a peeling carry the real axis into itself. -/
theorem peel_plug_ofReal_im (i : Fin n) (k : Fin (n + 1)) (t : ℝ) :
    ((peel i).plug k (t : ℂ)).im = 0 := by
  refine Fin.lastCases ?_ (fun y => ?_) k
  · simp only [peel, Fin.snoc_last]
    exact pantsPlug_ofReal_im 1 t
  · simp only [peel, Fin.snoc_castSucc]
    split_ifs
    exacts [pantsPlug_ofReal_im 0 t, Complex.ofReal_im t]

end Knot.Tube.PlugFamily

namespace SeibergWitten.TorsionSide.Splitting

section Ends

variable {A E N : TorusManifold} {n k m : ℕ} {T : TorusTubes A n} {i : Fin n}
  {P : PlanePattern k} {T' : TorusTubes A m} (S : Splitting T i P T') (ρ : EndProfile)
  (d : Drilling T E) (d' : Drilling T' N) (γ : C(Circle, Torus))

/-- A turn on an end which is not glued goes to the same turn on the end of its solid torus. -/
theorem inclH₁_of_ne (x : Fin m) (y : {y // y ≠ i}) (hx : S.equiv x = Sum.inl y) :
    (S.gluing ρ d d').inclH₁ (E.classMap (integralH1.map (E.torus (d.endEquiv (Sum.inl y)))
        (integralH1.map γ integralH1.circleGenerator))) =
      N.classMap (integralH1.map (N.torus (d'.endEquiv (Sum.inl x)))
        (integralH1.map γ integralH1.circleGenerator)) := by
  rw [TorusGluing.inclH₁, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply]
  congr 2
  refine congrArg _ (ContinuousMap.ext fun q => d'.isOpenEmbedding_incl.injective ?_)
  show d'.incl (S.incl₁ ρ d d' (E.torusEnd (d.endEquiv (Sum.inl y)) (q, 0))) =
    d'.incl (N.torusEnd (d'.endEquiv (Sum.inl x)) (q, 0))
  rw [S.incl_incl₁, d'.incl_torusEnd]
  show d.incl (E.shrinkEnd _ ρ (E.torusEnd _ (q, 0))) = T'.tube x (coreCoordinates (q, 0))
  rw [E.shrinkEnd_torusEnd_of_ne _ ρ fun h => y.2 (Sum.inl_injective (d.endEquiv.injective h)),
    d.incl_torusEnd, S.tube_eq, hx]
  rfl

/-- A turn on an inner end of the cable space goes to the same turn on the new end. -/
theorem inclH₂_inner (x : Fin m) (j : Fin k) (hx : S.equiv x = Sum.inr j) :
    (S.gluing ρ d d').inclH₂ ((T.cableSpace i ρ P).classMap
        (integralH1.map ((T.cableSpace i ρ P).torus (finSumFinEquiv (Sum.inl j)))
          (integralH1.map γ integralH1.circleGenerator))) =
      N.classMap (integralH1.map (N.torus (d'.endEquiv (Sum.inl x)))
        (integralH1.map γ integralH1.circleGenerator)) := by
  refine congrArg N.classMap ((integralH1.map_comp_apply (S.incl₂ ρ d') _ _).symm.trans ?_)
  refine congrArg (fun f => integralH1.map f (integralH1.map γ integralH1.circleGenerator))
    (ContinuousMap.ext fun q => d'.isOpenEmbedding_incl.injective ?_)
  show d'.incl (S.incl₂ ρ d' ((T.cableSpace i ρ P).torusEnd (finSumFinEquiv (Sum.inl j)) (q, 0))) =
    d'.incl (N.torusEnd (d'.endEquiv (Sum.inl x)) (q, 0))
  rw [S.incl_incl₂, d'.incl_torusEnd, T.cableIncl_innerEnd]
  show T.tube i (P.plugMap j (coreCoordinates (q, 0))) = T'.tube x (coreCoordinates (q, 0))
  rw [S.tube_eq, hx]
  rfl

/-- A turn on the glued end goes to the same turn on the outer end of the cable space. -/
theorem inclH₁_self :
    (S.gluing ρ d d').inclH₁ (E.classMap (integralH1.map (E.torus (d.endEquiv (Sum.inl i)))
        (integralH1.map γ integralH1.circleGenerator))) =
      (S.gluing ρ d d').inclH₂ ((T.cableSpace i ρ P).classMap
        (integralH1.map ((T.cableSpace i ρ P).torus (T.outerEnd i ρ P))
          (integralH1.map γ integralH1.circleGenerator))) := by
  refine congrArg N.classMap ((integralH1.map_comp_apply (S.incl₁ ρ d d') _ _).symm.trans
    (Eq.trans ?_ (integralH1.map_comp_apply (S.incl₂ ρ d') _ _)))
  refine congrArg (fun f => integralH1.map f (integralH1.map γ integralH1.circleGenerator))
    (ContinuousMap.ext fun q => ?_)
  have h := (S.gluing ρ d d').incl_seam (⟨0, Nat.one_pos⟩ : Fin 1) q 0
  rw [neg_zero] at h
  exact h

end Ends

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (o : Manifold.Orientation (𝓡 3) M)

/-- The old solid tori and the new ones. -/
def peelEquiv (i : Fin n) : Fin (n + 1) ≃ {y // y ≠ i} ⊕ Fin 2 where
  toFun := Fin.lastCases (Sum.inr 1)
    fun y => if h : y = i then Sum.inr 0 else Sum.inl ⟨y, h⟩
  invFun := Sum.elim (fun y => y.1.castSucc) ![i.castSucc, Fin.last n]
  left_inv := by
    refine Fin.lastCases ?_ fun y => ?_
    · simp
    · simp only [Fin.lastCases_castSucc]
      by_cases h : y = i <;> simp [h]
  right_inv := by
    rintro (y | j)
    · simp [y.2]
    · fin_cases j <;> simp

/-- **Peeling is a splitting.** -/
def peel (i : Fin n) : Splitting (TorusTubes.ofTube T o) i PlanePattern.pants
    (TorusTubes.ofTube (T.plugTube (Knot.Tube.PlugFamily.peel i)) o) where
  equiv := peelEquiv i
  tube_eq x := by
    refine ContinuousMap.ext fun q => ?_
    show T ((Knot.Tube.PlugFamily.peel i).idx x)
      (Complex.arg (q.1 : ℂ), (Knot.Tube.PlugFamily.peel i).plug x q.2) = _
    refine Fin.lastCases ?_ (fun y => ?_) x
    · simp only [Knot.Tube.PlugFamily.peel, peelEquiv, Equiv.coe_fn_mk, Fin.snoc_last,
        Fin.lastCases_last, Sum.elim_inr]
      rfl
    · simp only [Knot.Tube.PlugFamily.peel, peelEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc,
        Fin.lastCases_castSucc, id_eq]
      by_cases h : y = i
      · subst h
        simp only [if_pos, dite_true, Sum.elim_inr]
        rfl
      · simp only [if_neg h, dif_neg h, Sum.elim_inl]
        rfl

end SeibergWitten.TorsionSide.Splitting

end
