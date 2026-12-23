import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PresentedLevel

/-!
# Slices of the reversed field

Negating the last vector of a frame identifies the positive frames of an oriented four-manifold
with those of the opposite orientation, so a spin structure gives one there. A slice of a field is
a slice of the opposite field in the opposite orientation, with the same restricted spin
structure, so a presented level of a function is one of its negative.

## Main definitions

* `Canon.ManifoldSpinStructure.flipLast`: the spin structure of the opposite orientation.

## Main results

* `Canon.isFlowSlice_neg_iff`, `Canon.IsFlowSlice.restrictSpin_flipLast`;
* `Canon.isPresentedLevel_neg_iff`.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {oX : ManifoldOrientation (𝓡 4) X}
  {v : X → EuclideanSpace ℝ (Fin 4)}

/-- The components of a tangent vector. -/
private def components (z : TangentBundle (𝓡 4) X) : EuclideanSpace ℝ (Fin 4) := z.2

/-- Four tangent vectors with the last negated. -/
def negLast (e : Fin 4 → TangentBundle (𝓡 4) X) : Fin 4 → TangentBundle (𝓡 4) X :=
  update e (Fin.last 3) ⟨(e (Fin.last 3)).proj, -(e (Fin.last 3)).2⟩

omit [IsManifold (𝓡 4) ∞ X] in
/-- The feet are unchanged. -/
theorem negLast_proj (e : Fin 4 → TangentBundle (𝓡 4) X) (i : Fin 4) :
    (negLast e i).proj = (e i).proj := by
  unfold negLast
  rcases eq_or_ne i (Fin.last 3) with rfl | hi
  · rw [update_self]
  · rw [update_of_ne hi]

omit [IsManifold (𝓡 4) ∞ X] in
/-- The vectors after negating the last. -/
theorem negLast_snd (e : Fin 4 → TangentBundle (𝓡 4) X) (i : Fin 4) :
    components (negLast e i) =
      if i = Fin.last 3 then -components (e i) else components (e i) := by
  unfold negLast
  rcases eq_or_ne i (Fin.last 3) with rfl | hi
  · rw [update_self, if_pos rfl]
    rfl
  · rw [update_of_ne hi, if_neg hi]

omit [IsManifold (𝓡 4) ∞ X] in
/-- Negating the last vector is an involution. -/
theorem negLast_negLast (e : Fin 4 → TangentBundle (𝓡 4) X) : negLast (negLast e) = e := by
  funext i
  refine TotalSpace.ext ((negLast_proj _ i).trans (negLast_proj e i)) (heq_of_eq ?_)
  show components (negLast (negLast e) i) = components (e i)
  rw [negLast_snd, negLast_snd]
  split_ifs <;> simp

/-- Negating the last vector exchanges the positive frames of the two orientations. -/
theorem isPositiveTangentFrame_negLast_iff {e : Fin 4 → TangentBundle (𝓡 4) X} :
    IsPositiveTangentFrame (-oX) (negLast e) ↔ IsPositiveTangentFrame oX e := by
  unfold IsPositiveTangentFrame
  refine exists_congr fun x => exists_congr fun h => and_congr
    (forall_congr' fun i => by rw [negLast_proj]) ?_
  rw [ManifoldOrientation.neg_orient]
  refine Iff.trans ?_
    ((isPositiveFrame_update_neg_iff (o := -oX.orient x) (j := Fin.cast h.symm (Fin.last 3))).trans
      (iff_of_eq (congrArg (IsPositiveFrame · _) (neg_neg (oX.orient x)))))
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  show components (negLast e (Fin.cast h i)) =
    update (fun i => components (e (Fin.cast h i))) (Fin.cast h.symm (Fin.last 3))
      (-components (e (Fin.cast h (Fin.cast h.symm (Fin.last 3))))) i
  rw [negLast_snd]
  rcases eq_or_ne i (Fin.cast h.symm (Fin.last 3)) with rfl | hi
  · rw [update_self, if_pos (by simp)]
  · rw [update_of_ne hi, if_neg fun e' => hi (by rw [← e']; simp)]

/-- Negating the last vector, as a map of positive frames. -/
def flipFrames (oX : ManifoldOrientation (𝓡 4) X) :
    C(PositiveFrames (-oX) 4, PositiveFrames oX 4) :=
  ⟨fun e => ⟨negLast e.1, isPositiveTangentFrame_negLast_iff.1
    ((negLast_negLast e.1).symm ▸ e.2)⟩, Continuous.subtype_mk (continuous_pi fun i => by
      rcases eq_or_ne i (Fin.last 3) with rfl | hi
      · simp only [negLast, update_self]
        have hc : Continuous fun e : PositiveFrames (-oX) 4 =>
            (⟨(e.1 (Fin.last 3)).proj, (e.1 (Fin.last 3)).2⟩ : TangentBundle (𝓡 4) X) :=
          (continuous_apply _).comp continuous_subtype_val
        have h := continuous_tangentVector_combination (a := fun _ => (-1 : ℝ)) (c := fun _ => 0)
          hc hc continuous_const continuous_const
        refine h.congr fun e => TotalSpace.ext rfl (heq_of_eq ?_)
        show (-1 : ℝ) • components (e.1 (Fin.last 3)) + (0 : ℝ) • components (e.1 (Fin.last 3)) =
          -components (e.1 (Fin.last 3))
        simp
      · simp only [negLast, update_of_ne hi]
        exact (continuous_apply _).comp continuous_subtype_val) _⟩

/-- The spin structure of the opposite orientation that gives a curve of frames the monodromy of
the curve with the last vectors negated. -/
def ManifoldSpinStructure.flipLast (τ : ManifoldSpinStructure oX 4) :
    ManifoldSpinStructure (-oX) 4 where
  finrank_eq := τ.finrank_eq
  monodromy := τ.monodromy.comp (singularHomologyMap 1 (flipFrames oX))
  monodromy_planeTurn γ hγ := by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    refine τ.monodromy_planeTurn _ ?_
    obtain ⟨e, he⟩ := hγ
    refine ⟨flipFrames oX e, fun t i => ?_⟩
    obtain ⟨hp, hv⟩ := he t i
    refine ⟨((negLast_proj _ i).trans hp).trans (negLast_proj _ i).symm, ?_⟩
    intro w
    have hw : ∀ j, w j = if j = Fin.last 3 then -components (e.1 j)
        else components (e.1 j) := negLast_snd e.1
    refine (negLast_snd (γ (Circle.exp t)).1 i).trans ?_
    change components ((γ (Circle.exp t)).1 i) = _ at hv
    rw [hv, hw, hw, hw]
    rcases eq_or_ne i (Fin.last 3) with rfl | hi
    · simp only [show Fin.last 3 ≠ (0 : Fin 4) by decide, show Fin.last 3 ≠ (1 : Fin 4) by decide,
        if_false, if_true]
      rfl
    · simp only [hi, show (0 : Fin 4) ≠ Fin.last 3 by decide, show (1 : Fin 4) ≠ Fin.last 3 by decide,
        if_false]
      rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : ManifoldOrientation (𝓡 3) Y} {κ : Y → X}

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The completed frames of the opposite field have the last vectors negated. -/
theorem negLast_sliceTuple (e : Fin 3 → TangentBundle (𝓡 3) Y) :
    negLast (sliceTuple (fun x => -v x) κ e) = sliceTuple v κ e := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · refine TotalSpace.ext ((negLast_proj _ _).trans ?_) (heq_of_eq ?_)
    · rw [sliceTuple_last, sliceTuple_last]
    · show components (negLast _ _) = components (sliceTuple v κ e _)
      rw [negLast_snd, if_pos rfl, sliceTuple_last, sliceTuple_last]
      exact neg_neg _
  · rw [negLast, update_of_ne (Fin.castSucc_lt_last j).ne, sliceTuple_castSucc,
      sliceTuple_castSucc]

/-- A slice of a field is a slice of the opposite field in the opposite orientation. -/
theorem isFlowSlice_neg_iff :
    IsFlowSlice (-oX) (fun x => -v x) o κ ↔ IsFlowSlice oX v o κ := by
  refine ⟨fun h => ⟨h.contMDiff, fun e he => ?_⟩, fun h => ⟨h.contMDiff, fun e he => ?_⟩⟩
  · rw [← negLast_sliceTuple, ← isPositiveTangentFrame_negLast_iff, negLast_negLast]
    exact h.oriented e he
  · rw [← negLast_negLast (sliceTuple _ κ e), isPositiveTangentFrame_negLast_iff,
      negLast_sliceTuple]
    exact h.oriented e he

variable {hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X)}
  {hv' : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, -v x⟩ : TangentBundle (𝓡 4) X)}

/-- The two restricted spin structures of a slice agree. -/
theorem IsFlowSlice.restrictSpin_flipLast (h : IsFlowSlice oX v o κ)
    (h' : IsFlowSlice (-oX) (fun x => -v x) o κ) (τ : ManifoldSpinStructure oX 4) :
    h'.restrictSpin hv' τ.flipLast = h.restrictSpin hv τ := by
  refine ManifoldSpinStructure.ext (addMonoidHom_ext_closedCurveClass fun γ => ?_)
  rw [restrictSpin_monodromy, restrictSpin_monodromy]
  show τ.monodromy.comp (singularHomologyMap 1 (flipFrames oX)) _ = _
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  refine congrArg (fun δ => τ.monodromy (closedCurveClass δ)) (ContinuousMap.ext fun z => ?_)
  exact Subtype.ext (negLast_sliceTuple (γ z).1)

variable {τ : ManifoldSpinStructure oX 4} {fl : Prop} {f : X → ℝ} {c : ℝ} {m : ZMod 16}

/-- A presented slice, for the opposite field and orientation. -/
def PresentedSlice.reversed (P : PresentedSlice hv τ fl) :
    PresentedSlice hv' τ.flipLast fl where
  space := P.space
  map := P.map
  isFlowSlice := isFlowSlice_neg_iff.2 P.isFlowSlice
  connected := P.connected
  link := P.link
  sublink := P.sublink
  residue := P.residue
  presents := (P.isFlowSlice.restrictSpin_flipLast _ τ).symm ▸ P.presents
  hasResidue := P.hasResidue
  flat := P.flat

/-- A presented slice of the opposite field and orientation, for the field. -/
def PresentedSlice.ofReversed (P : PresentedSlice hv' τ.flipLast fl) :
    PresentedSlice hv τ fl where
  space := P.space
  map := P.map
  isFlowSlice := isFlowSlice_neg_iff.1 P.isFlowSlice
  connected := P.connected
  link := P.link
  sublink := P.sublink
  residue := P.residue
  presents := ((isFlowSlice_neg_iff.1 P.isFlowSlice).restrictSpin_flipLast P.isFlowSlice τ) ▸
    P.presents
  hasResidue := P.hasResidue
  flat := P.flat

/-- A level of a function is presented exactly when it is, for the opposite field and orientation,
as a level of the negative of the function. -/
theorem isPresentedLevel_neg_iff :
    IsPresentedLevel hv' τ.flipLast (fun x => -f x) (-c) m fl ↔ IsPresentedLevel hv τ f c m fl := by
  have e : (fun x => -f x) ⁻¹' {-c} = f ⁻¹' {c} := by ext x; simp
  constructor <;> rintro ⟨n, P, hinj, hr, hm⟩
  · exact ⟨n, fun i => (P i).ofReversed, hinj, hr.trans e, hm⟩
  · exact ⟨n, fun i => (P i).reversed, hinj, hr.trans e.symm, hm⟩

end Canon

end
