import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureRestriction
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatSteps

/-!
# Relations between classes are relations between pure maps

A pure map is known from its class inside. So where the class of a pure map slides two dots it
slides their polynomials up to homotopy, and where the classes of two pure maps compose to a dot
the maps compose to multiplication by its polynomial up to homotopy.

## Main results

* `InnerTangle.isNullHomotopic_slide`, `InnerTangle.isNullHomotopic_comp_symm`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

namespace TangleEmbedding

variable {D D' : LinkDiagram} {b b' : ℕ} {T : VirtualTangleDiagram b}
  {T' : VirtualTangleDiagram b'} {μ : LinkMarking D} {μ' : LinkMarking D'} {ν : Marking T}
  {ν' : Marking T'} {ι : TangleEmbedding μ ν} {ι' : TangleEmbedding μ' ν'}
  {f g : μ.Chain →ₗ[ℚ] μ'.Chain}

/-- The polynomial of a mark or boundary point read in the diagram. -/
lemma eval_pointVariable (ι : TangleEmbedding μ ν) (m : ν.InternalMark ⊕ Fin b) :
    ι.eval (ν.pointVariable m) = X (ι.mark m) := by
  rcases m with m | j <;> simp [Marking.pointVariable]

/-- Multiplication by a polynomial of the tangle is pure. -/
theorem isPure_scale (ι : TangleEmbedding μ ν) (P : ν.Ring) :
    ι.IsPure ι (LinkMarking.scale μ (ι.eval P)) :=
  fun w => ⟨P • w, (ι.extend_smul P w).symm⟩

/-- Pure maps subtract. -/
theorem IsPure.sub (hf : ι.IsPure ι' f) (hg : ι.IsPure ι' g) : ι.IsPure ι' (f - g) := fun w => by
  obtain ⟨u, hu⟩ := hf w
  obtain ⟨v, hv⟩ := hg w
  exact ⟨u - v, by rw [LinearMap.sub_apply, hu, hv]; exact (map_sub ι'.extend u v).symm⟩

end TangleEmbedding

namespace InnerTangle

open Marking

variable {D D' E E' : LinkDiagram} {L : DiagramMatching D D'} {b n : ℕ}
  {T T' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')
  {p p' : ZMod 2} {q q' d : ℤ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
  {g : L.marking'.Chain →ₗ[ℚ] L.marking.Chain} {P : ν.Ring} {P' : ν'.Ring}

/-- Two maps with one component inside, on two replacements, have one class. -/
theorem totalClass_congr {M : DiagramMatching E E'} (J : InnerTangle M ν ν')
    {f' : M.marking.Chain →ₗ[ℚ] M.marking'.Chain} (hf : L.IsChainMap n p q f)
    (hf' : M.IsChainMap n p q f') (h : J.component hf'.1 0 = I.component hf.1 0) :
    J.totalClass hf' = I.totalClass hf :=
  TotalClasses.ofMap_congr _ _ h

variable [IsEmpty (Fin T.numCrossings)]

omit [IsEmpty (Fin T.numCrossings)] in
/-- **A pure map whose class slides two dots slides their polynomials up to homotopy.** -/
theorem isNullHomotopic_slide (hf : L.IsChainMap n p q f) (hpure : I.source.IsPure I.target f)
    (hP : HasTotalDegree P d) (hP' : HasTotalDegree P' d)
    (h : TotalClasses.dot (⟨T, ν⟩ : TotalClasses b n) P ≫ I.totalClass hf =
      I.totalClass hf ≫ TotalClasses.dot (⟨T', ν'⟩ : TotalClasses b n) P') :
    L.IsNullHomotopic n p (q + d) (LinkMarking.scale L.marking' (I.target.eval P') ∘ₗ f -
      f ∘ₗ LinkMarking.scale L.marking (I.source.eval P)) := by
  obtain ⟨hD, e, hm⟩ := I.exists_component_slide hf hP hP'
  refine (IsPure.isNullHomotopic_iff I hD
    (((I.target.isPure_scale P').comp hpure).sub (hpure.comp (I.source.isPure_scale P)))).2 ?_
  rw [e]
  refine (TotalClasses.isTotalNull_of_ofMap_eq_zero (X := (⟨T, ν⟩ : TotalClasses b n))
    (Y := ⟨T', ν'⟩) hm ?_).isStateNull
  exact (sub_eq_zero.2 h.symm :)

omit [IsEmpty (Fin T.numCrossings)] in
/-- **Pure maps there and back whose classes compose to a dot compose to multiplication by its
polynomial up to homotopy.** -/
theorem isNullHomotopic_comp_symm (hf : L.IsChainMap n p q f) (hg : L.symm.IsChainMap n p' q' g)
    (hp : p + p' = 0) (hpure : I.source.IsPure I.target f)
    (hpure' : I.target.IsPure I.source g) (hP : HasTotalDegree P (q + q'))
    (h : I.totalClass hf ≫ I.symm.totalClass hg =
      TotalClasses.dot (⟨T, ν⟩ : TotalClasses b n) P) :
    L.source.IsNullHomotopic n 0 (q + q')
      (g ∘ₗ f - LinkMarking.scale L.marking (I.source.eval P)) := by
  obtain ⟨hD, e, hm⟩ := I.exists_component_comp_symm hf hg hp hpure hP
  refine (IsPure.isNullHomotopic_iff I.self hD
    ((hpure'.comp hpure).sub (I.source.isPure_scale P))).2 ?_
  rw [e]
  refine (TotalClasses.isTotalNull_of_ofMap_eq_zero (X := (⟨T, ν⟩ : TotalClasses b n))
    (Y := ⟨T, ν⟩) hm ?_).isStateNull
  exact (sub_eq_zero.2 h :)

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
