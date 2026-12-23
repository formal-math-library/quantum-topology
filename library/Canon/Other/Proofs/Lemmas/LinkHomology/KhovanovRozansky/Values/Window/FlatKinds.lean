import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.BareArcs

/-!
# Maps of the flat kind

A pure map relative to the outside of a disc, between crossingless tangles of one arc with circles
over it, is of the flat kind on a side when its class raises the exponents of absorbed maps, with
the units or with the traces of the circles, by the amount that its degree fixes. Such maps
compose, and between bare arcs two of one degree, of any sides, differ by a factor up to null maps.

## Main definitions

* `InnerTangle.totalClass`: the class of the component inside of a map relative to the outside;
* `TotalClasses.IsFlatClass`.

## Main results

* `TotalClasses.IsFlatClass.comp`, `TotalClasses.IsFlatClass.exists_smul_eq`;
* `InnerTangle.exists_smul_sub_of_isFlatClass`.
-/

noncomputable section

open CategoryTheory MvPolynomial Opposite

namespace Canon.LinkHomology.KhovanovRozansky

namespace TotalClasses

attribute [local instance] ModuleActions.linearOpposite

open Marking

variable {b n : ℕ} {T T' T'' : VirtualTangleDiagram b} {side side' : Bool} {q q' : ℤ}
  {h : ofCode n T ⟶ ofCode n T'} {h' : ofCode n T' ⟶ ofCode n T''}

/-- A class between crossingless codes of one arc with circles that, on the side of the units or
of the traces, raises the exponent of absorbed maps by the amount fixed by its degree `q`. -/
def IsFlatClass (hn : 1 ≤ n) (side : Bool) (q : ℤ) (h : ofCode n T ⟶ ofCode n T') : Prop :=
  ∃ (_ : IsEmpty (Fin T.numCrossings)) (_ : IsEmpty (Fin T'.numCrossings)),
    numArcs T.isInward = 1 ∧ T'.isInward = T.isInward ∧
      ∀ (T₀ : VirtualTangleDiagram b) [IsEmpty (Fin T₀.numCrossings)] (h₀ : AddsCircles T₀ T)
        (h₀' : AddsCircles T₀ T') (y : End (ofCode n T₀)), ∃ i : ℕ,
        2 * (i : ℤ) = q + (1 - n) * (if side then (T.numFreeCircles : ℤ) - T'.numFreeCircles
          else (T'.numFreeCircles : ℤ) - T.numFreeCircles) ∧
        if side then AbsorbingStage.RaisesExponent y (S := unitStage h₀) (S' := unitStage h₀') h i
        else AbsorbingStage.RaisesExponent y.op (S := counitStage h₀' hn)
          (S' := counitStage h₀ hn) h.op i

/-- A code of one arc has the arcs of any code of one arc with the same ends. -/
lemma boundaryPartner_eq_of_one_arc [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
    (hone : numArcs T.isInward = 1) (hin : T'.isInward = T.isInward) :
    boundaryPartner T' = boundaryPartner T := by
  have huniq : ∀ x y, T.isInward x = true → T.isInward y = true → x = y := fun x y hx hy => by
    have := (inwardEnd T.isInward).symm.injective.eq_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
    have hs : Subsingleton (Fin (numArcs T.isInward)) := by rw [hone]; infer_instance
    exact congrArg Subtype.val (this.1 (Subsingleton.elim _ _))
  funext j
  by_cases hj : T.isInward j = true
  · refine boundaryPartner_injective T ?_
    rw [boundaryPartner_partner]
    refine huniq _ _ ?_ hj
    rw [isInward_boundaryPartner, ← hin, isInward_boundaryPartner, hin, hj]
    rfl
  · refine huniq _ _ ?_ (by simpa [isInward_boundaryPartner] using hj)
    rw [← hin, isInward_boundaryPartner, hin]
    simpa using hj

variable {hn : 1 ≤ n}

/-- Classes of the flat kind compose. -/
theorem IsFlatClass.comp (hh : IsFlatClass hn side q h) (hh' : IsFlatClass hn side q' h') :
    IsFlatClass hn side (q + q') (h ≫ h') := by
  obtain ⟨i₁, i₂, hone, hin, hr⟩ := hh
  obtain ⟨_, i₃, -, hin', hr'⟩ := hh'
  refine ⟨i₁, i₃, hone, hin'.trans hin, fun T₀ _ h₀ h₀'' y => ?_⟩
  have h₀' : AddsCircles T₀ T' :=
    ⟨h₀.isInward_eq.trans hin.symm, h₀.boundaryPartner_eq.trans
      (boundaryPartner_eq_of_one_arc hone hin).symm, h₀.numFreeCircles_eq⟩
  obtain ⟨i, hi, t⟩ := hr T₀ h₀ h₀' y
  obtain ⟨i', hi', t'⟩ := hr' T₀ h₀' h₀'' y
  cases side <;> simp only [Bool.false_eq_true, if_true, if_false] at hi hi' t t' ⊢
  · exact ⟨i' + i, by push_cast; linarith, t'.comp t⟩
  · exact ⟨i + i', by push_cast; linarith, t.comp t'⟩

/-- Between bare arcs classes of the flat kind of one degree, of any sides, differ by a factor. -/
theorem IsFlatClass.exists_smul_eq {f : ofCode n T ⟶ ofCode n T'}
    (hh : IsFlatClass hn side q h) (hf : IsFlatClass hn side' q f) (h0 : T.numFreeCircles = 0)
    (h0' : T'.numFreeCircles = 0) : ∃ s : ℚ, s ≠ 0 ∧ f = s • h := by
  obtain ⟨i₁, i₂, hone, hin, hr⟩ := hh
  obtain ⟨_, _, -, -, hr'⟩ := hf
  obtain ⟨j⟩ : Nonempty (Fin b) :=
    ⟨(inwardEnd T.isInward ⟨0, by omega⟩).1⟩
  have hs : AddsCircles T T := ⟨rfl, rfl, h0⟩
  have hT' : AddsCircles T T' := ⟨hin.symm, (boundaryPartner_eq_of_one_arc hone hin).symm, h0⟩
  obtain ⟨i, hi, t⟩ := hr T hs hT' (dot (ofCode n T) (C (X j)))
  obtain ⟨i', hi', t'⟩ := hr' T hs hT' (dot (ofCode n T) (C (X j)))
  obtain rfl : i = i' := by
    have e : (if side then (T.numFreeCircles : ℤ) - T'.numFreeCircles
        else (T'.numFreeCircles : ℤ) - T.numFreeCircles) = 0 ∧
        (if side' then (T.numFreeCircles : ℤ) - T'.numFreeCircles
        else (T'.numFreeCircles : ℤ) - T.numFreeCircles) = 0 := by simp [h0, h0']
    rw [e.1] at hi
    rw [e.2] at hi'
    omega
  have key : ∀ {sd : Bool} {g : ofCode n T ⟶ ofCode n T'},
      (if sd then AbsorbingStage.RaisesExponent (dot (ofCode n T) (C (X j)))
          (S := unitStage hs) (S' := unitStage hT') g i
        else AbsorbingStage.RaisesExponent (dot (ofCode n T) (C (X j))).op
          (S := counitStage hT' hn) (S' := counitStage hs hn) g.op i) →
      ∃ c : ℚ, c ≠ 0 ∧
        g = c • ((dot (ofCode n T) (C (X j)) ^ i : End (ofCode n T)) ≫ unit hT') :=
      fun {sd g} t => by
    cases sd <;> simp only [Bool.false_eq_true, if_true, if_false] at t
    · exact exists_eq_smul_of_raisesExponent_op hn j hs hT' h0' hone t
    · exact exists_eq_smul_of_raisesExponent j hone hs hn hT' h0' t
  obtain ⟨c, hc, e⟩ := key t
  obtain ⟨c', hc', e'⟩ := key t'
  exact ⟨c' * c⁻¹, mul_ne_zero hc' (inv_ne_zero hc), by
    rw [e, e', smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

end TotalClasses

namespace InnerTangle

open TotalClasses Marking

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

variable {D D' D'' : LinkDiagram} {L : DiagramMatching D D'} {L' : DiagramMatching D' D''}
  {b n : ℕ} {T T' T'' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'}
  {ν'' : Marking T''} (I : InnerTangle L ν ν') {p : ZMod 2} {q : ℤ}
  {f f' : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

lemma isTotalMorphism_component (hf : L.IsChainMap n p q f) :
    ν.IsTotalMorphism ν' n p q (I.component hf.1 0) := by
  have t := I.isStateMorphism_component hf 0
  simp only [map_zero, Nat.cast_zero, mul_zero, sub_zero] at t
  exact ⟨t.1, t.2.1⟩

/-- The class of the component without marks outside. -/
def totalClass (hf : L.IsChainMap n p q f) :
    (⟨T, ν⟩ : TotalClasses b n) ⟶ ⟨T', ν'⟩ :=
  TotalClasses.ofMap (I.component hf.1 0) (I.isTotalMorphism_component hf).mem

/-- Chain maps of the flat kind between bare arcs of one degree, pure, differ by a factor up to
null maps. -/
theorem exists_smul_sub_of_isFlatClass {side side' : Bool} {hn : 1 ≤ n}
    (I : InnerTangle L (minimal T) (minimal T')) (hf : L.IsChainMap n p q f)
    (hf' : L.IsChainMap n p q f') (hpure : I.source.IsPure I.target f)
    (hpure' : I.source.IsPure I.target f') (h : IsFlatClass hn side q (I.totalClass hf))
    (h' : IsFlatClass hn side' q (I.totalClass hf')) (h0 : T.numFreeCircles = 0)
    (h0' : T'.numFreeCircles = 0) :
    ∃ s : ℚ, s ≠ 0 ∧ L.IsNullHomotopic n p q (f' - s • f) := by
  obtain ⟨s, hs, e⟩ := h.exists_smul_eq h' h0 h0'
  obtain ⟨i₁, i₂, -⟩ := h
  refine ⟨s, hs, ?_⟩
  rw [show f' - s • f = f' + (-s) • f by module]
  have hd := hf'.add (hf.smul (-s))
  refine I.isNullHomotopic_of_component hd.1 fun a => ?_
  rw [I.component_add_smul hf'.1 hf.1]
  by_cases ha : a = 0
  · subst ha
    simp only [map_zero, Nat.cast_zero, mul_zero, sub_zero]
    refine ((isTotalNull_of_ofMap_eq_zero (X := (⟨T, minimal T⟩ : TotalClasses b n))
      (Y := ⟨T', minimal T'⟩) ?_ ?_).isStateNull)
    · exact I.component_add_smul hf'.1 hf.1 (-s) 0 ▸ I.isTotalMorphism_component hd
    · have hz : I.totalClass hf' + (-s) • I.totalClass hf = 0 := by rw [e]; module
      simpa only [totalClass, smul_ofMap, ofMap_add] using hz
  · rw [(I.isPure_iff hf'.1).1 hpure' a ha, (I.isPure_iff hf.1).1 hpure a ha, smul_zero, add_zero]
    exact isTotalNull_zero.isStateNull

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
