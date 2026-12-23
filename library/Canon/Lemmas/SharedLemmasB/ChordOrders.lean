/-
The spaces of chord diagrams of one order, framed and unframed.
-/
import Canon.ChordDiagram.DiagramClass
import Canon.Lemmas.SharedLemmasB.ChordCodes
import Canon.Lemmas.ChordDiagram.FramedSpace
import Canon.Lemmas.ChordDiagram.Product
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra

/-!
# Chord diagrams with `n` chords modulo the relations

The space of unframed chord diagrams of order `n` is the part of degree `n` of the space of unframed
chord diagrams of all orders. Here it is compared with the space of chord diagrams of order `n`
modulo the four-term relations alone, in its two presentations, by Gauss codes and by linear chord
diagrams that are closed up.

## Main results

* `SharedLemmasB.ChordCodes.exists_surjective_degree`: in each order, passing to unframed chord
  diagrams is onto, and the diagrams with an isolated chord span what it sends to zero.
* `SharedLemmasB.ChordCodes.exists_linearEquiv_framedModule`: the two presentations of the space of
  order `n`.
-/

noncomputable section

namespace SharedLemmasB.ChordCodes

open LinearChordDiagram
open ChordDiagram (OnCircles Space ReducedSpace FramedSpace fourTerm oneTerm unframedClass)

variable (R : Type*) [CommRing R] (n : ℕ)

/-- **Unframed chord diagrams.** The part of degree `n` of the space of unframed chord diagrams is
the quotient of the space of chord diagrams of order `n` by the span of the diagrams with an
isolated chord, and the class of a diagram goes to its class. -/
theorem exists_surjective_degree : ∃ π : FramedSpace R n →ₗ[R] ReducedSpace.degree R 1 n,
    Function.Surjective π ∧ (∀ D, π (FramedSpace.of R n D) = unframedClass R n D) ∧
      LinearMap.ker π = Submodule.span R
        {x | ∃ D : {D : OnCircles 1 // D.order = n}, D.1.HasIsolatedChord ∧
          x = FramedSpace.of R n D} := by
  set I := Submodule.span R {x | ∃ D : {D : OnCircles 1 // D.order = n}, D.1.HasIsolatedChord ∧
    x = FramedSpace.of R n D}
  have hdeg : ReducedSpace.degree R 1 n =
      (LinearMap.range (FramedSpace.toSpace R n)).map (Space.toReduced R 1) := by
    rw [FramedSpace.range_toSpace, ReducedSpace.degree_eq_map]
  have hof : ∀ D, Space.toReduced R 1 (FramedSpace.toSpace R n (FramedSpace.of R n D)) =
      unframedClass R n D := fun D => by
    rw [FramedSpace.toSpace_of, Space.toReduced_of]
    rfl
  -- the class of a diagram of any order modulo the isolated chords of order `n`
  have hle : fourTerm R 1 ⊔ oneTerm R 1 ≤ LinearMap.ker
      (I.mkQ ∘ₗ Finsupp.linearCombination R (FramedSpace.ofAny R n)) := by
    refine sup_le (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [LinearMap.mem_ker, LinearMap.comp_apply,
        FramedSpace.linearCombination_ofAny_eq_zero R n hx, map_zero]
    · rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        Finsupp.linearCombination_single, one_smul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, FramedSpace.ofAny]
      split_ifs with h
      · exact Submodule.subset_span ⟨⟨D, h⟩, hD, rfl⟩
      · exact Submodule.zero_mem _
  obtain ⟨φ, hφ⟩ : ∃ φ : ReducedSpace R 1 →ₗ[R] FramedSpace R n ⧸ I, ∀ D,
      φ (ReducedSpace.of R D) = I.mkQ (FramedSpace.ofAny R n D) :=
    ⟨(fourTerm R 1 ⊔ oneTerm R 1).liftQ _ hle, fun D => by
      show (fourTerm R 1 ⊔ oneTerm R 1).liftQ _ hle (Submodule.Quotient.mk (Finsupp.single D 1)) = _
      rw [Submodule.liftQ_apply, LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul]⟩
  have hback : φ ∘ₗ Space.toReduced R 1 ∘ₗ FramedSpace.toSpace R n = I.mkQ :=
    FramedSpace.hom_ext R n fun D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, FramedSpace.toSpace_of, Space.toReduced_of,
        hφ, FramedSpace.ofAny, dif_pos D.2]
  refine ⟨LinearMap.codRestrict _ (Space.toReduced R 1 ∘ₗ FramedSpace.toSpace R n) fun x =>
    hdeg ▸ Submodule.mem_map_of_mem ⟨x, rfl⟩, ?_, fun D => Subtype.ext (hof D), ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hdeg ▸ hy
    exact ⟨x, rfl⟩
  · rw [LinearMap.ker_codRestrict]
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← hback, LinearMap.comp_apply,
        LinearMap.mem_ker.1 hx, map_zero]
    · rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, FramedSpace.toSpace_of,
        Space.toReduced_of]
      exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R hD

/-- The order of a chord diagram is the number of chords of the linear diagrams it is read from. -/
theorem Reads.order_mk {w : Fin 1 → List ℕ} {D : LinearChordDiagram} (h : Reads w D)
    (hw : ChordDiagram.IsCode w) : (OnCircles.mk w hw).order = D.degree := by
  rw [OnCircles.order_mk, Fin.sum_univ_one, h.1]
  omega

/-- **Chord diagrams of order `n`.** Closing linear chord diagrams with `n` chords up is an
isomorphism from the closed linear diagrams to the Gauss codes, both with `n` chords and modulo the
four-term relations among them. The class of a linear chord diagram goes to the class of every
Gauss code that reads it. -/
theorem exists_linearEquiv_framedModule :
    ∃ e : ChordDiagram.FramedModule R n ≃ₗ[R] FramedSpace R n,
      ∀ (D : LinearChordDiagram) (w : Fin 1 → List ℕ) (hw : ChordDiagram.IsCode w) (h : Reads w D)
        (hD : D.degree = n),
        e (Submodule.Quotient.mk (Finsupp.single ⟨.mk D, hD⟩ 1)) =
          FramedSpace.of R n ⟨OnCircles.mk w hw, (h.order_mk hw).trans hD⟩ := by
  let u : ChordDiagram → FramedSpace R n :=
    Quot.lift (fun D => FramedSpace.ofSpace R n (D.circleClass R)) fun _ _ h =>
      congrArg _ (circleClass_eq_of_isCutShift R h)
  have hu : ∀ (D : LinearChordDiagram) (w : Fin 1 → List ℕ) (hw : ChordDiagram.IsCode w)
      (h : Reads w D) (hD : D.degree = n),
      u (.mk D) = FramedSpace.of R n ⟨OnCircles.mk w hw, (h.order_mk hw).trans hD⟩ :=
    fun D w hw h hD => by
      show FramedSpace.ofSpace R n (D.circleClass R) = _
      rw [h.circleClass_eq R, Space.ofWords_of_isCode R hw, FramedSpace.ofSpace_of,
        FramedSpace.ofAny, dif_pos ((h.order_mk hw).trans hD)]
  have hu₄ : ChordDiagram.fourTermRelators R n ≤
      LinearMap.ker (Finsupp.linearCombination R fun C : {C : ChordDiagram // C.degree = n} =>
        u C.1) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, h, hD, rfl⟩
    have := congrArg (FramedSpace.ofSpace R n) (circleClass_isFourTerm R hD)
    rw [map_add, map_add] at this
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub,
      Finsupp.linearCombination_single, one_smul]
    show FramedSpace.ofSpace R n ((D 1).circleClass R) -
      FramedSpace.ofSpace R n ((D 0).circleClass R) +
      FramedSpace.ofSpace R n ((D 3).circleClass R) -
      FramedSpace.ofSpace R n ((D 2).circleClass R) = 0
    rw [sub_add_eq_add_sub, this]
    abel
  let v : ChordDiagram → ChordDiagram.FramedModule R n := fun C => open Classical in
    if h : C.degree = n then Submodule.Quotient.mk (Finsupp.single ⟨C, h⟩ 1) else 0
  have hv : ∀ C (h : ChordDiagram.degree C = n),
      v C = Submodule.Quotient.mk (Finsupp.single ⟨C, h⟩ 1) := fun C h => dif_pos h
  obtain ⟨g', hg'⟩ := exists_linearMap_space (R := R) v fun D₁ D₂ D₃ D₄ h => by
    have ⟨d₂, d₃, d₄, _⟩ := h
    by_cases hd : D₁.degree = n
    · rw [hv (.mk D₁) hd, hv (.mk D₂) (d₂.trans hd), hv (.mk D₃) (d₃.trans hd),
        hv (.mk D₄) (d₄.trans hd), ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add,
        Submodule.Quotient.eq]
      refine Submodule.subset_span ⟨![D₁, D₂, D₃, D₄], ?_, h, ?_⟩
      · intro i
        fin_cases i
        exacts [hd, d₂.trans hd, d₃.trans hd, d₄.trans hd]
      · simp only [Matrix.cons_val]
        abel
    · have h0 : ∀ D : LinearChordDiagram, D.degree = D₁.degree → v (.mk D) = 0 := fun D e =>
        dif_neg fun e' => hd (e.symm.trans e')
      rw [h0 D₁ rfl, h0 D₂ d₂, h0 D₃ d₃, h0 D₄ d₄]
  let f : ChordDiagram.FramedModule R n →ₗ[R] FramedSpace R n := Submodule.liftQ _ _ hu₄
  have hf : ∀ C, f (Submodule.Quotient.mk (Finsupp.single C 1)) = u C.1 := fun C => by
    rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
  set g := g' ∘ₗ FramedSpace.toSpace R n
  have hg : ∀ C, g (FramedSpace.of R n C) = v (ofCode C.1) := fun C => by
    rw [LinearMap.comp_apply, FramedSpace.toSpace_of, hg']
  have hfg : f ∘ₗ g = LinearMap.id := FramedSpace.hom_ext R n fun ⟨C, hC⟩ => by
    obtain ⟨w, hw, rfl⟩ := C.exists_mk
    obtain ⟨D, hD⟩ := exists_reads hw
    have hn : D.degree = n := (hD.order_mk hw).symm.trans hC
    rw [LinearMap.comp_apply, hg, ofCode_mk hD hw, hv (.mk D) hn, hf, hu D w hw hD hn]
    rfl
  have hgf : g ∘ₗ f = LinearMap.id := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun ⟨C, hC⟩ => LinearMap.ext_ring ?_)
    induction C using Quot.ind with | _ D =>
    have hw := isCode_namedWord D.isNaming_min
    have hD := reads_namedWord D.isNaming_min
    show g (f (Submodule.Quotient.mk (Finsupp.single ⟨.mk D, hC⟩ 1))) = _
    rw [hf, hu D _ hw hD hC, hg, ofCode_mk hD hw, hv (.mk D) hC]
    rfl
  exact ⟨LinearEquiv.ofLinearMap f g hfg hgf, fun D w hw h hD => (hf _).trans (hu D w hw h hD)⟩

end SharedLemmasB.ChordCodes

end
