import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerExtension
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureExtension
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferMorse

/-!
# A tangle inside two markings of one diagram

A marked tangle inside a marking lies in a coarser one where all its marks and arcs are kept. The
renaming of chains and the lift to more marks carry the chains of the one embedding to those of
the other, and so does every map that commutes with the operators of the tangle.

## Main definitions

* `TangleEmbedding.LiesOver`: an embedding is another one, followed by maps of marks and arcs.

## Main results

* `TangleEmbedding.Intertwines.apply_extend`;
* `InnerTangle.ext_of_extend`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D D' : LinkDiagram} {b : ℕ} {T : VirtualTangleDiagram b} {μ μ₁ ν : LinkMarking D}
  {μ' : LinkMarking D'} {τ : Marking T}

namespace TangleEmbedding

/-- The embedding `ι` is `ι₀` followed by the maps `m` of marks and `a` of arcs. -/
structure LiesOver (ι : TangleEmbedding ν τ) (m : μ.InternalMark → ν.InternalMark)
    (a : Fin μ.arcs.length → Fin ν.arcs.length) (ι₀ : TangleEmbedding μ τ) : Prop where
  crossing_eq : ∀ x, ι.crossing x = ι₀.crossing x
  mark_eq : ∀ y, ι.mark y = m (ι₀.mark y)
  arc_eq : ∀ j, ι.arc j = a (ι₀.arc j)

lemma rename_evalMarks (r : ν.InternalMark → μ.InternalMark)
    (mark : τ.InternalMark ⊕ Fin b → ν.InternalMark) (P : τ.Ring) :
    rename r (Marking.evalMarks mark P) = Marking.evalMarks (r ∘ mark) P := by
  suffices h : (rename r).toRingHom.comp (Marking.evalMarks mark) = Marking.evalMarks (r ∘ mark)
    from RingHom.congr_fun h P
  refine MvPolynomial.ringHom_ext (fun Q => ?_) fun x => ?_
  · suffices h : ((rename r).toRingHom.comp (Marking.evalMarks mark)).comp MvPolynomial.C =
        (Marking.evalMarks (r ∘ mark)).comp MvPolynomial.C from RingHom.congr_fun h Q
    refine MvPolynomial.ringHom_ext (fun q => ?_) fun j => ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        (((rename r).toRingHom.comp (Marking.evalMarks mark)).comp
          (MvPolynomial.C.comp MvPolynomial.C))
        ((Marking.evalMarks (r ∘ mark)).comp (MvPolynomial.C.comp MvPolynomial.C))) q
    · simp [Marking.evalMarks]
  · simp [Marking.evalMarks]

/-- Where the marks and arcs of a tangle are kept by a map of marks onto those of another marking,
the tangle lies in that marking. -/
theorem exists_liesOver {ι : TangleEmbedding ν τ} {ι₀ : TangleEmbedding μ τ}
    {m₁ : μ.InternalMark → μ₁.InternalMark} {a₁ : Fin μ.arcs.length → Fin μ₁.arcs.length}
    {m : μ₁.InternalMark → ν.InternalMark} {a : Fin μ₁.arcs.length → Fin ν.arcs.length}
    (h : ι.LiesOver (m ∘ m₁) (a ∘ a₁) ι₀) (r : ν.InternalMark → μ₁.InternalMark)
    (hr : ∀ y, r (m y) = y)
    (hslot : ∀ y, rename r (ν.slotVariable y) = μ₁.slotVariable y)
    (harc : ∀ j, Prod.map (rename r) (rename r) (ν.arcs.get (a j)) = μ₁.arcs.get j) :
    ∃ ι₁ : TangleEmbedding μ₁ τ, ι₁.LiesOver m₁ a₁ ι₀ ∧ ι.LiesOver m a ι₁ := by
  have hm : Function.Injective fun y => m₁ (ι₀.mark y) := fun y y' e => ι.mark.injective (by
    rw [h.mark_eq, h.mark_eq]
    exact congrArg m e)
  have hinj : Function.Injective fun j => a₁ (ι₀.arc j) := fun j j' e => ι.arc.injective (by
    rw [h.arc_eq, h.arc_eq]
    exact congrArg a e)
  have hmark : r ∘ ι.mark = fun y => m₁ (ι₀.mark y) := funext fun y => by
    rw [Function.comp_apply, h.mark_eq]
    exact hr _
  refine ⟨{ crossing := ι.crossing
            arc := ⟨_, hinj⟩
            mark := ⟨_, hm⟩
            isPositive_crossing := ι.isPositive_crossing
            slotVariable_crossing := fun x k => ?_
            arcs_get_arc := fun j => ?_ },
    ⟨fun x => h.crossing_eq x, fun y => rfl, fun j => rfl⟩,
    ⟨fun x => rfl, fun y => h.mark_eq y, fun j => h.arc_eq j⟩⟩
  · rw [← hslot, ι.slotVariable_crossing, rename_evalMarks, hmark]
    rfl
  · show μ₁.arcs.get (a₁ (ι₀.arc j)) = _
    rw [← harc, show a (a₁ (ι₀.arc j)) = ι.arc j from (h.arc_eq j).symm, ι.arcs_get_arc]
    simp only [Prod.map_apply, rename_evalMarks, hmark]
    rfl

/-- A map that keeps the operators of a tangle and the empty chain carries each chain of the tangle
to the same chain. -/
theorem Intertwines.apply_extend {ι : TangleEmbedding μ τ} {ι' : TangleEmbedding μ' τ}
    {f : μ.Chain →ₗ[ℚ] μ'.Chain} (hf : Intertwines ι ι' 0 0 f)
    (hb : f μ.baseChain = μ'.baseChain) (w : τ.StateChain) :
    f (ι.extend w) = ι'.extend w := by
  classical
  rw [← Marking.sum_single w]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun S _ => ?_
  refine Marking.induction_single (motive := fun _ _ u => f (ι.extend u) = ι'.extend u)
    ?_ (fun P _ _ u hu => ?_) (fun r _ _ u hu => ?_) (fun x _ _ u hu => ?_) t S _
  · rw [ι.extend_vacuum, ι'.extend_vacuum, hb]
  · rw [ι.extend_smul, ι'.extend_smul, hf.1, hu]
  · rw [← ι.rowUp_extend, ← ι'.rowUp_extend, hf.2.1, hu, ZMod.val_zero, pow_zero, one_smul]
  · rw [← ι.wideUp_extend, ← ι'.wideUp_extend, hf.2.2, hu, ZMod.val_zero, pow_zero, one_smul]

/-- A map that carries the marks, rows and crossings of a tangle to those of it in another marking
keeps its operators. -/
theorem intertwines_of_operators {ι : TangleEmbedding μ τ} {ι' : TangleEmbedding μ' τ}
    {f : μ.Chain →ₗ[ℚ] μ'.Chain}
    (hmark : ∀ m v, f ((X (ι.mark m) : μ.Ring) • v) = (X (ι'.mark m) : μ'.Ring) • f v)
    (hrow : ∀ r v, f (μ.rowUp (ι.row r) v) = μ'.rowUp (ι'.row r) (f v))
    (hwide : ∀ x v, f (μ.wideUp (ι.crossing x) v) = μ'.wideUp (ι'.crossing x) (f v)) :
    Intertwines ι ι' 0 0 f := by
  refine ⟨fun P => ?_, fun r v => by rw [hrow, ZMod.val_zero, pow_zero, one_smul],
    fun x v => by rw [hwide, ZMod.val_zero, pow_zero, one_smul]⟩
  induction P using MvPolynomial.induction_on with
  | C Q =>
    induction Q using MvPolynomial.induction_on with
    | C q =>
      intro v
      rw [show ι.eval (C (C q)) = algebraMap ℚ μ.Ring q by simp [eval, Marking.evalMarks],
        show ι'.eval (C (C q)) = algebraMap ℚ μ'.Ring q by simp [eval, Marking.evalMarks],
        algebraMap_smul, algebraMap_smul, map_smul]
    | add P Q hP hQ => intro v; simp only [map_add, add_smul, hP, hQ]
    | mul_X P j hP => intro v; simp only [map_mul, eval_C_X, mul_smul, hP, hmark]
  | add P Q hP hQ => intro v; simp only [map_add, add_smul, hP, hQ]
  | mul_X P m hP => intro v; simp only [map_mul, eval_X, mul_smul, hP, hmark]

lemma row_castAdd_of_crossing_eq (ι : TangleEmbedding μ τ) (ι' : TangleEmbedding ν τ)
    (h : ∀ x, ι'.crossing x = ι.crossing x) (r : Fin (T.numCrossings * 2)) :
    ∃ q, ι.row (Fin.castAdd _ r) = Fin.castAdd _ q ∧ ι'.row (Fin.castAdd _ r) =
        Fin.castAdd _ q := by
  obtain ⟨⟨x, t⟩, rfl⟩ := finProdFinEquiv.surjective r
  exact ⟨_, ι.row_crossing x t, (ι'.row_crossing x t).trans (by rw [h]; rfl)⟩

/-- The lift to more marks carries the chains of a tangle to its chains there. -/
theorem lift_extend {R : μ.Refinement ν} {ι : TangleEmbedding μ τ} {ι' : TangleEmbedding ν τ}
    (h : ι'.LiesOver R.mark R.arc ι) (w : τ.StateChain) :
    R.lift (ι.extend w) = ι'.extend w := by
  refine (intertwines_of_operators (fun m v => ?_) (fun r v => ?_) fun x v => ?_).apply_extend
    R.lift_baseChain w
  · rw [R.lift_X_smul, h.mark_eq]
  · rw [R.lift_rowUp]
    refine congrArg (fun i => ν.rowUp i _) ?_
    induction r using Fin.addCases with
    | left r =>
      obtain ⟨q, hq, hq'⟩ := ι.row_castAdd_of_crossing_eq ι' h.crossing_eq r
      rw [hq, hq']
      exact R.row_castAdd q
    | right j => rw [ι.row_arc, ι'.row_arc, R.row_natAdd, h.arc_eq]
  · rw [R.lift_wideUp, h.crossing_eq]

/-- A renaming carries the chains of a tangle to its chains in the renamed marking. -/
theorem renameChains_extend {ρ : Marking.Relabelling μ ν}
    (hρ : ∀ c, LinkMarking.crossingEquiv ρ c = c) {ι : TangleEmbedding μ τ}
    {ι' : TangleEmbedding ν τ} (h : ι'.LiesOver ρ.mark ρ.arc ι) (w : τ.StateChain) :
    LinkMarking.renameChains ρ (ι.extend w) = ι'.extend w := by
  refine (intertwines_of_operators (f := (LinkMarking.renameChains ρ).toLinearMap)
    (fun m v => ?_) (fun r v => ?_) fun x v => ?_).apply_extend
    (LinkMarking.renameChains_baseChain ρ) w
  · exact (LinkMarking.renameChains_X_smul ρ _ v).trans (by rw [h.mark_eq]; rfl)
  · refine (LinkMarking.rowUp_renameChains ρ _ v).symm.trans (congrArg (fun i => ν.rowUp i _) ?_)
    induction r using Fin.addCases with
    | left r =>
      obtain ⟨⟨x, t⟩, rfl⟩ := finProdFinEquiv.surjective r
      rw [ι.row_crossing, ι'.row_crossing, h.crossing_eq]
      exact (ρ.rowEquiv_row _ _).trans
        (congrArg (fun c => Fin.castAdd _ (finProdFinEquiv (c, t))) (hρ _))
    | right j => rw [ι.row_arc, ι'.row_arc, ρ.rowEquiv_natAdd, h.arc_eq]
  · refine (LinkMarking.wideUp_renameChains ρ _ v).symm.trans ?_
    rw [hρ, h.crossing_eq]
    rfl

end TangleEmbedding

/-- Maps linear over the outside that agree on the chains of the inside are equal. -/
theorem InnerTangle.ext_of_extend {L : DiagramMatching D D'} {T₁ : VirtualTangleDiagram b}
    {τ' : Marking T₁} (I : InnerTangle L τ τ') {p h : ZMod 2}
    {f f' : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsOutsideLinear p h f)
    (hf' : L.IsOutsideLinear p h f')
    (he : ∀ w, f (I.source.extend w) = f' (I.source.extend w)) : f = f' :=
  I.eq_of_component hf hf' fun a => LinearMap.ext fun w => by
    rw [I.component_apply, I.component_apply, he]

end Canon.LinkHomology.KhovanovRozansky

end
